//! Linear-first AC4 finite-field ZK circuit auditing (pure Rust, WASM-compatible).

use crate::ac4_extract::{
    ac4_type_mentions_vis, collect_ac4_top_decls, extract_circuit_polys,
    resolve_ac4_circuit_prime, resolve_ac4_top_prime,
};
use num_bigint::BigInt;
use proofoven_solver::{solve_ac4_linear_first, Ac4Result, SolverBudget};
use proofoven_syntax::{SourceFile, TopDecl};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Ac4CircuitReport {
    pub target: String,
    pub prime: String,
    pub constraint_count: usize,
    pub private_vars: Vec<String>,
    pub status: String,
    pub linear_eliminated_count: Option<usize>,
    pub nonlinear_core_size: Option<usize>,
    pub free_vars: Vec<String>,
    pub witness_1: Option<BTreeMap<String, String>>,
    pub witness_2: Option<BTreeMap<String, String>>,
    pub unsat_row_indices: Vec<usize>,
    pub detail: String,
}

/// Run the linear-first AC4 F_p solver over every `zk_tx` and `@circuit`-annotated
/// function in `ast`.
pub fn run_ac4_zk_audit(ast: &SourceFile) -> Vec<Ac4CircuitReport> {
    let mut decls = Vec::new();
    collect_ac4_top_decls(&ast.items, &mut decls);
    let default_prime = BigInt::from(65_537u64);
    let top_prime = resolve_ac4_top_prime(&decls);
    let mut reports = Vec::new();

    for decl in decls {
        let (target, pub_names, priv_names, stmts, prime_res) = match &decl.node {
            TopDecl::ZkTx {
                attrs,
                name,
                public_params,
                private_params,
                state,
                requires,
                ..
            } => {
                let p_res = resolve_ac4_circuit_prime(
                    attrs,
                    state,
                    public_params,
                    private_params,
                    top_prime.as_ref(),
                    &default_prime,
                );
                (
                    name.clone(),
                    public_params.iter().map(|x| x.name.clone()).collect::<Vec<_>>(),
                    private_params.iter().map(|x| x.name.clone()).collect::<Vec<_>>(),
                    requires.as_slice(),
                    p_res,
                )
            }
            TopDecl::Fn {
                attrs,
                name,
                params,
                body,
                ..
            } if attrs.iter().any(|a| {
                matches!(
                    a.name.to_ascii_lowercase().as_str(),
                    "circuit" | "zk" | "r1cs" | "plonk" | "zk_circuit"
                )
            }) =>
            {
                let mut pubs = Vec::new();
                let mut privs = Vec::new();
                for param in params {
                    let l = param.name.to_ascii_lowercase();
                    let ty_pub = param
                        .ty
                        .as_ref()
                        .is_some_and(|t| ac4_type_mentions_vis(t, &["public"]));
                    let ty_priv = param
                        .ty
                        .as_ref()
                        .is_some_and(|t| ac4_type_mentions_vis(t, &["private", "witness", "secret"]));
                    if ty_pub {
                        pubs.push(param.name.clone());
                    } else if ty_priv {
                        privs.push(param.name.clone());
                    } else if l.starts_with("pub_") || l == "public_input" {
                        pubs.push(param.name.clone());
                    } else {
                        privs.push(param.name.clone());
                    }
                }
                let p_res = resolve_ac4_circuit_prime(
                    attrs,
                    &[],
                    params,
                    &[],
                    top_prime.as_ref(),
                    &default_prime,
                );
                (name.clone(), pubs, privs, body.as_slice(), p_res)
            }
            _ => continue,
        };

        let prime = match prime_res {
            Ok(p) => p,
            Err(err) => {
                reports.push(Ac4CircuitReport {
                    target,
                    prime: "invalid".to_string(),
                    constraint_count: 0,
                    private_vars: priv_names,
                    status: "invalid_prime".to_string(),
                    linear_eliminated_count: None,
                    nonlinear_core_size: None,
                    free_vars: Vec::new(),
                    witness_1: None,
                    witness_2: None,
                    unsat_row_indices: Vec::new(),
                    detail: err,
                });
                continue;
            }
        };

        let reserved: BTreeSet<String> = pub_names
            .iter()
            .chain(priv_names.iter())
            .cloned()
            .collect();
        let mut ssa_env = BTreeMap::new();
        let mut ssa_counter = BTreeMap::new();
        let mut ssa_locals = Vec::new();
        let mut polys = Vec::new();
        let non_poly_stmts = extract_circuit_polys(
            stmts,
            &prime,
            &mut polys,
            &mut ssa_env,
            &mut ssa_counter,
            &mut ssa_locals,
            &reserved,
        );
        if non_poly_stmts > 0 {
            reports.push(Ac4CircuitReport {
                target,
                prime: prime.to_string(),
                constraint_count: polys.len(),
                private_vars: priv_names,
                status: "skipped_non_poly".to_string(),
                linear_eliminated_count: None,
                nonlinear_core_size: None,
                free_vars: Vec::new(),
                witness_1: None,
                witness_2: None,
                unsat_row_indices: Vec::new(),
                detail: format!(
                    "AC4 skipped: {non_poly_stmts} non-polynomial constraint/statement(s) outside pure F_{prime} fragment"
                ),
            });
            continue;
        }
        if polys.is_empty() && priv_names.is_empty() {
            continue;
        }

        let mut all_priv_names = priv_names.clone();
        for lv in ssa_locals {
            if !all_priv_names.contains(&lv) && !pub_names.contains(&lv) {
                all_priv_names.push(lv);
            }
        }

        let mut public_assign = BTreeMap::new();
        for (idx, pname) in pub_names.iter().enumerate() {
            let v = BigInt::from((idx as u64) + 3) % &prime;
            public_assign.insert(pname.clone(), v);
        }

        let ac4_res = solve_ac4_linear_first(
            &polys,
            &public_assign,
            &all_priv_names,
            &prime,
            SolverBudget::default(),
        );

        let rec = match ac4_res {
            Ac4Result::UniquelyDetermined {
                solved_vars,
                linear_eliminated_count,
                nonlinear_core_size,
            } => Ac4CircuitReport {
                target,
                prime: prime.to_string(),
                constraint_count: polys.len(),
                private_vars: priv_names,
                status: "uniquely_determined".to_string(),
                linear_eliminated_count: Some(linear_eliminated_count),
                nonlinear_core_size: Some(nonlinear_core_size),
                free_vars: Vec::new(),
                witness_1: Some(
                    solved_vars
                        .into_iter()
                        .map(|(k, v)| (k, v.to_string()))
                        .collect(),
                ),
                witness_2: None,
                unsat_row_indices: Vec::new(),
                detail: format!(
                    "AC4 linear-first verified unique witness over F_{prime} (linear_eliminated={linear_eliminated_count}, nonlinear_core={nonlinear_core_size})"
                ),
            },
            Ac4Result::UnderConstrained {
                free_vars,
                witness_1,
                witness_2,
            } => Ac4CircuitReport {
                target,
                prime: prime.to_string(),
                constraint_count: polys.len(),
                private_vars: priv_names,
                status: "under_constrained".to_string(),
                linear_eliminated_count: None,
                nonlinear_core_size: None,
                free_vars: free_vars.clone(),
                witness_1: Some(
                    witness_1
                        .into_iter()
                        .map(|(k, v)| (k, v.to_string()))
                        .collect(),
                ),
                witness_2: Some(
                    witness_2
                        .into_iter()
                        .map(|(k, v)| (k, v.to_string()))
                        .collect(),
                ),
                unsat_row_indices: Vec::new(),
                detail: format!(
                    "AC4 linear-first certified UNDER-CONSTRAINED over F_{prime} (free_vars=[{}]) with concretely verified dual witnesses w1 != w2",
                    free_vars.join(", ")
                ),
            },
            Ac4Result::OverConstrainedUnsat {
                unsat_row_indices,
                proof_summary,
            } => Ac4CircuitReport {
                target,
                prime: prime.to_string(),
                constraint_count: polys.len(),
                private_vars: priv_names,
                status: "over_constrained_unsat".to_string(),
                linear_eliminated_count: None,
                nonlinear_core_size: None,
                free_vars: Vec::new(),
                witness_1: None,
                witness_2: None,
                unsat_row_indices,
                detail: format!("AC4 linear-first certified OVER-CONSTRAINED UNSAT: {proof_summary}"),
            },
            Ac4Result::Unknown {
                reason,
                linear_eliminated_count,
                nonlinear_core_size,
            } => Ac4CircuitReport {
                target,
                prime: prime.to_string(),
                constraint_count: polys.len(),
                private_vars: priv_names,
                status: "unknown".to_string(),
                linear_eliminated_count: Some(linear_eliminated_count),
                nonlinear_core_size: Some(nonlinear_core_size),
                free_vars: Vec::new(),
                witness_1: None,
                witness_2: None,
                unsat_row_indices: Vec::new(),
                detail: format!(
                    "AC4 linear-first reduced {linear_eliminated_count} linear var(s) (nonlinear_core={nonlinear_core_size}): {reason}"
                ),
            },
        };
        reports.push(rec);
    }
    reports
}
