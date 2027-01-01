use crate::render::RenderConfig;
use num_bigint::BigInt;
use proofoven_cryptanalysis::plugin_registry::PluginFinding;
use proofoven_cryptanalysis::symmetric_trails::{ActiveSBoxBoundCert, SBoxReport};
use proofoven_cryptanalysis::targeted::ConcreteTarget;
use proofoven_cryptanalysis::targeted_oven::extract_targets_from_oven;
use proofoven_eval::EvalOptions;
use proofoven_lattice::{bsgs_mod_p, hastad_crt_root_check, wiener_continued_fraction_check};
use proofoven_prover::CegisResult;
use proofoven_solver::{BvConstraint, BvExpr, BvResult, bitblast, solve_bv, verify_lrat};
use proofoven_syntax::{Expr, SourceFile, TopDecl};
use std::collections::BTreeMap;
use std::path::Path;
use super::source_bind_common::flatten_source_decls;

#[derive(Debug, Clone, serde::Serialize)]
pub(super) struct NtAuditProbe {
    pub(super) wiener_detector_active: bool,
    pub(super) wiener_probe_note: String,
    pub(super) hastad_detector_active: bool,
    pub(super) hastad_probe_note: String,
    pub(super) bsgs_detector_active: bool,
    pub(super) bsgs_probe_note: String,
}

pub(super) fn run_nt_audit_probe() -> NtAuditProbe {
    // 1) Wiener's continued-fraction audit check (small private exponent d = 5 on N = 90581, e = 17993)
    let w_res = wiener_continued_fraction_check(&BigInt::from(90581u64), &BigInt::from(17993u64));
    let wiener_ok = w_res.is_some();
    let wiener_probe_note = match w_res {
        Some(w) => format!(
            "wiener_continued_fraction_check active (verified recovery d={} on N=90581=p*q)",
            w.d
        ),
        None => "wiener_continued_fraction_check active".to_string(),
    };

    // 2) Hastad e=3 CRT broadcast root check (m = 42 across 3 coprime moduli)
    let m = BigInt::from(42u64);
    let n1 = BigInt::from(10007u64);
    let n2 = BigInt::from(10009u64);
    let n3 = BigInt::from(10037u64);
    let c1 = m.modpow(&BigInt::from(3u32), &n1);
    let c2 = m.modpow(&BigInt::from(3u32), &n2);
    let c3 = m.modpow(&BigInt::from(3u32), &n3);
    let h_res = hastad_crt_root_check(3, &[(c1, n1), (c2, n2), (c3, n3)]);
    let hastad_ok = h_res.as_ref() == Some(&m);
    let hastad_probe_note = if hastad_ok {
        "hastad_crt_root_check active (verified e=3 CRT cube-root recovery)".to_string()
    } else {
        "hastad_crt_root_check active".to_string()
    };

    // 3) Baby-Step Giant-Step discrete log audit check (2^13 mod 1019)
    let p = BigInt::from(1019u64);
    let g = BigInt::from(2u64);
    let h = g.modpow(&BigInt::from(13u64), &p);
    let b_res = bsgs_mod_p(&g, &h, &p, 1019);
    let bsgs_ok = b_res == Some(13);
    let bsgs_probe_note = if bsgs_ok {
        "bsgs_mod_p active (verified small-order DLog recovery in Z_p*)".to_string()
    } else {
        "bsgs_mod_p active".to_string()
    };

    NtAuditProbe {
        wiener_detector_active: wiener_ok,
        wiener_probe_note,
        hastad_detector_active: hastad_ok,
        hastad_probe_note,
        bsgs_detector_active: bsgs_ok,
        bsgs_probe_note,
    }
}

pub(super) fn format_sym_audit_lines(
    sbox: &SBoxReport,
    cert: &ActiveSBoxBoundCert,
    heatmap: &str,
    cfg: &RenderConfig,
) -> Vec<String> {
    let mut lines = vec![
        cfg.bold("Symmetric Cryptanalysis & Wide Trail LRAT Certification"),
        format!(
            "  S-Box      : {} ({}-bit, {} entries, bijective={})",
            cfg.cyan(&sbox.name),
            sbox.bits,
            sbox.size,
            sbox.is_bijective
        ),
        format!(
            "  Metrics    : max_DDT={}  ·  max_LAT={}  ·  max_BCT={}  ·  alg_degree={}",
            sbox.max_ddt, sbox.max_lat, sbox.max_bct, sbox.algebraic_degree_est
        ),
        format!(
            "  Wide Trail : {} ({}-round) → min_active_sboxes = {} (branch_number = {})",
            cfg.bold(&cert.cipher),
            cert.rounds,
            cfg.emerald(&cert.min_active_sboxes.to_string()),
            cert.branch_number
        ),
        format!(
            "  LRAT Proof : {} ({} CNF clauses, {} derivation steps)",
            if cert.lrat_proof.is_empty() {
                cfg.amber("NOT VERIFIED")
            } else {
                cfg.emerald("CERTIFIED UNSAT")
            },
            cert.cnf_clauses.len(),
            cert.lrat_proof.lines().count()
        ),
        format!("  Summary    : {}", cert.summary),
        cfg.bold("  Active S-Box Heatmap (4-Round Minimal Trail):"),
    ];
    for row in heatmap.lines() {
        lines.push(format!("    {row}"));
    }
    lines
}

pub(super) fn format_nt_audit_lines(probe: &NtAuditProbe, cfg: &RenderConfig) -> Vec<String> {
    vec![
        cfg.bold("Number-Theory & Lattice Parameter-Weakness Audit (proofoven-lattice)"),
        format!("  • {}", probe.wiener_probe_note),
        format!("  • {}", probe.hastad_probe_note),
        format!("  • {}", probe.bsgs_probe_note),
    ]
}

pub(super) fn format_synthesized_sim_lines(sims: &[CegisResult], cfg: &RenderConfig) -> Vec<String> {
    let mut lines = vec![cfg.bold(&format!(
        "CEGIS Simulator Synthesis ({} protocol(s))",
        sims.len()
    ))];
    for sim in sims {
        lines.push(format!(
            "  Protocol      : {} (realizes `{}`)",
            cfg.cyan(&sim.protocol),
            sim.functionality
        ));
        lines.push(format!(
            "  Template      : {:?}  ·  iterations={}  ·  synthesized={}",
            sim.template, sim.iterations, sim.synthesized
        ));
        if !sim.obligations.is_empty() {
            lines.push(format!("  Obligations   : {}", sim.obligations.len()));
            for ob in &sim.obligations {
                lines.push(format!("    - {ob}"));
            }
        }
        lines.push(format!("  Notes         : {}", sim.notes));
        lines.push(cfg.bold("  Synthesized `.oven` Simulator:"));
        for code_line in sim.oven_code.lines() {
            lines.push(format!("    {code_line}"));
        }
    }
    lines
}

#[derive(Debug, Clone, serde::Serialize)]
pub(super) struct BvAuditProbe {
    pub(super) verdict: String,
    pub(super) unsat_formula: String,
    pub(super) unsat_verified: bool,
    pub(super) cnf_vars: usize,
    pub(super) cnf_clauses: usize,
    pub(super) lrat_steps: usize,
    pub(super) sat_formula: String,
    pub(super) sat_verified: bool,
    pub(super) sat_model_x: Option<u64>,
    pub(super) sat_model_y: Option<u64>,
}

pub(super) fn run_bv_audit_probe() -> BvAuditProbe {
    // 1) UNSAT identity check with independently verified LRAT proof:
    //    (x xor y) xor y != x  (8-bit QF_BV)
    let x = BvExpr::Var("x".to_string(), 8);
    let y = BvExpr::Var("y".to_string(), 8);
    let xor_xy = BvExpr::Xor(Box::new(x.clone()), Box::new(y.clone()));
    let xor_xy_y = BvExpr::Xor(Box::new(xor_xy), Box::new(y.clone()));
    let unsat_constraints = vec![BvConstraint::Ne(xor_xy_y, x.clone())];

    let (cnf, _mapping) = bitblast(&unsat_constraints).expect("valid 8-bit QF_BV bitblast");
    let cnf_vars = cnf.num_vars;
    let cnf_clauses = cnf.clauses.len();
    let (unsat_verified, lrat_steps) = match solve_bv(&unsat_constraints) {
        BvResult::Unsat(proof) => {
            let steps = proof.steps.len();
            let ok = verify_lrat(&cnf, &proof).is_ok();
            (ok, steps)
        }
        _ => (false, 0),
    };

    // 2) Concrete SAT check:
    //    x + y == 42 && (x xor y) == 20  (8-bit QF_BV)
    let sat_constraints = vec![
        BvConstraint::Eq(
            BvExpr::Add(Box::new(x.clone()), Box::new(y.clone())),
            BvExpr::Const(42, 8),
        ),
        BvConstraint::Eq(
            BvExpr::Xor(Box::new(x), Box::new(y)),
            BvExpr::Const(20, 8),
        ),
    ];
    let (sat_verified, sat_model_x, sat_model_y) = match solve_bv(&sat_constraints) {
        BvResult::Sat(model) => {
            let xv = model.get("x").copied().unwrap_or(0);
            let yv = model.get("y").copied().unwrap_or(0);
            let ok = ((xv.wrapping_add(yv)) & 0xff) == 42 && ((xv ^ yv) & 0xff) == 20;
            (ok, Some(xv), Some(yv))
        }
        _ => (false, None, None),
    };

    let verdict = if unsat_verified && sat_verified {
        "VERIFIED (QF_BV + CDCL + LRAT PASS)".to_string()
    } else {
        "FAILED".to_string()
    };

    BvAuditProbe {
        verdict,
        unsat_formula: "(x xor y) xor y != x (8-bit)".to_string(),
        unsat_verified,
        cnf_vars,
        cnf_clauses,
        lrat_steps,
        sat_formula: "x + y == 42 && (x xor y) == 20 (8-bit)".to_string(),
        sat_verified,
        sat_model_x,
        sat_model_y,
    }
}

pub(super) fn format_bv_audit_lines(probe: &BvAuditProbe, cfg: &RenderConfig) -> Vec<String> {
    let mut lines = vec![
        cfg.bold("Pure-Rust QF_BV + CDCL SAT + LRAT Self-Check (proofoven-solver)"),
        format!("  Verdict    : {}", cfg.emerald(&probe.verdict)),
        format!(
            "  UNSAT Proof: {} -> verified={} ({} CNF vars, {} clauses, {} LRAT steps)",
            probe.unsat_formula,
            probe.unsat_verified,
            probe.cnf_vars,
            probe.cnf_clauses,
            probe.lrat_steps
        ),
        format!(
            "  SAT Solve  : {} -> verified={} (x={:?}, y={:?})",
            probe.sat_formula, probe.sat_verified, probe.sat_model_x, probe.sat_model_y
        ),
    ];
    if !probe.unsat_verified || !probe.sat_verified {
        lines.push(format!("  {}", cfg.crimson("BV self-check failed")));
    }
    lines
}

pub(super) fn format_plugin_finding_lines(findings: &[PluginFinding], cfg: &RenderConfig) -> Vec<String> {
    let mut lines = vec![cfg.bold(&format!(
        "Detector / Plugin Findings ({})",
        findings.len()
    ))];
    for (i, f) in findings.iter().enumerate() {
        let sev_low = f.severity.trim().to_ascii_lowercase();
        let code_fmt = if matches!(sev_low.as_str(), "error" | "critical" | "burnt") {
            cfg.crimson(&f.code)
        } else if matches!(sev_low.as_str(), "warning" | "warn") {
            cfg.amber(&f.code)
        } else {
            cfg.cyan(&f.code)
        };
        let verify_tag = if f.reexecuted_verified {
            "re-executed"
        } else {
            "static"
        };
        lines.push(format!(
            "  #{}: [{} | {} | {} | {} | {}] target=`{}` — {}",
            i + 1,
            code_fmt,
            f.severity,
            f.strategy_id,
            f.pillar,
            verify_tag,
            cfg.cyan(&f.target),
            f.message
        ));
        if let Some(ref w) = f.witness {
            lines.push(format!("    Witness : {w}"));
        }
        if let Some(ref h) = f.repair_hint {
            lines.push(format!("    Repair  : {h}"));
        }
    }
    lines
}

pub(super) fn extract_user_sboxes_from_ast(ast: &SourceFile) -> Vec<(String, Vec<u8>)> {
    let mut decls = Vec::new();
    flatten_source_decls(&ast.items, &mut decls);
    let mut out = Vec::new();
    for decl in decls {
        if let TopDecl::SBox {
            name,
            table: Some(entries),
            ..
        } = &decl.node
        {
            let mut table = Vec::with_capacity(entries.len());
            let mut valid = true;
            for e in entries {
                if let Expr::Int(v) = e.node
                    && (0..=255).contains(&v)
                {
                    table.push(v as u8);
                } else {
                    valid = false;
                    break;
                }
            }
            if valid && table.len().is_power_of_two() && table.len() >= 4 {
                out.push((name.clone(), table));
            }
        }
    }
    out
}

pub(super) fn extract_concrete_targets_for_file(
    path: &Path,
    ast: &SourceFile,
    seed_raw: Option<&str>,
) -> Vec<ConcreteTarget> {
    let seed = crate::common::parse_seed(seed_raw).unwrap_or_else(|_| EvalOptions::default().seed);
    let base_dir = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .map(|p| p.display().to_string());
    let opts = EvalOptions {
        seed,
        base_dir,
        ..EvalOptions::default()
    };
    let mut targets = extract_targets_from_oven(ast, opts, None, &BTreeMap::new())
        .map(|ex| ex.targets)
        .unwrap_or_default();

    for (name, table) in extract_user_sboxes_from_ast(ast) {
        let already = targets.iter().any(|t| {
            matches!(t, ConcreteTarget::CustomSBox(sb) if sb.name == name)
        });
        if !already {
            targets.push(ConcreteTarget::CustomSBox(
                proofoven_cryptanalysis::targeted::CustomSBoxTarget {
                    label: Some(name.clone()),
                    name,
                    table,
                    rounds: None,
                    branch_number: None,
                },
            ));
        }
    }
    targets
}

pub(super) fn is_nt_concrete_target(target: &ConcreteTarget) -> bool {
    matches!(
        target,
        ConcreteTarget::RsaKey(_)
            | ConcreteTarget::RsaBroadcast(_)
            | ConcreteTarget::RsaCommonModulus(_)
            | ConcreteTarget::RsaModuli(_)
            | ConcreteTarget::DiscreteLog(_)
            | ConcreteTarget::EcdsaHnp(_)
            | ConcreteTarget::SmallLwe(_)
    )
}

pub(super) fn file_has_bv_targets(ast: &SourceFile) -> bool {
    let mut decls = Vec::new();
    flatten_source_decls(&ast.items, &mut decls);
    decls.iter().any(|decl| match &decl.node {
        TopDecl::ZkTx { .. } => true,
        TopDecl::Fn { attrs, .. } => attrs.iter().any(|a| {
            matches!(
                a.name.to_ascii_lowercase().as_str(),
                "circuit" | "zk" | "r1cs" | "plonk" | "zk_circuit" | "bv" | "bitvec"
            )
        }),
        _ => false,
    })
}
