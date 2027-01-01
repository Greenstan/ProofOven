//! Tier 2 circuit checks: input-dependent rank drops and quadratic multi-root indeterminacy.

use super::analyze::{PreparedCircuit, Tier1State};
use super::ast_utils::{callee_name, collect_expr_refs};
use super::field_fp::{eval_const_bigint, fp_norm};
use super::fn_constraints::{
    user_fn_constrained_param_indices, user_fn_range_bounded_param_indices,
};
use super::fp_eval::{format_assignment, verify_dual_witnesses};
use super::linear_fp::{parse_linear_fp_expr, LinearForm};
use super::range_helpers::{is_auxiliary_freedom_sound, looks_like_range_fn};
use super::tier2_helpers::{
    extract_quadratic_witness_eq, flatten_mul_factors, is_zero_literal,
    solve_single_linear_form_zero, synthesize_quadratic_dual_witness,
};
use super::witness_synth::fill_other_private_witnesses;
use super::ZkFinding;
use num_bigint::BigInt;
use num_traits::{One, ToPrimitive, Zero};
use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

#[allow(clippy::too_many_arguments)]
pub(super) fn run_tier2_input_rank_drops(
    target: &str,
    public_params: &[String],
    private_params: &[String],
    priv_set: &BTreeSet<&str>,
    pub_set: &BTreeSet<&str>,
    prep: &PreparedCircuit,
    t1: &Tier1State,
    prime: &BigInt,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
    findings: &mut Vec<ZkFinding>,
) -> bool {
    let num_constraints = prep.equations.len();
    let mut has_tier2_finding = false;
    // Tier 2a: Input-triggered rank drop (`w * (pub - c) == 0`, `w * pub == 0`, etc.)
    let mut reported_rank_drops: BTreeSet<(String, String)> = BTreeSet::new();
    for eq in &prep.equations {
        let Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } = eq
        else {
            continue;
        };
        let prod_expr = if is_zero_literal(&rhs.node) {
            &lhs.node
        } else if is_zero_literal(&lhs.node) {
            &rhs.node
        } else {
            continue;
        };

        let mut factors = Vec::new();
        flatten_mul_factors(prod_expr, &mut factors);
        if factors.len() < 2 {
            continue;
        }

        let mut pub_linear_factors: Vec<LinearForm> = Vec::new();
        let mut priv_factor_vars: BTreeSet<String> = BTreeSet::new();

        for fac in &factors {
            let mut refs = BTreeSet::new();
            collect_expr_refs(fac, &mut refs);
            let has_priv = refs.iter().any(|r| priv_set.contains(r.as_str()));
            let has_pub = refs.iter().any(|r| pub_set.contains(r.as_str()));
            if has_priv {
                for r in refs {
                    if priv_set.contains(r.as_str()) {
                        priv_factor_vars.insert(r);
                    }
                }
            } else if has_pub {
                if let Some(lf) = parse_linear_fp_expr(fac, prime) {
                    if !lf.is_constant()
                        && lf.coeffs.keys().all(|k| pub_set.contains(k.as_str()))
                    {
                        pub_linear_factors.push(lf);
                    }
                }
            }
        }

        if pub_linear_factors.is_empty() || priv_factor_vars.is_empty() {
            continue;
        }

        for pf in &pub_linear_factors {
            let Some(trigger_pub) = solve_single_linear_form_zero(pf, prime) else {
                continue;
            };
            let mut pub_env = t1.pub_env.clone().unwrap_or_default();
            for p in public_params {
                pub_env.entry(p.clone()).or_insert_with(BigInt::one);
            }
            for (k, v) in &trigger_pub {
                pub_env.insert(k.clone(), v.clone());
            }
            let trigger_desc = format_assignment(&trigger_pub, prime);

            for w in &priv_factor_vars {
                if !reported_rank_drops.insert((w.clone(), trigger_desc.clone())) {
                    continue;
                }
                let mut fixed1 = BTreeMap::new();
                fixed1.insert(w.clone(), BigInt::zero());
                let w1 = fill_other_private_witnesses(
                    private_params,
                    &prep.linear_forms,
                    &pub_env,
                    &fixed1,
                    prime,
                );

                let mut fixed2 = BTreeMap::new();
                fixed2.insert(w.clone(), BigInt::one());
                let w2 = fill_other_private_witnesses(
                    private_params,
                    &prep.linear_forms,
                    &pub_env,
                    &fixed2,
                    prime,
                );

                if verify_dual_witnesses(
                    &prep.equations,
                    private_params,
                    &pub_env,
                    &w1,
                    &w2,
                    prime,
                    user_fns,
                ) {
                    if is_auxiliary_freedom_sound(
                        public_params,
                        private_params,
                        &prep.equations,
                        w,
                        &trigger_pub,
                        prime,
                    ) {
                        continue;
                    }
                    has_tier2_finding = true;
                    findings.push(ZkFinding {
                        code: "E_ZK_INPUT_RANK_DROP".to_string(),
                        severity: "error".to_string(),
                        target: target.to_string(),
                        witness_var: w.clone(),
                        message: format!(
                            "Input-triggered rank drop on private witness `{w}` in `{target}`: \
                             setting public input ({trigger_desc}) zeros the multiplicative coefficient of `{w}` \
                             (0 == 0 mod {prime}), leaving `{w}` completely unconstrained."
                        ),
                        counterexample: Some(format!(
                            "Verified F_{prime} input rank-drop dual witnesses at public=({}): \
                             w1 = ({}) != w2 = ({}); both satisfy all {num_constraints} constraint(s) with 0 == 0 mod {prime}.",
                            format_assignment(&pub_env, prime),
                            format_assignment(&w1, prime),
                            format_assignment(&w2, prime),
                        )),
                        repair_hint: format!(
                            "Guard the degenerate input branch ({trigger_desc}) with a complete IsZero/inverse gadget \
                             or add an auxiliary constraint pinning `{w}` when ({trigger_desc}) holds."
                        ),
                    });
                }
            }
        }
    }
    has_tier2_finding
}

#[allow(clippy::too_many_arguments)]
pub(super) fn run_tier2_quadratic_multiroot(
    target: &str,
    public_params: &[String],
    private_params: &[String],
    priv_set: &BTreeSet<&str>,
    prep: &PreparedCircuit,
    prime: &BigInt,
    explicit_prime: bool,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
    findings: &mut Vec<ZkFinding>,
) -> bool {
    let num_constraints = prep.equations.len();
    let mut has_tier2_finding = false;
    // Tier 2b: Quadratic multi-root indeterminacy (`w * w == expr` or `w^2 == expr`).
    // Never suppress solely because a vacuous `w >= 0` or dummy `fn range_check -> true`
    // appears; `synthesize_quadratic_dual_witness` checks all actual constraints against (w1, w2).
    let mut reported_quad_vars: BTreeSet<String> = BTreeSet::new();
    for eq in &prep.equations {
        let Some((w, rhs_expr)) = extract_quadratic_witness_eq(eq, priv_set) else {
            continue;
        };
        if !reported_quad_vars.insert(w.clone()) {
            continue;
        }
        let half_field = (prime + BigInt::one()) / BigInt::from(2u32);
        let has_trusted_range_call = prep.equations.iter().any(|e| {
            if let Expr::Call { callee, args, .. } = e {
                let cname = callee_name(&callee.node);
                let lower = cname.to_ascii_lowercase();
                if let Some((params, body)) = user_fns.get(&lower) {
                    let bounded = user_fn_range_bounded_param_indices(
                        params,
                        body,
                        prime,
                        explicit_prime,
                        user_fns,
                    );
                    bounded.iter().any(|(idx, excl_upper)| {
                        excl_upper <= &half_field
                            && args.get(*idx).is_some_and(|a| {
                                let mut refs = BTreeSet::new();
                                collect_expr_refs(&a.value.node, &mut refs);
                                refs.contains(&w)
                            })
                    })
                } else if looks_like_range_fn(&cname) {
                    let first_matches = args.first().is_some_and(|a| {
                        let mut refs = BTreeSet::new();
                        collect_expr_refs(&a.value.node, &mut refs);
                        refs.contains(&w)
                    });
                    if !first_matches {
                        return false;
                    }
                    if let Some(bw_arg) = args.get(1) {
                        if let Some(bw) = eval_const_bigint(&bw_arg.value.node) {
                            if let Some(bits) = bw.to_u32() {
                                if bits <= 512 {
                                    let upper = BigInt::one() << bits;
                                    return upper <= half_field;
                                }
                            }
                            return false;
                        }
                    }
                    true
                } else {
                    false
                }
            } else {
                false
            }
        });
        if has_trusted_range_call {
            continue;
        }

        // Expand user-defined pure range-check calls into concrete `arg < excl_upper`
        // inequalities so `verify_dual_witnesses` can concretely verify loose bounds
        // like `w < 50000` (which allow `w1 = (p-1)/2, w2 = (p+1)/2`) instead of bailing
        // out on an opaque call node.
        let mut eval_equations: Vec<Expr> = Vec::with_capacity(prep.equations.len());
        for e in &prep.equations {
            if let Expr::Call { callee, args, .. } = e {
                let cname = callee_name(&callee.node);
                let lower = cname.to_ascii_lowercase();
                if let Some((params, body)) = user_fns.get(&lower) {
                    let constrained =
                        user_fn_constrained_param_indices(params, body, prime, user_fns);
                    let bounded = user_fn_range_bounded_param_indices(
                        params,
                        body,
                        prime,
                        explicit_prime,
                        user_fns,
                    );
                    if !bounded.is_empty()
                        && constrained.iter().all(|idx| bounded.contains_key(idx))
                    {
                        for (idx, excl_upper) in bounded {
                            if let Some(arg) = args.get(idx) {
                                eval_equations.push(Expr::Binary {
                                    op: BinOp::Lt,
                                    lhs: Box::new(arg.value.clone()),
                                    rhs: Box::new(Spanned::new(
                                        Expr::BigInt(excl_upper.to_string()),
                                        arg.value.span,
                                    )),
                                });
                            }
                        }
                        continue;
                    }
                }
            }
            eval_equations.push(e.clone());
        }

        // Try to synthesize verified dual roots (w1, w2 = p - w1) with w1 != w2 (mod p).
        let mut omitted_unverified_call = false;
        let mut candidate = synthesize_quadratic_dual_witness(
            &w,
            rhs_expr,
            public_params,
            private_params,
            &prep.linear_forms,
            &eval_equations,
            prime,
            user_fns,
        );
        // DS:EXT-GW5-70: An unresolved non-trusted call (e.g. `UnknownMod.range_check(w)`)
        // must NOT suppress `E_ZK_QUADRATIC_MULTIROOT`. Retry without unresolved calls while
        // explicitly noting the omitted call (never pretending the call evaluated to true).
        if candidate.is_none() {
            let filtered: Vec<Expr> = eval_equations
                .iter()
                .filter(|e| match e {
                    Expr::Call { callee, .. } => {
                        let lc = callee_name(&callee.node).to_ascii_lowercase();
                        user_fns.contains_key(&lc)
                    }
                    _ => true,
                })
                .cloned()
                .collect();
            if filtered.len() < eval_equations.len() {
                candidate = synthesize_quadratic_dual_witness(
                    &w,
                    rhs_expr,
                    public_params,
                    private_params,
                    &prep.linear_forms,
                    &filtered,
                    prime,
                    user_fns,
                );
                omitted_unverified_call = candidate.is_some();
            }
        }

        if let Some((pub_env, w1, w2, sq_val)) = candidate {
            has_tier2_finding = true;
            let w1_val = fp_norm(&w1[&w], prime);
            let w2_val = fp_norm(&w2[&w], prime);
            let pub_prefix = if pub_env.is_empty() {
                String::new()
            } else {
                format!(" at public=({})", format_assignment(&pub_env, prime))
            };
            let unverified_note = if omitted_unverified_call {
                " (unresolved external call was not trusted as a range check)"
            } else {
                ""
            };
            findings.push(ZkFinding {
                code: "E_ZK_QUADRATIC_MULTIROOT".to_string(),
                severity: "error".to_string(),
                target: target.to_string(),
                witness_var: w.clone(),
                message: format!(
                    "Quadratic multi-root indeterminacy on private witness `{w}` in `{target}`: \
                     `{w}^2 == rhs` admits both `{w} = {w1_val}` and `{w} = {w2_val}` (p - {w1_val}) mod {prime} \
                     with no sign/range check pinning a unique root.{unverified_note}"
                ),
                counterexample: Some(format!(
                    "Verified F_{prime} quadratic multi-root dual witnesses{pub_prefix}: \
                     w1 = ({}) != w2 = ({}) [p - {w1_val}]; both satisfy {w}^2 == {sq_val} (mod {prime}) \
                     and all {num_constraints} constraint(s).",
                    format_assignment(&w1, prime),
                    format_assignment(&w2, prime),
                )),
                repair_hint: format!(
                    "Pin a canonical sign/half-field root for `{w}` with a range check (e.g. `0 <= {w}` and `{w} <= (p - 1) / 2`) or canonical parity bit."
                ),
            });
        }
    }
    has_tier2_finding
}
