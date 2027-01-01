use crate::witness::{AccessModel, AttackGoal};
use num_bigint::BigInt;
use proofoven_eval::Value;
use proofoven_ir::TypedIr;
use proofoven_ir::schemes::SchemeInfo;
use proofoven_syntax::{BinOp, Expr, Param, Pattern, Span, Spanned, Stmt};
use std::collections::{BTreeMap, BTreeSet};

use super::ast_helpers::{
    collect_expr_idents,
    collect_stmt_all_idents,
    make_heuristic_witness,
    mod_inv_bigint,
};
use super::driver::ProtoFalsifyResult;
use super::eval_session::{ProbeRng, build_eval_session};
use super::linear_scalar::value_to_scalar_u128;
use super::nonce_slots::{loop_var_only_in_reusable_key_slots, record_any_sampled_value};
use super::replay::collect_stmt_sampled_names;

// ---------------------------------------------------------------------------
// 4. Nonce reuse (structural dataflow, rename-tolerant, manual-round aware)
// ---------------------------------------------------------------------------

pub(super) fn expr_has_additive_term(expr: &Expr, var: &str) -> bool {
    match expr {
        Expr::Binary {
            op: BinOp::Add | BinOp::Sub,
            lhs,
            rhs,
        } => {
            (matches!(&lhs.node, Expr::Ident(s) if s == var)
                && expr_other_idents(&rhs.node, var).next().is_some())
                || (matches!(&rhs.node, Expr::Ident(s) if s == var)
                    && expr_other_idents(&lhs.node, var).next().is_some())
                || expr_has_additive_term(&lhs.node, var)
                || expr_has_additive_term(&rhs.node, var)
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_has_additive_term(&lhs.node, var) || expr_has_additive_term(&rhs.node, var)
        }
        Expr::Unary { expr, .. } => expr_has_additive_term(&expr.node, var),
        _ => false,
    }
}

fn expr_uses_nonce_as_divisor_or_inv(expr: &Expr, nonce: &str) -> bool {
    match expr {
        Expr::Binary {
            op: BinOp::Div,
            rhs,
            ..
        } => matches!(&rhs.node, Expr::Ident(s) if s == nonce),
        Expr::Call { callee, args, .. } => {
            let cname = match &callee.node {
                Expr::Ident(s) => Some(s.as_str()),
                Expr::Field { field, .. } => Some(field.as_str()),
                _ => None,
            };
            if cname.is_some_and(|n| n.to_ascii_lowercase().contains("inv"))
                && args.iter().any(|a| {
                    matches!(&a.value.node, Expr::Ident(s) if s == nonce)
                })
            {
                return true;
            }
            args.iter().any(|a| expr_uses_nonce_as_divisor_or_inv(&a.value.node, nonce))
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_uses_nonce_as_divisor_or_inv(&lhs.node, nonce)
                || expr_uses_nonce_as_divisor_or_inv(&rhs.node, nonce)
        }
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) => {
            expr_uses_nonce_as_divisor_or_inv(&expr.node, nonce)
        }
        _ => false,
    }
}

pub(super) fn expr_contains_product_of_two_vars(expr: &Expr) -> bool {
    match expr {
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => {
            (matches!(lhs.node, Expr::Ident(_)) && matches!(rhs.node, Expr::Ident(_)))
                || expr_contains_product_of_two_vars(&lhs.node)
                || expr_contains_product_of_two_vars(&rhs.node)
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_contains_product_of_two_vars(&lhs.node)
                || expr_contains_product_of_two_vars(&rhs.node)
        }
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) => {
            expr_contains_product_of_two_vars(&expr.node)
        }
        _ => false,
    }
}

fn expr_other_idents<'a>(
    expr: &'a Expr,
    exclude: &'a str,
) -> Box<dyn Iterator<Item = String> + 'a> {
    let mut set = BTreeSet::new();
    collect_expr_idents(expr, &mut set);
    set.remove(exclude);
    Box::new(set.into_iter())
}

fn expr_modulus(expr: &Expr) -> Option<u128> {
    match expr {
        Expr::Binary {
            op: BinOp::Mod,
            rhs,
            ..
        } => match &rhs.node {
            Expr::Int(m) if *m > 1 => Some(*m as u128),
            _ => expr_modulus(&rhs.node),
        },
        Expr::Binary { lhs, rhs, .. } => expr_modulus(&lhs.node).or_else(|| expr_modulus(&rhs.node)),
        _ => None,
    }
}

fn parse_linear_form(
    expr: &Expr,
    modulus: &BigInt,
    coeffs: &mut BTreeMap<String, BigInt>,
) -> Option<()> {
    use num_integer::Integer;
    use num_traits::Zero;
    match expr {
        Expr::Int(n) if *n >= 0 => Some(()),
        Expr::Ident(s) => {
            let cur = coeffs.entry(s.clone()).or_insert_with(BigInt::zero);
            *cur = (&*cur + BigInt::from(1u32)).mod_floor(modulus);
            Some(())
        }
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Mod => parse_linear_form(&lhs.node, modulus, coeffs),
            BinOp::Add => {
                parse_linear_form(&lhs.node, modulus, coeffs)?;
                parse_linear_form(&rhs.node, modulus, coeffs)
            }
            BinOp::Sub => {
                parse_linear_form(&lhs.node, modulus, coeffs)?;
                let mut sub = BTreeMap::new();
                parse_linear_form(&rhs.node, modulus, &mut sub)?;
                for (k, v) in sub {
                    let cur = coeffs.entry(k).or_insert_with(BigInt::zero);
                    *cur = (&*cur - v).mod_floor(modulus);
                }
                Some(())
            }
            BinOp::Mul => match (&lhs.node, &rhs.node) {
                (Expr::Int(c), _) if *c >= 0 => {
                    let cb = BigInt::from(*c);
                    let mut sub = BTreeMap::new();
                    parse_linear_form(&rhs.node, modulus, &mut sub)?;
                    for (k, v) in sub {
                        coeffs.insert(k, (v * &cb).mod_floor(modulus));
                    }
                    Some(())
                }
                (_, Expr::Int(c)) if *c >= 0 => {
                    let cb = BigInt::from(*c);
                    let mut sub = BTreeMap::new();
                    parse_linear_form(&lhs.node, modulus, &mut sub)?;
                    for (k, v) in sub {
                        coeffs.insert(k, (v * &cb).mod_floor(modulus));
                    }
                    Some(())
                }
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

fn nonce_algebra_key_recovery(
    ir: &TypedIr,
    fn_name: &str,
    params: &[Param],
    uses: &[(Span, String, &Expr)],
    nonce: &str,
    modulus: u128,
    seed: u64,
) -> Option<String> {
    use num_integer::Integer;
    use num_traits::Zero;
    let modulus_bi = BigInt::from(modulus);
    if modulus_bi <= BigInt::from(1u32) {
        return None;
    }
    // Extract linear equations out = sum c_i * x_i (mod m) for each response use.
    let mut equations = Vec::new();
    for (sp, _lhs, rhs) in uses {
        let mut coeffs = BTreeMap::new();
        parse_linear_form(rhs, &modulus_bi, &mut coeffs)?;
        equations.push((*sp, coeffs));
    }
    if equations.len() < 2 {
        return None;
    }
    // Find a shared secret variable (besides the nonce) present in >= 2 equations
    // with different coefficients and solve the elimination.
    let mut shared = BTreeSet::new();
    for (_, c) in &equations {
        for k in c.keys() {
            if k != nonce {
                shared.insert(k.clone());
            }
        }
    }
    let mut secret_var = None;
    for cand in &shared {
        let vals: BTreeSet<&BigInt> = equations
            .iter()
            .filter_map(|(_, c)| c.get(cand))
            .collect();
        if vals.len() >= 2 {
            secret_var = Some(cand.clone());
            break;
        }
    }
    let secret_var = secret_var?;
    let a0 = equations[0].1.get(nonce)?;
    let s0 = equations[0].1.get(&secret_var)?;
    let a1 = equations[1].1.get(nonce)?;
    let s1 = equations[1].1.get(&secret_var)?;
    if (a0 - a1).mod_floor(&modulus_bi) != BigInt::zero() {
        return None;
    }
    let denom = (s0 - s1).mod_floor(&modulus_bi);
    let denom_inv = mod_inv_bigint(&denom, &modulus_bi)?;
    // Evaluate the user function with one random secret value to obtain actual
    // observed outputs, then run the elimination solver on those outputs.
    let mut rng = ProbeRng::new(seed ^ 0x0000_5EED_CAFE);
    let max_secret = (modulus - 1).min((i128::MAX as u128) - 1).max(1);
    let secret_input = 1 + (rng.next() as u128 % max_secret);
    let secret_bi = BigInt::from(secret_input);
    let mut session = build_eval_session(&ir.ast, seed);
    if !session.has_callable(fn_name) {
        return None;
    }
    let mut args = Vec::new();
    for p in params {
        let val = if p.name == secret_var {
            Value::Int(secret_input as i128)
        } else if p.name == nonce {
            Value::Int(7)
        } else {
            Value::Int(1)
        };
        args.push(val);
    }
    let out = session.call_fn(fn_name, args).ok()?;
    let vals: Vec<u128> = match &out {
        Value::Tuple(xs) => xs.iter().filter_map(value_to_scalar_u128).collect(),
        Value::List(xs) => xs.iter().filter_map(value_to_scalar_u128).collect(),
        _ => return None,
    };
    if vals.len() < 2 {
        return None;
    }
    let y0 = BigInt::from(vals[0]).mod_floor(&modulus_bi);
    let y1 = BigInt::from(vals[1]).mod_floor(&modulus_bi);
    let diff = (&y0 - &y1).mod_floor(&modulus_bi);
    let recovered = (&diff * &denom_inv).mod_floor(&modulus_bi);
    if recovered != secret_bi {
        return None;
    }
    Some(format!(
        "Executed `{fn_name}` with random secret={secret_input} (mod {modulus}) -> observed outputs ({y0}, {y1}); solved elimination on actual equations ({s0}-{s1})*x = {diff} (mod {modulus}) -> recovered secret={recovered} (matches input; nonce coefficient eliminated: {a0}/{a1})."
    ))
}

pub(super) fn build_scheme_info_map(ir: &TypedIr) -> BTreeMap<String, SchemeInfo> {
    let mut map: BTreeMap<String, SchemeInfo> = BTreeMap::new();
    let mut bare_counts: BTreeMap<String, usize> = BTreeMap::new();
    for s in &ir.schemes {
        *bare_counts.entry(s.name.clone()).or_insert(0) += 1;
        map.insert(s.qualified_name.clone(), s.clone());
    }
    for s in &ir.schemes {
        if bare_counts.get(&s.name).copied() == Some(1) && !map.contains_key(&s.name) {
            map.insert(s.name.clone(), s.clone());
        }
    }
    map
}

pub(super) fn detect_nonce_reuse_in_fn(
    fn_name: &str,
    params: &[Param],
    body: &[Spanned<Stmt>],
    fallback_span: Span,
    ir: Option<&TypedIr>,
    seed: u64,
    key_param_slots: &BTreeMap<String, Option<usize>>,
    schemes: &BTreeMap<String, SchemeInfo>,
    out: &mut ProtoFalsifyResult,
) {
    // 1. Loop-hoisted sampled values reused inside a loop (structural, any name).
    let mut loop_sampled_outside: BTreeMap<String, Span> = BTreeMap::new();
    for st in body {
        match &st.node {
            Stmt::For { body: lb, .. } | Stmt::While { body: lb, .. } | Stmt::Loop { body: lb } => {
                let mut used = BTreeSet::new();
                let mut resampled = BTreeSet::new();
                for s in lb {
                    collect_stmt_all_idents(&s.node, &mut used);
                    collect_stmt_sampled_names(&s.node, &mut resampled);
                }
                for (n, sp) in &loop_sampled_outside {
                    if used.contains(n) && !resampled.contains(n) {
                        if loop_var_only_in_reusable_key_slots(n, lb, key_param_slots, schemes) {
                            continue;
                        }
                        let summary = format!(
                            "Sampled value `{n}` in function `{fn_name}` is defined outside the loop (line {}) and reused across loop iterations without resampling.",
                            sp.line
                        );
                        let trace = vec![
                            format!("`{n}` sampled at line {}", sp.line),
                            format!("Loop body uses `{n}` and never resamples it"),
                        ];
                        out.witnesses.push(make_heuristic_witness(
                            "NONCE-REUSE",
                            "NonceReuse",
                            fn_name,
                            st.span,
                            summary,
                            trace,
                            AttackGoal::KeyRecovery,
                            AccessModel::PassiveTranscript,
                            vec![
                                "Sample fresh ephemeral randomness inside each iteration of the loop.".to_string(),
                                "Never hoist a nonce/randomness value outside a signing/encryption loop.".to_string(),
                            ],
                        ));
                    }
                }
            }
            _ => {
                record_any_sampled_value(&st.node, st.span, &mut loop_sampled_outside);
            }
        }
    }

    // 2. Straight-line reuse: any assigned/sampled value used additively alongside a
    // shared secret in >= 2 distinct response equations.
    let mut assigned_values: BTreeMap<String, (Span, bool)> = BTreeMap::new();
    let mut mutated: BTreeSet<String> = BTreeSet::new();
    let mut assigns: Vec<(Span, String, &Expr)> = Vec::new();
    for st in body {
        if let Stmt::Assign {
            pattern: Pattern::Ident(lhs),
            value,
            ..
        } = &st.node
        {
            if matches!(
                value.node,
                Expr::Int(_) | Expr::Str(_) | Expr::HexBytes(_) | Expr::Bits { .. } | Expr::InlineSample(_)
            ) {
                assigned_values.entry(lhs.clone()).or_insert((st.span, true));
            } else if assigned_values.contains_key(lhs) {
                mutated.insert(lhs.clone());
            }
            assigns.push((st.span, lhs.clone(), &value.node));
        } else if let Stmt::Sample {
            pattern: Pattern::Ident(lhs),
            ..
        } = &st.node
        {
            assigned_values.entry(lhs.clone()).or_insert((st.span, true));
        }
    }
    let mut reported = BTreeSet::new();
    for (nonce, (def_span, _)) in &assigned_values {
        if mutated.contains(nonce) || !reported.insert(nonce.clone()) {
            continue;
        }
        let mut uses: Vec<(Span, String, &Expr)> = Vec::new();
        for (sp, lhs, rhs) in &assigns {
            if lhs == nonce {
                continue;
            }
            if expr_has_additive_term(rhs, nonce)
                || expr_uses_nonce_as_divisor_or_inv(rhs, nonce)
            {
                uses.push((*sp, lhs.clone(), *rhs));
            }
        }
        if uses.len() < 2 {
            continue;
        }
        // Require a shared other variable across uses (the secret key).
        let mut common_others: Option<BTreeSet<String>> = None;
        for (_, _, rhs) in &uses {
            let others: BTreeSet<String> = expr_other_idents(rhs, nonce).collect();
            common_others = Some(match common_others {
                None => others,
                Some(prev) => prev.intersection(&others).cloned().collect(),
            });
        }
        if common_others.is_none_or(|s| s.is_empty()) {
            continue;
        }
        let modulus = uses.iter().find_map(|(_, _, rhs)| expr_modulus(rhs));
        let computed = match (ir, modulus) {
            (Some(ir), Some(m)) => nonce_algebra_key_recovery(
                ir, fn_name, params, &uses, nonce, m, seed,
            ),
            _ => None,
        };
        let summary = format!(
            "Value `{nonce}` in function `{fn_name}` (line {}) is reused across {} response equations with a shared secret operand.",
            def_span.line,
            uses.len()
        );
        let mut trace = vec![format!(
            "Structural dataflow: `{nonce}` appears in {} distinct additive response equations (lines {:?})",
            uses.len(),
            uses.iter().map(|(s, _, _)| s.line).collect::<Vec<_>>()
        )];
        if let Some(note) = computed {
            trace.push(note);
        }
        out.witnesses.push(make_heuristic_witness(
            "NONCE-REUSE",
            "NonceReuse",
            fn_name,
            if uses[1].0.line > 0 {
                uses[1].0
            } else {
                fallback_span
            },
            summary,
            trace,
            AttackGoal::KeyRecovery,
            AccessModel::PassiveTranscript,
            vec![
                "Sample a fresh independent nonce inside every signature/encryption operation.".to_string(),
                "Never reuse a nonce with the same algebraic role across two outputs.".to_string(),
            ],
        ));
    }

    // 3. Common bug class: a constant/sampled value used in >=2 commitment-like
    // exponent/multiplication operations (e.g. g^r twice across signing rounds).
    for (nonce, (def_span, _)) in &assigned_values {
        if mutated.contains(nonce) || reported.contains(nonce) {
            continue;
        }
        let mut pow_uses = 0usize;
        for (_, _, rhs) in &assigns {
            if matches!(rhs, Expr::Binary { op: BinOp::Pow, rhs, .. } if matches!(&rhs.node, Expr::Ident(s) if s == nonce))
            {
                pow_uses += 1;
            }
        }
        if pow_uses >= 2 {
            reported.insert(nonce.clone());
            let summary = format!(
                "Value `{nonce}` in function `{fn_name}` (line {}) is reused in {pow_uses} exponentiation commitments.",
                def_span.line
            );
            out.witnesses.push(make_heuristic_witness(
                "NONCE-REUSE",
                "NonceReuse",
                fn_name,
                if def_span.line > 0 { *def_span } else { fallback_span },
                summary,
                vec![format!("Structural scan found {pow_uses} exponentiation uses of `{nonce}`")],
                AttackGoal::KeyRecovery,
                AccessModel::PassiveTranscript,
                vec!["Sample a fresh nonce per commitment/signature.".to_string()],
            ));
        }
    }
}

