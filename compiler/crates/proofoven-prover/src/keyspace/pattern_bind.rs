//! Pattern destructuring and binding for samples, assignments, and match arms.

use std::collections::BTreeSet;

use proofoven_syntax::{Expr, Pattern, TypeExpr};

use super::entropy_val::{
    cap_by_width, make_source_entropy, slice_entropy_val, EntropyEnv, EntropyVal,
};
use super::expr_entropy::expr_entropy_val;
use super::type_dist::{dist_bits, eval_type_bits_with_aliases};
use super::{FnDefs, NumericEnv, TypeAliasEnv, MAX_CONST_BITS};

pub(super) fn collect_pattern_idents(pattern: &Pattern, out: &mut BTreeSet<String>) {
    match pattern {
        Pattern::Ident(name) => {
            out.insert(name.clone());
        }
        Pattern::Tuple(pats) => {
            for p in pats {
                collect_pattern_idents(p, out);
            }
        }
        Pattern::Constructor { args, .. } => {
            for p in args {
                collect_pattern_idents(p, out);
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn bind_match_pattern_from_val(
    pattern: &Pattern,
    scrutinee_expr: &Expr,
    ev: Option<&EntropyVal>,
    entropy: &mut EntropyEnv,
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
    fn_defs: &FnDefs,
    depth: usize,
) {
    match pattern {
        Pattern::Ident(var) => match ev {
            Some(val) => {
                entropy.insert(var.clone(), val.clone());
            }
            None => {
                entropy.remove(var);
            }
        },
        Pattern::Wildcard | Pattern::Literal(_) => {}
        Pattern::Tuple(pats) => {
            if let Some(val) = ev
                && let Some(elems) = &val.tuple_elems
                && elems.len() == pats.len()
            {
                for (p, el) in pats.iter().zip(elems.iter()) {
                    bind_match_pattern_from_val(
                        p,
                        scrutinee_expr,
                        Some(el),
                        entropy,
                        env,
                        aliases,
                        fn_defs,
                        depth,
                    );
                }
            } else if let Expr::Tuple(es) = scrutinee_expr
                && es.len() == pats.len()
            {
                for (p, e) in pats.iter().zip(es.iter()) {
                    let sub_ev = expr_entropy_val(&e.node, entropy, env, aliases, fn_defs, depth);
                    bind_match_pattern_from_val(
                        p,
                        &e.node,
                        sub_ev.as_ref(),
                        entropy,
                        env,
                        aliases,
                        fn_defs,
                        depth,
                    );
                }
            } else {
                for p in pats {
                    bind_match_pattern_from_val(
                        p,
                        scrutinee_expr,
                        ev,
                        entropy,
                        env,
                        aliases,
                        fn_defs,
                        depth,
                    );
                }
            }
        }
        Pattern::Constructor { args, .. } => {
            if let Expr::Call { args: call_args, .. } = scrutinee_expr
                && call_args.len() == args.len()
            {
                for (p, ca) in args.iter().zip(call_args.iter()) {
                    let sub_ev =
                        expr_entropy_val(&ca.value.node, entropy, env, aliases, fn_defs, depth);
                    bind_match_pattern_from_val(
                        p,
                        &ca.value.node,
                        sub_ev.as_ref().or(ev),
                        entropy,
                        env,
                        aliases,
                        fn_defs,
                        depth,
                    );
                }
            } else {
                for p in args {
                    bind_match_pattern_from_val(
                        p,
                        scrutinee_expr,
                        ev,
                        entropy,
                        env,
                        aliases,
                        fn_defs,
                        depth,
                    );
                }
            }
        }
        Pattern::Index { .. } | Pattern::Field { .. } | Pattern::Place { .. } => {}
    }
}

pub(super) fn restore_pattern_scoped_vars(
    arm_env: &mut EntropyEnv,
    outer: &EntropyEnv,
    pat_vars: &BTreeSet<String>,
) {
    for v in pat_vars {
        match outer.get(v) {
            Some(prev) => {
                arm_env.insert(v.clone(), prev.clone());
            }
            None => {
                arm_env.remove(v);
            }
        }
    }
}


fn bind_shared_sample_pattern(
    pattern: &Pattern,
    ev: &EntropyVal,
    entropy: &mut EntropyEnv,
) {
    match pattern {
        Pattern::Ident(name) => {
            entropy.insert(name.clone(), ev.clone());
        }
        Pattern::Tuple(pats) => {
            for p in pats {
                bind_shared_sample_pattern(p, ev, entropy);
            }
        }
        _ => {}
    }
}

pub(super) fn record_sample_pattern(
    pattern: &Pattern,
    dist: &Expr,
    env: &NumericEnv,
    ns: &str,
    next_sample_id: &mut usize,
    entropy: &mut EntropyEnv,
) {
    match pattern {
        Pattern::Ident(name) => {
            if let Some(bits) = dist_bits(dist, env) {
                let id = *next_sample_id;
                *next_sample_id += 1;
                let src_key = format!("{ns}sample#{id}");
                entropy.insert(
                    name.clone(),
                    make_source_entropy(src_key.clone(), bits, Some(src_key)),
                );
            } else {
                entropy.remove(name);
            }
        }
        Pattern::Tuple(pats) => {
            if let Expr::Tuple(ds) = dist
                && ds.len() == pats.len()
            {
                for (p, d) in pats.iter().zip(ds.iter()) {
                    record_sample_pattern(p, &d.node, env, ns, next_sample_id, entropy);
                }
            } else if let Some(bits) = dist_bits(dist, env) {
                // H2: Unpacking a non-tuple distribution `(a, b) <-$ Bits(16)` shares ONE
                // sample#id across all bound elements so `a || b` never double-counts entropy.
                let id = *next_sample_id;
                *next_sample_id += 1;
                let src_key = format!("{ns}sample#{id}");
                let shared = make_source_entropy(src_key.clone(), bits, Some(src_key));
                for p in pats {
                    bind_shared_sample_pattern(p, &shared, entropy);
                }
            } else {
                for p in pats {
                    record_sample_pattern(p, dist, env, ns, next_sample_id, entropy);
                }
            }
        }
        _ => {}
    }
}

fn bind_tuple_pattern_from_val(
    pattern: &Pattern,
    ev: &EntropyVal,
    entropy: &mut EntropyEnv,
) {
    match pattern {
        Pattern::Ident(var) => {
            entropy.insert(var.clone(), ev.clone());
        }
        Pattern::Tuple(pats) => {
            if let Some(elems) = &ev.tuple_elems
                && elems.len() == pats.len()
            {
                for (p, el) in pats.iter().zip(elems.iter()) {
                    bind_tuple_pattern_from_val(p, el, entropy);
                }
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn record_assign_pattern(
    pattern: &Pattern,
    ty: Option<&TypeExpr>,
    value: &Expr,
    entropy: &mut EntropyEnv,
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
    fn_defs: &FnDefs,
    depth: usize,
) {
    match pattern {
        Pattern::Ident(var) => {
            if let Some(mut ev) = expr_entropy_val(value, entropy, env, aliases, fn_defs, depth) {
                if let Some(t) = ty
                    && let Some(w) = eval_type_bits_with_aliases(t, env, aliases)
                {
                    if ev.max_width.is_some_and(|prev| w < prev) && w.is_finite() && w >= 0.0 {
                        let wu = if w >= (MAX_CONST_BITS as f64) {
                            MAX_CONST_BITS as u64
                        } else {
                            w.round() as u64
                        };
                        let key = ev.expr_key.clone().unwrap_or_default();
                        ev = slice_entropy_val(ev, 0, wu, key);
                    } else {
                        ev.max_width = Some(ev.max_width.map_or(w, |prev| prev.min(w)));
                        ev.bits_upper = cap_by_width(ev.bits_upper, ev.max_width);
                    }
                }
                entropy.insert(var.clone(), ev);
            } else {
                entropy.remove(var);
            }
        }
        Pattern::Tuple(pats) => {
            if let Expr::Tuple(vs) = value
                && vs.len() == pats.len()
            {
                for (p, v) in pats.iter().zip(vs.iter()) {
                    record_assign_pattern(p, None, &v.node, entropy, env, aliases, fn_defs, depth);
                }
            } else if let Some(ev) = expr_entropy_val(value, entropy, env, aliases, fn_defs, depth) {
                bind_tuple_pattern_from_val(pattern, &ev, entropy);
            } else {
                for p in pats {
                    if let Pattern::Ident(var) = p {
                        entropy.remove(var);
                    }
                }
            }
        }
        _ => {}
    }
}
