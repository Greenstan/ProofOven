use std::collections::{BTreeMap, BTreeSet};

use super::canon_ir::{CanonBinOp, CanonExpr, CanonUnaryOp};
use super::deep_crypto::{DeepCryptoBinOp, DeepCryptoConst, DeepCryptoExpr, DeepCryptoUnOp};
use super::file_context::FileLowerContext;
use super::sexp::collides_with_builtin_crypto_head;
use super::to_crypto_loop::is_group_crypto_expr_with_vars;

// ============================================================================
// 5. Semantic Lowering into Deep `CryptoExpr` + Lean 4 `StatePkg`/`PRHL`
// ============================================================================

/// Lower a `CanonExpr` into a deep-embedded `DeepCryptoExpr`.
pub fn lower_canon_expr_to_crypto_expr(expr: &CanonExpr) -> DeepCryptoExpr {
    let empty_set = BTreeSet::new();
    let default_ctx = FileLowerContext::default();
    lower_canon_expr_to_crypto_expr_env(
        expr,
        &BTreeMap::new(),
        &empty_set,
        &empty_set,
        &default_ctx,
    )
}

pub(super) fn lower_canon_expr_to_crypto_expr_env(
    expr: &CanonExpr,
    var_types: &BTreeMap<String, String>,
    group_vars: &BTreeSet<String>,
    non_group_vars: &BTreeSet<String>,
    file_ctx: &FileLowerContext,
) -> DeepCryptoExpr {
    match expr {
        CanonExpr::Int(0) => DeepCryptoExpr::Const(DeepCryptoConst::Zero),
        CanonExpr::Int(1) => DeepCryptoExpr::Const(DeepCryptoConst::One),
        // W1-P2-22: Never truncate `i128` via `as u64`! Values outside `0..=u64::MAX` (or
        // negative values whose magnitude exceeds `u64::MAX`) emit lossless `$bigint$<n>`.
        CanonExpr::Int(n) if *n > 1 && *n <= u64::MAX as i128 => {
            DeepCryptoExpr::Const(DeepCryptoConst::Nat(*n as u64))
        }
        CanonExpr::Int(n) if *n < 0 && n.unsigned_abs() <= u64::MAX as u128 => {
            let mag = if *n == -1 {
                DeepCryptoExpr::Const(DeepCryptoConst::One)
            } else {
                DeepCryptoExpr::Const(DeepCryptoConst::Nat(n.unsigned_abs() as u64))
            };
            DeepCryptoExpr::UnOp(DeepCryptoUnOp::Neg, Box::new(mag))
        }
        CanonExpr::Int(n) => DeepCryptoExpr::Const(DeepCryptoConst::Sym(format!("$bigint${n}"))),
        CanonExpr::Bool(true) => DeepCryptoExpr::Const(DeepCryptoConst::Sym("$bool$true".to_string())),
        CanonExpr::Bool(false) => DeepCryptoExpr::Const(DeepCryptoConst::Sym("$bool$false".to_string())),
        CanonExpr::Str(s) => DeepCryptoExpr::Const(DeepCryptoConst::Sym(s.clone())),
        CanonExpr::Var(v) => {
            let mapped = var_types.get(v).cloned().unwrap_or_else(|| v.clone());
            DeepCryptoExpr::Var(mapped)
        }
        CanonExpr::Unary { op, expr } => {
            let inner = lower_canon_expr_to_crypto_expr_env(
                expr,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            match op {
                CanonUnaryOp::Neg => DeepCryptoExpr::UnOp(DeepCryptoUnOp::Neg, Box::new(inner)),
                CanonUnaryOp::BitNot => {
                    DeepCryptoExpr::UnOp(DeepCryptoUnOp::BvNot, Box::new(inner))
                }
                // RT3-W1-07: Never conflate logical boolean `not` with bitwise `~` (`BvNot`).
                CanonUnaryOp::Not => DeepCryptoExpr::App("bool_not".to_string(), vec![inner]),
            }
        }
        CanonExpr::Binary { op, lhs, rhs } => {
            let l = lower_canon_expr_to_crypto_expr_env(
                lhs,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            let r = lower_canon_expr_to_crypto_expr_env(
                rhs,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            let cop = match op {
                CanonBinOp::Xor => Some(DeepCryptoBinOp::Xor),
                CanonBinOp::BitAnd => Some(DeepCryptoBinOp::BvAnd),
                CanonBinOp::BitOr => Some(DeepCryptoBinOp::BvOr),
                // RT3-W1-07: Keep logical boolean `and`/`or` distinct from bitwise `&`/`|`.
                CanonBinOp::And | CanonBinOp::Or => None,
                CanonBinOp::Add => Some(DeepCryptoBinOp::ModAdd),
                CanonBinOp::Sub => Some(DeepCryptoBinOp::ModSub),
                CanonBinOp::Mul => {
                    if is_group_crypto_expr_with_vars(&l, group_vars, non_group_vars, file_ctx)
                        || is_group_crypto_expr_with_vars(&r, group_vars, non_group_vars, file_ctx)
                    {
                        Some(DeepCryptoBinOp::Gmul)
                    } else {
                        Some(DeepCryptoBinOp::ModMul)
                    }
                }
                CanonBinOp::Pow => {
                    // G12 (RT-GW1-3, RT-GW1-6): Fail-closed positive group typing! Emit `Gexp` ONLY
                    // when the base is positively known to be a group element (generator,
                    // group expression, or tracked group-typed local/param). Every scalar,
                    // ModInt, integer, struct field, or unknown base lowers to opaque `op_Pow`.
                    if is_group_crypto_expr_with_vars(&l, group_vars, non_group_vars, file_ctx) {
                        Some(DeepCryptoBinOp::Gexp)
                    } else {
                        None
                    }
                }
                CanonBinOp::RotL => Some(DeepCryptoBinOp::Rotl),
                CanonBinOp::RotR => Some(DeepCryptoBinOp::Rotr),
                CanonBinOp::Shl => Some(DeepCryptoBinOp::BvShl),
                CanonBinOp::Shr => Some(DeepCryptoBinOp::BvShr),
                _ => None,
            };
            if let Some(bop) = cop {
                DeepCryptoExpr::BinOp(bop, Box::new(l), Box::new(r))
            } else {
                DeepCryptoExpr::App(format!("op_{op:?}"), vec![l, r])
            }
        }
        CanonExpr::Call { callee, args } => {
            let lowered: Vec<DeepCryptoExpr> = args
                .iter()
                .map(|a| {
                    lower_canon_expr_to_crypto_expr_env(
                        a,
                        var_types,
                        group_vars,
                        non_group_vars,
                        file_ctx,
                    )
                })
                .collect();
            // RT-GW1-7: Never dispatch a call to a builtin cryptographic operator OR emit a
            // native `CryptoLang` grammar head (`(gmul ...)`, `(xor ...)`, `(aead_enc ...)`, ...)
            // when a user-defined `fn`/`sbox` in scope shadows that name!
            if file_ctx.is_user_defined_fn(callee) {
                let app_name = if collides_with_builtin_crypto_head(callee, lowered.len()) {
                    format!("user_fn.{callee}")
                } else {
                    callee.clone()
                };
                return DeepCryptoExpr::App(app_name, lowered);
            }
            let low = callee.to_ascii_lowercase();
            if lowered.len() == 2 {
                match low.as_str() {
                    "xor" => {
                        return DeepCryptoExpr::BinOp(
                            DeepCryptoBinOp::Xor,
                            Box::new(lowered[0].clone()),
                            Box::new(lowered[1].clone()),
                        );
                    }
                    "gmul" => {
                        return DeepCryptoExpr::BinOp(
                            DeepCryptoBinOp::Gmul,
                            Box::new(lowered[0].clone()),
                            Box::new(lowered[1].clone()),
                        );
                    }
                    "gexp" => {
                        return DeepCryptoExpr::BinOp(
                            DeepCryptoBinOp::Gexp,
                            Box::new(lowered[0].clone()),
                            Box::new(lowered[1].clone()),
                        );
                    }
                    "e" | "pairing" => {
                        return DeepCryptoExpr::BinOp(
                            DeepCryptoBinOp::Pairing,
                            Box::new(lowered[0].clone()),
                            Box::new(lowered[1].clone()),
                        );
                    }
                    "h" | "ro" => {
                        return DeepCryptoExpr::BinOp(
                            DeepCryptoBinOp::RoQuery,
                            Box::new(lowered[0].clone()),
                            Box::new(lowered[1].clone()),
                        );
                    }
                    _ => {}
                }
            }
            if lowered.len() == 1 {
                match low.as_str() {
                    "h" | "ro_hash" => {
                        return DeepCryptoExpr::UnOp(
                            DeepCryptoUnOp::RoHash,
                            Box::new(lowered[0].clone()),
                        );
                    }
                    "chop" | "md_chop" => {
                        return DeepCryptoExpr::UnOp(
                            DeepCryptoUnOp::MdChop,
                            Box::new(lowered[0].clone()),
                        );
                    }
                    "ntt" => {
                        return DeepCryptoExpr::UnOp(
                            DeepCryptoUnOp::Ntt,
                            Box::new(lowered[0].clone()),
                        );
                    }
                    "intt" => {
                        return DeepCryptoExpr::UnOp(
                            DeepCryptoUnOp::Intt,
                            Box::new(lowered[0].clone()),
                        );
                    }
                    _ => {}
                }
            }
            DeepCryptoExpr::App(callee.clone(), lowered)
        }
        CanonExpr::Tuple(xs) => {
            // Kimi:RT-1-29: Keep 2-tuples as `pair(a, b)` so existing 2-tuple rules keep working,
            // and encode n-tuples for n != 2 with an explicit arity-tagged operator `$tuple$<n>`
            // so `(x, y, z)` and `(x, (y, z))` NEVER produce identical ASTs!
            let lowered: Vec<DeepCryptoExpr> = xs
                .iter()
                .map(|x| {
                    lower_canon_expr_to_crypto_expr_env(
                        x,
                        var_types,
                        group_vars,
                        non_group_vars,
                        file_ctx,
                    )
                })
                .collect();
            if lowered.len() == 2 {
                DeepCryptoExpr::App("pair".to_string(), lowered)
            } else {
                DeepCryptoExpr::App(format!("$tuple${}", lowered.len()), lowered)
            }
        }
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => DeepCryptoExpr::App(
            "ite".to_string(),
            vec![
                lower_canon_expr_to_crypto_expr_env(
                    cond,
                    var_types,
                    group_vars,
                    non_group_vars,
                    file_ctx,
                ),
                lower_canon_expr_to_crypto_expr_env(
                    then_expr,
                    var_types,
                    group_vars,
                    non_group_vars,
                    file_ctx,
                ),
                lower_canon_expr_to_crypto_expr_env(
                    else_expr,
                    var_types,
                    group_vars,
                    non_group_vars,
                    file_ctx,
                ),
            ],
        ),
        CanonExpr::Lambda { params, body } => {
            let mut inner_env = var_types.clone();
            let mut inner_group_vars = group_vars.clone();
            let mut inner_non_group_vars = non_group_vars.clone();
            for p in params {
                inner_env.remove(p);
                inner_group_vars.remove(p);
                inner_non_group_vars.insert(p.clone());
            }
            let mut args: Vec<DeepCryptoExpr> =
                params.iter().map(|p| DeepCryptoExpr::Var(p.clone())).collect();
            args.push(lower_canon_expr_to_crypto_expr_env(
                body,
                &inner_env,
                &inner_group_vars,
                &inner_non_group_vars,
                file_ctx,
            ));
            DeepCryptoExpr::App("lambda".to_string(), args)
        }
        CanonExpr::MatchArmAssign { target, value } => {
            let mapped = var_types
                .get(target)
                .cloned()
                .unwrap_or_else(|| target.clone());
            let v = lower_canon_expr_to_crypto_expr_env(
                value,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            DeepCryptoExpr::App("$arm_assign$".to_string(), vec![DeepCryptoExpr::Var(mapped), v])
        }
        CanonExpr::StmtMatch { scrutinee, arms } => {
            let mut lowered = Vec::with_capacity(1 + arms.len());
            lowered.push(lower_canon_expr_to_crypto_expr_env(
                scrutinee,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            ));
            for arm in arms {
                lowered.push(lower_canon_expr_to_crypto_expr_env(
                    arm,
                    var_types,
                    group_vars,
                    non_group_vars,
                    file_ctx,
                ));
            }
            DeepCryptoExpr::App("$stmt_match$".to_string(), lowered)
        }
        CanonExpr::BranchDepthCutoff { depth, captured } => {
            let lowered = captured
                .iter()
                .map(|c| {
                    lower_canon_expr_to_crypto_expr_env(
                        c,
                        var_types,
                        group_vars,
                        non_group_vars,
                        file_ctx,
                    )
                })
                .collect();
            DeepCryptoExpr::App(format!("$branch_depth_cutoff_{depth}$"), lowered)
        }
    }
}

