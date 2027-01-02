use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{Signed, ToPrimitive, Zero};
use proofoven_syntax::*;
use std::collections::BTreeMap;

use super::game_collect::{
    GameVal, MAX_GAME_OUTCOMES, MAX_GAME_STEPS, MAX_SINGLE_SAMPLE, dedup_game_vals,
};
use super::rat::{BigRat, parse_bigint_literal};

fn eval_game_domain(expr: &Expr, env: &BTreeMap<String, GameVal>) -> Option<Vec<GameVal>> {
    match expr {
        Expr::Ident(s) if s == "Bool" => Some(vec![GameVal::Bool(false), GameVal::Bool(true)]),
        Expr::Ident(s) if s == "Byte" => None, // 256 > MAX_SINGLE_SAMPLE
        Expr::Ident(s) => {
            if let Some(rest) = s.strip_prefix("Z_") {
                let n = rest.parse::<usize>().ok()?;
                if n == 0 || n > MAX_SINGLE_SAMPLE {
                    return None;
                }
                let modulus = BigInt::from(n);
                return (0..n)
                    .map(|i| GameVal::mod_int(BigInt::from(i), modulus.clone()))
                    .collect();
            }
            None
        }
        Expr::Call { callee, args, .. } if args.len() == 1 => {
            let Expr::Ident(fn_name) = &callee.node else {
                return None;
            };
            let arg = &args[0].value.node;
            match fn_name.as_str() {
                "Bits" => {
                    let GameVal::Int(w_bi) = eval_game_expr(arg, env)? else {
                        return None;
                    };
                    let w = w_bi.to_u32()?;
                    if w == 0 || w > 6 {
                        return None;
                    }
                    let count = 1usize << w;
                    Some((0..count).map(|i| GameVal::Int(BigInt::from(i))).collect())
                }
                "Z" => {
                    let GameVal::Int(n_bi) = eval_game_expr(arg, env)? else {
                        return None;
                    };
                    let n = n_bi.to_usize()?;
                    if n == 0 || n > MAX_SINGLE_SAMPLE {
                        return None;
                    }
                    let modulus = BigInt::from(n);
                    (0..n)
                        .map(|i| GameVal::mod_int(BigInt::from(i), modulus.clone()))
                        .collect()
                }
                "uniform" => match arg {
                    Expr::Range {
                        start,
                        end,
                        inclusive,
                    } => {
                        let GameVal::Int(lo) = eval_game_expr(&start.node, env)? else {
                            return None;
                        };
                        let GameVal::Int(hi) = eval_game_expr(&end.node, env)? else {
                            return None;
                        };
                        let lo_i = lo.to_i64()?;
                        let hi_i = hi.to_i64()?;
                        let stop = if *inclusive { hi_i.checked_add(1)? } else { hi_i };
                        if stop <= lo_i || (stop - lo_i) as usize > MAX_SINGLE_SAMPLE {
                            return None;
                        }
                        Some((lo_i..stop).map(|i| GameVal::Int(BigInt::from(i))).collect())
                    }
                    Expr::Set(xs) => {
                        if xs.is_empty() || xs.len() > MAX_SINGLE_SAMPLE {
                            return None;
                        }
                        let vals = xs
                            .iter()
                            .map(|e| eval_game_expr(&e.node, env))
                            .collect::<Option<Vec<_>>>()?;
                        Some(dedup_game_vals(vals))
                    }
                    Expr::List(xs) => {
                        if xs.is_empty() || xs.len() > MAX_SINGLE_SAMPLE {
                            return None;
                        }
                        xs.iter().map(|e| eval_game_expr(&e.node, env)).collect()
                    }
                    other => eval_game_domain(other, env),
                },
                _ => None,
            }
        }
        Expr::Set(xs) => {
            if xs.is_empty() || xs.len() > MAX_SINGLE_SAMPLE {
                return None;
            }
            let vals = xs
                .iter()
                .map(|e| eval_game_expr(&e.node, env))
                .collect::<Option<Vec<_>>>()?;
            Some(dedup_game_vals(vals))
        }
        Expr::List(xs) => {
            if xs.is_empty() || xs.len() > MAX_SINGLE_SAMPLE {
                return None;
            }
            xs.iter().map(|e| eval_game_expr(&e.node, env)).collect()
        }
        _ => None,
    }
}

fn eval_game_expr(expr: &Expr, env: &BTreeMap<String, GameVal>) -> Option<GameVal> {
    match expr {
        Expr::Bool(b) => Some(GameVal::Bool(*b)),
        Expr::Int(n) => Some(GameVal::Int(BigInt::from(*n))),
        Expr::BigInt(s) => Some(GameVal::Int(parse_bigint_literal(s)?)),
        Expr::Str(s) => Some(GameVal::Str(s.clone())),
        Expr::Ident(s) => env.get(s).cloned(),
        Expr::InlineSample(_) => None,
        Expr::Tuple(xs) => Some(GameVal::Tuple(
            xs.iter().map(|x| eval_game_expr(&x.node, env)).collect::<Option<Vec<_>>>()?,
        )),
        Expr::List(xs) => Some(GameVal::List(
            xs.iter().map(|x| eval_game_expr(&x.node, env)).collect::<Option<Vec<_>>>()?,
        )),
        Expr::Unary { op, expr: inner } => {
            let v = eval_game_expr(&inner.node, env)?;
            match (op, v) {
                (UnaryOp::Neg, GameVal::Int(n)) => Some(GameVal::Int(-n)),
                (UnaryOp::Neg, GameVal::ModInt { val, modulus }) => {
                    GameVal::mod_int(-val, modulus)
                }
                (UnaryOp::Not, GameVal::Bool(b)) => Some(GameVal::Bool(!b)),
                _ => None,
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_game_expr(&lhs.node, env)?;
            let r = eval_game_expr(&rhs.node, env)?;
            match (op, l, r) {
                (BinOp::Add, GameVal::Int(a), GameVal::Int(b)) => Some(GameVal::Int(a + b)),
                (
                    BinOp::Add,
                    GameVal::ModInt {
                        val: a,
                        modulus: m1,
                    },
                    GameVal::ModInt {
                        val: b,
                        modulus: m2,
                    },
                ) if m1 == m2 => GameVal::mod_int(a + b, m1),
                (BinOp::Add, GameVal::ModInt { val: a, modulus }, GameVal::Int(b))
                | (BinOp::Add, GameVal::Int(b), GameVal::ModInt { val: a, modulus }) => {
                    GameVal::mod_int(a + b, modulus)
                }
                (BinOp::Sub, GameVal::Int(a), GameVal::Int(b)) => Some(GameVal::Int(a - b)),
                (
                    BinOp::Sub,
                    GameVal::ModInt {
                        val: a,
                        modulus: m1,
                    },
                    GameVal::ModInt {
                        val: b,
                        modulus: m2,
                    },
                ) if m1 == m2 => GameVal::mod_int(a - b, m1),
                (BinOp::Sub, GameVal::ModInt { val: a, modulus }, GameVal::Int(b)) => {
                    GameVal::mod_int(a - b, modulus)
                }
                (BinOp::Sub, GameVal::Int(a), GameVal::ModInt { val: b, modulus }) => {
                    GameVal::mod_int(a - b, modulus)
                }
                (BinOp::Mul, GameVal::Int(a), GameVal::Int(b)) => Some(GameVal::Int(a * b)),
                (
                    BinOp::Mul,
                    GameVal::ModInt {
                        val: a,
                        modulus: m1,
                    },
                    GameVal::ModInt {
                        val: b,
                        modulus: m2,
                    },
                ) if m1 == m2 => GameVal::mod_int(a * b, m1),
                (BinOp::Mul, GameVal::ModInt { val: a, modulus }, GameVal::Int(b))
                | (BinOp::Mul, GameVal::Int(b), GameVal::ModInt { val: a, modulus }) => {
                    GameVal::mod_int(a * b, modulus)
                }
                (BinOp::Pow, GameVal::ModInt { val: a, modulus }, GameVal::Int(e))
                    if !e.is_negative() =>
                {
                    GameVal::mod_int(a.modpow(&e, &modulus), modulus)
                }
                (BinOp::Mod, GameVal::Int(a), GameVal::Int(b)) if !b.is_zero() => {
                    Some(GameVal::Int(a.mod_floor(&b)))
                }
                (BinOp::Mod, GameVal::ModInt { val: a, .. }, GameVal::Int(b)) if !b.is_zero() => {
                    Some(GameVal::Int(a.mod_floor(&b)))
                }
                (BinOp::Xor, GameVal::Int(a), GameVal::Int(b)) => Some(GameVal::Int(a ^ b)),
                (BinOp::Xor, GameVal::Bool(a), GameVal::Bool(b)) => Some(GameVal::Bool(a ^ b)),
                (BinOp::BitAnd, GameVal::Int(a), GameVal::Int(b)) => Some(GameVal::Int(a & b)),
                (BinOp::BitOr, GameVal::Int(a), GameVal::Int(b)) => Some(GameVal::Int(a | b)),
                (BinOp::Eq, a, b) => Some(GameVal::Bool(a == b)),
                (BinOp::Ne, a, b) => Some(GameVal::Bool(a != b)),
                (BinOp::Lt, GameVal::Int(a), GameVal::Int(b)) => Some(GameVal::Bool(a < b)),
                (BinOp::Le, GameVal::Int(a), GameVal::Int(b)) => Some(GameVal::Bool(a <= b)),
                (BinOp::Gt, GameVal::Int(a), GameVal::Int(b)) => Some(GameVal::Bool(a > b)),
                (BinOp::Ge, GameVal::Int(a), GameVal::Int(b)) => Some(GameVal::Bool(a >= b)),
                (
                    BinOp::Lt,
                    GameVal::ModInt {
                        val: a,
                        modulus: m1,
                    },
                    GameVal::ModInt {
                        val: b,
                        modulus: m2,
                    },
                ) if m1 == m2 => Some(GameVal::Bool(a < b)),
                (
                    BinOp::Le,
                    GameVal::ModInt {
                        val: a,
                        modulus: m1,
                    },
                    GameVal::ModInt {
                        val: b,
                        modulus: m2,
                    },
                ) if m1 == m2 => Some(GameVal::Bool(a <= b)),
                (
                    BinOp::Gt,
                    GameVal::ModInt {
                        val: a,
                        modulus: m1,
                    },
                    GameVal::ModInt {
                        val: b,
                        modulus: m2,
                    },
                ) if m1 == m2 => Some(GameVal::Bool(a > b)),
                (
                    BinOp::Ge,
                    GameVal::ModInt {
                        val: a,
                        modulus: m1,
                    },
                    GameVal::ModInt {
                        val: b,
                        modulus: m2,
                    },
                ) if m1 == m2 => Some(GameVal::Bool(a >= b)),
                (BinOp::And, GameVal::Bool(a), GameVal::Bool(b)) => Some(GameVal::Bool(a && b)),
                (BinOp::Or, GameVal::Bool(a), GameVal::Bool(b)) => Some(GameVal::Bool(a || b)),
                _ => None,
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            let GameVal::Bool(c) = eval_game_expr(&cond.node, env)? else {
                return None;
            };
            if c {
                eval_game_expr(&then_expr.node, env)
            } else {
                eval_game_expr(&else_expr.node, env)
            }
        }
        _ => None,
    }
}

fn bind_game_pattern(pat: &Pattern, val: GameVal, env: &mut BTreeMap<String, GameVal>) -> Option<()> {
    match pat {
        Pattern::Ident(s) => {
            env.insert(s.clone(), val);
            Some(())
        }
        Pattern::Wildcard => Some(()),
        Pattern::Tuple(ps) => match val {
            GameVal::Tuple(vs) if ps.len() == vs.len() => {
                for (p, v) in ps.iter().zip(vs) {
                    bind_game_pattern(p, v, env)?;
                }
                Some(())
            }
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn eval_game_stmts(
    stmts: &[Spanned<Stmt>],
    env: BTreeMap<String, GameVal>,
    weight: BigRat,
    steps: &mut usize,
    branches: &mut usize,
    out: &mut BTreeMap<GameVal, BigRat>,
) -> Option<()> {
    if stmts.is_empty() {
        let entry = out.entry(GameVal::Unit).or_insert_with(BigRat::zero);
        *entry = entry.add(&weight);
        return Some(());
    }
    *steps += 1;
    if *steps > MAX_GAME_STEPS {
        return None;
    }
    let head = &stmts[0].node;
    let tail = &stmts[1..];
    match head {
        Stmt::Assign { pattern, value, .. } => {
            let v = eval_game_expr(&value.node, &env)?;
            let mut next = env;
            bind_game_pattern(pattern, v, &mut next)?;
            eval_game_stmts(tail, next, weight, steps, branches, out)
        }
        Stmt::Sample { pattern, dist, .. } => {
            let dom = eval_game_domain(&dist.node, &env)?;
            if dom.is_empty() {
                return None;
            }
            let new_branches = branches.checked_mul(dom.len())?;
            if new_branches > MAX_GAME_OUTCOMES {
                return None;
            }
            *branches = new_branches;
            let per = weight.div(&BigRat::from_bigint(BigInt::from(dom.len())))?;
            for val in dom {
                let mut next = env.clone();
                bind_game_pattern(pattern, val, &mut next)?;
                eval_game_stmts(tail, next, per.clone(), steps, branches, out)?;
            }
            Some(())
        }
        Stmt::Return(Some(e)) | Stmt::Output(e) => {
            let v = eval_game_expr(&e.node, &env)?;
            let entry = out.entry(v).or_insert_with(BigRat::zero);
            *entry = entry.add(&weight);
            Some(())
        }
        Stmt::Return(None) => {
            let entry = out.entry(GameVal::Unit).or_insert_with(BigRat::zero);
            *entry = entry.add(&weight);
            Some(())
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let GameVal::Bool(c) = eval_game_expr(&cond.node, &env)? else {
                return None;
            };
            let mut seq = Vec::new();
            if c {
                seq.extend_from_slice(then_branch);
            } else if let Some(eb) = else_branch {
                seq.extend_from_slice(eb);
            }
            seq.extend_from_slice(tail);
            eval_game_stmts(&seq, env, weight, steps, branches, out)
        }
        _ => None,
    }
}

