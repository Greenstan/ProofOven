use super::canon_ir::{CanonBinOp, CanonExpr, CanonStmt, CanonUnaryOp};

// ============================================================================
// 6. Deterministic Randomized Nested AST Generator (Depth up to 25) for Fuzzing
// ============================================================================

/// Tiny deterministic xorshift64* PRNG (wasm32-safe, zero external crates).
struct SplitMix64(u64);

impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn gen_range(&mut self, bound: usize) -> usize {
        if bound <= 1 {
            0
        } else {
            (self.next_u64() as usize) % bound
        }
    }
}

/// Generate a deterministic randomized nested `Vec<CanonStmt>` of depth up to `max_depth`
/// for fuzzing canonicalizer idempotence and panic-freedom.
pub fn gen_random_canon_game(seed: u64, max_depth: usize) -> Vec<CanonStmt> {
    let mut rng = SplitMix64(seed.wrapping_add(0x1234_5678_9ABC_DEF0));
    let mut vars = vec!["m".to_string(), "pk".to_string(), "g".to_string()];
    let mut stmts = gen_stmts_rec(&mut rng, max_depth, &mut vars);
    let ret_expr = gen_expr_rec(&mut rng, max_depth.min(4), &vars);
    stmts.push(CanonStmt::Return(Some(ret_expr)));
    stmts
}

fn gen_var_name(rng: &mut SplitMix64) -> String {
    const POOL: &[&str] = &[
        "x", "y", "z", "k", "r", "t", "tmp", "a", "b", "c", "_v0", "_v1", "u", "w",
    ];
    format!("{}{}", POOL[rng.gen_range(POOL.len())], rng.gen_range(5))
}

fn gen_expr_rec(rng: &mut SplitMix64, depth: usize, vars: &[String]) -> CanonExpr {
    if depth == 0 {
        match rng.gen_range(4) {
            0 => CanonExpr::Int(rng.gen_range(16) as i128),
            1 => CanonExpr::Bool(rng.gen_range(2) == 0),
            _ => {
                if vars.is_empty() {
                    CanonExpr::Var("m".to_string())
                } else {
                    CanonExpr::Var(vars[rng.gen_range(vars.len())].clone())
                }
            }
        }
    } else {
        match rng.gen_range(6) {
            0 => {
                let op = match rng.gen_range(3) {
                    0 => CanonUnaryOp::Neg,
                    1 => CanonUnaryOp::BitNot,
                    _ => CanonUnaryOp::Not,
                };
                CanonExpr::Unary {
                    op,
                    expr: Box::new(gen_expr_rec(rng, depth - 1, vars)),
                }
            }
            1 | 2 => {
                const OPS: &[CanonBinOp] = &[
                    CanonBinOp::Add,
                    CanonBinOp::Sub,
                    CanonBinOp::Mul,
                    CanonBinOp::Xor,
                    CanonBinOp::BitAnd,
                    CanonBinOp::BitOr,
                    CanonBinOp::Eq,
                    CanonBinOp::Ne,
                    CanonBinOp::And,
                    CanonBinOp::Or,
                ];
                let op = OPS[rng.gen_range(OPS.len())];
                CanonExpr::Binary {
                    op,
                    lhs: Box::new(gen_expr_rec(rng, depth - 1, vars)),
                    rhs: Box::new(gen_expr_rec(rng, depth - 1, vars)),
                }
            }
            3 => CanonExpr::IfExpr {
                cond: Box::new(gen_expr_rec(rng, depth - 1, vars)),
                then_expr: Box::new(gen_expr_rec(rng, depth - 1, vars)),
                else_expr: Box::new(gen_expr_rec(rng, depth - 1, vars)),
            },
            4 => {
                let arity = 1 + rng.gen_range(2);
                let args = (0..arity)
                    .map(|_| gen_expr_rec(rng, depth - 1, vars))
                    .collect();
                let callee = if rng.gen_range(4) == 0 { "ro.query" } else { "f" };
                CanonExpr::Call {
                    callee: callee.to_string(),
                    args,
                }
            }
            _ => {
                let p = gen_var_name(rng);
                let mut inner_vars = vars.to_vec();
                inner_vars.push(p.clone());
                CanonExpr::Lambda {
                    params: vec![p],
                    body: Box::new(gen_expr_rec(rng, depth - 1, &inner_vars)),
                }
            }
        }
    }
}

fn gen_stmts_rec(rng: &mut SplitMix64, depth: usize, vars: &mut Vec<String>) -> Vec<CanonStmt> {
    let count = 1 + rng.gen_range(if depth > 4 { 3 } else { 4 });
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let choice = if depth == 0 {
            rng.gen_range(3)
        } else {
            rng.gen_range(6)
        };
        match choice {
            0 => {
                let v = gen_var_name(rng);
                let rhs = gen_expr_rec(rng, depth.min(3), vars);
                vars.push(v.clone());
                out.push(CanonStmt::Assign { var: v, rhs });
            }
            1 => {
                let v = gen_var_name(rng);
                let dist = if rng.gen_range(2) == 0 {
                    CanonExpr::Var("BitVec".to_string())
                } else {
                    CanonExpr::Var("ZMod".to_string())
                };
                vars.push(v.clone());
                out.push(CanonStmt::Sample { var: v, dist });
            }
            2 => {
                // Dead pure assignment specifically testing dead-code elimination
                let v = format!("dead_{}", rng.gen_range(20));
                let rhs = gen_expr_rec(rng, depth.min(2), vars);
                out.push(CanonStmt::Assign { var: v, rhs });
            }
            3 => {
                let cond = match rng.gen_range(4) {
                    0 => CanonExpr::Bool(true),
                    1 => CanonExpr::Bool(false),
                    2 => CanonExpr::Unary {
                        op: CanonUnaryOp::Not,
                        expr: Box::new(gen_expr_rec(rng, depth.min(2), vars)),
                    },
                    _ => gen_expr_rec(rng, depth.min(2), vars),
                };
                let mut tv = vars.clone();
                let mut ev = vars.clone();
                let tb = gen_stmts_rec(rng, depth - 1, &mut tv);
                let eb = if rng.gen_range(4) == 0 {
                    tb.clone() // identical branch collapse test
                } else {
                    gen_stmts_rec(rng, depth - 1, &mut ev)
                };
                out.push(CanonStmt::If {
                    cond,
                    then_branch: tb,
                    else_branch: eb,
                });
            }
            4 => {
                let lv = gen_var_name(rng);
                let iter = CanonExpr::Var("R".to_string());
                let mut bv = vars.clone();
                bv.push(lv.clone());
                let body = gen_stmts_rec(rng, depth - 1, &mut bv);
                out.push(CanonStmt::For {
                    var: lv,
                    iter,
                    body,
                });
            }
            _ => {
                let cond = gen_expr_rec(rng, depth.min(2), vars);
                out.push(CanonStmt::Verify {
                    cond,
                    abort_msg: None,
                });
            }
        }
    }
    out
}

