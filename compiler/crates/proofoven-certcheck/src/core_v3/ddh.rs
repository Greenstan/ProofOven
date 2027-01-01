//! Shared-reduction structural link verifier for Slice 1 DDH proofs (`CoreV3`).

use super::types::{CoreExpr, CoreProg, CoreStmt};

/// Check whether `e_real` and `e_ideal` arise from instantiating the EXACT SAME DDH
/// reduction expression with `(X, Y, Z) = (g^a, g^b, g^(a*b))` vs `(g^a, g^b, g^c)`,
/// ensuring exponents `a`, `b`, and `c` are NEVER accessed directly outside the DDH
/// challenge tuple (`R2-LEAN-03`, `W1-P2-01` — 1-to-1 mirror of `CoreV3.lean`).
fn ddh_expr_linked(a: &str, b: &str, c: &str, e1: &CoreExpr, e2: &CoreExpr) -> bool {
    match (e1, e2) {
        (CoreExpr::GExp(inner1), CoreExpr::GExp(inner2)) => {
            match (inner1.as_ref(), inner2.as_ref()) {
                (CoreExpr::Var(x1), CoreExpr::Var(x2)) => {
                    if x1 == a && x2 == a {
                        true
                    } else if x1 == b && x2 == b {
                        true
                    } else {
                        x1 == x2 && x1 != a && x1 != b && x1 != c
                    }
                }
                (CoreExpr::NatMul(mx, my), CoreExpr::Var(z2)) => {
                    match (mx.as_ref(), my.as_ref()) {
                        (CoreExpr::Var(x1), CoreExpr::Var(y1)) => {
                            ((x1 == a && y1 == b) || (x1 == b && y1 == a)) && z2 == c
                        }
                        _ => ddh_expr_linked(a, b, c, inner1, inner2),
                    }
                }
                _ => ddh_expr_linked(a, b, c, inner1, inner2),
            }
        }
        (CoreExpr::Var(x1), CoreExpr::Var(x2)) => x1 == x2 && x1 != a && x1 != b && x1 != c,
        (CoreExpr::NatLit(n1), CoreExpr::NatLit(n2)) => n1 == n2,
        (CoreExpr::BoolLit(b1), CoreExpr::BoolLit(b2)) => b1 == b2,
        (CoreExpr::GGen, CoreExpr::GGen) => true,
        (CoreExpr::AdvInit, CoreExpr::AdvInit) => true,
        (CoreExpr::GPow(x1, y1), CoreExpr::GPow(x2, y2))
        | (CoreExpr::GMul(x1, y1), CoreExpr::GMul(x2, y2))
        | (CoreExpr::NatAdd(x1, y1), CoreExpr::NatAdd(x2, y2))
        | (CoreExpr::NatMul(x1, y1), CoreExpr::NatMul(x2, y2))
        | (CoreExpr::Pair(x1, y1), CoreExpr::Pair(x2, y2))
        | (CoreExpr::EqBool(x1, y1), CoreExpr::EqBool(x2, y2))
        | (CoreExpr::EqGroup(x1, y1), CoreExpr::EqGroup(x2, y2)) => {
            ddh_expr_linked(a, b, c, x1, x2) && ddh_expr_linked(a, b, c, y1, y2)
        }
        (CoreExpr::GInv(x1), CoreExpr::GInv(x2))
        | (CoreExpr::Fst(x1), CoreExpr::Fst(x2))
        | (CoreExpr::Snd(x1), CoreExpr::Snd(x2)) => ddh_expr_linked(a, b, c, x1, x2),
        (CoreExpr::Ite(c1, t1, f1), CoreExpr::Ite(c2, t2, f2)) => {
            ddh_expr_linked(a, b, c, c1, c2)
                && ddh_expr_linked(a, b, c, t1, t2)
                && ddh_expr_linked(a, b, c, f1, f2)
        }
        _ => false,
    }
}

/// Check whether two statements arise from the same DDH reduction body under
/// `(g^a, g^b, g^(a*b))` vs `(g^a, g^b, g^c)`, forbidding overwriting `a`, `b`, `c`.
fn ddh_stmt_linked(a: &str, b: &str, c: &str, s1: &CoreStmt, s2: &CoreStmt) -> bool {
    match (s1, s2) {
        (CoreStmt::SampleScalar { var: v1 }, CoreStmt::SampleScalar { var: v2 })
        | (CoreStmt::SampleBool { var: v1 }, CoreStmt::SampleBool { var: v2 }) => {
            v1 == v2 && v1 != a && v1 != b && v1 != c
        }
        (
            CoreStmt::LetBind { var: v1, expr: e1 },
            CoreStmt::LetBind { var: v2, expr: e2 },
        ) => v1 == v2 && v1 != a && v1 != b && v1 != c && ddh_expr_linked(a, b, c, e1, e2),
        (
            CoreStmt::AdvChoose {
                m0: m0_1,
                m1: m1_1,
                st_out: s_1,
                st_in: st_in1,
                arg: arg1,
            },
            CoreStmt::AdvChoose {
                m0: m0_2,
                m1: m1_2,
                st_out: s_2,
                st_in: st_in2,
                arg: arg2,
            },
        ) => {
            m0_1 == m0_2
                && m1_1 == m1_2
                && s_1 == s_2
                && m0_1 != a
                && m0_1 != b
                && m0_1 != c
                && m1_1 != a
                && m1_1 != b
                && m1_1 != c
                && s_1 != a
                && s_1 != b
                && s_1 != c
                && ddh_expr_linked(a, b, c, st_in1, st_in2)
                && ddh_expr_linked(a, b, c, arg1, arg2)
        }
        (
            CoreStmt::AdvGuess {
                out: o1,
                st_out: s_1,
                st_in: st_in1,
                c1: c1_1,
                c2: c2_1,
            },
            CoreStmt::AdvGuess {
                out: o2,
                st_out: s_2,
                st_in: st_in2,
                c1: c1_2,
                c2: c2_2,
            },
        ) => {
            o1 == o2
                && s_1 == s_2
                && o1 != a
                && o1 != b
                && o1 != c
                && s_1 != a
                && s_1 != b
                && s_1 != c
                && ddh_expr_linked(a, b, c, st_in1, st_in2)
                && ddh_expr_linked(a, b, c, c1_1, c1_2)
                && ddh_expr_linked(a, b, c, c2_1, c2_2)
        }
        (CoreStmt::ReturnBool { expr: e1 }, CoreStmt::ReturnBool { expr: e2 }) => {
            ddh_expr_linked(a, b, c, e1, e2)
        }
        _ => false,
    }
}

fn ddh_prog_body_linked(a: &str, b: &str, c: &str, p1: &[CoreStmt], p2: &[CoreStmt]) -> bool {
    p1.len() == p2.len()
        && p1
            .iter()
            .zip(p2.iter())
            .all(|(s1, s2)| ddh_stmt_linked(a, b, c, s1, s2))
}

/// Shared-reduction structural link verifier (`R2-LEAN-03`, `W1-P2-01`):
/// verifies that `ddh_real` and `ddh_ideal` arise from composing the EXACT SAME
/// reduction body `R(X, Y, Z)` with DDH-Real `(g^a, g^b, g^(a*b))` vs
/// DDH-Ideal `(g^a, g^b, g^c)`, matching `CoreV3.lean::checkDdhSharedReduction` 1-to-1.
pub fn check_ddh_shared_reduction(ddh_real: &CoreProg, ddh_ideal: &CoreProg) -> bool {
    let [CoreStmt::SampleScalar { var: a1 }, CoreStmt::SampleScalar { var: b1 }, body_real @ ..] =
        ddh_real.as_slice()
    else {
        return false;
    };
    let [CoreStmt::SampleScalar { var: a2 }, CoreStmt::SampleScalar { var: b2 }, CoreStmt::SampleScalar { var: c }, body_ideal @ ..] =
        ddh_ideal.as_slice()
    else {
        return false;
    };
    a1 == a2
        && b1 == b2
        && a1 != b1
        && c != a1
        && c != b1
        && !body_real.is_empty()
        && ddh_prog_body_linked(a1, b1, c, body_real, body_ideal)
}
