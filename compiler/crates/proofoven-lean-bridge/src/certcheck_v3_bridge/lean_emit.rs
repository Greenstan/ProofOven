//! Lean 4 `CoreV3` expression and program literal emitters (for differential tests).

use proofoven_certcheck::core_v3::{CoreExpr, CoreStmt};

fn lean_quote(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Emit a Lean 4 `ProofOven.Kernel.CoreV3.CoreExpr` literal.
pub fn emit_lean_core_expr(e: &CoreExpr) -> String {
    match e {
        CoreExpr::Var(v) => format!("(.var {})", lean_quote(v)),
        CoreExpr::BoolLit(b) => format!("(.boolLit {})", if *b { "true" } else { "false" }),
        CoreExpr::NatLit(n) => format!("(.natLit {})", n),
        CoreExpr::AdvInit => ".advInit".to_string(),
        CoreExpr::GGen => ".gGen".to_string(),
        CoreExpr::GExp(a) => format!("(.gExp {})", emit_lean_core_expr(a)),
        CoreExpr::GMul(a, b) => {
            format!("(.gMul {} {})", emit_lean_core_expr(a), emit_lean_core_expr(b))
        }
        CoreExpr::GPow(a, b) => {
            format!("(.gPow {} {})", emit_lean_core_expr(a), emit_lean_core_expr(b))
        }
        CoreExpr::GInv(a) => format!("(.gInv {})", emit_lean_core_expr(a)),
        CoreExpr::NatAdd(a, b) => {
            format!(
                "(.natAdd {} {})",
                emit_lean_core_expr(a),
                emit_lean_core_expr(b)
            )
        }
        CoreExpr::NatMul(a, b) => {
            format!(
                "(.natMul {} {})",
                emit_lean_core_expr(a),
                emit_lean_core_expr(b)
            )
        }
        CoreExpr::Pair(a, b) => {
            format!("(.pair {} {})", emit_lean_core_expr(a), emit_lean_core_expr(b))
        }
        CoreExpr::Fst(a) => format!("(.fst {})", emit_lean_core_expr(a)),
        CoreExpr::Snd(a) => format!("(.snd {})", emit_lean_core_expr(a)),
        CoreExpr::Ite(c, t, f) => format!(
            "(.ite {} {} {})",
            emit_lean_core_expr(c),
            emit_lean_core_expr(t),
            emit_lean_core_expr(f)
        ),
        CoreExpr::EqBool(a, b) => {
            format!(
                "(.eqBool {} {})",
                emit_lean_core_expr(a),
                emit_lean_core_expr(b)
            )
        }
        CoreExpr::EqGroup(a, b) => {
            format!(
                "(.eqGroup {} {})",
                emit_lean_core_expr(a),
                emit_lean_core_expr(b)
            )
        }
        CoreExpr::WrongOp { tag, args } => {
            let emitted: Vec<String> = args.iter().map(emit_lean_core_expr).collect();
            format!("(.wrongOp {} [{}])", lean_quote(tag), emitted.join(", "))
        }
    }
}

/// Emit a Lean 4 `ProofOven.Kernel.CoreV3.CoreProg` list literal.
pub fn emit_lean_core_prog(prog: &[CoreStmt]) -> String {
    let items: Vec<String> = prog
        .iter()
        .map(|s| match s {
            CoreStmt::SampleScalar { var } => format!(".sampleScalar {}", lean_quote(var)),
            CoreStmt::SampleBool { var } => format!(".sampleBool {}", lean_quote(var)),
            CoreStmt::LetBind { var, expr } => {
                format!(".letBind {} {}", lean_quote(var), emit_lean_core_expr(expr))
            }
            CoreStmt::AdvChoose {
                m0,
                m1,
                st_out,
                st_in,
                arg,
            } => format!(
                ".advChoose {} {} {} {} {}",
                lean_quote(m0),
                lean_quote(m1),
                lean_quote(st_out),
                emit_lean_core_expr(st_in),
                emit_lean_core_expr(arg)
            ),
            CoreStmt::AdvGuess {
                out,
                st_out,
                st_in,
                c1,
                c2,
            } => format!(
                ".advGuess {} {} {} {} {}",
                lean_quote(out),
                lean_quote(st_out),
                emit_lean_core_expr(st_in),
                emit_lean_core_expr(c1),
                emit_lean_core_expr(c2)
            ),
            CoreStmt::ReturnBool { expr } => {
                format!(".returnBool {}", emit_lean_core_expr(expr))
            }
        })
        .collect();
    format!("[{}]", items.join(", "))
}
