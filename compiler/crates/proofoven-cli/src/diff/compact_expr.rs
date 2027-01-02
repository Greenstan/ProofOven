use super::compact::{
    compact_bin_op, compact_call_arg, compact_param, compact_pattern, compact_stmt,
    compact_unary_op,
};
use proofoven_syntax::ast::{Expr, LambdaBody, UnaryOp};

pub(super) fn compact_expr(expr: &Expr) -> String {
    match expr {
        Expr::Int(i) => i.to_string(),
        Expr::BigInt(raw) => raw.clone(),
        Expr::Float(f) => {
            if *f == 0.0 {
                "0".to_string()
            } else {
                format!("{f}")
            }
        }
        Expr::Bool(b) => b.to_string(),
        Expr::Str(s) => format!("{s:?}"),
        Expr::Bits { raw, width } => match width {
            Some(w) => format!("bits({w}, {raw:?})"),
            None => format!("bits({raw:?})"),
        },
        Expr::HexBytes(bytes) => {
            let mut s = String::with_capacity(5 + bytes.len() * 2);
            s.push_str("hex\"");
            for b in bytes {
                s.push_str(&format!("{b:02x}"));
            }
            s.push('"');
            s
        }
        Expr::Ident(s) => s.clone(),
        Expr::Unary { op, expr } => {
            if matches!(op, UnaryOp::Inv) {
                format!("({}){}", compact_expr(&expr.node), compact_unary_op(*op))
            } else {
                format!("({}{})", compact_unary_op(*op), compact_expr(&expr.node))
            }
        }
        Expr::Binary { op, lhs, rhs } => format!(
            "({} {} {})",
            compact_expr(&lhs.node),
            compact_bin_op(*op),
            compact_expr(&rhs.node)
        ),
        Expr::Call {
            callee,
            using,
            args,
        } => {
            let arg_str: Vec<String> = args.iter().map(compact_call_arg).collect();
            if using.is_empty() {
                format!("{}({})", compact_expr(&callee.node), arg_str.join(", "))
            } else {
                let u: Vec<String> = using
                    .iter()
                    .map(|(k, v)| format!("{k}={}", compact_expr(&v.node)))
                    .collect();
                format!(
                    "{}[{}]({})",
                    compact_expr(&callee.node),
                    u.join(", "),
                    arg_str.join(", ")
                )
            }
        }
        Expr::Field { base, field } => format!("{}.{field}", compact_expr(&base.node)),
        Expr::Index { base, index } => {
            format!("{}[{}]", compact_expr(&base.node), compact_expr(&index.node))
        }
        Expr::Slice {
            base,
            start,
            end,
            inclusive,
        } => format!(
            "{}[{}{}{}]",
            compact_expr(&base.node),
            start
                .as_ref()
                .map(|e| compact_expr(&e.node))
                .unwrap_or_default(),
            if *inclusive { "..=" } else { ":" },
            end.as_ref()
                .map(|e| compact_expr(&e.node))
                .unwrap_or_default()
        ),
        Expr::Range {
            start,
            end,
            inclusive,
        } => format!(
            "{}{}{}",
            compact_expr(&start.node),
            if *inclusive { "..=" } else { ".." },
            compact_expr(&end.node)
        ),
        Expr::Tuple(items) => {
            let parts: Vec<String> = items.iter().map(|e| compact_expr(&e.node)).collect();
            format!("({})", parts.join(", "))
        }
        Expr::List(items) => {
            let parts: Vec<String> = items.iter().map(|e| compact_expr(&e.node)).collect();
            format!("[{}]", parts.join(", "))
        }
        Expr::Set(items) => {
            let mut parts: Vec<String> = items.iter().map(|e| compact_expr(&e.node)).collect();
            parts.sort();
            format!("{{{}}}", parts.join(", "))
        }
        Expr::Map(entries) => {
            let mut parts: Vec<String> = entries
                .iter()
                .map(|(k, v)| format!("{}: {}", compact_expr(&k.node), compact_expr(&v.node)))
                .collect();
            parts.sort();
            format!("{{{}}}", parts.join(", "))
        }
        Expr::ListComp {
            elem,
            var,
            iter,
            filter,
        } => match filter {
            Some(f) => format!(
                "[{} for {} in {} if {}]",
                compact_expr(&elem.node),
                compact_pattern(var),
                compact_expr(&iter.node),
                compact_expr(&f.node)
            ),
            None => format!(
                "[{} for {} in {}]",
                compact_expr(&elem.node),
                compact_pattern(var),
                compact_expr(&iter.node)
            ),
        },
        Expr::SetComp {
            elem,
            var,
            iter,
            filter,
        } => match filter {
            Some(f) => format!(
                "{{{} for {} in {} if {}}}",
                compact_expr(&elem.node),
                compact_pattern(var),
                compact_expr(&iter.node),
                compact_expr(&f.node)
            ),
            None => format!(
                "{{{} for {} in {}}}",
                compact_expr(&elem.node),
                compact_pattern(var),
                compact_expr(&iter.node)
            ),
        },
        Expr::Lambda { params, body } => {
            let ps: Vec<String> = params.iter().map(compact_param).collect();
            let b = match body {
                LambdaBody::Expr(e) => compact_expr(&e.node),
                LambdaBody::Block(stmts) => {
                    let ss: Vec<String> = stmts.iter().map(|s| compact_stmt(&s.node)).collect();
                    format!("{{{}}}", ss.join("; "))
                }
            };
            format!("(|{}| {b})", ps.join(", "))
        }
        Expr::InlineSample(e) => format!("(<-$ {})", compact_expr(&e.node)),
        Expr::Card(e) => format!("|{}|", compact_expr(&e.node)),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => format!(
            "(if {} then {} else {})",
            compact_expr(&cond.node),
            compact_expr(&then_expr.node),
            compact_expr(&else_expr.node)
        ),
        Expr::Prob(e) => format!("Pr[{}]", compact_expr(&e.node)),
        Expr::Realizes { proto, func } => {
            format!(
                "{} realizes {}",
                compact_expr(&proto.node),
                compact_expr(&func.node)
            )
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => match simulator {
            Some(sim) => format!(
                "indiff({}, {}, sim={})",
                compact_expr(&construction.node),
                compact_expr(&ideal.node),
                compact_expr(&sim.node)
            ),
            None => format!(
                "indiff({}, {})",
                compact_expr(&construction.node),
                compact_expr(&ideal.node)
            ),
        },
    }
}
