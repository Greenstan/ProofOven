use crate::lang::{extract_subtree, parse_expr, recexpr_free_vars, CryptoLang};
use egg::{Id, RecExpr};
use proofoven_syntax::{BinOp, Expr, UnaryOp};
use std::collections::BTreeSet;

/// Translate a `proofoven_syntax::Expr` AST node into a `CryptoLang` s-expression string.
pub fn expr_to_sexp(expr: &Expr) -> String {
    match expr {
        Expr::Int(0) => "0".to_string(),
        Expr::Int(1) => "1".to_string(),
        Expr::Int(n) => n.to_string(),
        Expr::BigInt(s) => s.clone(),
        Expr::Bool(true) => "1".to_string(),
        Expr::Bool(false) => "0".to_string(),
        Expr::Float(f) => f.to_string(),
        Expr::Str(s) => sanitize_sym(s),
        Expr::Bits { raw, .. } => sanitize_sym(raw),
        Expr::HexBytes(bs) => {
            use std::fmt::Write as _;
            let mut hex = String::with_capacity(2 + bs.len() * 2);
            hex.push_str("0x");
            for b in bs {
                let _ = write!(&mut hex, "{b:02x}");
            }
            sanitize_sym(&hex)
        }
        Expr::Ident(name) => name.clone(),
        Expr::Unary { op, expr } => {
            let inner = expr_to_sexp(&expr.node);
            match op {
                UnaryOp::Neg => format!("(neg {inner})"),
                UnaryOp::BitNot => format!("(bnot {inner})"),
                UnaryOp::Not => format!("(xor {inner} 1)"),
                UnaryOp::Inv => format!("(pow {inner} (neg 1))"),
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            let l = expr_to_sexp(&lhs.node);
            let r = expr_to_sexp(&rhs.node);
            let head = match op {
                BinOp::Xor => "xor",
                BinOp::BitAnd | BinOp::And => "and",
                BinOp::BitOr | BinOp::Or => "or",
                BinOp::RotL => "rotl",
                BinOp::RotR => "rotr",
                BinOp::Concat => "concat",
                BinOp::Add => "add",
                BinOp::Sub => "sub",
                BinOp::Mul | BinOp::ClMul => "mul",
                BinOp::Pow => "pow",
                BinOp::Mod => "mod",
                BinOp::Tensor => "par",
                BinOp::After => "comp",
                _ => "pair",
            };
            format!("({head} {l} {r})")
        }
        Expr::Call { callee, args, .. } => {
            let name = expr_to_sexp(&callee.node);
            let rendered_args: Vec<String> = args.iter().map(|a| expr_to_sexp(&a.value.node)).collect();
            if rendered_args.is_empty() {
                name
            } else {
                format!("({name} {})", rendered_args.join(" "))
            }
        }
        Expr::Tuple(elems) | Expr::List(elems) | Expr::Set(elems) => {
            if elems.is_empty() {
                "gid".to_string()
            } else if elems.len() == 1 {
                expr_to_sexp(&elems[0].node)
            } else {
                let mut acc = expr_to_sexp(&elems[elems.len() - 1].node);
                for elem in elems[..elems.len() - 1].iter().rev() {
                    acc = format!("(pair {} {acc})", expr_to_sexp(&elem.node));
                }
                acc
            }
        }
        Expr::InlineSample(dist) => format!("(sample __s {} __s)", expr_to_sexp(&dist.node)),
        Expr::Field { base, field } => format!("{}_{}", expr_to_sexp(&base.node), sanitize_sym(field)),
        Expr::Index { base, index } => format!("(pair {} {})", expr_to_sexp(&base.node), expr_to_sexp(&index.node)),
        _ => "0".to_string(),
    }
}

fn sanitize_sym(s: &str) -> String {
    let cleaned: String = s
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect();
    if cleaned.is_empty() {
        "tag".to_string()
    } else {
        cleaned
    }
}

/// Extract the exact subtree at `id` from `expr` (re-exported utility).
pub fn subtree_string(expr: &RecExpr<CryptoLang>, id: Id) -> String {
    extract_subtree(expr, id).to_string()
}

/// Collect free variables as sorted strings (convenience helper for callers).
pub fn free_var_names(s: &str) -> Result<BTreeSet<String>, String> {
    let expr = parse_expr(s)?;
    Ok(recexpr_free_vars(&expr)
        .into_iter()
        .map(|sym| sym.as_str().to_string())
        .collect())
}
