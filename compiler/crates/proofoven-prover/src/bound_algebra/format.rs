use std::fmt;

use proofoven_syntax::{BinOp, Expr, UnaryOp};

use super::bound_expr::BoundExpr;
use super::exact_rat::ExactRat;

impl BoundExpr {
    pub fn format_canonical(&self) -> String {
        let mut parts = Vec::new();
        for (k, c) in &self.adv_terms {
            if c.is_zero() {
                continue;
            }
            let adv_str = if k.exp_num == 1 && k.exp_den == 1 {
                format!("Adv({})", k.name)
            } else if k.exp_num == 1 && k.exp_den == 2 {
                format!("sqrt(Adv({}))", k.name)
            } else {
                format!("Adv({})^{{{}/{}}}", k.name, k.exp_num, k.exp_den)
            };
            if c.is_constant_one() {
                parts.push(adv_str);
            } else if c.exact_terms.len() > 1 {
                parts.push(format!("({}) * {adv_str}", c.format_inline()));
            } else {
                parts.push(format!("{} * {adv_str}", c.format_inline()));
            }
        }
        for (t, v) in &self.exact_stat_terms {
            if v.is_zero() {
                continue;
            }
            let atom = t.format_atom();
            if v.is_one() {
                parts.push(atom);
            } else {
                parts.push(format!("{} * {atom}", v.format_exact()));
            }
        }
        if !self.exact_constant.is_zero() || parts.is_empty() {
            parts.push(self.exact_constant.format_exact());
        }
        parts.join(" + ")
    }
}

impl fmt::Display for BoundExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.format_canonical())
    }
}

/// Format an AST expression compactly (used across `prover.rs` and `bound_algebra`).
pub fn format_expr_compact(expr: &Expr) -> String {
    match expr {
        Expr::Int(n) => n.to_string(),
        Expr::BigInt(s) => s.clone(),
        Expr::Float(x) => ExactRat::from_f64(*x).format_exact(),
        Expr::Bool(b) => b.to_string(),
        Expr::Str(s) => format!("\"{s}\""),
        Expr::Bits { raw, .. } => raw.clone(),
        Expr::HexBytes(bs) => proofoven_syntax::fmt::format_hex_bytes(bs),
        Expr::Ident(id) => id.clone(),
        Expr::Field { base, field } => format!("{}.{}", format_expr_compact(&base.node), field),
        Expr::Unary { op, expr } => {
            let inner = format_expr_compact(&expr.node);
            let wrapped = if matches!(expr.node, Expr::Binary { .. }) {
                format!("({inner})")
            } else {
                inner
            };
            match op {
                UnaryOp::Inv => format!("{wrapped}^-1"),
                UnaryOp::Neg => format!("-{wrapped}"),
                UnaryOp::BitNot => format!("~{wrapped}"),
                UnaryOp::Not => format!("not {wrapped}"),
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            let op_s = match op {
                BinOp::Pow => "^",
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Mod => "%",
                BinOp::ClMul => "clmul",
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::RotL => "<<<",
                BinOp::RotR => ">>>",
                BinOp::Shl => "<<",
                BinOp::Shr => ">>",
                BinOp::Concat => "||",
                BinOp::Inter => "inter",
                BinOp::Union => "union",
                BinOp::BitAnd => "&",
                BinOp::Xor => "xor",
                BinOp::BitOr => "|",
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::In => "in",
                BinOp::Indist => "~=",
                BinOp::IndistComp => "~=_c",
                BinOp::IndistStat => "~=_s",
                BinOp::IndistPerf => "===",
                BinOp::IsNotion => "is",
                BinOp::And => "and",
                BinOp::Or => "or",
                BinOp::Implies => "==>",
                BinOp::Iff => "<==>",
                BinOp::Tensor => "tensor",
                BinOp::After => "after",
            };
            if matches!(op, BinOp::Pow) {
                let l_str = format_expr_compact(&lhs.node);
                let l_wrapped = if matches!(lhs.node, Expr::Binary { .. } | Expr::Unary { .. }) {
                    format!("({l_str})")
                } else {
                    l_str
                };
                let r_str = format_expr_compact(&rhs.node);
                let r_wrapped = if matches!(rhs.node, Expr::Binary { .. } | Expr::Unary { .. }) {
                    format!("({r_str})")
                } else {
                    r_str
                };
                format!("{l_wrapped}^{r_wrapped}")
            } else if matches!(op, BinOp::BitOr) {
                // Keep associative disjunctions flat (`A | B | C`) instead of `((A | B) | C)`
                // so assumption splitters handle arbitrarily nested `Adv(A | B | C)` uniformly.
                let l_str = format_expr_compact(&lhs.node);
                let l_wrapped = if matches!(lhs.node, Expr::Binary { op: inner_op, .. } if inner_op != BinOp::BitOr)
                {
                    format!("({l_str})")
                } else {
                    l_str
                };
                let r_str = format_expr_compact(&rhs.node);
                let r_wrapped = if matches!(rhs.node, Expr::Binary { op: inner_op, .. } if inner_op != BinOp::BitOr)
                {
                    format!("({r_str})")
                } else {
                    r_str
                };
                format!("{l_wrapped} | {r_wrapped}")
            } else {
                // W1-P2-20: Always parenthesize nested binary subexpressions so non-associative
                // trees like `q / (2^lambda / q)` vs `(q / 2^lambda) / q` never collide.
                let l_str = format_expr_compact(&lhs.node);
                let l_wrapped = if matches!(lhs.node, Expr::Binary { .. }) {
                    format!("({l_str})")
                } else {
                    l_str
                };
                let r_str = format_expr_compact(&rhs.node);
                let r_wrapped = if matches!(rhs.node, Expr::Binary { .. }) {
                    format!("({r_str})")
                } else {
                    r_str
                };
                format!("{l_wrapped} {op_s} {r_wrapped}")
            }
        }
        Expr::Call { callee, args, .. } => {
            let c = format_expr_compact(&callee.node);
            let a = args
                .iter()
                .map(|arg| match &arg.name {
                    Some(name) => format!("{name}={}", format_expr_compact(&arg.value.node)),
                    None => format_expr_compact(&arg.value.node),
                })
                .collect::<Vec<_>>()
                .join(", ");
            format!("{c}({a})")
        }
        Expr::Range {
            start,
            end,
            inclusive,
        } => {
            let sep = if *inclusive { "..=" } else { ".." };
            format!(
                "{}{sep}{}",
                format_expr_compact(&start.node),
                format_expr_compact(&end.node)
            )
        }
        Expr::Tuple(xs) => format!(
            "({})",
            xs.iter()
                .map(|x| format_expr_compact(&x.node))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Expr::Card(inner) => format!("|{}|", format_expr_compact(&inner.node)),
        Expr::Prob(inner) => format!("Pr[{}]", format_expr_compact(&inner.node)),
        Expr::Realizes { proto, func } => {
            format!(
                "{} realizes {}",
                format_expr_compact(&proto.node),
                format_expr_compact(&func.node)
            )
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => match simulator {
            Some(sim) => format!(
                "{} indiff {} using {}",
                format_expr_compact(&construction.node),
                format_expr_compact(&ideal.node),
                format_expr_compact(&sim.node)
            ),
            None => format!(
                "{} indiff {}",
                format_expr_compact(&construction.node),
                format_expr_compact(&ideal.node)
            ),
        },
        _ => "<expr>".to_string(),
    }
}

pub fn canonical_assump_name(raw: &str) -> String {
    raw.chars().filter(|c| !c.is_whitespace()).collect()
}

pub(super) fn callee_name(expr: &Expr) -> String {
    match expr {
        Expr::Ident(id) => id.clone(),
        Expr::Field { base, field } => format!("{}.{field}", callee_name(&base.node)),
        _ => format_expr_compact(expr),
    }
}
