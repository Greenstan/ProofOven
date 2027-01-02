use super::stmt::render_stmt_cryptocode;
use super::text::{escape_latex_text, render_ident};
use proofoven_syntax::ast::{
    BinOp, CallArg, Expr, LambdaBody, Pattern, PlaceStep, TypeArg, TypeExpr, UnaryOp,
};

fn render_type_arg(arg: &TypeArg) -> String {
    match arg {
        TypeArg::Type(t) => render_type(t),
        TypeArg::Expr(e) => render_expr(&e.node),
        TypeArg::Named { name, value } => {
            format!("{} = {}", render_ident(name), render_type_arg(value))
        }
        TypeArg::Star => "*".to_string(),
    }
}

pub fn render_type(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named { path, args } => {
            let head = path
                .iter()
                .map(|p| render_ident(p))
                .collect::<Vec<_>>()
                .join(".");
            if args.is_empty() {
                head
            } else {
                let rendered_args = args
                    .iter()
                    .map(render_type_arg)
                    .collect::<Vec<_>>()
                    .join(", ");
                format!(r"{}\langle {} \rangle", head, rendered_args)
            }
        }
        TypeExpr::Bits(Some(e)) => format!(r"\{{0,1\}}^{{{}}}", render_expr(&e.node)),
        TypeExpr::Bits(None) => r"\{0,1\}^*".to_string(),
        TypeExpr::Word(e) => format!(r"\mathsf{{Word}}_{{{}}}", render_expr(&e.node)),
        TypeExpr::Array { elem, len } => {
            let mut dims = vec![len.as_deref()];
            let mut cur = elem.as_ref();
            while let TypeExpr::Array { elem: inner, len: inner_len } = cur {
                dims.push(inner_len.as_deref());
                cur = inner.as_ref();
            }
            let mut out = render_type(cur);
            for d in dims {
                match d {
                    Some(l) => out = format!("{out}^{{{}}}", render_expr(&l.node)),
                    None => out = format!("{out}^*"),
                }
            }
            out
        }
        TypeExpr::Tuple(elems) => format!(
            "({})",
            elems.iter().map(render_type).collect::<Vec<_>>().join(r" \times ")
        ),
        TypeExpr::Fn { params, ret } => format!(
            r"({}) \rightarrow {}",
            params.iter().map(render_type).collect::<Vec<_>>().join(", "),
            render_type(ret)
        ),
        TypeExpr::Circuit { input, output } => format!(
            r"\mathsf{{Circuit}}({} \rightarrow {})",
            render_type(input),
            render_type(output)
        ),
        TypeExpr::Share { inner, threshold } => format!(
            r"\llbracket {} \rrbracket_{{{}}}",
            render_type(inner),
            render_expr(&threshold.node)
        ),
    }
}

pub fn render_pattern(pat: &Pattern) -> String {
    match pat {
        Pattern::Ident(s) => render_ident(s),
        Pattern::Wildcard => r"\_".to_string(),
        Pattern::Tuple(ps) => format!(
            "({})",
            ps.iter().map(render_pattern).collect::<Vec<_>>().join(", ")
        ),
        Pattern::Index { base, index } => {
            format!("{}_{{{}}}", render_ident(base), render_expr(&index.node))
        }
        Pattern::Field { base, field } => {
            format!(r"{}.\mathsf{{{}}}", render_ident(base), escape_latex_text(field))
        }
        Pattern::Place { root, steps } => {
            let mut out = render_ident(root);
            for step in steps {
                match step {
                    PlaceStep::Index(index) => {
                        out = format!("{out}_{{{}}}", render_expr(&index.node));
                    }
                    PlaceStep::Field(field) => {
                        out = format!(r"{out}.\mathsf{{{}}}", escape_latex_text(field));
                    }
                }
            }
            out
        }
        Pattern::Literal(e) => render_expr(&e.node),
        Pattern::Constructor { name, args } => {
            let rendered_args = args
                .iter()
                .map(render_pattern)
                .collect::<Vec<_>>()
                .join(", ");
            format!(r"\mathsf{{{}}}({})", escape_latex_text(name), rendered_args)
        }
    }
}

pub(super) fn render_call_args(args: &[CallArg]) -> String {
    args.iter()
        .map(|arg| match &arg.name {
            Some(k) => format!("{} = {}", render_ident(k), render_expr(&arg.value.node)),
            None => render_expr(&arg.value.node),
        })
        .collect::<Vec<_>>()
        .join(", ")
}

/// Render an AST expression into textbook LaTeX math.
pub fn render_expr(expr: &Expr) -> String {
    match expr {
        Expr::Int(n) => n.to_string(),
        Expr::BigInt(s) => s.clone(),
        Expr::Float(f) => format!("{f}"),
        Expr::Bool(true) => r"\mathsf{true}".to_string(),
        Expr::Bool(false) => r"\mathsf{false}".to_string(),
        Expr::Str(s) => format!(r"\text{{``{}''}}", escape_latex_text(s)),
        Expr::Bits { raw, width } => match width {
            Some(w) => format!(r"\texttt{{{}}}_{{{w}}}", escape_latex_text(raw)),
            None => format!(r"\texttt{{{}}}", escape_latex_text(raw)),
        },
        Expr::HexBytes(bs) => {
            use std::fmt::Write as _;
            let mut hex = String::with_capacity(bs.len() * 2);
            for b in bs {
                let _ = write!(&mut hex, "{b:02x}");
            }
            format!(r"\texttt{{0x{hex}}}")
        }
        Expr::Ident(name) => render_ident(name),
        Expr::Unary { op, expr } => {
            let inner = render_expr(&expr.node);
            match op {
                UnaryOp::Neg => format!("-{inner}"),
                UnaryOp::BitNot | UnaryOp::Not => format!(r"\neg {inner}"),
                UnaryOp::Inv => match expr.node {
                    Expr::Binary { .. } | Expr::Unary { .. } => format!("({inner})^{{-1}}"),
                    _ => format!("{inner}^{{-1}}"),
                },
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            let l = render_expr(&lhs.node);
            let r = render_expr(&rhs.node);
            match op {
                BinOp::Pow => match lhs.node {
                    Expr::Binary { .. } | Expr::Unary { .. } => format!("({l})^{{{r}}}"),
                    _ => format!("{l}^{{{r}}}"),
                },
                BinOp::Mul => format!(r"{l} \cdot {r}"),
                BinOp::Div => format!(r"\frac{{{l}}}{{{r}}}"),
                BinOp::Mod => format!(r"{l} \bmod {r}"),
                BinOp::ClMul => format!(r"{l} \otimes {r}"),
                BinOp::Add => format!("{l} + {r}"),
                BinOp::Sub => format!("{l} - {r}"),
                BinOp::RotL => format!(r"{l} \lll {r}"),
                BinOp::RotR => format!(r"{l} \ggg {r}"),
                BinOp::Shl => format!(r"{l} \ll {r}"),
                BinOp::Shr => format!(r"{l} \gg {r}"),
                BinOp::Concat => format!(r"{l} \parallel {r}"),
                BinOp::Inter => format!(r"{l} \cap {r}"),
                BinOp::Union => format!(r"{l} \cup {r}"),
                BinOp::BitAnd => format!(r"{l} \mathbin{{\&}} {r}"),
                BinOp::Xor => format!(r"{l} \oplus {r}"),
                BinOp::BitOr => format!(r"{l} \mid {r}"),
                BinOp::Eq => format!("{l} = {r}"),
                BinOp::Ne => format!(r"{l} \neq {r}"),
                BinOp::Lt => format!("{l} < {r}"),
                BinOp::Le => format!(r"{l} \le {r}"),
                BinOp::Gt => format!("{l} > {r}"),
                BinOp::Ge => format!(r"{l} \ge {r}"),
                BinOp::In => format!(r"{l} \in {r}"),
                BinOp::Indist | BinOp::IndistComp => format!(r"{l} \approx_c {r}"),
                BinOp::IndistStat => format!(r"{l} \approx_s {r}"),
                BinOp::IndistPerf => format!(r"{l} \equiv {r}"),
                BinOp::IsNotion => format!(r"{l} \models {r}"),
                BinOp::And => format!(r"{l} \land {r}"),
                BinOp::Or => format!(r"{l} \lor {r}"),
                BinOp::Implies => format!(r"{l} \Rightarrow {r}"),
                BinOp::Iff => format!(r"{l} \Leftrightarrow {r}"),
                BinOp::Tensor => format!(r"{l} \otimes {r}"),
                BinOp::After => format!(r"{l} \circ {r}"),
            }
        }
        Expr::Call { callee, using, args } => {
            let head = render_expr(&callee.node);
            let sup = if using.is_empty() {
                String::new()
            } else {
                let oracles = using
                    .iter()
                    .map(|(k, _)| render_ident(k))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("^{{{oracles}}}")
            };
            format!("{head}{sup}({})", render_call_args(args))
        }
        Expr::Field { base, field } => {
            format!(
                r"{}.\mathsf{{{}}}",
                render_expr(&base.node),
                escape_latex_text(field)
            )
        }
        Expr::Index { base, index } => {
            format!("{}_{{{}}}", render_expr(&base.node), render_expr(&index.node))
        }
        Expr::Slice {
            base,
            start,
            end,
            inclusive,
        } => {
            let s = start
                .as_ref()
                .map(|e| render_expr(&e.node))
                .unwrap_or_default();
            let e = end
                .as_ref()
                .map(|e| render_expr(&e.node))
                .unwrap_or_default();
            let sep = if *inclusive { "..=" } else { ".." };
            format!("{}[{s}{sep}{e}]", render_expr(&base.node))
        }
        Expr::Range {
            start,
            end,
            inclusive,
        } => {
            let s = render_expr(&start.node);
            let e = render_expr(&end.node);
            if *inclusive {
                format!(r"{s}, \dots, {e}")
            } else {
                format!(r"{s}, \dots, {e} - 1")
            }
        }
        Expr::Tuple(elems) => format!(
            "({})",
            elems
                .iter()
                .map(|e| render_expr(&e.node))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Expr::List(elems) => format!(
            r"[\, {} \,]",
            elems
                .iter()
                .map(|e| render_expr(&e.node))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Expr::Set(elems) => format!(
            r"\{{ {} \}}",
            elems
                .iter()
                .map(|e| render_expr(&e.node))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Expr::Map(pairs) => format!(
            r"\{{ {} \}}",
            pairs
                .iter()
                .map(|(k, v)| format!(
                    r"{} \mapsto {}",
                    render_expr(&k.node),
                    render_expr(&v.node)
                ))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Expr::ListComp {
            elem,
            var,
            iter,
            filter,
        } => {
            let f = filter
                .as_ref()
                .map(|fl| format!(r",\ {}", render_expr(&fl.node)))
                .unwrap_or_default();
            format!(
                r"[\, {} \mid {} \in {}{} \,]",
                render_expr(&elem.node),
                render_pattern(var),
                render_expr(&iter.node),
                f
            )
        }
        Expr::SetComp {
            elem,
            var,
            iter,
            filter,
        } => {
            let f = filter
                .as_ref()
                .map(|fl| format!(r",\ {}", render_expr(&fl.node)))
                .unwrap_or_default();
            format!(
                r"\{{ {} \mid {} \in {}{} \}}",
                render_expr(&elem.node),
                render_pattern(var),
                render_expr(&iter.node),
                f
            )
        }
        Expr::Lambda { params, body } => {
            let ps = params
                .iter()
                .map(|p| render_ident(&p.name))
                .collect::<Vec<_>>()
                .join(", ");
            let b = match body {
                LambdaBody::Expr(e) => render_expr(&e.node),
                LambdaBody::Block(stmts) => stmts
                    .iter()
                    .flat_map(|s| render_stmt_cryptocode(&s.node, 0))
                    .collect::<Vec<_>>()
                    .join("; "),
            };
            format!(r"({ps}) \mapsto {b}")
        }
        Expr::InlineSample(dist) => format!(r"\sample {}", render_expr(&dist.node)),
        Expr::Card(inner) => format!("|{}|", render_expr(&inner.node)),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => format!(
            r"\text{{if }} {} \text{{ then }} {} \text{{ else }} {}",
            render_expr(&cond.node),
            render_expr(&then_expr.node),
            render_expr(&else_expr.node)
        ),
        Expr::Prob(inner) => format!(r"\Pr\left[{}\right]", render_expr(&inner.node)),
        Expr::Realizes { proto, func } => format!(
            r"{} \models {}",
            render_expr(&proto.node),
            render_expr(&func.node)
        ),
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => match simulator {
            Some(sim) => format!(
                r"{} \approx_{{\text{{indiff}}}}^{{{}}} {}",
                render_expr(&construction.node),
                render_expr(&sim.node),
                render_expr(&ideal.node)
            ),
            None => format!(
                r"{} \approx_{{\text{{indiff}}}} {}",
                render_expr(&construction.node),
                render_expr(&ideal.node)
            ),
        },
    }
}
