use proofoven_syntax::{BinOp, Expr, Param, Spanned, TypeArg, TypeExpr, UnaryOp};

pub(super) fn format_expr_for_lsp(source: &str, expr: &Spanned<Expr>) -> String {
    if expr.span.end > expr.span.start
        && let Some(raw) = source.get(expr.span.start..expr.span.end)
    {
        let trimmed = raw.trim();
        if !trimmed.is_empty() && !trimmed.contains('\n') {
            return trimmed.to_string();
        }
    }
    match &expr.node {
        Expr::Int(n) => n.to_string(),
        Expr::BigInt(s) => s.clone(),
        Expr::Float(f) => f.to_string(),
        Expr::Bool(b) => b.to_string(),
        Expr::Str(s) => format!("{s:?}"),
        Expr::Bits { raw, width } => match width {
            Some(w) => format!("{raw}:{w}"),
            None => raw.clone(),
        },
        Expr::Ident(s) => s.clone(),
        Expr::Unary { op, expr: inner } => match op {
            UnaryOp::Inv => format!("{}^-1", format_expr_for_lsp(source, inner)),
            UnaryOp::Neg => format!("-{}", format_expr_for_lsp(source, inner)),
            UnaryOp::BitNot => format!("~{}", format_expr_for_lsp(source, inner)),
            UnaryOp::Not => format!("not {}", format_expr_for_lsp(source, inner)),
        },
        Expr::Binary { op, lhs, rhs } => {
            let l = format_expr_for_lsp(source, lhs);
            let r = format_expr_for_lsp(source, rhs);
            if matches!(op, BinOp::Pow) {
                format!("{l}^{r}")
            } else {
                let sym = match op {
                    BinOp::Mul => "*",
                    BinOp::Div => "/",
                    BinOp::Mod => "%",
                    BinOp::Add => "+",
                    BinOp::Sub => "-",
                    BinOp::Xor => "xor",
                    BinOp::Eq => "==",
                    BinOp::Ne => "!=",
                    BinOp::Lt => "<",
                    BinOp::Le => "<=",
                    BinOp::Gt => ">",
                    BinOp::Ge => ">=",
                    BinOp::And => "and",
                    BinOp::Or => "or",
                    BinOp::Indist => "~=",
                    BinOp::IndistComp => "~=_c",
                    BinOp::IndistStat => "~=_s",
                    BinOp::IndistPerf => "===",
                    BinOp::IsNotion => "is",
                    _ => "?",
                };
                format!("{l} {sym} {r}")
            }
        }
        Expr::Field { base, field } => format!("{}.{field}", format_expr_for_lsp(source, base)),
        Expr::Call { callee, args, .. } => {
            let arg_s = args
                .iter()
                .map(|a| {
                    let v = format_expr_for_lsp(source, &a.value);
                    match &a.name {
                        Some(n) => format!("{n} = {v}"),
                        None => v,
                    }
                })
                .collect::<Vec<_>>()
                .join(", ");
            format!("{}({arg_s})", format_expr_for_lsp(source, callee))
        }
        Expr::Tuple(elems) => {
            let inner = elems
                .iter()
                .map(|e| format_expr_for_lsp(source, e))
                .collect::<Vec<_>>()
                .join(", ");
            format!("({inner})")
        }
        Expr::List(elems) => {
            let inner = elems
                .iter()
                .map(|e| format_expr_for_lsp(source, e))
                .collect::<Vec<_>>()
                .join(", ");
            format!("[{inner}]")
        }
        _ => "...".to_string(),
    }
}

fn format_type_arg_for_lsp(source: &str, arg: &TypeArg) -> String {
    match arg {
        TypeArg::Type(t) => format_type_for_lsp(source, t),
        TypeArg::Expr(e) => format_expr_for_lsp(source, e),
        TypeArg::Named { name, value } => {
            format!("{name}: {}", format_type_arg_for_lsp(source, value))
        }
        TypeArg::Star => "*".to_string(),
    }
}

pub(super) fn format_type_for_lsp(source: &str, ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named { path, args } => {
            let head = path.join(".");
            if args.is_empty() {
                head
            } else {
                let a = args
                    .iter()
                    .map(|arg| format_type_arg_for_lsp(source, arg))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("{head}({a})")
            }
        }
        TypeExpr::Bits(Some(e)) => format!("Bits({})", format_expr_for_lsp(source, e)),
        TypeExpr::Bits(None) => "Bits(*)".to_string(),
        TypeExpr::Word(e) => format!("Word({})", format_expr_for_lsp(source, e)),
        TypeExpr::Array { elem, len } => match len {
            Some(e) => format!(
                "{}[{}]",
                format_type_for_lsp(source, elem),
                format_expr_for_lsp(source, e)
            ),
            None => format!("{}[*]", format_type_for_lsp(source, elem)),
        },
        TypeExpr::Tuple(elems) => {
            let inner = elems
                .iter()
                .map(|t| format_type_for_lsp(source, t))
                .collect::<Vec<_>>()
                .join(", ");
            format!("({inner})")
        }
        TypeExpr::Fn { params, ret } => {
            let ps = params
                .iter()
                .map(|t| format_type_for_lsp(source, t))
                .collect::<Vec<_>>()
                .join(", ");
            format!("fn({ps}) -> {}", format_type_for_lsp(source, ret))
        }
        TypeExpr::Circuit { input, output } => format!(
            "Circuit({} -> {})",
            format_type_for_lsp(source, input),
            format_type_for_lsp(source, output)
        ),
        TypeExpr::Share { inner, threshold } => format!(
            "Share({}, {})",
            format_type_for_lsp(source, inner),
            format_expr_for_lsp(source, threshold)
        ),
    }
}

fn format_param_for_lsp(source: &str, p: &Param) -> String {
    let mut out = String::new();
    if p.is_secparam {
        out.push_str("secparam ");
    } else if p.is_const {
        out.push_str("const ");
    }
    out.push_str(&p.name);
    if let Some(ref ty) = p.ty {
        out.push_str(": ");
        out.push_str(&format_type_for_lsp(source, ty));
    }
    if let Some(ref def) = p.default {
        out.push_str(" = ");
        out.push_str(&format_expr_for_lsp(source, def));
    }
    out
}

pub(super) fn format_fn_signature(source: &str, params: &[Param], ret: Option<&TypeExpr>) -> String {
    let ps = params
        .iter()
        .map(|p| format_param_for_lsp(source, p))
        .collect::<Vec<_>>()
        .join(", ");
    match ret {
        Some(r) => format!("({ps}) -> {}", format_type_for_lsp(source, r)),
        None => format!("({ps})"),
    }
}
