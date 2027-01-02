//! Pretty-printer for derived `.oven` function declarations.

use proofoven_syntax::*;

use super::types::FnDecl;

// --------------------------- pretty printer ---------------------------

pub fn format_fn_decl(f: &FnDecl) -> String {
    let mut out = String::new();
    let params = f
        .params
        .iter()
        .map(format_param)
        .collect::<Vec<_>>()
        .join(", ");
    out.push_str(&format!("fn {}({})", f.name, params));
    if let Some(ret) = &f.ret {
        out.push_str(&format!(" -> {}", format_type(ret)));
    }
    out.push_str(":\n");
    for st in &f.body {
        out.push_str(&format_stmt(&st.node, 1));
    }
    out
}

fn format_param(p: &Param) -> String {
    let mut s = String::new();
    if p.is_secparam {
        s.push_str("secparam ");
    } else if p.is_const {
        s.push_str("const ");
    }
    s.push_str(&p.name);
    if let Some(ty) = &p.ty {
        s.push_str(": ");
        s.push_str(&format_type(ty));
    }
    if let Some(def) = &p.default {
        s.push_str(" = ");
        s.push_str(&format_expr(def, 0));
    }
    s
}

fn format_type(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named { path, args } => {
            let head = path.join(".");
            if args.is_empty() {
                head
            } else {
                let args = args
                    .iter()
                    .map(|a| match a {
                        TypeArg::Type(t) => format_type(t),
                        TypeArg::Expr(e) => format_expr(e, 0),
                        TypeArg::Named { name, value } => {
                            format!("{name}: {}", format_type_arg(value))
                        }
                        TypeArg::Star => "*".to_string(),
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("{head}({args})")
            }
        }
        TypeExpr::Bits(Some(e)) => format!("Bits({})", format_expr(e, 0)),
        TypeExpr::Bits(None) => "Bits(*)".to_string(),
        TypeExpr::Word(e) => format!("Word({})", format_expr(e, 0)),
        TypeExpr::Array { elem, len } => {
            let mut dims = vec![len.as_deref()];
            let mut cur = elem.as_ref();
            while let TypeExpr::Array { elem: inner, len: inner_len } = cur {
                dims.push(inner_len.as_deref());
                cur = inner.as_ref();
            }
            let mut out = format_type(cur);
            for d in dims {
                match d {
                    Some(l) => out.push_str(&format!("[{}]", format_expr(l, 0))),
                    None => out.push_str("[*]"),
                }
            }
            out
        }
        TypeExpr::Tuple(xs) => format!(
            "({})",
            xs.iter().map(format_type).collect::<Vec<_>>().join(", ")
        ),
        TypeExpr::Fn { params, ret } => format!(
            "fn({}) -> {}",
            params.iter().map(format_type).collect::<Vec<_>>().join(", "),
            format_type(ret)
        ),
        TypeExpr::Circuit { input, output } => {
            format!("Circuit({} -> {})", format_type(input), format_type(output))
        }
        TypeExpr::Share { inner, threshold } => {
            format!("Share({}, {})", format_type(inner), format_expr(threshold, 0))
        }
    }
}

fn format_type_arg(a: &TypeArg) -> String {
    match a {
        TypeArg::Type(t) => format_type(t),
        TypeArg::Expr(e) => format_expr(e, 0),
        TypeArg::Star => "*".to_string(),
        TypeArg::Named { name, value } => format!("{name}: {}", format_type_arg(value)),
    }
}

fn format_pattern(pat: &Pattern) -> String {
    match pat {
        Pattern::Ident(n) => n.clone(),
        Pattern::Wildcard => "_".to_string(),
        Pattern::Tuple(ps) => format!(
            "({})",
            ps.iter().map(format_pattern).collect::<Vec<_>>().join(", ")
        ),
        Pattern::Literal(e) => format_expr(e, 0),
        Pattern::Index { base, index } => format!("{base}[{}]", format_expr(index, 0)),
        Pattern::Field { base, field } => format!("{base}.{field}"),
        Pattern::Place { root, steps } => {
            let mut out = root.clone();
            for step in steps {
                match step {
                    PlaceStep::Index(index) => {
                        out.push_str(&format!("[{}]", format_expr(index, 0)));
                    }
                    PlaceStep::Field(field) => out.push_str(&format!(".{field}")),
                }
            }
            out
        }
        Pattern::Constructor { name, args } => format!(
            "{name}({})",
            args.iter().map(format_pattern).collect::<Vec<_>>().join(", ")
        ),
    }
}

fn format_stmt(st: &Stmt, indent: usize) -> String {
    let pad = "  ".repeat(indent);
    match st {
        Stmt::Assign { pattern, ty, value } => {
            let ty_s = ty
                .as_ref()
                .map(|t| format!(": {}", format_type(t)))
                .unwrap_or_default();
            format!(
                "{pad}{}{ty_s} = {}\n",
                format_pattern(pattern),
                format_expr(value, 0)
            )
        }
        Stmt::Return(Some(e)) => format!("{pad}return {}\n", format_expr(e, 0)),
        Stmt::Return(None) => format!("{pad}return\n"),
        Stmt::Expr(e) => format!("{pad}{}\n", format_expr(e, 0)),
        Stmt::For { var, iter, body } => {
            let mut s = format!(
                "{pad}for {} in {}:\n",
                format_pattern(var),
                format_expr(iter, 0)
            );
            for b in body {
                s.push_str(&format_stmt(&b.node, indent + 1));
            }
            s
        }
        Stmt::Assert { cond, .. } => format!("{pad}assert({})\n", format_expr(cond, 0)),
        Stmt::Verify { cond, .. } => format!("{pad}verify {}\n", format_expr(cond, 0)),
        Stmt::If { cond, then_branch, else_branch } => {
            let mut s = format!("{pad}if {}:\n", format_expr(cond, 0));
            for b in then_branch {
                s.push_str(&format_stmt(&b.node, indent + 1));
            }
            if let Some(eb) = else_branch {
                s.push_str(&format!("{pad}else:\n"));
                for b in eb {
                    s.push_str(&format_stmt(&b.node, indent + 1));
                }
            }
            s
        }
        _ => format!("{pad}pass\n"),
    }
}

fn expr_prec(expr: &Expr) -> u8 {
    match expr {
        Expr::Unary { .. } => 14,
        Expr::Call { .. } | Expr::Index { .. } | Expr::Field { .. } | Expr::Slice { .. } => 14,
        Expr::Binary { op, .. } => match op {
            BinOp::Pow => 12,
            BinOp::Mul | BinOp::Div | BinOp::Mod | BinOp::ClMul => 10,
            BinOp::Add | BinOp::Sub => 9,
            BinOp::RotL | BinOp::RotR | BinOp::Shl | BinOp::Shr => 8,
            BinOp::Concat | BinOp::Inter | BinOp::Union => 7,
            BinOp::BitAnd => 6,
            BinOp::Xor => 5,
            BinOp::BitOr => 4,
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::In => 3,
            BinOp::And => 2,
            BinOp::Or => 1,
            _ => 3,
        },
        Expr::Range { .. } => 7,
        _ => 15,
    }
}

fn binop_symbol(op: BinOp) -> &'static str {
    match op {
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
        BinOp::And => "and",
        BinOp::Or => "or",
        _ => "?",
    }
}

fn format_expr(expr: &Spanned<Expr>, parent_prec: u8) -> String {
    let s = match &expr.node {
        Expr::Int(n) => n.to_string(),
        Expr::BigInt(s) => s.clone(),
        Expr::Float(f) => f.to_string(),
        Expr::Bool(b) => b.to_string(),
        Expr::Str(s) => format!("{s:?}"),
        Expr::Bits { raw, width } => match width {
            Some(w) => format!("{raw}:{w}"),
            None => raw.clone(),
        },
        Expr::HexBytes(bs) => {
            let hex: String = bs.iter().map(|b| format!("{b:02x}")).collect();
            format!("hex\"{hex}\"")
        }
        Expr::Ident(n) => n.clone(),
        Expr::Unary { op, expr: inner } => match op {
            UnaryOp::Inv => format!("{}^-1", format_expr(inner, 14)),
            UnaryOp::Neg => format!("-{}", format_expr(inner, 13)),
            UnaryOp::BitNot => format!("~{}", format_expr(inner, 13)),
            UnaryOp::Not => format!("not {}", format_expr(inner, 13)),
        },
        Expr::Binary { op, lhs, rhs } => {
            let p = expr_prec(&expr.node);
            let l = format_expr(lhs, p);
            let r = format_expr(rhs, p + 1);
            format!("{l} {} {r}", binop_symbol(*op))
        }
        Expr::Call { callee, args, .. } => {
            let arg_s = args
                .iter()
                .map(|a| {
                    let v = format_expr(&a.value, 0);
                    match &a.name {
                        Some(n) => format!("{n} = {v}"),
                        None => v,
                    }
                })
                .collect::<Vec<_>>()
                .join(", ");
            format!("{}({arg_s})", format_expr(callee, 14))
        }
        Expr::Field { base, field } => format!("{}.{field}", format_expr(base, 14)),
        Expr::Index { base, index } => format!(
            "{}[{}]",
            format_expr(base, 14),
            format_expr(index, 0)
        ),
        Expr::Slice { base, start, end, inclusive } => {
            let s = start.as_ref().map(|e| format_expr(e, 0)).unwrap_or_default();
            let e = end.as_ref().map(|e| format_expr(e, 0)).unwrap_or_default();
            let sep = if *inclusive { "..=" } else { ".." };
            format!("{}[{s}{sep}{e}]", format_expr(base, 14))
        }
        Expr::Range { start, end, inclusive } => format!(
            "{}..{}{}",
            format_expr(start, 7),
            if *inclusive { "=" } else { "" },
            format_expr(end, 8)
        ),
        Expr::Tuple(xs) => format!(
            "({})",
            xs.iter().map(|e| format_expr(e, 0)).collect::<Vec<_>>().join(", ")
        ),
        Expr::List(xs) => format!(
            "[{}]",
            xs.iter().map(|e| format_expr(e, 0)).collect::<Vec<_>>().join(", ")
        ),
        Expr::Set(xs) => format!(
            "{{{}}}",
            xs.iter().map(|e| format_expr(e, 0)).collect::<Vec<_>>().join(", ")
        ),
        Expr::Map(pairs) => format!(
            "{{{}}}",
            pairs
                .iter()
                .map(|(k, v)| format!("{}: {}", format_expr(k, 0), format_expr(v, 0)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Expr::ListComp { elem, var, iter, filter } => {
            let f = filter
                .as_ref()
                .map(|f| format!(" if {}", format_expr(f, 0)))
                .unwrap_or_default();
            format!(
                "[ {} | {} in {}{} ]",
                format_expr(elem, 0),
                format_pattern(var),
                format_expr(iter, 0),
                f
            )
        }
        Expr::SetComp { elem, var, iter, filter } => {
            let f = filter
                .as_ref()
                .map(|f| format!(" if {}", format_expr(f, 0)))
                .unwrap_or_default();
            format!(
                "{{ {} | {} in {}{} }}",
                format_expr(elem, 0),
                format_pattern(var),
                format_expr(iter, 0),
                f
            )
        }
        Expr::Card(e) => format!("|{}|", format_expr(e, 0)),
        Expr::IfExpr { cond, then_expr, else_expr } => format!(
            "if {} then {} else {}",
            format_expr(cond, 0),
            format_expr(then_expr, 0),
            format_expr(else_expr, 0)
        ),
        _ => "...".to_string(),
    };
    let p = expr_prec(&expr.node);
    if p < parent_prec {
        format!("({s})")
    } else {
        s
    }
}
