use proofoven_syntax::*;

// ---------------------------------------------------------------------------
// Shared AST Helpers
// ---------------------------------------------------------------------------

pub(super) fn push_unique(vec: &mut Vec<String>, item: &str) {
    if !vec.iter().any(|x| x == item) {
        vec.push(item.to_string());
    }
}

pub(crate) fn extract_device_hint(attrs: &[Attr]) -> Option<String> {
    for attr in attrs {
        if attr.name == "device" {
            if let Some(arg) = attr.args.first() {
                let val = match &arg.value.node {
                    Expr::Ident(s) | Expr::Str(s) => s.clone(),
                    other => format_expr(other),
                };
                return Some(val);
            }
        }
    }
    None
}

pub(crate) fn is_bit_level_type(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Bits(_) | TypeExpr::Word(_) => true,
        TypeExpr::Named { path, .. } => path
            .last()
            .is_some_and(|n| matches!(n.as_str(), "Bits" | "Byte" | "Word" | "Hex" | "Bytes")),
        TypeExpr::Array { elem, .. } => is_bit_level_type(elem),
        TypeExpr::Tuple(xs) => !xs.is_empty() && xs.iter().all(is_bit_level_type),
        _ => false,
    }
}

pub(super) fn is_bit_level_fn(params: &[Param], ret: Option<&TypeExpr>) -> bool {
    let any_param_bit = params.iter().any(|p| p.ty.as_ref().is_some_and(is_bit_level_type));
    let ret_bit = ret.is_some_and(is_bit_level_type);
    any_param_bit || ret_bit
}

pub(crate) fn is_io_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Field { base, .. } => {
            let root = root_ident(&base.node);
            if root == Some("io") {
                return true;
            }
            if let Expr::Field { base: inner, field } = &base.node {
                if root_ident(&inner.node) == Some("std") && field == "io" {
                    return true;
                }
            }
            false
        }
        Expr::Ident(s) => s.starts_with("io.") || s.starts_with("std.io"),
        _ => false,
    }
}

pub(crate) fn root_ident(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::Ident(s) => Some(s.as_str()),
        Expr::Field { base, .. } => root_ident(&base.node),
        _ => None,
    }
}

pub(crate) fn callee_base_name(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::Ident(s) => Some(s.as_str()),
        Expr::Field { field, .. } => Some(field.as_str()),
        _ => None,
    }
}

pub(crate) fn callee_base_name_of_call(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::Call { callee, .. } => callee_base_name(&callee.node),
        _ => None,
    }
}

pub(crate) fn expr_dotted_path(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(s) => Some(s.clone()),
        Expr::Field { base, field } => {
            let mut prefix = expr_dotted_path(&base.node)?;
            prefix.push('.');
            prefix.push_str(field);
            Some(prefix)
        }
        _ => None,
    }
}

pub(crate) fn is_local_fake_dotted(
    dotted: &str,
    local_fns: &std::collections::BTreeSet<String>,
) -> bool {
    if local_fns.contains(dotted) {
        return true;
    }
    let suffix = format!(".{dotted}");
    local_fns.iter().any(|f| f.ends_with(&suffix))
}

fn is_threshold_exp_base(
    expr: &Expr,
    threshold_receivers: &std::collections::BTreeSet<String>,
) -> bool {
    match expr {
        Expr::Ident(name) => name == "ThresholdExp" || threshold_receivers.contains(name),
        Expr::Field { .. } => expr_dotted_path(expr).is_some_and(|p| {
            threshold_receivers.contains(&p)
                || matches!(
                    p.as_str(),
                    "ThresholdExp" | "ElGamal.ThresholdExp" | "std.elgamal.ThresholdExp"
                )
                || p.ends_with(".ElGamal.ThresholdExp")
        }),
        Expr::Call { callee, .. } => expr_dotted_path(&callee.node).is_some_and(|p| {
            matches!(
                p.as_str(),
                "ThresholdExp" | "ElGamal.ThresholdExp" | "std.elgamal.ThresholdExp"
            ) || p.ends_with(".ElGamal.ThresholdExp")
        }),
        _ => false,
    }
}

pub(crate) fn expr_contains_verify_call(expr: &Expr) -> bool {
    let empty = std::collections::BTreeSet::new();
    expr_contains_verify_call_excluding_local_fns(expr, &empty, &empty)
}

pub(crate) fn expr_contains_verify_call_excluding_local_fns(
    expr: &Expr,
    local_fns: &std::collections::BTreeSet<String>,
    threshold_receivers: &std::collections::BTreeSet<String>,
) -> bool {
    match expr {
        Expr::Call { callee, args, .. } => {
            let is_real_verify = match &callee.node {
                Expr::Ident(name) => name == "verify" && !local_fns.contains(name),
                Expr::Field { base, field } => {
                    if let Some(dotted) = expr_dotted_path(&callee.node) {
                        if is_local_fake_dotted(&dotted, local_fns) {
                            false
                        } else if field == "verify" {
                            true
                        } else if field == "verify_partial_dec" {
                            is_threshold_exp_base(&base.node, threshold_receivers)
                        } else {
                            false
                        }
                    } else if field == "verify" {
                        true
                    } else if field == "verify_partial_dec" {
                        is_threshold_exp_base(&base.node, threshold_receivers)
                    } else {
                        false
                    }
                }
                _ => false,
            };
            if is_real_verify {
                return true;
            }
            expr_contains_verify_call_excluding_local_fns(
                &callee.node,
                local_fns,
                threshold_receivers,
            ) || args.iter().any(|a| {
                expr_contains_verify_call_excluding_local_fns(
                    &a.value.node,
                    local_fns,
                    threshold_receivers,
                )
            })
        }
        Expr::Unary { expr, .. } => expr_contains_verify_call_excluding_local_fns(
            &expr.node,
            local_fns,
            threshold_receivers,
        ),
        Expr::Binary { lhs, rhs, .. } => {
            expr_contains_verify_call_excluding_local_fns(
                &lhs.node,
                local_fns,
                threshold_receivers,
            ) || expr_contains_verify_call_excluding_local_fns(
                &rhs.node,
                local_fns,
                threshold_receivers,
            )
        }
        _ => false,
    }
}

fn contains_word_ci(haystack: &str, word: &str) -> bool {
    let h = haystack.to_lowercase();
    let w = word.to_lowercase();
    let hb = h.as_bytes();
    let wb = w.as_bytes();
    if wb.is_empty() || hb.len() < wb.len() {
        return false;
    }
    for i in 0..=(hb.len() - wb.len()) {
        if &hb[i..i + wb.len()] == wb {
            let left_ok = i == 0 || !hb[i - 1].is_ascii_alphanumeric();
            let right_ok = i + wb.len() == hb.len() || !hb[i + wb.len()].is_ascii_alphanumeric();
            if left_ok && right_ok {
                return true;
            }
        }
    }
    false
}

pub(crate) fn is_quantum_text(text: &str) -> bool {
    contains_word_ci(text, "quantum")
        || contains_word_ci(text, "qpt")
        || contains_word_ci(text, "qrom")
        || contains_word_ci(text, "pq")
        || text.to_lowercase().contains("post-quantum")
}

pub(crate) fn format_expr(expr: &Expr) -> String {
    match expr {
        Expr::Int(n) => n.to_string(),
        Expr::BigInt(s) => s.clone(),
        Expr::Float(f) => f.to_string(),
        Expr::Bool(b) => b.to_string(),
        Expr::Str(s) => format!("\"{s}\""),
        Expr::Bits { raw, width } => match width {
            Some(w) => format!("{raw}:{w}"),
            None => raw.clone(),
        },
        Expr::HexBytes(bs) => proofoven_syntax::fmt::format_hex_bytes(bs),
        Expr::Ident(s) => s.clone(),
        Expr::Unary { op, expr } => match op {
            UnaryOp::Inv => format!("{}^-1", format_expr(&expr.node)),
            UnaryOp::Neg => format!("-{}", format_expr(&expr.node)),
            UnaryOp::BitNot => format!("~{}", format_expr(&expr.node)),
            UnaryOp::Not => format!("not {}", format_expr(&expr.node)),
        },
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
            format!("{} {op_s} {}", format_expr(&lhs.node), format_expr(&rhs.node))
        }
        Expr::Call { callee, args, .. } => {
            let arg_s: Vec<String> = args
                .iter()
                .map(|a| match &a.name {
                    Some(n) => format!("{n} = {}", format_expr(&a.value.node)),
                    None => format_expr(&a.value.node),
                })
                .collect();
            format!("{}({})", format_expr(&callee.node), arg_s.join(", "))
        }
        Expr::Field { base, field } => format!("{}.{field}", format_expr(&base.node)),
        Expr::Index { base, index } => {
            format!("{}[{}]", format_expr(&base.node), format_expr(&index.node))
        }
        Expr::Slice { base, start, end, inclusive } => {
            let s = start.as_ref().map(|e| format_expr(&e.node)).unwrap_or_default();
            let e = end.as_ref().map(|e| format_expr(&e.node)).unwrap_or_default();
            let sep = if *inclusive { "..=" } else { ".." };
            format!("{}[{s}{sep}{e}]", format_expr(&base.node))
        }
        Expr::Range { start, end, inclusive } => {
            let sep = if *inclusive { "..=" } else { ".." };
            format!("{}{sep}{}", format_expr(&start.node), format_expr(&end.node))
        }
        Expr::Tuple(xs) => {
            let s: Vec<String> = xs.iter().map(|x| format_expr(&x.node)).collect();
            format!("({})", s.join(", "))
        }
        Expr::List(xs) => {
            let s: Vec<String> = xs.iter().map(|x| format_expr(&x.node)).collect();
            format!("[{}]", s.join(", "))
        }
        Expr::Set(xs) => {
            let s: Vec<String> = xs.iter().map(|x| format_expr(&x.node)).collect();
            format!("{{{}}}", s.join(", "))
        }
        Expr::Map(pairs) => {
            let s: Vec<String> = pairs
                .iter()
                .map(|(k, v)| format!("{}: {}", format_expr(&k.node), format_expr(&v.node)))
                .collect();
            format!("{{{}}}", s.join(", "))
        }
        Expr::ListComp { elem, var, iter, .. } => {
            format!("[{} | {} in {}]", format_expr(&elem.node), format_pattern(var), format_expr(&iter.node))
        }
        Expr::SetComp { elem, var, iter, .. } => {
            format!("{{{} | {} in {}}}", format_expr(&elem.node), format_pattern(var), format_expr(&iter.node))
        }
        Expr::Lambda { params, body } => {
            let ps: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
            let b = match body {
                LambdaBody::Expr(e) => format_expr(&e.node),
                LambdaBody::Block(_) => "{...}".to_string(),
            };
            format!("({}) => {b}", ps.join(", "))
        }
        Expr::InlineSample(e) => format!("<-$ {}", format_expr(&e.node)),
        Expr::Card(e) => format!("|{}|", format_expr(&e.node)),
        Expr::IfExpr { cond, then_expr, else_expr } => format!(
            "if {} then {} else {}",
            format_expr(&cond.node),
            format_expr(&then_expr.node),
            format_expr(&else_expr.node)
        ),
        Expr::Prob(e) => format!("Pr[{}]", format_expr(&e.node)),
        Expr::Realizes { proto, func } => {
            format!("{} realizes {}", format_expr(&proto.node), format_expr(&func.node))
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => match simulator {
            Some(sim) => format!(
                "{} indiff {} using {}",
                format_expr(&construction.node),
                format_expr(&ideal.node),
                format_expr(&sim.node)
            ),
            None => format!(
                "{} indiff {}",
                format_expr(&construction.node),
                format_expr(&ideal.node)
            ),
        },
    }
}

fn format_pattern(pat: &Pattern) -> String {
    match pat {
        Pattern::Ident(s) => s.clone(),
        Pattern::Wildcard => "_".to_string(),
        Pattern::Tuple(xs) => {
            let s: Vec<String> = xs.iter().map(format_pattern).collect();
            format!("({})", s.join(", "))
        }
        Pattern::Index { base, index } => format!("{base}[{}]", format_expr(&index.node)),
        Pattern::Field { base, field } => format!("{base}.{field}"),
        Pattern::Place { root, steps } => {
            let mut out = root.clone();
            for step in steps {
                match step {
                    PlaceStep::Index(index) => {
                        out.push_str(&format!("[{}]", format_expr(&index.node)));
                    }
                    PlaceStep::Field(field) => out.push_str(&format!(".{field}")),
                }
            }
            out
        }
        Pattern::Literal(e) => format_expr(&e.node),
        Pattern::Constructor { name, args } => {
            let s: Vec<String> = args.iter().map(format_pattern).collect();
            format!("{name}({})", s.join(", "))
        }
    }
}
