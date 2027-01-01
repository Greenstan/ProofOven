use proofoven_syntax::{Attr, BinOp, Expr, Spanned, TopDecl, UnaryOp};
use std::collections::BTreeMap;

pub(super) fn collect_root_constants(items: &[Spanned<TopDecl>], out: &mut BTreeMap<String, i64>) {
    for item in items {
        match &item.node {
            TopDecl::SecParam {
                name,
                default: Some(def),
            } => {
                if let Some(v) = eval_const_int(&def.node, out) {
                    out.insert(name.clone(), v);
                }
            }
            TopDecl::Module { params, body, .. } | TopDecl::Scheme { params, body, .. } => {
                let mut local = out.clone();
                for p in params {
                    if let Some(def) = &p.default {
                        if let Some(v) = eval_const_int(&def.node, &local) {
                            local.insert(p.name.clone(), v);
                        }
                    }
                }
                collect_root_constants(body, &mut local);
            }
            TopDecl::Algebra { params, body, .. } => {
                let mut local = out.clone();
                for p in params {
                    if let Some(def) = &p.default {
                        if let Some(v) = eval_const_int(&def.node, &local) {
                            local.insert(p.name.clone(), v);
                        }
                    }
                }
                collect_root_constants(body, &mut local);
            }
            _ => {}
        }
    }
}

pub(super) fn parse_dist_modulus(expr: &Expr, consts: &BTreeMap<String, i64>) -> Option<u64> {
    match expr {
        Expr::Ident(s) => {
            if let Some(rest) = s.strip_prefix("Z_") {
                return rest.parse::<u64>().ok().filter(|q| *q > 0);
            }
            if let Some(rest) = s.strip_prefix("F_") {
                return rest.parse::<u64>().ok().filter(|q| *q > 0);
            }
            None
        }
        Expr::Call { callee, args, .. } => {
            let name = match &callee.node {
                Expr::Ident(s) => Some(s.as_str()),
                Expr::Field { field, .. } => Some(field.as_str()),
                _ => None,
            };
            match name {
                Some("Z" | "ZMod" | "Field" | "F") => args
                    .first()
                    .and_then(|a| eval_const_int(&a.value.node, consts))
                    .and_then(|v| (v > 0).then_some(v as u64)),
                Some("uniform") => args
                    .first()
                    .and_then(|a| parse_dist_modulus(&a.value.node, consts)),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(super) fn eval_const_int(expr: &Expr, consts: &BTreeMap<String, i64>) -> Option<i64> {
    match expr {
        Expr::Int(n) => i64::try_from(*n).ok(),
        Expr::BigInt(s) => s.parse::<i64>().ok(),
        Expr::Ident(s) => consts.get(s).copied(),
        Expr::Unary { op, expr } => match op {
            UnaryOp::Neg => eval_const_int(&expr.node, consts)?.checked_neg(),
            _ => None,
        },
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_const_int(&lhs.node, consts)?;
            let r = eval_const_int(&rhs.node, consts)?;
            match op {
                BinOp::Add => l.checked_add(r),
                BinOp::Sub => l.checked_sub(r),
                BinOp::Mul => l.checked_mul(r),
                BinOp::Div if r != 0 => l.checked_div(r),
                BinOp::Mod if r != 0 => l.checked_rem(r),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(super) fn file_allows_two_time_pad(source: &str) -> bool {
    let mut seen_decl = false;
    for raw in source.lines() {
        let trimmed = raw.trim();
        if trimmed.is_empty() || trimmed.starts_with("//") {
            continue;
        }
        if !seen_decl
            && (trimmed.starts_with("@allow(") || trimmed.starts_with("[allow("))
            && trimmed.contains("two_time_pad")
        {
            return true;
        }
        if trimmed.starts_with("level ")
            || trimmed.starts_with("import ")
            || trimmed.starts_with("module ")
            || trimmed.starts_with("fn ")
            || trimmed.starts_with("scheme ")
            || trimmed.starts_with("protocol ")
            || trimmed.starts_with("game ")
            || trimmed.starts_with("theorem ")
            || trimmed.starts_with("lemma ")
        {
            seen_decl = true;
        }
    }
    false
}

pub(super) fn has_allow_two_time_pad(attrs: &[Attr]) -> bool {
    attrs.iter().any(|a| {
        a.name == "allow"
            && a.args.iter().any(|arg| {
                arg.name.is_none()
                    && matches!(
                        &arg.value.node,
                        Expr::Ident(s) | Expr::Str(s) if s == "two_time_pad"
                    )
            })
    })
}
