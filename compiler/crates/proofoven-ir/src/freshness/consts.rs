use proofoven_syntax::lexer::{tokenize, TokenKind};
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
            TopDecl::Module { params, body, .. }
            | TopDecl::Scheme { params, body, .. }
            | TopDecl::Algebra { params, body, .. } => {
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

pub(super) fn eval_const_bool(expr: &Expr, consts: &BTreeMap<String, i64>) -> Option<bool> {
    match expr {
        Expr::Bool(b) => Some(*b),
        Expr::Unary {
            op: UnaryOp::Not,
            expr,
        } => eval_const_bool(&expr.node, consts).map(|b| !b),
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::And => match (
                eval_const_bool(&lhs.node, consts),
                eval_const_bool(&rhs.node, consts),
            ) {
                (Some(false), _) | (_, Some(false)) => Some(false),
                (Some(a), Some(b)) => Some(a && b),
                _ => None,
            },
            BinOp::Or => match (
                eval_const_bool(&lhs.node, consts),
                eval_const_bool(&rhs.node, consts),
            ) {
                (Some(true), _) | (_, Some(true)) => Some(true),
                (Some(a), Some(b)) => Some(a || b),
                _ => None,
            },
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let l = eval_const_int(&lhs.node, consts)?;
                let r = eval_const_int(&rhs.node, consts)?;
                Some(match op {
                    BinOp::Eq => l == r,
                    BinOp::Ne => l != r,
                    BinOp::Lt => l < r,
                    BinOp::Le => l <= r,
                    BinOp::Gt => l > r,
                    BinOp::Ge => l >= r,
                    _ => false,
                })
            }
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn static_for_trip_count(iter: &Expr, consts: &BTreeMap<String, i64>) -> Option<usize> {
    match iter {
        Expr::Range {
            start,
            end,
            inclusive,
        } => {
            let s = eval_const_int(&start.node, consts)?;
            let e = eval_const_int(&end.node, consts)?;
            let diff = e.checked_sub(s)?;
            if *inclusive {
                if diff < 0 {
                    Some(0)
                } else {
                    usize::try_from(diff.checked_add(1)?).ok()
                }
            } else if diff <= 0 {
                Some(0)
            } else {
                usize::try_from(diff).ok()
            }
        }
        Expr::List(xs) | Expr::Tuple(xs) | Expr::Set(xs) => Some(xs.len()),
        Expr::Map(xs) => Some(xs.len()),
        _ => None,
    }
}

fn decode_hex_str(s: &str) -> Option<String> {
    let trimmed = s.trim();
    let stripped = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
        .unwrap_or(trimmed);
    let mut digits = String::with_capacity(stripped.len());
    for b in stripped.bytes() {
        match b {
            b' ' | b'\t' | b'_' => {}
            b'0'..=b'9' | b'a'..=b'f' => digits.push(b as char),
            b'A'..=b'F' => digits.push((b as char).to_ascii_lowercase()),
            _ => return None,
        }
    }
    (digits.len() % 2 == 0).then_some(digits)
}

fn canonical_bigint_key(s: &str) -> String {
    let cleaned: String = s.chars().filter(|c| *c != '_').collect();
    if let Ok(n) = cleaned.parse::<i128>() {
        return format!("int:{n}");
    }
    let (neg, rest) = match cleaned.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, cleaned.strip_prefix('+').unwrap_or(&cleaned)),
    };
    let trimmed = rest.trim_start_matches('0');
    if trimmed.is_empty() {
        "int:0".to_string()
    } else if neg {
        format!("int:-{trimmed}")
    } else {
        format!("int:{trimmed}")
    }
}

/// Canonical string key if `expr` is a concrete constant literal (e.g., `Hex("00..01")`,
/// `hex"..."`, `Bits`, `HexBytes`, `Int`, `BigInt`, `Str`, `Bool`).
pub(super) fn const_literal_key(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Int(n) => Some(format!("int:{n}")),
        Expr::BigInt(s) => Some(canonical_bigint_key(s)),
        Expr::Bool(b) => Some(format!("bool:{b}")),
        Expr::Str(s) => Some(format!("str:{s}")),
        Expr::Bits { raw, width } => Some(format!("bits:{raw}:{width:?}")),
        Expr::HexBytes(bs) => Some(format!(
            "hex:{}",
            bs.iter().map(|b| format!("{b:02x}")).collect::<String>()
        )),
        Expr::Call { callee, args, .. } if args.len() == 1 => {
            let name = match &callee.node {
                Expr::Ident(s) => s.as_str(),
                Expr::Field { field, .. } => field.as_str(),
                _ => return None,
            };
            match name {
                "Hex" | "hex" | "HEX" => match &args[0].value.node {
                    Expr::Str(s) => decode_hex_str(s).map(|h| format!("hex:{h}")),
                    Expr::HexBytes(_) => const_literal_key(&args[0].value.node),
                    other => const_literal_key(other).map(|inner| format!("hex({inner})")),
                },
                "Bytes" | "bytes" | "Bits" | "bits" => const_literal_key(&args[0].value.node)
                    .map(|inner| format!("{}({inner})", name.to_ascii_lowercase())),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Detect file-header `@allow(two_time_pad)` / `[allow(two_time_pad)]` strictly from the
/// tokenized stream before `level` / `import` (`R3-INV-08` / `DS:EXT-GW5-133`).
/// Comments (`// ...`, `/* ... */`) and strings can never suppress `E_TYPE_NONCE_REUSE`.
pub(super) fn file_allows_two_time_pad(source: &str) -> bool {
    let Ok(tokens) = tokenize(source) else {
        return false;
    };
    let mut i = 0usize;
    let mut found_allow = false;
    while i < tokens.len() {
        match &tokens[i].kind {
            TokenKind::Newline | TokenKind::Semicolon => {
                i += 1;
            }
            TokenKind::At
                if matches!(tokens.get(i + 1).map(|t| &t.kind), Some(TokenKind::Ident(s)) if s == "allow")
                    && matches!(tokens.get(i + 2).map(|t| &t.kind), Some(TokenKind::LParen)) =>
            {
                let mut j = i + 3;
                let mut matched = false;
                while j < tokens.len() {
                    match &tokens[j].kind {
                        TokenKind::RParen => break,
                        TokenKind::Ident(tag) | TokenKind::Str(tag) if tag == "two_time_pad" => {
                            matched = true;
                        }
                        TokenKind::Comma => {}
                        _ => {
                            matched = false;
                            while j < tokens.len() && !matches!(tokens[j].kind, TokenKind::RParen) {
                                j += 1;
                            }
                            break;
                        }
                    }
                    j += 1;
                }
                if matched && matches!(tokens.get(j).map(|t| &t.kind), Some(TokenKind::RParen)) {
                    found_allow = true;
                }
                i = j.saturating_add(1);
            }
            TokenKind::LBracket
                if matches!(tokens.get(i + 1).map(|t| &t.kind), Some(TokenKind::Ident(s)) if s == "allow")
                    && matches!(tokens.get(i + 2).map(|t| &t.kind), Some(TokenKind::LParen)) =>
            {
                let mut j = i + 3;
                let mut matched = false;
                while j < tokens.len() {
                    match &tokens[j].kind {
                        TokenKind::RParen => break,
                        TokenKind::Ident(tag) | TokenKind::Str(tag) if tag == "two_time_pad" => {
                            matched = true;
                        }
                        TokenKind::Comma => {}
                        _ => {
                            matched = false;
                            while j < tokens.len() && !matches!(tokens[j].kind, TokenKind::RParen) {
                                j += 1;
                            }
                            break;
                        }
                    }
                    j += 1;
                }
                if matched
                    && matches!(tokens.get(j).map(|t| &t.kind), Some(TokenKind::RParen))
                    && matches!(tokens.get(j + 1).map(|t| &t.kind), Some(TokenKind::RBracket))
                {
                    found_allow = true;
                }
                i = j.saturating_add(2);
            }
            TokenKind::Import => return found_allow,
            TokenKind::Ident(kw) if kw == "level" => return found_allow,
            _ => break,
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
