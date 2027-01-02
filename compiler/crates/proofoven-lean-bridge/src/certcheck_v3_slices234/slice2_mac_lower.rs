use super::common::find_secparam_value;
use proofoven_certcheck::core_v3_mac::MacExpr;
use proofoven_prover::bound_algebra::format_expr_compact;
use proofoven_syntax::{BinOp, Expr, Pattern, Spanned, Stmt, TopDecl, TypeExpr, UnaryOp};
use std::collections::{BTreeMap, BTreeSet};

// ============================================================================
// B. Slice 2: `.oven -> ProofCertificateV3Mac` (`CoreV3Mac`)
// ============================================================================

/// Evaluate a constant positive integer expression inside `Bits(expr)` (e.g. `Bits(1 + 0)`,
/// `Bits(lambda)`), returning `None` if non-constant, non-positive, or out of range (`DEEP-KRN-07`).
pub(super) fn eval_const_bits_expr(expr: &Expr, decls: &[&Spanned<TopDecl>]) -> Option<u32> {
    fn eval_i128(
        e: &Expr,
        decls: &[&Spanned<TopDecl>],
        visiting: &mut BTreeSet<String>,
    ) -> Option<i128> {
        match e {
            Expr::Int(n) => Some(*n),
            Expr::Ident(name) => {
                if let Some(v) = find_secparam_value(decls, name) {
                    return Some(v as i128);
                }
                if !visiting.insert(name.clone()) {
                    return None;
                }
                let mut res = None;
                for d in decls {
                    if let TopDecl::Const {
                        name: cname, value, ..
                    } = &d.node
                    {
                        if cname == name {
                            res = eval_i128(&value.node, decls, visiting);
                            break;
                        }
                    }
                }
                visiting.remove(name);
                res
            }
            Expr::Binary { op, lhs, rhs } => {
                let l = eval_i128(&lhs.node, decls, visiting)?;
                let r = eval_i128(&rhs.node, decls, visiting)?;
                match op {
                    BinOp::Add => l.checked_add(r),
                    BinOp::Sub => l.checked_sub(r),
                    BinOp::Mul => l.checked_mul(r),
                    BinOp::Div if r != 0 => l.checked_div(r),
                    BinOp::Pow if r >= 0 && r <= 32 => l.checked_pow(r as u32),
                    _ => None,
                }
            }
            Expr::Unary {
                op: UnaryOp::Neg,
                expr: inner,
            } => eval_i128(&inner.node, decls, visiting)?.checked_neg(),
            _ => None,
        }
    }
    let mut visiting = BTreeSet::new();
    let val = eval_i128(expr, decls, &mut visiting)?;
    if val > 0 && val <= 4096 {
        Some(val as u32)
    } else {
        None
    }
}

pub(super) fn extract_bits_width(ty: Option<&TypeExpr>, decls: &[&Spanned<TopDecl>]) -> Option<u32> {
    match ty? {
        TypeExpr::Bits(Some(expr)) => eval_const_bits_expr(&expr.node, decls),
        TypeExpr::Named { path, .. } if path.last().map(String::as_str) == Some("Byte") => Some(8),
        _ => None,
    }
}

pub(super) fn parse_prf_target_from_assumption(assumption_name: &str) -> Result<String, String> {
    let trimmed = assumption_name.trim();
    let Some((base, rest)) = trimmed.split_once('(') else {
        return Err(format!(
            "Slice 2 MAC assumption `{trimmed}` must specify a concrete PRF target like `PRF(F)`"
        ));
    };
    let base_clean = base.trim();
    if !matches!(base_clean, "PRF" | "PRP" | "BlockCipher") {
        return Err(format!(
            "Slice 2 MAC assumption `{trimmed}` uses unsupported base `{base_clean}` (expected PRF/PRP)"
        ));
    }
    let target = rest
        .strip_suffix(')')
        .unwrap_or(rest)
        .split(',')
        .next()
        .unwrap_or("")
        .trim();
    if target.is_empty() {
        return Err(format!(
            "Slice 2 MAC assumption `{trimmed}` has empty PRF target"
        ));
    }
    Ok(target.to_string())
}

fn callee_matches_prf_target(callee: &Expr, prf_target: &str) -> bool {
    match callee {
        Expr::Ident(name) => name == prf_target,
        Expr::Field { base, field } => {
            matches!(&base.node, Expr::Ident(obj) if obj == prf_target)
                && matches!(
                    field.as_str(),
                    "encrypt" | "eval" | "prf" | "apply" | "tag" | "mac"
                )
        }
        _ => false,
    }
}

/// AUD-KRN-01: Resolve named or positional arguments `(key, msg)` for a 2-arg PRF call.
pub(super) fn order_prf_call_args<'a>(
    args: &'a [proofoven_syntax::CallArg],
) -> Result<(&'a Spanned<Expr>, &'a Spanned<Expr>), String> {
    if args.len() != 2 {
        return Err(format!("PRF call expects 2 arguments, got {}", args.len()));
    }
    let has_named = args.iter().any(|a| a.name.is_some());
    if !has_named {
        return Ok((&args[0].value, &args[1].value));
    }
    let mut key_arg: Option<&'a Spanned<Expr>> = None;
    let mut msg_arg: Option<&'a Spanned<Expr>> = None;
    for arg in args {
        if let Some(name) = &arg.name {
            match name.as_str() {
                "k" | "key" | "sk" | "secret_key" | "prf_key" => {
                    if key_arg.is_some() {
                        return Err(format!("duplicate key named argument `{name}`"));
                    }
                    key_arg = Some(&arg.value);
                }
                "m" | "msg" | "pt" | "plaintext" | "x" | "input" | "data" | "block" => {
                    if msg_arg.is_some() {
                        return Err(format!("duplicate message named argument `{name}`"));
                    }
                    msg_arg = Some(&arg.value);
                }
                other => {
                    return Err(format!("unknown PRF named argument `{other}`"));
                }
            }
        } else if key_arg.is_none() {
            key_arg = Some(&arg.value);
        } else if msg_arg.is_none() {
            msg_arg = Some(&arg.value);
        } else {
            return Err("too many positional arguments to PRF call".to_string());
        }
    }
    match (key_arg, msg_arg) {
        (Some(k), Some(m)) => Ok((k, m)),
        _ => Err("PRF call missing key or message argument".to_string()),
    }
}

fn lower_mac_expr_ast(
    expr: &Expr,
    prf_target: &str,
    key_param: &str,
    msg_param: &str,
    tag_param: Option<&str>,
    locals: &BTreeMap<String, MacExpr>,
) -> MacExpr {
    match expr {
        Expr::Ident(name) => {
            if let Some(bound) = locals.get(name) {
                return bound.clone();
            }
            if name == key_param {
                MacExpr::Key
            } else if name == msg_param {
                MacExpr::Msg
            } else if tag_param == Some(name.as_str()) {
                MacExpr::TagArg
            } else {
                MacExpr::WrongMacOp(format!("unknown_ident:{name}"))
            }
        }
        Expr::Int(n) if *n >= 0 => MacExpr::ConstTag(*n as u64),
        Expr::Bool(b) => MacExpr::ConstTag(if *b { 1 } else { 0 }),
        Expr::Bits { raw, .. } => {
            let cleaned = raw.trim_start_matches("0b").trim_start_matches("0x");
            let v = u64::from_str_radix(cleaned, 16).unwrap_or(0);
            MacExpr::ConstTag(v)
        }
        Expr::HexBytes(bytes) => MacExpr::ConstTag(bytes.first().copied().unwrap_or(0) as u64),
        Expr::Call { callee, args, .. } => {
            // DEEP-KRN-06: Only lower calls to the declared PRF target `prf_target`,
            // NEVER arbitrary user functions like `LeakKey(k, m)`!
            if callee_matches_prf_target(&callee.node, prf_target) && args.len() == 2 {
                match order_prf_call_args(args) {
                    Ok((k_expr, m_expr)) => {
                        let k_arg = lower_mac_expr_ast(
                            &k_expr.node,
                            prf_target,
                            key_param,
                            msg_param,
                            tag_param,
                            locals,
                        );
                        let m_arg = lower_mac_expr_ast(
                            &m_expr.node,
                            prf_target,
                            key_param,
                            msg_param,
                            tag_param,
                            locals,
                        );
                        MacExpr::PrfEval(Box::new(k_arg), Box::new(m_arg))
                    }
                    Err(err) => MacExpr::WrongMacOp(format!("bad_prf_args:{err}")),
                }
            } else {
                MacExpr::WrongMacOp(format!("non_prf_call:{}", format_expr_compact(&callee.node)))
            }
        }
        Expr::Tuple(elems) if elems.len() == 2 => {
            let a = lower_mac_expr_ast(
                &elems[0].node,
                prf_target,
                key_param,
                msg_param,
                tag_param,
                locals,
            );
            let b = lower_mac_expr_ast(
                &elems[1].node,
                prf_target,
                key_param,
                msg_param,
                tag_param,
                locals,
            );
            MacExpr::LeakPair(Box::new(a), Box::new(b))
        }
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => {
            let l = lower_mac_expr_ast(&lhs.node, prf_target, key_param, msg_param, tag_param, locals);
            let r = lower_mac_expr_ast(&rhs.node, prf_target, key_param, msg_param, tag_param, locals);
            // Canonicalize `PrfEval(..) == TagArg` to `EqTag(TagArg, PrfEval(..))`.
            if matches!(r, MacExpr::TagArg) && !matches!(l, MacExpr::TagArg) {
                MacExpr::EqTag(Box::new(r), Box::new(l))
            } else {
                MacExpr::EqTag(Box::new(l), Box::new(r))
            }
        }
        other => MacExpr::WrongMacOp(format!("unsupported:{}", format_expr_compact(other))),
    }
}

pub(super) fn lower_mac_method_body(
    body: &[Spanned<Stmt>],
    prf_target: &str,
    key_param: &str,
    msg_param: &str,
    tag_param: Option<&str>,
) -> MacExpr {
    let mut locals: BTreeMap<String, MacExpr> = BTreeMap::new();
    let mut ret_expr: Option<MacExpr> = None;

    for sp in body {
        // DEEP-KRN-06: Fail closed on early/multiple return statements!
        if ret_expr.is_some() {
            return MacExpr::WrongMacOp("unreachable_stmt_after_return".to_string());
        }
        match &sp.node {
            Stmt::Assign { pattern, value, .. } => {
                let lowered = lower_mac_expr_ast(
                    &value.node,
                    prf_target,
                    key_param,
                    msg_param,
                    tag_param,
                    &locals,
                );
                match pattern {
                    Pattern::Ident(var) => {
                        locals.insert(var.clone(), lowered);
                    }
                    other => {
                        return MacExpr::WrongMacOp(format!("unsupported_pattern:{other:?}"));
                    }
                }
            }
            Stmt::Return(Some(expr)) => {
                ret_expr = Some(lower_mac_expr_ast(
                    &expr.node,
                    prf_target,
                    key_param,
                    msg_param,
                    tag_param,
                    &locals,
                ));
            }
            Stmt::Expr(expr) => {
                ret_expr = Some(lower_mac_expr_ast(
                    &expr.node,
                    prf_target,
                    key_param,
                    msg_param,
                    tag_param,
                    &locals,
                ));
            }
            // DEEP-KRN-06: Fail closed on ANY unsupported statement (`If`, `Match`, `Abort`, `Loop`, etc.)!
            other => {
                return MacExpr::WrongMacOp(format!("unsupported_stmt:{other:?}"));
            }
        }
    }

    ret_expr.unwrap_or_else(|| MacExpr::WrongMacOp("missing_return".to_string()))
}

/// DEEP-KRN-06: Verify MAC `keygen` samples a uniform key from `Bits(n)` (`n > 0`) and returns it
/// with no backdoor branches or constant keys.
pub(super) fn validate_mac_keygen(
    keygen_body: &[Spanned<Stmt>],
    decls: &[&Spanned<TopDecl>],
) -> Result<u32, String> {
    let mut sampled: BTreeMap<String, u32> = BTreeMap::new();
    let mut ret_key_bits: Option<u32> = None;

    for sp in keygen_body {
        if ret_key_bits.is_some() {
            return Err("MAC keygen has unreachable statement after return".to_string());
        }
        match &sp.node {
            Stmt::Sample {
                pattern: Pattern::Ident(var),
                dist,
                ..
            } => {
                let bits = match &dist.node {
                    Expr::Call { callee, args, .. }
                        if matches!(&callee.node, Expr::Ident(n) if n == "Bits")
                            && args.len() == 1 =>
                    {
                        eval_const_bits_expr(&args[0].value.node, decls)
                    }
                    _ => None,
                }
                .ok_or_else(|| {
                    format!(
                        "MAC keygen must sample key from Bits(n) with n > 0, found `{}`",
                        format_expr_compact(&dist.node)
                    )
                })?;
                sampled.insert(var.clone(), bits);
            }
            Stmt::Return(Some(expr)) => match &expr.node {
                Expr::Ident(v) => {
                    let Some(&bits) = sampled.get(v) else {
                        return Err(format!(
                            "MAC keygen returns non-sampled value `{v}` (constant/leaked key forbidden)"
                        ));
                    };
                    ret_key_bits = Some(bits);
                }
                other => {
                    return Err(format!(
                        "MAC keygen must return the sampled key variable, found `{}`",
                        format_expr_compact(other)
                    ));
                }
            },
            other => {
                return Err(format!(
                    "unsupported statement in MAC keygen: {other:?}"
                ));
            }
        }
    }

    ret_key_bits.ok_or_else(|| "MAC keygen missing return statement".to_string())
}
