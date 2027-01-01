use std::collections::{BTreeMap, BTreeSet};

use super::canon_ir::{CanonExpr, CanonUnaryOp, is_internal_canon_callee};
use super::deep_crypto::DeepCryptoExpr;

/// Length-prefixed, `$`-free, S-expression-safe injective string encoder for distribution args
/// (`Kimi:RT-1-32`, `DS:EXT-GW5-210`).
pub(super) fn dist_enc_str(s: &str) -> String {
    if s.is_empty() {
        return "e0_".to_string();
    }
    if s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
        format!("r{}_{s}_", s.len())
    } else {
        use std::fmt::Write as _;
        let mut hex = String::with_capacity(s.len() * 2);
        for b in s.as_bytes() {
            let _ = write!(&mut hex, "{b:02x}");
        }
        format!("h{}_{hex}_", hex.len())
    }
}

fn dist_dec_str(s: &str) -> Option<(String, &str)> {
    if let Some(rest) = s.strip_prefix("e0_") {
        return Some((String::new(), rest));
    }
    if let Some(rest) = s.strip_prefix('r') {
        let (len_s, after) = rest.split_once('_')?;
        let len: usize = len_s.parse().ok()?;
        let bytes = after.as_bytes();
        if bytes.len() <= len || bytes[len] != b'_' {
            return None;
        }
        let val = std::str::from_utf8(&bytes[..len]).ok()?.to_string();
        return Some((val, &after[len + 1..]));
    }
    if let Some(rest) = s.strip_prefix('h') {
        let (len_s, after) = rest.split_once('_')?;
        let hex_len: usize = len_s.parse().ok()?;
        if hex_len % 2 != 0 || after.len() <= hex_len || after.as_bytes()[hex_len] != b'_' {
            return None;
        }
        let hex = &after[..hex_len];
        let mut bytes = Vec::with_capacity(hex_len / 2);
        for i in (0..hex_len).step_by(2) {
            bytes.push(u8::from_str_radix(&hex[i..i + 2], 16).ok()?);
        }
        let val = String::from_utf8(bytes).ok()?;
        return Some((val, &after[hex_len + 1..]));
    }
    None
}

/// Provably injective prefix-free AST serialization for distribution arguments (`Kimi:RT-1-32`):
/// distinguishes unary negation (`Uneg_...`) from `neg_x` (`Vr5_neg_x_`), and call arity/name
/// boundaries (`Cr1_p_A2_Ip1_Ip2_`) from underscore identifiers (`Cr3_p_1_A1_Ip2_`).
pub(super) fn canon_expr_dist_arg_env(e: &CanonExpr, var_types: &BTreeMap<String, String>) -> String {
    match e {
        CanonExpr::Int(n) => {
            if *n < 0 {
                format!("In{}_", n.unsigned_abs())
            } else {
                format!("Ip{n}_")
            }
        }
        CanonExpr::Bool(b) => {
            if *b {
                "Bt_".to_string()
            } else {
                "Bf_".to_string()
            }
        }
        CanonExpr::Str(s) => format!("S{}", dist_enc_str(s)),
        CanonExpr::Var(v) => {
            let mapped = var_types.get(v).map(String::as_str).unwrap_or(v.as_str());
            format!("V{}", dist_enc_str(mapped))
        }
        CanonExpr::Unary { op, expr } => {
            let tag = match op {
                CanonUnaryOp::Neg => "neg",
                CanonUnaryOp::BitNot => "bnot",
                CanonUnaryOp::Not => "not",
            };
            format!("U{tag}_{}", canon_expr_dist_arg_env(expr, var_types))
        }
        CanonExpr::Binary { op, lhs, rhs } => format!(
            "B{op:?}_{}{}",
            canon_expr_dist_arg_env(lhs, var_types),
            canon_expr_dist_arg_env(rhs, var_types)
        ),
        CanonExpr::Call { callee, args } => {
            let mut out = format!("C{}A{}_", dist_enc_str(callee), args.len());
            for a in args {
                out.push_str(&canon_expr_dist_arg_env(a, var_types));
            }
            out
        }
        CanonExpr::Tuple(xs) => {
            let mut out = format!("T{}_", xs.len());
            for x in xs {
                out.push_str(&canon_expr_dist_arg_env(x, var_types));
            }
            out
        }
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => format!(
            "F{}{}{}",
            canon_expr_dist_arg_env(cond, var_types),
            canon_expr_dist_arg_env(then_expr, var_types),
            canon_expr_dist_arg_env(else_expr, var_types)
        ),
        CanonExpr::Lambda { params, body } => {
            let mut inner = var_types.clone();
            let mut out = format!("L{}_", params.len());
            for p in params {
                inner.remove(p);
                out.push_str(&dist_enc_str(p));
            }
            out.push_str(&canon_expr_dist_arg_env(body, &inner));
            out
        }
        CanonExpr::MatchArmAssign { target, value } => {
            let mapped = var_types
                .get(target)
                .map(String::as_str)
                .unwrap_or(target.as_str());
            format!(
                "M{}{}",
                dist_enc_str(mapped),
                canon_expr_dist_arg_env(value, var_types)
            )
        }
        CanonExpr::StmtMatch { scrutinee, arms } => {
            let mut out = format!(
                "X{}A{}_",
                canon_expr_dist_arg_env(scrutinee, var_types),
                arms.len()
            );
            for arm in arms {
                out.push_str(&canon_expr_dist_arg_env(arm, var_types));
            }
            out
        }
        CanonExpr::BranchDepthCutoff { depth, captured } => {
            let mut out = format!("D{depth}_A{}_", captured.len());
            for c in captured {
                out.push_str(&canon_expr_dist_arg_env(c, var_types));
            }
            out
        }
    }
}

/// Walk a prefix-free encoded distribution argument, collecting free variables and optionally
/// applying a capture-avoiding variable-to-variable substitution (`DS:EXT-GW5-210`).
fn dist_walk_arg<'a>(
    input: &'a str,
    bound: &mut BTreeSet<String>,
    free_vars: &mut BTreeSet<String>,
    subst: &BTreeMap<String, String>,
    out: &mut String,
) -> Option<&'a str> {
    let mut chars = input.chars();
    let tag = chars.next()?;
    let rest = chars.as_str();
    match tag {
        'I' => {
            let sign = rest.chars().next()?;
            if sign != 'p' && sign != 'n' {
                return None;
            }
            let after_sign = &rest[1..];
            let end = after_sign.find('_')?;
            out.push_str(&input[..2 + end + 1]);
            Some(&after_sign[end + 1..])
        }
        'B' => {
            if let Some(r) = rest.strip_prefix("t_") {
                out.push_str("Bt_");
                Some(r)
            } else if let Some(r) = rest.strip_prefix("f_") {
                out.push_str("Bf_");
                Some(r)
            } else {
                let op_end = rest.find('_')?;
                out.push_str(&input[..1 + op_end + 1]);
                let r1 = dist_walk_arg(&rest[op_end + 1..], bound, free_vars, subst, out)?;
                dist_walk_arg(r1, bound, free_vars, subst, out)
            }
        }
        'S' => {
            let (s, r) = dist_dec_str(rest)?;
            out.push('S');
            out.push_str(&dist_enc_str(&s));
            Some(r)
        }
        'V' => {
            let (name, r) = dist_dec_str(rest)?;
            if !bound.contains(&name) {
                free_vars.insert(name.clone());
            }
            let mapped = subst.get(&name).map(String::as_str).unwrap_or(&name);
            out.push('V');
            out.push_str(&dist_enc_str(mapped));
            Some(r)
        }
        'U' => {
            let op_end = rest.find('_')?;
            out.push_str(&input[..1 + op_end + 1]);
            dist_walk_arg(&rest[op_end + 1..], bound, free_vars, subst, out)
        }
        'C' => {
            let (callee, r0) = dist_dec_str(rest)?;
            let r_after_a = r0.strip_prefix('A')?;
            let cnt_end = r_after_a.find('_')?;
            let cnt: usize = r_after_a[..cnt_end].parse().ok()?;
            let new_callee = if !is_internal_canon_callee(&callee) {
                if !bound.contains(&callee) {
                    free_vars.insert(callee.clone());
                }
                subst.get(&callee).cloned().unwrap_or(callee)
            } else {
                callee
            };
            out.push('C');
            out.push_str(&dist_enc_str(&new_callee));
            out.push('A');
            out.push_str(&cnt.to_string());
            out.push('_');
            let mut cur = &r_after_a[cnt_end + 1..];
            for _ in 0..cnt {
                cur = dist_walk_arg(cur, bound, free_vars, subst, out)?;
            }
            Some(cur)
        }
        'T' => {
            let cnt_end = rest.find('_')?;
            let cnt: usize = rest[..cnt_end].parse().ok()?;
            out.push('T');
            out.push_str(&cnt.to_string());
            out.push('_');
            let mut cur = &rest[cnt_end + 1..];
            for _ in 0..cnt {
                cur = dist_walk_arg(cur, bound, free_vars, subst, out)?;
            }
            Some(cur)
        }
        'F' => {
            out.push('F');
            let r1 = dist_walk_arg(rest, bound, free_vars, subst, out)?;
            let r2 = dist_walk_arg(r1, bound, free_vars, subst, out)?;
            dist_walk_arg(r2, bound, free_vars, subst, out)
        }
        'L' => {
            let cnt_end = rest.find('_')?;
            let cnt: usize = rest[..cnt_end].parse().ok()?;
            out.push('L');
            out.push_str(&cnt.to_string());
            out.push('_');
            let mut cur = &rest[cnt_end + 1..];
            let mut params = Vec::with_capacity(cnt);
            for _ in 0..cnt {
                let (p, next) = dist_dec_str(cur)?;
                params.push(p);
                cur = next;
            }
            // Collect all identifiers occurring in the lambda body so freshly alpha-renamed
            // binders cannot capture or collide with any existing identifier.
            let mut body_idents = BTreeSet::new();
            let mut dummy_out = String::new();
            let mut empty_bound = BTreeSet::new();
            let empty_subst = BTreeMap::new();
            let _ = dist_walk_arg(cur, &mut empty_bound, &mut body_idents, &empty_subst, &mut dummy_out);

            let mut inner_subst = subst.clone();
            let active_targets: BTreeSet<String> = inner_subst
                .iter()
                .filter(|(k, _)| !params.contains(k))
                .map(|(_, v)| v.clone())
                .collect();
            let mut chosen_fresh: BTreeSet<String> = BTreeSet::new();
            for p in &params {
                if active_targets.contains(p) {
                    let mut idx = 0usize;
                    let fresh = loop {
                        let cand = format!("{p}__lam{idx}");
                        if !bound.contains(&cand)
                            && !params.contains(&cand)
                            && !body_idents.contains(&cand)
                            && !inner_subst.contains_key(&cand)
                            && !inner_subst.values().any(|v| v == &cand)
                            && !chosen_fresh.contains(&cand)
                        {
                            break cand;
                        }
                        idx += 1;
                    };
                    chosen_fresh.insert(fresh.clone());
                    out.push_str(&dist_enc_str(&fresh));
                    inner_subst.insert(p.clone(), fresh);
                } else {
                    out.push_str(&dist_enc_str(p));
                    inner_subst.remove(p);
                }
            }
            let mut inserted = Vec::with_capacity(cnt);
            for p in &params {
                if bound.insert(p.clone()) {
                    inserted.push(p.clone());
                }
            }
            let r_end = dist_walk_arg(cur, bound, free_vars, &inner_subst, out)?;
            for p in inserted {
                bound.remove(&p);
            }
            Some(r_end)
        }
        'M' => {
            let (target, r0) = dist_dec_str(rest)?;
            if !bound.contains(&target) {
                free_vars.insert(target.clone());
            }
            let mapped = subst.get(&target).map(String::as_str).unwrap_or(&target);
            out.push('M');
            out.push_str(&dist_enc_str(mapped));
            dist_walk_arg(r0, bound, free_vars, subst, out)
        }
        'X' => {
            out.push('X');
            let r0 = dist_walk_arg(rest, bound, free_vars, subst, out)?;
            let r_after_a = r0.strip_prefix('A')?;
            let cnt_end = r_after_a.find('_')?;
            let cnt: usize = r_after_a[..cnt_end].parse().ok()?;
            out.push('A');
            out.push_str(&cnt.to_string());
            out.push('_');
            let mut cur = &r_after_a[cnt_end + 1..];
            for _ in 0..cnt {
                cur = dist_walk_arg(cur, bound, free_vars, subst, out)?;
            }
            Some(cur)
        }
        'D' => {
            let depth_end = rest.find('_')?;
            let depth_str = &rest[..depth_end];
            depth_str.parse::<usize>().ok()?;
            let r_after_a = rest[depth_end + 1..].strip_prefix('A')?;
            let cnt_end = r_after_a.find('_')?;
            let cnt: usize = r_after_a[..cnt_end].parse().ok()?;
            out.push('D');
            out.push_str(depth_str);
            out.push_str("_A");
            out.push_str(&cnt.to_string());
            out.push('_');
            let mut cur = &r_after_a[cnt_end + 1..];
            for _ in 0..cnt {
                cur = dist_walk_arg(cur, bound, free_vars, subst, out)?;
            }
            Some(cur)
        }
        _ => None,
    }
}

pub(super) fn transform_dist_vars(dist: &str, rename: Option<(&str, &str)>) -> (BTreeSet<String>, String) {
    let mut free = BTreeSet::new();
    let subst: BTreeMap<String, String> = rename
        .into_iter()
        .map(|(from, to)| (from.to_string(), to.to_string()))
        .collect();
    for prefix in ["$bits$sym$", "$zq$sym$", "$zqstar$sym$"] {
        if let Some(sym) = dist.strip_prefix(prefix) {
            free.insert(sym.to_string());
            if let Some((from, to)) = rename {
                if sym == from {
                    return (free, format!("{prefix}{to}"));
                }
            }
            return (free, dist.to_string());
        }
    }
    for prefix in ["$bits$expr$", "$zq$expr$", "$zqstar$expr$"] {
        if let Some(enc) = dist.strip_prefix(prefix) {
            let mut out = String::new();
            let mut bound = BTreeSet::new();
            if dist_walk_arg(enc, &mut bound, &mut free, &subst, &mut out) == Some("") {
                return (free, format!("{prefix}{out}"));
            }
            return (free, dist.to_string());
        }
    }
    for prefix in ["$dist$uniform$range$", "$dist$uniform$range_inc$"] {
        if let Some(rest) = dist.strip_prefix(prefix) {
            if let Some((a, b)) = rest.split_once('$') {
                let mut oa = String::new();
                let mut ob = String::new();
                let mut bound = BTreeSet::new();
                let ok_a = dist_walk_arg(a, &mut bound, &mut free, &subst, &mut oa) == Some("");
                let ok_b = dist_walk_arg(b, &mut bound, &mut free, &subst, &mut ob) == Some("");
                if ok_a && ok_b {
                    return (free, format!("{prefix}{oa}${ob}"));
                }
            }
            return (free, dist.to_string());
        }
    }
    if let Some(rest) = dist.strip_prefix("$dist$c$") {
        let parts: Vec<&str> = rest.split('$').collect();
        if parts.len() >= 2 {
            let mut new_parts = vec![parts[0].to_string(), parts[1].to_string()];
            let mut ok = true;
            for p in &parts[2..] {
                let mut op = String::new();
                let mut bound = BTreeSet::new();
                if dist_walk_arg(p, &mut bound, &mut free, &subst, &mut op) == Some("") {
                    new_parts.push(op);
                } else {
                    ok = false;
                    new_parts.push((*p).to_string());
                }
            }
            if ok {
                return (free, format!("$dist$c${}", new_parts.join("$")));
            }
        }
        return (free, dist.to_string());
    }
    if let Some(enc) = dist.strip_prefix("$dist$") {
        if !enc.starts_with("empty$") && !enc.starts_with("nonempty$") {
            let mut out = String::new();
            let mut bound = BTreeSet::new();
            if dist_walk_arg(enc, &mut bound, &mut free, &subst, &mut out) == Some("") {
                return (free, format!("$dist${out}"));
            }
        }
    }
    (free, dist.to_string())
}

pub(super) fn dist_free_vars(dist: &str) -> BTreeSet<String> {
    transform_dist_vars(dist, None).0
}

pub(super) fn dist_has_free_var(dist: &str, var: &str) -> bool {
    dist_free_vars(dist).contains(var)
}

pub(super) fn subst_var_in_dist(dist: &str, from: &str, repl: &DeepCryptoExpr) -> String {
    if !dist_has_free_var(dist, from) {
        return dist.to_string();
    }
    match repl {
        DeepCryptoExpr::Var(to) => transform_dist_vars(dist, Some((from, to))).1,
        other => format!(
            "$dist$subst${}${}${}",
            dist_enc_str(dist),
            dist_enc_str(from),
            dist_enc_str(&other.to_sexp())
        ),
    }
}

pub(super) fn canon_signed_int_lit(e: &CanonExpr) -> Option<i128> {
    match e {
        CanonExpr::Int(n) => Some(*n),
        CanonExpr::Unary {
            op: CanonUnaryOp::Neg,
            expr,
        } => canon_signed_int_lit(expr).and_then(|v| v.checked_neg()),
        _ => None,
    }
}

