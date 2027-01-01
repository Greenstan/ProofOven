use crate::ir_model::{ProtocolRole, RoleStep, SymTerm, SymbolicProtocolModel};
use std::collections::BTreeMap;

/// Swap `diff(L, R)` <-> `diff(R, L)` recursively inside a `SymTerm` (for O12 symmetry check).
pub fn swap_diff_in_model(model: &SymbolicProtocolModel) -> SymbolicProtocolModel {
    let mut swapped = model.clone();
    for role in &mut swapped.roles {
        for step in &mut role.steps {
            swap_diff_in_step(step);
        }
    }
    swapped
}

fn swap_diff_in_step(step: &mut RoleStep) {
    match step {
        RoleStep::Bind { term, .. } | RoleStep::Output { term } => swap_diff_in_term(term),
        RoleStep::Send { msg, .. } => swap_diff_in_term(msg),
        RoleStep::AssertEq { lhs, rhs } => {
            swap_diff_in_term(lhs);
            swap_diff_in_term(rhs);
        }
        RoleStep::Verify { cond } => swap_diff_in_term(cond),
        RoleStep::If {
            cond,
            then_steps,
            else_steps,
        } => {
            swap_diff_in_term(cond);
            for s in then_steps {
                swap_diff_in_step(s);
            }
            for s in else_steps {
                swap_diff_in_step(s);
            }
        }
        _ => {}
    }
}

fn swap_diff_in_term(term: &mut SymTerm) {
    match term {
        SymTerm::Diff { left, right } => {
            swap_diff_in_term(left);
            swap_diff_in_term(right);
            std::mem::swap(left, right);
        }
        SymTerm::Tuple(vs) => {
            for v in vs {
                swap_diff_in_term(v);
            }
        }
        SymTerm::Aenc { msg, pk } => {
            swap_diff_in_term(msg);
            swap_diff_in_term(pk);
        }
        SymTerm::Adec { ct, sk } => {
            swap_diff_in_term(ct);
            swap_diff_in_term(sk);
        }
        SymTerm::Senc { msg, key } => {
            swap_diff_in_term(msg);
            swap_diff_in_term(key);
        }
        SymTerm::Sdec { ct, key } => {
            swap_diff_in_term(ct);
            swap_diff_in_term(key);
        }
        SymTerm::Hash(x) => swap_diff_in_term(x),
        SymTerm::Hmac { key, msg } => {
            swap_diff_in_term(key);
            swap_diff_in_term(msg);
        }
        SymTerm::Sign { msg, sk } => {
            swap_diff_in_term(msg);
            swap_diff_in_term(sk);
        }
        SymTerm::DhExp { base, exp } => {
            swap_diff_in_term(base);
            swap_diff_in_term(exp);
        }
        SymTerm::Xor { lhs, rhs } | SymTerm::Eq { lhs, rhs } => {
            swap_diff_in_term(lhs);
            swap_diff_in_term(rhs);
        }
        SymTerm::FuncApp { args, .. } => {
            for a in args {
                swap_diff_in_term(a);
            }
        }
        _ => {}
    }
}

/// Split a role's sequential steps into MSR rule segments:
/// - New segment starts on every `Recv` (except if the current segment only has `FreshNonce`/`Bind` before the first `Recv`? Actually starting a new rule whenever a segment already has a `Send` or `KeystreamUse` or already had a `Recv` ensures:
///   - `Init_1`: `FreshNonce + Send`
///   - `Init_2`: `Recv + Bind + Send + Output`
///   - `Resp_1`: `Recv + FreshNonce + Bind + Send`
///   - `Resp_2`: `Recv + Bind + Output`
///   - `Supplicant_2` & `Supplicant_3` (splitting consecutive `KeystreamUse` into separate rules so `#i < #j`!)
pub(super) fn split_role_into_rule_segments(steps: &[RoleStep]) -> Vec<Vec<RoleStep>> {
    let mut segments: Vec<Vec<RoleStep>> = Vec::new();
    let mut current: Vec<RoleStep> = Vec::new();
    let mut current_has_send = false;
    let mut current_has_recv = false;
    let mut current_has_ks = false;

    for step in steps {
        let split_before = match step {
            RoleStep::Recv { .. } => current_has_send || current_has_recv,
            RoleStep::KeystreamUse { .. } => current_has_ks,
            _ => false,
        };
        if split_before && !current.is_empty() {
            segments.push(std::mem::take(&mut current));
            current_has_send = false;
            current_has_recv = false;
            current_has_ks = false;
        }
        match step {
            RoleStep::Send { .. } => current_has_send = true,
            RoleStep::Recv { .. } => current_has_recv = true,
            RoleStep::KeystreamUse { .. } => current_has_ks = true,
            _ => {}
        }
        current.push(step.clone());
    }
    if !current.is_empty() {
        segments.push(current);
    }
    segments
}

pub(super) fn role_agent_var(role: &ProtocolRole) -> String {
    format!("$agent_{}", role.safe_name.to_ascii_lowercase())
}

pub(super) fn peer_agent_var(role: &ProtocolRole) -> String {
    let peer = role
        .peer_role
        .as_deref()
        .unwrap_or("peer")
        .to_ascii_lowercase();
    if peer == role.safe_name.to_ascii_lowercase() {
        "$agent_peer".to_string()
    } else {
        format!("$agent_{peer}")
    }
}

#[cfg(test)]
pub(super) fn replace_ident_token(input: &str, target: &str, replacement: &str) -> String {
    if target.is_empty() {
        return input.to_string();
    }
    let bytes = input.as_bytes();
    let len = bytes.len();
    let mut out = String::with_capacity(input.len());
    let mut i = 0usize;
    let mut in_squote = false;
    while i < len {
        if in_squote {
            if bytes[i] == b'\'' {
                in_squote = false;
            }
            out.push(bytes[i] as char);
            i += 1;
            continue;
        }
        if bytes[i] == b'\'' {
            in_squote = true;
            out.push('\'');
            i += 1;
            continue;
        }
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let tok = &input[start..i];
            let prev_is_sigil = start > 0 && matches!(bytes[start - 1], b'$' | b'~');
            let next_is_lparen = i < len && bytes[i] == b'(';
            if tok == target && !prev_is_sigil && !next_is_lparen {
                out.push_str(replacement);
            } else {
                out.push_str(tok);
            }
        } else {
            out.push(bytes[i] as char);
            i += 1;
        }
    }
    out
}

pub(super) fn lookup_term_expr(var: &str, env: &BTreeMap<String, String>) -> Option<String> {
    if let Some(v) = env.get(var) {
        return Some(v.clone());
    }
    if let Some(stem) = var.strip_suffix("_rec") {
        if let Some(v) = env.get(stem) {
            return Some(v.clone());
        }
    }
    None
}

pub(super) fn resolve_agree_tuple(
    agree_vars: &[String],
    env: &BTreeMap<String, String>,
) -> Option<String> {
    let mut parts = Vec::with_capacity(agree_vars.len());
    for v in agree_vars {
        parts.push(lookup_term_expr(v, env)?);
    }
    if parts.len() == 1 {
        Some(parts.remove(0))
    } else {
        Some(format!("<{}>", parts.join(", ")))
    }
}
