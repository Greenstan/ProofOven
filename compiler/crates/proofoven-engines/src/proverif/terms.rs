use crate::ir_model::{ModelError, ProtocolRole, RecvExpect, RecvPatternItem, RoleStep, SymTerm};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn collect_step_consts(step: &RoleStep, out: &mut BTreeSet<String>) {
    match step {
        RoleStep::FreshNonce { .. }
        | RoleStep::FreshSessionKey { .. }
        | RoleStep::Recv { .. }
        | RoleStep::KeystreamUse { .. } => {}
        RoleStep::Bind { term, .. } | RoleStep::Output { term } => collect_term_consts(term, out),
        RoleStep::Send { msg, .. } => collect_term_consts(msg, out),
        RoleStep::AssertEq { lhs, rhs } => {
            collect_term_consts(lhs, out);
            collect_term_consts(rhs, out);
        }
        RoleStep::Verify { cond } => collect_term_consts(cond, out),
        RoleStep::If {
            cond,
            then_steps,
            else_steps,
        } => {
            collect_term_consts(cond, out);
            for s in then_steps {
                collect_step_consts(s, out);
            }
            for s in else_steps {
                collect_step_consts(s, out);
            }
        }
    }
}

pub(super) fn is_total_pure_hoistable_term(term: &SymTerm) -> bool {
    match term {
        SymTerm::Var(_)
        | SymTerm::Const(_)
        | SymTerm::SymKey(_)
        | SymTerm::PublicMsg(_)
        | SymTerm::Gen => true,
        SymTerm::Tuple(vs) => vs.iter().all(is_total_pure_hoistable_term),
        SymTerm::Aenc { msg, pk } => {
            is_total_pure_hoistable_term(msg) && is_total_pure_hoistable_term(pk)
        }
        SymTerm::Senc { msg, key } => {
            is_total_pure_hoistable_term(msg) && is_total_pure_hoistable_term(key)
        }
        SymTerm::Hash(x) => is_total_pure_hoistable_term(x),
        SymTerm::Hmac { key, msg } => {
            is_total_pure_hoistable_term(key) && is_total_pure_hoistable_term(msg)
        }
        SymTerm::Sign { msg, sk } => {
            is_total_pure_hoistable_term(msg) && is_total_pure_hoistable_term(sk)
        }
        SymTerm::DhExp { base, exp } => {
            is_total_pure_hoistable_term(base) && is_total_pure_hoistable_term(exp)
        }
        SymTerm::Xor { lhs, rhs } => {
            is_total_pure_hoistable_term(lhs) && is_total_pure_hoistable_term(rhs)
        }
        SymTerm::PartyId(_)
        | SymTerm::PubKey { .. }
        | SymTerm::SecKey { .. }
        | SymTerm::Adec { .. }
        | SymTerm::Sdec { .. }
        | SymTerm::Diff { .. }
        | SymTerm::Eq { .. }
        | SymTerm::FuncApp { .. } => false,
    }
}

pub(super) fn collect_term_vars(term: &SymTerm, out: &mut BTreeSet<String>) {
    match term {
        SymTerm::Var(v) => {
            out.insert(v.clone());
        }
        SymTerm::Const(_)
        | SymTerm::PartyId(_)
        | SymTerm::PubKey { .. }
        | SymTerm::SecKey { .. }
        | SymTerm::SymKey(_)
        | SymTerm::PublicMsg(_)
        | SymTerm::Gen => {}
        SymTerm::Tuple(vs) => vs.iter().for_each(|v| collect_term_vars(v, out)),
        SymTerm::Aenc { msg, pk } => {
            collect_term_vars(msg, out);
            collect_term_vars(pk, out);
        }
        SymTerm::Adec { ct, sk } => {
            collect_term_vars(ct, out);
            collect_term_vars(sk, out);
        }
        SymTerm::Senc { msg, key } => {
            collect_term_vars(msg, out);
            collect_term_vars(key, out);
        }
        SymTerm::Sdec { ct, key } => {
            collect_term_vars(ct, out);
            collect_term_vars(key, out);
        }
        SymTerm::Hash(x) => collect_term_vars(x, out),
        SymTerm::Hmac { key, msg } => {
            collect_term_vars(key, out);
            collect_term_vars(msg, out);
        }
        SymTerm::Sign { msg, sk } => {
            collect_term_vars(msg, out);
            collect_term_vars(sk, out);
        }
        SymTerm::DhExp { base, exp } => {
            collect_term_vars(base, out);
            collect_term_vars(exp, out);
        }
        SymTerm::Xor { lhs, rhs } => {
            collect_term_vars(lhs, out);
            collect_term_vars(rhs, out);
        }
        SymTerm::Diff { left, right } => {
            collect_term_vars(left, out);
            collect_term_vars(right, out);
        }
        SymTerm::Eq { lhs, rhs } => {
            collect_term_vars(lhs, out);
            collect_term_vars(rhs, out);
        }
        SymTerm::FuncApp { args, .. } => {
            args.iter().for_each(|a| collect_term_vars(a, out));
        }
    }
}

pub(super) fn recv_referenced_or_bound_vars(
    msg_var: &str,
    expect: &RecvExpect,
) -> BTreeSet<String> {
    let mut vars = BTreeSet::new();
    vars.insert(msg_var.to_string());
    match expect {
        RecvExpect::RawVar => {}
        RecvExpect::AencSingle { item } => match item {
            RecvPatternItem::CheckVar(v) | RecvPatternItem::BindVar(v) => {
                vars.insert(v.clone());
            }
            RecvPatternItem::CheckPeer | RecvPatternItem::BindPeer => {}
        },
        RecvExpect::AencTuple { items } | RecvExpect::PlainTuple { items } => {
            for item in items {
                match item {
                    RecvPatternItem::CheckVar(v) | RecvPatternItem::BindVar(v) => {
                        vars.insert(v.clone());
                    }
                    RecvPatternItem::CheckPeer | RecvPatternItem::BindPeer => {}
                }
            }
        }
    }
    vars
}

pub(super) fn collect_term_consts(term: &SymTerm, out: &mut BTreeSet<String>) {
    match term {
        SymTerm::Const(c) | SymTerm::PublicMsg(c) => {
            out.insert(c.clone());
        }
        SymTerm::Var(_)
        | SymTerm::PartyId(_)
        | SymTerm::PubKey { .. }
        | SymTerm::SecKey { .. }
        | SymTerm::SymKey(_)
        | SymTerm::Gen => {}
        SymTerm::Tuple(vs) => vs.iter().for_each(|v| collect_term_consts(v, out)),
        SymTerm::Aenc { msg, pk } => {
            collect_term_consts(msg, out);
            collect_term_consts(pk, out);
        }
        SymTerm::Adec { ct, sk } => {
            collect_term_consts(ct, out);
            collect_term_consts(sk, out);
        }
        SymTerm::Senc { msg, key } => {
            collect_term_consts(msg, out);
            collect_term_consts(key, out);
        }
        SymTerm::Sdec { ct, key } => {
            collect_term_consts(ct, out);
            collect_term_consts(key, out);
        }
        SymTerm::Hash(x) => collect_term_consts(x, out),
        SymTerm::Hmac { key, msg } => {
            collect_term_consts(key, out);
            collect_term_consts(msg, out);
        }
        SymTerm::Sign { msg, sk } => {
            collect_term_consts(msg, out);
            collect_term_consts(sk, out);
        }
        SymTerm::DhExp { base, exp } => {
            collect_term_consts(base, out);
            collect_term_consts(exp, out);
        }
        SymTerm::Xor { lhs, rhs } => {
            collect_term_consts(lhs, out);
            collect_term_consts(rhs, out);
        }
        SymTerm::Diff { left, right } => {
            collect_term_consts(left, out);
            collect_term_consts(right, out);
        }
        SymTerm::Eq { lhs, rhs } => {
            collect_term_consts(lhs, out);
            collect_term_consts(rhs, out);
        }
        SymTerm::FuncApp { args, .. } => {
            args.iter().for_each(|a| collect_term_consts(a, out));
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn render_pv_term(
    term: &SymTerm,
    role: &ProtocolRole,
    peer_map: &BTreeMap<String, (String, String)>,
    env: &BTreeMap<String, String>,
    typed_dh: &BTreeSet<String>,
    msg_tag: Option<&str>,
    swap_choice: bool,
    diff_mode: bool,
) -> Result<String, ModelError> {
    Ok(match term {
        SymTerm::Var(v) => pv_lookup_var(v, env).unwrap_or_else(|| v.clone()),
        SymTerm::Const(c) | SymTerm::PublicMsg(c) => c.clone(),
        SymTerm::SymKey(k) => k.clone(),
        SymTerm::Gen => "g".to_string(),
        SymTerm::PartyId(pid) => {
            if pid == &role.name {
                "self_h".to_string()
            } else {
                peer_map
                    .get(pid)
                    .map(|(pvar, _)| pvar.clone())
                    .unwrap_or_else(|| "peer_h".to_string())
            }
        }
        SymTerm::PubKey { role: owner } => {
            if owner == &role.name {
                "pk(sk_self)".to_string()
            } else {
                peer_map
                    .get(owner)
                    .map(|(_, pkvar)| pkvar.clone())
                    .unwrap_or_else(|| "pk_peer".to_string())
            }
        }
        SymTerm::SecKey { .. } => "sk_self".to_string(),
        SymTerm::Tuple(items) => {
            let mut parts = Vec::with_capacity(items.len());
            for i in items {
                parts.push(render_pv_term(
                    i,
                    role,
                    peer_map,
                    env,
                    typed_dh,
                    None,
                    swap_choice,
                    diff_mode,
                )?);
            }
            format!("({})", parts.join(", "))
        }
        SymTerm::Aenc { msg, pk } => {
            let m = match (msg_tag, msg.as_ref()) {
                (Some(tag), SymTerm::Tuple(items)) => {
                    let mut parts = vec![tag.to_string()];
                    for i in items {
                        parts.push(render_pv_term(
                            i,
                            role,
                            peer_map,
                            env,
                            typed_dh,
                            None,
                            swap_choice,
                            diff_mode,
                        )?);
                    }
                    format!("({})", parts.join(", "))
                }
                (Some(tag), other) => format!(
                    "({tag}, {})",
                    render_pv_term(
                        other,
                        role,
                        peer_map,
                        env,
                        typed_dh,
                        None,
                        swap_choice,
                        diff_mode
                    )?
                ),
                (None, other) => render_pv_term(
                    other,
                    role,
                    peer_map,
                    env,
                    typed_dh,
                    None,
                    swap_choice,
                    diff_mode,
                )?,
            };
            let k = render_pv_term(pk, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?;
            format!("aenc({m}, {k})")
        }
        SymTerm::Adec { ct, sk } => format!(
            "adec({}, {})",
            render_pv_term(ct, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?,
            render_pv_term(sk, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?
        ),
        SymTerm::Senc { msg, key } => format!(
            "senc({}, {})",
            render_pv_term(msg, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?,
            render_pv_term(key, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?
        ),
        SymTerm::Sdec { ct, key } => format!(
            "sdec({}, {})",
            render_pv_term(ct, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?,
            render_pv_term(key, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?
        ),
        SymTerm::Hash(x) => {
            let rendered_x =
                render_pv_term(x, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?;
            let inner = if matches!(x.as_ref(), SymTerm::DhExp { .. })
                || matches!(x.as_ref(), SymTerm::Var(v) if typed_dh.contains(v))
            {
                format!("g2b({rendered_x})")
            } else {
                rendered_x
            };
            format!("hash({inner})")
        }
        SymTerm::Hmac { key, msg } => format!(
            "hmac({}, {})",
            render_pv_term(key, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?,
            render_pv_term(msg, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?
        ),
        SymTerm::Sign { msg, sk } => format!(
            "sign({}, {})",
            render_pv_term(msg, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?,
            render_pv_term(sk, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?
        ),
        SymTerm::DhExp { base, exp } => format!(
            "exp({}, {})",
            render_pv_term(base, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?,
            render_pv_term(exp, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?
        ),
        SymTerm::Xor { .. } => {
            return Err(ModelError::UnsupportedConstruct(
                "ProVerif does not faithfully support associative-commutative XOR; use Tamarin for XOR protocols"
                    .to_string(),
            ));
        }
        SymTerm::Diff { left, right } => {
            if !diff_mode {
                render_pv_term(
                    left,
                    role,
                    peer_map,
                    env,
                    typed_dh,
                    None,
                    swap_choice,
                    diff_mode,
                )?
            } else {
                let (a, b) = if swap_choice {
                    (right, left)
                } else {
                    (left, right)
                };
                format!(
                    "choice[{}, {}]",
                    render_pv_term(a, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?,
                    render_pv_term(b, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?
                )
            }
        }
        SymTerm::Eq { lhs, rhs } => format!(
            "({} = {})",
            render_pv_term(lhs, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?,
            render_pv_term(rhs, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?
        ),
        SymTerm::FuncApp { name, args } => {
            let mut parts = Vec::with_capacity(args.len());
            for a in args {
                parts.push(render_pv_term(
                    a,
                    role,
                    peer_map,
                    env,
                    typed_dh,
                    None,
                    swap_choice,
                    diff_mode,
                )?);
            }
            format!("{name}({})", parts.join(", "))
        }
    })
}

pub(super) fn pv_lookup_var(var: &str, env: &BTreeMap<String, String>) -> Option<String> {
    if let Some(v) = env.get(var) {
        return Some(v.clone());
    }
    if let Some(stem) = var.strip_suffix("_rec") {
        if let Some(v) = env.get(stem) {
            return Some(v.clone());
        }
    }
    if let Some(stem) = var.strip_suffix("i_rec") {
        if let Some(v) = env.get(&format!("{stem}_i")) {
            return Some(v.clone());
        }
    }
    if let Some(stem) = var.strip_suffix("r_rec") {
        if let Some(v) = env.get(&format!("{stem}_r")) {
            return Some(v.clone());
        }
    }
    None
}

pub(super) fn pv_agree_tuple(vars: &[String], env: &BTreeMap<String, String>) -> Option<String> {
    let mut parts = Vec::with_capacity(vars.len());
    for v in vars {
        parts.push(pv_lookup_var(v, env)?);
    }
    if parts.len() == 1 {
        Some(parts.remove(0))
    } else {
        Some(format!("({})", parts.join(", ")))
    }
}
