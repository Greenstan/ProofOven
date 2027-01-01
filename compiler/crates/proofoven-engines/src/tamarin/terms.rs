use crate::ir_model::{ProtocolRole, RecvExpect, RoleStep, SymTerm, SymbolicProtocolModel};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn scan_segment_needs(
    seg: &[RoleStep],
    role: &ProtocolRole,
    model: &SymbolicProtocolModel,
    diff_mode: bool,
    need_own_sk: &mut bool,
    need_peer_pk: &mut bool,
    shks: &mut BTreeSet<String>,
) {
    for s in seg {
        match s {
            RoleStep::Recv { expect, .. } => {
                if matches!(expect, RecvExpect::AencTuple { .. } | RecvExpect::AencSingle { .. }) {
                    *need_own_sk = true;
                }
            }
            RoleStep::Bind { term, .. }
            | RoleStep::Send { msg: term, .. }
            | RoleStep::Output { term } => {
                scan_term_needs(term, role, model, diff_mode, need_own_sk, need_peer_pk, shks);
            }
            RoleStep::AssertEq { lhs, rhs } => {
                scan_term_needs(lhs, role, model, diff_mode, need_own_sk, need_peer_pk, shks);
                scan_term_needs(rhs, role, model, diff_mode, need_own_sk, need_peer_pk, shks);
            }
            _ => {}
        }
    }
}

fn scan_term_needs(
    term: &SymTerm,
    role: &ProtocolRole,
    model: &SymbolicProtocolModel,
    diff_mode: bool,
    need_own_sk: &mut bool,
    need_peer_pk: &mut bool,
    shks: &mut BTreeSet<String>,
) {
    match term {
        SymTerm::PubKey { role: owner } if owner != &role.name => *need_peer_pk = true,
        SymTerm::SecKey { role: owner } if owner == &role.name => *need_own_sk = true,
        SymTerm::SymKey(k) if model.shared_keys.contains(k) => {
            shks.insert(k.clone());
        }
        SymTerm::Var(v) if model.shared_keys.contains(v) => {
            shks.insert(v.clone());
        }
        SymTerm::Tuple(vs) => {
            for v in vs {
                scan_term_needs(v, role, model, diff_mode, need_own_sk, need_peer_pk, shks);
            }
        }
        SymTerm::Aenc { msg, pk } => {
            scan_term_needs(msg, role, model, diff_mode, need_own_sk, need_peer_pk, shks);
            scan_term_needs(pk, role, model, diff_mode, need_own_sk, need_peer_pk, shks);
        }
        SymTerm::Adec { ct, sk } => {
            scan_term_needs(ct, role, model, diff_mode, need_own_sk, need_peer_pk, shks);
            scan_term_needs(sk, role, model, diff_mode, need_own_sk, need_peer_pk, shks);
        }
        SymTerm::Senc { msg, key } => {
            scan_term_needs(msg, role, model, diff_mode, need_own_sk, need_peer_pk, shks);
            scan_term_needs(key, role, model, diff_mode, need_own_sk, need_peer_pk, shks);
        }
        SymTerm::Sdec { ct, key } => {
            scan_term_needs(ct, role, model, diff_mode, need_own_sk, need_peer_pk, shks);
            scan_term_needs(key, role, model, diff_mode, need_own_sk, need_peer_pk, shks);
        }
        SymTerm::Hash(x) => {
            scan_term_needs(x, role, model, diff_mode, need_own_sk, need_peer_pk, shks)
        }
        SymTerm::Hmac { key, msg } => {
            scan_term_needs(key, role, model, diff_mode, need_own_sk, need_peer_pk, shks);
            scan_term_needs(msg, role, model, diff_mode, need_own_sk, need_peer_pk, shks);
        }
        SymTerm::Sign { msg, sk } => {
            scan_term_needs(msg, role, model, diff_mode, need_own_sk, need_peer_pk, shks);
            scan_term_needs(sk, role, model, diff_mode, need_own_sk, need_peer_pk, shks);
        }
        SymTerm::DhExp { base, exp } => {
            scan_term_needs(base, role, model, diff_mode, need_own_sk, need_peer_pk, shks);
            scan_term_needs(exp, role, model, diff_mode, need_own_sk, need_peer_pk, shks);
        }
        SymTerm::Xor { lhs, rhs } | SymTerm::Eq { lhs, rhs } => {
            scan_term_needs(lhs, role, model, diff_mode, need_own_sk, need_peer_pk, shks);
            scan_term_needs(rhs, role, model, diff_mode, need_own_sk, need_peer_pk, shks);
        }
        SymTerm::Diff { left, right } => {
            scan_term_needs(left, role, model, diff_mode, need_own_sk, need_peer_pk, shks);
            if diff_mode {
                scan_term_needs(right, role, model, diff_mode, need_own_sk, need_peer_pk, shks);
            }
        }
        SymTerm::FuncApp { args, .. } => {
            for a in args {
                scan_term_needs(a, role, model, diff_mode, need_own_sk, need_peer_pk, shks);
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn render_tamarin_term(
    term: &SymTerm,
    role: &ProtocolRole,
    model: &SymbolicProtocolModel,
    env: &BTreeMap<String, String>,
    self_id: &str,
    peer_id: &str,
    msg_tag: Option<&str>,
    diff_mode: bool,
) -> String {
    match term {
        SymTerm::Var(v) => {
            if let Some(mapped) = env.get(v) {
                return mapped.clone();
            }
            if let Some(stem) = v.strip_suffix("_rec") {
                if let Some(mapped) = env.get(stem) {
                    return mapped.clone();
                }
            }
            if let Some(stem) = v.strip_suffix("i_rec") {
                if let Some(mapped) = env.get(&format!("{stem}_i")) {
                    return mapped.clone();
                }
            }
            if let Some(stem) = v.strip_suffix("r_rec") {
                if let Some(mapped) = env.get(&format!("{stem}_r")) {
                    return mapped.clone();
                }
            }
            v.clone()
        }
        SymTerm::Const(c) => format!("'{c}'"),
        SymTerm::PublicMsg(m) => format!("'{m}'"),
        SymTerm::SymKey(k) => env.get(k).cloned().unwrap_or_else(|| k.clone()),
        SymTerm::Gen => "'g'".to_string(),
        SymTerm::PartyId(pid) => {
            if pid == &role.name {
                self_id.to_string()
            } else {
                peer_id.to_string()
            }
        }
        SymTerm::PubKey { role: owner } => {
            if owner == &role.name {
                let sk = env
                    .get(&format!("__sk_{}", role.name))
                    .cloned()
                    .unwrap_or_else(|| format!("sk_{}", role.safe_name.to_ascii_lowercase()));
                format!("pk({sk})")
            } else {
                env.get(&format!("__pk_peer_{}", role.name))
                    .cloned()
                    .unwrap_or_else(|| "__PEER_PK__".to_string())
            }
        }
        SymTerm::SecKey { role: owner } => {
            if owner == &role.name {
                env.get(&format!("__sk_{}", role.name))
                    .cloned()
                    .unwrap_or_else(|| format!("sk_{}", role.safe_name.to_ascii_lowercase()))
            } else {
                format!("sk_{}", owner.to_ascii_lowercase())
            }
        }
        SymTerm::Tuple(items) => {
            let parts: Vec<String> = items
                .iter()
                .map(|i| {
                    render_tamarin_term(i, role, model, env, self_id, peer_id, None, diff_mode)
                })
                .collect();
            format!("<{}>", parts.join(", "))
        }
        SymTerm::Aenc { msg, pk } => {
            let m = match (msg_tag, msg.as_ref()) {
                (Some(tag), SymTerm::Tuple(items)) => {
                    let mut parts = vec![format!("'{tag}'")];
                    parts.extend(items.iter().map(|i| {
                        render_tamarin_term(i, role, model, env, self_id, peer_id, None, diff_mode)
                    }));
                    format!("<{}>", parts.join(", "))
                }
                (Some(tag), other) => format!(
                    "<'{tag}', {}>",
                    render_tamarin_term(other, role, model, env, self_id, peer_id, None, diff_mode)
                ),
                (None, other) => {
                    render_tamarin_term(other, role, model, env, self_id, peer_id, None, diff_mode)
                }
            };
            let k = render_tamarin_term(pk, role, model, env, self_id, peer_id, None, diff_mode);
            format!("aenc({m}, {k})")
        }
        SymTerm::Adec { ct, sk } => {
            let c = render_tamarin_term(ct, role, model, env, self_id, peer_id, None, diff_mode);
            let k = render_tamarin_term(sk, role, model, env, self_id, peer_id, None, diff_mode);
            format!("adec({c}, {k})")
        }
        SymTerm::Senc { msg, key } => {
            let m = render_tamarin_term(msg, role, model, env, self_id, peer_id, None, diff_mode);
            let k = render_tamarin_term(key, role, model, env, self_id, peer_id, None, diff_mode);
            format!("senc({m}, {k})")
        }
        SymTerm::Sdec { ct, key } => {
            let c = render_tamarin_term(ct, role, model, env, self_id, peer_id, None, diff_mode);
            let k = render_tamarin_term(key, role, model, env, self_id, peer_id, None, diff_mode);
            format!("sdec({c}, {k})")
        }
        SymTerm::Hash(x) => {
            format!(
                "h({})",
                render_tamarin_term(x, role, model, env, self_id, peer_id, None, diff_mode)
            )
        }
        SymTerm::Hmac { key, msg } => format!(
            "hmac({}, {})",
            render_tamarin_term(key, role, model, env, self_id, peer_id, None, diff_mode),
            render_tamarin_term(msg, role, model, env, self_id, peer_id, None, diff_mode)
        ),
        SymTerm::Sign { msg, sk } => format!(
            "sign({}, {})",
            render_tamarin_term(msg, role, model, env, self_id, peer_id, None, diff_mode),
            render_tamarin_term(sk, role, model, env, self_id, peer_id, None, diff_mode)
        ),
        SymTerm::DhExp { base, exp } => format!(
            "{}^{}",
            render_tamarin_term(base, role, model, env, self_id, peer_id, None, diff_mode),
            render_tamarin_term(exp, role, model, env, self_id, peer_id, None, diff_mode)
        ),
        SymTerm::Xor { lhs, rhs } => format!(
            "({} XOR {})",
            render_tamarin_term(lhs, role, model, env, self_id, peer_id, None, diff_mode),
            render_tamarin_term(rhs, role, model, env, self_id, peer_id, None, diff_mode)
        ),
        SymTerm::Diff { left, right } => {
            if diff_mode {
                format!(
                    "diff({}, {})",
                    render_tamarin_term(left, role, model, env, self_id, peer_id, None, diff_mode),
                    render_tamarin_term(right, role, model, env, self_id, peer_id, None, diff_mode)
                )
            } else {
                render_tamarin_term(left, role, model, env, self_id, peer_id, None, diff_mode)
            }
        }
        SymTerm::Eq { lhs, rhs } => format!(
            "({} = {})",
            render_tamarin_term(lhs, role, model, env, self_id, peer_id, None, diff_mode),
            render_tamarin_term(rhs, role, model, env, self_id, peer_id, None, diff_mode)
        ),
        SymTerm::FuncApp { name, args } => {
            let rendered: Vec<String> = args
                .iter()
                .map(|a| {
                    render_tamarin_term(a, role, model, env, self_id, peer_id, None, diff_mode)
                })
                .collect();
            format!("{name}({})", rendered.join(", "))
        }
    }
}
