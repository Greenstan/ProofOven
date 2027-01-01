use std::collections::{BTreeMap, BTreeSet};

use super::types::{RoleStep, SymTerm};

pub(super) fn pending_send_wire_var(si: usize, mv: &str) -> String {
    if mv == "__tuple__" {
        format!("in_msg_{si}")
    } else {
        mv.to_string()
    }
}

pub(super) fn clear_role_var_state(
    party: &str,
    var: &str,
    fixed_width_by_role: &mut BTreeMap<String, BTreeSet<String>>,
    adec_alias_by_role: &mut BTreeMap<String, BTreeMap<String, SymTerm>>,
    var_origin_by_role: &mut BTreeMap<String, BTreeMap<String, String>>,
    raw_env_by_role: &mut BTreeMap<String, BTreeMap<String, SymTerm>>,
) {
    if let Some(s) = fixed_width_by_role.get_mut(party) {
        s.remove(var);
    }
    if let Some(m) = adec_alias_by_role.get_mut(party) {
        m.remove(var);
    }
    if let Some(m) = var_origin_by_role.get_mut(party) {
        m.remove(var);
    }
    if let Some(m) = raw_env_by_role.get_mut(party) {
        m.remove(var);
    }
}

pub(super) fn flatten_tuple(lhs: SymTerm, rhs: SymTerm) -> SymTerm {
    let mut items = Vec::new();
    match lhs {
        SymTerm::Tuple(v) => items.extend(v),
        other => items.push(other),
    }
    match rhs {
        SymTerm::Tuple(v) => items.extend(v),
        other => items.push(other),
    }
    SymTerm::Tuple(items)
}

pub(super) fn inline_sym_env(term: &SymTerm, env: &BTreeMap<String, SymTerm>) -> SymTerm {
    match term {
        SymTerm::Var(v) => env.get(v).cloned().unwrap_or_else(|| term.clone()),
        SymTerm::Tuple(vs) => SymTerm::Tuple(vs.iter().map(|t| inline_sym_env(t, env)).collect()),
        SymTerm::Aenc { msg, pk } => SymTerm::Aenc {
            msg: Box::new(inline_sym_env(msg, env)),
            pk: Box::new(inline_sym_env(pk, env)),
        },
        SymTerm::Adec { ct, sk } => SymTerm::Adec {
            ct: Box::new(inline_sym_env(ct, env)),
            sk: Box::new(inline_sym_env(sk, env)),
        },
        SymTerm::Senc { msg, key } => SymTerm::Senc {
            msg: Box::new(inline_sym_env(msg, env)),
            key: Box::new(inline_sym_env(key, env)),
        },
        SymTerm::Sdec { ct, key } => SymTerm::Sdec {
            ct: Box::new(inline_sym_env(ct, env)),
            key: Box::new(inline_sym_env(key, env)),
        },
        SymTerm::Hash(x) => SymTerm::Hash(Box::new(inline_sym_env(x, env))),
        SymTerm::Hmac { key, msg } => SymTerm::Hmac {
            key: Box::new(inline_sym_env(key, env)),
            msg: Box::new(inline_sym_env(msg, env)),
        },
        SymTerm::Sign { msg, sk } => SymTerm::Sign {
            msg: Box::new(inline_sym_env(msg, env)),
            sk: Box::new(inline_sym_env(sk, env)),
        },
        SymTerm::DhExp { base, exp } => SymTerm::DhExp {
            base: Box::new(inline_sym_env(base, env)),
            exp: Box::new(inline_sym_env(exp, env)),
        },
        SymTerm::Xor { lhs, rhs } => SymTerm::Xor {
            lhs: Box::new(inline_sym_env(lhs, env)),
            rhs: Box::new(inline_sym_env(rhs, env)),
        },
        SymTerm::Diff { left, right } => SymTerm::Diff {
            left: Box::new(inline_sym_env(left, env)),
            right: Box::new(inline_sym_env(right, env)),
        },
        SymTerm::Eq { lhs, rhs } => SymTerm::Eq {
            lhs: Box::new(inline_sym_env(lhs, env)),
            rhs: Box::new(inline_sym_env(rhs, env)),
        },
        SymTerm::FuncApp { name, args } => SymTerm::FuncApp {
            name: name.clone(),
            args: args.iter().map(|a| inline_sym_env(a, env)).collect(),
        },
        _ => term.clone(),
    }
}

pub(super) fn detect_keystream_use(
    lhs: &SymTerm,
    rhs: &SymTerm,
    env: &BTreeMap<String, SymTerm>,
) -> Option<(String, String, Option<String>)> {
    let try_side = |ks_term: &SymTerm, msg_term: &SymTerm| -> Option<(String, String, Option<String>)> {
        let resolved = match ks_term {
            SymTerm::Var(v) => env.get(v)?,
            other => other,
        };
        let inner = match resolved {
            SymTerm::Hash(x) => x.as_ref(),
            SymTerm::Hmac { key, msg } => {
                let k = match key.as_ref() {
                    SymTerm::Var(v) | SymTerm::SymKey(v) => v.clone(),
                    _ => return None,
                };
                let n = match msg.as_ref() {
                    SymTerm::Var(v) => v.clone(),
                    SymTerm::Const(c) => c.clone(),
                    _ => return None,
                };
                let pt = match msg_term {
                    SymTerm::PublicMsg(m) | SymTerm::Var(m) => Some(m.clone()),
                    _ => None,
                };
                return Some((k, n, pt));
            }
            _ => return None,
        };
        if let SymTerm::Tuple(elems) = inner {
            if elems.len() >= 2 {
                let k = match &elems[0] {
                    SymTerm::Var(v) | SymTerm::SymKey(v) => v.clone(),
                    _ => return None,
                };
                let n = match &elems[1] {
                    SymTerm::Var(v) => v.clone(),
                    SymTerm::Const(c) => c.clone(),
                    _ => return None,
                };
                let pt = match msg_term {
                    SymTerm::PublicMsg(m) | SymTerm::Var(m) => Some(m.clone()),
                    _ => None,
                };
                return Some((k, n, pt));
            }
        }
        None
    };

    try_side(rhs, lhs).or_else(|| try_side(lhs, rhs))
}

pub(super) fn is_public_constant_term(
    term: &SymTerm,
    public_msgs: &BTreeSet<String>,
    pub_const_vars: &BTreeSet<String>,
) -> bool {
    match term {
        SymTerm::Const(_) | SymTerm::PartyId(_) | SymTerm::PubKey { .. } | SymTerm::Gen => true,
        SymTerm::PublicMsg(m) => public_msgs.contains(m),
        SymTerm::Var(v) => pub_const_vars.contains(v),
        SymTerm::Tuple(xs) => xs
            .iter()
            .all(|x| is_public_constant_term(x, public_msgs, pub_const_vars)),
        SymTerm::Hash(x) => is_public_constant_term(x, public_msgs, pub_const_vars),
        SymTerm::Hmac { key, msg } => {
            is_public_constant_term(key, public_msgs, pub_const_vars)
                && is_public_constant_term(msg, public_msgs, pub_const_vars)
        }
        _ => false,
    }
}

pub(super) fn term_uses_secret_material(term: &SymTerm, secret_vars: &BTreeSet<String>) -> bool {
    match term {
        SymTerm::SymKey(_) | SymTerm::SecKey { .. } => true,
        SymTerm::Var(v) => secret_vars.contains(v),
        SymTerm::Tuple(xs) => xs.iter().any(|x| term_uses_secret_material(x, secret_vars)),
        SymTerm::Hash(x) => term_uses_secret_material(x, secret_vars),
        SymTerm::Hmac { key, msg } => {
            term_uses_secret_material(key, secret_vars)
                || term_uses_secret_material(msg, secret_vars)
        }
        SymTerm::DhExp { base, exp } => {
            term_uses_secret_material(base, secret_vars)
                || term_uses_secret_material(exp, secret_vars)
        }
        SymTerm::Aenc { msg, .. } | SymTerm::Senc { msg, .. } => {
            term_uses_secret_material(msg, secret_vars)
        }
        SymTerm::Adec { ct, sk } => {
            term_uses_secret_material(ct, secret_vars) || term_uses_secret_material(sk, secret_vars)
        }
        SymTerm::Sdec { ct, key } => {
            term_uses_secret_material(ct, secret_vars)
                || term_uses_secret_material(key, secret_vars)
        }
        SymTerm::Xor { lhs, rhs } => {
            term_uses_secret_material(lhs, secret_vars)
                || term_uses_secret_material(rhs, secret_vars)
        }
        _ => false,
    }
}

pub(super) fn term_exposes_symkey(term: &SymTerm, target_key: &str) -> bool {
    match term {
        SymTerm::SymKey(k) => k == target_key,
        SymTerm::Tuple(xs) => xs.iter().any(|x| term_exposes_symkey(x, target_key)),
        SymTerm::Xor { lhs, rhs } => {
            term_exposes_symkey(lhs, target_key) || term_exposes_symkey(rhs, target_key)
        }
        SymTerm::Diff { left, right } => {
            term_exposes_symkey(left, target_key) || term_exposes_symkey(right, target_key)
        }
        _ => false,
    }
}

pub(super) fn collect_term_wire_exposed_vars(term: &SymTerm, out: &mut BTreeSet<String>) {
    match term {
        SymTerm::Var(v) => {
            out.insert(v.clone());
        }
        SymTerm::Tuple(xs) => {
            for x in xs {
                collect_term_wire_exposed_vars(x, out);
            }
        }
        SymTerm::Xor { lhs, rhs } => {
            collect_term_wire_exposed_vars(lhs, out);
            collect_term_wire_exposed_vars(rhs, out);
        }
        SymTerm::Diff { left, right } => {
            collect_term_wire_exposed_vars(left, out);
            collect_term_wire_exposed_vars(right, out);
        }
        _ => {}
    }
}

pub(super) fn collect_term_key_position_vars(term: &SymTerm, out: &mut BTreeSet<String>) {
    match term {
        SymTerm::Senc { msg, key } => {
            if let SymTerm::Var(v) = key.as_ref() {
                out.insert(v.clone());
            }
            collect_term_key_position_vars(msg, out);
            collect_term_key_position_vars(key, out);
        }
        SymTerm::Sdec { ct, key } => {
            if let SymTerm::Var(v) = key.as_ref() {
                out.insert(v.clone());
            }
            collect_term_key_position_vars(ct, out);
            collect_term_key_position_vars(key, out);
        }
        SymTerm::Hmac { key, msg } => {
            if let SymTerm::Var(v) = key.as_ref() {
                out.insert(v.clone());
            }
            collect_term_key_position_vars(key, out);
            collect_term_key_position_vars(msg, out);
        }
        SymTerm::Tuple(xs) => {
            for x in xs {
                collect_term_key_position_vars(x, out);
            }
        }
        SymTerm::Hash(x) => collect_term_key_position_vars(x, out),
        SymTerm::Aenc { msg, pk } => {
            collect_term_key_position_vars(msg, out);
            collect_term_key_position_vars(pk, out);
        }
        SymTerm::Adec { ct, sk } => {
            collect_term_key_position_vars(ct, out);
            collect_term_key_position_vars(sk, out);
        }
        SymTerm::Xor { lhs, rhs } | SymTerm::Eq { lhs, rhs } => {
            collect_term_key_position_vars(lhs, out);
            collect_term_key_position_vars(rhs, out);
        }
        SymTerm::Diff { left, right } => {
            collect_term_key_position_vars(left, out);
            collect_term_key_position_vars(right, out);
        }
        _ => {}
    }
}

pub(crate) fn scan_unsupported_role_steps(steps: &[RoleStep], out: &mut Vec<String>) {
    for step in steps {
        match step {
            RoleStep::If {
                then_steps,
                else_steps,
                ..
            } => {
                let msg = "conditional branch (`if`) unsupported in symbolic protocol".to_string();
                if !out.contains(&msg) {
                    out.push(msg);
                }
                scan_unsupported_role_steps(then_steps, out);
                scan_unsupported_role_steps(else_steps, out);
            }
            RoleStep::Verify { .. } => {
                let msg = "unlowered non-equality `verify`/`assert` condition in symbolic protocol"
                    .to_string();
                if !out.contains(&msg) {
                    out.push(msg);
                }
            }
            _ => {}
        }
    }
}

pub(super) fn step_mentions_var(step: &RoleStep, var: &str) -> bool {
    match step {
        RoleStep::Bind { term, .. } | RoleStep::Output { term } => term_mentions_var(term, var),
        RoleStep::Send { msg, .. } => term_mentions_var(msg, var),
        RoleStep::AssertEq { lhs, rhs } => term_mentions_var(lhs, var) || term_mentions_var(rhs, var),
        RoleStep::Verify { cond } => term_mentions_var(cond, var),
        RoleStep::If {
            cond,
            then_steps,
            else_steps,
        } => {
            term_mentions_var(cond, var)
                || then_steps.iter().any(|s| step_mentions_var(s, var))
                || else_steps.iter().any(|s| step_mentions_var(s, var))
        }
        _ => false,
    }
}

fn term_mentions_var(term: &SymTerm, var: &str) -> bool {
    match term {
        SymTerm::Var(v) | SymTerm::SymKey(v) => v == var,
        SymTerm::Tuple(vs) => vs.iter().any(|t| term_mentions_var(t, var)),
        SymTerm::Aenc { msg, pk } => term_mentions_var(msg, var) || term_mentions_var(pk, var),
        SymTerm::Adec { ct, sk } => term_mentions_var(ct, var) || term_mentions_var(sk, var),
        SymTerm::Senc { msg, key } => term_mentions_var(msg, var) || term_mentions_var(key, var),
        SymTerm::Sdec { ct, key } => term_mentions_var(ct, var) || term_mentions_var(key, var),
        SymTerm::Hash(x) => term_mentions_var(x, var),
        SymTerm::Hmac { key, msg } => term_mentions_var(key, var) || term_mentions_var(msg, var),
        SymTerm::Sign { msg, sk } => term_mentions_var(msg, var) || term_mentions_var(sk, var),
        SymTerm::DhExp { base, exp } => term_mentions_var(base, var) || term_mentions_var(exp, var),
        SymTerm::Xor { lhs, rhs } | SymTerm::Eq { lhs, rhs } => {
            term_mentions_var(lhs, var) || term_mentions_var(rhs, var)
        }
        SymTerm::Diff { left, right } => term_mentions_var(left, var) || term_mentions_var(right, var),
        SymTerm::FuncApp { args, .. } => args.iter().any(|t| term_mentions_var(t, var)),
        _ => false,
    }
}
