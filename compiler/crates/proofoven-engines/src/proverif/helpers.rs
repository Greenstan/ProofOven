use crate::ir_model::{
    sanitize_ident, ModelError, ProtocolRole, RecvExpect, RecvPatternItem, RoleStep,
    SecurityObligation, SymTerm,
};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn build_role_slugs(roles: &[ProtocolRole]) -> BTreeMap<String, String> {
    let mut used = BTreeSet::new();
    let mut slugs = BTreeMap::new();
    for role in roles {
        let base = role.safe_name.to_ascii_lowercase();
        let mut candidate = base.clone();
        if !used.insert(candidate.clone()) {
            candidate = format!("{base}_{}", role.index);
            let mut n = 0usize;
            while !used.insert(candidate.clone()) {
                n += 1;
                candidate = format!("{base}_{}_{n}", role.index);
            }
        }
        slugs.insert(role.name.clone(), candidate);
    }
    slugs
}

pub(super) fn build_peer_var_map(
    peers: &[String],
    role_slugs: &BTreeMap<String, String>,
    is_multi_peer: bool,
) -> Result<BTreeMap<String, (String, String)>, ModelError> {
    let mut map = BTreeMap::new();
    let mut used = BTreeSet::new();
    for p in peers {
        if !is_multi_peer {
            map.insert(p.clone(), ("peer_h".to_string(), "pk_peer".to_string()));
            continue;
        }
        let base = match role_slugs.get(p) {
            Some(s) => s.clone(),
            None => sanitize_ident(p)?.to_ascii_lowercase(),
        };
        let mut slug = base.clone();
        let mut n = 0usize;
        while !used.insert(slug.clone()) {
            n += 1;
            slug = format!("{base}_{n}");
        }
        map.insert(p.clone(), (format!("peer_{slug}"), format!("pk_{slug}")));
    }
    Ok(map)
}

pub(super) fn collect_role_peers(
    role: &ProtocolRole,
    obligations: &[SecurityObligation],
) -> Vec<String> {
    let mut peers: Vec<String> = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut push = |name: &str| {
        if name != role.name && seen.insert(name.to_string()) {
            peers.push(name.to_string());
        }
    };
    if let Some(p) = &role.peer_role {
        push(p);
    }
    for step in &role.steps {
        collect_step_peers(step, &mut push);
    }
    for ob in obligations {
        match ob {
            SecurityObligation::Secrecy { role: r, peer, .. } if r == &role.name => push(peer),
            SecurityObligation::InjectiveAgreement {
                commit_role,
                running_role,
                ..
            } => {
                if commit_role == &role.name {
                    push(running_role);
                }
                if running_role == &role.name {
                    push(commit_role);
                }
            }
            SecurityObligation::Secrecy { .. }
            | SecurityObligation::KeystreamUnique { .. }
            | SecurityObligation::DiffEquiv { .. } => {}
        }
    }
    peers
}

fn collect_step_peers(step: &RoleStep, push: &mut impl FnMut(&str)) {
    match step {
        RoleStep::FreshNonce { .. }
        | RoleStep::FreshSessionKey { .. }
        | RoleStep::KeystreamUse { .. } => {}
        RoleStep::Send { to_role, msg, .. } => {
            push(to_role);
            collect_term_peers(msg, push);
        }
        RoleStep::Recv { from_role, .. } => push(from_role),
        RoleStep::Bind { term, .. } | RoleStep::Output { term } => collect_term_peers(term, push),
        RoleStep::AssertEq { lhs, rhs } => {
            collect_term_peers(lhs, push);
            collect_term_peers(rhs, push);
        }
        RoleStep::Verify { cond } => collect_term_peers(cond, push),
        RoleStep::If {
            cond,
            then_steps,
            else_steps,
        } => {
            collect_term_peers(cond, push);
            for s in then_steps {
                collect_step_peers(s, push);
            }
            for s in else_steps {
                collect_step_peers(s, push);
            }
        }
    }
}

fn collect_term_peers(term: &SymTerm, push: &mut impl FnMut(&str)) {
    match term {
        SymTerm::PartyId(pid) => push(pid),
        SymTerm::PubKey { role } => push(role),
        SymTerm::Var(_)
        | SymTerm::Const(_)
        | SymTerm::SecKey { .. }
        | SymTerm::SymKey(_)
        | SymTerm::PublicMsg(_)
        | SymTerm::Gen => {}
        SymTerm::Tuple(items) => items.iter().for_each(|i| collect_term_peers(i, push)),
        SymTerm::Aenc { msg, pk } => {
            collect_term_peers(msg, push);
            collect_term_peers(pk, push);
        }
        SymTerm::Adec { ct, sk } => {
            collect_term_peers(ct, push);
            collect_term_peers(sk, push);
        }
        SymTerm::Senc { msg, key } => {
            collect_term_peers(msg, push);
            collect_term_peers(key, push);
        }
        SymTerm::Sdec { ct, key } => {
            collect_term_peers(ct, push);
            collect_term_peers(key, push);
        }
        SymTerm::Hash(x) => collect_term_peers(x, push),
        SymTerm::Hmac { key, msg } => {
            collect_term_peers(key, push);
            collect_term_peers(msg, push);
        }
        SymTerm::Sign { msg, sk } => {
            collect_term_peers(msg, push);
            collect_term_peers(sk, push);
        }
        SymTerm::DhExp { base, exp } => {
            collect_term_peers(base, push);
            collect_term_peers(exp, push);
        }
        SymTerm::Xor { lhs, rhs } => {
            collect_term_peers(lhs, push);
            collect_term_peers(rhs, push);
        }
        SymTerm::Diff { left, right } => {
            collect_term_peers(left, push);
            collect_term_peers(right, push);
        }
        SymTerm::Eq { lhs, rhs } => {
            collect_term_peers(lhs, push);
            collect_term_peers(rhs, push);
        }
        SymTerm::FuncApp { args, .. } => args.iter().for_each(|a| collect_term_peers(a, push)),
    }
}

pub(super) fn peer_needs_prebind(steps: &[RoleStep], peer: &str) -> bool {
    for step in steps {
        if let RoleStep::Recv {
            from_role, expect, ..
        } = step
        {
            if from_role == peer && recv_expect_binds_peer(expect) {
                return false;
            }
        }
        // A `Send { to_role }` or `Recv { from_role }` without a `BindPeer` does not require
        // reading the peer's host variable in terms, unless a term inside references it.
        let mut term_used = false;
        match step {
            RoleStep::Send { msg, .. } => {
                collect_term_peers(msg, &mut |name| {
                    if name == peer {
                        term_used = true;
                    }
                });
            }
            RoleStep::Bind { term, .. } | RoleStep::Output { term } => {
                collect_term_peers(term, &mut |name| {
                    if name == peer {
                        term_used = true;
                    }
                });
            }
            RoleStep::AssertEq { lhs, rhs } => {
                collect_term_peers(lhs, &mut |name| {
                    if name == peer {
                        term_used = true;
                    }
                });
                collect_term_peers(rhs, &mut |name| {
                    if name == peer {
                        term_used = true;
                    }
                });
            }
            RoleStep::Verify { cond } => {
                collect_term_peers(cond, &mut |name| {
                    if name == peer {
                        term_used = true;
                    }
                });
            }
            RoleStep::If { .. }
            | RoleStep::FreshNonce { .. }
            | RoleStep::FreshSessionKey { .. }
            | RoleStep::Recv { .. }
            | RoleStep::KeystreamUse { .. } => {}
        }
        if term_used || matches!(step, RoleStep::Recv { from_role, expect, .. } if from_role == peer && recv_expect_checks_peer(expect))
        {
            return true;
        }
    }
    true
}

fn recv_expect_binds_peer(expect: &RecvExpect) -> bool {
    match expect {
        RecvExpect::RawVar => false,
        RecvExpect::AencSingle { item } => matches!(item, RecvPatternItem::BindPeer),
        RecvExpect::AencTuple { items } | RecvExpect::PlainTuple { items } => {
            items.iter().any(|it| matches!(it, RecvPatternItem::BindPeer))
        }
    }
}

fn recv_expect_checks_peer(expect: &RecvExpect) -> bool {
    match expect {
        RecvExpect::RawVar => false,
        RecvExpect::AencSingle { item } => matches!(item, RecvPatternItem::CheckPeer),
        RecvExpect::AencTuple { items } | RecvExpect::PlainTuple { items } => {
            items.iter().any(|it| matches!(it, RecvPatternItem::CheckPeer))
        }
    }
}
