use proofoven_ir::scheme_roles::{resolve_call_schema, PrimitiveRole};
use proofoven_ir::schemes::SchemeInfo;
use proofoven_syntax::{BinOp, Expr, TopDecl};
use std::collections::{BTreeMap, BTreeSet};

use super::ast_scan::{
    collect_direct_exposure_idents, collect_exp_used_idents, collect_expr_idents,
    collect_key_position_idents, expr_callee_path, is_builtin_fn_name, match_key_owner,
};
use super::discover::{FlatEvent, FlatEventKind};
use super::inline::expand_user_fns_in_expr;
use super::sanitize::{resolve_call_args, sanitize_ident};
use super::stmt_refs::collect_stmt_refs;
use super::types::ModelError;

pub(super) struct Pass1Output {
    pub(super) safe_party_names: BTreeMap<String, String>,
    pub(super) sampled_nonces: BTreeMap<String, Vec<(String, bool)>>,
    pub(super) party_uses_own_sk: BTreeSet<String>,
    pub(super) party_uses_peer_pk: BTreeSet<String>,
    pub(super) var_rhs_by_party: BTreeMap<(String, String), Expr>,
    pub(super) shared_keys: BTreeSet<String>,
    pub(super) session_keys: BTreeSet<String>,
    pub(super) public_msgs: BTreeSet<String>,
}

pub(super) fn run_pass1(
    flat: &[FlatEvent],
    parties: &[String],
    proto_params: &BTreeSet<String>,
    user_fns: &BTreeMap<String, &TopDecl>,
    scheme_infos: &BTreeMap<String, SchemeInfo>,
    unsupported_reasons: &mut Vec<String>,
) -> Result<Pass1Output, ModelError> {
    // Validate all party identifiers upfront and disambiguate case-colliding
    // party names (e.g. `Alice` vs `ALICE`) with `p{idx}_{safe}`.
    let mut base_safe_parties = Vec::with_capacity(parties.len());
    let mut lower_party_counts: BTreeMap<String, usize> = BTreeMap::new();
    for p in parties {
        let s = sanitize_ident(p)?;
        *lower_party_counts.entry(s.to_ascii_lowercase()).or_insert(0) += 1;
        base_safe_parties.push(s);
    }
    let mut reserved_party_lower: BTreeSet<String> = base_safe_parties
        .iter()
        .filter(|s| lower_party_counts[&s.to_ascii_lowercase()] == 1)
        .map(|s| s.to_ascii_lowercase())
        .collect();
    let mut safe_party_names = BTreeMap::new();
    for (idx, (p, s)) in parties.iter().zip(base_safe_parties.into_iter()).enumerate() {
        if lower_party_counts[&s.to_ascii_lowercase()] == 1 {
            safe_party_names.insert(p.clone(), s);
        } else {
            let mut cand = format!("p{idx}_{s}");
            let mut bump = 1usize;
            while !reserved_party_lower.insert(cand.to_ascii_lowercase()) {
                cand = format!("p{idx}_{s}_{bump}");
                bump += 1;
            }
            safe_party_names.insert(p.clone(), cand);
        }
    }

    // Pass 1: discover variable definitions, key-position references, exponent usage,
    // direct wire exposures, and `SendArrow` wire shapes.
    let mut defined_by_party: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut sampled_nonces_raw: BTreeMap<String, Vec<(String, bool)>> = BTreeMap::new();
    let mut used_idents_by_party: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut party_uses_own_sk: BTreeSet<String> = BTreeSet::new();
    let mut party_uses_peer_pk: BTreeSet<String> = BTreeSet::new();
    let mut var_rhs_by_party: BTreeMap<(String, String), Expr> = BTreeMap::new();
    let mut key_position_idents: BTreeSet<String> = BTreeSet::new();
    let mut exp_used_by_party: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut directly_sent_by_party: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut sent_idents: BTreeSet<String> = BTreeSet::new();

    for ev in flat {
        match &ev.kind {
            FlatEventKind::PartyStmt { party, stmt } => {
                collect_stmt_refs(
                    party,
                    stmt,
                    parties,
                    user_fns,
                    scheme_infos,
                    &mut defined_by_party,
                    &mut sampled_nonces_raw,
                    &mut used_idents_by_party,
                    &mut party_uses_own_sk,
                    &mut party_uses_peer_pk,
                    &mut var_rhs_by_party,
                    &mut key_position_idents,
                    &mut exp_used_by_party,
                    &mut directly_sent_by_party,
                    &mut sent_idents,
                    unsupported_reasons,
                );
            }
            FlatEventKind::SendArrow { from, msg, .. } => {
                let exp_msg = expand_user_fns_in_expr(msg, user_fns, 0);
                let mut refs = BTreeSet::new();
                collect_expr_idents(&exp_msg, &mut refs);
                used_idents_by_party
                    .entry(from.clone())
                    .or_default()
                    .extend(refs.iter().cloned());
                sent_idents.extend(refs);
                collect_key_position_idents(&exp_msg, scheme_infos, &mut key_position_idents);
                collect_exp_used_idents(&exp_msg, exp_used_by_party.entry(from.clone()).or_default());
                collect_direct_exposure_idents(
                    &exp_msg,
                    directly_sent_by_party.entry(from.clone()).or_default(),
                );
            }
        }
    }

    // Propagate direct-wire-exposure and exponent-use backwards through simple local aliases
    // (`y = x; A -> B: y` or `y = x; z = g^y`) so `DS:EXT-GW5-117` stays sound through copies.
    for p in parties {
        let mut changed = true;
        while changed {
            changed = false;
            for ((rp, var), rhs) in &var_rhs_by_party {
                if rp != p {
                    continue;
                }
                let mut exp_rhs = expand_user_fns_in_expr(rhs, user_fns, 0);
                while let Expr::Call { callee, args, .. } = &exp_rhs {
                    if matches!(&callee.node, Expr::Ident(n) if n == "declassify") {
                        if let Ok(dr) = resolve_call_args("declassify", args) {
                            if let Some(inner) = dr.first().copied() {
                                exp_rhs = inner.clone();
                                continue;
                            }
                        }
                    }
                    break;
                }
                if let Expr::Ident(src) = &exp_rhs {
                    if directly_sent_by_party
                        .get(p)
                        .is_some_and(|s| s.contains(var))
                        && directly_sent_by_party
                            .entry(p.clone())
                            .or_default()
                            .insert(src.clone())
                    {
                        changed = true;
                    }
                    if exp_used_by_party.get(p).is_some_and(|s| s.contains(var))
                        && exp_used_by_party
                            .entry(p.clone())
                            .or_default()
                            .insert(src.clone())
                    {
                        changed = true;
                    }
                }
            }
        }
    }

    // Resolve `is_dh_exp` strictly from usage (DS:EXT-GW5-117):
    // A `<-$ Z_q` variable is only a DH exponent if ACTUALLY used in an exponent
    // position (`g^x`, `Y^x`) AND NOT directly sent on the wire!
    let mut sampled_nonces: BTreeMap<String, Vec<(String, bool)>> = BTreeMap::new();
    for (p, list) in sampled_nonces_raw {
        let exp_set = exp_used_by_party.get(&p);
        let direct_set = directly_sent_by_party.get(&p);
        let resolved = list
            .into_iter()
            .map(|(n, is_dh_dist)| {
                let is_dh_exp = is_dh_dist
                    && exp_set.is_some_and(|s| s.contains(&n))
                    && !direct_set.is_some_and(|s| s.contains(&n));
                (n, is_dh_exp)
            })
            .collect();
        sampled_nonces.insert(p, resolved);
    }

    // Detect `Hash`/`Hmac` keystream definitions `ks = H(k || n)` used with XOR so an
    // unbound `k` in key position is classified into `shared_keys`.
    for ((rp, _var), rhs) in &var_rhs_by_party {
        let exp_rhs = expand_user_fns_in_expr(rhs, user_fns, 0);
        if let Expr::Binary {
            op: BinOp::Xor,
            lhs,
            rhs: xr,
        } = &exp_rhs
        {
            for side in [&lhs.node, &xr.node] {
                let resolved_side = match side {
                    Expr::Ident(v) => var_rhs_by_party
                        .get(&(rp.clone(), v.clone()))
                        .map(|e| expand_user_fns_in_expr(e, user_fns, 0))
                        .unwrap_or_else(|| side.clone()),
                    other => other.clone(),
                };
                if let Expr::Call { callee, args, .. } = resolved_side {
                    if let Some(callee_path) = expr_callee_path(&callee.node) {
                        if resolve_call_schema(&callee_path, args.len(), scheme_infos).role
                            == PrimitiveRole::Hash
                            && args.len() == 1
                        {
                            if let Expr::Binary {
                                op: BinOp::Concat,
                                lhs: klhs,
                                ..
                            } = &args[0].value.node
                            {
                                if let Expr::Ident(kid) = &klhs.node {
                                    key_position_idents.insert(kid.clone());
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // Identify long-term shared symmetric keys (`shared_key`, `password`, `master_secret`,
    // `pmk`, `psk`, `k_bs`, ...) from usage in key positions (as well as legacy multi-party
    // `k_*` / `pmk` / `psk` conventions), and per-session keys (`k_ab`).
    let mut all_defined: BTreeSet<String> = BTreeSet::new();
    for defs in defined_by_party.values() {
        all_defined.extend(defs.iter().cloned());
    }
    let mut ref_party_count: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (p, refs) in &used_idents_by_party {
        for r in refs {
            ref_party_count
                .entry(r.clone())
                .or_default()
                .insert(p.clone());
        }
    }

    let mut shared_keys = BTreeSet::new();
    let mut session_keys = BTreeSet::new();
    let mut public_msgs = BTreeSet::new();
    let mut all_defined_plus_parties: BTreeSet<String> = all_defined.clone();
    all_defined_plus_parties.extend(parties.iter().cloned());
    let mut inline_send_idx = 0usize;
    for ev in flat {
        if let FlatEventKind::SendArrow { msg, .. } = &ev.kind {
            if !matches!(msg, Expr::Ident(_)) {
                all_defined_plus_parties.insert(format!("in_msg_{inline_send_idx}"));
            }
            inline_send_idx += 1;
        }
    }

    for (ident, users) in &ref_party_count {
        let is_param = proto_params.contains(ident);
        if (!is_param && all_defined_plus_parties.contains(ident))
            || matches!(ident.as_str(), "g" | "Z_q" | "Zp" | "Exponent" | "Bits")
            || match_key_owner(ident, "pk_", parties).is_some()
            || match_key_owner(ident, "sk_", parties).is_some()
            || is_builtin_fn_name(ident)
            || user_fns.contains_key(ident)
        {
            continue;
        }
        let lower = ident.to_ascii_lowercase();
        let used_as_key = key_position_idents.contains(ident);
        let is_lt_shared = used_as_key
            || lower == "pmk"
            || lower == "psk"
            || (lower.starts_with("k_") && !sent_idents.contains(ident) && users.len() >= 2);
        let is_sess_key = !used_as_key && lower.starts_with("k_") && sent_idents.contains(ident);
        if is_lt_shared {
            shared_keys.insert(sanitize_ident(ident)?);
        } else if is_sess_key {
            session_keys.insert(sanitize_ident(ident)?);
        } else if !is_param && !lower.starts_with("pk_") && !lower.starts_with("sk_") {
            public_msgs.insert(sanitize_ident(ident)?);
        }
    }

    Ok(Pass1Output {
        safe_party_names,
        sampled_nonces,
        party_uses_own_sk,
        party_uses_peer_pk,
        var_rhs_by_party,
        shared_keys,
        session_keys,
        public_msgs,
    })
}
