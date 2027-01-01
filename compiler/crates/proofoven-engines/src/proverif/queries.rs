use super::role_steps::{RoleEmitCtx, RoleProcessOutputs};
use crate::ir_model::{ModelError, SecurityObligation};
use crate::status::ObligationKind;
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn emit_queries(
    ctx: &RoleEmitCtx<'_>,
    out: &mut String,
    has_pk_rev: bool,
    has_shk_rev: bool,
    outputs: &RoleProcessOutputs,
) -> Result<Vec<(String, ObligationKind)>, ModelError> {
    // Build queries & mandatory reachability sanity checks (Guard P4 + RT-6-6 honesty guard)
    let mut expected_obligations: Vec<(String, ObligationKind)> = Vec::new();
    let rev_guard_hosts = |hosts: &[String]| -> String {
        let mut parts = Vec::new();
        if has_pk_rev {
            for h in hosts {
                parts.push(format!("event(RevLtk({h}))"));
            }
        }
        if has_shk_rev {
            for i in 0..hosts.len() {
                for j in (i + 1)..hosts.len() {
                    parts.push(format!("event(RevShk({}, {}))", hosts[i], hosts[j]));
                    parts.push(format!("event(RevShk({}, {}))", hosts[j], hosts[i]));
                }
            }
        }
        parts.join(" || ")
    };

    if ctx.diff_mode {
        expected_obligations.push((
            "Observational equivalence".to_string(),
            ObligationKind::Equivalence,
        ));
    } else {
        for role in &ctx.model.roles {
            if !outputs.emitted_complete_roles.contains(&role.name) {
                continue;
            }
            let (comp, arity) = &ctx.complete_events[&role.name];
            let vars: Vec<String> = if *arity == 2 {
                vec!["x".to_string(), "y".to_string()]
            } else {
                (0..*arity).map(|i| format!("h{i}")).collect()
            };
            let decls = vars
                .iter()
                .map(|v| format!("{v}: host"))
                .collect::<Vec<_>>()
                .join(", ");
            let args_spaced = vars.join(", ");
            let args_tight = vars.join(",");
            let rg = rev_guard_hosts(&vars);
            if rg.is_empty() {
                out.push_str(&format!("query {decls}; event({comp}({args_spaced})).\n"));
                expected_obligations.push((
                    format!("event({comp}({args_tight}))"),
                    ObligationKind::ReachabilityQuery,
                ));
            } else {
                out.push_str(&format!(
                    "query {decls}; event({comp}({args_spaced})) ==> {rg}.\n"
                ));
                expected_obligations.push((
                    format!("event({comp}({args_tight})) ==> {rg}"),
                    ObligationKind::ReachabilityQuery,
                ));
            }
        }

        let mut sanity_events_done = BTreeSet::new();
        for ob in &ctx.model.obligations {
            match ob {
                SecurityObligation::Secrecy { id, .. } => {
                    if !outputs.emitted_sec_ids.contains(id) {
                        return Err(ModelError::UnsupportedConstruct(format!(
                            "failed to emit Secrecy obligation `{id}` in ProVerif model"
                        )));
                    }
                    let ev = &ctx.sec_events[id];
                    let rg = rev_guard_hosts(&["a".to_string(), "b".to_string()]);
                    if sanity_events_done.insert(ev.clone()) {
                        if rg.is_empty() {
                            out.push_str(&format!(
                                "query a: host, b: host, s: bitstring; event({ev}(a, b, s)).\n"
                            ));
                            expected_obligations.push((
                                format!("event({ev}(a,b,s))"),
                                ObligationKind::ReachabilityQuery,
                            ));
                        } else {
                            out.push_str(&format!(
                                "query a: host, b: host, s: bitstring; event({ev}(a, b, s)) ==> {rg}.\n"
                            ));
                            expected_obligations.push((
                                format!("event({ev}(a,b,s)) ==> {rg}"),
                                ObligationKind::ReachabilityQuery,
                            ));
                        }
                    }
                    if rg.is_empty() {
                        out.push_str(&format!(
                            "query a: host, b: host, s: bitstring; event({ev}(a, b, s)) && attacker(s).\n"
                        ));
                    } else {
                        out.push_str(&format!(
                            "query a: host, b: host, s: bitstring; event({ev}(a, b, s)) && attacker(s) ==> {rg}.\n"
                        ));
                    }
                    expected_obligations.push((
                        if rg.is_empty() {
                            format!("event({ev}(a,b,s)) && attacker(s)")
                        } else {
                            format!("event({ev}(a,b,s)) && attacker(s) ==> {rg}")
                        },
                        ObligationKind::SecurityAllTraces,
                    ));
                }
                SecurityObligation::InjectiveAgreement {
                    id,
                    commit_role,
                    running_role,
                    ..
                } => {
                    let pair = (commit_role.clone(), running_role.clone());
                    if !outputs.emitted_commit_pairs.contains(&pair)
                        || !outputs.emitted_running_pairs.contains(&pair)
                    {
                        return Err(ModelError::UnsupportedConstruct(format!(
                            "failed to emit InjectiveAgreement obligation `{id}` in ProVerif model (commit_emitted={}, running_emitted={})",
                            outputs.emitted_commit_pairs.contains(&pair),
                            outputs.emitted_running_pairs.contains(&pair)
                        )));
                    }
                    let cev = &ctx.commit_events[&pair];
                    let rev = &ctx.running_events[&pair];
                    let rg = rev_guard_hosts(&["a".to_string(), "b".to_string()]);
                    if sanity_events_done.insert(cev.clone()) {
                        if rg.is_empty() {
                            out.push_str(&format!(
                                "query a: host, b: host, t: bitstring; event({cev}(a, b, t)).\n"
                            ));
                            expected_obligations.push((
                                format!("event({cev}(a,b,t))"),
                                ObligationKind::ReachabilityQuery,
                            ));
                        } else {
                            out.push_str(&format!(
                                "query a: host, b: host, t: bitstring; event({cev}(a, b, t)) ==> {rg}.\n"
                            ));
                            expected_obligations.push((
                                format!("event({cev}(a,b,t)) ==> {rg}"),
                                ObligationKind::ReachabilityQuery,
                            ));
                        }
                    }
                    let rhs = if rg.is_empty() {
                        format!("inj-event({rev}(b, a, t))")
                    } else {
                        format!("inj-event({rev}(b, a, t)) || {rg}")
                    };
                    out.push_str(&format!(
                        "query a: host, b: host, t: bitstring; inj-event({cev}(a, b, t)) ==> {rhs}.\n"
                    ));
                    expected_obligations.push((
                        format!("inj-event({cev}(a,b,t)) ==> {rhs}"),
                        ObligationKind::SecurityAllTraces,
                    ));
                }
                SecurityObligation::KeystreamUnique { .. } => {
                    return Err(ModelError::UnsupportedConstruct(
                        "KeystreamUnique unsupported in ProVerif".to_string(),
                    ));
                }
                SecurityObligation::DiffEquiv { id } => {
                    if !ctx.model.has_diff {
                        return Err(ModelError::UnsupportedConstruct(format!(
                            "DiffEquiv obligation `{id}` cannot be emitted in non-diff ProVerif model"
                        )));
                    }
                }
            }
        }
    }

    Ok(expected_obligations)
}

pub(super) fn emit_main_process(
    ctx: &RoleEmitCtx<'_>,
    out: &mut String,
    host_names: &BTreeMap<String, String>,
    role_peer_params: &BTreeMap<String, Vec<String>>,
    malicious: bool,
) {
    // Emit main process instantiating distinct honest & dishonest hosts
    out.push_str("process\n");
    if ctx.model.has_pke {
        let mut sk_names: BTreeMap<String, String> = BTreeMap::new();
        for role in &ctx.model.roles {
            let sk = format!("sk_{}", ctx.role_slugs[&role.name]);
            sk_names.insert(role.name.clone(), sk.clone());
            out.push_str(&format!("  new {sk}: skey;\n"));
        }
        for role in &ctx.model.roles {
            let hn = &host_names[&role.name];
            let sk = &sk_names[&role.name];
            out.push_str(&format!(
                "  insert pkTable({hn}, pk({sk})); out(ov_net_ch, pk({sk}));\n"
            ));
        }
        if malicious {
            out.push_str("  new skI: skey;\n");
            out.push_str("  insert pkTable(dishI, pk(skI)); out(ov_net_ch, pk(skI));\n");
            out.push_str("  event RevLtk(dishI); out(ov_net_ch, skI);\n");
        }
        let kargs = if !ctx.model.shared_keys.is_empty() {
            for k in &ctx.model.shared_keys {
                out.push_str(&format!("  new {k}_ab: bitstring;\n"));
            }
            ctx.model
                .shared_keys
                .iter()
                .map(|k| format!(", {k}_ab"))
                .collect::<String>()
        } else {
            String::new()
        };
        let mut procs = Vec::new();
        if ctx.is_multi_peer {
            for role in &ctx.model.roles {
                let hn = &host_names[&role.name];
                let sk = &sk_names[&role.name];
                procs.push(format!("(!Role_{}({hn}, {sk}{kargs}))", role.safe_name));
            }
        } else {
            for role in &ctx.model.roles {
                for host_role in &ctx.model.roles {
                    let hn = &host_names[&host_role.name];
                    let sk = &sk_names[&host_role.name];
                    procs.push(format!("(!Role_{}({hn}, {sk}{kargs}))", role.safe_name));
                }
            }
        }
        out.push_str(&format!("  {}\n", procs.join(" | ")));
    } else if !ctx.model.shared_keys.is_empty() {
        for k in &ctx.model.shared_keys {
            out.push_str(&format!("  new {k}_ab: bitstring;\n"));
        }
        let kargs = ctx
            .model
            .shared_keys
            .iter()
            .map(|k| format!("{k}_ab"))
            .collect::<Vec<_>>()
            .join(", ");
        let mut procs = Vec::new();
        for role in &ctx.model.roles {
            let self_h = &host_names[&role.name];
            if ctx.is_multi_peer {
                let mut args = vec![self_h.clone()];
                for p in role_peer_params.get(&role.name).into_iter().flatten() {
                    args.push(host_names.get(p).unwrap_or(self_h).clone());
                }
                args.push(kargs.clone());
                procs.push(format!("(!Role_{}({}))", role.safe_name, args.join(", ")));
            } else if role.knows_peer_initially {
                let peer_h = ctx
                    .model
                    .roles
                    .iter()
                    .find(|r| r.name != role.name)
                    .map(|r| host_names[&r.name].as_str())
                    .unwrap_or(self_h.as_str());
                procs.push(format!(
                    "(!Role_{}({self_h}, {peer_h}, {kargs}))",
                    role.safe_name
                ));
            } else {
                procs.push(format!("(!Role_{}({self_h}, {kargs}))", role.safe_name));
            }
        }
        out.push_str(&format!("  {}\n", procs.join(" | ")));
    } else {
        let mut procs = Vec::new();
        for role in &ctx.model.roles {
            let self_h = &host_names[&role.name];
            if ctx.is_multi_peer {
                let mut args = vec![self_h.clone()];
                for p in role_peer_params.get(&role.name).into_iter().flatten() {
                    args.push(host_names.get(p).unwrap_or(self_h).clone());
                }
                procs.push(format!("(!Role_{}({}))", role.safe_name, args.join(", ")));
            } else if role.knows_peer_initially {
                let peer_h = ctx
                    .model
                    .roles
                    .iter()
                    .find(|r| r.name != role.name)
                    .map(|r| host_names[&r.name].as_str())
                    .unwrap_or(self_h.as_str());
                procs.push(format!("(!Role_{}({self_h}, {peer_h}))", role.safe_name));
            } else {
                procs.push(format!("(!Role_{}({self_h}))", role.safe_name));
            }
        }
        out.push_str(&format!("  {}\n", procs.join(" | ")));
    }
}
