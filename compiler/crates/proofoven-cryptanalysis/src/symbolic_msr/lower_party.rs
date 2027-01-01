use std::collections::{BTreeMap, BTreeSet};

use proofoven_syntax::{Expr, Spanned, Stmt};

use super::horn::{HornClause, HornFact};
use super::lower_expr::lower_expr_to_term;
use super::lower_helpers::{
    collect_party_key_refs, collect_pke_dec_targets, ensure_peer_binding,
    extract_msg_field_names, fact_mentions_var, flatten_pair_term,
};
use super::lower_proto::{record_lowering_incomplete, LowerProtoState, PendingMsg};
use super::lower_secrets::extract_msg_field_groups;
use super::lower_stmts::{extract_pending_pke_info, lower_party_stmts, PartyLowerCtx};
use super::msr_types::{MsrFact, MsrRule};
use super::term::Term;

pub(super) fn lower_party_block(
    party: &str,
    stmts: &[Spanned<Stmt>],
    outgoing: &[(String, Spanned<Expr>)],
    round_hint: u64,
    st: &mut LowerProtoState,
) {
    let cur_step = *st.party_step.get(party).unwrap_or(&0);
    let next_step = cur_step + 1;
    st.rule_seq += 1;
    let rule_name = format!("{party}_r{round_hint}_s{}", st.rule_seq);

    let prev_vars = st
        .party_state_vars
        .get(party)
        .cloned()
        .unwrap_or_default();

    let mut premises = Vec::new();
    let mut actions = Vec::new();
    let mut conclusions = Vec::new();

    // Linear state premise carrying previously established local variables
    let mut state_in_args = vec![Term::pub_const(cur_step.to_string())];
    for v in &prev_vars {
        state_in_args.push(Term::var(v));
    }
    premises.push(MsrFact::linear(format!("Step_{party}"), state_in_args));

    let ltk_var = format!("ltk_{party}");

    let mut local_env: BTreeMap<String, Term> = st
        .party_env
        .get(party)
        .cloned()
        .unwrap_or_default();
    let mut group_vars: BTreeSet<String> = st
        .party_group_vars
        .get(party)
        .cloned()
        .unwrap_or_default();
    let mut local_origin: BTreeMap<String, (String, String)> = st
        .party_var_origin
        .get(party)
        .cloned()
        .unwrap_or_default();
    let mut peer_vars: BTreeMap<String, (String, String)> = st
        .party_peer_vars
        .get(party)
        .cloned()
        .unwrap_or_default();
    let mut local_pke_pt: BTreeMap<String, (Term, Vec<Option<(String, String)>>)> =
        BTreeMap::new();
    for v in &prev_vars {
        local_env.insert(v.clone(), Term::var(v));
    }
    local_env.insert("sk".to_string(), Term::var(&ltk_var));

    let mut new_state_vars = prev_vars.clone();

    // Pre-scan key references in this party block to bind `pk_*` / `sk_*` cleanly.
    let mut pk_refs = BTreeMap::new();
    let mut sk_refs = BTreeMap::new();
    collect_party_key_refs(stmts, outgoing, &st.party_list, &mut pk_refs, &mut sk_refs);
    for (ident, owner) in sk_refs {
        if owner == party {
            local_env.insert(ident, Term::var(&ltk_var));
        } else {
            let other_ltk = format!("ltk_{owner}");
            premises.push(MsrFact::persist(
                "Ltk",
                vec![Term::pub_const(&owner), Term::var(&other_ltk)],
            ));
            local_env.insert(ident, Term::var(other_ltk));
        }
    }
    for (ident, owner) in pk_refs {
        if owner == party {
            let self_pk_var = format!("pk_self_{party}");
            if !local_env.contains_key(&ident) {
                premises.push(MsrFact::persist(
                    "Pk",
                    vec![Term::pub_const(party), Term::var(&self_pk_var)],
                ));
            }
            local_env.insert(ident, Term::var(self_pk_var));
        } else if st.threat_is_malicious && st.uses_party_pke {
            let (_, pk_peer_var) = ensure_peer_binding(
                party,
                &owner,
                &mut peer_vars,
                &mut premises,
                &mut new_state_vars,
            );
            local_env.insert(ident, Term::var(pk_peer_var));
        } else {
            let pk_var = format!("pk_party_{owner}");
            premises.push(MsrFact::persist(
                "Pk",
                vec![Term::pub_const(&owner), Term::var(&pk_var)],
            ));
            local_env.insert(ident, Term::var(pk_var));
        }
    }

    // Consume any pending incoming network messages addressed to `party`
    let mut pke_dec_targets = BTreeMap::new();
    collect_pke_dec_targets(stmts, party, &st.party_list, &mut pke_dec_targets);
    let mut unpacked_pke_targets = BTreeSet::new();

    if let Some(incoming) = st.pending_in.remove(party) {
        for pending in incoming {
            if pending.field_names.is_empty() {
                premises.push(MsrFact::inp(pending.expected_shape));
            } else if pending.field_names.len() == 1
                && pending.pke_plaintext.is_some()
                && pke_dec_targets.contains_key(&pending.field_names[0])
            {
                let msg_name = &pending.field_names[0];
                let assigned_var = pke_dec_targets.get(msg_name).unwrap().clone();
                let pt_template = pending.pke_plaintext.as_ref().unwrap();
                let mut elems = Vec::new();
                flatten_pair_term(pt_template, &mut elems);

                let mut pat_elems = Vec::with_capacity(elems.len());
                let mut bound_assigned = false;
                for (idx, elem) in elems.into_iter().enumerate() {
                    let orig = pending
                        .pke_elem_origins
                        .get(idx)
                        .and_then(|o| o.as_ref());
                    if matches!(&elem, Term::Pub(p) if p == &pending.from)
                        && st.threat_is_malicious
                        && st.uses_party_pke
                    {
                        let (peer_var, _) = ensure_peer_binding(
                            party,
                            &pending.from,
                            &mut peer_vars,
                            &mut premises,
                            &mut new_state_vars,
                        );
                        pat_elems.push(Term::var(peer_var));
                    } else if let Some((orig_party, orig_var)) = orig {
                        if orig_party == party {
                            pat_elems.push(Term::var(orig_var));
                            if !bound_assigned {
                                local_env.insert(assigned_var.clone(), Term::var(orig_var));
                            }
                        } else if !bound_assigned {
                            pat_elems.push(Term::var(&assigned_var));
                            local_env.insert(assigned_var.clone(), Term::var(&assigned_var));
                            local_origin.insert(
                                assigned_var.clone(),
                                (orig_party.clone(), orig_var.clone()),
                            );
                            if !new_state_vars.contains(&assigned_var) {
                                new_state_vars.push(assigned_var.clone());
                            }
                            bound_assigned = true;
                        } else {
                            let fv = format!("in_{msg_name}_{idx}");
                            pat_elems.push(Term::var(fv));
                        }
                    } else if !bound_assigned && !matches!(&elem, Term::Pub(_)) {
                        pat_elems.push(Term::var(&assigned_var));
                        local_env.insert(assigned_var.clone(), Term::var(&assigned_var));
                        if !new_state_vars.contains(&assigned_var) {
                            new_state_vars.push(assigned_var.clone());
                        }
                        bound_assigned = true;
                    } else if matches!(&elem, Term::Pub(_)) {
                        pat_elems.push(elem);
                    } else {
                        let fv = format!("in_{msg_name}_{idx}");
                        pat_elems.push(Term::var(fv));
                    }
                }
                let pat_pt = Term::tuple(pat_elems);
                premises.push(MsrFact::inp(Term::aenc(
                    pat_pt,
                    Term::pk(Term::var(&ltk_var)),
                )));
                unpacked_pke_targets.insert(assigned_var);
            } else {
                // Build a pattern with fresh pattern variables for each received field
                let pat_vars: Vec<Term> = pending
                    .field_names
                    .iter()
                    .enumerate()
                    .map(|(idx, fname)| {
                        let vname = format!("in_{fname}");
                        local_env.insert(fname.clone(), Term::var(&vname));
                        if pending.field_is_group.get(idx).copied().unwrap_or(false) {
                            group_vars.insert(fname.clone());
                            group_vars.insert(vname.clone());
                        }
                        if !new_state_vars.contains(&vname) {
                            new_state_vars.push(vname.clone());
                        }
                        Term::var(vname)
                    })
                    .collect();
                let in_pat = if pat_vars.len() == 1 {
                    pat_vars[0].clone()
                } else {
                    Term::tuple(pat_vars)
                };
                premises.push(MsrFact::inp(in_pat));
            }
        }
    }

    // Lower statements recursively (handling constant control flow and failing closed on runtime guards).
    let mut ctx = PartyLowerCtx {
        party,
        ltk_var: &ltk_var,
        local_env: &mut local_env,
        group_vars: &mut group_vars,
        local_origin: &mut local_origin,
        peer_vars: &mut peer_vars,
        local_pke_pt: &mut local_pke_pt,
        new_state_vars: &mut new_state_vars,
        unpacked_pke_targets: &unpacked_pke_targets,
        premises: &mut premises,
        actions: &mut actions,
        conclusions: &mut conclusions,
        st,
    };
    let aborted = lower_party_stmts(stmts, &mut ctx);

    // Lower outgoing `party -> recipient: msg` arrows only if control flow did not abort.
    if !aborted {
        for (to, msg) in outgoing {
            let mut errs = Vec::new();
            let msg_term = lower_expr_to_term(
                &msg.node,
                &local_env,
                &group_vars,
                &st.schemes,
                &mut errs,
            );
            for e in errs {
                record_lowering_incomplete(st, e);
            }
            conclusions.push(MsrFact::out(msg_term.clone()));
            st.horn_clauses.push(HornClause::fact(
                format!("horn_{rule_name}_out"),
                HornFact::Attacker(msg_term.clone()),
            ));
            let fnames = extract_msg_field_names(&msg.node);
            let fgroups =
                extract_msg_field_groups(&msg.node, &local_env, &group_vars, &st.schemes);
            let (pke_plaintext, pke_elem_origins) = extract_pending_pke_info(
                &msg.node,
                &local_pke_pt,
                &local_env,
                &group_vars,
                &st.schemes,
                &local_origin,
            );
            st.pending_in.entry(to.clone()).or_default().push(PendingMsg {
                from: party.to_string(),
                field_names: fnames,
                field_is_group: fgroups,
                pke_plaintext,
                pke_elem_origins,
                expected_shape: msg_term,
            });
        }

        // Emit next linear state fact carrying state variables
        let mut state_out_args = vec![Term::pub_const(next_step.to_string())];
        for v in &new_state_vars {
            state_out_args.push(Term::var(v));
        }
        conclusions.push(MsrFact::linear(format!("Step_{party}"), state_out_args));

        st.party_step.insert(party.to_string(), next_step);
        st.party_state_vars
            .insert(party.to_string(), new_state_vars);
        st.party_env.insert(party.to_string(), local_env);
        st.party_group_vars.insert(party.to_string(), group_vars);
        st.party_var_origin.insert(party.to_string(), local_origin);
        st.party_peer_vars.insert(party.to_string(), peer_vars);
    }

    // Bind `Ltk` premise whenever this rule references `ltk_var` in premises, actions, or conclusions.
    let ltk_used = premises
        .iter()
        .chain(actions.iter())
        .chain(conclusions.iter())
        .any(|f| fact_mentions_var(f, &ltk_var));
    if ltk_used {
        let already_bound = premises.iter().any(|p| {
            matches!(p, MsrFact::Persist(n, args) if n == "Ltk" && args.get(1) == Some(&Term::var(&ltk_var)))
        });
        if !already_bound {
            premises.push(MsrFact::persist(
                "Ltk",
                vec![Term::pub_const(party), Term::var(&ltk_var)],
            ));
        }
    }

    st.rules
        .push(MsrRule::new(rule_name, premises, actions, conclusions));
}
