use super::rule_steps::{RuleEmitCtx, RuleOutputs};
use crate::ir_model::{sanitize_ident, ModelError, SecurityObligation};
use crate::status::ObligationKind;
use std::collections::BTreeSet;

pub(super) fn emit_lemmas(
    ctx: &RuleEmitCtx<'_>,
    out: &mut String,
    has_pk_rev: bool,
    has_shk_rev: bool,
    outputs: &RuleOutputs,
) -> Result<Vec<(String, ObligationKind)>, ModelError> {
    let mut expected_obligations: Vec<(String, ObligationKind)> = Vec::new();
    let mut emitted_lemma_ids: BTreeSet<String> = BTreeSet::new();
    let mut record_lemma_id = |raw_id: &str| -> Result<String, ModelError> {
        let sanitized = sanitize_ident(raw_id)?;
        if !emitted_lemma_ids.insert(sanitized.clone()) {
            return Err(ModelError::UnsupportedConstruct(format!(
                "duplicate Tamarin lemma identifier `{sanitized}`"
            )));
        }
        Ok(sanitized)
    };

    // Emit checked `[sources]` lemma whenever aenc partial-deconstruction pairs exist
    if !outputs.source_in_checks.is_empty() && !outputs.source_out_actions.is_empty() {
        let mut disjuncts = Vec::new();
        for (in_name, _var, tag) in &outputs.source_in_checks {
            if let Some(out_name) = outputs.source_out_actions.get(tag) {
                disjuncts.push(format!(
                    "(All v m #i. {in_name}(v, m)@i ==> ((Ex #j. KU(v)@j & #j < #i) | (Ex #j. {out_name}(m)@j)))"
                ));
            }
        }
        if !disjuncts.is_empty() {
            let types_id = record_lemma_id("types")?;
            out.push_str(&format!(
                "lemma {types_id} [sources]:\n  \"{}\"\n\n",
                disjuncts.join("\n   & ")
            ));
            expected_obligations.push((types_id, ObligationKind::SecurityAllTraces));
        }
    }

    // Helper for honest-party compromise exclusions
    let rev_guard = |a: &str, b: &str| -> String {
        let mut clauses = Vec::new();
        if has_pk_rev {
            clauses.push(format!("(Ex #r. RevLtk({a})@r)"));
            clauses.push(format!("(Ex #r. RevLtk({b})@r)"));
        }
        if has_shk_rev {
            clauses.push(format!("(Ex #r. RevShk({a}, {b})@r)"));
            clauses.push(format!("(Ex #r. RevShk({b}, {a})@r)"));
        }
        clauses.join(" | ")
    };
    let not_rev_guard = |a: &str, b: &str| -> String {
        let mut clauses = Vec::new();
        if has_pk_rev {
            clauses.push(format!("not (Ex #r. RevLtk({a})@r)"));
            clauses.push(format!("not (Ex #r. RevLtk({b})@r)"));
        }
        if has_shk_rev {
            clauses.push(format!("not (Ex #r. RevShk({a}, {b})@r)"));
            clauses.push(format!("not (Ex #r. RevShk({b}, {a})@r)"));
        }
        clauses.join(" & ")
    };

    // Mandatory `exists-trace` sanity lemmas (vacuity defense, plan/engines.md §3.2)
    for (rname, comp) in &outputs.complete_events {
        let raw_lemma_name = format!("sanity_exec_{}", sanitize_ident(&rname.to_ascii_lowercase())?);
        let lemma_name = record_lemma_id(&raw_lemma_name)?;
        let guard = not_rev_guard("A", "B");
        if guard.is_empty() {
            out.push_str(&format!(
                "lemma {lemma_name}: exists-trace\n  \"Ex A B #i. {comp}(A, B)@i\"\n\n"
            ));
        } else {
            out.push_str(&format!(
                "lemma {lemma_name}: exists-trace\n  \"Ex A B #i. {comp}(A, B)@i & {guard}\"\n\n"
            ));
        }
        expected_obligations.push((lemma_name, ObligationKind::SanityExistsTrace));
    }

    // Sanity reachability lemma for each antecedent action fact in security lemmas
    let mut sanity_facts_emitted = BTreeSet::new();
    for ob in &ctx.model.obligations {
        match ob {
            SecurityObligation::Secrecy { id, .. } => {
                if outputs.emitted_sec_ids.contains(id) {
                    let act = &ctx.sec_events[id];
                    if sanity_facts_emitted.insert(act.clone()) {
                        let raw_sname =
                            format!("sanity_ant_{}", sanitize_ident(&id.to_ascii_lowercase())?);
                        let sname = record_lemma_id(&raw_sname)?;
                        out.push_str(&format!(
                            "lemma {sname}: exists-trace\n  \"Ex A B s #i. {act}(A, B, s)@i\"\n\n"
                        ));
                        expected_obligations.push((sname, ObligationKind::SanityExistsTrace));
                    }
                }
            }
            SecurityObligation::InjectiveAgreement { id, commit_role, .. } => {
                if outputs.emitted_commit_roles.contains(commit_role) {
                    let cname = &ctx.commit_events[commit_role];
                    if sanity_facts_emitted.insert(cname.clone()) {
                        let raw_sname =
                            format!("sanity_ant_{}", sanitize_ident(&id.to_ascii_lowercase())?);
                        let sname = record_lemma_id(&raw_sname)?;
                        out.push_str(&format!(
                            "lemma {sname}: exists-trace\n  \"Ex A B t #i. {cname}(A, B, t)@i\"\n\n"
                        ));
                        expected_obligations.push((sname, ObligationKind::SanityExistsTrace));
                    }
                }
            }
            SecurityObligation::KeystreamUnique { id, .. } => {
                if outputs.ks_action_emitted
                    && sanity_facts_emitted.insert("UseKeystream".to_string())
                {
                    let raw_sname =
                        format!("sanity_ant_{}", sanitize_ident(&id.to_ascii_lowercase())?);
                    let sname = record_lemma_id(&raw_sname)?;
                    out.push_str(&format!(
                        "lemma {sname}: exists-trace\n  \"Ex k pn #i. UseKeystream(k, pn)@i\"\n\n"
                    ));
                    expected_obligations.push((sname, ObligationKind::SanityExistsTrace));
                }
            }
            SecurityObligation::DiffEquiv { .. } => {}
        }
    }

    // Emit security `all-traces` lemmas — fail closed if ANY derived obligation failed to emit (RT-W5-01).
    let mut emitted_obs_equiv = false;
    for ob in &ctx.model.obligations {
        match ob {
            SecurityObligation::Secrecy { id, .. } => {
                if !outputs.emitted_sec_ids.contains(id) {
                    return Err(ModelError::UnsupportedConstruct(format!(
                        "failed to emit Secrecy obligation `{id}` in Tamarin model"
                    )));
                }
                let lemma_id = record_lemma_id(id)?;
                let act = &ctx.sec_events[id];
                let rg = rev_guard("A", "B");
                let rhs = if rg.is_empty() {
                    "not (Ex #j. K(s)@j)".to_string()
                } else {
                    format!("not (Ex #j. K(s)@j) | {rg}")
                };
                out.push_str(&format!(
                    "lemma {lemma_id}:\n  \"All A B s #i. {act}(A, B, s)@i ==> {rhs}\"\n\n"
                ));
                expected_obligations.push((lemma_id, ObligationKind::SecurityAllTraces));
            }
            SecurityObligation::InjectiveAgreement {
                id,
                commit_role,
                running_role,
                ..
            } => {
                if !outputs.emitted_commit_roles.contains(commit_role)
                    || !outputs.emitted_running_roles.contains(running_role)
                {
                    return Err(ModelError::UnsupportedConstruct(format!(
                        "failed to emit InjectiveAgreement obligation `{id}` in Tamarin model (commit_emitted={}, running_emitted={})",
                        outputs.emitted_commit_roles.contains(commit_role),
                        outputs.emitted_running_roles.contains(running_role)
                    )));
                }
                let lemma_id = record_lemma_id(id)?;
                let cname = &ctx.commit_events[commit_role];
                let rname = &ctx.running_events[running_role];
                let rg = rev_guard("A", "B");
                let core = format!(
                    "(Ex #j. {rname}(B, A, t)@j & #j < #i & not (Ex #i2. {cname}(A, B, t)@i2 & not (#i2 = #i)))"
                );
                let rhs = if rg.is_empty() {
                    core
                } else {
                    format!("{core} | {rg}")
                };
                out.push_str(&format!(
                    "lemma {lemma_id}:\n  \"All A B t #i. {cname}(A, B, t)@i ==> {rhs}\"\n\n"
                ));
                expected_obligations.push((lemma_id, ObligationKind::SecurityAllTraces));
            }
            SecurityObligation::KeystreamUnique { id, .. } => {
                if !outputs.ks_action_emitted {
                    return Err(ModelError::UnsupportedConstruct(format!(
                        "failed to emit KeystreamUnique obligation `{id}` in Tamarin model"
                    )));
                }
                let lemma_id = record_lemma_id(id)?;
                out.push_str(&format!(
                    "lemma {lemma_id}:\n  \"All k pn #i #j. UseKeystream(k, pn)@i & UseKeystream(k, pn)@j ==> #i = #j\"\n\n"
                ));
                expected_obligations.push((lemma_id, ObligationKind::SecurityAllTraces));
            }
            SecurityObligation::DiffEquiv { id } => {
                if !ctx.diff_mode {
                    continue;
                }
                if !ctx.model.has_diff {
                    return Err(ModelError::UnsupportedConstruct(format!(
                        "failed to emit DiffEquiv obligation `{id}`: model has no diff site"
                    )));
                }
                let obs_id = record_lemma_id("Observational_equivalence")?;
                expected_obligations.push((obs_id, ObligationKind::Equivalence));
                emitted_obs_equiv = true;
            }
        }
    }

    if ctx.diff_mode && ctx.model.has_diff && !emitted_obs_equiv {
        let obs_id = record_lemma_id("Observational_equivalence")?;
        expected_obligations.push((obs_id, ObligationKind::Equivalence));
    }

    Ok(expected_obligations)
}
