use super::guard::{
    CANONICAL_EQUALITY_RESTRICTION_FORMULA, CANONICAL_EQUALITY_RESTRICTION_NAME,
    CANONICAL_ONE_KEY_RESTRICTION_FORMULA, CANONICAL_ONE_KEY_RESTRICTION_NAME,
};
use super::lemmas::emit_lemmas;
use super::rule_steps::RuleEmitCtx;
use super::rules::emit_role_rules;
use super::types::TranslatedTamarin;
use crate::ir_model::{
    sanitize_ident, scan_unsupported_role_steps, ModelError, RoleStep, SecurityObligation, SymTerm,
    SymbolicProtocolModel, ThreatModel,
};
use std::collections::BTreeMap;

/// Translate an audited `SymbolicProtocolModel` into a self-contained Tamarin `.spthy` theory.
///
/// Defaults to `--diff` mode when `model.has_diff` is `true`, and trace mode otherwise.
pub fn translate_to_tamarin(
    model: &SymbolicProtocolModel,
) -> Result<TranslatedTamarin, ModelError> {
    translate_to_tamarin_with_mode(model, model.has_diff)
}

/// Translate an audited `SymbolicProtocolModel` into a self-contained Tamarin `.spthy` theory
/// with explicit trace (`diff_mode = false`) vs observational-equivalence (`diff_mode = true`)
/// mode (`FAM-11`).
///
/// - When `diff_mode == false`: renders `SymTerm::Diff { left, .. }` as `left` so trace secrecy
///   and agreement lemmas remain verifiable, and omits `DiffEquiv` from `expected_obligations`.
/// - When `diff_mode == true`: renders `SymTerm::Diff { left, right }` as `diff(left, right)`
///   and includes `Observational_equivalence` (plus sanity and trace lemmas) for `--diff` mode.
pub fn translate_to_tamarin_with_mode(
    model: &SymbolicProtocolModel,
    diff_mode: bool,
) -> Result<TranslatedTamarin, ModelError> {
    if model.roles.len() > 2 {
        return Err(ModelError::UnsupportedConstruct(format!(
            "Tamarin translator supports at most 2 parties without explicit peer bindings, got {}",
            model.roles.len()
        )));
    }
    let mut unsupported_steps = Vec::new();
    for role in &model.roles {
        scan_unsupported_role_steps(&role.steps, &mut unsupported_steps);
    }
    if !unsupported_steps.is_empty() {
        return Err(ModelError::UnsupportedConstruct(unsupported_steps.join("; ")));
    }

    let mut out = String::new();
    let theory_name = sanitize_ident(&model.safe_name)?;
    out.push_str(&format!("// ProofOven audited Tamarin 1.12.0 model\n"));
    out.push_str(&format!("// model_digest: {}\n", model.model_digest()));
    out.push_str(&format!("theory {theory_name}\nbegin\n\n"));

    // Builtins
    let mut builtins = Vec::new();
    if model.has_pke {
        builtins.push("asymmetric-encryption");
    }
    if model.has_senc {
        builtins.push("symmetric-encryption");
    }
    if model.has_hash {
        builtins.push("hashing");
    }
    if model.has_sign {
        builtins.push("signing");
    }
    if model.has_dh {
        builtins.push("diffie-hellman");
    }
    if model.has_xor {
        builtins.push("xor");
    }
    if !builtins.is_empty() {
        out.push_str(&format!("builtins: {}\n", builtins.join(", ")));
    }

    // Extra function declarations
    let mut fn_decls = Vec::new();
    if model.has_hmac {
        fn_decls.push("hmac/2".to_string());
    }
    for (fname, arity) in &model.extra_functions {
        fn_decls.push(format!("{}/{arity}", sanitize_ident(fname)?));
    }
    if !fn_decls.is_empty() {
        out.push_str(&format!("functions: {}\n", fn_decls.join(", ")));
    }
    out.push('\n');

    let malicious = model.threat == ThreatModel::MaliciousActive;
    let has_pk_rev = model.has_pke && malicious;
    let has_shk_rev = !model.shared_keys.is_empty() && malicious;

    // Setup rules: long-term asymmetric keys
    if model.has_pke {
        out.push_str(
            "rule Register_pk:\n  [ Fr(~sk) ]\n  --[ Reg($A) ]->\n  [ !Ltk($A, ~sk), !Pk($A, pk(~sk)), Out(pk(~sk)) ]\n\n",
        );
        out.push_str(&format!(
            "restriction {CANONICAL_ONE_KEY_RESTRICTION_NAME}:\n  \"{CANONICAL_ONE_KEY_RESTRICTION_FORMULA}\"\n\n"
        ));
        if malicious {
            out.push_str(
                "rule Reveal_ltk:\n  [ !Ltk($A, sk) ]\n  --[ RevLtk($A) ]->\n  [ Out(sk) ]\n\n",
            );
        }
    }

    // Setup rules: long-term shared symmetric keys
    for skey in &model.shared_keys {
        let safe_k = sanitize_ident(skey)?;
        out.push_str(&format!(
            "rule Register_shk_{safe_k}:\n  [ Fr(~{safe_k}) ]\n  --[ RegShk_{safe_k}($A, $B) ]->\n  [ !Shk_{safe_k}($A, $B, ~{safe_k}) ]\n\n"
        ));
        out.push_str(&format!(
            "restriction OneShkPerPair_{safe_k}:\n  \"All A B #i #j. RegShk_{safe_k}(A, B)@i & RegShk_{safe_k}(A, B)@j ==> #i = #j\"\n\n"
        ));
        if malicious {
            out.push_str(&format!(
                "rule Reveal_shk_{safe_k}:\n  [ !Shk_{safe_k}($A, $B, {safe_k}) ]\n  --[ RevShk($A, $B) ]->\n  [ Out({safe_k}) ]\n\n"
            ));
        }
    }

    // Assign deterministic message round tags to avoid partial-deconstruction loops on aenc.
    let mut role_binds: BTreeMap<(String, String), SymTerm> = BTreeMap::new();
    for role in &model.roles {
        for step in &role.steps {
            if let RoleStep::Bind { var, term } = step {
                role_binds.insert((role.name.clone(), var.clone()), term.clone());
            }
        }
    }
    let mut msg_tag_counter = 0usize;
    let mut send_tags: BTreeMap<(String, String), String> = BTreeMap::new();
    for role in &model.roles {
        for step in &role.steps {
            if let RoleStep::Send { to_role, msg_var, msg } = step {
                let is_aenc = matches!(msg, SymTerm::Aenc { .. })
                    || role_binds
                        .get(&(role.name.clone(), msg_var.clone()))
                        .is_some_and(|t| matches!(t, SymTerm::Aenc { .. }));
                if is_aenc {
                    msg_tag_counter += 1;
                    let tag = format!("m{msg_tag_counter}");
                    send_tags.insert((role.name.clone(), msg_var.clone()), tag.clone());
                    send_tags.insert((to_role.clone(), msg_var.clone()), tag);
                }
            }
        }
    }

    let mut sec_events: BTreeMap<String, String> = BTreeMap::new(); // obligation_id -> ActionFactName
    let mut running_events: BTreeMap<String, String> = BTreeMap::new(); // role -> Running_<Role>
    let mut commit_events: BTreeMap<String, String> = BTreeMap::new(); // role -> Commit_<Role>

    // Pre-index secrecy obligations by role & var
    let mut sec_by_role: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
    for ob in &model.obligations {
        if let SecurityObligation::Secrecy { id, role, var, .. } = ob {
            sec_by_role
                .entry(role.clone())
                .or_default()
                .push((id.clone(), var.clone()));
            sec_events.insert(id.clone(), format!("Secret_{}", sanitize_ident(id)?));
        }
    }

    // Pre-index agreement obligations
    let mut agree_obs = Vec::new();
    for ob in &model.obligations {
        if let SecurityObligation::InjectiveAgreement {
            id,
            commit_role,
            running_role,
            agree_vars,
            running_agree_vars,
        } = ob
        {
            let run_vars = if running_agree_vars.is_empty() {
                agree_vars.clone()
            } else {
                running_agree_vars.clone()
            };
            agree_obs.push((
                id.clone(),
                commit_role.clone(),
                running_role.clone(),
                agree_vars.clone(),
                run_vars,
            ));
            running_events
                .entry(running_role.clone())
                .or_insert_with(|| format!("Running_{}", sanitize_ident(running_role).unwrap_or_default()));
            commit_events
                .entry(commit_role.clone())
                .or_insert_with(|| format!("Commit_{}", sanitize_ident(commit_role).unwrap_or_default()));
        }
    }

    let ctx = RuleEmitCtx {
        model,
        send_tags: &send_tags,
        sec_by_role: &sec_by_role,
        agree_obs: &agree_obs,
        sec_events: &sec_events,
        running_events: &running_events,
        commit_events: &commit_events,
        diff_mode,
    };

    let outputs = emit_role_rules(&ctx)?;

    if outputs.has_assert_eq {
        out.push_str(&format!(
            "restriction {CANONICAL_EQUALITY_RESTRICTION_NAME}:\n  \"{CANONICAL_EQUALITY_RESTRICTION_FORMULA}\"\n\n"
        ));
    }

    out.push_str(&outputs.emit_roles_rules);

    let expected_obligations = emit_lemmas(&ctx, &mut out, has_pk_rev, has_shk_rev, &outputs)?;

    out.push_str("end\n");

    Ok(TranslatedTamarin {
        theory_name,
        source: out,
        expected_obligations,
        model_digest: model.model_digest(),
        is_diff: diff_mode && model.has_diff,
    })
}
