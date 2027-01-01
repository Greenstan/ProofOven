//! Audited `.oven -> .spthy` translator and Tamarin Prover `1.12.0` subprocess runner.
//!
//! Enforces:
//! - Tamarin `#917` guard (`validate_tamarin_model`): rejects any `last(` inside
//!   `restriction` blocks and forbids raw `axiom` declarations.
//! - Mandatory `--quit-on-warning --derivcheck-timeout=60` flags (never `0`).
//! - Mandatory `exists-trace` sanity lemmas for protocol completion and every
//!   security-lemma antecedent action fact (vacuity defense).
//! - Clean subprocess execution with non-deadlocking piped I/O, hard timeout,
//!   process termination, and RAII temp directory cleanup.

use crate::ir_model::{
    sanitize_ident, scan_unsupported_role_steps, ModelError, ProtocolRole, RecvExpect,
    RecvPatternItem, RoleStep, SecurityObligation, SymTerm, SymbolicProtocolModel, ThreatModel,
};
use crate::registry::{
    augmented_path_env, parse_tamarin_semver, parse_tamarin_version, EngineAvailability,
    EngineRegistry,
};
use crate::status::{
    parse_tamarin_status_for_file, ObligationKind, ParsedEngineReport,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::io::Read;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Generated Tamarin `.spthy` model bundled with its expected obligation manifest.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TranslatedTamarin {
    pub theory_name: String,
    pub source: String,
    pub expected_obligations: Vec<(String, ObligationKind)>,
    pub model_digest: String,
    pub is_diff: bool,
}

/// Execution options for invoking `tamarin-prover`.
#[derive(Debug, Clone)]
pub struct TamarinRunOptions {
    pub binary_override: Option<PathBuf>,
    pub heuristic: Option<char>,
    pub diff_mode: bool,
    pub timeout: Duration,
    pub derivcheck_timeout_secs: u64,
    pub search_dirs: Option<Vec<PathBuf>>,
}

impl Default for TamarinRunOptions {
    fn default() -> Self {
        Self {
            binary_override: None,
            heuristic: None,
            diff_mode: false,
            timeout: Duration::from_secs(60),
            derivcheck_timeout_secs: 60,
            search_dirs: None,
        }
    }
}

/// Errors produced before or during Tamarin execution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TamarinExecError {
    GuardRejected(String),
    Unavailable { binary: String, install_hint: String },
    Io(String),
}

impl std::fmt::Display for TamarinExecError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::GuardRejected(msg) => write!(f, "Tamarin safety guard rejected model: {msg}"),
            Self::Unavailable {
                binary,
                install_hint,
            } => write!(f, "engine `{binary}` unavailable: {install_hint}"),
            Self::Io(msg) => write!(f, "Tamarin subprocess I/O error: {msg}"),
        }
    }
}

impl std::error::Error for TamarinExecError {}

const CANONICAL_EQUALITY_RESTRICTION_NAME: &str = "Equality";
const CANONICAL_EQUALITY_RESTRICTION_FORMULA: &str = "All x y #i. Eq(x, y) @ i ==> x = y";
const CANONICAL_ONE_KEY_RESTRICTION_NAME: &str = "OneKeyPerAgent";
const CANONICAL_ONE_KEY_RESTRICTION_FORMULA: &str = "All A #i #j. Reg(A)@i & Reg(A)@j ==> #i = #j";

fn is_canonical_restriction(name: &str, formula: &str) -> bool {
    let trimmed = formula.trim();
    if name == CANONICAL_EQUALITY_RESTRICTION_NAME {
        return trimmed == CANONICAL_EQUALITY_RESTRICTION_FORMULA;
    }
    if name == CANONICAL_ONE_KEY_RESTRICTION_NAME {
        return trimmed == CANONICAL_ONE_KEY_RESTRICTION_FORMULA;
    }
    if let Some(k) = name.strip_prefix("OneShkPerPair_") {
        if !k.is_empty() && k.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
            let expected =
                format!("All A B #i #j. RegShk_{k}(A, B)@i & RegShk_{k}(A, B)@j ==> #i = #j");
            return trimmed == expected;
        }
    }
    false
}

/// Static safety validator enforcing Tamarin `#917` defect guard and
/// canonical restriction allowlisting:
/// - Rejects any `last(` call inside any `restriction <name>: "..."` block
///   (quote-aware comment-stripped scan with escaped-quote handling inside
///   restriction formulas so comments or `\"` cannot evade or spoof detection).
/// - Rejects raw `axiom` declarations (deprecated & unverified).
/// - Rejects any `restriction` other than the exact canonical restrictions
///   emitted by this translator (`Equality`, `OneKeyPerAgent`, `OneShkPerPair_<k>`).
pub fn validate_tamarin_model(source: &str) -> Result<(), String> {
    let stripped = strip_spthy_comments(source);
    let bytes = stripped.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;

    while i < len {
        // Skip quoted strings/constants outside `restriction` formulas.
        if bytes[i] == b'"' {
            i = skip_double_quoted(&stripped, i)?;
            continue;
        }
        if bytes[i] == b'\'' {
            i += 1;
            while i < len && bytes[i] != b'\'' {
                i += 1;
            }
            if i < len {
                i += 1;
            }
            continue;
        }
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let word = &stripped[start..i];
            if word == "axiom" {
                return Err("unverified `axiom` declaration forbidden in generated .spthy (use checked restrictions)".to_string());
            }
            if word == "restriction" {
                let mut j = i;
                while j < len && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                let name_start = j;
                while j < len && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                    j += 1;
                }
                let rname = &stripped[name_start..j];
                while j < len && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if rname.is_empty() || j >= len || bytes[j] != b':' {
                    return Err(
                        "Tamarin #917 guard: malformed `restriction` header (expected `restriction <name>: \"...\"`)"
                            .to_string(),
                    );
                }
                j += 1;
                while j < len && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j >= len || bytes[j] != b'"' {
                    return Err("Tamarin #917 guard: malformed `restriction` without quoted formula".to_string());
                }
                let formula_start = j + 1;
                let end_after_quote = skip_double_quoted(&stripped, j)?;
                let formula_end = end_after_quote - 1;
                let formula = &stripped[formula_start..formula_end];
                if contains_last_atom(formula) {
                    return Err(format!(
                        "Tamarin #917 guard: `last(...)` forbidden inside restriction formula `{formula}`"
                    ));
                }
                if !is_canonical_restriction(rname, formula) {
                    return Err(format!(
                        "Tamarin guard: unauthorized restriction `{rname}` forbidden (only canonical generated restrictions allowed)"
                    ));
                }
                i = end_after_quote;
                continue;
            }
        } else {
            i += 1;
        }
    }
    Ok(())
}

fn skip_double_quoted(s: &str, open_idx: usize) -> Result<usize, String> {
    let bytes = s.as_bytes();
    let len = bytes.len();
    let mut i = open_idx + 1;
    while i < len {
        if bytes[i] == b'\\' {
            // Skip escaped character (`\"`, `\\`, etc.).
            i = (i + 2).min(len);
            continue;
        }
        if bytes[i] == b'"' {
            return Ok(i + 1);
        }
        i += 1;
    }
    Err("unterminated double-quoted string in .spthy model".to_string())
}

fn contains_last_atom(formula: &str) -> bool {
    let bytes = formula.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    while i < len {
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            if &formula[start..i] == "last" {
                let mut j = i;
                while j < len && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j < len && bytes[j] == b'(' {
                    return true;
                }
            }
        } else {
            i += 1;
        }
    }
    false
}

fn strip_spthy_comments(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    let bytes = input.as_bytes();
    let mut i = 0usize;
    let mut in_dquote = false;
    let mut in_squote = false;
    while i < bytes.len() {
        if in_dquote {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                out.push(bytes[i] as char);
                out.push(bytes[i + 1] as char);
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                in_dquote = false;
            }
            out.push(bytes[i] as char);
            i += 1;
        } else if in_squote {
            if bytes[i] == b'\'' {
                in_squote = false;
            }
            out.push(bytes[i] as char);
            i += 1;
        } else if bytes[i] == b'"' {
            in_dquote = true;
            out.push('"');
            i += 1;
        } else if bytes[i] == b'\'' {
            in_squote = true;
            out.push('\'');
            i += 1;
        } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            out.push(' ');
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            out.push(' ');
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            i = (i + 2).min(bytes.len());
        } else {
            out.push(bytes[i] as char);
            i += 1;
        }
    }
    out
}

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

    let mut source_out_actions: BTreeMap<String, String> = BTreeMap::new(); // tag -> OUT action name
    let mut source_in_checks: Vec<(String, String, String)> = Vec::new(); // (IN_name, var, tag)
    let mut sec_events: BTreeMap<String, String> = BTreeMap::new(); // obligation_id -> ActionFactName
    let mut running_events: BTreeMap<String, String> = BTreeMap::new(); // role -> Running_<Role>
    let mut commit_events: BTreeMap<String, String> = BTreeMap::new(); // role -> Commit_<Role>
    let mut complete_events: Vec<(String, String)> = Vec::new(); // (role, ProtoComplete_<Role>)
    let mut ks_action_emitted = false;
    let mut has_assert_eq = false;
    let mut emit_roles_rules = String::new();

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

    // Emit MSR rules per role
    let mut emitted_sec_ids: BTreeSet<String> = BTreeSet::new();
    let mut emitted_running_roles: BTreeSet<String> = BTreeSet::new();
    let mut emitted_commit_roles: BTreeSet<String> = BTreeSet::new();
    let mut role_count_key_vars: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    for role in &model.roles {
        let r_safe = &role.safe_name;
        let self_id = role_agent_var(role);
        let peer_id = peer_agent_var(role);
        let segments = split_role_into_rule_segments(&role.steps);

        let mut env_terms: BTreeMap<String, String> = BTreeMap::new();
        let mut recv_plaintexts: BTreeMap<String, String> = BTreeMap::new();
        let mut fresh_vars: BTreeSet<String> = BTreeSet::new();
        let mut bound_vars: BTreeSet<String> = BTreeSet::new();
        let mut state_vars: Vec<String> = vec![self_id.clone()];
        let mut state_known: BTreeSet<String> = BTreeSet::new();
        state_known.insert(self_id.clone());
        let mut knows_peer = role.knows_peer_initially;
        if knows_peer {
            state_vars.push(peer_id.clone());
            state_known.insert(peer_id.clone());
        }
        let mut prev_state_fact: Option<(String, Vec<String>)> = None;
        let mut rule_idx = 0usize;
        let mut sk_loaded = false;
        let mut peer_pk_loaded = false;
        let mut shk_loaded: BTreeSet<String> = BTreeSet::new();

        for (seg_idx, seg) in segments.iter().enumerate() {
            let is_last_seg = seg_idx + 1 == segments.len();
            rule_idx += 1;
            let rule_name = format!("{r_safe}_{rule_idx}");
            let mut premises: Vec<String> = Vec::new();
            let mut actions: Vec<String> = Vec::new();
            let mut conclusions: Vec<String> = Vec::new();

            if let Some((pname, pvars)) = &prev_state_fact {
                premises.push(format!("{pname}({})", pvars.join(", ")));
            }

            let mut need_own_sk = false;
            let mut need_peer_pk = false;
            let mut seg_shks = BTreeSet::new();
            scan_segment_needs(
                seg,
                role,
                model,
                diff_mode,
                &mut need_own_sk,
                &mut need_peer_pk,
                &mut seg_shks,
            );

            if need_own_sk && !sk_loaded {
                let sk_var = format!("sk_{}", role.safe_name.to_ascii_lowercase());
                premises.push(format!("!Ltk({self_id}, {sk_var})"));
                sk_loaded = true;
                if !state_vars.contains(&sk_var) {
                    state_vars.push(sk_var.clone());
                    state_known.insert(sk_var.clone());
                }
                env_terms.insert(format!("__sk_{}", role.name), sk_var);
            }

            // Track freshly generated/received symbols during this segment
            let mut seg_fresh_for_sec: Vec<String> = Vec::new();
            let mut seg_recv_vars: Vec<String> = Vec::new();
            let mut pending_in_actions: Vec<String> = Vec::new();
            let mut seg_out_tag: Option<(String, String)> = None;

            for step in seg {
                match step {
                    RoleStep::FreshNonce { var, .. } | RoleStep::FreshSessionKey { var } => {
                        let tv = format!("~{var}");
                        premises.push(format!("Fr({tv})"));
                        fresh_vars.insert(var.clone());
                        bound_vars.insert(var.clone());
                        env_terms.insert(var.clone(), tv.clone());
                        if !state_vars.contains(&tv) {
                            state_vars.push(tv.clone());
                            state_known.insert(tv);
                        }
                        seg_fresh_for_sec.push(var.clone());
                    }
                    RoleStep::Recv {
                        from_role,
                        msg_var,
                        expect,
                    } => {
                        let tag = send_tags.get(&(role.name.clone(), msg_var.clone())).cloned();
                        let sk_var = env_terms
                            .get(&format!("__sk_{}", role.name))
                            .cloned()
                            .unwrap_or_else(|| format!("sk_{}", role.safe_name.to_ascii_lowercase()));
                        let in_pat = match expect {
                            RecvExpect::RawVar => {
                                // Prefix with `in_` to avoid Tamarin sort clash with `$A` / `$B`!
                                let rv = format!("in_{msg_var}");
                                bound_vars.insert(rv.clone());
                                env_terms.insert(msg_var.clone(), rv.clone());
                                if !state_vars.contains(&rv) {
                                    state_vars.push(rv.clone());
                                }
                                seg_recv_vars.push(rv.clone());
                                rv
                            }
                            RecvExpect::AencTuple { items } => {
                                let mut parts = Vec::new();
                                let mut untagged_parts = Vec::new();
                                if let Some(t) = &tag {
                                    parts.push(format!("'{t}'"));
                                }
                                for it in items {
                                    let rendered_item = match it {
                                        RecvPatternItem::CheckVar(v) => {
                                            env_terms.get(v).cloned().unwrap_or_else(|| v.clone())
                                        }
                                        RecvPatternItem::CheckPeer => peer_id.clone(),
                                        RecvPatternItem::BindPeer => {
                                            knows_peer = true;
                                            if !state_vars.contains(&peer_id) {
                                                state_vars.push(peer_id.clone());
                                                state_known.insert(peer_id.clone());
                                            }
                                            peer_id.clone()
                                        }
                                        RecvPatternItem::BindVar(v) => {
                                            bound_vars.insert(v.clone());
                                            env_terms.insert(v.clone(), v.clone());
                                            if !state_vars.contains(v) {
                                                state_vars.push(v.clone());
                                            }
                                            seg_recv_vars.push(v.clone());
                                            v.clone()
                                        }
                                    };
                                    untagged_parts.push(rendered_item.clone());
                                    parts.push(rendered_item);
                                }
                                let plain_repr = if untagged_parts.len() == 1 {
                                    untagged_parts[0].clone()
                                } else {
                                    format!("<{}>", untagged_parts.join(", "))
                                };
                                recv_plaintexts.insert(msg_var.clone(), plain_repr);
                                let ct = format!("aenc(<{}>, pk({sk_var}))", parts.join(", "));
                                if let Some(t) = &tag {
                                    for it in items {
                                        if let RecvPatternItem::BindVar(v) = it {
                                            let in_name = format!("IN_{r_safe}_{rule_idx}_{v}");
                                            pending_in_actions
                                                .push(format!("{in_name}({v}, {ct})"));
                                            source_in_checks.push((
                                                in_name,
                                                v.clone(),
                                                t.clone(),
                                            ));
                                        }
                                    }
                                }
                                let _ = from_role;
                                ct
                            }
                            RecvExpect::AencSingle { item } => {
                                let inner = match item {
                                    RecvPatternItem::CheckVar(v) => {
                                        env_terms.get(v).cloned().unwrap_or_else(|| v.clone())
                                    }
                                    RecvPatternItem::CheckPeer => peer_id.clone(),
                                    RecvPatternItem::BindPeer => {
                                        knows_peer = true;
                                        if !state_vars.contains(&peer_id) {
                                            state_vars.push(peer_id.clone());
                                        }
                                        peer_id.clone()
                                    }
                                    RecvPatternItem::BindVar(v) => {
                                        bound_vars.insert(v.clone());
                                        env_terms.insert(v.clone(), v.clone());
                                        if !state_vars.contains(v) {
                                            state_vars.push(v.clone());
                                        }
                                        seg_recv_vars.push(v.clone());
                                        v.clone()
                                    }
                                };
                                recv_plaintexts.insert(msg_var.clone(), inner.clone());
                                if let Some(t) = &tag {
                                    format!("aenc(<'{t}', {inner}>, pk({sk_var}))")
                                } else {
                                    format!("aenc({inner}, pk({sk_var}))")
                                }
                            }
                            RecvExpect::PlainTuple { items } => {
                                let mut parts = Vec::new();
                                for it in items {
                                    match it {
                                        RecvPatternItem::CheckVar(v) => {
                                            parts.push(
                                                env_terms.get(v).cloned().unwrap_or_else(|| v.clone()),
                                            );
                                        }
                                        RecvPatternItem::CheckPeer => parts.push(peer_id.clone()),
                                        RecvPatternItem::BindPeer => {
                                            knows_peer = true;
                                            if !state_vars.contains(&peer_id) {
                                                state_vars.push(peer_id.clone());
                                            }
                                            parts.push(peer_id.clone());
                                        }
                                        RecvPatternItem::BindVar(v) => {
                                            bound_vars.insert(v.clone());
                                            env_terms.insert(v.clone(), v.clone());
                                            if !state_vars.contains(v) {
                                                state_vars.push(v.clone());
                                            }
                                            seg_recv_vars.push(v.clone());
                                            parts.push(v.clone());
                                        }
                                    }
                                }
                                format!("<{}>", parts.join(", "))
                            }
                        };
                        premises.push(format!("In({in_pat})"));
                    }
                    RoleStep::Bind { var, term } => {
                        // Skip redundant `x = PKE_Dec(sk, m)` since `In(aenc(...))` already matched,
                        // but preserve the matched plaintext alias in `env_terms` when `var` is not
                        // already resolvable (so `RoleStep::Output` referencing e.g. `nb_check`
                        // never emits an unbound variable in Tamarin).
                        if let SymTerm::Adec { ct, .. } = term {
                            if lookup_term_expr(var, &env_terms).is_none()
                                && var
                                    .strip_suffix("i_rec")
                                    .and_then(|s| env_terms.get(&format!("{s}_i")))
                                    .is_none()
                                && var
                                    .strip_suffix("r_rec")
                                    .and_then(|s| env_terms.get(&format!("{s}_r")))
                                    .is_none()
                            {
                                if let SymTerm::Var(ct_var) = ct.as_ref() {
                                    if let Some(plain) = recv_plaintexts.get(ct_var) {
                                        env_terms.insert(var.clone(), plain.clone());
                                    }
                                }
                            }
                            continue;
                        }
                        let tag = send_tags.get(&(role.name.clone(), var.clone())).map(String::as_str);
                        let rendered = render_tamarin_term(
                            term,
                            role,
                            model,
                            &env_terms,
                            &self_id,
                            &peer_id,
                            tag,
                            diff_mode,
                        );
                        env_terms.insert(var.clone(), rendered);
                        bound_vars.insert(var.clone());
                    }
                    RoleStep::AssertEq { lhs, rhs } => {
                        has_assert_eq = true;
                        let lhs_t = render_tamarin_term(
                            lhs,
                            role,
                            model,
                            &env_terms,
                            &self_id,
                            &peer_id,
                            None,
                            diff_mode,
                        );
                        let rhs_t = render_tamarin_term(
                            rhs,
                            role,
                            model,
                            &env_terms,
                            &self_id,
                            &peer_id,
                            None,
                            diff_mode,
                        );
                        actions.push(format!("Eq({lhs_t}, {rhs_t})"));
                    }
                    RoleStep::Send { msg_var, msg, .. } => {
                        let tag = send_tags
                            .get(&(role.name.clone(), msg_var.clone()))
                            .cloned();
                        let rendered = render_tamarin_term(
                            msg,
                            role,
                            model,
                            &env_terms,
                            &self_id,
                            &peer_id,
                            tag.as_deref(),
                            diff_mode,
                        );
                        if let Some(t) = tag {
                            let out_name = format!("OUT_{r_safe}_{rule_idx}");
                            actions.push(format!("{out_name}({rendered})"));
                            source_out_actions.insert(t.clone(), out_name);
                            seg_out_tag = Some((t, rendered.clone()));
                        }
                        conclusions.push(format!("Out({rendered})"));
                    }
                    RoleStep::KeystreamUse { key, nonce, .. } => {
                        let k_expr = env_terms.get(key).cloned().unwrap_or_else(|| key.clone());
                        let n_expr = env_terms.get(nonce).cloned().unwrap_or_else(|| nonce.clone());
                        actions.push(format!("UseKeystream({k_expr}, {n_expr})"));
                        ks_action_emitted = true;
                    }
                    RoleStep::Output { term } => {
                        let rendered = render_tamarin_term(
                            term,
                            role,
                            model,
                            &env_terms,
                            &self_id,
                            &peer_id,
                            None,
                            diff_mode,
                        );
                        actions.push(format!("RoleOutput({self_id}, {rendered})"));
                    }
                    RoleStep::Verify { cond } => {
                        return Err(ModelError::UnsupportedConstruct(format!(
                            "unlowered RoleStep::Verify({cond:?}) reached Tamarin emission"
                        )));
                    }
                    RoleStep::If { .. } => {
                        return Err(ModelError::UnsupportedConstruct(
                            "RoleStep::If reached Tamarin emission".to_string(),
                        ));
                    }
                }
            }

            // Load peer public key if needed (after `BindPeer` if responder learns `$A` from `m1`).
            if need_peer_pk && !peer_pk_loaded && knows_peer {
                let pk_var = format!("pk_{}", role.peer_role.as_deref().unwrap_or("peer").to_ascii_lowercase());
                premises.push(format!("!Pk({peer_id}, {pk_var})"));
                peer_pk_loaded = true;
                env_terms.insert(format!("__pk_peer_{}", role.name), pk_var.clone());
                if !state_vars.contains(&pk_var) {
                    state_vars.push(pk_var);
                }
            }

            // Load shared symmetric keys if needed (ordered canonically by role index 0, 1).
            for skey in &seg_shks {
                if !shk_loaded.contains(skey) && knows_peer {
                    let (p0, p1) = if role.index == 0 {
                        (self_id.as_str(), peer_id.as_str())
                    } else {
                        (peer_id.as_str(), self_id.as_str())
                    };
                    premises.push(format!("!Shk_{skey}({p0}, {p1}, {skey})"));
                    shk_loaded.insert(skey.clone());
                    env_terms.insert(skey.clone(), skey.clone());
                    if !state_vars.contains(skey) {
                        state_vars.push(skey.clone());
                    }
                }
            }

            // Resolve `pk_peer` placeholders inside `conclusions` / `actions` once `!Pk` is loaded.
            if let Some(pk_var) = env_terms.get(&format!("__pk_peer_{}", role.name)).cloned() {
                for c in &mut conclusions {
                    *c = c.replace("__PEER_PK__", &pk_var);
                }
                for a in &mut actions {
                    *a = a.replace("__PEER_PK__", &pk_var);
                }
            }
            if let Some((t, _)) = &seg_out_tag {
                let _ = t;
            }

            actions.extend(pending_in_actions);

            // Emit `Secret_*` actions once the secret term is available in `env_terms`
            // (for Bob in NSPK/NSLPK, emit `Secret_bob_nb` right when `nb` is generated!).
            if let Some(sec_list) = sec_by_role.get(&role.name) {
                for (ob_id, var) in sec_list {
                    if emitted_sec_ids.contains(ob_id) {
                        continue;
                    }
                    if let Some(expr) = lookup_term_expr(var, &env_terms) {
                        if knows_peer && (is_last_seg || seg_fresh_for_sec.contains(var)) {
                            let act_name = &sec_events[ob_id];
                            actions.push(format!("{act_name}({self_id}, {peer_id}, {expr})"));
                            emitted_sec_ids.insert(ob_id.clone());
                            role_count_key_vars
                                .entry(role.name.clone())
                                .or_default()
                                .insert(var.clone());
                        }
                    }
                }
            }

            // Emit `Running_*` and `Commit_*` actions when all agreed values are bound.
            for (_ob_id, commit_role, running_role, agree_vars, run_vars) in &agree_obs {
                if &role.name == running_role && !emitted_running_roles.contains(running_role) {
                    if knows_peer {
                        if let Some(tuple_expr) = resolve_agree_tuple(run_vars, &env_terms) {
                            let rname = &running_events[running_role];
                            actions.push(format!("{rname}({self_id}, {peer_id}, {tuple_expr})"));
                            emitted_running_roles.insert(running_role.clone());
                        }
                    }
                }
                if is_last_seg
                    && &role.name == commit_role
                    && !emitted_commit_roles.contains(commit_role)
                {
                    if knows_peer {
                        if let Some(tuple_expr) = resolve_agree_tuple(agree_vars, &env_terms) {
                            let cname = &commit_events[commit_role];
                            actions.push(format!("{cname}({self_id}, {peer_id}, {tuple_expr})"));
                            emitted_commit_roles.insert(commit_role.clone());
                        }
                    }
                }
            }

            if is_last_seg && knows_peer {
                let comp = format!("ProtoComplete_{r_safe}");
                actions.push(format!("{comp}({self_id}, {peer_id})"));
                complete_events.push((role.name.clone(), comp));
            }

            if !is_last_seg {
                let next_state = format!("St_{r_safe}_{rule_idx}");
                // Clean state variables to those actually defined and needed
                let clean_state: Vec<String> = state_vars
                    .iter()
                    .filter(|v| {
                        v.starts_with('$')
                            || v.starts_with('~')
                            || bound_vars.contains(*v)
                            || v.starts_with("sk_")
                            || v.starts_with("pk_")
                            || model.shared_keys.contains(*v)
                    })
                    .cloned()
                    .collect();
                conclusions.push(format!("{next_state}({})", clean_state.join(", ")));
                prev_state_fact = Some((next_state, clean_state));
            }

            emit_roles_rules.push_str(&format!("rule {rule_name}:\n"));
            emit_roles_rules.push_str(&format!("  [ {} ]\n", premises.join(", ")));
            if actions.is_empty() {
                emit_roles_rules.push_str("  -->\n");
            } else {
                emit_roles_rules.push_str(&format!("  --[ {} ]->\n", actions.join(", ")));
            }
            emit_roles_rules.push_str(&format!("  [ {} ]\n\n", conclusions.join(", ")));
        }
    }

    if has_assert_eq {
        out.push_str(&format!(
            "restriction {CANONICAL_EQUALITY_RESTRICTION_NAME}:\n  \"{CANONICAL_EQUALITY_RESTRICTION_FORMULA}\"\n\n"
        ));
    }

    out.push_str(&emit_roles_rules);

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
    if !source_in_checks.is_empty() && !source_out_actions.is_empty() {
        let mut disjuncts = Vec::new();
        for (in_name, _var, tag) in &source_in_checks {
            if let Some(out_name) = source_out_actions.get(tag) {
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
    for (rname, comp) in &complete_events {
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
    for ob in &model.obligations {
        match ob {
            SecurityObligation::Secrecy { id, .. } => {
                if emitted_sec_ids.contains(id) {
                    let act = &sec_events[id];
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
                if emitted_commit_roles.contains(commit_role) {
                    let cname = &commit_events[commit_role];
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
                if ks_action_emitted && sanity_facts_emitted.insert("UseKeystream".to_string()) {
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
    for ob in &model.obligations {
        match ob {
            SecurityObligation::Secrecy { id, .. } => {
                if !emitted_sec_ids.contains(id) {
                    return Err(ModelError::UnsupportedConstruct(format!(
                        "failed to emit Secrecy obligation `{id}` in Tamarin model"
                    )));
                }
                let lemma_id = record_lemma_id(id)?;
                let act = &sec_events[id];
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
                if !emitted_commit_roles.contains(commit_role)
                    || !emitted_running_roles.contains(running_role)
                {
                    return Err(ModelError::UnsupportedConstruct(format!(
                        "failed to emit InjectiveAgreement obligation `{id}` in Tamarin model (commit_emitted={}, running_emitted={})",
                        emitted_commit_roles.contains(commit_role),
                        emitted_running_roles.contains(running_role)
                    )));
                }
                let lemma_id = record_lemma_id(id)?;
                let cname = &commit_events[commit_role];
                let rname = &running_events[running_role];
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
                if !ks_action_emitted {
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
                if !diff_mode {
                    continue;
                }
                if !model.has_diff {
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

    if diff_mode && model.has_diff && !emitted_obs_equiv {
        let obs_id = record_lemma_id("Observational_equivalence")?;
        expected_obligations.push((obs_id, ObligationKind::Equivalence));
    }

    out.push_str("end\n");

    Ok(TranslatedTamarin {
        theory_name,
        source: out,
        expected_obligations,
        model_digest: model.model_digest(),
        is_diff: diff_mode && model.has_diff,
    })
}

/// Split a role's sequential steps into MSR rule segments:
/// - New segment starts on every `Recv` (except if the current segment only has `FreshNonce`/`Bind` before the first `Recv`? Actually starting a new rule whenever a segment already has a `Send` or `KeystreamUse` or already had a `Recv` ensures:
///   - `Init_1`: `FreshNonce + Send`
///   - `Init_2`: `Recv + Bind + Send + Output`
///   - `Resp_1`: `Recv + FreshNonce + Bind + Send`
///   - `Resp_2`: `Recv + Bind + Output`
///   - `Supplicant_2` & `Supplicant_3` (splitting consecutive `KeystreamUse` into separate rules so `#i < #j`!)
fn split_role_into_rule_segments(steps: &[RoleStep]) -> Vec<Vec<RoleStep>> {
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

fn role_agent_var(role: &ProtocolRole) -> String {
    format!("$agent_{}", role.safe_name.to_ascii_lowercase())
}

fn peer_agent_var(role: &ProtocolRole) -> String {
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

fn scan_segment_needs(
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
fn render_tamarin_term(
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

#[cfg(test)]
fn replace_ident_token(input: &str, target: &str, replacement: &str) -> String {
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

fn lookup_term_expr(var: &str, env: &BTreeMap<String, String>) -> Option<String> {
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

fn resolve_agree_tuple(agree_vars: &[String], env: &BTreeMap<String, String>) -> Option<String> {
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

/// RAII temp directory helper that cleans up on drop.
struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(prefix: &str) -> Result<Self, String> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("proofoven_{prefix}_{pid}_{seq}"));
        std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        Ok(Self(dir))
    }
    fn path(&self) -> &std::path::Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Execute `tamarin-prover` on a `.spthy` model and return a fail-closed parsed report.
pub fn run_tamarin(
    spthy_source: &str,
    expected_obligations: &[(String, ObligationKind)],
    opts: &TamarinRunOptions,
) -> Result<ParsedEngineReport, TamarinExecError> {
    // Tamarin #917 & axiom static guard BEFORE spawning subprocess!
    validate_tamarin_model(spthy_source).map_err(TamarinExecError::GuardRejected)?;

    // Ensure derivcheck timeout is never 0 (guard T3).
    let deriv_timeout = opts.derivcheck_timeout_secs.max(1);

    const INSTALL_HINT: &str =
        "Install tamarin-prover 1.12.0 and Maude <= 3.5.1 into PATH or ~/.local/bin.";
    let (bin_path, detected_version) = if let Some(ov) = &opts.binary_override {
        if !ov.exists() {
            return Err(TamarinExecError::Unavailable {
                binary: ov.display().to_string(),
                install_hint: INSTALL_HINT.to_string(),
            });
        }
        let mut ver_cmd = Command::new(ov);
        ver_cmd
            .arg("--version")
            .env("PATH", augmented_path_env())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let (out, err, _ver_code, ver_timed_out) =
            run_command_with_timeout(ver_cmd, Duration::from_secs(5)).map_err(|e| {
                TamarinExecError::Unavailable {
                    binary: format!("{} (version probe failed: {e})", ov.display()),
                    install_hint: INSTALL_HINT.to_string(),
                }
            })?;
        if ver_timed_out {
            return Err(TamarinExecError::Unavailable {
                binary: format!("{} (version probe timed out)", ov.display()),
                install_hint: INSTALL_HINT.to_string(),
            });
        }
        let Some(v) = parse_tamarin_version(&format!("{out}\n{err}")) else {
            return Err(TamarinExecError::Unavailable {
                binary: format!("{} (missing or unrecognized version banner)", ov.display()),
                install_hint: INSTALL_HINT.to_string(),
            });
        };
        match parse_tamarin_semver(&v) {
            Some(sv) if sv >= (1, 12, 0) => (ov.clone(), Some(v)),
            Some(_) => {
                return Err(TamarinExecError::Unavailable {
                    binary: format!("tamarin-prover ({v}, need >= 1.12.0)"),
                    install_hint: INSTALL_HINT.to_string(),
                });
            }
            None => {
                return Err(TamarinExecError::Unavailable {
                    binary: format!("tamarin-prover ({v}, unparseable version; need >= 1.12.0)"),
                    install_hint: INSTALL_HINT.to_string(),
                });
            }
        }
    } else {
        let reg = EngineRegistry::new();
        let avail = match &opts.search_dirs {
            Some(dirs) => reg.probe_tool_in_dirs("tamarin", dirs),
            None => reg.probe_tool("tamarin"),
        };
        match avail {
            EngineAvailability::Available {
                path,
                detected_version,
            } => {
                let ver = if detected_version.is_empty() || detected_version == "unknown" {
                    None
                } else {
                    Some(detected_version)
                };
                (path, ver)
            }
            EngineAvailability::Unavailable {
                binary,
                install_hint,
            } => {
                return Err(TamarinExecError::Unavailable {
                    binary,
                    install_hint,
                })
            }
            EngineAvailability::VersionMismatch {
                detected_version,
                required_version,
                install_hint,
                ..
            } => {
                return Err(TamarinExecError::Unavailable {
                    binary: format!("tamarin-prover ({detected_version}, need {required_version})"),
                    install_hint,
                })
            }
            EngineAvailability::BuiltIn => unreachable!(),
        }
    };

    let tmp = TempDirGuard::create("tamarin").map_err(TamarinExecError::Io)?;
    let spthy_path = tmp.path().join("model.spthy");
    std::fs::write(&spthy_path, spthy_source).map_err(|e| TamarinExecError::Io(e.to_string()))?;

    let mut cmd = Command::new(&bin_path);
    cmd.arg("--prove")
        .arg("--quit-on-warning")
        .arg(format!("--derivcheck-timeout={deriv_timeout}"));
    if let Some(h) = opts.heuristic {
        cmd.arg(format!("--heuristic={h}"));
    }
    if opts.diff_mode {
        cmd.arg("--diff");
    }
    cmd.arg(&spthy_path)
        .env("PATH", augmented_path_env())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    let (stdout, stderr, exit_code, timed_out) = run_command_with_timeout(cmd, opts.timeout)
        .map_err(TamarinExecError::Io)?;

    let mut report = parse_tamarin_status_for_file(
        &stdout,
        &stderr,
        exit_code,
        timed_out,
        expected_obligations,
        spthy_path.to_str(),
    );
    if report
        .version
        .as_deref()
        .is_none_or(|v| v.is_empty() || v == "unknown")
    {
        report.version = detected_version;
    }
    Ok(report)
}

fn spawn_pipe_reader<R: Read + Send + 'static>(pipe: R) -> std::sync::mpsc::Receiver<Vec<u8>> {
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let mut reader = pipe;
        let mut buf = [0u8; 8192];
        loop {
            match reader.read(&mut buf) {
                Ok(0) => break,
                Ok(n) => {
                    if tx.send(buf[..n].to_vec()).is_err() {
                        break;
                    }
                }
                Err(_) => break,
            }
        }
    });
    rx
}

fn drain_receiver(rx: &std::sync::mpsc::Receiver<Vec<u8>>, budget: Duration) -> String {
    let mut out = Vec::new();
    let deadline = Instant::now() + budget;
    loop {
        let Some(rem) = deadline.checked_duration_since(Instant::now()) else {
            break;
        };
        match rx.recv_timeout(rem) {
            Ok(chunk) => out.extend_from_slice(&chunk),
            Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => break,
            Err(std::sync::mpsc::RecvTimeoutError::Timeout) => break,
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

fn kill_child_subtree(child: &mut std::process::Child) {
    #[cfg(unix)]
    {
        let pid = child.id().to_string();
        let _ = Command::new("pkill")
            .args(["-KILL", "-P", &pid])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
    }
    let _ = child.kill();
    let _ = child.wait();
}

/// Shared non-deadlocking subprocess runner with wall-clock timeout, child-subtree
/// cleanup, and bounded pipe draining (never blocks on `join()` if a grandchild
/// holds stdout/stderr open).
pub(crate) fn run_command_with_timeout(
    mut cmd: Command,
    timeout: Duration,
) -> Result<(String, String, Option<i32>, bool), String> {
    let mut child = cmd.spawn().map_err(|e| format!("failed to spawn: {e}"))?;
    let stdout_pipe = child.stdout.take().ok_or("missing stdout pipe")?;
    let stderr_pipe = child.stderr.take().ok_or("missing stderr pipe")?;

    let out_rx = spawn_pipe_reader(stdout_pipe);
    let err_rx = spawn_pipe_reader(stderr_pipe);

    let deadline = Instant::now() + timeout;
    let mut timed_out = false;
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break Some(st),
            Ok(None) => {
                if Instant::now() >= deadline {
                    timed_out = true;
                    #[cfg(unix)]
                    {
                        let pid = child.id().to_string();
                        let _ = Command::new("pkill")
                            .args(["-KILL", "-P", &pid])
                            .stdout(Stdio::null())
                            .stderr(Stdio::null())
                            .status();
                    }
                    let _ = child.kill();
                    let st = child.wait().ok();
                    break st;
                }
                std::thread::sleep(Duration::from_millis(20));
            }
            Err(e) => {
                kill_child_subtree(&mut child);
                return Err(format!("wait error: {e}"));
            }
        }
    };

    let drain_budget = Duration::from_millis(500);
    let stdout = drain_receiver(&out_rx, drain_budget);
    let stderr = drain_receiver(&err_rx, drain_budget);
    Ok((stdout, stderr, status.and_then(|s| s.code()), timed_out))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn guard_917_rejects_last_in_restriction_and_raw_axiom() {
        let bad = r#"
theory Bad
begin
restriction BadLast:
  "All x #i. Foo(x)@i ==> last(#i)"
end
"#;
        assert!(validate_tamarin_model(bad).is_err());

        let bad_ws = r#"
theory BadWs
begin
restriction BadLastWs:
  "All x #i. Foo(x)@i ==> last  (#i)"
end
"#;
        assert!(validate_tamarin_model(bad_ws).is_err());

        let bad_axiom = "theory Bad\nbegin\naxiom Fake: \"All #i. Foo()@i\"\nend\n";
        assert!(validate_tamarin_model(bad_axiom).is_err());

        // Commented-out last() and clean restriction must pass!
        let good = r#"
theory Good
begin
// restriction Ignored: "All #i. last(#i)"
/* restriction AlsoIgnored: "All #i. last(#i)" */
restriction OneKeyPerAgent:
  "All A #i #j. Reg(A)@i & Reg(A)@j ==> #i = #j"
end
"#;
        assert!(validate_tamarin_model(good).is_ok());
    }

    #[test]
    fn rt_w5_06_quote_aware_comment_strip_and_escaped_restriction_scan() {
        // Comment opener inside double-quoted string must NOT hide following `last(` or `axiom`.
        let hide_axiom = r#"
theory T
begin
rule R: [ ] --[ Note("/*") ]-> [ ]
axiom Evil: "All #i. Foo()@i"
end
"#;
        assert!(validate_tamarin_model(hide_axiom).is_err());

        // Escaped quote inside restriction formula must NOT terminate scanning before `last(#i)`.
        let escaped_last = r#"
theory T
begin
restriction R:
  "All x #i. Foo(\"bar\")@i ==> last(#i)"
end
"#;
        assert!(validate_tamarin_model(escaped_last).is_err());

        // Inline block comment must NOT fuse `axiom` with adjacent token.
        let fused_axiom = "theory T\nbegin\naxiom/*c*/Fake: \"true\"\nend\n";
        assert!(validate_tamarin_model(fused_axiom).is_err());
    }

    #[test]
    fn rt_w5_12_replace_ident_token_respects_boundaries() {
        assert_eq!(
            replace_ident_token("In(<tag, ticket, t, $t, ~t, 't'>)", "t", "hmac(k, x)"),
            "In(<tag, ticket, hmac(k, x), $t, ~t, 't'>)"
        );
        assert_eq!(
            replace_ident_token("In(<k_ab, $A, ticket>)", "ticket", "hmac(k_bs, <k_ab, $A>)"),
            "In(<k_ab, $A, hmac(k_bs, <k_ab, $A>)>)"
        );
    }
}
