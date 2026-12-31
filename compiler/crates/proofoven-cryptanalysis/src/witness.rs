use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::Span;
use serde::{Deserialize, Serialize};
use std::fmt;

pub const NO_ATTACK_VERDICT_LABEL: &str = "NO ATTACK FOUND WITHIN MODEL";
pub const ATTACK_FOUND_VERDICT_LABEL: &str = "ATTACK FOUND & RE-EXECUTED WITHIN MODEL";
pub const SUSPECTED_FINDING_VERDICT_LABEL: &str =
    "SUSPECTED STATIC FINDING(S) (NOT RE-EXECUTED)";
pub const INCONCLUSIVE_VERDICT_LABEL: &str = "INCONCLUSIVE (BUDGET / EVALUATOR LIMIT)";

/// Cryptographic security goal broken by an attack witness.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum AttackGoal {
    KeyRecovery,
    MessageRecovery,
    Distinguisher,
    Forgery,
    SoundnessBreak,
    PolicyViolation,
}

impl fmt::Display for AttackGoal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = match self {
            AttackGoal::KeyRecovery => "KeyRecovery",
            AttackGoal::MessageRecovery => "MessageRecovery",
            AttackGoal::Distinguisher => "Distinguisher",
            AttackGoal::Forgery => "Forgery",
            AttackGoal::SoundnessBreak => "SoundnessBreak",
            AttackGoal::PolicyViolation => "PolicyViolation",
        };
        f.write_str(s)
    }
}

/// Adversarial oracle/transcript access model required by an attack witness.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum AccessModel {
    CiphertextOnly,
    KnownPlaintext,
    ChosenPlaintext,
    ChosenCiphertext,
    PassiveTranscript,
    ActiveProtocol,
    StaticAudit,
}

impl fmt::Display for AccessModel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = match self {
            AccessModel::CiphertextOnly => "CiphertextOnly",
            AccessModel::KnownPlaintext => "KnownPlaintext",
            AccessModel::ChosenPlaintext => "ChosenPlaintext",
            AccessModel::ChosenCiphertext => "ChosenCiphertext",
            AccessModel::PassiveTranscript => "PassiveTranscript",
            AccessModel::ActiveProtocol => "ActiveProtocol",
            AccessModel::StaticAudit => "StaticAudit",
        };
        f.write_str(s)
    }
}

/// Independently re-executed attack or reduction-counterexample witness.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AttackWitness {
    pub attack_id: String,
    pub attack_class: String,
    pub target_name: String,
    pub summary: String,
    /// Must be `true` only when the user's actual `.oven` function was executed through
    /// `proofoven-eval` (or exact mathematical falsification) and independently verified on
    /// fresh inputs (Zero False-Positive Contract).
    pub reexecuted_verified: bool,
    pub trace_steps: Vec<String>,
    pub recovered_secret: Option<String>,
    pub observed_advantage: Option<f64>,
    pub claimed_bound: Option<f64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub goal: Option<AttackGoal>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub access_model: Option<AccessModel>,
    /// Oracle queries the attack itself needs under `access_model` (its query cost).
    /// Excludes the attacker's offline computation (e.g. trying every key on the known
    /// algorithm) and the fresh re-execution trials used to verify the witness.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub queries: Option<u64>,
    /// Bytes submitted in those `queries`, with the same exclusions.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub data_bytes: Option<u64>,
    pub repair_recipe: Vec<String>,
    pub diagnostic: DiagnosticEnvelope,
}

fn infer_goal(w: &AttackWitness) -> AttackGoal {
    if let Some(g) = w.goal {
        return g;
    }
    match w.attack_class.as_str() {
        "KeyRecovery" => AttackGoal::KeyRecovery,
        "MessageRecovery" => AttackGoal::MessageRecovery,
        "Distinguisher" => AttackGoal::Distinguisher,
        "Forgery" => AttackGoal::Forgery,
        "ReductionCounterexample" | "SoundnessBreak" | "Replay" => AttackGoal::SoundnessBreak,
        "NonceReuse" => AttackGoal::KeyRecovery,
        _ => AttackGoal::PolicyViolation,
    }
}

#[derive(Debug, Default)]
struct ClaimProfile {
    ind_eav: bool,
    ind_cpa: bool,
    ind_cca: bool,
    prp: bool,
    prf: bool,
    sprp: bool,
    ow_cpa: bool,
    kem_cpa: bool,
    kem_cca: bool,
    euf_cma: bool,
    int_ctxt: bool,
    aead: bool,
    realizes: bool,
    soundness: bool,
    zk: bool,
    conf_word: bool,
    auth_word: bool,
    equiv_operator: bool,
    raw_empty: bool,
}

impl ClaimProfile {
    fn has_cca_notion(&self) -> bool {
        self.ind_cca || self.sprp || self.kem_cca
    }
    fn has_cpa_notion(&self) -> bool {
        self.ind_cpa || self.prp || self.prf || self.kem_cpa
    }
    fn has_conf(&self) -> bool {
        self.equiv_operator
            || self.conf_word
            || self.ind_eav
            || self.ind_cpa
            || self.ind_cca
            || self.prp
            || self.prf
            || self.sprp
            || self.kem_cpa
            || self.kem_cca
            || self.aead
    }
    fn has_auth(&self) -> bool {
        self.realizes
            || self.soundness
            || self.zk
            || self.euf_cma
            || self.int_ctxt
            || self.aead
            || self.auth_word
    }
    fn is_generic(&self) -> bool {
        self.raw_empty || self.equiv_operator || (!self.has_conf() && !self.ow_cpa && !self.has_auth())
    }
}

fn strip_outer_parens(mut s: &str) -> &str {
    loop {
        let t = s.trim();
        if !(t.starts_with('(') && t.ends_with(')')) {
            return t;
        }
        let mut depth = 0usize;
        let mut wraps_all = true;
        for (idx, ch) in t.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 && idx + ch.len_utf8() < t.len() {
                        wraps_all = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if wraps_all && depth == 0 {
            s = &t[1..t.len() - 1];
        } else {
            return t;
        }
    }
}

fn find_top_level_keyword(s: &str, needle: &str) -> Option<usize> {
    let mut depth = 0usize;
    let bytes = s.as_bytes();
    let nb = needle.as_bytes();
    if bytes.len() < nb.len() {
        return None;
    }
    for i in 0..=bytes.len() - nb.len() {
        match bytes[i] {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth = depth.saturating_sub(1),
            _ if depth == 0 && bytes[i..i + nb.len()].eq_ignore_ascii_case(nb) => {
                return Some(i);
            }
            _ => {}
        }
    }
    None
}

fn contains_top_level_op(s: &str, ops: &[&str]) -> bool {
    ops.iter().any(|op| find_top_level_keyword(s, op).is_some())
}

/// Remove parenthesized call-argument lists directly attached to an identifier so target
/// identifiers inside `NOTION(TargetName)` are never tokenized as security notions (`R4-CA-05`),
/// while preserving grouping parentheses such as `(OW_CPA)` or `(IND_CCA)`.
fn strip_top_level_call_args(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut paren_is_call: Vec<bool> = Vec::new();
    let mut prev_is_ident = false;
    for ch in s.chars() {
        let skipping = paren_is_call.iter().any(|&c| c);
        match ch {
            '(' => {
                let is_call = !skipping && prev_is_ident;
                paren_is_call.push(is_call);
                if !skipping {
                    out.push(if is_call { ' ' } else { '(' });
                }
                prev_is_ident = false;
            }
            ')' => {
                let was_call = paren_is_call.pop().unwrap_or(false);
                let still_skipping = paren_is_call.iter().any(|&c| c);
                if !still_skipping {
                    out.push(if was_call { ' ' } else { ')' });
                }
                prev_is_ident = false;
            }
            _ if !skipping => {
                out.push(ch);
                prev_is_ident = ch.is_alphanumeric() || ch == '_' || ch == '\'';
            }
            _ => {
                prev_is_ident = false;
            }
        }
    }
    out
}

fn apply_notion_tokens(notion_text: &str, p: &mut ClaimProfile) {
    let tokens = proofoven_ir::assumptions::assumption_tokens(notion_text);
    let mut i = 0usize;
    while i < tokens.len() {
        let t = tokens[i].as_str();
        let next = tokens.get(i + 1).map(String::as_str).unwrap_or("");
        let next2 = tokens.get(i + 2).map(String::as_str).unwrap_or("");
        match t {
            "ind" | "indist" => match next {
                "eav" => {
                    p.ind_eav = true;
                    i += 1;
                }
                "cpa" => {
                    p.ind_cpa = true;
                    i += 1;
                }
                "cca" | "cca1" | "cca2" => {
                    p.ind_cca = true;
                    i += 1;
                }
                _ => {}
            },
            "indeav" => p.ind_eav = true,
            "indcpa" => p.ind_cpa = true,
            "indcca" | "indcca1" | "indcca2" | "symindcca" | "symindcca1" | "symindcca2" => {
                p.ind_cca = true
            }
            "prp" => match next {
                "cca" | "cca1" | "cca2" => {
                    p.sprp = true;
                    i += 1;
                }
                _ => p.prp = true,
            },
            "prpcca" | "prpcca1" | "prpcca2" => p.sprp = true,
            "sprp" => p.sprp = true,
            "prf" => p.prf = true,
            "ow" if next == "cpa" => {
                p.ow_cpa = true;
                i += 1;
            }
            "owcpa" => p.ow_cpa = true,
            "kem" if next == "ind" && next2 == "cpa" => {
                p.kem_cpa = true;
                i += 2;
            }
            "kem" if next == "ind" && matches!(next2, "cca" | "cca1" | "cca2") => {
                p.kem_cca = true;
                i += 2;
            }
            "kemindcpa" => p.kem_cpa = true,
            "kemindcca" | "kemindcca2" => p.kem_cca = true,
            "euf" | "suf" | "uf" if next == "cma" => {
                p.euf_cma = true;
                i += 1;
            }
            "eufcma" | "sufcma" | "ufcma" => p.euf_cma = true,
            "int" if next == "ctxt" => {
                p.int_ctxt = true;
                i += 1;
            }
            "intctxt" => p.int_ctxt = true,
            "aead" => p.aead = true,
            "realizes" => p.realizes = true,
            "soundness" => p.soundness = true,
            "zk" | "zkp" | "zeroknowledge" => p.zk = true,
            "secrecy" | "privacy" | "confidential" | "confidentiality" | "indistinguishable"
            | "semantic" => p.conf_word = true,
            "unforgeability" | "unforge" | "authenticity" | "authentication" | "integrity"
            | "auth" | "forgery" | "sound" | "knowledge" | "replay" => p.auth_word = true,
            _ => {}
        }
        i += 1;
    }
}

fn parse_claim_profile(claim_text: &str) -> ClaimProfile {
    let mut p = ClaimProfile::default();
    let trimmed = strip_outer_parens(claim_text);
    if trimmed.is_empty() {
        p.raw_empty = true;
        return p;
    }
    // Equivalence operators are syntax; never tokenize game names on either side.
    if contains_top_level_op(trimmed, &["~=_s", "~=_c", "~=", "==="]) {
        p.equiv_operator = true;
        return p;
    }
    // `Proto realizes Functionality` — never tokenize protocol or functionality identifiers.
    if find_top_level_keyword(trimmed, " realizes ").is_some() {
        p.realizes = true;
        return p;
    }
    // `Scheme is NOTION` — inspect only the notion clause on the right-hand side (`R4-CA-05`).
    if let Some(pos) = find_top_level_keyword(trimmed, " is ") {
        let rhs = strip_outer_parens(&trimmed[pos + 4..]);
        let notion_head = strip_top_level_call_args(rhs);
        apply_notion_tokens(&notion_head, &mut p);
        return p;
    }
    // Synthetic claims emitted for `zk_tx <Name> soundness` / `protocol <Name> soundness`.
    let words: Vec<&str> = trimmed.split_whitespace().collect();
    if words.len() >= 2
        && matches!(words[0].to_ascii_lowercase().as_str(), "zk_tx" | "protocol" | "scheme")
    {
        if words.last().is_some_and(|w| w.eq_ignore_ascii_case("soundness")) {
            p.soundness = true;
            return p;
        }
        if words.len() == 2 {
            // Bare `protocol Foo` without a specific predicate is generic.
            return p;
        }
    }
    // Comparison/equation claims like `Adv_Guess(A) == 0` — do not tokenize target symbols.
    if contains_top_level_op(trimmed, &["==", "!=", "<=", ">="]) {
        p.equiv_operator = true;
        return p;
    }
    // Function-style claim `NOTION(TargetIdent, ...)` — inspect only the predicate head (`R4-CA-05`).
    let head_only = strip_top_level_call_args(trimmed);
    apply_notion_tokens(&head_only, &mut p);
    p
}

#[derive(Debug, Default)]
struct ThreatProfile {
    empty: bool,
    invalid: bool,
    semi_honest: bool,
    active: bool,
    chosen_plaintext: bool,
    chosen_ciphertext: bool,
    chosen_message: bool,
    soundness: bool,
}

fn parse_threat_profile(threat_text: &str) -> ThreatProfile {
    let trimmed = threat_text.trim();
    let mut tp = ThreatProfile::default();
    if trimmed.is_empty() {
        tp.empty = true;
        return tp;
    }
    match proofoven_ir::threat::parse_structured_threat(trimmed) {
        Ok(parsed) => {
            use proofoven_ir::threat::ThreatMode;
            for mode in parsed.corruption_modes {
                match mode {
                    ThreatMode::SemiHonest => tp.semi_honest = true,
                    ThreatMode::Malicious
                    | ThreatMode::Byzantine
                    | ThreatMode::Covert
                    | ThreatMode::Mobile => tp.active = true,
                    ThreatMode::ChosenPlaintext => tp.chosen_plaintext = true,
                    ThreatMode::ChosenCiphertext => tp.chosen_ciphertext = true,
                    ThreatMode::ChosenMessage => tp.chosen_message = true,
                    ThreatMode::Soundness => tp.soundness = true,
                    _ => {}
                }
            }
        }
        Err(_) => tp.invalid = true,
    }
    tp
}

/// Structured dominance check on measured advantage vs a claimed bound.
/// Missing advantage is unmeasured (not 1.0); tiny positive bounds are compared directly
/// rather than collapsed into a hardcoded `1e-6` threshold.
fn measured_advantage_dominates(w: &AttackWitness, claimed_bound: Option<f64>) -> bool {
    let Some(obs) = w.observed_advantage else {
        return false;
    };
    if !obs.is_finite() || obs <= 0.0 {
        return false;
    }
    if let Some(bound) = claimed_bound {
        if !bound.is_finite() || bound < 0.0 {
            return false;
        }
        let tol = bound.abs() * 1e-9;
        if obs <= bound + tol {
            return false;
        }
    }
    true
}

/// Decide whether `w` cryptographically refutes a declared theorem/protocol claim under its
/// structured threat model and claimed advantage bound.
///
/// Structured rules:
/// 1. The witness must carry a measured, positive `observed_advantage`; `None` is unmeasured,
///    never treated as 1.0. A concrete bound is compared directly (including tiny bounds);
///    with no numeric bound any positive measured advantage is sufficient.
/// 2. Goals follow `KeyRecovery => MessageRecovery => Distinguisher`, with forgery/soundness
///    goals against authentication/realization claims.
/// 3. Access-model checks use the structured claim notion and the validated threat grammar
///    (`parse_structured_threat`, Spec 14 PRO-01), not keyword substrings. Static audits are
///    never witnesses; an explicitly CCA witness only refutes CCA/SPRP/active-generic claims.
pub fn witness_refutes_claim(
    w: &AttackWitness,
    claim_text: &str,
    threat_text: &str,
    claimed_bound: Option<f64>,
) -> bool {
    // Only independently re-executed witnesses may refute claims (`R4-CA-06`).
    if !w.reexecuted_verified {
        return false;
    }
    if !measured_advantage_dominates(w, claimed_bound) {
        return false;
    }
    if matches!(w.access_model, None | Some(AccessModel::StaticAudit)) {
        return false;
    }

    let claim = parse_claim_profile(claim_text);
    // An unparseable threat string must not silently suppress verified attacks (`R4-CA-06`):
    // treat invalid threat as unspecified rather than returning false outright.
    let threat = parse_threat_profile(threat_text);

    let has_cca_notion = claim.has_cca_notion() || claim.aead;
    let has_cpa_claim = has_cca_notion
        || claim.has_cpa_notion()
        || claim.ow_cpa
        || threat.chosen_plaintext;
    let has_eav_or_passive = claim.ind_eav || threat.semi_honest;
    let is_purely_passive_or_eav = has_eav_or_passive && !has_cpa_claim && !has_cca_notion;
    let is_generic_claim = claim.is_generic();
    let has_conf_claim = claim.has_conf();
    let has_auth_claim = claim.has_auth();
    let has_cca_claim = has_cca_notion
        || (is_generic_claim && (threat.chosen_ciphertext || threat.active));
    let passive_only_threat = threat.semi_honest
        && !threat.active
        && !threat.chosen_plaintext
        && !threat.chosen_ciphertext;
    let cpa_only_threat = threat.chosen_plaintext && !threat.chosen_ciphertext && !threat.active;

    let goal = infer_goal(w);
    let goal_matches = match goal {
        AttackGoal::PolicyViolation => true,
        AttackGoal::KeyRecovery => {
            has_conf_claim || claim.ow_cpa || has_auth_claim || is_generic_claim
        }
        AttackGoal::MessageRecovery => {
            if w.attack_class == "ReductionCounterexample" {
                true
            } else {
                has_conf_claim || claim.ow_cpa || is_generic_claim || claim.realizes
            }
        }
        AttackGoal::Distinguisher => {
            if w.attack_class == "ReductionCounterexample" {
                true
            } else {
                // A pure distinguisher does not invert a one-way (`OW_CPA`) cipher (`R4-CA-06`).
                has_conf_claim || is_generic_claim || claim.realizes
            }
        }
        AttackGoal::Forgery | AttackGoal::SoundnessBreak => {
            if w.attack_class == "ReductionCounterexample" {
                true
            } else {
                has_auth_claim || has_cca_claim || is_generic_claim
            }
        }
    };
    if !goal_matches {
        return false;
    }

    match w.access_model {
        Some(AccessModel::ChosenCiphertext) => {
            has_cca_claim && !passive_only_threat && !cpa_only_threat
        }
        Some(AccessModel::ChosenPlaintext) => {
            if is_purely_passive_or_eav {
                // Key recovery breaks EAV, and a 1-query distinguisher IS an EAV
                // distinguisher; multi-query CPA distinguishers do not refute passive/EAV.
                goal == AttackGoal::KeyRecovery || w.queries == Some(1)
            } else {
                has_cpa_claim
                    || has_conf_claim
                    || threat.empty
                    || threat.invalid
                    || is_generic_claim
                    || (goal == AttackGoal::KeyRecovery && has_auth_claim)
            }
        }
        Some(AccessModel::KnownPlaintext) | Some(AccessModel::CiphertextOnly) => {
            has_conf_claim
                || claim.ow_cpa
                || is_generic_claim
                || (goal == AttackGoal::KeyRecovery && has_auth_claim)
        }
        Some(AccessModel::ActiveProtocol) => {
            (has_auth_claim || is_generic_claim || claim.realizes) && !passive_only_threat
        }
        Some(AccessModel::PassiveTranscript) => {
            has_conf_claim || claim.ow_cpa || has_auth_claim || is_generic_claim || claim.realizes
        }
        Some(AccessModel::StaticAudit) | None => false,
    }
}

/// Strict epistemic horizon receipt ensuring bounded falsification never claims "Secure".
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct EpistemicHorizonReceipt {
    pub verdict_label: String,
    pub searched_attacks: Vec<String>,
    pub horizon_bounds: String,
    pub unmodeled_classes: Vec<String>,
}

impl EpistemicHorizonReceipt {
    pub fn for_l1(
        has_witness: bool,
        proto_count: usize,
        theorem_count: usize,
        cipher_count: usize,
    ) -> Self {
        Self::for_l1_with_status(
            has_witness,
            false,
            false,
            proto_count,
            theorem_count,
            cipher_count,
        )
    }

    pub fn for_l1_with_status(
        has_verified_witness: bool,
        has_suspected_finding: bool,
        has_inconclusive: bool,
        proto_count: usize,
        theorem_count: usize,
        cipher_count: usize,
    ) -> Self {
        let verdict_label = if has_verified_witness {
            ATTACK_FOUND_VERDICT_LABEL.to_string()
        } else if has_inconclusive {
            INCONCLUSIVE_VERDICT_LABEL.to_string()
        } else if has_suspected_finding {
            SUSPECTED_FINDING_VERDICT_LABEL.to_string()
        } else {
            NO_ATTACK_VERDICT_LABEL.to_string()
        };

        Self {
            verdict_label,
            searched_attacks: vec![
                "BRK-19 Caesar / monoalphabetic shift key recovery (proofoven-eval)".to_string(),
                "BRK-20 Repeating-key polyalphabetic / Vigenere 1-query CPA key recovery (proofoven-eval)".to_string(),
                "BRK-21 1-round / 2-round Feistel CPA distinguisher (proofoven-eval)".to_string(),
                "BRK-21-CCA 3-round Feistel Luby-Rackoff CCA distinguisher (proofoven-eval)".to_string(),
                "BRK-ECB Repeated-block 1-query CPA ECB distinguisher (proofoven-eval)".to_string(),
                "BRK-25 Two-time pad / additive-mask reuse executed distinguisher (proofoven-eval)".to_string(),
                "PROTO-REPLAY Multi-round missing replay guard (static AST heuristic)".to_string(),
                "PROTO-MISSING-ZKP Missing dominating zkpVfy check (static AST heuristic)".to_string(),
                "PROTO-FROZEN-HEART Weak Fiat-Shamir transcript binding (static AST heuristic)".to_string(),
                "NONCE-REUSE Duplicate pinned coins / loop-invariant nonce (static AST heuristic)".to_string(),
                "RED-FINITE-TVD Exact-rational finite-domain reduction falsifier".to_string(),
            ],
            horizon_bounds: format!(
                "L1 bounded falsifier: {proto_count} protocol(s) (k <= 2 replay rounds), \
                 {theorem_count} theorem/lemma(s) (finite-domain exact rational TVD), \
                 {cipher_count} cipher/fn target(s) (evaluator-backed classical keys <= 26, Vigenere CPA period=5, Feistel 1r-3r CPA/CCA, 32B ECB)"
            ),
            unmodeled_classes: vec![
                "Unbounded concurrent session interleavings (e.g., ROS / Wagner k-sum)".to_string(),
                "Deep differential/linear/boomerang trails on >= 4-round ciphers (L2/SAT/MILP)"
                    .to_string(),
                "Lattice, number-theoretic & algebraic-geometry attacks (HNP, Coppersmith, Groebner)"
                    .to_string(),
                "Nonlinear invariants and weak-key subspace trails".to_string(),
                "Under-constrained ZK R1CS/PLONKish witness collisions (cvc5 QF_FF)".to_string(),
                "Quantum QROM/O2H attacks and physical side-channel / fault injection".to_string(),
            ],
        }
    }
}

/// Complete output of the L1 falsifier and cryptanalysis engine.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AnalysisReport {
    pub verdict: OvenVerdict,
    pub witnesses: Vec<AttackWitness>,
    pub diagnostics: Vec<DiagnosticEnvelope>,
    pub horizon: EpistemicHorizonReceipt,
}

/// Build a standardized `DiagnosticEnvelope` tied to a verified `AttackWitness`.
pub fn make_witness_diagnostic(
    code: &str,
    verdict: OvenVerdict,
    span: Span,
    message: String,
    cause: BurnCause,
    attack_id: &str,
    repairs: &[String],
) -> DiagnosticEnvelope {
    let mut diag = DiagnosticEnvelope::error(code, verdict, span, message).with_cause(cause);
    diag.witness_artifact = Some(attack_id.to_string());
    for tip in repairs {
        diag = diag.with_repair(tip.clone());
    }
    diag
}
