use crate::common::find_lean_root;
use proofoven_certcheck::core_v3_correct::ProofCertificateV3Correct;
use proofoven_ir::schemes::{canonical_method_role, SchemeKind};
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict, Severity, TypedIr};
use proofoven_lean_bridge::{
    certify_correct_v3_with_lean, synthesize_correct_v3_for_scheme, CorrectV3Outcome,
    LeanCorrectV3Result,
};
use proofoven_syntax::Level;
use std::fs;
use std::path::Path;

#[derive(Debug, Clone)]
pub(crate) struct SchemeCorrectEntry {
    pub scheme_name: String,
    pub theorem_name: String,
    pub accepted: bool,
    pub proof_kind: Option<String>,
    pub core_blake3: Option<String>,
    pub failure_reason: Option<String>,
    pub proved_statement: Option<String>,
    pub certificate: Option<ProofCertificateV3Correct>,
    pub lean: Option<LeanCorrectV3Result>,
    pub deferred: bool,
}

impl SchemeCorrectEntry {
    fn to_json(&self) -> serde_json::Value {
        let mut obj = serde_json::json!({
            "scheme": self.scheme_name,
            "theorem": self.theorem_name,
            "accepted": self.accepted,
            "proof_kind": self.proof_kind,
            "core_blake3": self.core_blake3,
            "proved_statement": self.proved_statement,
            "failure_reason": self.failure_reason,
            "deferred": self.deferred,
        });
        if let Some(ref l) = self.lean {
            obj["lean"] = serde_json::json!({
                "accepted": l.accepted,
                "elapsed_ms": l.elapsed_ms,
                "axioms": l.axioms,
                "forbidden_axioms": l.forbidden_axioms,
                "error": l.error,
            });
        }
        obj
    }
}

#[derive(Debug, Clone, Default)]
pub(crate) struct L3SchemeCorrectness {
    pub entries: Vec<SchemeCorrectEntry>,
    pub diagnostics: Vec<DiagnosticEnvelope>,
}

impl L3SchemeCorrectness {
    pub fn accepted(&self) -> bool {
        self.diagnostics
            .iter()
            .all(|d| d.severity != Severity::Error)
            && self.entries.iter().all(|e| e.accepted || e.deferred)
    }

    pub fn certificates(&self) -> Vec<&ProofCertificateV3Correct> {
        self.entries
            .iter()
            .filter(|e| e.accepted)
            .filter_map(|e| e.certificate.as_ref())
            .collect()
    }

    pub fn to_json(&self) -> serde_json::Value {
        serde_json::Value::Array(self.entries.iter().map(|e| e.to_json()).collect())
    }

    pub fn plain_lines(&self) -> Vec<String> {
        self.entries
            .iter()
            .map(|e| {
                format!(
                    "  {}  {}  (scheme `{}`, proof={})",
                    e.theorem_name,
                    if e.accepted { "✓ proved" } else { "✗ rejected" },
                    e.scheme_name,
                    e.proof_kind.as_deref().unwrap_or("unsupported"),
                )
            })
            .collect()
    }
}

pub(super) fn scheme_has_encrypt_decrypt_pair(
    s: &proofoven_ir::schemes::SchemeInfo,
    kind: SchemeKind,
) -> bool {
    let has_role = |role: &str| {
        s.methods.iter().any(|m| {
            m.role_key.as_deref() == Some(role)
                || canonical_method_role(&m.name) == Some(role)
        })
    };
    match kind {
        SchemeKind::Codec => has_role("encode") && has_role("decode"),
        _ => has_role("encrypt") && has_role("decrypt"),
    }
}

pub(super) fn concrete_scheme_kind(s: &proofoven_ir::schemes::SchemeInfo) -> Option<SchemeKind> {
    let kind = s
        .effective_kind
        .or_else(|| s.declared_kinds.first().copied())?;
    if matches!(kind, SchemeKind::SymEnc | SchemeKind::BlockCipher | SchemeKind::Codec) {
        Some(kind)
    } else {
        None
    }
}

/// True when the file is one of the embedded Layer-1 self-hosted stdlib modules
/// (`compiler/crates/proofoven-eval/stdlib/*.oven`). Those modules contain migrated
/// canonical scheme declarations whose full L3 correctness lowering is an explicit
/// extension point (PKE/KEM, Map-heavy modes, etc.); their security theorems are
/// certified independently, while unsupported scheme obligations are surfaced as
/// deferred warnings rather than silently accepted.
pub(crate) fn is_embedded_self_hosted_stdlib(ir: &TypedIr) -> bool {
    let src = ir.ast.source.as_str();
    proofoven_eval::stdlib::self_hosted::list_self_hosted_modules()
        .iter()
        .any(|m| m.source == src)
}

/// Enforce Phase 11 Step 7 at L3: every concrete hand-written `encrypt`/`decrypt`
/// scheme must discharge its `<Scheme>_correct` obligation via `proofoven-certcheck`
/// (and live Lean when requested). Failures are reported with the existing
/// `E_L3_ADMIT_FORBIDDEN` diagnostic (Underbaked), never a fabricated proof.
pub(crate) fn check_l3_scheme_correctness(
    ir: &TypedIr,
    want_lean: bool,
    lean_root: Option<&Path>,
) -> L3SchemeCorrectness {
    let mut out = L3SchemeCorrectness::default();
    let embedded_stdlib = is_embedded_self_hosted_stdlib(ir);
    for scheme in &ir.schemes {
        let Some(kind) = concrete_scheme_kind(scheme) else {
            continue;
        };
        // Only complete encrypt/decrypt (or encode/decode) pairs are a concrete
        // correctness obligation. Contracts for incomplete schemes are Step 2/3.
        if !scheme_has_encrypt_decrypt_pair(scheme, kind) {
            continue;
        }
        match synthesize_correct_v3_for_scheme(ir, scheme) {
            Ok(oc) => {
                let eval = outcome_entry(&oc);
                if let Some(ref cert) = oc.certificate
                    && oc.rust_accepted
                {
                    if want_lean && eval.accepted {
                        let lean = certify_correct_v3_with_lean(cert, lean_root);
                        let mut entry = eval;
                        let lean_ok = lean.accepted && lean.forbidden_axioms.is_empty();
                        if !lean_ok {
                            let detail = lean
                                .error
                                .clone()
                                .unwrap_or_else(|| "live Lean 4 rejected correctness certificate".to_string());
                            out.diagnostics.push(
                                DiagnosticEnvelope::error(
                                    "E_L3_ADMIT_FORBIDDEN",
                                    OvenVerdict::Underbaked,
                                    scheme.span,
                                    format!(
                                        "L3 scheme correctness obligation `{}` for `{}` failed live Lean 4 certification: {detail}",
                                        oc.theorem_name, oc.scheme_name
                                    ),
                                )
                                .with_repair(
                                    "Discharge the scheme round-trip correctness obligation or fix the decrypt method; L3 never admits unproved correctness.",
                                ),
                            );
                            entry.accepted = false;
                            entry.failure_reason = Some(detail);
                        }
                        entry.lean = Some(lean);
                        out.entries.push(entry);
                    } else {
                        out.entries.push(eval);
                    }
                } else {
                    let reason = oc
                        .failure_reason
                        .clone()
                        .unwrap_or_else(|| "correctness obligation not discharged".to_string());
                    let mut entry = eval;
                    entry.accepted = false;
                    out.diagnostics.push(
                        DiagnosticEnvelope::error(
                            "E_L3_ADMIT_FORBIDDEN",
                            OvenVerdict::Underbaked,
                            scheme.span,
                            format!(
                                "L3 scheme correctness obligation `{}` for `{}` is not proved: {}",
                                oc.theorem_name, oc.scheme_name, reason
                            ),
                        )
                        .with_repair(
                            "Fix the hand-written `decrypt` method so `decrypt(encrypt(m, k), k) == m` for all messages and keys, or choose a proof-supported cipher shape.",
                        ),
                    );
                    entry.failure_reason = Some(reason);
                    out.entries.push(entry);
                }
            }
            Err(err) => {
                let theorem_name = format!("{}_correct", scheme.name);
                let deferred = embedded_stdlib;
                out.entries.push(SchemeCorrectEntry {
                    scheme_name: scheme.qualified_name.clone(),
                    theorem_name: theorem_name.clone(),
                    accepted: false,
                    proof_kind: None,
                    core_blake3: None,
                    failure_reason: Some(err.clone()),
                    proved_statement: None,
                    certificate: None,
                    lean: None,
                    deferred,
                });
                if deferred {
                    out.diagnostics.push(
                        DiagnosticEnvelope::warning(
                            "W_SCHEME_ROUNDTRIP_UNTESTABLE",
                            scheme.span,
                            format!(
                                "L3 correctness certificate lowering is unsupported for embedded stdlib scheme `{}` (`{theorem_name}`): {err}. Obligation recorded as an explicit extension point (not certified); the module's security theorems are certified independently.",
                                scheme.qualified_name
                            ),
                        ),
                    );
                } else {
                    out.diagnostics.push(
                        DiagnosticEnvelope::error(
                            "E_L3_ADMIT_FORBIDDEN",
                            OvenVerdict::Underbaked,
                            scheme.span,
                            format!(
                                "L3 scheme correctness obligation `{theorem_name}` for `{}` is unsupported/unproved: {err}",
                                scheme.qualified_name
                            ),
                        )
                        .with_repair(
                            "Use a concrete hand-written `encrypt`/`decrypt` pair supported by the CoreV3Correct kernel (finite exhaustive domain or canonical XOR/OTP or modular-additive shape).",
                        ),
                    );
                }
            }
        }
    }
    out
}

/// `oven bake` L3 gate entry point: runs correctness synthesis/checking (Rust, and
/// live Lean when requested) and folds any `E_L3_ADMIT_FORBIDDEN` diagnostics into the
/// existing analysis report so all verdict/JSON paths stay consistent.
#[allow(clippy::too_many_arguments)]
pub(crate) fn l3_bake_gate(
    ir: &TypedIr,
    eff_level: Level,
    no_lean: bool,
    certify_lean: bool,
    certify_both: bool,
    strict: bool,
    analysis_diagnostics: &mut Vec<DiagnosticEnvelope>,
    analysis_verdict: &mut OvenVerdict,
) -> L3CorrectnessStore {
    if eff_level != Level::L3 {
        return L3CorrectnessStore::empty();
    }
    let want_lean = !no_lean && (certify_lean || certify_both || strict);
    let root = if want_lean { find_lean_root(None) } else { None };
    let gate = check_l3_scheme_correctness(ir, want_lean, root.as_deref());
    let store = L3CorrectnessStore::new(gate);
    for d in store.diagnostics() {
        analysis_diagnostics.push(d.clone());
        if d.severity == Severity::Error {
            *analysis_verdict = combine_verdict(*analysis_verdict, d.verdict_impact);
        }
    }
    store
}

fn combine_verdict(a: OvenVerdict, b: OvenVerdict) -> OvenVerdict {
    // Mirror `bake::combine_verdict` severity ordering without making it public.
    fn rank(v: OvenVerdict) -> u8 {
        match v {
            OvenVerdict::Baked => 0,
            OvenVerdict::Proofed => 1,
            OvenVerdict::NoClaims => 2,
            OvenVerdict::ParBaked => 3,
            OvenVerdict::BurntWeak => 4,
            OvenVerdict::Underbaked => 5,
            OvenVerdict::Burnt => 6,
            OvenVerdict::Raw => 7,
        }
    }
    if rank(b) > rank(a) { b } else { a }
}

/// `oven bake` artifact emission helper: writes a `ProofCertificateV3Correct`
/// (`--emit-cert`) and/or the emitted `<Scheme>_correct` Lean module (`--export-lean`)
/// for scheme-only L3 files that have no security-theorem certificates.
pub(crate) fn apply_correctness_artifacts(
    l3_correct: &L3CorrectnessStore,
    theorems_empty: bool,
    stem: &str,
    emit_cert: Option<&Path>,
    export_lean: Option<&Path>,
    mut emitted_lean_path: Option<String>,
    mut emitted_cert_path: Option<String>,
) -> (Option<String>, Option<String>) {
    if !(l3_correct.accepted() && !l3_correct.is_empty() && theorems_empty) {
        return (emitted_lean_path, emitted_cert_path);
    }
    let certs = l3_correct.certificates();
    if certs.is_empty() {
        return (emitted_lean_path, emitted_cert_path);
    }
    if let Some(cert_out) = emit_cert {
        if let Some(parent) = cert_out.parent()
            && !parent.as_os_str().is_empty()
        {
            let _ = fs::create_dir_all(parent);
        }
        let payload = if certs.len() == 1 {
            serde_json::to_string_pretty(certs[0])
        } else {
            serde_json::to_string_pretty(&certs)
        };
        if let Ok(json) = payload
            && fs::write(cert_out, json).is_ok()
        {
            emitted_cert_path = Some(cert_out.display().to_string());
        }
    }
    if let Some(dir) = export_lean {
        if fs::create_dir_all(dir).is_ok() {
            let mut src = String::new();
            for cert in &certs {
                src.push_str(
                    &proofoven_certcheck::core_v3_correct::emit_lean_v3_correct_module(cert),
                );
                src.push('\n');
            }
            let out_file = dir.join(format!("{stem}.v3.lean"));
            if fs::write(&out_file, src).is_ok() {
                emitted_lean_path = Some(out_file.display().to_string());
            }
        }
    }
    (emitted_lean_path, emitted_cert_path)
}

fn outcome_entry(oc: &CorrectV3Outcome) -> SchemeCorrectEntry {
    SchemeCorrectEntry {
        scheme_name: oc.scheme_name.clone(),
        theorem_name: oc.theorem_name.clone(),
        accepted: oc.rust_accepted,
        proof_kind: oc.certificate.as_ref().map(|c| c.proof.kind_label().to_string()),
        core_blake3: oc.certificate.as_ref().map(|c| c.core_blake3.clone()),
        failure_reason: oc.failure_reason.clone(),
        proved_statement: oc.proved_statement.clone(),
        certificate: oc.certificate.clone(),
        lean: None,
        deferred: false,
    }
}

#[derive(Debug, Default)]
pub(crate) struct L3CorrectnessStore {
    pub inner: L3SchemeCorrectness,
}

impl L3CorrectnessStore {
    pub fn new(inner: L3SchemeCorrectness) -> Self {
        Self { inner }
    }
    pub fn empty() -> Self {
        Self::default()
    }
    pub fn accepted(&self) -> bool {
        self.inner.accepted()
    }
    pub fn diagnostics(&self) -> &[DiagnosticEnvelope] {
        &self.inner.diagnostics
    }
    pub fn to_json(&self) -> serde_json::Value {
        self.inner.to_json()
    }
    pub fn plain_lines(&self) -> Vec<String> {
        self.inner.plain_lines()
    }
    pub fn certificates(&self) -> Vec<&ProofCertificateV3Correct> {
        self.inner.certificates()
    }

    pub fn is_empty(&self) -> bool {
        self.inner.entries.is_empty()
    }
}
