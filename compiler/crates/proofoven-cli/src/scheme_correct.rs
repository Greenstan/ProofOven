//! Phase 11 Step 7 (Wave 7) — L3 scheme correctness gate and correctness-certificate
//! verification for hand-written `encrypt`/`decrypt` pairs.
//!
//! The heavy lifting (`.oven -> CoreV3Correct` lowering, synthesis and live Lean
//! certification) lives in `proofoven-lean-bridge::correct_v3`; this module only
//! wires it into `oven bake` (fail-closed with `E_L3_ADMIT_FORBIDDEN` at L3) and
//! `oven verify-cert` (for emitted `kind: "correctness"` certificates).

use crate::common::{emit_io_error, find_lean_root};
use crate::render::{render_card, RenderConfig};
use proofoven_certcheck::core_v3_correct::{
    check_correct_cert_v3_json, ProofCertificateV3Correct, CORE_V3_CORRECT_KIND,
};
use proofoven_certcheck::MAX_JSON_BYTES;
use proofoven_ir::schemes::{canonical_method_role, SchemeKind};
use proofoven_ir::{lower_and_check, DiagnosticEnvelope, OvenVerdict, Severity, TypedIr};
use proofoven_prover::{prove_ir, ProverConfig};
use proofoven_syntax::Level;
use proofoven_lean_bridge::{
    certify_correct_v3_with_lean, synthesize_correct_v3_for_scheme, CorrectV3Outcome,
    LeanCorrectV3Result,
};
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;
use std::time::Instant;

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

fn scheme_has_encrypt_decrypt_pair(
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

fn concrete_scheme_kind(s: &proofoven_ir::schemes::SchemeInfo) -> Option<SchemeKind> {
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

// ============================================================================
// `oven verify-cert` support for emitted `ProofCertificateV3Correct` payloads
// ============================================================================

fn find_duplicate_json_key(raw: &str) -> Option<String> {
    let bytes = raw.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;

    fn skip_ws(bytes: &[u8], i: &mut usize) {
        while *i < bytes.len() && matches!(bytes[*i], b' ' | b'\t' | b'\r' | b'\n') {
            *i += 1;
        }
    }
    fn read_string(bytes: &[u8], i: &mut usize) -> Option<String> {
        if *i >= bytes.len() || bytes[*i] != b'"' {
            return None;
        }
        let start = *i;
        *i += 1;
        while *i < bytes.len() {
            match bytes[*i] {
                b'\\' => *i += 2,
                b'"' => {
                    *i += 1;
                    return serde_json::from_slice::<String>(&bytes[start..*i]).ok();
                }
                _ => *i += 1,
            }
        }
        None
    }
    enum Container {
        Obj(BTreeSet<String>, bool),
        Arr,
    }
    let mut stack: Vec<Container> = Vec::new();
    while i < len {
        skip_ws(bytes, &mut i);
        if i >= len {
            break;
        }
        match bytes[i] {
            b'{' => {
                i += 1;
                stack.push(Container::Obj(BTreeSet::new(), true));
            }
            b'[' => {
                i += 1;
                stack.push(Container::Arr);
            }
            b'}' | b']' => {
                i += 1;
                stack.pop();
            }
            b',' => {
                i += 1;
                if let Some(Container::Obj(_, expect_key)) = stack.last_mut() {
                    *expect_key = true;
                }
            }
            b':' => {
                i += 1;
                if let Some(Container::Obj(_, expect_key)) = stack.last_mut() {
                    *expect_key = false;
                }
            }
            b'"' => {
                let s = read_string(bytes, &mut i)?;
                if let Some(Container::Obj(keys, expect_key)) = stack.last_mut()
                    && *expect_key
                {
                    if !keys.insert(s.clone()) {
                        return Some(s);
                    }
                    *expect_key = false;
                }
            }
            _ => i += 1,
        }
    }
    None
}

pub(crate) fn detect_correctness_cert(raw: &str) -> Option<bool> {
    let val: serde_json::Value = serde_json::from_str(raw).ok()?;
    let is_correct = |v: &serde_json::Value| {
        v.get("schema_version").and_then(|x| x.as_u64()) == Some(3)
            && v.get("kind").and_then(|x| x.as_str()) == Some(CORE_V3_CORRECT_KIND)
    };
    match &val {
        serde_json::Value::Object(_) if is_correct(&val) => Some(false),
        serde_json::Value::Array(items) if !items.is_empty() && is_correct(&items[0]) => Some(true),
        _ => None,
    }
}

fn reject_correct_cert(
    cert_path: &Path,
    err: &str,
    as_json: bool,
    cfg: &RenderConfig,
) -> i32 {
    if cfg.is_sarif() {
        let code = if err.starts_with("duplicate JSON object key") {
            "E_CERT_DUPLICATE_JSON_KEY"
        } else if is_correct_parse_or_prescan_error(err) {
            "E_CERT_MALFORMED_JSON"
        } else {
            "E_CERT_REJECTED"
        };
        crate::bake::emit_verify_cert_sarif(cert_path, code, err, false, cfg);
    } else if as_json {
        let payload = serde_json::json!({
            "ok": false,
            "accepted": false,
            "schema_version": 3,
            "kind": CORE_V3_CORRECT_KIND,
            "error": err,
        });
        println!("{}", serde_json::to_string_pretty(&payload).unwrap_or_default());
    } else {
        let sections = vec![vec![
            format!("File     {}", cfg.bold(&cert_path.display().to_string())),
            "Schema   ProofCertificateV3Correct (schema_version = 3, kind = correctness)".to_string(),
            format!("Verdict  {}", cfg.crimson("✗ REJECTED")),
            format!("Reason   {err}"),
        ]];
        print!(
            "{}",
            render_card(
                "ProofOven Verify-Cert (ProofCertificateV3Correct)",
                "✗ REJECTED",
                &sections,
                cfg,
                Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
            )
        );
    }
    3
}

fn verify_correct_source_binding(
    certs: &[ProofCertificateV3Correct],
    src_path: &Path,
) -> Result<Vec<String>, String> {
    let src_text = fs::read_to_string(src_path)
        .map_err(|e| format!("failed to read `--source` file: {e}"))?;
    let ast = proofoven_syntax::parse(&src_text).map_err(|errs| {
        let joined = errs
            .iter()
            .map(|e| e.message.clone())
            .collect::<Vec<_>>()
            .join("; ");
        format!("failed to parse `--source` file: {joined}")
    })?;
    let compiled = lower_and_check(ast);
    let ir = &compiled.ir;
    let mut mismatches = Vec::new();
    // Kimi:RT-2-5: Run unified source-bake gates (Stage-1 static errors, scheme round-trip
    // auto-correctness, inline `test`/`property` execution) so Tier D `--source` rejects
    // mutated sources that `bake` burns (`rc=5`) or rejects (`rc=1`).
    for (code, message) in crate::bake::check_source_bake_gates(
        &compiled.ir.ast,
        ir,
        &compiled.diagnostics,
        src_path,
        0,
        None,
    ) {
        mismatches.push(format!(
            "source `{}` failed bake gate [{code}]: {message}",
            src_path.display()
        ));
    }
    // RT4-W1-05: Tier D correctness certificates are L3 certificates; reject L0/L1/L2 sources.
    if ir.level != Level::L3 {
        mismatches.push(format!(
            "source `{}` has rigor level {:?}, but ProofCertificateV3Correct requires `level L3`",
            src_path.display(),
            ir.level
        ));
    }
    // W1-P2-29 + RT3-W1-03: Enforce strict L3 prover checks on `--source` for Tier D L3
    // correctness certificates so non-terminating / L3-forbidden code cannot slip past.
    let prover_report = prove_ir(
        ir,
        &ProverConfig {
            strict_l3: true,
            ..ProverConfig::default()
        },
    );
    for d in prover_report
        .diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
    {
        mismatches.push(format!(
            "source `{}` failed prover check [{}]: {}",
            src_path.display(),
            d.code,
            d.message
        ));
    }
    for thm in &prover_report.theorems {
        if thm.admit_count > 0 {
            mismatches.push(format!(
                "source `{}` theorem `{}` contains {} open admit(s)",
                src_path.display(),
                thm.theorem_name,
                thm.admit_count
            ));
        }
    }
    // Opus R2-9: A correctness-only `ProofCertificateV3Correct` bundle does NOT certify security
    // `theorem`/`lemma` claims in `--source`. Reject whenever `--source` declares any theorems!
    if !ir.theorem_items.is_empty() {
        let names: Vec<&str> = ir.theorem_items.iter().map(|t| t.name.as_str()).collect();
        mismatches.push(format!(
            "source `{}` declares security theorem(s) [{}] which are not covered by correctness-only ProofCertificateV3Correct",
            src_path.display(),
            names.join(", ")
        ));
    }
    // W1-P2-29: Require all concrete encrypt/decrypt schemes in `--source` to be covered.
    for scheme in &ir.schemes {
        let Some(kind) = concrete_scheme_kind(scheme) else {
            continue;
        };
        if !scheme_has_encrypt_decrypt_pair(scheme, kind) {
            continue;
        }
        if !certs.iter().any(|c| c.scheme_name == scheme.qualified_name) {
            mismatches.push(format!(
                "source `{}` declares scheme `{}` which is not covered by correctness certificate(s)",
                src_path.display(),
                scheme.qualified_name
            ));
        }
    }
    for (idx, cert) in certs.iter().enumerate() {
        let Some(scheme) = ir.schemes.iter().find(|s| s.qualified_name == cert.scheme_name) else {
            mismatches.push(format!(
                "cert[{idx}]: scheme `{}` not found in source `{}`",
                cert.scheme_name,
                src_path.display()
            ));
            continue;
        };
        match synthesize_correct_v3_for_scheme(ir, scheme) {
            Ok(outcome) => {
                let Some(rc) = outcome.certificate else {
                    mismatches.push(format!(
                        "cert[{idx}] (`{}`): source could not be lowered to a correctness certificate ({})",
                        cert.theorem_name,
                        outcome.failure_reason.unwrap_or_default()
                    ));
                    continue;
                };
                if rc.theorem_name != cert.theorem_name
                    || rc.scheme_name != cert.scheme_name
                    || rc.core_blake3 != cert.core_blake3
                    || rc.proof.kind_label() != cert.proof.kind_label()
                {
                    mismatches.push(format!(
                        "cert[{idx}] (`{}`): core_blake3/name/proof mismatch against recompiled source (cert={} {}, recompiled={} {})",
                        cert.theorem_name,
                        cert.core_blake3,
                        cert.proof.kind_label(),
                        rc.core_blake3,
                        rc.proof.kind_label()
                    ));
                }
            }
            Err(e) => mismatches.push(format!(
                "cert[{idx}] (`{}`): source scheme lowering failed: {e}",
                cert.theorem_name
            )),
        }
    }
    Ok(mismatches)
}

struct ParsedCorrectCertEntry {
    cert: ProofCertificateV3Correct,
    rust_ok: bool,
    rust_error: Option<String>,
}

fn is_correct_parse_or_prescan_error(err: &str) -> bool {
    err.starts_with("strict JSON prescan rejected payload:") || err.starts_with("malformed ")
}

fn parse_correct_cert_with_rust_result(raw: &str) -> Result<ParsedCorrectCertEntry, String> {
    let res = check_correct_cert_v3_json(raw);
    if !res.accepted
        && res
            .error
            .as_deref()
            .is_some_and(is_correct_parse_or_prescan_error)
    {
        return Err(res
            .error
            .unwrap_or_else(|| "ProofCertificateV3Correct rejected".to_string()));
    }
    let cert: ProofCertificateV3Correct = serde_json::from_str(raw)
        .map_err(|e| format!("malformed certificate JSON: {e}"))?;
    Ok(ParsedCorrectCertEntry {
        cert,
        rust_ok: res.accepted,
        rust_error: res.error,
    })
}

pub(crate) fn parse_correct_cert_for_mixed(
    raw: &str,
) -> Result<(ProofCertificateV3Correct, bool, Option<String>), String> {
    let entry = parse_correct_cert_with_rust_result(raw)?;
    Ok((entry.cert, entry.rust_ok, entry.rust_error))
}

pub(crate) fn check_correct_certs_source_binding_for_mixed(
    certs: &[ProofCertificateV3Correct],
    ir: &TypedIr,
    src_path: &Path,
) -> Vec<String> {
    let mut mismatches = Vec::new();
    for (idx, cert) in certs.iter().enumerate() {
        let Some(scheme) = ir.schemes.iter().find(|s| s.qualified_name == cert.scheme_name) else {
            mismatches.push(format!(
                "correctness cert[{idx}]: scheme `{}` not found in source `{}`",
                cert.scheme_name,
                src_path.display()
            ));
            continue;
        };
        match synthesize_correct_v3_for_scheme(ir, scheme) {
            Ok(outcome) => {
                let Some(rc) = outcome.certificate else {
                    mismatches.push(format!(
                        "correctness cert[{idx}] (`{}`): source could not be lowered to a correctness certificate ({})",
                        cert.theorem_name,
                        outcome.failure_reason.unwrap_or_default()
                    ));
                    continue;
                };
                if rc.theorem_name != cert.theorem_name
                    || rc.scheme_name != cert.scheme_name
                    || rc.core_blake3 != cert.core_blake3
                    || rc.proof.kind_label() != cert.proof.kind_label()
                {
                    mismatches.push(format!(
                        "correctness cert[{idx}] (`{}`): core_blake3/name/proof mismatch against recompiled source (cert={} {}, recompiled={} {})",
                        cert.theorem_name,
                        cert.core_blake3,
                        cert.proof.kind_label(),
                        rc.core_blake3,
                        rc.proof.kind_label()
                    ));
                }
            }
            Err(e) => mismatches.push(format!(
                "correctness cert[{idx}] (`{}`): source scheme lowering failed: {e}",
                cert.theorem_name
            )),
        }
    }
    mismatches
}

pub(crate) fn cmd_verify_correct_cert(
    cert_path: &Path,
    raw: &str,
    is_array: bool,
    source_path: Option<&Path>,
    lean_root_override: Option<&Path>,
    use_lean_or_both: bool,
    both_flag: bool,
    as_json: bool,
    cfg: &RenderConfig,
) -> i32 {
    let t0 = Instant::now();
    if raw.len() > MAX_JSON_BYTES {
        return reject_correct_cert(
            cert_path,
            &format!(
                "strict JSON prescan rejected payload: size {} exceeds MAX_JSON_BYTES ({MAX_JSON_BYTES})",
                raw.len()
            ),
            as_json,
            cfg,
        );
    }
    if let Some(dup) = find_duplicate_json_key(raw) {
        return reject_correct_cert(
            cert_path,
            &format!("duplicate JSON object key `{dup}`"),
            as_json,
            cfg,
        );
    }

    let entries: Vec<ParsedCorrectCertEntry> = if !is_array {
        match parse_correct_cert_with_rust_result(raw) {
            Ok(entry) => vec![entry],
            Err(e) => return reject_correct_cert(cert_path, &e, as_json, cfg),
        }
    } else {
        let items = match serde_json::from_str::<Vec<serde_json::Value>>(raw) {
            Ok(l) if !l.is_empty() => l,
            Ok(_) => return reject_correct_cert(cert_path, "empty correctness certificate array", as_json, cfg),
            Err(e) => return reject_correct_cert(cert_path, &format!("malformed certificate JSON: {e}"), as_json, cfg),
        };
        let mut parsed = Vec::with_capacity(items.len());
        for (idx, item) in items.iter().enumerate() {
            let item_raw = serde_json::to_string(item).unwrap_or_default();
            match parse_correct_cert_with_rust_result(&item_raw) {
                Ok(entry) => parsed.push(entry),
                Err(e) => {
                    return reject_correct_cert(
                        cert_path,
                        &format!("cert[{idx}]: {e}"),
                        as_json,
                        cfg,
                    )
                }
            }
        }
        parsed
    };
    let rust_elapsed_us = t0.elapsed().as_micros() as u64;

    // In pure-Rust mode, reject immediately on Rust rejection.
    // Under `--lean` / `--both` (`use_lean_or_both`), execute Lean independently so
    // bidirectional parity (`E_CERTCHECK_LEAN_DIVERGENCE`) is enforced (Opus:RT-4-7).
    if !use_lean_or_both {
        for (idx, entry) in entries.iter().enumerate() {
            if !entry.rust_ok {
                let raw_err = entry
                    .rust_error
                    .as_deref()
                    .unwrap_or("ProofCertificateV3Correct rejected");
                let msg = if is_array {
                    format!("cert[{idx}]: {raw_err}")
                } else {
                    raw_err.to_string()
                };
                return reject_correct_cert(cert_path, &msg, as_json, cfg);
            }
        }
    }

    let certs: Vec<ProofCertificateV3Correct> = entries.iter().map(|e| e.cert.clone()).collect();

    if let Some(src_path) = source_path {
        match verify_correct_source_binding(&certs, src_path) {
            Ok(mismatches) if mismatches.is_empty() => {}
            Ok(mismatches) => {
                let first = &certs[0];
                if cfg.is_sarif() {
                    crate::bake::emit_verify_cert_sarif(
                        cert_path,
                        crate::bake::E_CERT_SOURCE_MISMATCH,
                        &mismatches.join("; "),
                        false,
                        cfg,
                    );
                } else if as_json {
                    let payload = serde_json::json!({
                        "ok": false,
                        "accepted": false,
                        "schema_version": 3,
                        "kind": CORE_V3_CORRECT_KIND,
                        "both": both_flag,
                        "source_bound": true,
                        "source_matched": false,
                        "source_path": src_path.display().to_string(),
                        "core_blake3": first.core_blake3,
                        "diagnostic_code": crate::bake::E_CERT_SOURCE_MISMATCH,
                        "source_mismatch_reasons": mismatches,
                    });
                    println!("{}", serde_json::to_string_pretty(&payload).unwrap_or_default());
                } else {
                    let mut lines = vec![
                        format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                        "Schema   ProofCertificateV3Correct (schema_version = 3, kind = correctness)".to_string(),
                        format!("Source   {}", cfg.bold(&src_path.display().to_string())),
                        format!("Verdict  {}", cfg.crimson(&format!("✗ REJECTED ({})", crate::bake::E_CERT_SOURCE_MISMATCH))),
                    ];
                    for m in &mismatches {
                        lines.push(format!("  mismatch: {m}"));
                    }
                    print!(
                        "{}",
                        render_card(
                            "ProofOven Verify-Cert (Correctness) — Source Binding Rejected",
                            crate::bake::E_CERT_SOURCE_MISMATCH,
                            &[lines],
                            cfg,
                            Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
                        )
                    );
                }
                return 3;
            }
            Err(err) => {
                if cfg.is_sarif() {
                    crate::bake::emit_verify_cert_sarif(
                        cert_path,
                        crate::bake::E_CERT_SOURCE_MISMATCH,
                        &err,
                        false,
                        cfg,
                    );
                } else if as_json {
                    let payload = serde_json::json!({
                        "ok": false,
                        "accepted": false,
                        "schema_version": 3,
                        "kind": CORE_V3_CORRECT_KIND,
                        "both": both_flag,
                        "source_bound": true,
                        "source_matched": false,
                        "source_path": src_path.display().to_string(),
                        "diagnostic_code": crate::bake::E_CERT_SOURCE_MISMATCH,
                        "source_mismatch_reasons": vec![err],
                    });
                    println!("{}", serde_json::to_string_pretty(&payload).unwrap_or_default());
                } else {
                    emit_io_error(&src_path.display().to_string(), &err, cfg);
                }
                return 3;
            }
        }
    }

    let rust_results: Vec<serde_json::Value> = entries
        .iter()
        .map(|e| {
            let mut obj = serde_json::json!({
                "accepted": e.rust_ok,
                "kind": e.cert.proof.kind_label(),
                "theorem_name": e.cert.theorem_name,
                "core_blake3": e.cert.core_blake3,
            });
            if let Some(ref err) = e.rust_error {
                obj["error"] = serde_json::json!(err);
            }
            obj
        })
        .collect();
    let first_core = certs[0].core_blake3.clone();
    let first_kind = certs[0].proof.kind_label();

    if use_lean_or_both {
        let root = match find_lean_root(lean_root_override) {
            Some(r) => r,
            None => {
                let msg = "E_LEAN_ROOT_INVALID: `--lean` / `--both` requires a Lean 4 workspace (`lean/` or `--lean-root <dir>`)";
                if cfg.is_sarif() {
                    crate::bake::emit_verify_cert_sarif(
                        cert_path,
                        "E_LEAN_ROOT_INVALID",
                        msg,
                        false,
                        cfg,
                    );
                } else {
                    emit_io_error("verify-cert", msg, cfg);
                }
                return 3;
            }
        };
        let mut lean_results = Vec::with_capacity(certs.len());
        for cert in &certs {
            lean_results.push(certify_correct_v3_with_lean(cert, Some(&root)));
        }
        let rust_ok = entries.iter().all(|e| e.rust_ok);
        let lean_ok = lean_results
            .iter()
            .all(|r| r.accepted && r.forbidden_axioms.is_empty());
        let agreed = entries.iter().zip(lean_results.iter()).all(|(e, lr)| {
            let l_ok = lr.accepted && lr.forbidden_axioms.is_empty();
            e.rust_ok == l_ok
        });
        let accepted = rust_ok && lean_ok;
        let total_lean_ms: u128 = lean_results.iter().map(|r| r.elapsed_ms).sum();
        let all_axioms: Vec<String> = lean_results
            .iter()
            .flat_map(|r| r.axioms.iter().cloned())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let forbidden_axioms: Vec<String> = lean_results
            .iter()
            .flat_map(|r| r.forbidden_axioms.iter().cloned())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let exit_code = if !agreed {
            4
        } else if accepted {
            0
        } else {
            3
        };
        if cfg.is_sarif() {
            let code = if !agreed {
                proofoven_lean_bridge::E_CERTCHECK_LEAN_DIVERGENCE
            } else if !forbidden_axioms.is_empty() {
                "E_LEAN_AXIOM_AUDIT_FAIL"
            } else {
                "E_CERT_REJECTED"
            };
            let msg = if !agreed {
                format!(
                    "{}: ProofCertificateV3Correct Rust/Lean disagreement",
                    proofoven_lean_bridge::E_CERTCHECK_LEAN_DIVERGENCE
                )
            } else {
                entries
                    .iter()
                    .filter_map(|e| e.rust_error.clone())
                    .chain(lean_results.iter().filter_map(|r| r.error.clone()))
                    .collect::<Vec<_>>()
                    .join("; ")
            };
            crate::bake::emit_verify_cert_sarif(cert_path, code, &msg, accepted && agreed, cfg);
        } else if as_json {
            let lean_json: Vec<serde_json::Value> = lean_results
                .iter()
                .map(|r| {
                    serde_json::json!({
                        "accepted": r.accepted,
                        "elapsed_ms": r.elapsed_ms,
                        "axioms": r.axioms,
                        "forbidden_axioms": r.forbidden_axioms,
                        "error": r.error,
                    })
                })
                .collect();
            let first_err = if !agreed {
                Some(format!(
                    "{}: ProofCertificateV3Correct Rust/Lean disagreement",
                    proofoven_lean_bridge::E_CERTCHECK_LEAN_DIVERGENCE
                ))
            } else {
                entries
                    .iter()
                    .filter_map(|e| e.rust_error.clone())
                    .chain(lean_results.iter().filter_map(|r| r.error.clone()))
                    .next()
            };
            let payload = serde_json::json!({
                "ok": accepted && agreed,
                "accepted": accepted && agreed,
                "error": first_err,
                "schema_version": 3,
                "kind": CORE_V3_CORRECT_KIND,
                "both": both_flag,
                "source_bound": source_path.is_some(),
                "source_matched": source_path.is_some(),
                "source_path": source_path.map(|p| p.display().to_string()),
                "core_blake3": first_core,
                "cert_blake3": first_core,
                "rust_ok": rust_ok,
                "lean_ok": lean_ok,
                "agreed": agreed,
                "parity_status": if agreed { "PARITY_OK" } else { proofoven_lean_bridge::E_CERTCHECK_LEAN_DIVERGENCE },
                "diagnostic_code": if !agreed { Some(proofoven_lean_bridge::E_CERTCHECK_LEAN_DIVERGENCE) } else { None },
                "axioms": all_axioms,
                "forbidden_axioms": forbidden_axioms,
                "rust_elapsed_us": rust_elapsed_us,
                "lean_elapsed_ms": total_lean_ms,
                "results": rust_results,
                "lean_results": lean_json,
            });
            println!("{}", serde_json::to_string_pretty(&payload).unwrap_or_default());
        } else {
            let verdict_label = if !agreed {
                cfg.crimson(proofoven_lean_bridge::E_CERTCHECK_LEAN_DIVERGENCE)
            } else if accepted {
                cfg.emerald("✓ ACCEPTED (ProofCertificateV3Correct · Dual-Certified: Rust + Lean 4)")
            } else {
                cfg.crimson("✗ REJECTED (ProofCertificateV3Correct)")
            };
            let mut lines = vec![
                format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                "Schema   ProofCertificateV3Correct (schema_version = 3, kind = correctness, ProofOven.Kernel.CoreV3Correct)".to_string(),
                format!("Digest   {}", cfg.cyan(&first_core)),
                format!("Verdict  {verdict_label}"),
                format!("Axioms   [{}] (forbidden: {})", all_axioms.join(", "), forbidden_axioms.len()),
                format!("Latency  proofoven-certcheck: {rust_elapsed_us} µs  ·  live Lean 4: {total_lean_ms} ms"),
            ];
            if let Some(sp) = source_path {
                lines.push(format!("Source   {} (✓ recompiled correctness digest matched)", cfg.bold(&sp.display().to_string())));
            } else {
                lines.push("Source   (unbound — pass --source <file.oven> to bind claims to source)".to_string());
            }
            for (idx, (e, lr)) in entries.iter().zip(lean_results.iter()).enumerate() {
                let l_ok = lr.accepted && lr.forbidden_axioms.is_empty();
                lines.push(format!(
                    "  cert[{idx}] rust_ok={} lean_ok={} agreed={}",
                    e.rust_ok,
                    l_ok,
                    e.rust_ok == l_ok
                ));
                if let Some(ref err) = e.rust_error {
                    lines.push(format!("  cert[{idx}] Rust error: {err}"));
                }
                if let Some(ref err) = lr.error {
                    lines.push(format!("  cert[{idx}] Lean error: {err}"));
                }
            }
            let badge = if !agreed {
                proofoven_lean_bridge::E_CERTCHECK_LEAN_DIVERGENCE
            } else if accepted {
                "✓ ACCEPTED"
            } else {
                "✗ REJECTED"
            };
            print!(
                "{}",
                render_card(
                    "ProofOven Verify-Cert V3Correct",
                    badge,
                    &[lines],
                    cfg,
                    Some(if accepted && agreed { (52, 211, 153) } else { cfg.verdict_border_rgb(OvenVerdict::Burnt) }),
                )
            );
        }
        return exit_code;
    }

    if cfg.is_sarif() {
        crate::bake::emit_verify_cert_sarif(cert_path, "", "", true, cfg);
    } else if as_json {
        let payload = serde_json::json!({
            "ok": true,
            "accepted": true,
            "schema_version": 3,
            "kind": CORE_V3_CORRECT_KIND,
            "both": false,
            "source_bound": source_path.is_some(),
            "source_matched": source_path.is_some(),
            "source_path": source_path.map(|p| p.display().to_string()),
            "core_blake3": first_core,
            "cert_blake3": first_core,
            "rust_elapsed_us": rust_elapsed_us,
            "results": rust_results,
        });
        println!("{}", serde_json::to_string_pretty(&payload).unwrap_or_default());
    } else {
        let mut lines = vec![
            format!("File     {}", cfg.bold(&cert_path.display().to_string())),
            format!("Schema   ProofCertificateV3Correct (schema_version = 3, kind = correctness, proof = {first_kind})"),
            format!("Digest   {}", cfg.cyan(&first_core)),
            format!(
                "Verdict  {} ({rust_elapsed_us} µs, {} cert(s))",
                cfg.emerald("✓ ACCEPTED (ProofCertificateV3Correct · Rust-Checked)"),
                certs.len()
            ),
        ];
        if let Some(sp) = source_path {
            lines.push(format!("Source   {} (✓ recompiled correctness digest matched)", cfg.bold(&sp.display().to_string())));
        } else {
            lines.push("Source   (unbound — pass --source <file.oven> to bind claims to source)".to_string());
        }
        print!(
            "{}",
            render_card(
                "ProofOven Verify-Cert V3Correct (Rust-Checked)",
                "✓ ACCEPTED",
                &[lines],
                cfg,
                Some((52, 211, 153)),
            )
        );
    }
    0
}
