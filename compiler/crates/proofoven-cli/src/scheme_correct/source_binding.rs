use super::gate::{concrete_scheme_kind, scheme_has_encrypt_decrypt_pair};
use crate::render::{render_card, RenderConfig};
use proofoven_certcheck::core_v3_correct::{
    check_correct_cert_v3_json, ProofCertificateV3Correct, CORE_V3_CORRECT_KIND,
};
use proofoven_ir::{lower_and_check, OvenVerdict, Severity, TypedIr};
use proofoven_lean_bridge::synthesize_correct_v3_for_scheme;
use proofoven_prover::{prove_ir, ProverConfig};
use proofoven_syntax::Level;
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

pub(super) fn find_duplicate_json_key(raw: &str) -> Option<String> {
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

pub(super) fn reject_correct_cert(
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

pub(super) fn verify_correct_source_binding(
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

pub(super) struct ParsedCorrectCertEntry {
    pub(super) cert: ProofCertificateV3Correct,
    pub(super) rust_ok: bool,
    pub(super) rust_error: Option<String>,
}

fn is_correct_parse_or_prescan_error(err: &str) -> bool {
    err.starts_with("strict JSON prescan rejected payload:") || err.starts_with("malformed ")
}

pub(super) fn parse_correct_cert_with_rust_result(
    raw: &str,
) -> Result<ParsedCorrectCertEntry, String> {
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
