use proofoven_certcheck::{
    CheckLimits,
    ProofCertificateV1,
    ProofCertificateV2,
    RigorLevel,
    VerifiedSourceBinding,
    check_certificate_with_source_binding,
    compute_cert_blake3,
    compute_cert_v2_blake3,
};
use proofoven_ir::{Severity, lower_and_check};
use proofoven_lean_bridge::{
    V3AnyCert,
    emit_certcheck_v1_with_errors,
    emit_certcheck_v2_with_errors,
    synthesize_any_v3_for_theorem,
};
use proofoven_lean_bridge::certcheck_bridge::parse_rat_bound;
use proofoven_prover::{ProverConfig, prove_ir};
use proofoven_syntax::Level;
use std::fs;
use std::collections::BTreeSet;
use std::path::Path;
use super::bake_checks::check_source_bake_gates;
use super::certify_types::cert_covers_theorem;
use super::source_bind_common::{
    E_CERT_SOURCE_MISMATCH,
    expected_per_case_cert_slots,
    source_theorem_ast_decls,
};
use super::source_bind_hops::{check_cert_axioms_metadata, expected_v1_v2_protocol_name};
use super::verify_mixed_detect::check_mixed_v3_metadata;

pub(super) enum MixedCertPayload {
    V3(V3AnyCert),
    V3Correct(proofoven_certcheck::core_v3_correct::ProofCertificateV3Correct),
    V2(ProofCertificateV2),
    V1(ProofCertificateV1),
}

pub(super) struct MixedElem {
    pub(super) idx: usize,
    pub(super) schema_label: &'static str,
    pub(super) name: String,
    pub(super) digest: String,
    pub(super) payload: MixedCertPayload,
    pub(super) rust_ok: bool,
    pub(super) rust_error: Option<String>,
    pub(super) diag_code: Option<String>,
    pub(super) unbound_v1_reduction: bool,
    pub(super) lean_ok: Option<bool>,
    pub(super) lean_error: Option<String>,
}

pub(super) fn bind_mixed_source(
    src_path: &Path,
    elems: &mut [MixedElem],
) -> Result<(Option<String>, Vec<String>, Option<VerifiedSourceBinding>), (String, String, i32)> {
    let source_typed_ir_blake3: Option<String>;
    let mut source_mismatches: Vec<String> = Vec::new();
    let mut mixed_source_binding: Option<VerifiedSourceBinding> = None;
    let src_text = match fs::read_to_string(src_path) {
        Ok(s) => s,
        Err(e) => {
            return Err((
                E_CERT_SOURCE_MISMATCH.to_string(),
                format!("failed to read `--source` file: {e}"), 3));
        }
    };
    let ast = match proofoven_syntax::parse(&src_text) {
        Ok(a) => a,
        Err(errs) => {
            let joined = errs
                .iter()
                .map(|e| e.message.clone())
                .collect::<Vec<_>>()
                .join("; ");
            return Err((
                E_CERT_SOURCE_MISMATCH.to_string(),
                format!("failed to parse `--source` file: {joined}"), 3));
        }
    };
    let compiled = lower_and_check(ast);
    let ir = &compiled.ir;
    source_typed_ir_blake3 = Some(ir.blake3_digest.clone());
    for (code, message) in check_source_bake_gates(
        &compiled.ir.ast,
        ir,
        &compiled.diagnostics,
        src_path,
        0,
        None,
    ) {
        source_mismatches.push(format!(
            "source `{}` failed bake gate [{code}]: {message}",
            src_path.display()
        ));
    }
    let require_l3 = ir.level == Level::L3
        || elems.iter().any(|e| match &e.payload {
            MixedCertPayload::V1(c) => c.rigor_level == RigorLevel::L3,
            MixedCertPayload::V2(c) => c.rigor_level == RigorLevel::L3,
            MixedCertPayload::V3(_) | MixedCertPayload::V3Correct(_) => true,
        });
    let prover_report = prove_ir(
        ir,
        &ProverConfig {
            strict_l3: require_l3,
            ..ProverConfig::default()
        },
    );
    for d in prover_report
        .diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
    {
        source_mismatches.push(format!(
            "source `{}` failed prover check [{}]: {}",
            src_path.display(),
            d.code,
            d.message
        ));
    }
    for thm in &prover_report.theorems {
        if thm.admit_count > 0 {
            source_mismatches.push(format!(
                "source `{}` theorem `{}` contains {} open admit(s)",
                src_path.display(),
                thm.theorem_name,
                thm.admit_count
            ));
        }
    }

    // Check any correctness certs against recompiled schemes.
    let corr_certs: Vec<proofoven_certcheck::core_v3_correct::ProofCertificateV3Correct> =
        elems
            .iter()
            .filter_map(|e| match &e.payload {
                MixedCertPayload::V3Correct(c) => Some(c.clone()),
                _ => None,
            })
            .collect();
    if !corr_certs.is_empty() {
        source_mismatches.extend(
            crate::scheme_correct::check_correct_certs_source_binding_for_mixed(
                &corr_certs,
                ir,
                src_path,
            ),
        );
    }

    // Build per-theorem recompiled lookup for V3 and V1/V2 theorems.
    let expected_protocol_name = expected_v1_v2_protocol_name(ir, &prover_report);
    let ast_theorems = source_theorem_ast_decls(ir);
    let expected_slots = expected_per_case_cert_slots(ir, &prover_report, &ast_theorems);
    let mut covered_theorems = BTreeSet::new();
    let has_v1 = elems
        .iter()
        .any(|e| matches!(e.payload, MixedCertPayload::V1(_)));
    let has_v2 = elems
        .iter()
        .any(|e| matches!(e.payload, MixedCertPayload::V2(_)));
    let (recompiled_v1, recompiled_v1_errs) =
        emit_certcheck_v1_with_errors(ir, &prover_report, require_l3);
    let (recompiled_v2, recompiled_v2_errs) =
        emit_certcheck_v2_with_errors(ir, &prover_report, require_l3);
    if has_v1 {
        for (thm_name, err) in &recompiled_v1_errs {
            source_mismatches.push(format!(
                "source `{}` theorem `{thm_name}` failed canonical V1 re-synthesis: {err}",
                src_path.display()
            ));
        }
    }
    if has_v2 {
        for (thm_name, err) in &recompiled_v2_errs {
            source_mismatches.push(format!(
                "source `{}` theorem `{thm_name}` failed canonical V2 re-synthesis: {err}",
                src_path.display()
            ));
        }
    }
    let mut used_v3_thms = vec![false; prover_report.theorems.len()];
    let mut used_v1_slots = vec![false; expected_slots.len()];
    let mut used_v2_slots = vec![false; expected_slots.len()];

    for elem in elems.iter() {
        match &elem.payload {
            MixedCertPayload::V3(cert) => {
                let match_idx = prover_report
                    .theorems
                    .iter()
                    .enumerate()
                    .position(|(ti, t)| {
                        !used_v3_thms[ti] && cert_covers_theorem(cert.theorem_name(), &t.theorem_name)
                    });
                let Some(ti) = match_idx else {
                    source_mismatches.push(format!(
                        "cert[{}] (`{}`): V3 theorem not found in source `{}`",
                        elem.idx,
                        cert.theorem_name(),
                        src_path.display()
                    ));
                    continue;
                };
                used_v3_thms[ti] = true;
                let thm = &prover_report.theorems[ti];
                covered_theorems.insert(thm.theorem_name.clone());
                let synth = synthesize_any_v3_for_theorem(ir, thm);
                if !synth.rust_accepted {
                    let detail = synth
                        .failure_reason
                        .as_deref()
                        .unwrap_or("recompiled source failed V3 semantic check");
                    source_mismatches.push(format!(
                        "cert[{}] (`{}`): recompiled source failed V3 verification ({detail})",
                        elem.idx,
                        cert.theorem_name()
                    ));
                }
                let recompiled_digest = synth
                    .certificate
                    .as_ref()
                    .map(|c| c.core_blake3())
                    .or(synth.core_blake3.as_deref());
                if recompiled_digest != Some(cert.core_blake3()) {
                    source_mismatches.push(format!(
                        "cert[{}] (`{}`): core_blake3 mismatch (cert={}, recompiled={})",
                        elem.idx,
                        cert.theorem_name(),
                        cert.core_blake3(),
                        recompiled_digest.unwrap_or("<none>")
                    ));
                }
                if let Some(ref rc) = synth.certificate {
                    check_mixed_v3_metadata(elem.idx, cert, rc, &mut source_mismatches);
                }
            }
            MixedCertPayload::V1(cert) => {
                check_cert_axioms_metadata(
                    elem.idx,
                    &cert.theorem_name,
                    &cert.axioms,
                    &mut source_mismatches,
                );
                if cert.typed_ir_blake3 != ir.blake3_digest {
                    source_mismatches.push(format!(
                        "cert[{}] (`{}`): typed_ir_blake3 mismatch (cert={}, source={})",
                        elem.idx, cert.theorem_name, cert.typed_ir_blake3, ir.blake3_digest
                    ));
                }
                if cert.protocol_name != expected_protocol_name {
                    source_mismatches.push(format!(
                        "cert[{}] (`{}`): protocol_name mismatch (cert=`{}`, source=`{}`)",
                        elem.idx, cert.theorem_name, cert.protocol_name, expected_protocol_name
                    ));
                }
                if ir.level == Level::L3 && cert.rigor_level != RigorLevel::L3 {
                    source_mismatches.push(format!(
                        "cert[{}] (`{}`): rigor_level mismatch (cert={:?}, source=L3)",
                        elem.idx, cert.theorem_name, cert.rigor_level
                    ));
                } else if cert.rigor_level == RigorLevel::L3 && ir.level != Level::L3 {
                    source_mismatches.push(format!(
                        "cert[{}] (`{}`): rigor_level mismatch (cert=L3, source={:?}; L3 certificates require a `level L3` source)",
                        elem.idx, cert.theorem_name, ir.level
                    ));
                }
                let slot_idx = expected_slots.iter().enumerate().position(|(idx_pos, slot)| {
                    !used_v1_slots[idx_pos]
                        && (slot.cert_name == cert.theorem_name
                            || slot.base_theorem_name == cert.theorem_name)
                });
                let Some(si) = slot_idx else {
                    source_mismatches.push(format!(
                        "cert[{}] (`{}`): V1 theorem/case not found in source `{}`",
                        elem.idx,
                        cert.theorem_name,
                        src_path.display()
                    ));
                    continue;
                };
                used_v1_slots[si] = true;
                let slot = &expected_slots[si];
                covered_theorems.insert(ir.theorem_items[slot.thm_idx].name.clone());
                let thm = &ir.theorem_items[slot.thm_idx];
                let src_assumptions: BTreeSet<String> = thm
                    .assuming
                    .iter()
                    .map(|a| a.trim())
                    .filter(|a| !a.is_empty())
                    .map(ToOwned::to_owned)
                    .collect();
                let cert_assumptions: BTreeSet<String> = cert
                    .declared_assumptions
                    .iter()
                    .map(|a| a.trim())
                    .filter(|a| !a.is_empty())
                    .map(ToOwned::to_owned)
                    .collect();
                if cert_assumptions != src_assumptions {
                    source_mismatches.push(format!(
                        "cert[{}] (`{}`): declared_assumptions mismatch (cert={:?}, source={:?})",
                        elem.idx, cert.theorem_name, cert_assumptions, src_assumptions
                    ));
                }
                let mut src_bound = parse_rat_bound(thm.bound.as_deref().unwrap_or("0"));
                src_bound.canonicalize();
                let mut cert_bound = cert.claimed_bound.clone();
                cert_bound.canonicalize();
                if cert_bound != src_bound {
                    source_mismatches.push(format!(
                        "cert[{}] (`{}`): claimed_bound mismatch (cert={:?}, source={:?})",
                        elem.idx, cert.theorem_name, cert_bound, src_bound
                    ));
                }
                if let Some(rc) = recompiled_v1
                    .iter()
                    .find(|r| r.theorem_name == cert.theorem_name)
                {
                    if compute_cert_blake3(rc) != compute_cert_blake3(cert) {
                        source_mismatches.push(format!(
                            "cert[{}] (`{}`): V1 certificate digest mismatch against recompiled source",
                            elem.idx, cert.theorem_name
                        ));
                    }
                } else {
                    source_mismatches.push(format!(
                        "cert[{}] (`{}`): canonical V1 re-synthesis did not produce a matching certificate for source `{}`",
                        elem.idx,
                        cert.theorem_name,
                        src_path.display()
                    ));
                }
            }
            MixedCertPayload::V2(cert) => {
                check_cert_axioms_metadata(
                    elem.idx,
                    &cert.theorem_name,
                    &cert.axioms,
                    &mut source_mismatches,
                );
                if cert.typed_ir_blake3 != ir.blake3_digest {
                    source_mismatches.push(format!(
                        "cert[{}] (`{}`): typed_ir_blake3 mismatch (cert={}, source={})",
                        elem.idx, cert.theorem_name, cert.typed_ir_blake3, ir.blake3_digest
                    ));
                }
                if cert.protocol_name != expected_protocol_name {
                    source_mismatches.push(format!(
                        "cert[{}] (`{}`): protocol_name mismatch (cert=`{}`, source=`{}`)",
                        elem.idx, cert.theorem_name, cert.protocol_name, expected_protocol_name
                    ));
                }
                if ir.level == Level::L3 && cert.rigor_level != RigorLevel::L3 {
                    source_mismatches.push(format!(
                        "cert[{}] (`{}`): rigor_level mismatch (cert={:?}, source=L3)",
                        elem.idx, cert.theorem_name, cert.rigor_level
                    ));
                } else if cert.rigor_level == RigorLevel::L3 && ir.level != Level::L3 {
                    source_mismatches.push(format!(
                        "cert[{}] (`{}`): rigor_level mismatch (cert=L3, source={:?}; L3 certificates require a `level L3` source)",
                        elem.idx, cert.theorem_name, ir.level
                    ));
                }
                let slot_idx = expected_slots.iter().enumerate().position(|(idx_pos, slot)| {
                    !used_v2_slots[idx_pos]
                        && (slot.cert_name == cert.theorem_name
                            || slot.base_theorem_name == cert.theorem_name)
                });
                let Some(si) = slot_idx else {
                    source_mismatches.push(format!(
                        "cert[{}] (`{}`): V2 theorem/case not found in source `{}`",
                        elem.idx,
                        cert.theorem_name,
                        src_path.display()
                    ));
                    continue;
                };
                used_v2_slots[si] = true;
                let slot = &expected_slots[si];
                covered_theorems.insert(ir.theorem_items[slot.thm_idx].name.clone());
                let thm = &ir.theorem_items[slot.thm_idx];
                let src_assumptions: BTreeSet<String> = thm
                    .assuming
                    .iter()
                    .map(|a| a.trim())
                    .filter(|a| !a.is_empty())
                    .map(ToOwned::to_owned)
                    .collect();
                let cert_assumptions: BTreeSet<String> = cert
                    .declared_assumptions
                    .iter()
                    .map(|a| a.trim())
                    .filter(|a| !a.is_empty())
                    .map(ToOwned::to_owned)
                    .collect();
                if cert_assumptions != src_assumptions {
                    source_mismatches.push(format!(
                        "cert[{}] (`{}`): declared_assumptions mismatch (cert={:?}, source={:?})",
                        elem.idx, cert.theorem_name, cert_assumptions, src_assumptions
                    ));
                }
                let mut src_bound = parse_rat_bound(thm.bound.as_deref().unwrap_or("0"));
                src_bound.canonicalize();
                let mut cert_bound = cert.claimed_bound.clone();
                cert_bound.canonicalize();
                if cert_bound != src_bound {
                    source_mismatches.push(format!(
                        "cert[{}] (`{}`): claimed_bound mismatch (cert={:?}, source={:?})",
                        elem.idx, cert.theorem_name, cert_bound, src_bound
                    ));
                }
                if let Some(rc) = recompiled_v2
                    .iter()
                    .find(|r| r.theorem_name == cert.theorem_name)
                {
                    if compute_cert_v2_blake3(rc) != compute_cert_v2_blake3(cert) {
                        source_mismatches.push(format!(
                            "cert[{}] (`{}`): V2 certificate digest mismatch against recompiled source",
                            elem.idx, cert.theorem_name
                        ));
                    }
                } else {
                    source_mismatches.push(format!(
                        "cert[{}] (`{}`): canonical V2 re-synthesis did not produce a matching certificate for source `{}`",
                        elem.idx,
                        cert.theorem_name,
                        src_path.display()
                    ));
                }
            }
            MixedCertPayload::V3Correct(_) => {}
        }
    }
    for thm_item in &ir.theorem_items {
        let short_name = super::source_bind_common::unqualified_decl_name(&thm_item.name);
        let short_is_unique = ir
            .theorem_items
            .iter()
            .filter(|t| super::source_bind_common::unqualified_decl_name(&t.name) == short_name)
            .count()
            == 1;
        let is_covered = covered_theorems.contains(&thm_item.name)
            || (short_is_unique && covered_theorems.contains(short_name));
        if !is_covered {
            source_mismatches.push(format!(
                "source `{}` declares theorem `{}` which is not covered by the mixed certificate bundle",
                src_path.display(),
                thm_item.name
            ));
        }
    }
    if source_mismatches.is_empty() {
        if let Some(ref sb) = source_typed_ir_blake3 {
            match VerifiedSourceBinding::attest_verified_source(sb) {
                Ok(source_binding) => {
                    let limits = CheckLimits::default();
                    for elem in elems.iter_mut() {
                        if elem.unbound_v1_reduction
                            && let MixedCertPayload::V1(ref cert) = elem.payload
                        {
                            let res = check_certificate_with_source_binding(
                                cert,
                                &limits,
                                &source_binding,
                            );
                            elem.rust_ok = res.accepted;
                            elem.rust_error =
                                res.reject_reason.as_ref().map(ToString::to_string);
                            elem.diag_code = res.diagnostic_code;
                            elem.unbound_v1_reduction = false;
                        }
                    }
                    mixed_source_binding = Some(source_binding);
                }
                Err(err) => {
                    source_mismatches.push(format!(
                        "source `{}` failed VerifiedSourceBinding attestation: {err}",
                        src_path.display()
                    ));
                }
            }
        }
    }
    Ok((source_typed_ir_blake3, source_mismatches, mixed_source_binding))
}
