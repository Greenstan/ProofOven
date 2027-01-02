use proofoven_ir::{Severity, lower_and_check};
use proofoven_lean_bridge::{V3AnyCert, V3AnySynthesisOutcome, synthesize_any_v3_for_theorem};
use proofoven_prover::{ProverConfig, prove_ir};
use proofoven_syntax::Level;
use std::fs;
use std::path::Path;
use super::bake_checks::check_source_bake_gates;
use super::certify_types::cert_covers_theorem;

pub(super) fn check_cert_v3_source_binding(
    certs: &[V3AnyCert],
    src_path: &Path,
) -> Result<(String, Vec<String>), String> {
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
    let ir_digest = ir.blake3_digest.clone();
    let mut mismatches: Vec<String> = Vec::new();

    // Kimi:RT-2-4: Run unified source-bake gates (Stage-1 static errors, scheme round-trip
    // auto-correctness, inline `test`/`property` execution) so `--source` rejects mutated
    // files that `bake` burns (`rc=5`) or rejects (`rc=1`).
    for (code, message) in
        check_source_bake_gates(&compiled.ir.ast, ir, &compiled.diagnostics, src_path, 0, None)
    {
        mismatches.push(format!(
            "source `{}` failed bake gate [{code}]: {message}",
            src_path.display()
        ));
    }

    let prover_cfg = ProverConfig {
        strict_l3: ir.level == Level::L3,
        ..ProverConfig::default()
    };
    let prover_report = prove_ir(ir, &prover_cfg);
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

    // W1-P2-29: Reject if ANY theorem in `--source` contains open `admit`s (even at L0-L2).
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

    // G3: Re-synthesize EVERY declared theorem in `--source` (NEVER skip theorems on the same
    // `scheme_name`, and NEVER let a single `HybridKemDem` cert cover multiple theorems!).
    let mut recompiled: Vec<(String, Option<String>, V3AnySynthesisOutcome)> = Vec::new();
    for thm in &prover_report.theorems {
        let scheme_name = thm
            .scheme_notion_claim
            .as_ref()
            .map(|c| c.scheme_name.clone());
        let synth = synthesize_any_v3_for_theorem(ir, thm);
        if !synth.rust_accepted || synth.certificate.is_none() {
            let detail = synth
                .failure_reason
                .as_deref()
                .unwrap_or("recompiled source theorem failed V3 verification");
            mismatches.push(format!(
                "source `{}` theorem `{}` failed V3 re-synthesis ({detail})",
                src_path.display(),
                thm.theorem_name
            ));
        }
        recompiled.push((thm.theorem_name.clone(), scheme_name, synth));
    }
    let mut used_report = vec![false; prover_report.theorems.len()];
    for thm_item in &ir.theorem_items {
        let short_name = super::source_bind_common::unqualified_decl_name(&thm_item.name);
        let matched_ri = prover_report
            .theorems
            .iter()
            .enumerate()
            .position(|(ri, t)| !used_report[ri] && t.theorem_name == thm_item.name)
            .or_else(|| {
                prover_report
                    .theorems
                    .iter()
                    .enumerate()
                    .position(|(ri, t)| !used_report[ri] && t.theorem_name == short_name)
            });
        if let Some(ri) = matched_ri {
            used_report[ri] = true;
        } else {
            mismatches.push(format!(
                "source `{}` declares theorem `{}` which was not proved/re-synthesized",
                src_path.display(),
                thm_item.name
            ));
        }
    }

    // G3 / W1-P2-29: Enforce strict 1-to-1 coverage between EVERY theorem in `--source` and
    // distinct certificates in `certs` (so a single `HybridKemDem` cert cannot cover a 2nd
    // theorem like `hybrid_pke_false_ind_cca2` on the same `scheme_name`!).
    let mut cert_to_recompiled: Vec<Option<usize>> = vec![None; certs.len()];
    let mut used_certs: Vec<bool> = vec![false; certs.len()];

    for (r_idx, (thm_name, _scheme_name, synth)) in recompiled.iter().enumerate() {
        // First prefer exact kind + name + digest match on an unused cert.
        let exact_ci = certs.iter().enumerate().position(|(ci, cert)| {
            !used_certs[ci]
                && synth.certificate.as_ref().is_some_and(|rc| {
                    rc.kind_label() == cert.kind_label()
                        && rc.theorem_name() == cert.theorem_name()
                        && rc.core_blake3() == cert.core_blake3()
                })
        });
        // Fallback: match by theorem name on an unused cert so tampered digest/metadata
        // still produces precise mismatch diagnostics.
        let fallback_ci = exact_ci.or_else(|| {
            certs.iter().enumerate().position(|(ci, cert)| {
                !used_certs[ci] && cert_covers_theorem(cert.theorem_name(), thm_name)
            })
        });

        if let Some(ci) = fallback_ci {
            used_certs[ci] = true;
            cert_to_recompiled[ci] = Some(r_idx);
        } else {
            mismatches.push(format!(
                "source `{}` declares theorem `{thm_name}` which is not covered by a distinct certificate in `certs`",
                src_path.display()
            ));
        }
    }

    for (idx, cert) in certs.iter().enumerate() {
        let matched = cert_to_recompiled[idx].map(|r_idx| &recompiled[r_idx]);

        let Some((_thm_name, _scheme_name, synth)) = matched else {
            mismatches.push(format!(
                "cert[{idx}]: theorem/scheme `{}` (kind={}) not found in source `{}`",
                cert.theorem_name(),
                cert.kind_label(),
                src_path.display()
            ));
            continue;
        };

        if !synth.rust_accepted {
            let detail = synth
                .failure_reason
                .as_deref()
                .unwrap_or("recompiled source failed V3 semantic check");
            mismatches.push(format!(
                "cert[{idx}] (`{}`): recompiled source failed V3 verification ({detail})",
                cert.theorem_name()
            ));
        }

        let recompiled_digest = synth
            .certificate
            .as_ref()
            .map(|c| c.core_blake3())
            .or(synth.core_blake3.as_deref());
        match recompiled_digest {
            Some(recompiled_hex) if recompiled_hex == cert.core_blake3() => {}
            Some(recompiled_hex) => {
                mismatches.push(format!(
                    "cert[{idx}] (`{}`): core_blake3 mismatch (cert={}, recompiled={})",
                    cert.theorem_name(),
                    cert.core_blake3(),
                    recompiled_hex
                ));
            }
            None => {
                let detail = synth
                    .failure_reason
                    .as_deref()
                    .unwrap_or("failed to re-lower source theorem to CoreV3");
                mismatches.push(format!(
                    "cert[{idx}] (`{}`): source could not be lowered to CoreV3 ({detail})",
                    cert.theorem_name()
                ));
            }
        }

        if let Some(ref rc) = synth.certificate {
            if rc.kind_label() != cert.kind_label() || rc.theorem_name() != cert.theorem_name() {
                mismatches.push(format!(
                    "cert[{idx}] (`{}`): kind/name mismatch against recompiled source (cert={}/{}, recompiled={}/{})",
                    cert.theorem_name(),
                    cert.kind_label(),
                    cert.theorem_name(),
                    rc.kind_label(),
                    rc.theorem_name()
                ));
            }
            // RT-W1-1: Verify ALL certificate metadata fields match the freshly recompiled source cert
            // (prevents forging scheme_name, notion_name e.g. IND_CCA2, assumption_name, reduction_name,
            // trusted_instance, or cost_summary on a valid CoreV3 digest).
            match (cert, rc) {
                (V3AnyCert::IndCpaDdh(c), V3AnyCert::IndCpaDdh(r)) => {
                    for (field, cv, rv) in [
                        ("scheme_name", c.scheme_name.as_str(), r.scheme_name.as_str()),
                        ("notion_name", c.notion_name.as_str(), r.notion_name.as_str()),
                        ("assumption_name", c.assumption_name.as_str(), r.assumption_name.as_str()),
                        ("reduction_name", c.reduction_name.as_str(), r.reduction_name.as_str()),
                        ("cost_summary", c.cost_summary.as_str(), r.cost_summary.as_str()),
                    ] {
                        if cv != rv {
                            mismatches.push(format!(
                                "cert[{idx}] (`{}`): metadata field `{field}` mismatch (cert=`{cv}`, recompiled=`{rv}`)",
                                cert.theorem_name()
                            ));
                        }
                    }
                    if c.trusted_instance != r.trusted_instance {
                        mismatches.push(format!(
                            "cert[{idx}] (`{}`): metadata field `trusted_instance` mismatch (cert={:?}, recompiled={:?})",
                            cert.theorem_name(),
                            c.trusted_instance,
                            r.trusted_instance
                        ));
                    }
                }
                (V3AnyCert::EufCmaMac(c), V3AnyCert::EufCmaMac(r)) => {
                    for (field, cv, rv) in [
                        ("scheme_name", c.scheme_name.as_str(), r.scheme_name.as_str()),
                        ("notion_name", c.notion_name.as_str(), r.notion_name.as_str()),
                        ("assumption_name", c.assumption_name.as_str(), r.assumption_name.as_str()),
                        ("reduction_name", c.reduction_name.as_str(), r.reduction_name.as_str()),
                        ("claimed_guess_num", c.claimed_guess_num.as_str(), r.claimed_guess_num.as_str()),
                        ("claimed_guess_den", c.claimed_guess_den.as_str(), r.claimed_guess_den.as_str()),
                    ] {
                        if cv != rv {
                            mismatches.push(format!(
                                "cert[{idx}] (`{}`): metadata field `{field}` mismatch (cert=`{cv}`, recompiled=`{rv}`)",
                                cert.theorem_name()
                            ));
                        }
                    }
                }
                (V3AnyCert::Simulation(c), V3AnyCert::Simulation(r)) => {
                    for (field, cv, rv) in [
                        ("protocol_name", c.protocol_name.as_str(), r.protocol_name.as_str()),
                        ("functionality_name", c.functionality_name.as_str(), r.functionality_name.as_str()),
                    ] {
                        if cv != rv {
                            mismatches.push(format!(
                                "cert[{idx}] (`{}`): metadata field `{field}` mismatch (cert=`{cv}`, recompiled=`{rv}`)",
                                cert.theorem_name()
                            ));
                        }
                    }
                    if c.declared_leakage != r.declared_leakage
                        || c.modulus != r.modulus
                        || c.total_parties != r.total_parties
                        || c.threshold != r.threshold
                    {
                        mismatches.push(format!(
                            "cert[{idx}] (`{}`): simulation parameters mismatch against recompiled source",
                            cert.theorem_name()
                        ));
                    }
                }
                (V3AnyCert::HybridKemDem(c), V3AnyCert::HybridKemDem(r)) => {
                    for (field, cv, rv) in [
                        ("theorem_name", c.theorem_name.as_str(), r.theorem_name.as_str()),
                        ("scheme_name", c.scheme_name.as_str(), r.scheme_name.as_str()),
                        ("notion_name", c.notion_name.as_str(), r.notion_name.as_str()),
                        ("kem_param", c.kem_param.as_str(), r.kem_param.as_str()),
                        ("dem_param", c.dem_param.as_str(), r.dem_param.as_str()),
                    ] {
                        if cv != rv {
                            mismatches.push(format!(
                                "cert[{idx}] (`{}`): metadata field `{field}` mismatch (cert=`{cv}`, recompiled=`{rv}`)",
                                cert.theorem_name()
                            ));
                        }
                    }
                    if c.assumptions != r.assumptions
                        || c.claimed_kem_coeff != r.claimed_kem_coeff
                        || c.claimed_dem_coeff != r.claimed_dem_coeff
                    {
                        mismatches.push(format!(
                            "cert[{idx}] (`{}`): hybrid KEM-DEM parameters mismatch against recompiled source",
                            cert.theorem_name()
                        ));
                    }
                }
                _ => {}
            }
        }
    }

    Ok((ir_digest, mismatches))
}
