use proofoven_certcheck::{ProofCertificateV1, RigorLevel};
use proofoven_ir::Severity;
use proofoven_lean_bridge::emit_certcheck_v1_with_errors;
use proofoven_lean_bridge::certcheck_bridge::parse_rat_bound;
use proofoven_prover::{ProverConfig, prove_ir};
use proofoven_syntax::Level;
use std::path::Path;
use super::bake_checks::check_source_bake_gates;
use super::source_bind_common::{
    SourceHopBinding,
    bind_claim_endpoints_and_hops,
    canonical_bound,
    expected_per_case_cert_slots,
    match_expected_cert_slot,
    source_theorem_ast_decls,
};
use super::source_bind_hops::{
    bind_hop_evidence_v1,
    check_cert_axioms_metadata,
    expected_v1_v2_protocol_name,
};

pub(super) fn check_cert_source_binding(
    certs: &[ProofCertificateV1],
    compiled: &proofoven_ir::CompileResult,
    source_path: &Path,
) -> Vec<String> {
    let ir = &compiled.ir;
    let mut mismatches = Vec::new();
    // W1-P2-29 + Kimi:RT-2-4: Run unified source-bake gates (Stage-1 static errors,
    // scheme round-trip auto-correctness, inline `test`/`property` execution).
    for (code, message) in
        check_source_bake_gates(&compiled.ir.ast, ir, &compiled.diagnostics, source_path, 0, None)
    {
        mismatches.push(format!(
            "source `{}` failed bake gate [{code}]: {message}",
            source_path.display()
        ));
    }
    let require_l3 =
        ir.level == Level::L3 || certs.iter().any(|c| c.rigor_level == RigorLevel::L3);
    let prover_report = prove_ir(
        ir,
        &ProverConfig {
            strict_l3: require_l3,
            ..ProverConfig::default()
        },
    );
    let expected_protocol_name = expected_v1_v2_protocol_name(ir, &prover_report);
    for d in prover_report
        .diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
    {
        mismatches.push(format!(
            "source `{}` failed prover check [{}]: {}",
            source_path.display(),
            d.code,
            d.message
        ));
    }
    for thm in &prover_report.theorems {
        if thm.admit_count > 0 {
            mismatches.push(format!(
                "source `{}` theorem `{}` contains {} open admit(s)",
                source_path.display(),
                thm.theorem_name,
                thm.admit_count
            ));
        }
    }
    // G7 / RT2-2-4 / Opus R2-7 & R2-8: Build exact ordinal `(thm_idx, case)` slots AND
    // re-synthesize canonical V1 certificate(s) from `--source` to enforce an exact 1-to-1
    // bijection without prefix-collision hijacking or duplicate-module shadowing!
    let ast_theorems = source_theorem_ast_decls(ir);
    let expected_slots = expected_per_case_cert_slots(ir, &prover_report, &ast_theorems);
    let mut matched_slots = vec![false; expected_slots.len()];

    let (recompiled_v1, recompiled_v1_errs) =
        emit_certcheck_v1_with_errors(ir, &prover_report, require_l3);
    for (thm_name, err) in &recompiled_v1_errs {
        mismatches.push(format!(
            "source `{}` theorem `{thm_name}` failed canonical V1 re-synthesis: {err}",
            source_path.display()
        ));
    }

    let mut matched_recompiled = vec![false; recompiled_v1.len()];
    let source_games = proofoven_lean_bridge::certcheck_v2_bridge::source_game_ir_map(ir);
    for (idx, cert) in certs.iter().enumerate() {
        // 1) Cryptographic TypedIR BLAKE3 digest binding
        if cert.typed_ir_blake3 != ir.blake3_digest {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): typed_ir_blake3 mismatch (cert={}, source={})",
                cert.theorem_name, cert.typed_ir_blake3, ir.blake3_digest
            ));
        }

        // 1b) Opus:RT-2-2: Bind `protocol_name` to canonical source module/protocol name
        if cert.protocol_name != expected_protocol_name {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): protocol_name mismatch (cert=`{}`, source=`{}`)",
                cert.theorem_name, cert.protocol_name, expected_protocol_name
            ));
        }

        // 2) Rigor level binding (exact L3 bidirectionality: source L3 cannot be downgraded
        //    AND an L3 certificate cannot be bound to a lower-level L0/L1/L2 source, RT3-W1-03).
        if ir.level == Level::L3 && cert.rigor_level != RigorLevel::L3 {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): rigor_level mismatch (cert={:?}, source=L3)",
                cert.theorem_name, cert.rigor_level
            ));
        } else if cert.rigor_level == RigorLevel::L3 && ir.level != Level::L3 {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): rigor_level mismatch (cert=L3, source={:?}; L3 certificates require a `level L3` source)",
                cert.theorem_name, ir.level
            ));
        }

        // 3) Exact ordinal `(thm_idx, case)` slot binding (Opus R2-7 & R2-8: prevents `T` + `case`
        //    vs `T__case` collision AND duplicate-name multi-module theorem shadowing!).
        let Some(slot_idx) = match_expected_cert_slot(
            &cert.theorem_name,
            &cert.claim_start,
            &cert.claim_end,
            &expected_slots,
            &matched_slots,
            &ast_theorems,
        ) else {
            if expected_slots.iter().any(|s| s.cert_name == cert.theorem_name) {
                mismatches.push(format!(
                    "cert[{idx}] (`{}`): duplicate V1 certificate for theorem/case already matched in source `{}`",
                    cert.theorem_name,
                    source_path.display()
                ));
            } else {
                let available: Vec<&str> =
                    expected_slots.iter().map(|s| s.cert_name.as_str()).collect();
                mismatches.push(format!(
                    "cert[{idx}]: theorem `{}` not declared in source `{}` (expected: [{}])",
                    cert.theorem_name,
                    source_path.display(),
                    available.join(", ")
                ));
            }
            continue;
        };
        matched_slots[slot_idx] = true;
        let slot = &expected_slots[slot_idx];
        let thm = &ir.theorem_items[slot.thm_idx];

        // 4) Declared assumptions binding (reject added/weakened or omitted assumptions)
        let src_assumptions: std::collections::BTreeSet<String> = thm
            .assuming
            .iter()
            .map(|a| a.trim())
            .filter(|a| !a.is_empty())
            .map(ToOwned::to_owned)
            .collect();
        let cert_assumptions: std::collections::BTreeSet<String> = cert
            .declared_assumptions
            .iter()
            .map(|a| a.trim())
            .filter(|a| !a.is_empty())
            .map(ToOwned::to_owned)
            .collect();
        if cert_assumptions != src_assumptions {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): declared_assumptions mismatch (cert={:?}, source={:?})",
                cert.theorem_name, cert_assumptions, src_assumptions
            ));
        }

        // 5) Claimed security bound binding (reject looser/weaker or altered bounds)
        let mut src_bound = parse_rat_bound(thm.bound.as_deref().unwrap_or("0"));
        src_bound.canonicalize();
        let mut cert_bound = cert.claimed_bound.clone();
        cert_bound.canonicalize();
        if cert_bound != src_bound {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): claimed_bound mismatch (cert={:?}, source={:?} from `{}`)",
                cert.theorem_name,
                cert_bound,
                src_bound,
                thm.bound.as_deref().unwrap_or("0")
            ));
        }

        // 6) Claim endpoints, endpoint games, and hop chain bound to this exact source theorem/slot
        let cert_hops: Vec<SourceHopBinding> = cert
            .hops
            .iter()
            .map(|h| SourceHopBinding {
                from: h.from_game.clone(),
                to: h.to_game.clone(),
                loss: canonical_bound(h.loss.clone()),
            })
            .collect();
        mismatches.extend(bind_claim_endpoints_and_hops(
            idx,
            &cert.theorem_name,
            slot,
            source_path,
            &ast_theorems,
            &prover_report,
            &cert.claim_start,
            &cert.claim_end,
            &cert_hops,
            &source_games,
        ));

        // 7) G7 + Opus:RT-2-2: Enforce non-empty, duplicate-free standard axioms list.
        check_cert_axioms_metadata(idx, &cert.theorem_name, &cert.axioms, &mut mismatches);

        // 8) G7 / RT2-2-4 / Opus R2-7 & R2-8: Exact 1-to-1 bijection against recompiled per-case
        //    V1 certificates, binding EVERY hop's `from_game`, `to_game`, `loss`, AND `evidence`!
        let rc_pos = recompiled_v1
            .iter()
            .enumerate()
            .find(|(rc_idx, r)| {
                !matched_recompiled[*rc_idx]
                    && r.theorem_name == cert.theorem_name
                    && r.claim_start == cert.claim_start
                    && r.claim_end == cert.claim_end
            })
            .or_else(|| {
                recompiled_v1
                    .iter()
                    .enumerate()
                    .find(|(rc_idx, r)| {
                        !matched_recompiled[*rc_idx] && r.theorem_name == cert.theorem_name
                    })
            })
            .map(|(rc_idx, _)| rc_idx);
        let Some(rc_idx) = rc_pos else {
            if recompiled_v1
                .iter()
                .any(|r| r.theorem_name == cert.theorem_name)
            {
                mismatches.push(format!(
                    "cert[{idx}] (`{}`): duplicate V1 certificate for theorem/case already matched in source `{}`",
                    cert.theorem_name,
                    source_path.display()
                ));
            } else {
                mismatches.push(format!(
                    "cert[{idx}] (`{}`): no canonical re-synthesized V1 certificate found in source `{}`",
                    cert.theorem_name,
                    source_path.display()
                ));
            }
            continue;
        };
        matched_recompiled[rc_idx] = true;
        let rc = &recompiled_v1[rc_idx];
        if cert.claim_start != rc.claim_start || cert.claim_end != rc.claim_end {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): claim endpoints mismatch against recompiled V1 cert (cert={} ~> {}, source={} ~> {})",
                cert.theorem_name, cert.claim_start, cert.claim_end, rc.claim_start, rc.claim_end
            ));
        }
        if cert.hops.len() != rc.hops.len() {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): hop count mismatch against recompiled V1 cert (cert={}, source={})",
                cert.theorem_name,
                cert.hops.len(),
                rc.hops.len()
            ));
        } else {
            for (hop_idx, (ch, rh)) in cert.hops.iter().zip(rc.hops.iter()).enumerate() {
                if ch.from_game != rh.from_game || ch.to_game != rh.to_game {
                    mismatches.push(format!(
                        "cert[{idx}] (`{}`) hop[{hop_idx}]: endpoints mismatch against recompiled V1 cert (cert={}->{}, source={}->{})",
                        cert.theorem_name, ch.from_game, ch.to_game, rh.from_game, rh.to_game
                    ));
                }
                if canonical_bound(ch.loss.clone()) != canonical_bound(rh.loss.clone()) {
                    mismatches.push(format!(
                        "cert[{idx}] (`{}`) hop[{hop_idx}]: loss mismatch against recompiled V1 cert",
                        cert.theorem_name
                    ));
                }
                bind_hop_evidence_v1(
                    idx,
                    &cert.theorem_name,
                    hop_idx,
                    &ch.evidence,
                    &rh.evidence,
                    &mut mismatches,
                );
            }
        }
    }

    // RT2-2-4 / Opus R2-7 & R2-8: Every expected `(thm_idx, case)` slot and every re-synthesized
    // V1 certificate MUST be covered (no partial omission!).
    for (slot_idx, slot) in expected_slots.iter().enumerate() {
        if !matched_slots[slot_idx] {
            mismatches.push(format!(
                "source `{}` declares theorem/case `{}` (from `{}`) which is omitted from V1 certificate bundle",
                source_path.display(),
                slot.cert_name,
                slot.base_theorem_name
            ));
        }
    }
    for (rc_idx, rc) in recompiled_v1.iter().enumerate() {
        if !matched_recompiled[rc_idx] {
            mismatches.push(format!(
                "source `{}` requires V1 certificate `{}` which is omitted from certificate bundle",
                source_path.display(),
                rc.theorem_name
            ));
        }
    }
    mismatches
}
