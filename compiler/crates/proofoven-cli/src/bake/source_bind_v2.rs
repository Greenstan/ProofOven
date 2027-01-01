use proofoven_certcheck::{ProofCertificateV2, RigorLevel};
use proofoven_ir::Severity;
use proofoven_lean_bridge::certcheck_bridge::parse_rat_bound;
use proofoven_prover::{ProverConfig, prove_ir};
use proofoven_syntax::Level;
use std::collections::BTreeSet;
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
use super::source_bind_hops::{check_cert_axioms_metadata, expected_v1_v2_protocol_name};

pub(super) fn check_cert_v2_source_binding(
    certs: &[ProofCertificateV2],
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
    // RT2-2-4 / Opus R2-7 & R2-8: Compute the exact ordinal `(thm_idx, case)` slots and enforce
    // an exact 1-to-1 bijection with `certs` (rejecting omitted cases, duplicates, `T`+`case` vs
    // `T__case` collisions, and duplicate-name multi-module theorem shadowing!).
    let ast_theorems = source_theorem_ast_decls(ir);
    let expected_slots = expected_per_case_cert_slots(ir, &prover_report, &ast_theorems);
    let mut matched_slots = vec![false; expected_slots.len()];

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

        // 3) Exact ordinal `(thm_idx, case)` slot binding (single-case `thm` or multi-case `thm__case`)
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
                    "cert[{idx}] (`{}`): duplicate V2 certificate for theorem/case already matched in source `{}`",
                    cert.theorem_name,
                    source_path.display()
                ));
            } else {
                let expected_names: Vec<&str> =
                    expected_slots.iter().map(|s| s.cert_name.as_str()).collect();
                mismatches.push(format!(
                    "cert[{idx}] (`{}`): does not match any expected per-case theorem in source `{}` (expected: [{}])",
                    cert.theorem_name,
                    source_path.display(),
                    expected_names.join(", ")
                ));
            }
            continue;
        };
        matched_slots[slot_idx] = true;
        let slot = &expected_slots[slot_idx];
        let thm = &ir.theorem_items[slot.thm_idx];

        // 4) Declared assumptions binding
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
            mismatches.push(format!(
                "cert[{idx}] (`{}`): declared_assumptions mismatch (cert={:?}, source={:?})",
                cert.theorem_name, cert_assumptions, src_assumptions
            ));
        }

        // 5) Claimed bound binding
        let mut src_bound = parse_rat_bound(thm.bound.as_deref().unwrap_or("0"));
        src_bound.canonicalize();
        let cert_bound = canonical_bound(cert.claimed_bound.clone());
        if cert_bound != src_bound {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): claimed_bound mismatch (cert={:?}, source={:?} from `{}`)",
                cert.theorem_name,
                cert_bound,
                src_bound,
                thm.bound.as_deref().unwrap_or("0")
            ));
        }

        // 6) Carried GameIr table must match concrete source AST games exactly
        for (game_name, game_ir) in &cert.games {
            match source_games.get(game_name) {
                Some(src_game) if src_game == game_ir => {}
                Some(_) => mismatches.push(format!(
                    "cert[{idx}] (`{}`): endpoint game `{game_name}` AST differs from source `{}`",
                    cert.theorem_name,
                    source_path.display()
                )),
                None => mismatches.push(format!(
                    "cert[{idx}] (`{}`): endpoint game `{game_name}` is not a concrete game defined in source `{}`",
                    cert.theorem_name,
                    source_path.display()
                )),
            }
        }

        // 7) Claim endpoints and hop chain bound to this exact source theorem/slot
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

        // 8) Opus:RT-2-2: Enforce non-empty, duplicate-free standard axioms list (matching V1)
        check_cert_axioms_metadata(idx, &cert.theorem_name, &cert.axioms, &mut mismatches);
    }

    // RT2-2-4 / Opus R2-7 & R2-8: Every expected `(thm_idx, case)` V2 slot MUST be present!
    for (slot_idx, slot) in expected_slots.iter().enumerate() {
        if !matched_slots[slot_idx] {
            mismatches.push(format!(
                "source `{}` requires V2 certificate `{}` (from `{}`) which is omitted from certificate bundle",
                source_path.display(),
                slot.cert_name,
                slot.base_theorem_name
            ));
        }
    }
    mismatches
}

/// Detect whether raw JSON contains a duplicate key in any JSON object (for V2 arrays,
/// complementing `check_certificate_v2_json_with_limits`'s prescanner on single objects).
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
                b'\\' => {
                    *i += 2;
                }
                b'"' => {
                    *i += 1;
                    return serde_json::from_slice::<String>(&bytes[start..*i]).ok();
                }
                _ => {
                    *i += 1;
                }
            }
        }
        None
    }

    enum Container {
        Obj(std::collections::BTreeSet<String>, bool), // (keys, expect_key)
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
                stack.push(Container::Obj(std::collections::BTreeSet::new(), true));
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
            _ => {
                i += 1;
            }
        }
    }
    None
}

pub(super) fn detect_schema_version_v3(raw: &str) -> Option<bool> {
    let val: serde_json::Value = serde_json::from_str(raw).ok()?;
    match &val {
        serde_json::Value::Object(map) => {
            if map.get("schema_version").and_then(|v| v.as_u64()) == Some(3) {
                Some(false) // single V3 object
            } else {
                None
            }
        }
        serde_json::Value::Array(items) if !items.is_empty() => {
            if items
                .first()
                .and_then(|v| v.as_object())
                .and_then(|m| m.get("schema_version"))
                .and_then(|v| v.as_u64())
                == Some(3)
            {
                Some(true) // array of V3 objects
            } else {
                None
            }
        }
        _ => None,
    }
}
