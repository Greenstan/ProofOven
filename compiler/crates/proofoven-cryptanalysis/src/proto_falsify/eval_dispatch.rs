use crate::witness::AttackWitness;
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict, TypedIr};
use proofoven_ir::schemes::SchemeKind;
use proofoven_syntax::Span;
use std::collections::BTreeSet;

use super::bruteforce_probe::probe_bounded_bruteforce_eval;
use super::caesar::probe_caesar_eval;
use super::driver::CandidateFn;
use super::ecb::probe_ecb_eval;
use super::eval_session::{
    CA_FEISTEL_INT_FN,
    CallFailure,
    EcbMode,
    FeistelCandidate,
    ProbeOutcome,
    ProbeRng,
    build_eval_session,
};
use super::feistel_bind::FeistelCpaOutcome;
use super::feistel_probe::{probe_feistel_cca_pairs_eval, probe_feistel_cpa_eval};
use super::keyspace::{find_lambda_bits, tag_scheme_witness};
use super::linear_big::probe_structural_linear_eval;
use super::linear_vector::probe_identity_cipher_eval;
use super::substitution::probe_substitution_eval;
use super::vigenere_eq::probe_vigenere_eval;

pub(super) fn analyze_cipher_functions_via_eval(
    ir: &TypedIr,
    candidates: &[CandidateFn<'_>],
    attack_opts: crate::AttackOptions,
    witnesses: &mut Vec<AttackWitness>,
    extra_diagnostics: &mut Vec<DiagnosticEnvelope>,
) {
    let mut rng = ProbeRng::new(attack_opts.seed);
    let mut session = build_eval_session(&ir.ast, attack_opts.seed);
    let mut feistel_survivors: Vec<FeistelCandidate> = Vec::new();
    let mut ecb_broken: Vec<(String, EcbMode)> = Vec::new();
    let lambda_bits = find_lambda_bits(&ir.ast.items).unwrap_or(128);
    let mut inconclusive: Vec<(String, Span, String)> = Vec::new();

    for cand in candidates {
        if cand.name == CA_FEISTEL_INT_FN {
            continue;
        }
        let is_scheme_decrypt =
            cand.scheme.is_some() && matches!(cand.method_role(), Some("decrypt"));
        if let Some(sc) = &cand.scheme {
            if let Some(kind) = sc.kind
                && !matches!(kind, SchemeKind::SymEnc | SchemeKind::BlockCipher)
            {
                continue;
            }
            // Allowlist only encryption/decryption roles when the scheme defines a canonical
            // `encrypt`/`enc` method so internal helpers are never blamed on the scheme
            // (`AUD-CA-01`). When a scheme uses custom method names (e.g. `caesar_enc`), skip only
            // explicitly non-cipher roles (`keygen`, `verify`, `hash`, etc.).
            if sc.method_roles.values().any(|r| r == "encrypt") {
                if !matches!(cand.method_role(), Some("encrypt" | "decrypt")) {
                    continue;
                }
            } else if matches!(
                cand.method_role(),
                Some("keygen" | "setup" | "verify" | "hash" | "encode" | "decode" | "tag" | "commit" | "open")
            ) {
                continue;
            }
        }
        if !session.has_callable(&cand.dispatch_name) {
            continue;
        }
        let mut cand_inconclusive: Option<String> = None;

        // 0. Identity / cleartext cipher (`encrypt(k, m) == m`, `DEEP-AUX-05`).
        if !is_scheme_decrypt && cand.scheme.is_some() {
            match probe_identity_cipher_eval(&mut session, cand, &mut rng) {
                Ok(Some(mut w)) => {
                    tag_scheme_witness(cand, &mut w);
                    witnesses.push(w);
                    continue;
                }
                Ok(None) => {}
                Err(CallFailure::ShapeMismatch) => {}
                Err(CallFailure::Inconclusive(r)) => {
                    cand_inconclusive.get_or_insert(r);
                }
            }
        }

        if !is_scheme_decrypt {
            // 1. Repeating-key polyalphabetic / Vigenere (`BRK-20`).
            match probe_vigenere_eval(&mut session, cand, &mut rng) {
                Ok(ProbeOutcome::Witness(mut w)) => {
                    tag_scheme_witness(cand, &mut w);
                    witnesses.push(w);
                    continue;
                }
                Ok(ProbeOutcome::DecryptHelper) => continue,
                Ok(ProbeOutcome::NoMatch) => {}
                Err(CallFailure::ShapeMismatch) => {}
                Err(CallFailure::Inconclusive(r)) => {
                    cand_inconclusive.get_or_insert(r);
                }
            }

            // 2. Caesar / monoalphabetic shift (`BRK-19`).
            match probe_caesar_eval(&mut session, cand, &mut rng) {
                Ok(ProbeOutcome::Witness(mut w)) => {
                    tag_scheme_witness(cand, &mut w);
                    witnesses.push(w);
                    continue;
                }
                Ok(ProbeOutcome::DecryptHelper) => continue,
                Ok(ProbeOutcome::NoMatch) => {}
                Err(CallFailure::ShapeMismatch) => {}
                Err(CallFailure::Inconclusive(r)) => {
                    cand_inconclusive.get_or_insert(r);
                }
            }
        }

        // 3. Feistel 1-round & 2-round CPA (`BRK-21`), collecting survivors for 3-round CCA.
        match probe_feistel_cpa_eval(&mut session, cand, &mut rng) {
            Ok(FeistelCpaOutcome::Broken(mut w)) => {
                tag_scheme_witness(cand, &mut w);
                witnesses.push(w);
                continue;
            }
            Ok(FeistelCpaOutcome::Survivor(fc)) => {
                feistel_survivors.push(fc);
                continue;
            }
            Ok(FeistelCpaOutcome::NotFeistel) => {}
            Err(CallFailure::ShapeMismatch) => {}
            Err(CallFailure::Inconclusive(r)) => {
                cand_inconclusive.get_or_insert(r);
            }
        }
        if is_scheme_decrypt {
            if let Some(r) = cand_inconclusive.take() {
                inconclusive.push((cand.dispatch_name.clone(), cand.span, r));
            }
            continue;
        }

        // 4. Generic bounded brute force (`BRK-22`) + type-derived keyspace warnings.
        match probe_bounded_bruteforce_eval(
            &mut session,
            cand,
            witnesses,
            extra_diagnostics,
            lambda_bits,
            &mut rng,
        ) {
            Ok(Some(mut w)) => {
                tag_scheme_witness(cand, &mut w);
                witnesses.push(w);
                continue;
            }
            Ok(None) => {}
            Err(CallFailure::ShapeMismatch) => {}
            Err(CallFailure::Inconclusive(r)) => {
                cand_inconclusive.get_or_insert(r);
            }
        }

        // 5. Structural linear / affine / XOR-key known-plaintext recovery (`BRK-23`).
        match probe_structural_linear_eval(&mut session, cand, &mut rng) {
            Ok(Some(mut w)) => {
                tag_scheme_witness(cand, &mut w);
                witnesses.push(w);
                continue;
            }
            Ok(None) => {}
            Err(CallFailure::ShapeMismatch) => {}
            Err(CallFailure::Inconclusive(r)) => {
                cand_inconclusive.get_or_insert(r);
            }
        }

        // 6. Monoalphabetic substitution table recovery (`BRK-24`).
        match probe_substitution_eval(&mut session, cand, &mut rng) {
            Ok(Some(mut w)) => {
                tag_scheme_witness(cand, &mut w);
                witnesses.push(w);
                continue;
            }
            Ok(None) => {}
            Err(CallFailure::ShapeMismatch) => {}
            Err(CallFailure::Inconclusive(r)) => {
                cand_inconclusive.get_or_insert(r);
            }
        }

        // 7. ECB mode (`BRK-ECB`).
        match probe_ecb_eval(&mut session, cand, &ecb_broken, &mut rng) {
            Ok(Some((mut w, mode))) => {
                ecb_broken.push((cand.dispatch_name.clone(), mode));
                tag_scheme_witness(cand, &mut w);
                witnesses.push(w);
                continue;
            }
            Ok(None) => {}
            Err(CallFailure::ShapeMismatch) => {}
            Err(CallFailure::Inconclusive(r)) => {
                cand_inconclusive.get_or_insert(r);
            }
        }

        if let Some(r) = cand_inconclusive.take() {
            inconclusive.push((cand.dispatch_name.clone(), cand.span, r));
        }
    }

    // 8. Pairwise 3-round Feistel Luby-Rackoff CCA distinguisher (`BRK-21-CCA`).
    if feistel_survivors.len() >= 2 {
        match probe_feistel_cca_pairs_eval(
            &mut session,
            &feistel_survivors,
            witnesses,
            &mut rng,
        ) {
            Ok(()) => {}
            Err(CallFailure::ShapeMismatch) => {}
            Err(CallFailure::Inconclusive(r)) => {
                if let Some(fc) = feistel_survivors.first() {
                    inconclusive.push((fc.dispatch_name.clone(), fc.span, r));
                }
            }
        }
    }

    let mut seen_inconclusive = BTreeSet::new();
    for (target, span, reason) in inconclusive {
        if !seen_inconclusive.insert(target.clone()) {
            continue;
        }
        let msg = format!(
            "[{target}] attack probe inconclusive: {reason}. This target is neither reported as an attack nor as 'no attack found'."
        );
        let mut diag = DiagnosticEnvelope::warning("W_ATTACK_INCONCLUSIVE", span, msg).with_repair(
            "Fix the evaluator error or raise the probe step/time budget; do not treat this target as verified secure.",
        );
        diag.verdict_impact = OvenVerdict::Underbaked;
        extra_diagnostics.push(diag);
    }
}

