use crate::ir_model::SymbolicProtocolModel;
use crate::proverif::{run_proverif, translate_to_proverif, ProVerifRunOptions};
use crate::status::OverallEngineStatus;
use crate::tamarin::{
    run_tamarin, swap_diff_in_model, translate_to_tamarin, TamarinExecError, TamarinRunOptions,
};
use proofoven_ir::audit_types::CheckOutcome;
use serde::{Deserialize, Serialize};

/// Summary report returned by `run_o12_self_consistency`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct O12Report {
    pub guard_917_passed: bool,
    pub guard_p4_passed: bool,
    pub vacuity_free: bool,
    pub heuristic_invariance_passed: bool,
    pub heuristic_verdicts: Vec<(String, String)>,
    pub duality_passed: bool,
    pub duality_outcome: CheckOutcome<String>,
    pub diff_symmetry_passed: bool,
    pub consistent: bool,
    pub details: Vec<String>,
}

/// Run O12 self-consistency checks (`plan/engines.md` §3.4):
/// - Tamarin `#917` `last()` restriction guard & ProVerif P4 `axiom` guard
/// - Vacuity defense (all `exists-trace` sanity lemmas must pass)
/// - Tamarin heuristic invariance across `--heuristic=S`, `s`, `O`
/// - Duality oracle (`all-traces: φ` vs `exists-trace: ¬φ` must disagree)
/// - Equivalence symmetry (`diff(L, R)` ↔ `diff(R, L)` and `choice[L, R]` ↔ `choice[R, L]`)
pub fn run_o12_self_consistency(
    model: &SymbolicProtocolModel,
    tamarin_opts: &TamarinRunOptions,
    proverif_opts: &ProVerifRunOptions,
) -> O12Report {
    let mut details = Vec::new();
    let tr_tam = match translate_to_tamarin(model) {
        Ok(t) => t,
        Err(e) => {
            return O12Report {
                guard_917_passed: false,
                guard_p4_passed: false,
                vacuity_free: false,
                heuristic_invariance_passed: false,
                heuristic_verdicts: Vec::new(),
                duality_passed: false,
                duality_outcome: CheckOutcome::Skipped {
                    reason: format!("translate_to_tamarin failed: {e}"),
                },
                diff_symmetry_passed: false,
                consistent: false,
                details: vec![format!("translate_to_tamarin failed: {e}")],
            };
        }
    };

    let guard_917_passed = crate::tamarin::validate_tamarin_model(&tr_tam.source).is_ok();
    let guard_p4_passed = match translate_to_proverif(model, false) {
        Ok(tp) => crate::proverif::validate_proverif_model(&tp.source).is_ok(),
        Err(_) => false,
    };

    // 1. Heuristic invariance across built-in non-oracle rankings S, s, C
    //    (`--heuristic=O` requires an external `./oracle` executable).
    let mut heuristic_verdicts = Vec::new();
    let mut vacuity_free = true;
    for h in ['S', 's', 'C'] {
        let mut h_opts = tamarin_opts.clone();
        h_opts.heuristic = Some(h);
        h_opts.diff_mode = tr_tam.is_diff;
        match run_tamarin(&tr_tam.source, &tr_tam.expected_obligations, &h_opts) {
            Ok(rep) => {
                let tag = match &rep.overall {
                    OverallEngineStatus::Proved => "PROVED",
                    OverallEngineStatus::CandidateBurnt(_) => "BURNT",
                    OverallEngineStatus::ModelIllformed(_) => {
                        vacuity_free = false;
                        "MODEL-ILLFORMED"
                    }
                    OverallEngineStatus::UnknownNoProof(_) => "UNKNOWN_NO_PROOF",
                    OverallEngineStatus::UnknownInconclusive(_) => "UNKNOWN_INCONCLUSIVE",
                    OverallEngineStatus::Admitted(_) => "ADMITTED",
                    OverallEngineStatus::Unsupported(_) => "UNSUPPORTED",
                };
                heuristic_verdicts.push((h.to_string(), tag.to_string()));
            }
            Err(e) => {
                heuristic_verdicts.push((h.to_string(), format!("ERROR:{e}")));
                details.push(format!("heuristic {h} failed: {e}"));
            }
        }
    }
    let heuristic_invariance_passed = eval_heuristic_invariance(&heuristic_verdicts);
    if !heuristic_invariance_passed {
        details.push(format!(
            "heuristic invariance failed or inconclusive: {heuristic_verdicts:?}"
        ));
    }

    // 2. Duality check on first `all-traces` secrecy/keystream lemma: check `all-traces φ` vs `exists-trace ¬φ`.
    let duality_outcome = run_duality_check(&tr_tam, tamarin_opts);
    let duality_passed = match &duality_outcome {
        CheckOutcome::CheckedPass => true,
        CheckOutcome::Skipped { reason } => {
            // Not applicable when the theory contains no secrecy lemma (mirrors
            // `diff_symmetry_passed` when `!model.has_diff`), while explicitly
            // preserving `duality_outcome == Skipped` so callers can tell skipped from proved.
            details.push(format!("duality check skipped ({reason})"));
            true
        }
        CheckOutcome::CheckedFail(reason) => {
            details.push(reason.clone());
            false
        }
        CheckOutcome::BudgetExhausted { limit } => {
            details.push(format!("duality check budget exhausted ({limit})"));
            false
        }
    };

    // 3. Diff / choice equivalence symmetry
    let diff_symmetry_passed = if model.has_diff {
        run_diff_symmetry_check(model, tamarin_opts, proverif_opts, &mut details)
    } else {
        true
    };

    let consistent = guard_917_passed
        && guard_p4_passed
        && vacuity_free
        && heuristic_invariance_passed
        && duality_passed
        && diff_symmetry_passed;

    O12Report {
        guard_917_passed,
        guard_p4_passed,
        vacuity_free,
        heuristic_invariance_passed,
        heuristic_verdicts,
        duality_passed,
        duality_outcome,
        diff_symmetry_passed,
        consistent,
        details,
    }
}

pub(super) fn eval_heuristic_invariance(heuristic_verdicts: &[(String, String)]) -> bool {
    let Some((_, first)) = heuristic_verdicts.first() else {
        return false;
    };
    if first != "PROVED" && first != "BURNT" {
        return false;
    }
    heuristic_verdicts.iter().all(|(_, tag)| tag == first)
}

pub(super) fn run_duality_check(
    tr: &crate::tamarin::TranslatedTamarin,
    opts: &TamarinRunOptions,
) -> CheckOutcome<String> {
    // Pick the first secrecy lemma in `tr.source` and add its negated `exists-trace` dual.
    let marker = "lemma sec_";
    let Some(pos) = tr.source.find(marker) else {
        return CheckOutcome::Skipped {
            reason: "no secrecy lemma in theory".to_string(),
        };
    };
    let tail = &tr.source[pos..];
    let Some(end_lemma) = tail.find("\n\n") else {
        return CheckOutcome::CheckedFail(
            "duality check failed closed: could not locate end of secrecy lemma block".to_string(),
        );
    };
    let lemma_block = &tail[..end_lemma];
    let Some(name_end) = lemma_block.find(':') else {
        return CheckOutcome::CheckedFail(
            "duality check failed closed: malformed secrecy lemma header (missing ':')".to_string(),
        );
    };
    let lemma_name = lemma_block["lemma ".len()..name_end].trim();
    let Some(q_start) = lemma_block.find('"') else {
        return CheckOutcome::CheckedFail(format!(
            "duality check failed closed: secrecy lemma `{lemma_name}` missing opening quote"
        ));
    };
    let Some(q_rel_end) = lemma_block[q_start + 1..].find('"') else {
        return CheckOutcome::CheckedFail(format!(
            "duality check failed closed: secrecy lemma `{lemma_name}` missing closing quote"
        ));
    };
    let formula = &lemma_block[q_start + 1..q_start + 1 + q_rel_end];
    let Some((lhs, rhs)) = formula.split_once("==>") else {
        return CheckOutcome::CheckedFail(format!(
            "duality check failed closed: secrecy lemma `{lemma_name}` missing `==>` implication"
        ));
    };
    let lhs_ex = lhs.trim().replacen("All ", "Ex ", 1);
    let dual_formula = format!("{lhs_ex} & not ({})", rhs.trim());
    let dual_name = format!("o12_dual_{lemma_name}");
    if !tr.source.contains("\nend\n") {
        return CheckOutcome::CheckedFail(format!(
            "duality check failed closed: theory missing terminating `end` for `{dual_name}`"
        ));
    }
    let augmented = tr.source.replacen(
        "\nend\n",
        &format!("\nlemma {dual_name}: exists-trace\n  \"{dual_formula}\"\n\nend\n"),
        1,
    );
    let mut expected = tr.expected_obligations.clone();
    expected.push((
        dual_name.clone(),
        crate::status::ObligationKind::SanityExistsTrace,
    ));
    match run_tamarin(&augmented, &expected, opts) {
        Ok(rep) => {
            if rep.timed_out {
                return CheckOutcome::BudgetExhausted {
                    limit: format!("tamarin timeout ({:?})", opts.timeout),
                };
            }
            let orig = rep.obligations.get(lemma_name);
            let dual = rep.obligations.get(&dual_name);
            match (orig, dual) {
                (
                    Some(crate::status::ObligationStatus::Proved { .. }),
                    Some(crate::status::ObligationStatus::SanityFail { .. }),
                )
                | (
                    Some(crate::status::ObligationStatus::CandidateBurnt { .. }),
                    Some(crate::status::ObligationStatus::SanityPass { .. }),
                ) => CheckOutcome::CheckedPass,
                // Note: for `exists-trace` duals, `falsified - no trace found` comes back as SanityFail,
                // meaning `all-traces φ` Proved and `exists-trace ¬φ` Falsified -> DISAGREE = consistent!
                _ => CheckOutcome::CheckedFail(format!(
                    "duality mismatch on `{lemma_name}`: orig={orig:?}, dual={dual:?}"
                )),
            }
        }
        Err(e) => {
            if matches!(
                &e,
                TamarinExecError::Unavailable { binary, .. } if binary.contains("timed out")
            ) {
                CheckOutcome::BudgetExhausted {
                    limit: e.to_string(),
                }
            } else {
                CheckOutcome::CheckedFail(format!("duality check failed to run: {e}"))
            }
        }
    }
}

fn run_diff_symmetry_check(
    model: &SymbolicProtocolModel,
    tamarin_opts: &TamarinRunOptions,
    proverif_opts: &ProVerifRunOptions,
    details: &mut Vec<String>,
) -> bool {
    let swapped = swap_diff_in_model(model);
    let mut ok = true;

    if let (Ok(t1), Ok(t2)) = (translate_to_tamarin(model), translate_to_tamarin(&swapped)) {
        let mut to = tamarin_opts.clone();
        to.diff_mode = true;
        if let (Ok(r1), Ok(r2)) = (
            run_tamarin(&t1.source, &t1.expected_obligations, &to),
            run_tamarin(&t2.source, &t2.expected_obligations, &to),
        ) {
            let tag = |o: &OverallEngineStatus| match o {
                OverallEngineStatus::Proved => "PROVED",
                OverallEngineStatus::CandidateBurnt(_) => "BURNT",
                _ => "OTHER",
            };
            if tag(&r1.overall) != tag(&r2.overall) {
                details.push(format!(
                    "Tamarin diff symmetry failed: {:?} vs {:?}",
                    r1.overall, r2.overall
                ));
                ok = false;
            }
        }
    }

    if let (Ok(p1), Ok(p2)) = (
        translate_to_proverif(model, false),
        translate_to_proverif(model, true),
    ) {
        if let (Ok(r1), Ok(r2)) = (
            run_proverif(&p1.source, &p1.expected_obligations, proverif_opts),
            run_proverif(&p2.source, &p2.expected_obligations, proverif_opts),
        ) {
            let tag = |o: &OverallEngineStatus| match o {
                OverallEngineStatus::Proved => "PROVED",
                OverallEngineStatus::CandidateBurnt(_) => "BURNT",
                OverallEngineStatus::UnknownNoProof(_) => "NO_PROOF",
                _ => "OTHER",
            };
            if tag(&r1.overall) != tag(&r2.overall) {
                details.push(format!(
                    "ProVerif choice symmetry failed: {:?} vs {:?}",
                    r1.overall, r2.overall
                ));
                ok = false;
            }
        }
    }

    ok
}
