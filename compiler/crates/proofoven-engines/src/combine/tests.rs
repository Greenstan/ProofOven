#![cfg(test)]

use super::o12::{eval_heuristic_invariance, run_duality_check};
use crate::tamarin::TamarinRunOptions;
use proofoven_ir::audit_types::CheckOutcome;

fn mk_tr(source: &str) -> crate::tamarin::TranslatedTamarin {
    crate::tamarin::TranslatedTamarin {
        theory_name: "T".to_string(),
        source: source.to_string(),
        expected_obligations: Vec::new(),
        model_digest: String::new(),
        is_diff: false,
    }
}

#[test]
fn run_duality_check_skips_when_no_secrecy_lemma() {
    let tr = mk_tr("theory T\nbegin\nend\n");
    let outcome = run_duality_check(&tr, &TamarinRunOptions::default());
    assert!(outcome.is_skipped(), "expected Skipped, got {outcome:?}");
    assert!(!outcome.is_pass());
    assert!(!outcome.has_failure());
    assert!(outcome.is_inconclusive());
    assert!(
        matches!(outcome, CheckOutcome::Skipped { ref reason } if !reason.is_empty()),
        "expected non-empty skip reason, got {outcome:?}"
    );
}

#[test]
fn run_duality_check_fails_closed_on_malformed_secrecy_lemma() {
    for bad in [
        // Missing blank line terminator after lemma block
        "theory T\nbegin\nlemma sec_a: all-traces \"All x #i. A(x)@i ==> B(x)@i\"\nend\n",
        // Missing ':'
        "theory T\nbegin\nlemma sec_a all-traces \"All x #i. A(x)@i ==> B(x)@i\"\n\nend\n",
        // Missing quotes
        "theory T\nbegin\nlemma sec_a: all-traces\n  All x #i. A(x)@i ==> B(x)@i\n\nend\n",
        // Missing closing quote
        "theory T\nbegin\nlemma sec_a: all-traces \"All x #i. A(x)@i ==> B(x)@i\n\nend\n",
        // Missing `==>`
        "theory T\nbegin\nlemma sec_a: all-traces \"All x #i. A(x)@i\"\n\nend\n",
        // Missing terminating `\nend\n`
        "theory T\nbegin\nlemma sec_a: all-traces \"All x #i. A(x)@i ==> B(x)@i\"\n\n",
    ] {
        let tr = mk_tr(bad);
        let outcome = run_duality_check(&tr, &TamarinRunOptions::default());
        assert!(
            outcome.is_fail(),
            "expected CheckedFail for malformed theory:\n{bad}\ngot: {outcome:?}"
        );
        assert!(!outcome.is_pass());
        assert!(outcome.has_failure());
        assert!(!outcome.is_inconclusive());
        assert!(
            matches!(outcome, CheckOutcome::CheckedFail(ref msg) if msg.contains("failed closed")),
            "expected fail-closed diagnostic for:\n{bad}\ngot: {outcome:?}"
        );
    }
}

#[test]
fn heuristic_invariance_fails_closed_on_mixed_or_error_verdicts() {
    let mk = |tags: &[&str]| -> Vec<(String, String)> {
        ["S", "s", "C"]
            .iter()
            .zip(tags.iter())
            .map(|(h, t)| (h.to_string(), t.to_string()))
            .collect()
    };

    assert!(eval_heuristic_invariance(&mk(&["PROVED", "PROVED", "PROVED"])));
    assert!(eval_heuristic_invariance(&mk(&["BURNT", "BURNT", "BURNT"])));

    assert!(!eval_heuristic_invariance(&[]));
    assert!(!eval_heuristic_invariance(&mk(&["PROVED", "BURNT", "PROVED"])));
    assert!(!eval_heuristic_invariance(&mk(&[
        "PROVED",
        "UNKNOWN_INCONCLUSIVE",
        "PROVED"
    ])));
    assert!(!eval_heuristic_invariance(&mk(&[
        "PROVED",
        "ADMITTED",
        "PROVED"
    ])));
    assert!(!eval_heuristic_invariance(&mk(&[
        "PROVED",
        "ERROR:timeout",
        "PROVED"
    ])));
    assert!(!eval_heuristic_invariance(&mk(&[
        "PROVED",
        "MODEL-ILLFORMED",
        "PROVED"
    ])));
    assert!(!eval_heuristic_invariance(&mk(&[
        "UNKNOWN_INCONCLUSIVE",
        "UNKNOWN_INCONCLUSIVE",
        "UNKNOWN_INCONCLUSIVE"
    ])));
}
