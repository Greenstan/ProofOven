#![cfg(test)]

use super::sym_engines::filter_sym_l1_report;
use proofoven_cryptanalysis::witness::{INCONCLUSIVE_VERDICT_LABEL, NO_ATTACK_VERDICT_LABEL};
use proofoven_cryptanalysis::{AnalysisReport, AttackWitness, EpistemicHorizonReceipt};
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict};
use proofoven_pipeline::{fold_error_verdict, strip_witness_error_diags};
use proofoven_syntax::Span;

#[cfg(test)]
mod ev05_bound_parser_tests {
    use proofoven_pipeline::parse_concrete_numeric_bound;

    #[test]
    fn parses_tiny_power_and_fraction_bounds_without_1e6_collapse() {
        assert!((parse_concrete_numeric_bound("2^-128").unwrap() - 2f64.powi(-128)).abs() < 1e-300);
        assert!((parse_concrete_numeric_bound("1 / 2^128").unwrap() - 2f64.powi(-128)).abs() < 1e-300);
        assert!((parse_concrete_numeric_bound("2 ^ (-128)").unwrap() - 2f64.powi(-128)).abs() < 1e-300);
        assert!((parse_concrete_numeric_bound("(1/4)").unwrap() - 0.25).abs() < 1e-12);
        assert!((parse_concrete_numeric_bound("1e-38").unwrap() - 1e-38).abs() < 1e-50);
        assert!((parse_concrete_numeric_bound("1/4 * 4").unwrap() - 1.0).abs() < 1e-12);
        assert!((parse_concrete_numeric_bound("1/2 + 1/2").unwrap() - 1.0).abs() < 1e-12);
        assert!((parse_concrete_numeric_bound("2 - 1").unwrap() - 1.0).abs() < 1e-12);
        assert!((parse_concrete_numeric_bound("1/8 * 2").unwrap() - 0.25).abs() < 1e-12);
        assert!((parse_concrete_numeric_bound("2^3^2").unwrap() - 512.0).abs() < 1e-12);
        assert!((parse_concrete_numeric_bound("(-2)^2").unwrap() - 4.0).abs() < 1e-12);
        assert!((parse_concrete_numeric_bound("0").unwrap() - 0.0).abs() < 1e-12);
        assert!(parse_concrete_numeric_bound("1 / 0").is_none());
        assert!(parse_concrete_numeric_bound("2 - 3").is_none());
        assert!(parse_concrete_numeric_bound("1 +").is_none());
        assert!(parse_concrete_numeric_bound("q_H^2 / 2^lambda").is_none());
    }
}

#[cfg(test)]
mod hw_w2_verdict_horizon_tests {
    use super::*;
    use crate::render::{reconcile_horizon_label, FINDINGS_DETECTED_VERDICT_LABEL};
    use proofoven_cryptanalysis::witness::ATTACK_FOUND_VERDICT_LABEL;

    #[test]
    fn fold_error_verdict_blocks_passing_verdicts() {
        let err = DiagnosticEnvelope::error(
            "E_PROVER_UNPROVED_LEMMA",
            OvenVerdict::ParBaked,
            Span::default(),
            "unproved lemma",
        );
        assert_eq!(
            fold_error_verdict(OvenVerdict::ParBaked, &[err.clone()]),
            OvenVerdict::Underbaked
        );
        assert_eq!(
            fold_error_verdict(OvenVerdict::NoClaims, &[err.clone()]),
            OvenVerdict::Underbaked
        );
        assert_eq!(
            fold_error_verdict(OvenVerdict::Baked, &[err]),
            OvenVerdict::Underbaked
        );
        let burnt_err = DiagnosticEnvelope::error(
            "E_ZK_UNCONSTRAINED_WITNESS",
            OvenVerdict::Burnt,
            Span::default(),
            "underconstrained",
        );
        assert_eq!(
            fold_error_verdict(OvenVerdict::Underbaked, &[burnt_err]),
            OvenVerdict::Burnt
        );
    }

    #[test]
    fn reconcile_horizon_never_reports_no_attack_on_findings_or_inconclusive() {
        let mut h = EpistemicHorizonReceipt {
            verdict_label: NO_ATTACK_VERDICT_LABEL.to_string(),
            searched_attacks: Vec::new(),
            horizon_bounds: String::new(),
            unmodeled_classes: Vec::new(),
        };
        reconcile_horizon_label(&mut h, OvenVerdict::Burnt, false, true);
        assert_eq!(h.verdict_label, FINDINGS_DETECTED_VERDICT_LABEL);

        let mut h2 = EpistemicHorizonReceipt {
            verdict_label: NO_ATTACK_VERDICT_LABEL.to_string(),
            searched_attacks: Vec::new(),
            horizon_bounds: String::new(),
            unmodeled_classes: Vec::new(),
        };
        reconcile_horizon_label(&mut h2, OvenVerdict::Underbaked, true, false);
        assert_eq!(h2.verdict_label, INCONCLUSIVE_VERDICT_LABEL);

        let mut h3 = EpistemicHorizonReceipt {
            verdict_label: ATTACK_FOUND_VERDICT_LABEL.to_string(),
            searched_attacks: Vec::new(),
            horizon_bounds: String::new(),
            unmodeled_classes: Vec::new(),
        };
        reconcile_horizon_label(&mut h3, OvenVerdict::Baked, false, false);
        assert_eq!(h3.verdict_label, NO_ATTACK_VERDICT_LABEL);

        let mut h4 = EpistemicHorizonReceipt {
            verdict_label: ATTACK_FOUND_VERDICT_LABEL.to_string(),
            searched_attacks: Vec::new(),
            horizon_bounds: String::new(),
            unmodeled_classes: Vec::new(),
        };
        reconcile_horizon_label(&mut h4, OvenVerdict::Burnt, false, true);
        assert_eq!(h4.verdict_label, ATTACK_FOUND_VERDICT_LABEL);
    }

    #[test]
    fn filter_sym_l1_report_preserves_inconclusive_diagnostics_and_label() {
        let rep = AnalysisReport {
            verdict: OvenVerdict::Baked,
            witnesses: Vec::new(),
            diagnostics: vec![DiagnosticEnvelope::warning(
                "W_ATTACK_INCONCLUSIVE",
                Span::default(),
                "evaluator limit hit",
            )],
            horizon: EpistemicHorizonReceipt {
                verdict_label: INCONCLUSIVE_VERDICT_LABEL.to_string(),
                searched_attacks: Vec::new(),
                horizon_bounds: String::new(),
                unmodeled_classes: Vec::new(),
            },
        };
        let filtered = filter_sym_l1_report(rep, "inconc.oven");
        assert_eq!(filtered.verdict, OvenVerdict::Underbaked);
        assert_eq!(filtered.horizon.verdict_label, INCONCLUSIVE_VERDICT_LABEL);
        assert!(
            filtered
                .diagnostics
                .iter()
                .any(|d| d.code == "W_ATTACK_INCONCLUSIVE")
        );
    }

    #[test]
    fn strip_witness_error_diags_removes_only_matching_errors() {
        let err_diag = DiagnosticEnvelope::error(
            "E_CA_ATTACK_VERIFIED",
            OvenVerdict::Burnt,
            Span::default(),
            "attack verified",
        );
        let other_err = DiagnosticEnvelope::error(
            "E_INFOFLOW_SECRET_LEAK",
            OvenVerdict::Underbaked,
            Span::default(),
            "secret leak",
        );
        let w = AttackWitness {
            attack_id: "BRK-19".to_string(),
            attack_class: "Caesar".to_string(),
            target_name: "enc".to_string(),
            summary: "broken".to_string(),
            reexecuted_verified: true,
            trace_steps: Vec::new(),
            recovered_secret: None,
            observed_advantage: Some(1.0),
            claimed_bound: None,
            goal: None,
            access_model: None,
            queries: None,
            data_bytes: None,
            repair_recipe: Vec::new(),
            diagnostic: err_diag.clone(),
        };
        let mut diags = vec![err_diag, other_err.clone()];
        strip_witness_error_diags(&mut diags, &[w]);
        assert_eq!(diags, vec![other_err]);
    }
}
