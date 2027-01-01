use std::collections::BTreeMap;

use proofoven_prover::bound_algebra::{
    parse_bound_ast_lower_with_consts, parse_bound_ast_with_consts, parse_bound_str, BoundExpr,
    StatTerm,
};
use proofoven_prover::estimator::{estimate_theorem_with_issues, RefineProfile};
use proofoven_prover::{ProverConfig, SecurityRegime};
use proofoven_syntax::{parse_expr, Expr};

fn parse(s: &str) -> Expr {
    parse_expr(s).unwrap_or_else(|e| panic!("failed to parse `{s}`: {e:?}")).node
}

fn mac_profile(q_v: &str, target_bits: f64, lambda: Option<f64>) -> RefineProfile {
    let mut prof = RefineProfile::default();
    prof.target_bits = Some(target_bits);
    prof.lambda = lambda;
    prof.explicit_profile_params
        .insert("q_T".to_string(), "16".to_string());
    prof.explicit_profile_params
        .insert("q_V".to_string(), q_v.to_string());
    prof
}

#[test]
fn ext_gw5_108_const_resolution_in_bound_algebra() {
    let mut consts = BTreeMap::new();
    consts.insert("B".to_string(), parse("1 / 2"));
    consts.insert("C".to_string(), parse("B * 1 / 2"));
    consts.insert("K".to_string(), parse("2"));
    consts.insert("L".to_string(), parse("128"));
    consts.insert("P".to_string(), parse("1 / 2^128"));

    // const B = 1/2; bound: B; loss: 1/4 must resolve B to 1/2 (NOT constant 0).
    let claimed_b = parse_bound_ast_lower_with_consts(&parse("B"), &consts);
    let claimed_b_upper = parse_bound_ast_with_consts(&parse("B"), &consts);
    let expected_half = parse_bound_str("1 / 2");
    assert_eq!(claimed_b, expected_half, "lower const B must resolve to 1/2");
    assert_eq!(
        claimed_b_upper, expected_half,
        "upper const B must resolve to 1/2"
    );
    assert_eq!(claimed_b.classify_regime(), SecurityRegime::StatisticalIT);

    let loss_quarter = parse_bound_str("1 / 4");
    assert!(
        loss_quarter.check_le(&claimed_b).is_empty(),
        "loss 1/4 must satisfy const B = 1/2: {:?}",
        loss_quarter.check_le(&claimed_b)
    );
    let loss_three_quarters = parse_bound_str("3 / 4");
    assert!(
        !loss_three_quarters.check_le(&claimed_b).is_empty(),
        "loss 3/4 must fail const B = 1/2"
    );

    // Chained const C = B * 1/2 = 1/4.
    assert_eq!(
        parse_bound_ast_lower_with_consts(&parse("C"), &consts),
        loss_quarter
    );

    // const K = 2; K * Adv(PRF) -> 2 * Adv(PRF).
    assert_eq!(
        parse_bound_ast_lower_with_consts(&parse("K * Adv(PRF)"), &consts),
        parse_bound_str("2 * Adv(PRF)")
    );

    // const L = 128; q_V / 2^L -> q_V / 2^128.
    assert_eq!(
        parse_bound_ast_lower_with_consts(&parse("q_V / 2^L"), &consts),
        parse_bound_str("q_V / 2^128")
    );

    // const P = 1 / 2^128; P * q_V^2 -> q_V^2 / 2^128.
    assert_eq!(
        parse_bound_ast_lower_with_consts(&parse("P * q_V^2"), &consts),
        parse_bound_str("q_V^2 / 2^128")
    );

    // Estimator on resolved const B = 1/2 yields 1.0 b (not UnknownTerm 0.0 b).
    let (est, issues) = estimate_theorem_with_issues(
        "const_b",
        &claimed_b,
        &mac_profile("16", 1.0, Some(128.0)),
        &ProverConfig::default(),
        false,
    );
    assert!(issues.is_empty(), "unexpected issues: {issues:?}");
    assert_eq!(est.overall_provable_bits, 1.0);
    assert!(est.meets_target);
}

#[test]
fn ext_gw5_108_cyclic_consts_fail_closed_without_defaulting_to_zero() {
    let mut consts = BTreeMap::new();
    consts.insert("A".to_string(), parse("B"));
    consts.insert("B".to_string(), parse("A"));
    consts.insert("SelfRef".to_string(), parse("SelfRef"));

    for expr_s in ["A", "SelfRef", "A * Adv(PRF)", "q_V / 2^A", "A / 2^128", "1 / 2^A"] {
        let upper = parse_bound_ast_with_consts(&parse(expr_s), &consts);
        let lower = parse_bound_ast_lower_with_consts(&parse(expr_s), &consts);
        for (pol, b) in [("upper", &upper), ("lower", &lower)] {
            assert!(
                !b.is_zero(),
                "cyclic const `{expr_s}` ({pol}) must never silently default to 0"
            );
            assert!(
                !b.check_le(&BoundExpr::zero()).is_empty(),
                "cyclic const `{expr_s}` ({pol}) must not satisfy <= 0"
            );
            assert!(
                !BoundExpr::zero().check_le(b).is_empty(),
                "0 <= cyclic const `{expr_s}` ({pol}) must fail closed: {b}"
            );
            assert!(
                !parse_bound_str("1 / 4").check_le(b).is_empty(),
                "1/4 <= cyclic const `{expr_s}` ({pol}) must fail closed: {b}"
            );
        }
    }

    let cyc = parse_bound_ast_lower_with_consts(&parse("A"), &consts);
    let (est, _) = estimate_theorem_with_issues(
        "cyc",
        &cyc,
        &mac_profile("16", 1.0, Some(128.0)),
        &ProverConfig::default(),
        false,
    );
    assert!(!est.meets_target);
    assert_eq!(est.overall_provable_bits, 0.0);
    assert_eq!(est.components[0].estimator, "UnknownTerm(unmodeled)");
}

#[test]
fn rt_7_2_equivalent_multiplicative_and_fractional_forms_match_canonical() {
    let prof = mac_profile("2^40", 40.0, Some(128.0));
    let cfg = ProverConfig::default();

    let canonical_expr = parse_bound_str("q_V^2 / 2^128");
    let (ctrl, ctrl_issues) =
        estimate_theorem_with_issues("ctrl", &canonical_expr, &prof, &cfg, false);
    assert!(ctrl_issues.is_empty(), "control issues: {ctrl_issues:?}");
    assert_eq!(ctrl.overall_provable_bits, 48.0);
    assert!(ctrl.meets_target);
    assert_eq!(ctrl.components[0].estimator, "BirthdayBound");

    let equivalents = [
        "1 / 2^128 * q_V^2",
        "q_V^2 * (1 / 2^128)",
        "q_V^2 / 2^(64 + 64)",
        "q_V^2 / (2^64 * 2^64)",
        "q_V^2 * 2^(-128)",
        "(q_V / 2^64)^2",
        "q_V^3 / (q_V * 2^128)",
        "q_V / 2^128 * q_V",
        "q_V^2 / 2^64 / 2^64",
        "q_V^2 / 2^128 / 1",
        "q_V^2 / 2^128 - 0",
        "q_V^2 / 2^256 * 2^128",
        "2 * q_V^2 / 2^129",
        "q_V^2 / 2^129 + q_V^2 / 2^129",
    ];

    for form in equivalents {
        let parsed = parse_bound_str(form);
        assert_eq!(
            parsed, canonical_expr,
            "spelling `{form}` did not normalize to canonical `q_V^2 / 2^128` (got `{parsed}`)"
        );
        let (est, issues) = estimate_theorem_with_issues(form, &parsed, &prof, &cfg, false);
        assert!(issues.is_empty(), "`{form}` unexpected issues: {issues:?}");
        assert_eq!(
            est.overall_provable_bits, ctrl.overall_provable_bits,
            "`{form}` produced {} b instead of {} b ({:?})",
            est.overall_provable_bits, ctrl.overall_provable_bits, est.components
        );
        assert!(est.meets_target, "`{form}` must meet 40 b target: {est:?}");
        assert_eq!(est.components[0].estimator, "BirthdayBound");
    }

    // Exact birthday form `q_V * (q_V - 1) / 2^129` (and multiplicative equivalent)
    let bday_div = parse_bound_str("q_V * (q_V - 1) / 2^129");
    let bday_mul = parse_bound_str("q_V * (q_V - 1) * (1 / 2^129)");
    assert_eq!(bday_div, bday_mul);
    let (bday_est, bday_issues) =
        estimate_theorem_with_issues("bday", &bday_div, &prof, &cfg, false);
    assert!(bday_issues.is_empty(), "bday issues: {bday_issues:?}");
    assert_eq!(bday_est.overall_provable_bits, 49.0);
    assert!(bday_est.meets_target);
    assert_eq!(bday_est.components[0].estimator, "BirthdayBound");
}

#[test]
fn rt_7_2_secparam_lambda_substitution_in_estimator() {
    let prof = mac_profile("16", 120.0, Some(128.0));
    let (est, issues) = estimate_theorem_with_issues(
        "mac_lambda",
        &parse_bound_str("q_V / 2^lambda"),
        &prof,
        &ProverConfig::default(),
        false,
    );
    assert!(issues.is_empty(), "unexpected issues: {issues:?}");
    assert_eq!(est.overall_provable_bits, 124.0);
    assert!(est.meets_target);
    assert_eq!(est.components[0].estimator, "GroverBound");
}

#[test]
fn rt_7_2_unmodeled_term_reports_unknown_term_never_burnt_weak_pass() {
    let mut bound = BoundExpr::zero();
    bound
        .exact_stat_terms
        .insert(StatTerm::Raw("mystery_unmodeled_atom".to_string()), proofoven_prover::bound_algebra::ExactRat::one());
    bound
        .stat_terms
        .insert(StatTerm::Raw("mystery_unmodeled_atom".to_string()), 1.0);

    let (est, _) = estimate_theorem_with_issues(
        "unmodeled",
        &bound,
        &mac_profile("16", 40.0, Some(128.0)),
        &ProverConfig::default(),
        false,
    );
    assert!(!est.meets_target);
    assert_eq!(est.overall_provable_bits, 0.0);
    assert_eq!(est.components.len(), 1);
    assert_eq!(est.components[0].estimator, "UnknownTerm(unmodeled)");
    assert!(
        !est.components[0].conditional_on.is_empty(),
        "UnknownTerm(unmodeled) must record unestablished conditional_on reason"
    );
}
