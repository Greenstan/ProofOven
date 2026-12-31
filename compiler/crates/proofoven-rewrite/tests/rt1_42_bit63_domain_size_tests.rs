use proofoven_rewrite::lang::{
    bitvec_width_at_least, bitvec_width_covers, parse_dist_token, parse_group_order_tag,
    parse_var_type_tag, tag_var_name, DomainSize, DomainType,
};
use proofoven_rewrite::{
    prove_equiv, replay_trace, EggBudget, EquivOutcome, RewriteProofTrace, RewriteStep,
};

const P63: u64 = (1u64 << 63) + 29;
const P63_PLUS_1: u64 = (1u64 << 63) + 30;
const U64_MAX: u64 = u64::MAX;

fn single_step_trace(rule_id: &str, direction: &str, before: &str, after: &str) -> RewriteProofTrace {
    RewriteProofTrace {
        lhs: before.to_string(),
        rhs: after.to_string(),
        steps: vec![RewriteStep {
            rule_id: rule_id.to_string(),
            direction: direction.to_string(),
            before: before.to_string(),
            after: after.to_string(),
        }],
        used_rules: vec![rule_id.to_string()],
        replayed_valid: false,
        reversed: false,
    }
}

fn assert_not_proved(lhs: &str, rhs: &str) {
    let outcome = prove_equiv(lhs, rhs, EggBudget::default());
    assert!(
        !matches!(outcome, EquivOutcome::Proved(_)),
        "expected NOT proved: {lhs} vs {rhs}, got {outcome:?}"
    );
}

fn assert_proved(lhs: &str, rhs: &str) -> RewriteProofTrace {
    let outcome = prove_equiv(lhs, rhs, EggBudget::default());
    match outcome {
        EquivOutcome::Proved(trace) => {
            replay_trace(&trace).expect("trace must replay cleanly");
            trace
        }
        other => panic!("expected proved: {lhs} vs {rhs}, got {other:?}"),
    }
}

#[test]
fn rt1_42_concrete_high_bit_zmod_rejected_by_gexp_add_and_mul() {
    for q in [P63, U64_MAX] {
        // Untyped base `g` and mismatched `$grp$17` MUST both be rejected.
        for base in ["g", "g$grp$17"] {
            let add_lhs = format!("(gmul (gexp {base} a$t$z${q}) (gexp {base} b$t$z${q}))");
            let add_rhs = format!("(gexp {base} (add a$t$z${q} b$t$z${q}))");
            assert_not_proved(&add_lhs, &add_rhs);
            assert!(
                replay_trace(&single_step_trace("rw_gexp_add", "forward", &add_lhs, &add_rhs))
                    .is_err(),
                "replay_trace must reject rw_gexp_add on concrete Z({q}) with base {base}"
            );
            assert!(
                replay_trace(&single_step_trace("rw_gexp_add", "backward", &add_rhs, &add_lhs))
                    .is_err(),
                "replay_trace must reject backward rw_gexp_add on concrete Z({q}) with base {base}"
            );

            let mul_lhs = format!("(gexp (gexp {base} a$t$z${q}) b$t$z${q})");
            let mul_rhs = format!("(gexp {base} (mul a$t$z${q} b$t$z${q}))");
            assert_not_proved(&mul_lhs, &mul_rhs);
            assert!(
                replay_trace(&single_step_trace("rw_gexp_mul", "forward", &mul_lhs, &mul_rhs))
                    .is_err(),
                "replay_trace must reject rw_gexp_mul on concrete Z({q}) with base {base}"
            );
            assert!(
                replay_trace(&single_step_trace("rw_gexp_mul", "backward", &mul_rhs, &mul_lhs))
                    .is_err(),
                "replay_trace must reject backward rw_gexp_mul on concrete Z({q}) with base {base}"
            );

            let neg_lhs = format!("(gexp {base} (neg a$t$z${q}))");
            let neg_rhs = format!("(ginv (gexp {base} a$t$z${q}))");
            assert_not_proved(&neg_lhs, &neg_rhs);
            assert!(
                replay_trace(&single_step_trace("rw_grp_exp_neg", "forward", &neg_lhs, &neg_rhs))
                    .is_err(),
                "replay_trace must reject rw_grp_exp_neg on concrete Z({q}) with base {base}"
            );

            let blind_lhs = format!("(sample r $zq${q} (gexp {base} (add r x$t$z${q})))");
            let blind_rhs = format!("(sample r $zq${q} (gexp {base} r))");
            assert_not_proved(&blind_lhs, &blind_rhs);
            assert!(
                replay_trace(&single_step_trace(
                    "rw_gexp_blind",
                    "forward",
                    &blind_lhs,
                    &blind_rhs
                ))
                .is_err(),
                "replay_trace must reject rw_gexp_blind on concrete Z({q}) with base {base}"
            );
        }

        // Pedersen commitment homomorphism has no base group tag, so concrete Z(q) MUST be rejected.
        let ped_lhs = format!(
            "(gmul (pedersen_commit m1$t$z${q} r1$t$z${q}) (pedersen_commit m2$t$z${q} r2$t$z${q}))"
        );
        let ped_rhs =
            format!("(pedersen_commit (add m1$t$z${q} m2$t$z${q}) (add r1$t$z${q} r2$t$z${q}))");
        assert_not_proved(&ped_lhs, &ped_rhs);
        assert!(
            replay_trace(&single_step_trace(
                "rw_commit_pedersen_hom",
                "forward",
                &ped_lhs,
                &ped_rhs
            ))
            .is_err(),
            "replay_trace must reject rw_commit_pedersen_hom on concrete Z({q})"
        );

        // Positive control: matching explicit group order `$grp$<q>` IS accepted.
        let matching = format!("g$grp${q}");
        let t_add = assert_proved(
            &format!("(gmul (gexp {matching} a$t$z${q}) (gexp {matching} b$t$z${q}))"),
            &format!("(gexp {matching} (add a$t$z${q} b$t$z${q}))"),
        );
        assert!(t_add.used_rules.iter().any(|r| r.starts_with("rw_gexp_add")));
        let t_mul = assert_proved(
            &format!("(gexp (gexp {matching} a$t$z${q}) b$t$z${q})"),
            &format!("(gexp {matching} (mul a$t$z${q} b$t$z${q}))"),
        );
        assert!(t_mul.used_rules.iter().any(|r| r.starts_with("rw_gexp_mul")));
    }
}

#[test]
fn rt1_42_concrete_high_bit_bitvec_is_not_symbolic() {
    // Direct DomainSize checks on bitvec_width_at_least / bitvec_width_covers.
    assert!(!bitvec_width_at_least(DomainSize::Concrete(P63), U64_MAX));
    assert!(bitvec_width_at_least(DomainSize::Concrete(P63), 128));
    assert!(bitvec_width_covers(
        DomainSize::Concrete(P63),
        DomainSize::Concrete(128)
    ));
    assert!(bitvec_width_covers(
        DomainSize::Concrete(P63_PLUS_1),
        DomainSize::Concrete(P63)
    ));
    assert!(bitvec_width_covers(
        DomainSize::Concrete(U64_MAX),
        DomainSize::Concrete(P63)
    ));
    assert!(!bitvec_width_covers(
        DomainSize::Concrete(P63),
        DomainSize::Concrete(P63_PLUS_1)
    ));
    let sym_bv = DomainSize::Symbolic(P63);
    assert_ne!(sym_bv, DomainSize::Concrete(P63));
    assert!(!bitvec_width_covers(sym_bv, DomainSize::Concrete(P63)));
    assert!(!bitvec_width_covers(DomainSize::Concrete(P63), sym_bv));
    assert!(bitvec_width_covers(sym_bv, sym_bv));

    // parse_group_order_tag keeps high-bit concrete orders strictly concrete and rejects 0 / sym$.
    assert_eq!(parse_group_order_tag(&format!("g$grp${P63}")), Some(P63));
    assert_eq!(
        parse_group_order_tag(&format!("g$grp${U64_MAX}")),
        Some(U64_MAX)
    );
    assert_eq!(parse_group_order_tag("g$grp$0"), None);
    assert_eq!(parse_group_order_tag("g$grp$sym$q"), None);
    assert_eq!(parse_group_order_tag("g$grp$+17"), None);

    // Concrete Bits(2^63 + 29) covers smaller concrete Bits(128) (must NOT fail as symbolic vs concrete).
    assert_proved(
        &format!("(sample k $bits${P63} (xor k m$t$b$128))"),
        &format!("(sample k $bits${P63} k)"),
    );
    // Concrete Bits(2^63 + 30) covers concrete Bits(2^63 + 29).
    assert_proved(
        &format!("(sample k $bits${P63_PLUS_1} (xor k m$t$b${P63}))"),
        &format!("(sample k $bits${P63_PLUS_1} k)"),
    );
    // Smaller concrete Bits(2^63 + 29) does NOT cover Bits(2^63 + 30).
    assert_not_proved(
        &format!("(sample k $bits${P63} (xor k m$t$b${P63_PLUS_1}))"),
        &format!("(sample k $bits${P63} k)"),
    );
}

#[test]
fn rt1_42_symbolic_tags_round_trip_unambiguously() {
    let zq_dom = parse_dist_token("$zq$sym$q").expect("parse $zq$sym$q");
    assert!(matches!(zq_dom, DomainType::ZMod(DomainSize::Symbolic(_))));
    let zq_var = tag_var_name("x", zq_dom);
    assert!(
        zq_var.contains("$t$z$sym$"),
        "symbolic ZMod tag must use $t$z$sym$<hex>, got {zq_var}"
    );
    assert_eq!(parse_var_type_tag(&zq_var), Some(zq_dom));
    // Same raw hash u64 in concrete decimal MUST NOT equal the symbolic DomainSize.
    if let DomainType::ZMod(DomainSize::Symbolic(raw_h)) = zq_dom {
        let concrete_var = format!("x$t$z${raw_h}");
        assert_eq!(
            parse_var_type_tag(&concrete_var),
            Some(DomainType::ZMod(DomainSize::Concrete(raw_h)))
        );
        assert_ne!(parse_var_type_tag(&concrete_var), Some(zq_dom));
    }

    let bv_dom = parse_dist_token("$bits$sym$lambda").expect("parse $bits$sym$lambda");
    assert!(matches!(bv_dom, DomainType::BitVec(DomainSize::Symbolic(_))));
    let bv_var = tag_var_name("m", bv_dom);
    assert!(
        bv_var.contains("$t$b$sym$"),
        "symbolic BitVec tag must use $t$b$sym$<hex>, got {bv_var}"
    );
    assert_eq!(parse_var_type_tag(&bv_var), Some(bv_dom));

    let zqs_dom = parse_dist_token("$zqstar$sym$q").expect("parse $zqstar$sym$q");
    assert!(matches!(zqs_dom, DomainType::ZqStar(DomainSize::Symbolic(_))));
    let zqs_var = tag_var_name("s", zqs_dom);
    assert!(
        zqs_var.contains("$t$s$sym$"),
        "symbolic ZqStar tag must use $t$s$sym$<hex>, got {zqs_var}"
    );
    assert_eq!(parse_var_type_tag(&zqs_var), Some(zqs_dom));

    // Malformed symbolic tags and concrete 0 / signed ints must be rejected.
    assert_eq!(parse_var_type_tag("x$t$z$sym$"), None);
    assert_eq!(parse_var_type_tag("x$t$z$sym$q"), None);
    assert_eq!(parse_var_type_tag("x$t$z$sym$1234567890abcdef0"), None);
    assert_eq!(parse_var_type_tag("x$t$b$+128"), None);
    assert_eq!(parse_var_type_tag("x$t$b$0"), None);
    assert_eq!(parse_dist_token("$zq$+17"), None);
    assert_eq!(parse_dist_token("$bits$0"), None);

    // Genuine symbolic exponents remain accepted where symbolic domains are valid.
    let sym_a = tag_var_name("a", zq_dom);
    let sym_b = tag_var_name("b", zq_dom);
    assert_proved(
        &format!("(gmul (gexp g {sym_a}) (gexp g {sym_b}))"),
        &format!("(gexp g (add {sym_a} {sym_b}))"),
    );
    assert_proved(
        &format!("(gexp (gexp g {sym_a}) {sym_b})"),
        &format!("(gexp g (mul {sym_a} {sym_b}))"),
    );
    assert_proved(
        &format!("(sample r $zq$sym$q (gexp g (add r {sym_a})))"),
        "(sample r $zq$sym$q (gexp g r))",
    );
    assert_proved(
        &format!("(sample k $bits$sym$lambda (xor k {bv_var}))"),
        "(sample k $bits$sym$lambda k)",
    );
    // Symbolic ZqStar must stay rejected by rw_mul_mask_left_elim, while concrete high-bit odd
    // modulus ZqStar(2^63 + 29) with gcd(2, q) == 1 is allowed!
    assert_not_proved("(sample k $zqstar$sym$q (mul 2 k))", "(sample k $zqstar$sym$q k)");
    assert_proved(
        &format!("(sample k $zqstar${P63} (mul 2 k))"),
        &format!("(sample k $zqstar${P63} k)"),
    );
    // Symbolic dist tokens must error cleanly in finite_verify rather than leaking hash bits.
    let empty_env = std::collections::BTreeMap::new();
    assert!(
        proofoven_rewrite::verify_equiv_finite(
            "(sample k $zq$sym$q k)",
            "(sample k $zq$sym$q k)",
            proofoven_rewrite::FiniteDomain::Zq(5),
            &empty_env
        )
        .is_err()
    );
    assert!(
        proofoven_rewrite::verify_equiv_finite(
            "(sample k $bits$sym$lambda k)",
            "(sample k $bits$sym$lambda k)",
            proofoven_rewrite::FiniteDomain::Bits(3),
            &empty_env
        )
        .is_err()
    );
}

#[test]
fn ext_gw5_220_rw_mba_neg_to_not_inc_strictly_bneg() {
    // Generic `neg` MUST NOT rewrite via rw_mba_neg_to_not_inc (forward or backward).
    assert_not_proved("(neg x)", "(badd (bnot x) 1)");
    assert!(
        replay_trace(&single_step_trace(
            "rw_mba_neg_to_not_inc",
            "forward",
            "(neg x)",
            "(badd (bnot x) 1)",
        ))
        .is_err()
    );
    assert!(
        replay_trace(&single_step_trace(
            "rw_mba_neg_to_not_inc",
            "backward",
            "(badd (bnot x) 1)",
            "(neg x)",
        ))
        .is_err()
    );
    // ZMod-typed `bneg` MUST also be rejected.
    assert_not_proved("(bneg x$t$z$17)", "(badd (bnot x$t$z$17) 1)");
    assert!(
        replay_trace(&single_step_trace(
            "rw_mba_neg_to_not_inc",
            "forward",
            "(bneg x$t$z$17)",
            "(badd (bnot x$t$z$17) 1)",
        ))
        .is_err()
    );

    // BitVec `bneg` IS accepted (both forward and backward).
    assert_proved("(bneg x)", "(badd (bnot x) 1)");
    assert!(
        replay_trace(&single_step_trace(
            "rw_mba_neg_to_not_inc",
            "forward",
            "(bneg x)",
            "(badd (bnot x) 1)",
        ))
        .is_ok()
    );
    assert!(
        replay_trace(&single_step_trace(
            "rw_mba_neg_to_not_inc",
            "backward",
            "(badd (bnot x) 1)",
            "(bneg x)",
        ))
        .is_ok()
    );
}
