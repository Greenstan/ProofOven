#![forbid(unsafe_code)]

//! Wave W7-C regression tests:
//! 1. FIPS 203 Algorithms 9 & 10 negacyclic `ntt` / `intt` (`w7_17`, `AUD-STD-1`).
//! 2. `Matrix(GF(2^8, 0x11B))` & `Z(q)` metadata preservation, composite-modulus `inv`,
//!    and ragged/non-square rejection (`w7_18`, `DEEP-EVAL-13`, `R3-VM-08/09`, `AUD-MAT-01`).
//! 3. `GF(2^n, poly)` exact-degree irreducibility & `GF(2^64)` (`DEEP-EVAL-19`, `AUD-EVAL-04`).
//! 4. Exact Discrete Gaussian `D_{Z, sigma}` at `sigma = 0.5` (`DEEP-LAT-11`).
//! 5. `dist.rs` `Bits(n)` cap, prob validation, `tvd` keys/CI, `choose` (`RT-7-14`, `RT-4-24`,
//!    `R2-SEC-07`, `R3-CLI-08`, `R4-EVL-02`).
//! 6. Checked `i128` `range`, `abs(i128::MIN)`, and budgeted `totient` (`R3-VM-13`).

use num_bigint::BigInt;
use proofoven_eval::stdlib::{dist, math};
use proofoven_eval::{roast_file, roast_file_ast_only, EvalOptions, EvalSession, Value};
use proofoven_syntax::{parse, SourceFile};
use std::collections::BTreeMap;

fn parse_ok(src: &str) -> SourceFile {
    parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}\nsrc:\n{src}"))
}

fn assert_vm_ast_eq(label: &str, src: &str) -> Value {
    let ast = parse_ok(src);
    let vm = roast_file(&ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("[{label}] VM failed: {e}"));
    let tree = roast_file_ast_only(&ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("[{label}] AST failed: {e}"));
    assert_eq!(vm.last_value, tree.last_value, "[{label}] VM/AST value mismatch");
    assert_eq!(vm.prints, tree.prints, "[{label}] VM/AST prints mismatch");
    vm.last_value
}

fn assert_vm_ast_err(label: &str, src: &str) {
    let ast = parse_ok(src);
    let vm = roast_file(&ast, EvalOptions::default());
    let tree = roast_file_ast_only(&ast, EvalOptions::default());
    assert!(vm.is_err(), "[{label}] VM unexpectedly succeeded: {vm:?}");
    assert!(tree.is_err(), "[{label}] AST unexpectedly succeeded: {tree:?}");
}

fn make_dist_map(entries: Vec<(&str, Value)>) -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("Dist".to_string()));
    for (k, v) in entries {
        m.insert(k.to_string(), v);
    }
    Value::Map(m)
}

#[test]
fn fips203_negacyclic_ntt_and_intt_kats() {
    // f(X) = X -> FIPS 203 Alg. 9 NTT starts with [0, 1, 0, 1, 0, 1, 0, 1].
    let mut poly = vec![0i64; 256];
    poly[1] = 1;
    let fwd = math::ntt_fips203(&poly).expect("ntt_fips203 must succeed");
    assert_eq!(&fwd[0..8], &[0, 1, 0, 1, 0, 1, 0, 1]);
    let back = math::intt_fips203(&fwd).expect("intt_fips203 must succeed");
    assert_eq!(back, poly);

    // Non-trivial polynomial roundtrip including negative entries.
    let mut p2 = vec![0i64; 256];
    for (i, slot) in p2.iter_mut().enumerate() {
        *slot = ((i as i64) * 37 - 500).rem_euclid(3329);
    }
    let f2 = math::ntt_fips203(&p2).expect("ntt_fips203 ramp");
    let b2 = math::intt_fips203(&f2).expect("intt_fips203 ramp");
    assert_eq!(b2, p2);

    // Oven runtime check matching w7_17 / kat_neg_ntt_fips203.
    let src = r#"
import std.poly.ntt
let v = [0 | _ in 0..256]
v[1] = 1
let x = ntt(v)
assert(x[0..8] == [0, 1, 0, 1, 0, 1, 0, 1])
assert(intt(x) == v)
true
"#;
    assert_eq!(assert_vm_ast_eq("w7_17_fips203_ntt", src), Value::Bool(true));

    // Negacyclic convolution for n = 8: X^4 * X^4 == -1 == 3328 mod (X^8 + 1, 3329).
    let mut x4 = vec![0i64; 8];
    x4[4] = 1;
    let fx4 = math::ntt_negacyclic_3329(&x4).expect("ntt n=8");
    let prod: Vec<i64> = fx4.iter().map(|&c| (c * c) % 3329).collect();
    let conv = math::intt_negacyclic_3329(&prod).expect("intt n=8");
    assert_eq!(conv, vec![3328, 0, 0, 0, 0, 0, 0, 0]);

    // Unsupported sizes and moduli without primitive 2n-th root must reject cleanly.
    assert!(math::ntt_negacyclic_3329(&[]).is_err());
    assert!(math::ntt_negacyclic_3329(&[1]).is_err());
    assert!(math::ntt_negacyclic_3329(&[1, 2, 3]).is_err());
    assert!(math::ntt_negacyclic_3329(&vec![1; 512]).is_err());
    let zeros_256 = vec![BigInt::from(0); 256];
    assert!(math::ntt_negacyclic_mod(&zeros_256, &BigInt::from(3331u32)).is_err());
    assert!(math::ntt_negacyclic_mod(&zeros_256, &BigInt::from(16u32)).is_err());
}

#[test]
fn matrix_gf256_and_z_metadata_preservation_and_validation() {
    // Exact GF(2^8, 0x11B) ground truth matching ref_gf256_mat_* in o9_kats.py.
    let src = r#"
let F = GF(2^8, 0x11B)
let M = Matrix(F, [[1, 2], [3, 4]])
let sq = mat_mul(M, M)
let mi = inv(M)
assert(sq == M * M)
assert(mi == M^-1)
assert(str(sq[0][0]) == "GF(2^8)(0x07)")
assert(str(sq[0][1]) == "GF(2^8)(0x0a)")
assert(str(sq[1][0]) == "GF(2^8)(0x0f)")
assert(str(sq[1][1]) == "GF(2^8)(0x16)")
assert(str(mi[0][0]) == "GF(2^8)(0x02)")
assert(str(mi[0][1]) == "GF(2^8)(0x01)")
assert(str(mi[1][0]) == "GF(2^8)(0x8c)")
assert(str(mi[1][1]) == "GF(2^8)(0x8d)")
assert(str(det(M)) == "GF(2^8)(0x02)")
let rr = rref(M)
assert(str(rr[0][0]) == "GF(2^8)(0x01)")
assert(str(rr[0][1]) == "GF(2^8)(0x00)")
assert(str(rr[1][1]) == "GF(2^8)(0x01)")
let tr = transpose(M)
assert(str(tr[0][1]) == "GF(2^8)(0x03)")
let Z17 = Z(17)
let MZ = Matrix(Z17, [[3, 5], [7, 11]])
let MZ2 = mat_mul(MZ, MZ)
assert(MZ2 == MZ * MZ)
let MZi = inv(MZ)
assert(MZi == MZ^-1)
assert(str(MZi[0][0]) == "3 (mod 17)")
assert(det(Matrix(Z(12), [[2, 4], [3, 5]])) == Z(12)(10))
assert(det([[2, 4], [3, 5]], 12) == 10)
// Composite Z(6) self-inverse [[2, 3], [3, 2]] (no unit pivot in column 0).
let H6 = inv([[2, 3], [3, 2]], 6)
assert(H6 == [[2, 3], [3, 2]])
assert(inv([[2, 1], [1, 1]], 6) == [[1, 5], [5, 2]])
true
"#;
    assert_eq!(assert_vm_ast_eq("w7_18_matrix_gf256_z", src), Value::Bool(true));

    // Singular, ragged, non-square, and mismatched-field cases must error cleanly.
    for (label, bad) in [
        ("gf_singular_inv", "inv(Matrix(GF(2^8, 0x11B), [[1, 2], [2, 4]]))"),
        ("z6_singular_inv", "inv([[2, 0], [0, 3]], 6)"),
        ("ragged_mat_mul_l", "mat_mul([[1, 2], [3]], [[1], [2]])"),
        ("ragged_mat_mul_r", "mat_mul([[1, 2]], [[1, 2], [3]])"),
        ("ragged_rref", "rref([[1, 2], [3]], 5)"),
        ("ragged_det", "det([[1, 2], [3]], 5)"),
        ("nonsquare_det_mod", "det([[1, 2, 3], [4, 5, 6]], 5)"),
        ("nonsquare_inv", "inv([[1, 2, 3], [4, 5, 6]], 5)"),
        (
            "gf_mix_poly",
            "mat_mul(Matrix(GF(2^4, 0x13), [[1]]), Matrix(GF(2^8, 0x11B), [[1]]))",
        ),
        (
            "gf_mix_z",
            "mat_mul(Matrix(GF(2^8, 0x11B), [[1]]), Matrix(Z(17), [[1]]))",
        ),
    ] {
        assert_vm_ast_err(label, bad);
    }
}

#[test]
fn gf_irreducibility_exact_degree_and_gf64() {
    assert_eq!(math::gf_poly_is_irreducible_full(8, 0x11B), Ok(true));
    assert_eq!(math::gf_poly_is_irreducible_full(8, 0x101), Ok(false));
    assert_eq!(math::gf_poly_is_irreducible_full(8, 0x100), Ok(false));
    assert!(math::gf_poly_is_irreducible_full(8, 0x1B).is_err());
    assert!(math::gf_poly_is_irreducible_full(4, 0x03).is_err());
    assert_eq!(
        math::gf_poly_is_irreducible_full(64, (1u128 << 64) | 0x1B),
        Ok(true)
    );
    assert_eq!(
        math::gf_poly_is_irreducible_full(64, (1u128 << 64) | 0x01),
        Ok(false)
    );
    assert_eq!(
        math::gf_poly_is_irreducible_full(64, (1u128 << 64) | 0x02),
        Ok(false)
    );
    assert!(math::gf_poly_is_irreducible_full(128, 1).is_err());

    // GF(2^64) full 65-bit irreducible poly arithmetic and inverse.
    let poly64_low = 0x1Bu64;
    let a = 0xFEDC_BA98_7654_3211u64;
    let a_inv = math::gf_inv_poly(a, 64, poly64_low).expect("GF(2^64) inverse");
    assert_eq!(math::gf_mul_poly(a, a_inv, 64, poly64_low), 1u64);

    let src = r#"
let F64 = GF(2^64, 0x1000000000000001B)
let x = F64(0x123456789ABCDEF1)
assert(x * (x^-1) == F64(1))
true
"#;
    assert_eq!(assert_vm_ast_eq("gf64_full_65bit_poly", src), Value::Bool(true));

    for (label, bad) in [
        ("gf4_low_deg", "GF(2^4, 0x03)"),
        ("gf8_missing_top", "GF(2^8, 0x1B)"),
        ("gf8_reducible", "GF(2^8, 0x101)"),
        ("gf8_even", "GF(2^8, 0x100)"),
        ("gf64_reducible", "GF(2^64, 0x1)"),
        ("gf64_even", "GF(2^64, 0x2)"),
        ("gf128_unsupported", "GF(2^128, 0x87)"),
    ] {
        assert_vm_ast_err(label, bad);
    }
}

#[test]
fn discrete_gaussian_exact_p0_and_param_validation() {
    let sigma = 0.5_f64;
    let z: f64 = (-30i32..=30)
        .map(|k| (-((k * k) as f64) / (2.0 * sigma * sigma)).exp())
        .sum();
    let exp_p0 = 1.0 / z;

    let mut session = EvalSession::new(EvalOptions {
        seed: 42,
        ..EvalOptions::default()
    });
    let n_samples = 10_000usize;
    let mut zeros = 0usize;
    for _ in 0..n_samples {
        let res = dist::call("discrete_gauss", &[Value::Float(sigma)], &[], &mut session)
            .expect("discrete_gauss exists")
            .expect("discrete_gauss succeeds");
        if matches!(res, Value::Int(0)) {
            zeros += 1;
        }
    }
    let p_hat = (zeros as f64) / (n_samples as f64);
    assert!(
        (p_hat - exp_p0).abs() < 0.03,
        "discrete_gauss(0.5) p_hat(0)={p_hat:.5} expected={exp_p0:.5}"
    );

    for bad in [0.0, -0.5, f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert!(
            dist::call("discrete_gauss", &[Value::Float(bad)], &[], &mut session)
                .expect("discrete_gauss exists")
                .is_err(),
            "discrete_gauss({bad}) must fail"
        );
    }
}

#[test]
fn dist_width_cap_probability_validation_and_tvd_keys() {
    // Bits(n) checked cap: zero usize wraparound / OOM.
    assert!(dist::checked_bits_width(-1).is_err());
    assert!(dist::checked_bits_width((dist::MAX_CONCRETE_BITS as i128) + 1).is_err());
    assert!(dist::checked_bits_width((1i128 << 63) + 8).is_err());
    assert!(dist::checked_bits_width(1i128 << 64).is_err());
    assert_eq!(dist::checked_bits_width(128), Ok((128, 16)));

    let mut session = EvalSession::new(EvalOptions {
        seed: 7,
        ..EvalOptions::default()
    });

    // Bernoulli, Binomial, Geometric, Discrete validation.
    for bad_p in [-0.1, 1.1, f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        let b_map = make_dist_map(vec![
            ("kind", Value::Str("bernoulli".to_string())),
            ("p", Value::Float(bad_p)),
        ]);
        assert!(dist::sample_from_value(&b_map, &mut session).is_err());
        let bin_map = make_dist_map(vec![
            ("kind", Value::Str("binomial".to_string())),
            ("n", Value::Int(5)),
            ("p", Value::Float(bad_p)),
        ]);
        assert!(dist::sample_from_value(&bin_map, &mut session).is_err());
        let geo_map = make_dist_map(vec![
            ("kind", Value::Str("geometric".to_string())),
            ("p", Value::Float(bad_p)),
        ]);
        assert!(dist::sample_from_value(&geo_map, &mut session).is_err());
    }
    let geo_zero = make_dist_map(vec![
        ("kind", Value::Str("geometric".to_string())),
        ("p", Value::Float(0.0)),
    ]);
    assert!(dist::sample_from_value(&geo_zero, &mut session).is_err());

    for bad_weights in [
        Value::List(vec![]),
        Value::List(vec![Value::Float(0.0), Value::Float(0.0)]),
        Value::List(vec![Value::Float(-1.0), Value::Float(2.0)]),
        Value::List(vec![Value::Float(f64::NAN), Value::Float(1.0)]),
        Value::List(vec![Value::Float(f64::INFINITY), Value::Float(1.0)]),
    ] {
        let d_map = make_dist_map(vec![
            ("kind", Value::Str("discrete".to_string())),
            ("weights", bad_weights),
        ]);
        assert!(dist::sample_from_value(&d_map, &mut session).is_err());
    }

    // Negative / zero-sum probability maps rejected by entropy, min_entropy, tvd.
    let mut neg_map = BTreeMap::new();
    neg_map.insert("a".to_string(), Value::Float(-0.5));
    neg_map.insert("b".to_string(), Value::Float(1.5));
    let neg_val = Value::Map(neg_map);
    assert!(dist::call("entropy", &[neg_val.clone()], &[], &mut session)
        .expect("entropy")
        .is_err());
    assert!(dist::call("min_entropy", &[neg_val.clone()], &[], &mut session)
        .expect("min_entropy")
        .is_err());
    let mut zero_map = BTreeMap::new();
    zero_map.insert("a".to_string(), Value::Float(0.0));
    let zero_val = Value::Map(zero_map);
    assert!(dist::call("tvd", &[neg_val, zero_val], &[], &mut session)
        .expect("tvd")
        .is_err());

    // tvd(list, map) and tvd(list, hist(list)) agree on display keys.
    let src = r#"
let s = ["a", "b", "a", "b"]
assert(tvd(["a", "b"], {"a": 0.5, "b": 0.5}) == 0.0)
assert(tvd(s, hist(s)) == 0.0)
true
"#;
    assert_eq!(assert_vm_ast_eq("tvd_display_keys", src), Value::Bool(true));

    // Small 30-vs-30 samples have wide bootstrap CI and must not claim sufficient=true.
    let s1 = Value::List((0..30).map(|i| Value::Int(i % 3)).collect());
    let s2 = Value::List((0..30).map(|i| Value::Int((i + 1) % 3)).collect());
    let tv = dist::call("tvd", &[s1, s2], &[], &mut session)
        .expect("tvd")
        .expect("tvd ok");
    let iv = dist::statistical_interval(&tv).expect("tvd interval");
    if iv.upper - iv.lower > 0.10 {
        assert!(!iv.sufficient, "wide TVD CI [{}, {}] must not be sufficient", iv.lower, iv.upper);
    }

    // choose(xs, k) must not wrap negative or truncate k > usize::MAX.
    assert!(dist::call(
        "choose",
        &[Value::List(vec![Value::Int(1), Value::Int(2)]), Value::Int(-1)],
        &[],
        &mut session
    )
    .expect("choose")
    .is_err());
    assert!(dist::call(
        "choose",
        &[
            Value::List(vec![Value::Int(1), Value::Int(2)]),
            Value::Int((1i128 << 64) + 1),
        ],
        &[],
        &mut session
    )
    .expect("choose")
    .is_err());
}

#[test]
fn range_abs_and_totient_checked_i128_boundaries() {
    let src = r#"
let r_hi = range(2^127 - 2, 2^127 - 1, 2)
assert(len(r_hi) == 1)
assert(r_hi[0] == 2^127 - 2)
let r_lo = range(-(2^127) + 1, -(2^127), -2)
assert(len(r_lo) == 1)
assert(r_lo[0] == -(2^127) + 1)
assert(abs(-(2^127)) == 2^127)
true
"#;
    assert_eq!(assert_vm_ast_eq("range_abs_i128_bounds", src), Value::Bool(true));

    // Materialization caps reject huge ranges cleanly.
    assert_vm_ast_err("range_huge", "range(0, 2^127 - 1)");
    assert_vm_ast_err("list_range_huge", "list(0..1000000000)");

    // Large semiprime totient must honor max_steps budget instead of stalling.
    let semi: BigInt = ((BigInt::from(1u8) << 61) - 1u8) * ((BigInt::from(1u8) << 89) - 1u8);
    let err = math::totient_big_budget(&semi, 50)
        .expect_err("budgeted totient must stop at max_steps=50");
    assert!(err.contains("step budget"), "unexpected error: {err}");
    assert!(math::totient_big(&BigInt::from(0)).is_err());
    assert!(math::totient_big(&BigInt::from(-7)).is_err());
    assert_eq!(math::totient_big(&BigInt::from(12)).ok(), Some(BigInt::from(4)));
}

#[test]
fn reversed_range_sampling_and_step_budgets() {
    let mut session = EvalSession::new(EvalOptions {
        seed: 99,
        max_steps: 50_000,
        ..EvalOptions::default()
    });

    // Reversed inclusive range 1..=5 must only yield values in 1..=5.
    let rev_incl = Value::new_range(1, 5, true, -1).expect("rev inclusive range");
    for _ in 0..64 {
        let v = dist::sample_from_value(&rev_incl, &mut session)
            .expect("sample reversed inclusive range")
            .as_i128()
            .expect("int");
        assert!((1..=5).contains(&v), "out-of-bounds reversed sample: {v}");
    }

    // Reversed exclusive range 1..5 anchors at top = 4, yielding only values in 1..=4.
    let rev_excl = Value::new_range(1, 5, false, -1).expect("rev exclusive range");
    for _ in 0..64 {
        let v = dist::sample_from_value(&rev_excl, &mut session)
            .expect("sample reversed exclusive range")
            .as_i128()
            .expect("int");
        assert!((1..=4).contains(&v), "out-of-bounds reversed excl sample: {v}");
    }

    // Reversed stepped range 1..=5 step -2 anchors at 5 -> {5, 3, 1}.
    let rev_step = Value::new_range(1, 5, true, -2).expect("rev stepped range");
    for _ in 0..64 {
        let v = dist::sample_from_value(&rev_step, &mut session)
            .expect("sample reversed stepped range")
            .as_i128()
            .expect("int");
        assert!(matches!(v, 1 | 3 | 5), "unexpected stepped sample: {v}");
    }

    // ArrayDomain and SetDomain backed by reversed range stay in bounds.
    let arr_dom = Value::Map(BTreeMap::from([
        ("__type".to_string(), Value::Str("ArrayDomain".to_string())),
        ("elem".to_string(), rev_excl.clone()),
        ("len".to_string(), Value::Int(8)),
    ]));
    let Value::List(xs) = dist::sample_from_value(&arr_dom, &mut session).expect("ArrayDomain")
    else {
        panic!("expected List from ArrayDomain");
    };
    assert_eq!(xs.len(), 8);
    assert!(xs.iter().all(|v| matches!(v, Value::Int(1..=4))));

    let set_dom = Value::Map(BTreeMap::from([
        ("__type".to_string(), Value::Str("SetDomain".to_string())),
        ("elem".to_string(), rev_incl),
        ("count".to_string(), Value::Int(4)),
    ]));
    let Value::Set(ss) = dist::sample_from_value(&set_dom, &mut session).expect("SetDomain") else {
        panic!("expected Set from SetDomain");
    };
    assert_eq!(ss.len(), 4);
    assert!(ss.iter().all(|v| matches!(v, Value::Int(1..=5))));

    // Underflow edge: exclusive range ending at i128::MIN with step -1 fails cleanly.
    let under = Value::Range {
        start: i128::MIN,
        end: i128::MIN,
        inclusive: false,
        step: -1,
    };
    assert!(dist::sample_from_value(&under, &mut session).is_err());

    // SetDomain and binomial honor session.opts.max_steps via session.tick().
    let mut tight = EvalSession::new(EvalOptions {
        seed: 7,
        max_steps: 20,
        ..EvalOptions::default()
    });
    let big_set = Value::Map(BTreeMap::from([
        ("__type".to_string(), Value::Str("SetDomain".to_string())),
        ("elem".to_string(), Value::Int(1)),
        ("count".to_string(), Value::Int(100)),
    ]));
    let err = dist::sample_from_value(&big_set, &mut tight).expect_err("SetDomain step cap");
    assert!(err.contains("step limit"), "unexpected SetDomain err: {err}");

    let mut tight2 = EvalSession::new(EvalOptions {
        seed: 7,
        max_steps: 20,
        ..EvalOptions::default()
    });
    let big_bin = make_dist_map(vec![
        ("kind", Value::Str("binomial".to_string())),
        ("n", Value::Int(1000)),
        ("p", Value::Float(0.5)),
    ]);
    let err2 = dist::sample_from_value(&big_bin, &mut tight2).expect_err("binomial step cap");
    assert!(err2.contains("step limit"), "unexpected binomial err: {err2}");
}
