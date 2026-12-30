//! Focused regression tests for Wave W3 Track A2 (`S17-A-10`, `R4-IR-03`,
//! `AUD-EST-02`, `AUD-EST-8`, `B07`/`F02`/`F07`/`F08`).

use proofoven_ir::assumptions::{
    is_multiplicative_zp_star_name, is_numeric_assumption_arg, is_symmetric_pairing_name,
    lookup_assumption_meta, parse_rsa_modulus_bits,
};
use proofoven_ir::primitives::{all_primitives, lookup_primitive_or_alias, PrimitiveStatus};
use proofoven_ir::lower_and_check;

fn check_src(src: &str) -> proofoven_ir::CompileResult {
    let ast = proofoven_syntax::parse(src)
        .unwrap_or_else(|e| panic!("failed to parse test snippet:\n{src}\nerrors: {e:?}"));
    lower_and_check(ast)
}

#[test]
fn all_primitives_have_quantum_bits_le_classical_bits_and_triple_des_fixed() {
    let prims = all_primitives();
    assert!(!prims.is_empty());
    for p in prims {
        assert!(
            p.quantum_bits_num <= p.classical_bits_num,
            "primitive {} has quantum_bits_num ({}) > classical_bits_num ({})",
            p.name,
            p.quantum_bits_num,
            p.classical_bits_num
        );
    }

    let tdes = lookup_primitive_or_alias("TripleDES").expect("TripleDES in catalog");
    assert_eq!(tdes.status, PrimitiveStatus::Legacy);
    assert_eq!(tdes.classical_bits_num, 32);
    assert_eq!(tdes.quantum_bits_num, 32);
    assert!(tdes.quantum_bits.contains("Sweet32"));
    assert!(tdes.quantum_bits.contains("56"));
}

#[test]
fn assumption_meta_flags_low_order_ggh_and_pairings() {
    let low = lookup_assumption_meta("LowOrder").expect("LowOrder metadata");
    assert!(low.shor_broken);
    assert!(!low.broken);
    assert!(!low.requires_pairing);

    for raw in ["GGH", "GGH(3072)"] {
        let ggh = lookup_assumption_meta(raw).expect("GGH metadata");
        assert_eq!(ggh.id, "ggh");
        assert!(ggh.shor_broken);
        assert!(ggh.broken);
        assert!(!ggh.requires_pairing);
    }

    let sh = lookup_assumption_meta("SubgroupHiding").expect("SubgroupHiding metadata");
    assert_eq!(sh.id, "subgrouphiding");
    assert!(sh.shor_broken);
    assert!(!sh.broken);
    assert!(!sh.requires_pairing);

    for raw in [
        "BDH",
        "DBDH",
        "SXDH",
        "XDH",
        "pairing",
        "bilinear",
        "bilinearmap",
        "BLS",
        "BLS12-381",
        "BN254",
    ] {
        let meta = lookup_assumption_meta(raw)
            .unwrap_or_else(|| panic!("expected metadata for pairing assumption `{raw}`"));
        assert!(meta.requires_pairing, "expected requires_pairing for `{raw}`");
        assert!(meta.shor_broken, "expected shor_broken for `{raw}`");
        assert!(!meta.broken, "did not expect broken for `{raw}`");
    }

    for raw in ["DDH", "CDH", "DLOG", "Curve25519"] {
        let meta = lookup_assumption_meta(raw).expect("group metadata");
        assert!(!meta.requires_pairing, "did not expect requires_pairing for `{raw}`");
        assert!(!meta.broken, "did not expect broken for `{raw}`");
    }
}

#[test]
fn group_and_symmetric_pairing_name_helpers_are_exact() {
    for raw in [
        "ZpStar",
        "ZpStar(2048)",
        "MultiplicativeGroup",
        "ModMultGroup",
        "FpStar",
        "ZStar",
        "std.assump.ZpStar",
    ] {
        assert!(
            is_multiplicative_zp_star_name(raw),
            "expected `{raw}` to match multiplicative Zp* helper"
        );
    }
    for raw in ["ZpStarSubgroup", "Curve25519", "P256", "DDH", ""] {
        assert!(
            !is_multiplicative_zp_star_name(raw),
            "expected `{raw}` NOT to match multiplicative Zp* helper"
        );
    }

    for raw in [
        "SymmetricPairing",
        "Type1Pairing",
        "SymPairing",
        "std.assump.Type1Pairing(BLS12)",
    ] {
        assert!(
            is_symmetric_pairing_name(raw),
            "expected `{raw}` to match symmetric pairing helper"
        );
    }
    for raw in ["Type3Pairing", "BLS12-381", "BN254", "pairing", ""] {
        assert!(
            !is_symmetric_pairing_name(raw),
            "expected `{raw}` NOT to match symmetric pairing helper"
        );
    }
}

#[test]
fn numeric_assumption_arg_rejects_non_finite_and_rsa_bits_allows_small_moduli() {
    for bad in ["NaN", "nan", "-NaN", "inf", "-inf", "Infinity", "1e500", "NaN^2", "1/inf", "inf/2"] {
        assert!(
            !is_numeric_assumption_arg(bad),
            "expected is_numeric_assumption_arg({bad:?}) == false"
        );
    }
    for good in ["", "128", "0.5", "2^128", "1/2"] {
        assert!(
            is_numeric_assumption_arg(good),
            "expected is_numeric_assumption_arg({good:?}) == true"
        );
    }

    assert_eq!(parse_rsa_modulus_bits("RSA(8)"), Some(8.0));
    assert_eq!(parse_rsa_modulus_bits("RSA8"), Some(8.0));
    assert_eq!(parse_rsa_modulus_bits("RSA(1)"), Some(1.0));
    assert_eq!(parse_rsa_modulus_bits("RSA3072"), Some(3072.0));
    assert_eq!(parse_rsa_modulus_bits("RSA(0)"), None);
    let huge = format!("RSA({})", "9".repeat(400));
    assert_eq!(parse_rsa_modulus_bits(&huge), None);
}

#[test]
fn top_level_fn_shadowing_stdlib_emits_warning_but_scheme_methods_do_not() {
    let top_fn_src = r#"
level L1

fn SHA256(x: Int) -> Int:
  return x
"#;
    let res = check_src(top_fn_src);
    assert!(
        res.diagnostics
            .iter()
            .any(|d| d.code == "W_SCHEME_SHADOWS_STDLIB" && d.message.contains("SHA256")),
        "expected W_SCHEME_SHADOWS_STDLIB for top-level `fn SHA256`, got: {:?}",
        res.diagnostics
    );

    let method_src = r#"
level L1

scheme MyCustomHash:
  fn SHA256(x: Int) -> Int:
    return x
  fn hash(x: Int) -> Int:
    return x
  fn encrypt(pt: Int, k: Int) -> Int:
    return pt + k
  fn sign(m: Int, k: Int) -> Int:
    return m + k
"#;
    let method_res = check_src(method_src);
    assert!(
        !method_res
            .diagnostics
            .iter()
            .any(|d| d.code == "W_SCHEME_SHADOWS_STDLIB"),
        "methods inside a scheme must NOT emit W_SCHEME_SHADOWS_STDLIB, got: {:?}",
        method_res.diagnostics
    );
}
