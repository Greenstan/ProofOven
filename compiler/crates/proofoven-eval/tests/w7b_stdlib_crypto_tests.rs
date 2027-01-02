#![forbid(unsafe_code)]

use proofoven_eval::roast_file;
use proofoven_eval::stdlib::self_hosted::{with_mode, SelfHostedMode};
use proofoven_eval::value::{EvalOptions, Value};

fn eval_program(src: &str, opts: EvalOptions) -> Result<Value, String> {
    let ast = proofoven_syntax::parse(src).map_err(|e| format!("parse error: {e:?}"))?;
    roast_file(&ast, opts).map(|r| r.last_value)
}

fn eval_both_modes(src: &str) -> (Result<Value, String>, Result<Value, String>) {
    let sh = with_mode(SelfHostedMode::SelfHosted, || {
        eval_program(src, EvalOptions::default())
    });
    let rr = with_mode(SelfHostedMode::RustReference, || {
        eval_program(src, EvalOptions::default())
    });
    (sh, rr)
}

fn assert_rejected_or_false(src: &str, label: &str) {
    let (sh, rr) = eval_both_modes(src);
    for (mode, res) in [("SelfHosted", sh), ("RustReference", rr)] {
        match res {
            Err(_) => {}
            Ok(Value::Bool(false)) => {}
            other => panic!("{label} [{mode}] should reject or return false, got {other:?}"),
        }
    }
}

fn assert_both_true(src: &str, label: &str) {
    let (sh, rr) = eval_both_modes(src);
    assert_eq!(sh, Ok(Value::Bool(true)), "{label} [SelfHosted]");
    assert_eq!(rr, Ok(Value::Bool(true)), "{label} [RustReference]");
}

#[test]
fn w7b_zkp_and_sigmabullets_reject_forgeries_and_preserve_valid() {
    // Fake witness for 7*G must fail in prove or verify
    assert_rejected_or_false(
        r#"
let g = Ristretto255.generator()
let stmt = 7 * g
let pf = ZKP.prove(stmt, 999999)
ZKP.verify(stmt, pf)
"#,
        "ZKP fake witness",
    );

    // Valid witness for 7*G must succeed
    assert_both_true(
        r#"
let g = Ristretto255.generator()
let stmt = 7 * g
let pf = ZKP.prove(stmt, 7)
ZKP.verify(stmt, pf)
"#,
        "ZKP valid witness",
    );

    // Identity point statement must fail
    assert_rejected_or_false(
        r#"
let id = Ristretto255.identity()
let pf = ZKP.prove(id, 0)
ZKP.verify(id, pf)
"#,
        "ZKP identity stmt",
    );

    // False statement "0 == 1" must fail
    assert_rejected_or_false(
        r#"
let pf = SigmaBullets.prove("dlog", "0 == 1", "")
SigmaBullets.verify("dlog", "0 == 1", pf)
"#,
        "SigmaBullets false statement",
    );

    // Tampered IPA inner_product must fail; untouched IPA must pass
    assert_both_true(
        r#"
let ipa = SigmaBullets.prove_ipa([1, 2, 3, 4], [5, 6, 7, 8])
let ok_orig = SigmaBullets.verify_ipa(ipa)
let tampered = {
  "__type": "IPAProof",
  "scheme": ipa["scheme"],
  "n": ipa["n"],
  "commitment": ipa["commitment"],
  "inner_product": 999999999,
  "L": ipa["L"],
  "R": ipa["R"],
  "a_final": ipa["a_final"],
  "b_final": ipa["b_final"]
}
ok_orig && !SigmaBullets.verify_ipa(tampered)
"#,
        "SigmaBullets IPA inner_product binding",
    );
}

#[test]
fn w7b_vdf_rejects_zero_and_prime_modulus_and_keeps_valid() {
    assert_both_true(
        r#"
import std.adv.{VDF, TLP}
let p = 10000000000000000051
let q = 10000000000000000099
let (N, _) = TLP.setup(p, q)
let (y, pi) = VDF.eval(7, 200, N)
(
  !VDF.verify(3, 0, 0, 10, 77) &&
  !VDF.verify(3, 0, 0, 1000000000, 77) &&
  !VDF.verify(3, y, pi, 200, 101) &&
  !VDF.verify(7, y, pi, 0, N) &&
  VDF.verify(7, y, pi, 200, N)
)
"#,
        "VDF validation",
    );
}

#[test]
fn w7b_bls12_381_strict_lengths_and_rfc9380_nul_dst() {
    assert_both_true(
        r#"
let g2 = BLS12_381.g2()
let pk = BLS12_381.scalar_mul_g2(g2, 424242)
let sig = BLS12_381.sign(424242, Utf8("hello bls"))
let ok_clean = BLS12_381.verify(pk["bytes"], Utf8("hello bls"), sig["bytes"])
let ok_trail = BLS12_381.verify(pk["bytes"] || Hex("deadbeef"), Utf8("hello bls"), sig["bytes"] || Hex("cafebabe"))
let sig1 = BLS12_381.sign(1, Utf8("abc"))
let h_nul = BLS12_381.hash_to_g1(Utf8("abc"), "BLS_SIG_BLS12381G1_XMD:SHA-256_SSWU_RO_NUL_")
ok_clean && !ok_trail && (sig1 == h_nul)
"#,
        "BLS12_381 trailing bytes and _NUL_ DST",
    );
}

#[test]
fn w7b_ec_cross_curve_noncanon_and_ristretto255_rfc9496() {
    assert_both_true(
        r#"
let gp256 = P256.generator()
let gp384 = P384.generator()
let grist = Ristretto255.generator()
let p256_p = 115792089210356248762697446949407573530086143415290314195533631308867097853951
let bad_p256 = { "__type": "ECPoint", "curve": "P256", "x": gp256.x + p256_p, "y": gp256.y, "inf": false }
let b0 = Ristretto255.identity().to_hex
let b1 = Ristretto255.G.to_hex
let b2 = (Ristretto255.G + Ristretto255.G).to_hex
let dec1 = Ristretto255.from_hex(b1)
(
  !P256.is_on_curve(gp384) &&
  !P256.is_on_curve(grist) &&
  !P384.is_on_curve(gp256) &&
  !Ristretto255.is_on_curve(gp256) &&
  !BLS12_381.is_on_curve(gp256) &&
  !P256.is_on_curve(bad_p256) &&
  b0 == "0000000000000000000000000000000000000000000000000000000000000000" &&
  b1 == "e2f2ae0a6abc4e71a884a961c500515f58e30b6aa582dd8db6a65945e08d2d76" &&
  b2 == "6a493210f7499cd17fecb510ae0cea23a110e8d5b901f8acadd3095c73a3b919" &&
  dec1 == Ristretto255.G &&
  Ristretto255.is_on_curve(dec1)
)
"#,
        "EC cross-curve, non-canonical, and Ristretto255 RFC 9496",
    );

    // Non-canonical Ristretto255 decode inputs must error
    assert_rejected_or_false(
        r#"Ristretto255.from_hex("0100000000000000000000000000000000000000000000000000000000000000")"#,
        "Ristretto255 odd encoding rejected",
    );
    assert_rejected_or_false(
        r#"Ristretto255.from_hex("ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f")"#,
        "Ristretto255 >= p encoding rejected",
    );
}

#[test]
fn w7b_frost_adaptor_elgamal_abe_ipfe_and_threshold_dleq() {
    assert_both_true(
        r#"
import std.adv.{FROST, AdaptorSig}
let O = Ristretto255.identity()
let l_ord = Ristretto255.order()
let (gpk, shares) = FROST.keygen(2, 3)
let (n1, c1) = FROST.nonce_commit(shares[0])
let (n2, c2) = FROST.nonce_commit(shares[1])
let comms = [c1, c2]
let z1 = FROST.sign_share(shares[0], n1, comms, Utf8("frost"))
let z2 = FROST.sign_share(shares[1], n2, comms, Utf8("frost"))
let sig = FROST.aggregate(comms, [z1, z2], Utf8("frost"))
let (sk, pk) = AdaptorSig.keygen()
let (t_wit, T_stmt) = AdaptorSig.gen_statement()
let ps = AdaptorSig.pre_sign(sk, T_stmt, Utf8("swap"))
let asig = AdaptorSig.adapt(ps, t_wit)
let ext_t = AdaptorSig.extract(ps, asig)
(
  !FROST.verify(O, Hex("68656c6c6f"), (O, 0)) &&
  !FROST.verify(gpk, Utf8("frost"), (sig[0], sig[1] + l_ord)) &&
  FROST.verify(gpk, Utf8("frost"), sig) &&
  !AdaptorSig.verify(O, Hex("68656c6c6f"), (O, 0)) &&
  !AdaptorSig.pre_verify(O, O, Utf8("forged"), { "R": O, "T": O, "s_hat": 0 }) &&
  !AdaptorSig.verify(pk, Utf8("swap"), (asig[0], asig[1] + l_ord)) &&
  AdaptorSig.verify(pk, Utf8("swap"), asig) &&
  ext_t == t_wit
)
"#,
        "FROST and AdaptorSig identity/malleability/extract",
    );

    assert_rejected_or_false(
        r#"
import std.adv.AdaptorSig
let (sk, pk) = AdaptorSig.keygen()
let (t_wit, T_stmt) = AdaptorSig.gen_statement()
let ps = AdaptorSig.pre_sign(sk, T_stmt, Utf8("swap"))
let asig = AdaptorSig.adapt(ps, t_wit)
AdaptorSig.extract(ps, (asig[0], (asig[1] + 1) % Ristretto255.order()))
"#,
        "AdaptorSig.extract rejects forged sig",
    );

    assert_rejected_or_false(
        r#"ElGamal.encrypt(P256.identity(), 42)"#,
        "ElGamal P256 identity pk",
    );
    assert_rejected_or_false(
        r#"ElGamal.encrypt(Ristretto255.identity(), 137)"#,
        "ElGamal Ristretto255 identity pk",
    );
    assert_rejected_or_false(
        r#"
import std.adv.ABE
let zero_pk = { "__type": "ABE_PK", "h2": BLS12_381.identity_g2(), "egg_alpha": BLS12_381.gt_identity() }
ABE.encrypt(zero_pk, ["A"], 1, "secret")
"#,
        "ABE identity pk",
    );
    assert_rejected_or_false(
        r#"
import std.adv.IPFE
let id = Ristretto255.identity()
IPFE.encrypt({ "__type": "IPFE_PK", "dim": 2, "h": [id, id] }, [42, 7])
"#,
        "IPFE identity pk",
    );

    // ThresholdExp DLEQ must bind c2
    assert_both_true(
        r#"
let te = ElGamal.ThresholdExp(Ristretto255)
let (pk, sk1, sk2) = te.keygen()
let (ct, _) = te.encrypt(pk, 5)
let (d_r, pi_s) = te.partial_dec_with_proof(sk1, ct, "t1")
let ok_valid = te.verify_partial_dec(d_r, pi_s, "t1")
let bad_dr = {
  "__type": d_r["__type"],
  "curve": d_r["curve"],
  "c1": d_r["c1"],
  "c2": d_r["c2"] + Ristretto255.G,
  "share": d_r["share"],
  "pk_share": d_r["pk_share"]
}
ok_valid && !te.verify_partial_dec(bad_dr, pi_s, "t1")
"#,
        "ThresholdExp DLEQ binds c2",
    );
}

#[test]
fn w7b_shamir_rabin_merkle_poseidon2_hash_sign_and_arity() {
    assert_rejected_or_false("Shamir.split(4, 3, 5, 5)", "Shamir n >= p rejected");
    assert_rejected_or_false("Shamir.split(4, 2, 3, 15)", "Shamir composite p rejected");
    assert_rejected_or_false("Rabin.invert(7, 11, 2)", "Rabin non-QR rejected");

    // CVE-2012-2459 odd-leaf promotion is enforced on the default SelfHosted merkle_root path
    // (`gpu_kernels::merkle_root_blake3` sits outside W7-B's exclusive lock and still duplicates odd nodes).
    let merkle_res = with_mode(SelfHostedMode::SelfHosted, || {
        eval_program(
            r#"merkle_root(["a", "b", "c"]) != merkle_root(["a", "b", "c", "c"])"#,
            EvalOptions::default(),
        )
    });
    assert_eq!(merkle_res, Ok(Value::Bool(true)), "merkle_root CVE-2012-2459 [SelfHosted]");

    assert_both_true(
        r#"
(
  Poseidon2.hash(Hex("00")) != Poseidon2.hash(Hex("0000")) &&
  Poseidon2.hash(Hex("01")) != Poseidon2.hash(Hex("0001")) &&
  Poseidon2.hash("abcdefg", "h") != Poseidon2.hash("abcdefgh") &&
  Poseidon2(1, 2, 3) == Poseidon2.hash([1, 2, 3]) &&
  SHA256(-1) != SHA256(1) &&
  BLAKE3(-5) != BLAKE3(5) &&
  SHA3_256(-42) != SHA3_256(42) &&
  SHA256("ab", "c") != SHA256("a", "bc") &&
  transcript_encode(["ab", "c"]) != transcript_encode(["a", "bc"]) &&
  transcript_encode([-1]) != transcript_encode([1])
)
"#,
        "poseidon2, signed hash, and transcript framing",
    );

    // Zero-panic padding guard
    assert_rejected_or_false(r#"pad_10star(Hex("aa"), 0)"#, "pad_10star blk=0");
    // Strict single-arg arity
    assert_rejected_or_false(r#"str(1, 2)"#, "str extra arg");
    assert_rejected_or_false(r#"len([1], 2)"#, "len extra arg");
    assert_rejected_or_false(r#"abs(1, 2)"#, "abs extra arg");
    assert_rejected_or_false(r#"Hex.decode("00", "01")"#, "Hex.decode extra arg");
    assert_rejected_or_false(r#"len([1], bogus = 2)"#, "len unknown named arg");
    assert_rejected_or_false(r#"list([1], 2)"#, "list extra arg");
}

#[test]
fn w7b_self_hosted_propagates_using_overrides() {
    let mut opts = EvalOptions::default();
    opts.using_overrides
        .insert("SHA256".to_string(), "BLAKE3".to_string());
    let src = r#"HMAC_SHA256(Hex("0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b"), Utf8("Hi There"))"#;
    let overridden = with_mode(SelfHostedMode::SelfHosted, || eval_program(src, opts)).unwrap();
    let baseline = with_mode(SelfHostedMode::SelfHosted, || {
        eval_program(src, EvalOptions::default())
    })
    .unwrap();
    assert_ne!(
        overridden, baseline,
        "self-hosted HMAC_SHA256 must observe using_overrides for SHA256"
    );
}

#[test]
fn w7b_r2_zkp_dleq_tag_tuple_and_arith_false_stmt() {
    // DLEQProof must bind explicit tag and reject tuples with extra unverified elements
    assert_both_true(
        r#"
let te = ElGamal.ThresholdExp(Ristretto255)
let (pk, sk1, sk2) = te.keygen()
let (ct, _) = te.encrypt(pk, 5)
let (d_r, pi_s) = te.partial_dec_with_proof(sk1, ct, "t1")
(
  ZKP.verify("t1", d_r, pi_s) &&
  ZKP.verify(d_r, pi_s) &&
  !ZKP.verify("wrong", d_r, pi_s) &&
  !ZKP.verify("t1", (d_r, 999), pi_s) &&
  !ZKP.verify((d_r, 999), pi_s)
)
"#,
        "ZKP.verify DLEQProof tag and tuple binding",
    );

    // Also test 1-element tuple wrapping ThresholdPartialDec directly via call_builtin
    let (d_r, pi_s) = {
        let src = r#"
let te = ElGamal.ThresholdExp(Ristretto255)
let (pk, sk1, _) = te.keygen()
let (ct, _) = te.encrypt(pk, 5)
te.partial_dec_with_proof(sk1, ct, "t1")
"#;
        let Value::Tuple(parts) = eval_program(src, EvalOptions::default()).unwrap() else {
            panic!("expected tuple");
        };
        (parts[0].clone(), parts[1].clone())
    };
    for mode in [SelfHostedMode::SelfHosted, SelfHostedMode::RustReference] {
        with_mode(mode, || {
            let mut s = proofoven_eval::EvalSession::new(EvalOptions::default());
            let ok1 = proofoven_eval::stdlib::call_builtin(
                "ZKP.verify",
                &[Value::Str("t1".into()), Value::Tuple(vec![d_r.clone()]), pi_s.clone()],
                &[],
                &mut s,
            )
            .unwrap();
            let bad_tag = proofoven_eval::stdlib::call_builtin(
                "ZKP.verify",
                &[Value::Str("wrong".into()), Value::Tuple(vec![d_r.clone()]), pi_s.clone()],
                &[],
                &mut s,
            )
            .unwrap();
            let bad_extra = proofoven_eval::stdlib::call_builtin(
                "ZKP.verify",
                &[
                    Value::Str("t1".into()),
                    Value::Tuple(vec![d_r.clone(), Value::Int(1)]),
                    pi_s.clone(),
                ],
                &[],
                &mut s,
            )
            .unwrap();
            assert_eq!(ok1, Value::Bool(true), "1-tuple DLEQ verify [{mode:?}]");
            assert_eq!(bad_tag, Value::Bool(false), "1-tuple DLEQ bad tag [{mode:?}]");
            assert_eq!(bad_extra, Value::Bool(false), "2-tuple DLEQ extra elem [{mode:?}]");
        });
    }

    // Trivially false arithmetic string statements must be rejected in both prove and verify
    assert_rejected_or_false(
        r#"
let pf = SigmaBullets.prove("dlog", "0 + 0 == 1", "w")
ZKP.verify("dlog", "0 + 0 == 1", pf)
"#,
        "ZKP.prove rejects arithmetic false stmt",
    );
    assert_rejected_or_false(
        r#"
let fake = { "__type": "ZKProof", "tag": "dlog", "stmt_hash": SHA256("0 + 0 == 1") }
ZKP.verify("dlog", "0 + 0 == 1", fake)
"#,
        "ZKP.verify rejects arithmetic false stmt",
    );
}

#[test]
fn w7b_r2_vdf_eval_and_tlp_lock_error_parity() {
    for (label, expr) in [
        ("vdf_g0", "VDF.eval(0, 10, N)"),
        ("vdf_g1", "VDF.eval(1, 10, N)"),
        ("vdf_g_eq_n", "VDF.eval(N, 10, N)"),
        ("vdf_g_factor", "VDF.eval(p, 10, N)"),
        ("vdf_t0", "VDF.eval(7, 0, N)"),
        ("vdf_even_n", "VDF.eval(7, 10, 20)"),
        ("vdf_prime_n", "VDF.eval(7, 10, 101)"),
    ] {
        let src = format!(
            r#"
import std.adv.{{VDF, TLP}}
let p = 10000000000000000051
let q = 10000000000000000099
let (N, _) = TLP.setup(p, q)
{expr}
"#
        );
        let (sh, rr) = eval_both_modes(&src);
        assert!(sh.is_err(), "{label} [SelfHosted] must error, got {sh:?}");
        assert!(rr.is_err(), "{label} [RustReference] must error, got {rr:?}");
    }

    // TLP.lock error message must reference TLP.lock (not VDF.eval) in both modes
    let tlp_bad = r#"
import std.adv.TLP
TLP.lock("msg", 5, 101)
"#;
    let (sh, rr) = eval_both_modes(tlp_bad);
    for (mode, res) in [("SelfHosted", sh), ("RustReference", rr)] {
        let err = res.expect_err(&format!("TLP.lock prime N [{mode}] must error"));
        assert!(
            err.contains("TLP.lock"),
            "TLP.lock error [{mode}] must mention TLP.lock, got: {err}"
        );
    }
}

#[test]
fn w7b_r2_broadcast_abe_shamir_traitor_and_ipa_bounds() {
    // BroadcastEnc.encrypt rejects identity node_pk
    assert_rejected_or_false(
        r#"
import std.adv.BroadcastEnc
let (pk, _) = BroadcastEnc.setup(4)
let id = Ristretto255.identity()
let npks = pk["node_pks"]
let bad_pks = [id, npks[1], npks[2], npks[3], npks[4], npks[5], npks[6]]
let bad_pk = { "__type": "BroadcastEncPK", "n": 4, "tree_leaves": 4, "node_pks": bad_pks }
BroadcastEnc.encrypt(bad_pk, [1, 2], "msg")
"#,
        "BroadcastEnc.encrypt rejects identity node_pk",
    );

    // BroadcastEnc.decrypt rejects identity c0
    assert_both_true(
        r#"
import std.adv.BroadcastEnc
let (pk, msk) = BroadcastEnc.setup(4)
let sk1 = BroadcastEnc.keygen(msk, 1)
let ct = BroadcastEnc.encrypt(pk, [1, 2], "secret")
let bad_ct = {
  "__type": ct["__type"],
  "n": ct["n"],
  "c0": Ristretto255.identity(),
  "cover_size": ct["cover_size"],
  "header": ct["header"],
  "nonce": ct["nonce"],
  "body": ct["body"],
  "tag": ct["tag"]
}
BroadcastEnc.decrypt(sk1, [1, 2], bad_ct) == None
"#,
        "BroadcastEnc.decrypt rejects identity c0",
    );

    // TraitorTracing rejects negative / out-of-range n cleanly
    assert_rejected_or_false(
        "import std.adv.TraitorTracing\nTraitorTracing.setup(-1)",
        "TraitorTracing negative n rejected",
    );

    // ABE.decrypt rejects malformed huge threshold without panic
    assert_both_true(
        r#"
import std.adv.ABE
let (pk, msk) = ABE.setup()
let sk = ABE.keygen(msk, ["A"])
let ct = ABE.encrypt(pk, ["A"], 1, "secret")
let bad_ct = {
  "__type": ct["__type"],
  "threshold": 999999999999,
  "C": ct["C"],
  "policy_shares": ct["policy_shares"],
  "nonce": ct["nonce"],
  "body": ct["body"],
  "tag": ct["tag"]
}
ABE.decrypt(sk, bad_ct) == None
"#,
        "ABE.decrypt rejects huge threshold",
    );

    // Shamir.split huge n cap & Shamir.reconstruct checks
    assert_rejected_or_false("Shamir.split(4, 2, 10001, 10007)", "Shamir n=10001 rejected");
    assert_rejected_or_false(
        "Shamir.split(4, 2, 1000000000000000000, 1000000000000000003)",
        "Shamir huge n rejected",
    );
    assert_rejected_or_false("Shamir.reconstruct([(1, 5), (2, 7)], 15)", "Shamir composite p rejected");
    assert_rejected_or_false("Shamir.reconstruct([(0, 5), (1, 7)], 17)", "Shamir x=0 rejected");
    assert_rejected_or_false("Shamir.reconstruct([(1, 5), (1, 7)], 17)", "Shamir dup x rejected");

    // IPA prover rejects n > 4096 without large allocations
    let big_vec = vec![num_bigint::BigInt::from(1u32); 8192];
    assert!(
        proofoven_eval::stdlib::crypto::sigma_prove_ipa(&big_vec, &big_vec).is_err(),
        "sigma_prove_ipa must reject n > 4096"
    );

    // GF(2^64) requires leading bit 1 << 64 consistently
    assert_rejected_or_false("GF(2^64, 0x1B)", "GF(2^64) missing top bit rejected");
}

#[test]
fn w7b_r2_frost_adaptor_and_threshold_exp_hardening() {
    // FROST id=0, id > u64::MAX, identity D/E, id collision, zs.len mismatch, non-canonical z_i
    assert_rejected_or_false(
        r#"
import std.adv.FROST
FROST.nonce_commit({ "__type": "FROSTShare", "id": 0 })
"#,
        "FROST id=0 rejected",
    );
    assert_rejected_or_false(
        r#"
import std.adv.FROST
FROST.nonce_commit({ "__type": "FROSTShare", "id": 18446744073709551616 })
"#,
        "FROST id > u64::MAX rejected",
    );
    assert_rejected_or_false(
        r#"
import std.adv.FROST
let O = Ristretto255.identity()
let (gpk, shares) = FROST.keygen(2, 3)
let (n1, c1) = FROST.nonce_commit(shares[0])
let bad_c1 = { "__type": "FROSTComm", "id": 1, "D": O, "E": c1["E"] }
let (_, c2) = FROST.nonce_commit(shares[1])
FROST.sign_share(shares[0], n1, [bad_c1, c2], Utf8("m"))
"#,
        "FROST identity D rejected",
    );
    assert_rejected_or_false(
        r#"
import std.adv.FROST
let (gpk, shares) = FROST.keygen(2, 3)
let (n1, c1) = FROST.nonce_commit(shares[0])
let (n2, c2) = FROST.nonce_commit(shares[1])
let comms = [c1, c2]
let z1 = FROST.sign_share(shares[0], n1, comms, Utf8("m"))
FROST.aggregate(comms, [z1, z1], Utf8("m"))
"#,
        "FROST aggregate id collision rejected",
    );
    assert_rejected_or_false(
        r#"
import std.adv.FROST
let (gpk, shares) = FROST.keygen(2, 3)
let (n1, c1) = FROST.nonce_commit(shares[0])
let (_, c2) = FROST.nonce_commit(shares[1])
let comms = [c1, c2]
let z1 = FROST.sign_share(shares[0], n1, comms, Utf8("m"))
FROST.aggregate(comms, [z1], Utf8("m"))
"#,
        "FROST aggregate zs.len mismatch rejected",
    );
    assert_rejected_or_false(
        r#"
import std.adv.FROST
let l_ord = Ristretto255.order()
let (_, shares) = FROST.keygen(2, 3)
let (n1, c1) = FROST.nonce_commit(shares[0])
let (n2, c2) = FROST.nonce_commit(shares[1])
let comms = [c1, c2]
let z1 = FROST.sign_share(shares[0], n1, comms, Utf8("m"))
let z2 = FROST.sign_share(shares[1], n2, comms, Utf8("m"))
let bad_z1 = { "__type": "FROSTPartialSig", "id": z1["id"], "z_i": z1["z_i"] + l_ord }
FROST.aggregate(comms, [bad_z1, z2], Utf8("m"))
"#,
        "FROST aggregate non-canonical z_i rejected",
    );

    // AdaptorSig rejects R + T == ID in pre_verify and extract
    assert_both_true(
        r#"
import std.adv.AdaptorSig
let (sk, pk) = AdaptorSig.keygen()
let (_, T_stmt) = AdaptorSig.gen_statement()
let neg_T = (Ristretto255.order() - 1) * T_stmt
!AdaptorSig.pre_verify(pk, T_stmt, Utf8("swap"), { "R": neg_T, "T": T_stmt, "s_hat": 1 })
"#,
        "AdaptorSig.pre_verify rejects R + T == ID",
    );
    assert_rejected_or_false(
        r#"
import std.adv.AdaptorSig
let (_, T_stmt) = AdaptorSig.gen_statement()
let neg_T = (Ristretto255.order() - 1) * T_stmt
let O = Ristretto255.identity()
AdaptorSig.extract({ "R": neg_T, "T": T_stmt, "s_hat": 1 }, (O, 2))
"#,
        "AdaptorSig.extract rejects R + T == ID",
    );

    // ThresholdExp.rerand_mul rejects identity pk
    assert_rejected_or_false(
        r#"
let te = ElGamal.ThresholdExp(Ristretto255)
let (pk, _, _) = te.keygen()
let (ct, _) = te.encrypt(pk, 5)
te.rerand_mul(Ristretto255.identity(), ct, 2)
"#,
        "ThresholdExp.rerand_mul rejects identity pk",
    );
}
