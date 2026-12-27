use proofoven_eval::{
    lookup_primitive_meta, roast_file, EvalOptions, SecurityStatus, Value,
};
use proofoven_syntax::parse;
use std::collections::BTreeMap;

fn parse_ok(src: &str) -> proofoven_syntax::SourceFile {
    parse(src).unwrap_or_else(|errs| panic!("parse errors: {errs:?}"))
}

fn eval_val(src: &str, opts: EvalOptions) -> Value {
    let ast = parse_ok(src);
    roast_file(&ast, opts)
        .unwrap_or_else(|e| panic!("eval failed: {e}"))
        .last_value
}

// ============================================================================
// 0. Imports (`import std.adv.*`, `std.adv.X`, and direct globals) + Metadata
// ============================================================================

#[test]
fn test_std_adv_imports_and_primitive_meta() {
    let src = r#"
import std.adv.TraitorTracing
import std.adv.{BroadcastEnc, IPFE, ABE, PuncturedPRF, iO, VDF, TLP, FROST, AdaptorSig, PathORAM}

let (pk_tt, msk_tt) = TraitorTracing.setup(4)
let (pk_bc, msk_bc) = std.adv.BroadcastEnc.setup(4)
let k_prf = PuncturedPRF.keygen()
let y_prf = std.adv.PuncturedPRF.eval(k_prf, "hello")
assert(len(y_prf) == 32)
assert(pk_tt.n == 4)
assert(pk_bc.n == 4)
true
"#;
    assert_eq!(eval_val(src, EvalOptions::default()), Value::Bool(true));

    let expected = [
        ("TraitorTracing", SecurityStatus::Secure),
        ("BroadcastEnc", SecurityStatus::Secure),
        ("IPFE", SecurityStatus::Secure),
        ("ABE", SecurityStatus::Secure),
        ("PuncturedPRF", SecurityStatus::Secure),
        ("iO", SecurityStatus::Theoretical),
        ("VDF", SecurityStatus::Secure),
        ("TLP", SecurityStatus::Secure),
        ("FROST", SecurityStatus::Secure),
        ("AdaptorSig", SecurityStatus::Secure),
        ("PathORAM", SecurityStatus::Secure),
    ];
    for (id, expected_status) in expected {
        let meta = lookup_primitive_meta(id).unwrap_or_else(|| panic!("missing meta for {id}"));
        assert_eq!(meta.namespace, "std.adv");
        assert_eq!(meta.status, expected_status);
        let qualified = format!("std.adv.{id}");
        assert_eq!(lookup_primitive_meta(&qualified), Some(meta));
    }
}

// ============================================================================
// 1. TraitorTracing (PLBE Index-Hiding & Binary-Search Collusion Tracing)
// ============================================================================

#[test]
fn test_traitor_tracing_plbe_and_collusion_recovery() {
    let src = r#"
import std.adv.TraitorTracing

let (pk, msk) = TraitorTracing.setup(12)
let sk1  = TraitorTracing.keygen(msk, 1)
let sk4  = TraitorTracing.keygen(msk, 4)
let sk7  = TraitorTracing.keygen(msk, 7)
let sk10 = TraitorTracing.keygen(msk, 10)
let sk12 = TraitorTracing.keygen(msk, 12)

// Normal broadcast encryption: all users 1..=12 decrypt
let ct_all = TraitorTracing.encrypt(pk, "vip-stream-key")
assert(TraitorTracing.decrypt(sk1, ct_all) == "vip-stream-key")
assert(TraitorTracing.decrypt(sk7, ct_all) == "vip-stream-key")
assert(TraitorTracing.decrypt(sk12, ct_all) == "vip-stream-key")

// PLBE index-hiding cutoff=7: users >= 7 decrypt, users < 7 fail (return None)
let ct_cut = TraitorTracing.encrypt_index(pk, "probe-payload", 7)
assert(TraitorTracing.decrypt(sk1, ct_cut) == None)
assert(TraitorTracing.decrypt(sk4, ct_cut) == None)
assert(TraitorTracing.decrypt(sk7, ct_cut) == "probe-payload")
assert(TraitorTracing.decrypt(sk10, ct_cut) == "probe-payload")
assert(TraitorTracing.decrypt(sk12, ct_cut) == "probe-payload")

// Cutoff n+1 = 13: nobody can decrypt
let ct_none = TraitorTracing.encrypt_index(pk, "unreachable", 13)
assert(TraitorTracing.decrypt(sk12, ct_none) == None)

// Trace a single traitor (user 4)
let single_caught = TraitorTracing.trace_keys(pk, msk, [sk4])
assert(single_caught == 4)

// Trace a colluding coalition {4, 7, 10}: guaranteed to catch a traitor in {4, 7, 10}
let colluder_caught = TraitorTracing.trace_keys(pk, msk, [sk4, sk10, sk7])
assert(colluder_caught in {4, 7, 10})
assert(colluder_caught == 10)

// Empty coalition returns None
assert(TraitorTracing.trace_keys(pk, msk, []) == None)

ct_cut
"#;
    let ct_cut = eval_val(src, EvalOptions::default());
    // Ensure PLBE index-hiding: ciphertext does NOT leak cutoff_i as a plaintext field
    let Value::Map(cm) = ct_cut else {
        panic!("expected TraitorTracingCT map");
    };
    assert!(
        !cm.contains_key("cutoff") && !cm.contains_key("cutoff_i"),
        "PLBE ciphertext must not store cutoff index in the clear"
    );
}

// ============================================================================
// 2. BroadcastEnc (Complete Subtree Subset-Cover Broadcast Encryption)
// ============================================================================

#[test]
fn test_broadcast_enc_subset_cover_and_revocation() {
    let src = r#"
import std.adv.BroadcastEnc

let (pk, msk) = BroadcastEnc.setup(16)
let sk1  = BroadcastEnc.keygen(msk, 1)
let sk5  = BroadcastEnc.keygen(msk, 5)
let sk9  = BroadcastEnc.keygen(msk, 9)
let sk14 = BroadcastEnc.keygen(msk, 14)

// Revoke users {5, 14}: authorize 14 out of 16 users
let authorized = [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16]
let ct = BroadcastEnc.encrypt(pk, authorized, "classified-broadcast")

// Complete Subtree cover size is strictly sublinear (much smaller than 14 recipients)
assert(ct.cover_size < len(authorized))

// Authorized users decrypt exact message
assert(BroadcastEnc.decrypt(sk1, authorized, ct) == "classified-broadcast")
assert(BroadcastEnc.decrypt(sk9, authorized, ct) == "classified-broadcast")

// Revoked users MUST fail cleanly (return None)
assert(BroadcastEnc.decrypt(sk5, authorized, ct) == None)
assert(BroadcastEnc.decrypt(sk14, authorized, ct) == None)

// Forged recipient set passed to decrypt fails AAD authentication
let forged_set = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16]
assert(BroadcastEnc.decrypt(sk5, forged_set, ct) == None)
assert(BroadcastEnc.decrypt(sk1, forged_set, ct) == None)

// Bytes and Int payloads also round-trip with exact types
let raw = Hex.decode("deadbeefcafe")
let ct_bytes = BroadcastEnc.encrypt(pk, {1, 9}, raw)
assert(BroadcastEnc.decrypt(sk1, {1, 9}, ct_bytes) == raw)
assert(BroadcastEnc.decrypt(sk5, {1, 9}, ct_bytes) == None)

true
"#;
    assert_eq!(eval_val(src, EvalOptions::default()), Value::Bool(true));
}

// ============================================================================
// 3. IPFE (ABDP15 DDH Inner-Product Functional Encryption + BSGS)
// ============================================================================

#[test]
fn test_ipfe_abdp15_exact_inner_products() {
    let src = r#"
import std.adv.IPFE

let (pk, msk) = IPFE.setup(4)
let x = [12, -35, 100, 7]
let y1 = [3, 2, 5, -1]
let y2 = [-10, -20, -30, -40]
let y_zero = [0, 0, 0, 0]

let ct = IPFE.encrypt(pk, x)
let sk1 = IPFE.keygen(msk, y1)
let sk2 = IPFE.keygen(msk, y2)
let sk0 = IPFE.keygen(msk, y_zero)

// <x, y1> = 36 - 70 + 500 - 7 = 459
assert(IPFE.decrypt(sk1, ct) == 459)
// <x, y2> = -120 + 700 - 3000 - 280 = -2700
assert(IPFE.decrypt(sk2, ct) == -2700)
// <x, 0> = 0
assert(IPFE.decrypt(sk0, ct) == 0)

// Large bounded positive and negative inner products near +/- 100_000
let (pk2, msk2) = IPFE.setup(2)
let ct_big = IPFE.encrypt(pk2, [500, -499])
let sk_pos = IPFE.keygen(msk2, [200, 0])
let sk_neg = IPFE.keygen(msk2, [0, 200])
assert(IPFE.decrypt(sk_pos, ct_big) == 100000)
assert(IPFE.decrypt(sk_neg, ct_big) == -99800)

true
"#;
    assert_eq!(eval_val(src, EvalOptions::default()), Value::Bool(true));
}

// ============================================================================
// 4. ABE (BLS12-381 Threshold CP-ABE + Genuine Collusion Resistance)
// ============================================================================

#[test]
fn test_abe_threshold_policy_and_collusion_resistance() {
    let src = r#"
import std.adv.ABE

let (pk, msk) = ABE.setup()
let sk_alice = ABE.keygen(msk, ["role:eng", "clearance:ts", "org:core"])
let sk_bob   = ABE.keygen(msk, ["role:eng"])
let sk_carol = ABE.keygen(msk, ["clearance:ts"])

let policy = ["role:eng", "clearance:ts", "org:core"]
let ct = ABE.encrypt(pk, policy, 2, "launch-codes-42")

// Alice satisfies 3 >= 2 attributes -> decrypts exact plaintext
assert(ABE.decrypt(sk_alice, ct) == "launch-codes-42")

// Bob (1 attr) and Carol (1 attr) individually fail threshold 2 -> None
assert(ABE.decrypt(sk_bob, ct) == None)
assert(ABE.decrypt(sk_carol, ct) == None)

(sk_bob, sk_carol, ct)
"#;
    let res = eval_val(src, EvalOptions::default());
    let Value::Tuple(items) = res else {
        panic!("expected tuple (sk_bob, sk_carol, ct)");
    };
    let (sk_bob, sk_carol, ct) = (&items[0], &items[1], &items[2]);

    // Real cryptographic collusion test:
    // Merge Bob's attribute key ("role:eng", randomized by r_bob) and Carol's attribute key
    // ("clearance:ts", randomized by r_carol != r_bob) into a forged key using Bob's D.
    // Because r_bob != r_carol, the BLS12-381 pairing cancellation MUST mathematically fail!
    let Value::Map(bob_m) = sk_bob else {
        panic!("expected sk_bob map");
    };
    let Value::Map(carol_m) = sk_carol else {
        panic!("expected sk_carol map");
    };
    let Value::Map(bob_ak) = bob_m.get("attr_keys").unwrap() else {
        panic!("expected bob attr_keys");
    };
    let Value::Map(carol_ak) = carol_m.get("attr_keys").unwrap() else {
        panic!("expected carol attr_keys");
    };

    let mut merged_ak = BTreeMap::new();
    for (k, v) in bob_ak {
        merged_ak.insert(k.clone(), v.clone());
    }
    for (k, v) in carol_ak {
        merged_ak.insert(k.clone(), v.clone());
    }
    let mut forged_sk = bob_m.clone();
    forged_sk.insert("attr_keys".to_string(), Value::Map(merged_ak));

    let mut session = proofoven_eval::EvalSession::new(EvalOptions::default());
    let dec = proofoven_eval::stdlib::call_builtin(
        "ABE.decrypt",
        &[Value::Map(forged_sk), ct.clone()],
        &[],
        &mut session,
    )
    .expect("ABE.decrypt call should not panic");
    assert_eq!(
        dec,
        Value::Unit,
        "Colluding ABE keys from Bob and Carol MUST fail BLS12-381 pairing decryption!"
    );
}

// ============================================================================
// 5. PuncturedPRF (GGM Binary-Tree Copath) & iO (Circuit Equiv + SW-PKE)
// ============================================================================

#[test]
fn test_punctured_prf_ggm_and_io_model() {
    let src = r#"
import std.adv.{PuncturedPRF, iO}

let k = PuncturedPRF.keygen()
let x_star = "secret-challenge-point"
let y_star = PuncturedPRF.eval(k, x_star)
assert(len(y_star) == 32)

let kp = PuncturedPRF.puncture(k, x_star)
assert(kp.depth == 128)
assert(len(kp.copath) == 128)

// Punctured key MUST reject at x_star
assert(PuncturedPRF.eval_punctured(kp, x_star) == None)

// Punctured key MUST match full PRF bit-for-bit on every x != x_star
for i in range(0, 20) {
    assert(PuncturedPRF.eval_punctured(kp, i) == PuncturedPRF.eval(k, i))
}
assert(PuncturedPRF.eval_punctured(kp, "other-a") == PuncturedPRF.eval(k, "other-a"))
assert(PuncturedPRF.eval_punctured(kp, "other-b") == PuncturedPRF.eval(k, "other-b"))

// iO circuit obfuscation and functional equivalence
let c0 = [(0, 1), (1, 0), (2, 1), (3, 0)]
let c1 = [1, 0, 1, 0]
let c_diff = [1, 0, 0, 0]
let obf0 = iO.obfuscate("parity-v1", c0)
let obf1 = iO.obfuscate("parity-v2", c1)
let obf_diff = iO.obfuscate("broken", c_diff)

assert(iO.eval(obf0, 0) == 1)
assert(iO.eval(obf0, 1) == 0)
assert(iO.check_equiv(obf0, obf1, [0, 1, 2, 3]))
assert(!iO.check_equiv(obf0, obf_diff, [0, 1, 2, 3]))

// Sahai-Waters PKE helper
let (sw_pk, sw_sk) = iO.sw_pke_keygen()
let (sw_pk2, sw_sk2) = iO.sw_pke_keygen()
let sw_ct = iO.sw_pke_encrypt(sw_pk, "sahai-waters-msg")
assert(iO.sw_pke_decrypt(sw_sk, sw_ct) == "sahai-waters-msg")
assert(iO.sw_pke_decrypt(sw_sk2, sw_ct) == None)

(k, y_star, kp)
"#;
    let res = eval_val(src, EvalOptions::default());
    let Value::Tuple(items) = res else {
        panic!("expected tuple");
    };
    let k_bytes = items[0].as_bytes().unwrap();
    let y_star_bytes = items[1].as_bytes().unwrap();
    let Value::Map(kp_map) = &items[2] else {
        panic!("expected punctured key map");
    };
    let Value::List(copath) = kp_map.get("copath").unwrap() else {
        panic!("expected copath list");
    };
    for node in copath {
        let nb = node.as_bytes().unwrap();
        assert_ne!(nb, k_bytes, "copath must never contain root key");
        assert_ne!(nb, y_star_bytes, "copath must never contain leaf at x_star");
    }
}

// ============================================================================
// 6. VDF (Wesolowski 2019) & TLP (RSW 1996 Time-Lock Puzzle)
// ============================================================================

#[test]
fn test_wesolowski_vdf_and_rsw_tlp() {
    let src = r#"
import std.adv.{VDF, TLP}

// Two 64-bit primes -> 128-bit RSA modulus N for fast rigorous testing
let p = 10000000000000000051
let q = 10000000000000000099
let (N, phi_N) = TLP.setup(p, q)
assert(N == p * q)
assert(phi_N == (p - 1) * (q - 1))

// Wesolowski VDF: sequential eval + O(log T) verify
let g = 7
let T = 500
let (y, pi) = VDF.eval(g, T, N)
assert(VDF.verify(g, y, pi, T, N))

// Verify challenge prime l is a genuine prime
let l = VDF.challenge_prime(g, y, T)
assert(is_prime(l))

// Forged proof, forged output, wrong T, wrong g MUST be rejected
assert(!VDF.verify(g, y, (pi + 1) % N, T, N))
assert(!VDF.verify(g, (y + 1) % N, pi, T, N))
assert(!VDF.verify(g, y, pi, T + 1, N))
assert(!VDF.verify(g + 1, y, pi, T, N))
assert(!VDF.verify(g, y, -1, T, N))

// Verify VDF output matches Euler shortcut g^(2^T mod phi_N) mod N
let e_fast = mod_pow(2, T, phi_N)
assert(y == mod_pow(g, e_fast, N))

// RSW Time-Lock Puzzle: sequential unlock == fast trapdoor unlock
let (a, c_enc) = TLP.lock("sealed-auction-bid-999", 250, N)
let pt_seq  = TLP.unlock(a, c_enc, 250, N)
let pt_fast = TLP.trapdoor_unlock(a, c_enc, 250, N, phi_N)
assert(pt_seq == "sealed-auction-bid-999")
assert(pt_fast == "sealed-auction-bid-999")

// Wrong T or wrong trapdoor fails cleanly (None)
assert(TLP.unlock(a, c_enc, 249, N) == None)
assert(TLP.trapdoor_unlock(a, c_enc, 250, N, phi_N - 2) == None)

true
"#;
    assert_eq!(eval_val(src, EvalOptions::default()), Value::Bool(true));
}

// ============================================================================
// 7. FROST (2-Round Threshold Schnorr) & AdaptorSig (Witness Extraction)
// ============================================================================

#[test]
fn test_frost_threshold_schnorr_and_adaptor_signatures() {
    let src = r#"
import std.adv.{FROST, AdaptorSig}

// 3-of-5 FROST threshold signature
let (gpk, shares) = FROST.keygen(3, 5)
let s1 = shares[0]
let s3 = shares[2]
let s5 = shares[4]

let (n1, c1) = FROST.nonce_commit(s1)
let (n3, c3) = FROST.nonce_commit(s3)
let (n5, c5) = FROST.nonce_commit(s5)

let comms = [c5, c1, c3]
let msg = "approve-treasury-tx-0x99"

let z1 = FROST.sign_share(s1, n1, comms, msg)
let z3 = FROST.sign_share(s3, n3, comms, msg)
let z5 = FROST.sign_share(s5, n5, comms, msg)

let sig = FROST.aggregate(comms, [z1, z3, z5], msg)
assert(FROST.verify(gpk, msg, sig))

// Negative FROST checks: wrong message, tampered sig, insufficient (< t) signers
assert(!FROST.verify(gpk, "wrong-msg", sig))
let (R, z) = sig
assert(!FROST.verify(gpk, msg, (R, z + 1)))

// Only 2 signers (< threshold 3) MUST fail verification
let (na, ca) = FROST.nonce_commit(s1)
let (nb, cb) = FROST.nonce_commit(s3)
let comms2 = [ca, cb]
let za = FROST.sign_share(s1, na, comms2, msg)
let zb = FROST.sign_share(s3, nb, comms2, msg)
let sig_under = FROST.aggregate(comms2, [za, zb], msg)
assert(!FROST.verify(gpk, msg, sig_under))

// Schnorr Adaptor Signatures + Exact Witness Extraction
let (sk, pk) = AdaptorSig.keygen()
let (witness_t, stmt_T) = AdaptorSig.gen_statement()
let (_, wrong_T) = AdaptorSig.gen_statement()
let swap_msg = "atomic-swap-htlc-replacement"

let pre_sig = AdaptorSig.pre_sign(sk, stmt_T, swap_msg)
assert(AdaptorSig.pre_verify(pk, stmt_T, swap_msg, pre_sig))
assert(!AdaptorSig.pre_verify(pk, wrong_T, swap_msg, pre_sig))
assert(!AdaptorSig.pre_verify(pk, stmt_T, "other-msg", pre_sig))

// Adapt with valid witness t -> valid standard Schnorr signature
let full_sig = AdaptorSig.adapt(pre_sig, witness_t)
assert(AdaptorSig.verify(pk, swap_msg, full_sig))
assert(!AdaptorSig.verify(pk, "other-msg", full_sig))

// Adapting with wrong witness fails verification
let bad_sig = AdaptorSig.adapt(pre_sig, witness_t + 1)
assert(!AdaptorSig.verify(pk, swap_msg, bad_sig))

// Extract recovers exact scalar witness t
let extracted_t = AdaptorSig.extract(pre_sig, full_sig)
assert(extracted_t == witness_t)

true
"#;
    assert_eq!(eval_val(src, EvalOptions::default()), Value::Bool(true));
}

// ============================================================================
// 8. PathORAM (Binary-Tree Eviction, Integrity & Position-Map Remapping)
// ============================================================================

#[test]
fn test_path_oram_integrity_remapping_and_bounded_stash() {
    let src = r#"
import std.adv.PathORAM

let st = PathORAM.init(32, 4)
assert(st.height == 5)
assert(st.num_leaves == 32)

// Write distinct values into all 32 blocks
for i in range(0, 32) {
    let (st2, wr_val, path, stash_sz) = PathORAM.access(st, "write", i, i * 100 + 7)
    st = st2
    assert(wr_val == i * 100 + 7)
    assert(len(path) == 6)
    assert(path[0] == 1)
    assert(stash_sz < 32)
}

// Read back every block and verify exact integrity
for i in range(0, 32) {
    let (st2, rd_val, path, stash_sz) = PathORAM.access(st, "read", i, 0)
    st = st2
    assert(rd_val == i * 100 + 7)
    assert(len(path) == 6)
    assert(stash_sz < 32)
}

// Overwrite block 5 and read it 12 times: value stays exact AND leaf paths remap!
let (st_w, _, _, _) = PathORAM.access(st, "write", 5, "updated-secret-block")
st = st_w
let seen_leaves = []
for _ in range(0, 12) {
    let (st2, rd_val, path, _) = PathORAM.access(st, "read", 5, 0)
    st = st2
    assert(rd_val == "updated-secret-block")
    seen_leaves = push(seen_leaves, path[5])
}
// With 32 leaves and 12 independent uniform remaps, seeing >= 4 distinct leaves holds w.h.p.
assert(len(set(seen_leaves)) >= 4)

true
"#;
    assert_eq!(eval_val(src, EvalOptions::default()), Value::Bool(true));
}
