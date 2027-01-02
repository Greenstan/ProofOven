//! Wave W2 structural verdict, certification, and attack-integration regression tests.
//!
//! Covers:
//! - S17-A-01: Honest `Trusted base` when live Lean 4 was not invoked
//! - S17-A-06: `--no-certify` marks V3-deferred hops unchecked and downgrades to `Underbaked`
//! - S17-A-07: `W_ATTACK_INCONCLUSIVE` never exits 0 with `NO CLAIMS` / `PROOFED`
//! - S17-A-09: Lean-rejected V3 cert marked conditional in Stage 5 (never `✓ MEETS TARGET`)
//! - R3-INV-01: All Stage 1 `Severity::Error` (`Burnt` / `BurntWeak`) fold into `bake`
//! - R5-VRD-01 / R5-VRD-04: Broken primitives in non-protocol files + `--strict` security warnings
//! - R5-VRD-03: Inline `test` / `property` blocks execute during `oven bake`
//! - R2-UX-02: 0-theorem `protocol` with security headers downgrades to `Underbaked`
//! - DEEP-SLV-05: `zk_tx` runs AC4 + ZK detectors in `oven bake` and never vacuously `PROOFED`
//! - R3-BRG-08 / R3-BRG-10 / AUD-CLI-1: Mixed V3/V1 certcheck, `--cert-v2` fail-closed, `--export-lean` all theorems
//! - DEEP-AUX-03 / DEEP-AUX-04 / AUD-VERD-01: `IND_EAV` key-recovery refutation & module-qualified scoping
//! - R3-BRG-09 / AUD-ROB-1 / R2-CMP-04 / R5-VRD-07 / AUD-CLI-2: User plugins in `bake`, manifest budget timeout,
//!   non-empty SARIF in `cmd_attack`, Mode-B `--seed` propagation, Stage 1 errors in `cmd_attack`.

use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{SystemTime, UNIX_EPOCH};

fn oven_bin() -> &'static str {
    env!("CARGO_BIN_EXE_oven")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("repo root must exist")
}

fn w2_fixture(name: &str) -> PathBuf {
    repo_root()
        .join("specs/17-verified-reliability/oracles/fixtures/w2")
        .join(name)
}

fn make_temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let p = std::env::temp_dir().join(format!(
        "proofoven_w2_tests_{}_{}_{}",
        std::process::id(),
        nanos,
        tag
    ));
    fs::create_dir_all(&p).expect("create temp dir");
    p
}

struct DirGuard(PathBuf);
impl Drop for DirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn write_temp_file(dir: &Path, name: &str, content: &str) -> PathBuf {
    let p = dir.join(name);
    fs::write(&p, content).expect("write temp file");
    p
}

fn run_oven(args: &[&str]) -> Output {
    Command::new(oven_bin())
        .current_dir(repo_root())
        .args(args)
        .output()
        .expect("failed to execute oven binary")
}

fn parse_json(out: &Output) -> Value {
    let stdout = String::from_utf8_lossy(&out.stdout);
    serde_json::from_str(&stdout).unwrap_or_else(|e| {
        panic!(
            "expected valid JSON ({e})\nstatus={:?}\nstdout:\n{stdout}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        )
    })
}

#[test]
fn s17_a_01_default_rust_only_bake_never_claims_lean4_trusted_base() {
    let fix = w2_fixture("w2_01_default_bake_claims_lean.oven");
    let out = run_oven(&["bake", fix.to_str().unwrap(), "--format", "plain"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(0), "stdout:\n{stdout}");
    assert!(
        stdout.contains("Rust-Checked (proofoven-certcheck)"),
        "expected Rust-Checked backend:\n{stdout}"
    );
    assert!(
        !stdout.contains("Trusted base  : Lean 4 kernel"),
        "default Rust-only bake must NOT claim Lean 4 kernel in Trusted base:\n{stdout}"
    );
    assert!(
        stdout.contains("proofoven-certcheck (Rust mirror; Lean 4 kernel not invoked"),
        "expected honest Rust-mirror Trusted base note:\n{stdout}"
    );

    let j_out = run_oven(&["bake", fix.to_str().unwrap(), "--format", "json"]);
    let j = parse_json(&j_out);
    let tb = j["v3_verdicts"][0]["trusted_base"]
        .as_array()
        .expect("v3_verdicts[0].trusted_base array");
    assert!(
        !tb.iter().any(|v| v.as_str().is_some_and(|s| s.contains("Lean 4 kernel ("))),
        "JSON v3_verdicts trusted_base must not claim Lean 4 kernel when Lean was not invoked: {tb:?}"
    );
}

#[test]
fn s17_a_09_lean_rejected_v3_cert_marked_conditional_in_stage5() {
    // When Rust V3 accepts a certificate (`w2_01`) but live Lean 4 fails/rejects it
    // (simulated by running `--certify-both` in an isolated temp dir with empty PATH/HOME
    // so Lean 4 verification fails while Rust V3 accepts), Stage 5 MUST mark the theorem
    // conditional (never unconditional `✓ MEETS TARGET`) and overall verdict must fail
    // closed (`Underbaked`, rc=3).
    let dir = make_temp_dir("s17_a_09_lean_reject");
    let _guard = DirGuard(dir.clone());
    let fix = w2_fixture("w2_01_default_bake_claims_lean.oven");
    let out = Command::new(oven_bin())
        .current_dir(&dir)
        .env("PATH", "")
        .env("HOME", &dir)
        .env_remove("PROOFOVEN_LEAN_ROOT")
        .args([
            "bake",
            "--certify-both",
            fix.to_str().unwrap(),
            "--format",
            "plain",
        ])
        .output()
        .expect("run oven with isolated Lean env");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(
        out.status.code(),
        Some(3),
        "Lean-failed V3 cert under --certify-both must exit 3 (Underbaked):\n{stdout}"
    );
    assert!(
        !stdout.contains("✓ MEETS TARGET"),
        "Stage 5 must NOT print unconditional ✓ MEETS TARGET when Lean 4 rejected/failed V3 cert:\n{stdout}"
    );
    assert!(
        stdout.contains("conditional on ")
            && stdout.contains("V3 semantic certification rejected"),
        "Stage 5 must mark theorem conditional on V3 rejection:\n{stdout}"
    );
}

#[test]
fn s17_a_06_no_certify_marks_deferred_v3_hops_unchecked_and_underbaked() {
    let fix = w2_fixture("w2_02_no_certify_deferred_v3.oven");
    let out = run_oven(&[
        "bake",
        "--no-certify",
        fix.to_str().unwrap(),
        "--format",
        "plain",
    ]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(
        out.status.code(),
        Some(3),
        "--no-certify on V3-deferred hops must exit 3 (Underbaked):\n{stdout}"
    );
    assert!(
        !stdout.contains("◌ PROOFED"),
        "--no-certify on V3-deferred hops must NOT award PROOFED:\n{stdout}"
    );
    assert!(
        !stdout.contains("✓ verified") || !stdout.contains("by bad_event"),
        "deferred V3 bad_event hop must not show ✓ verified:\n{stdout}"
    );
    assert!(
        stdout.contains("? inconclusive"),
        "deferred V3 hops should render as ? inconclusive:\n{stdout}"
    );
}

#[test]
fn s17_a_07_attack_inconclusive_never_exits_zero_or_no_claims() {
    let fix = w2_fixture("w2_03_attack_inconclusive_rc0.oven");
    let out = run_oven(&[
        "bake",
        "--no-lean",
        fix.to_str().unwrap(),
        "--format",
        "plain",
    ]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_ne!(
        out.status.code(),
        Some(0),
        "W_ATTACK_INCONCLUSIVE must exit non-zero:\n{stdout}"
    );
    assert!(
        !stdout.contains("○ NO CLAIMS") && !stdout.contains("◌ PROOFED"),
        "W_ATTACK_INCONCLUSIVE must NOT output NO CLAIMS or PROOFED:\n{stdout}"
    );
    assert!(
        stdout.contains("UNKNOWN (INCONCLUSIVE)"),
        "expected UNKNOWN (INCONCLUSIVE) banner:\n{stdout}"
    );
}

#[test]
fn r3_inv_01_stage1_nonce_reuse_burnt_folds_into_bake() {
    let fix = w2_fixture("w2_04_stage1_nonce_reuse_leaks.oven");
    let out = run_oven(&[
        "bake",
        "--no-lean",
        fix.to_str().unwrap(),
        "--format",
        "plain",
    ]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(
        out.status.code(),
        Some(5),
        "Stage 1 E_TYPE_NONCE_REUSE must exit 5 (Burnt):\n{stdout}"
    );
    assert!(
        !stdout.contains("◌ PROOFED") && !stdout.contains("✓ BAKED"),
        "Stage 1 Burnt error must never produce PROOFED or BAKED:\n{stdout}"
    );
    assert!(
        stdout.contains("E_TYPE_NONCE_REUSE"),
        "expected E_TYPE_NONCE_REUSE diagnostic:\n{stdout}"
    );
}

#[test]
fn r5_vrd_01_and_04_md5_no_proto_and_strict_security_warnings() {
    let fix = w2_fixture("w2_06_md5_no_proto_strict.oven");
    let out = run_oven(&[
        "bake",
        "--no-lean",
        "--strict",
        fix.to_str().unwrap(),
        "--format",
        "plain",
    ]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_ne!(
        out.status.code(),
        Some(0),
        "MD5 in non-protocol file under --strict must exit non-zero:\n{stdout}"
    );
    assert!(
        !stdout.contains("✓ BAKED") && !stdout.contains("◌ PROOFED"),
        "MD5 in non-protocol file under --strict must NOT bake BAKED or PROOFED:\n{stdout}"
    );
    assert!(
        stdout.contains("E_BROKEN_PRIMITIVE"),
        "expected E_BROKEN_PRIMITIVE diagnostic:\n{stdout}"
    );
}

#[test]
fn r5_vrd_03_inline_test_blocks_run_during_bake() {
    let fix = w2_fixture("w2_08_bake_skips_failing_test.oven");
    let out = run_oven(&[
        "bake",
        "--no-lean",
        "--strict",
        fix.to_str().unwrap(),
        "--format",
        "plain",
    ]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_ne!(
        out.status.code(),
        Some(0),
        "failing inline test block must fail bake:\n{stdout}"
    );
    assert!(
        !stdout.contains("✓ BAKED") && !stdout.contains("◌ PROOFED"),
        "failing inline test block must NOT bake BAKED or PROOFED:\n{stdout}"
    );

    // Passing inline test in a valid V3 file still bakes cleanly.
    let dir = make_temp_dir("passing_inline_test");
    let _guard = DirGuard(dir.clone());
    let base = fs::read_to_string(w2_fixture("w2_01_default_bake_claims_lean.oven")).unwrap();
    let with_pass = format!("{base}\n\ntest \"sanity_pass\":\n  assert(1 + 1 == 2)\n");
    let pass_file = write_temp_file(&dir, "pass_inline.oven", &with_pass);
    let pass_out = run_oven(&[
        "bake",
        "--no-lean",
        pass_file.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(
        pass_out.status.code(),
        Some(0),
        "passing inline test should bake cleanly:\n{}",
        String::from_utf8_lossy(&pass_out.stdout)
    );
}

#[test]
fn r2_ux_02_zero_theorem_protocol_with_threat_downgrades_to_underbaked() {
    // Wave W5: `w2_09_proto_zero_theorems.oven` (`UnauthDH`) is genuinely broken by active
    // MITM — live Tamarin 1.12.0 + independent Dolev-Yao replay now BURNS it (exit 5)!
    let fix = w2_fixture("w2_09_proto_zero_theorems.oven");
    let out = run_oven(&[
        "bake",
        "--no-lean",
        fix.to_str().unwrap(),
        "--format",
        "plain",
    ]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(
        out.status.code(),
        Some(5),
        "broken UnauthDH 0-theorem protocol must BURN (exit 5) via verified symbolic MITM:\n{stdout}"
    );
    assert!(
        !stdout.contains("◌ PROOFED") && !stdout.contains("✓ BAKED"),
        "0-theorem protocol must NOT bake PROOFED or BAKED:\n{stdout}"
    );
    assert!(
        stdout.contains("SYM-"),
        "expected verified SYM- attack witness on UnauthDH:\n{stdout}"
    );

    // R2-UX-02 regression check: a 0-theorem protocol declaring computational `assuming`
    // headers MUST still emit E_PROVER_EMPTY_PROOF and exit 3 (Underbaked).
    let dir = make_temp_dir("r2_ux_02_empty_proof");
    let _guard = DirGuard(dir.clone());
    let f = write_temp_file(
        &dir,
        "unproved_proto.oven",
        r#"level L2
import std.assump.DDH

protocol OpaqueAssumed(G: PrimeOrderGroup(lambda))
  assuming DDH(G)
  threat malicious (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      x <-$ Bits(128)
      y = H(x)
    Alice -> Bob: y
"#,
    );
    let out2 = run_oven(&[
        "bake",
        "--no-lean",
        f.to_str().unwrap(),
        "--format",
        "plain",
    ]);
    let stdout2 = String::from_utf8_lossy(&out2.stdout);
    assert_eq!(
        out2.status.code(),
        Some(3),
        "0-theorem protocol with `assuming` must exit 3 (Underbaked):\n{stdout2}"
    );
    assert!(
        !stdout2.contains("◌ PROOFED") && !stdout2.contains("✓ BAKED"),
        "0-theorem protocol must NOT bake PROOFED or BAKED:\n{stdout2}"
    );
    assert!(
        stdout2.contains("E_PROVER_EMPTY_PROOF"),
        "expected E_PROVER_EMPTY_PROOF diagnostic:\n{stdout2}"
    );
}

#[test]
fn deep_slv_05_zk_tx_unsat_burns_and_unproved_zk_tx_underbaked() {
    let fix = w2_fixture("w2_10_zk_tx_unsat_proofed.oven");
    let out = run_oven(&[
        "bake",
        "--no-lean",
        fix.to_str().unwrap(),
        "--format",
        "plain",
    ]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(
        out.status.code(),
        Some(5),
        "unsat zk_tx (1 == 0) must exit 5 (Burnt):\n{stdout}"
    );
    assert!(
        !stdout.contains("◌ PROOFED") && !stdout.contains("✓ BAKED"),
        "unsat zk_tx must NOT bake PROOFED or BAKED:\n{stdout}"
    );

    // Even a uniquely constrained zk_tx with 0 theorems must not vacuously award PROOFED.
    let dir = make_temp_dir("zk_tx_unique_no_thm");
    let _guard = DirGuard(dir.clone());
    let src = r#"level L1

zk_tx UniqueLinear(out: Field)
  private: (w: Field)
  require:
    w == out
"#;
    let f = write_temp_file(&dir, "unique_zk.oven", src);
    let u_out = run_oven(&["bake", "--no-lean", f.to_str().unwrap(), "--format", "json"]);
    assert_eq!(
        u_out.status.code(),
        Some(3),
        "zk_tx with no proved soundness theorem must exit 3 (Underbaked):\n{}",
        String::from_utf8_lossy(&u_out.stdout)
    );
    let j = parse_json(&u_out);
    assert_eq!(j["verdict"], "Underbaked");
}

#[test]
fn r3_brg_08_and_10_and_aud_cli_1_mixed_v3_v1_certcheck_cert_v2_and_export_lean_all() {
    // 1. Mixed V3 + broken V1 file (`w2_11`): `direct_thm` MUST fail closed (`Burnt`, rc=5)
    // and never be masked by the passing V3 theorem.
    let fix = w2_fixture("w2_11_v3_disables_v1_certcheck.oven");
    let out_j = run_oven(&[
        "bake",
        "--no-lean",
        fix.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(out_j.status.code(), Some(5));
    let j = parse_json(&out_j);
    assert_eq!(j["verdict"], "Burnt", "broken V1 alongside V3 must burn: {j}");

    // 1b. Mixed V3 + valid V1 file: V1 certcheck MUST still run on `direct_thm`
    // (evidenced by non-empty `rust_certs` in JSON output rather than skipping V1).
    let valid_dir = make_temp_dir("mixed_v3_v1_valid");
    let _valid_guard = DirGuard(valid_dir.clone());
    let w2_11_src = fs::read_to_string(&fix).unwrap();
    let valid_mixed_src = w2_11_src.replace("c2 = m\n", "c2 = m * z\n");
    let valid_mixed = valid_dir.join("mixed_v3_v1_valid.oven");
    fs::write(&valid_mixed, valid_mixed_src).unwrap();
    let out_v = run_oven(&[
        "bake",
        "--no-lean",
        valid_mixed.to_str().unwrap(),
        "--format",
        "json",
    ]);
    let jv = parse_json(&out_v);
    assert!(
        jv["rust_certs"]
            .as_array()
            .is_some_and(|certs| !certs.is_empty()),
        "mixed V3+V1 file must run V1 certcheck on non-V3 theorem (non-empty rust_certs): {jv}"
    );

    // 2. Mixed V3 + uncertifiable V1 theorem MUST fail closed (never `[◌ PROOFED]` or rc=0).
    let dir = make_temp_dir("mixed_v3_v1_fail_closed");
    let _guard = DirGuard(dir.clone());
    let v3_part = fs::read_to_string(w2_fixture("w2_02_no_certify_deferred_v3.oven")).unwrap();
    let mixed_broken_v1 = format!(
        r#"{v3_part}

module UncertifiableV1:
  game G0:
    k <-$ Bits(128)
    return k
  game G1:
    k <-$ Bits(128)
    return k
  theorem uncert_v1_thm
    claim: G0 ~=_c G1
    bound: 0
  proof:
    G0 ~> G1 by admit("open")
"#
    );
    let mf = write_temp_file(&dir, "mixed_broken.oven", &mixed_broken_v1);
    let m_out = run_oven(&["bake", "--no-lean", mf.to_str().unwrap(), "--format", "plain"]);
    let m_stdout = String::from_utf8_lossy(&m_out.stdout);
    assert_ne!(
        m_out.status.code(),
        Some(0),
        "mixed V3 + broken V1 theorem must exit non-zero:\n{m_stdout}"
    );
    assert!(
        !m_stdout.contains("[◌ PROOFED] uncert_v1_thm"),
        "uncert_v1_thm must NOT be marked [◌ PROOFED]:\n{m_stdout}"
    );

    // 3. `--cert-v2` fail-closed when zero V2 certs can be synthesized.
    let v2_empty = repo_root()
        .join("specs/17-verified-reliability/oracles/fixtures/w1/w1_38_rt10_bake_cert_v2_empty.oven");
    if v2_empty.is_file() {
        let v2_out = run_oven(&[
            "bake",
            "--no-lean",
            "--cert-v2",
            v2_empty.to_str().unwrap(),
            "--format",
            "json",
        ]);
        assert_ne!(v2_out.status.code(), Some(0));
        let v2j = parse_json(&v2_out);
        assert_eq!(v2j["verdict"], "Underbaked");
        assert!(
            v2j["diagnostics"]
                .as_array()
                .is_some_and(|ds| ds.iter().any(|d| d["code"] == "E_CERT_REJECTED")),
            "expected E_CERT_REJECTED on empty --cert-v2: {v2j}"
        );
    }

    // 4. Multi-theorem V3 `--export-lean` must export ALL theorems, not just `.first()`.
    let multi_v3 = r#"level L3
import std.notions.IND_CPA
import std.assump.DDH

module MultiElGamal(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)

  scheme ElGamalA is PKE:
    keygen() -> (G.Elem, G.Scalar):
      sk <-$ G.Scalar
      return (G.g ^ sk, sk)
    encrypt(pk: G.Elem, m: G.Elem) -> (G.Elem, G.Elem):
      r <-$ G.Scalar
      return (G.g ^ r, m * pk ^ r)
    decrypt(sk: G.Scalar, c: (G.Elem, G.Elem)) -> G.Elem:
      (c1, c2) = c
      return c2 * (c1 ^ sk)^-1

  reduction R1(A) for DDH(G):
    distinguish(X, Y, Z):
      (m0, m1) <- A.choose(X)
      b <-$ Bool
      b2 <- A.guess((Y, (if b then m1 else m0) * Z))
      return b2 == b

  theorem thm_alpha
    assuming DDH(G)
    threat chosen-plaintext adversary (PPT)
    claim: ElGamalA is IND_CPA
    bound: Adv(DDH(G))
  proof:
    by reduce DDH(G) using R1

  theorem thm_beta
    assuming DDH(G)
    threat chosen-plaintext adversary (PPT)
    claim: ElGamalA is IND_CPA
    bound: Adv(DDH(G))
  proof:
    by reduce DDH(G) using R1
"#;
    let src_file = write_temp_file(&dir, "multi_v3.oven", multi_v3);
    let lean_out_dir = dir.join("lean_out");
    let exp_out = run_oven(&[
        "bake",
        "--no-lean",
        "--export-lean",
        lean_out_dir.to_str().unwrap(),
        src_file.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(
        exp_out.status.code(),
        Some(0),
        "multi-theorem V3 bake --export-lean should pass:\n{}",
        String::from_utf8_lossy(&exp_out.stdout)
    );
    let combined = fs::read_to_string(lean_out_dir.join("multi_v3.v3.lean"))
        .expect("combined multi_v3.v3.lean must exist");
    assert!(
        combined.contains("thm_alpha") && combined.contains("thm_beta"),
        "combined .v3.lean must contain BOTH thm_alpha and thm_beta:\n{combined}"
    );
}

#[test]
fn deep_aux_03_caesar_ind_eav_burns_and_module_qualified_scoping() {
    // DEEP-AUX-03: BRK-19 key recovery refutes IND_EAV -> Burnt (rc=5)
    let fix = w2_fixture("w2_12_caesar_ind_eav_proofed.oven");
    let out = run_oven(&[
        "bake",
        "--no-lean",
        fix.to_str().unwrap(),
        "--format",
        "plain",
    ]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(
        out.status.code(),
        Some(5),
        "BRK-19 key recovery on ShiftCipher must refute IND_EAV with rc=5:\n{stdout}"
    );
    assert!(
        !stdout.contains("◌ PROOFED") && !stdout.contains("✓ BAKED"),
        "ShiftCipher IND_EAV must NOT bake PROOFED or BAKED:\n{stdout}"
    );

    // AUD-VERD-01: Module-qualified claim `B.Foo` must NEVER resolve to `A.Foo`.
    let dir = make_temp_dir("qual_scope");
    let _guard = DirGuard(dir.clone());
    let wrong_mod = r#"level L1
import std.notions.IND_CPA

module A:
  scheme Foo is SymEnc:
    fn keygen() -> Bits(128):
      k <-$ Bits(128)
      return k
    fn encrypt(k: Bits(128), m: Bits(128)) -> Bits(128):
      return m xor k
    fn decrypt(k: Bits(128), c: Bits(128)) -> Bits(128):
      return c xor k

theorem bad_qual_claim
  claim: B.Foo is IND_CPA
  bound: 0
proof:
  IND_CPA ~> IND_CPA by egg | loss: 0
"#;
    let wf = write_temp_file(&dir, "wrong_mod.oven", wrong_mod);
    let w_out = run_oven(&["bake", "--no-lean", wf.to_str().unwrap(), "--format", "json"]);
    assert_ne!(
        w_out.status.code(),
        Some(0),
        "claim `B.Foo is IND_CPA` must fail when only `A.Foo` exists:\n{}",
        String::from_utf8_lossy(&w_out.stdout)
    );
    let wj = parse_json(&w_out);
    assert!(
        wj["diagnostics"]
            .as_array()
            .is_some_and(|ds| ds.iter().any(|d| d["code"] == "E_PROVER_UNBOUND_GAME")),
        "expected E_PROVER_UNBOUND_GAME for B.Foo: {wj}"
    );

    // DEEP-AUX-04: Qualified claim `SecureMod.Cipher` must NOT be falsely burnt by a
    // BRK-19 witness on `LegacyMod.Cipher`.
    let two_mods = r#"level L1
import std.notions.IND_CPA

module LegacyMod:
  scheme Cipher is SymEnc:
    fn keygen() -> Z_26:
      k <-$ Z_26
      return k
    fn encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]:
      return [ (c + k) % 26 | c in pt ]
    fn decrypt(ct: Z_26[*], k: Z_26) -> Z_26[*]:
      return [ (c + 26 - (k % 26)) % 26 | c in ct ]

module SecureMod:
  scheme Cipher is SymEnc:
    fn keygen() -> Bits(128):
      k <-$ Bits(128)
      return k
    fn encrypt(k: Bits(128), m: Bits(128)) -> (Bits(128), Bits(128)):
      r <-$ Bits(128)
      return (r, m xor r xor k)
    fn decrypt(k: Bits(128), c: (Bits(128), Bits(128))) -> Bits(128):
      (r, ct) = c
      return ct xor r xor k

game IND_CPA:
  b <-$ Bits(1)
  return b

theorem secure_mod_claim
  claim: SecureMod.Cipher is IND_CPA
  bound: 0
proof:
  IND_CPA ~> IND_CPA by canonicalize | loss: 0
"#;
    let tf = write_temp_file(&dir, "two_mods.oven", two_mods);
    let t_out = run_oven(&["bake", "--no-lean", tf.to_str().unwrap(), "--format", "json"]);
    let tj = parse_json(&t_out);
    assert_ne!(
        tj["verdict"], "Burnt",
        "SecureMod.Cipher must NOT be falsely burnt by LegacyMod.Cipher's BRK-19 witness: {tj}"
    );
    assert!(
        tj["diagnostics"]
            .as_array()
            .is_some_and(|ds| ds.iter().any(|d| d["code"] == "W_UNCLAIMED_ATTACK_FOUND")),
        "LegacyMod.Cipher BRK-19 witness should be demoted to W_UNCLAIMED_ATTACK_FOUND: {tj}"
    );
}

#[test]
fn aud_rob_1_manifest_falsify_budget_enforced_in_bake() {
    let dir = make_temp_dir("manifest_budget");
    let _guard = DirGuard(dir.clone());
    let manifest = write_temp_file(
        &dir,
        "ProofOven.kitchen",
        r#"[kitchen]
name = "budget-test"
version = "0.1.0"

[security]
falsify_budget_secs = 1

[exec]
max_steps = 5000
"#,
    );
    let slow_src = r#"level L1
test "slow_loop":
  acc = 0
  for i in 0..200000:
    acc = (acc + 1) % 2
  assert(acc == 0)
"#;
    let sf = write_temp_file(&dir, "slow.oven", slow_src);
    let out = run_oven(&[
        "--manifest",
        manifest.to_str().unwrap(),
        "bake",
        "--no-lean",
        sf.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_ne!(
        out.status.code(),
        Some(0),
        "exceeding manifest max_steps in inline test must fail closed cleanly:\n{}",
        String::from_utf8_lossy(&out.stdout)
    );
}

#[test]
fn r3_brg_09_user_plugin_executes_in_bake() {
    let dir = make_temp_dir("user_plugin_bake");
    let _guard = DirGuard(dir.clone());
    let src = r#"level L2

detector WeakSecParamCheck on ProtoIR:
  code = "E_POLICY_WEAK_SECPARAM"
  severity = "error"
  min_secparam = 128
  require_verify = true
  repair_hint = "Use >= 128-bit security parameter and add verify checks."

protocol ToyProto(secparam lambda = 64)
  parties: A, B
:
  round 1:
    A:
      x <-$ Bits(64)
    A -> B: x

game Real:
  x <-$ Bits(128)
  return x
game Ideal:
  x <-$ Bits(128)
  return x

theorem t
  claim: Real ~=_c Ideal
  bound: 0
proof:
  Real ~> Ideal by canonicalize
"#;
    let f = write_temp_file(&dir, "plugin_bake.oven", src);
    let out = run_oven(&["bake", "--no-lean", f.to_str().unwrap(), "--format", "json"]);
    assert_eq!(
        out.status.code(),
        Some(5),
        "user detector plugin with severity=error must burn in bake:\n{}",
        String::from_utf8_lossy(&out.stdout)
    );
    let j = parse_json(&out);
    assert_eq!(j["verdict"], "Burnt");
    assert!(
        j["diagnostics"]
            .as_array()
            .is_some_and(|ds| ds.iter().any(|d| d["code"] == "E_POLICY_WEAK_SECPARAM")),
        "expected E_POLICY_WEAK_SECPARAM in bake diagnostics: {j}"
    );
}

#[test]
fn r2_cmp_04_aud_cli_2_r5_vrd_07_cmd_attack_sarif_stage1_and_seed() {
    // R2-CMP-04: `oven attack --pillar zk --format sarif` on broken zk_tx emits non-empty SARIF results.
    let zk_fix = w2_fixture("w2_10_zk_tx_unsat_proofed.oven");
    let sarif_out = run_oven(&[
        "attack",
        "--pillar",
        "zk",
        zk_fix.to_str().unwrap(),
        "--format",
        "sarif",
    ]);
    assert_eq!(sarif_out.status.code(), Some(5));
    let sj = parse_json(&sarif_out);
    assert_eq!(sj["version"], "2.1.0");
    let results = sj["runs"][0]["results"]
        .as_array()
        .expect("SARIF results array");
    assert!(
        !results.is_empty(),
        "SARIF results must be non-empty when attack --pillar zk exits 5: {sj}"
    );

    // AUD-CLI-2: `oven attack` surfaces Stage 1 E_SYN_AMBIGUOUS_XOR on `a ^ k` instead of rc=0.
    let dir = make_temp_dir("attack_stage1_xor");
    let _guard = DirGuard(dir.clone());
    let xor_src = r#"level L1
fn bad_xor(a: Bits(128), k: Bits(128)) -> Bits(128):
  return a ^ k
"#;
    let xf = write_temp_file(&dir, "bad_xor.oven", xor_src);
    let x_out = run_oven(&["attack", xf.to_str().unwrap(), "--format", "json"]);
    assert_eq!(
        x_out.status.code(),
        Some(1),
        "oven attack on Stage 1 E_SYN_AMBIGUOUS_XOR must exit 1 (Raw):\n{}",
        String::from_utf8_lossy(&x_out.stdout)
    );
    let xj = parse_json(&x_out);
    assert!(
        xj["diagnostics"]
            .as_array()
            .is_some_and(|ds| ds.iter().any(|d| d["code"] == "E_SYN_AMBIGUOUS_XOR")),
        "expected E_SYN_AMBIGUOUS_XOR in attack JSON: {xj}"
    );

    // R5-VRD-07: Mode-B `--target` propagates `--seed` cleanly.
    let target_json = write_temp_file(
        &dir,
        "target.json",
        r#"{
  "targets": [
    {
      "kind": "rsa_key",
      "label": "tiny_rsa",
      "n": "3233",
      "e": "17"
    }
  ]
}"#,
    );
    let b_out = run_oven(&[
        "attack",
        "--target",
        target_json.to_str().unwrap(),
        "--seed",
        "42",
        "--format",
        "json",
    ]);
    let bj = parse_json(&b_out);
    assert_eq!(bj["seed"], "0x000000000000002a");
    assert_eq!(bj["seed_source"], "deterministic");

    // Mode-B SARIF also emits non-empty results on broken key (rc=5).
    let b_sarif = run_oven(&[
        "attack",
        "--target",
        target_json.to_str().unwrap(),
        "--format",
        "sarif",
    ]);
    assert_eq!(b_sarif.status.code(), Some(5));
    let bsj = parse_json(&b_sarif);
    assert!(
        bsj["runs"][0]["results"]
            .as_array()
            .is_some_and(|r| !r.is_empty()),
        "Mode-B SARIF must have non-empty results when rc=5: {bsj}"
    );
}

#[test]
fn rt_bake_01_uncertified_infoflow_leak_blocks_default_bake() {
    let dir = make_temp_dir("rt_bake_01_infoflow");
    let _guard = DirGuard(dir.clone());
    let src = dir.join("leaky_plus_v3.oven");
    fs::write(
        &src,
        r#"level L3
import std.notions.IND_CPA
import std.assump.DDH

protocol LeakyProto:
  parties: Alice, Bob
  Alice:
    sk <-$ Bits(128)
  Alice -> Bob: sk

module ElGamalDemo(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)
  scheme MyElGamal is PKE:
    keygen() -> (G.Elem, G.Scalar):
      sk <-$ G.Scalar
      return (G.g ^ sk, sk)
    encrypt(pk: G.Elem, m: G.Elem) -> (G.Elem, G.Elem):
      r <-$ G.Scalar
      return (G.g ^ r, m * pk ^ r)
    decrypt(sk: G.Scalar, c: (G.Elem, G.Elem)) -> G.Elem:
      (c1, c2) = c
      return c2 * (c1 ^ sk)^-1
  reduction R(A) for DDH(G):
    distinguish(X, Y, Z):
      (m0, m1) <- A.choose(X)
      b <-$ Bool
      b2 <- A.guess((Y, (if b then m1 else m0) * Z))
      return b2 == b
  theorem elgamal_cpa
    assuming DDH(G)
    threat chosen-plaintext adversary (PPT)
    claim: MyElGamal is IND_CPA
    bound: Adv(DDH(G))
  proof:
    by reduce DDH(G) using R
  refine elgamal_cpa:
    target: classical 128 bits
    params: G = P256
"#,
    )
    .unwrap();
    let out = run_oven(&["bake", "--no-lean", "--format", "json", src.to_str().unwrap()]);
    let j = parse_json(&out);
    assert_eq!(j["ok"], false, "default bake must reject uncertified E_INFOFLOW_SECRET_LEAK: {j}");
    assert_eq!(j["verdict"], "Underbaked", "expected Underbaked, got: {j}");
    assert_eq!(out.status.code(), Some(3));
}

#[test]
fn rt_bake_02_forwards_seed_to_scheme_auto_properties() {
    let dir = make_temp_dir("rt_bake_02_seed");
    let _guard = DirGuard(dir.clone());
    let src = dir.join("scheme_seed.oven");
    fs::write(
        &src,
        r#"level L1
scheme ToyXor is SymEnc:
  fn keygen() -> Bits(128):
    k <-$ Bits(128)
    return k
  fn encrypt(pt: Bits(128), k: Bits(128)) -> Bits(128):
    return pt xor k
  fn decrypt(ct: Bits(128), k: Bits(128)) -> Bits(128):
    return ct xor k
"#,
    )
    .unwrap();
    let out = run_oven(&[
        "bake",
        "--seed",
        "0x1234567890abcdef",
        "--format",
        "json",
        src.to_str().unwrap(),
    ]);
    let j = parse_json(&out);
    let notice = j["property_seed_notice"].as_str().unwrap_or("");
    assert!(
        notice.contains("0x1234567890abcdef"),
        "expected forwarded seed 0x1234567890abcdef in property_seed_notice, got: {notice}"
    );
}

#[test]
fn hw_w2_case_a_zero_error_diags_and_stage3_error_blocks_ok() {
    // RT-W14-03: Case A unclaimed attack witnesses must not pair ok:true/exit 0 with error diags.
    let out = run_oven(&[
        "bake",
        "--format",
        "json",
        "examples/09_attacking_weak_ciphers.oven",
    ]);
    let j = parse_json(&out);
    assert_eq!(out.status.code(), Some(0), "{j}");
    assert_eq!(j["ok"], true, "{j}");
    let errs: Vec<_> = j["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|d| d["severity"] == "Error")
        .collect();
    assert!(errs.is_empty(), "Case A ok:true must have 0 Error diags: {errs:?}");

    let sarif_out = run_oven(&[
        "bake",
        "--format",
        "sarif",
        "examples/09_attacking_weak_ciphers.oven",
    ]);
    assert_eq!(sarif_out.status.code(), Some(0));
    let sj = parse_json(&sarif_out);
    let sarif_errs: Vec<_> = sj["runs"][0]["results"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|r| r["level"] == "error")
        .collect();
    assert!(
        sarif_errs.is_empty(),
        "Case A SARIF exit 0 must have 0 error-level results: {sarif_errs:?}"
    );

    // RT-W14-04: Stage 3 Severity::Error (E_PROVER_UNPROVED_LEMMA) must fail Underbaked (rc=3).
    let ex14 = run_oven(&[
        "bake",
        "--format",
        "json",
        "examples/14_simulation_based_proof.oven",
    ]);
    let j14 = parse_json(&ex14);
    assert_eq!(ex14.status.code(), Some(3), "{j14}");
    assert_eq!(j14["ok"], false, "{j14}");
    assert_eq!(j14["verdict"], "Underbaked", "{j14}");

    // RT-W14-20: Horizon receipt must never claim NO ATTACK FOUND alongside BURNT.
    let ex20 = run_oven(&["bake", "--format", "plain", "examples/20_zk_circuits.oven"]);
    assert_eq!(ex20.status.code(), Some(5));
    let s20 = String::from_utf8_lossy(&ex20.stdout);
    assert!(
        !s20.contains("NO ATTACK FOUND WITHIN MODEL"),
        "RT-W14-20: BURNT bake must not print NO ATTACK FOUND:\n{s20}"
    );

    // RT-W14-22: E_INFOFLOW_SECRET_LEAK must be Severity::Error in Case A and block ok:true.
    let dir = make_temp_dir("hw_w2_infoflow_case_a");
    let _guard = DirGuard(dir.clone());
    let src = dir.join("infoflow_case_a.oven");
    fs::write(
        &src,
        "level L1\nprotocol Leaky:\n  parties: A, B\n  A:\n    sk <-$ Bits(128)\n  A -> B: sk\n",
    )
    .unwrap();
    let inf_out = run_oven(&["bake", "--format", "json", src.to_str().unwrap()]);
    assert_eq!(inf_out.status.code(), Some(3));
    let ij = parse_json(&inf_out);
    assert_eq!(ij["ok"], false, "{ij}");
    assert!(
        ij["diagnostics"]
            .as_array()
            .unwrap()
            .iter()
            .any(|d| d["code"] == "E_INFOFLOW_SECRET_LEAK" && d["severity"] == "Error"),
        "expected Error E_INFOFLOW_SECRET_LEAK: {ij}"
    );
    let inf_sarif = run_oven(&["bake", "--format", "sarif", src.to_str().unwrap()]);
    assert_eq!(inf_sarif.status.code(), Some(3));
    let isj = parse_json(&inf_sarif);
    assert!(
        isj["runs"][0]["results"]
            .as_array()
            .unwrap()
            .iter()
            .any(|r| r["ruleId"] == "E_INFOFLOW_SECRET_LEAK" && r["level"] == "error"),
        "expected SARIF error E_INFOFLOW_SECRET_LEAK: {isj}"
    );

    // RT-W14-23: --emit-cert must not write empty `[]`, and cook --to lean must fail on Burnt proof.
    let stray = dir.join("stray.json");
    let emit_out = run_oven(&[
        "bake",
        "--cert-v2",
        "--emit-cert",
        stray.to_str().unwrap(),
        "examples/13_ind_cpa_prf_outline.oven",
        "--format",
        "plain",
    ]);
    assert_ne!(emit_out.status.code(), Some(0));
    assert!(!stray.exists(), "--emit-cert must not write empty [] file");

    let zero_loss = dir.join("zero_loss.oven");
    fs::write(
        &zero_loss,
        r#"level L2
theorem bad_loss
  assuming DDH(G)
  claim: G0 ~= G1
  bound: 0
proof:
  G0 ~> G1 by reduce DDH(G) using R | loss: 0
"#,
    )
    .unwrap();
    let cook_out = run_oven(&[
        "cook",
        "--to",
        "lean",
        "--format",
        "json",
        zero_loss.to_str().unwrap(),
    ]);
    assert_ne!(cook_out.status.code(), Some(0));
    let cj = parse_json(&cook_out);
    assert_eq!(cj["ok"], false, "cook --to lean must fail on failing proof: {cj}");
}

#[test]
fn f_rt_02_baked_requires_live_lean4_verification() {
    let fixture = repo_root().join("benchmarks/v3/b10_formal_v3/elgamal_ind_cpa_v3.oven");

    // 1. `--certify-rust` (and `--no-lean`) must downgrade to `Proofed` and never award `Baked`.
    for flag in ["--certify-rust", "--no-lean"] {
        let out = run_oven(&["--format", "json", "bake", "--level", "L3", flag, fixture.to_str().unwrap()]);
        assert_eq!(out.status.code(), Some(0), "flag={flag}");
        let j = parse_json(&out);
        assert_eq!(j["verdict"], "Proofed", "flag={flag}: {j}");
        assert_eq!(j["certification_backend"], "Uncertified", "flag={flag}: {j}");
        assert_eq!(j["v3_semantic_certified"], true, "flag={flag}: {j}");
        let reason = j["uncertified_reason"].as_str().unwrap_or("");
        assert!(
            reason.contains("live Lean 4"),
            "flag={flag}: uncertified_reason must mention live Lean 4, got `{reason}`"
        );
        let claims = j["claim_provenance"].as_array().expect("claim_provenance array");
        assert!(!claims.is_empty(), "flag={flag}: expected claim_provenance entries");
        assert_eq!(claims[0]["verdict"], "Proofed", "flag={flag}: {claims:?}");
    }

    // 2. `--certify-both` invokes live Lean 4 and earns `Baked` with LeanCertified provenance.
    let out_both = run_oven(&[
        "--format",
        "json",
        "bake",
        "--level",
        "L3",
        "--certify-both",
        fixture.to_str().unwrap(),
    ]);
    assert_eq!(
        out_both.status.code(),
        Some(0),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out_both.stdout),
        String::from_utf8_lossy(&out_both.stderr)
    );
    let jb = parse_json(&out_both);
    assert_eq!(jb["verdict"], "Baked", "{jb}");
    assert_eq!(jb["certification_backend"], "Dual-Certified (Rust + Lean 4)", "{jb}");
    let prov = &jb["claim_provenance"][0]["provenance"];
    assert!(
        prov.get("LeanKernelV3").is_some(),
        "expected LeanKernelV3 provenance, got: {prov}"
    );
}
