use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

fn oven_bin() -> &'static str {
    env!("CARGO_BIN_EXE_oven")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let p = std::env::temp_dir().join(format!(
        "proofoven_va_sound_{}_{}_{}",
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

fn run_oven_json(cwd: &Path, args: &[&str]) -> (i32, serde_json::Value, String) {
    let out = Command::new(oven_bin())
        .current_dir(cwd)
        .args(args)
        .output()
        .expect("spawn oven");
    let code = out.status.code().unwrap_or(-1);
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    let json: serde_json::Value = serde_json::from_str(&stdout).unwrap_or_else(|e| {
        panic!("expected valid JSON from `oven {:?}` (exit {code}): {e}\nstdout:\n{stdout}\nstderr:\n{stderr}", args)
    });
    (code, json, stderr)
}

fn collect_oven_files(dir: &Path) -> Vec<PathBuf> {
    let mut files: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("read_dir {}: {e}", dir.display()))
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("oven"))
        .collect();
    files.sort();
    files
}

const CLEAN_L3_SINGLE: &str = r#"// Clean L3 single-theorem artifact
level L3
import std.assump.DDH

module CleanL3Single(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)

  protocol CleanPing:
    parties: [Alice, Bob]
    round 1:
      Alice: x <-$ Z_q
      Alice -> Bob: g^x
    round 2:
      Bob: y <-$ Z_q
      Bob -> Alice: g^y

  game Real_Ping:
    x <-$ Z_q
    y <-$ Z_q
    return (g^x, g^y, g^(x * y))

  game Ideal_Ping:
    x <-$ Z_q
    y <-$ Z_q
    z <-$ Z_q
    return (g^x, g^y, g^z)

  reduction Red_Ping(ch) for DDH(G):
    return ch

  lemma ping_ddh
    assuming DDH(G)
    claim: Real_Ping ~= Ideal_Ping
    bound: Adv(DDH(G))
  proof:
    Real_Ping
      ~> Ideal_Ping by reduce DDH(G) using Red_Ping

test "clean arithmetic":
  assert(2 + 2 == 4)
"#;

const CLEAN_L3_MULTI: &str = r#"// Clean L3 multi-theorem artifact
level L3
import std.assump.{DDH, DLOG}

module CleanL3Multi(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)

  game Real_A:
    x <-$ Z_q
    y <-$ Z_q
    return (g^x, g^y, g^(x * y))

  game Ideal_A:
    x <-$ Z_q
    y <-$ Z_q
    z <-$ Z_q
    return (g^x, g^y, g^z)

  reduction Red_Step(ch) for DDH(G):
    return ch

  lemma step_ddh
    assuming DDH(G)
    claim: Real_A ~= Ideal_A
    bound: Adv(DDH(G))
  proof:
    Real_A
      ~> Ideal_A by reduce DDH(G) using Red_Step

  game Real_Full:
    x <-$ Z_q
    y <-$ Z_q
    s <-$ Z_q
    return (g^x, g^y, g^(x * y), g^s)

  game H1:
    x <-$ Z_q
    y <-$ Z_q
    z <-$ Z_q
    s <-$ Z_q
    return (g^x, g^y, g^z, g^s)

  game Ideal_Full:
    x <-$ Z_q
    y <-$ Z_q
    z <-$ Z_q
    pk <-$ G
    return (g^x, g^y, g^z, pk)

  assumption DLOG_Tail(G):
    game Real:
      x <-$ Z_q
      y <-$ Z_q
      z <-$ Z_q
      s <-$ Z_q
      return (g^x, g^y, g^z, g^s)
    game Ideal:
      x <-$ Z_q
      y <-$ Z_q
      z <-$ Z_q
      pk <-$ G
      return (g^x, g^y, g^z, pk)

  reduction Red_A(ch) for DDH(G):
    (gx, gy, gz) = ch
    s <-$ Z_q
    return (gx, gy, gz, g^s)

  reduction Red_B(ch) for DLOG_Tail(G):
    return ch

  theorem full_proto
    assuming DDH(G), DLOG_Tail(G)
    claim: Real_Full ~= Ideal_Full
    bound: Adv(DDH(G)) + Adv(DLOG_Tail(G))
  proof:
    Real_Full
      ~> H1         by reduce DDH(G) using Red_A       | loss: Adv(DDH(G))
      ~> Ideal_Full by reduce DLOG_Tail(G) using Red_B | loss: Adv(DLOG_Tail(G))
"#;

const L0_SPEC: &str = r#"level L0
fn double_val(x: Int) -> Int:
  return x + x

test "l0 double":
  assert(double_val(21) == 42)
"#;

const L1_SPEC: &str = r#"level L1
fn triple_val(x: Int) -> Int:
  return x * 3

test "l1 triple":
  assert(triple_val(7) == 21)
"#;

const L2_WITH_THEOREM: &str = r#"level L2
import std.assump.DDH

module L2Clean(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)

  lemma l2_ddh
    assuming DDH(G)
    claim: Real_L2 ~= Ideal_L2
    bound: Adv(DDH(G))
  proof:
    Real_L2 ~> Ideal_L2 by reduce DDH(G) using Red_L2
"#;

const L3_ZERO_THEOREMS: &str = r#"level L3
fn add_mod(a: Int, b: Int, m: Int) -> Int:
  return (a + b) % m

test "l3 exec only":
  assert(add_mod(10, 7, 13) == 4)
"#;

const L2_PAR_BAKED: &str = r#"level L2
import std.assump.{DDH, DLOG}

module ParBaked(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)

  theorem draft_thm
    assuming DDH(G), DLOG(G)
    claim: Real_D ~= Ideal_D
    bound: Adv(DLOG(G)) + Adv(DDH(G))
  proof:
    Real_D
      ~> G1      by admit("todo_step", bound = Adv(DLOG(G))) | loss: Adv(DLOG(G))
      ~> Ideal_D by reduce DDH(G) using Red_D                | loss: Adv(DDH(G))
"#;

const L3_OPEN_ADMIT: &str = r#"level L3
import std.assump.DDH

module L3Admit(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)

  theorem l3_with_admit
    assuming DDH(G)
    claim: Real_A ~= Ideal_A
    bound: Adv(DDH(G))
  proof:
    Real_A ~> Ideal_A by admit("forbidden_at_l3", bound = Adv(DDH(G))) | loss: Adv(DDH(G))
"#;

const L3_INVALID_REWRITE: &str = r#"level L3
theorem forged_rewrite
  claim: Real_R ~= Ideal_R
  bound: 0
proof:
  Real_R ~> Ideal_R by egg ("(xor (xor a b) b)", "b")
"#;

const L3_INVALID_BOUND: &str = r#"level L3
theorem forged_bound
  claim: Real_B ~= Ideal_B
  bound: 0
proof:
  Real_B ~> Ideal_B by stat_tvd (birthday_bound) | loss: 1/4
"#;

const L3_FAILING_TEST: &str = r#"level L3
import std.assump.DDH

module FailingTest(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)

  game Real_T:
    x <-$ Z_q
    y <-$ Z_q
    return (g^x, g^y, g^(x * y))

  game Ideal_T:
    x <-$ Z_q
    y <-$ Z_q
    z <-$ Z_q
    return (g^x, g^y, g^z)

  reduction Red_T(ch) for DDH(G):
    return ch

  lemma ok_ddh
    assuming DDH(G)
    claim: Real_T ~= Ideal_T
    bound: Adv(DDH(G))
  proof:
    Real_T ~> Ideal_T by reduce DDH(G) using Red_T

test "intentional failure":
  assert(1 + 1 == 3)
"#;

const L3_FAILING_PROPERTY: &str = r#"level L3
import std.assump.DDH

module FailingProp(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)

  game Real_P:
    x <-$ Z_q
    y <-$ Z_q
    return (g^x, g^y, g^(x * y))

  game Ideal_P:
    x <-$ Z_q
    y <-$ Z_q
    z <-$ Z_q
    return (g^x, g^y, g^z)

  reduction Red_P(ch) for DDH(G):
    return ch

  lemma ok_ddh
    assuming DDH(G)
    claim: Real_P ~= Ideal_P
    bound: Adv(DDH(G))
  proof:
    Real_P ~> Ideal_P by reduce DDH(G) using Red_P

property "always fails" (trials = 5):
  x <-$ uniform(0..10)
  assert(x < 0)
"#;

const BROKEN_MD5_PROTO: &str = r#"level L3
import std.legacy.MD5

protocol BrokenMD5
  threat active_mitm
:
  parties: [Client, Server]
  round 1:
    Client: h = MD5("secret")
    Client -> Server: h
"#;

const BROKEN_ECB_PROTO: &str = r#"level L3
import std.legacy.AES_ECB

protocol BrokenECB
  threat chosen-plaintext adversary (PPT)
:
  parties: [Sender, Receiver]
  round 1:
    Sender: ct = AES_ECB.encrypt(k, msg)
    Sender -> Receiver: ct
"#;

const BROKEN_TEXTBOOK_RSA_PROTO: &str = r#"level L3
import std.legacy.TextbookRSA

protocol BrokenRSA
  threat chosen-plaintext adversary (PPT)
:
  parties: [Sender, Receiver]
  round 1:
    Sender: ct = TextbookRSA.encrypt(pk, msg)
    Sender -> Receiver: ct
"#;

/// Gate 1: Corpus-wide differential equivalence across L3 specs, self-hosted stdlib `.oven`
/// modules, and `benchmarks/v2/correctness_suite/` (`verify-artifact` == `oven bake` + `oven test`).
#[test]
fn gate1_corpus_differential_equivalence() {
    let root = repo_root();

    let mut corpus: Vec<PathBuf> = Vec::new();
    // 1) Phase 5 L3 basic specs
    for name in [
        "basic_01_otp_shamir_it.oven",
        "basic_02_elgamal_schnorr_fs.oven",
        "basic_03_psi_ca_and_mlkem768.oven",
        "basic_04_traitor_tracing_and_broadcast.oven",
    ] {
        corpus.push(root.join("tests/phase05").join(name));
    }
    // 2) Self-hosted stdlib `.oven` modules
    let stdlib_dir = root.join("compiler/crates/proofoven-eval/stdlib");
    corpus.extend(collect_oven_files(&stdlib_dir));

    // 3) benchmarks/v2/correctness_suite/{strong,broken,weak}
    for sub in ["strong", "broken", "weak"] {
        let dir = root.join("benchmarks/v2/correctness_suite/cases").join(sub);
        corpus.extend(collect_oven_files(&dir));
    }

    assert!(
        corpus.len() >= 40,
        "expected >= 40 corpus files, found {}",
        corpus.len()
    );

    let mut gold_count = 0usize;
    let mut silver_count = 0usize;
    let mut failed_count = 0usize;

    for file in &corpus {
        let fstr = file.to_str().expect("utf-8 path");
        let (va_code, va_json, va_err) =
            run_oven_json(&root, &["verify-artifact", "--format", "json", fstr]);
        let (_bake_code, bake_json, _bake_err) =
            run_oven_json(&root, &["bake", "--format", "json", fstr]);

        let bake_verdict = bake_json["verdict"].as_str().unwrap_or("");
        let bake_level = bake_json["level"].as_str().unwrap_or("");
        let bake_theorems = bake_json["prover"]["theorems"]
            .as_array()
            .map(|a| a.len())
            .unwrap_or(0);

        let src = fs::read_to_string(file).expect("read corpus file");
        let has_tests = src.lines().any(|l| {
            let t = l.trim_start();
            t.starts_with("test ") || t.starts_with("property ")
        });
        let tests_ok = if has_tests
            && !matches!(bake_verdict, "Raw" | "Underbaked" | "Burnt" | "BurntWeak")
        {
            let (t_code, t_json, _) = run_oven_json(&root, &["test", "--format", "json", fstr]);
            t_code == 0 && t_json["ok"] == true
        } else {
            true
        };

        let va_tier = va_json["badge_tier"].as_str().unwrap_or("");
        let va_ok = va_json["ok"].as_bool().unwrap_or(false);
        if va_tier == "Gold / Certified" {
            gold_count += 1;
        }

        if matches!(bake_verdict, "Raw" | "Underbaked" | "Burnt" | "BurntWeak") || !tests_ok {
            assert!(
                va_code != 0 && !va_ok && va_tier == "Failed",
                "Gate 1 MISMATCH on {} (bake={bake_verdict}, tests_ok={tests_ok}): verify-artifact returned exit={va_code}, tier={va_tier}\nva_json={va_json}\nstderr={va_err}",
                file.display()
            );
            failed_count += 1;
        } else if bake_verdict == "Proofed" && bake_level == "L3" && bake_theorems >= 1 {
            // Wave 1' (Spec 15 F1): clean L3 V1/V2 specs return Proofed and award
            // Silver / Functional ("Structurally Checked (V3 Pending)"), NEVER Gold / Certified.
            assert_eq!(
                va_code, 0,
                "Gate 1 MISMATCH on {}: expected Silver exit 0, got {va_code}\n{va_json}",
                file.display()
            );
            assert_eq!(
                va_tier, "Silver / Functional",
                "Gate 1 MISMATCH on {}: expected Silver / Functional (Spec 15 F1), got {va_tier}\n{va_json}",
                file.display()
            );
            assert!(
                va_json["certificates_verified"].as_u64().unwrap_or(0) >= bake_theorems as u64,
                "expected >= 100% certified theorems on {}: {va_json}",
                file.display()
            );
            assert_eq!(va_json["certificates_failed"].as_u64(), Some(0));
            assert_eq!(va_json["tests_failed"].as_u64(), Some(0));
            silver_count += 1;
        } else if bake_verdict == "NoClaims"
            && va_json["unclaimed_verified_witnesses"].as_u64().unwrap_or(0) > 0
        {
            // DEEP-AUX-12: claimless files with unclaimed verified cryptanalysis witnesses
            // fail closed with `Unverified / Attack Found` (exit 5), never Silver.
            assert_eq!(
                va_code, 5,
                "Gate 1 MISMATCH on {}: expected Unverified / Attack Found exit 5, got {va_code}\n{va_json}",
                file.display()
            );
            assert_eq!(
                va_tier, "Unverified / Attack Found",
                "Gate 1 MISMATCH on {}: expected Unverified / Attack Found, got {va_tier}\n{va_json}",
                file.display()
            );
            assert!(!va_ok);
            failed_count += 1;
        } else {
            assert_eq!(
                va_code, 0,
                "Gate 1 MISMATCH on {}: expected Silver exit 0, got {va_code}\n{va_json}",
                file.display()
            );
            assert_eq!(
                va_tier, "Silver / Functional",
                "Gate 1 MISMATCH on {}: expected Silver / Functional, got {va_tier}\n{va_json}",
                file.display()
            );
            silver_count += 1;
        }
    }

    eprintln!(
        "[Gate 1] Verified {} corpus files with 100% differential parity (Gold={gold_count}, Silver={silver_count}, Failed={failed_count})",
        corpus.len()
    );
    // Wave 1' (Spec 15 F1/F3): Gold / Certified is reserved strictly for V3 semantic certificates (Slice 1).
    assert_eq!(gold_count, 0, "Spec 15 F1: V1/V2 corpus must award 0 Gold files");
    // DEEP-AUX-12: claimless broken-cipher helpers now fail closed as `Unverified / Attack Found` (exit 5),
    // leaving 5+ certified/clean Silver files and 18+ Failed/Unverified files.
    assert!(silver_count >= 5, "expected >= 5 Silver files across corpus, got {silver_count}");
    assert!(failed_count >= 15, "expected >= 15 Failed files across broken/weak/unchecked suite");
}

/// Gate 2: Adversarial anti-forgery & tier-inflation suite.
#[test]
fn gate2_adversarial_anti_forgery_and_tier_inflation() {
    let root = repo_root();
    let dir = temp_dir("gate2");
    let _guard = DirGuard(dir.clone());

    // 1. L0 / L1 / L2 / L3-0-theorems -> ALL must be Silver / Functional (NEVER Gold!)
    // Wave 1' (Spec 15 F3): `l2.oven` uses an opaque reduction without game definitions, so at L2
    // it emits W_PROVER_UNCHECKED_TACTIC -> Par-Baked (still Silver / Functional, never Gold).
    for (name, src, expected_svg_substr) in [
        ("l0.oven", L0_SPEC, "L0 Executable"),
        ("l1.oven", L1_SPEC, "L1 Executable"),
        ("l2.oven", L2_WITH_THEOREM, "Par-Baked"),
        ("l3_exec.oven", L3_ZERO_THEOREMS, "L3 Executable"),
    ] {
        let p = dir.join(name);
        let svg = dir.join(format!("{name}.svg"));
        fs::write(&p, src).unwrap();
        let (code, json, _) = run_oven_json(
            &root,
            &[
                "verify-artifact",
                "--format",
                "json",
                "--out-badge",
                svg.to_str().unwrap(),
                p.to_str().unwrap(),
            ],
        );
        assert_eq!(code, 0, "{name} should exit 0 (Silver): {json}");
        assert_eq!(json["badge_tier"], "Silver / Functional", "{name}: {json}");
        let svg_text = fs::read_to_string(&svg).unwrap();
        assert!(
            svg_text.contains(expected_svg_substr),
            "{name} SVG missing `{expected_svg_substr}`:\n{svg_text}"
        );
    }

    // 2. Open admit_hop (L2) -> Silver non-strict, Failed under --strict --no-lean
    let par_path = dir.join("par_baked.oven");
    let par_svg = dir.join("par_baked.svg");
    fs::write(&par_path, L2_PAR_BAKED).unwrap();
    let (code, json, _) = run_oven_json(
        &root,
        &[
            "verify-artifact",
            "--format",
            "json",
            "--out-badge",
            par_svg.to_str().unwrap(),
            par_path.to_str().unwrap(),
        ],
    );
    assert_eq!(code, 0);
    assert_eq!(json["badge_tier"], "Silver / Functional");
    assert!(fs::read_to_string(&par_svg).unwrap().contains("Par-Baked"));

    let (strict_code, strict_json, _) = run_oven_json(
        &root,
        &[
            "verify-artifact",
            "--format",
            "json",
            "--strict",
            "--no-lean",
            par_path.to_str().unwrap(),
        ],
    );
    assert_ne!(strict_code, 0, "open admits MUST fail under --strict");
    assert_eq!(strict_json["badge_tier"], "Failed");

    // 3. Kimi:RT-4-20 aligned exit codes: Underbaked -> 3, Burnt -> 5.
    for (name, src, expected_code) in [
        ("l3_admit.oven", L3_OPEN_ADMIT, 3),
        ("l3_bad_rewrite.oven", L3_INVALID_REWRITE, 3),
        ("l3_bad_bound.oven", L3_INVALID_BOUND, 5),
    ] {
        let p = dir.join(name);
        fs::write(&p, src).unwrap();
        let (code, json, _) =
            run_oven_json(&root, &["verify-artifact", "--format", "json", p.to_str().unwrap()]);
        assert_eq!(code, expected_code, "{name} should fail with exit {expected_code}: {json}");
        assert_eq!(json["ok"], false);
        assert_eq!(json["badge_tier"], "Failed");
    }

    // 4. Failing inline `test` and `property` on otherwise valid L3 spec -> Failed exit 1
    for (name, src) in [
        ("l3_fail_test.oven", L3_FAILING_TEST),
        ("l3_fail_prop.oven", L3_FAILING_PROPERTY),
    ] {
        let p = dir.join(name);
        fs::write(&p, src).unwrap();
        let (code, json, _) =
            run_oven_json(&root, &["verify-artifact", "--format", "json", p.to_str().unwrap()]);
        assert_eq!(code, 1, "{name} should fail with exit 1: {json}");
        assert_eq!(json["ok"], false);
        assert_eq!(json["badge_tier"], "Failed");
        assert!(json["tests_failed"].as_u64().unwrap_or(0) >= 1, "{json}");
    }

    // 5. Broken primitives (MD5, AES_ECB, TextbookRSA) -> Failed exit 5 (Kimi:RT-4-20 Burnt)
    for (name, src) in [
        ("broken_md5.oven", BROKEN_MD5_PROTO),
        ("broken_ecb.oven", BROKEN_ECB_PROTO),
        ("broken_rsa.oven", BROKEN_TEXTBOOK_RSA_PROTO),
    ] {
        let p = dir.join(name);
        fs::write(&p, src).unwrap();
        let (code, json, _) =
            run_oven_json(&root, &["verify-artifact", "--format", "json", p.to_str().unwrap()]);
        assert_eq!(code, 5, "{name} should fail with exit 5: {json}");
        assert_eq!(json["ok"], false);
        assert_eq!(json["badge_tier"], "Failed");
        assert!(json["attack_witnesses"].as_u64().unwrap_or(0) >= 1);
    }

    // 6. Mixed directory downgrade: L3 certified file + L1 file -> Silver / Functional
    let mixed_dir = dir.join("mixed_project");
    fs::create_dir_all(&mixed_dir).unwrap();
    fs::write(mixed_dir.join("main_l3.oven"), CLEAN_L3_SINGLE).unwrap();
    fs::write(mixed_dir.join("helper_l1.oven"), L1_SPEC).unwrap();
    let (code, json, _) = run_oven_json(
        &root,
        &[
            "verify-artifact",
            "--format",
            "json",
            mixed_dir.to_str().unwrap(),
        ],
    );
    assert_eq!(code, 0, "mixed clean dir should exit 0: {json}");
    assert_eq!(
        json["badge_tier"], "Silver / Functional",
        "mixed L3 + L1 dir MUST downgrade to Silver, got: {json}"
    );
    assert_eq!(json["rigor_level"], "L1");

    // 7. `--strict --lean-root /nonexistent` -> MUST fail (no silent Lean skip!)
    let clean_path = dir.join("clean_l3.oven");
    fs::write(&clean_path, CLEAN_L3_SINGLE).unwrap();
    let (bad_lean_code, bad_lean_json, _) = run_oven_json(
        &root,
        &[
            "verify-artifact",
            "--format",
            "json",
            "--strict",
            "--lean-root",
            "/nonexistent_proofoven_lean_workspace_xyz",
            clean_path.to_str().unwrap(),
        ],
    );
    assert_ne!(
        bad_lean_code, 0,
        "--strict with invalid --lean-root MUST fail: {bad_lean_json}"
    );
    assert_eq!(bad_lean_json["ok"], false);
    assert_eq!(bad_lean_json["badge_tier"], "Failed");
    assert_eq!(bad_lean_json["strict_audit"]["passed"], false);
    assert_eq!(bad_lean_json["strict_audit"]["lean_skipped"], false);

    // 8. `--strict --no-lean` -> Gold / Certified, lean_skipped == true, 22/22 mutants killed
    let no_lean_svg = dir.join("strict_no_lean.svg");
    let (nl_code, nl_json, _) = run_oven_json(
        &root,
        &[
            "verify-artifact",
            "--format",
            "json",
            "--strict",
            "--no-lean",
            "--out-badge",
            no_lean_svg.to_str().unwrap(),
            clean_path.to_str().unwrap(),
        ],
    );
    assert_eq!(nl_code, 0, "--strict --no-lean failed: {nl_json}");
    assert_eq!(nl_json["ok"], true);
    // Wave 1' (Spec 15 F1): clean L3 V1/V2 awards Silver / Functional (Structurally Checked, V3 Pending).
    assert_eq!(nl_json["badge_tier"], "Silver / Functional");
    assert_eq!(nl_json["cert_backend"], "Structurally Checked (V3 Pending)");
    assert_eq!(nl_json["no_lean"], true);
    assert_eq!(nl_json["strict_audit"]["passed"], true);
    assert_eq!(nl_json["strict_audit"]["lean_skipped"], true);
    assert_eq!(nl_json["strict_audit"]["mutants_total"], 22);
    assert_eq!(nl_json["strict_audit"]["mutants_killed"], 22);
    assert_eq!(nl_json["strict_audit"]["mutation_kill_rate"], 100.0);
    let nl_svg_text = fs::read_to_string(&no_lean_svg).unwrap();
    assert!(nl_svg_text.contains("ProofOven Functional · L3 Structurally Checked (V3 Pending)"));

    // 9. Tampered emitted certificate -> rejected by `oven verify-cert`
    let certs_dir = dir.join("emitted_certs");
    let (em_code, em_json, _) = run_oven_json(
        &root,
        &[
            "verify-artifact",
            "--format",
            "json",
            "--emit-certs",
            certs_dir.to_str().unwrap(),
            clean_path.to_str().unwrap(),
        ],
    );
    assert_eq!(em_code, 0, "emit-certs failed: {em_json}");
    let cert_file = certs_dir.join("clean_l3.cert.json");
    assert!(cert_file.is_file(), "expected {}", cert_file.display());

    let mut cert_val: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&cert_file).unwrap()).unwrap();
    cert_val["theorem_name"] = serde_json::Value::String("tampered_theorem".to_string());
    let tampered_file = dir.join("tampered.cert.json");
    fs::write(
        &tampered_file,
        serde_json::to_string_pretty(&cert_val).unwrap(),
    )
    .unwrap();
    let (vc_code, vc_json, _) = run_oven_json(
        &root,
        &[
            "verify-cert",
            tampered_file.to_str().unwrap(),
            "--source",
            clean_path.to_str().unwrap(),
            "--format", "json",
        ],
    );
    assert_ne!(vc_code, 0, "tampered cert MUST be rejected: {vc_json}");
    assert_eq!(vc_json["ok"], false);
}

/// Gate 3: Independent offline re-verification round-trip (`--emit-certs` -> `verify-cert --both`)
/// and 1-byte source flip sensitivity (`E_CERT_SOURCE_MISMATCH` + `artifact_blake3` change).
#[test]
fn gate3_offline_reverification_roundtrip() {
    let root = repo_root();
    let dir = temp_dir("gate3");
    let _guard = DirGuard(dir.clone());

    let single_path = dir.join("single.oven");
    let multi_path = dir.join("multi.oven");
    fs::write(&single_path, CLEAN_L3_SINGLE).unwrap();
    fs::write(&multi_path, CLEAN_L3_MULTI).unwrap();

    // 1. Single-theorem file round-trip with `--both`
    let certs_dir = dir.join("certs");
    let (code, json, _) = run_oven_json(
        &root,
        &[
            "verify-artifact",
            "--format",
            "json",
            "--emit-certs",
            certs_dir.to_str().unwrap(),
            single_path.to_str().unwrap(),
        ],
    );
    assert_eq!(code, 0, "verify-artifact --emit-certs failed: {json}");
    // Wave 1' (Spec 15 F1): clean L3 V1/V2 awards Silver / Functional (reverts to Gold in Slice 1).
    assert_eq!(json["badge_tier"], "Silver / Functional");
    assert_eq!(json["cert_backend"], "Structurally Checked (V3 Pending)");
    let orig_blake3 = json["artifact_blake3"].as_str().unwrap().to_string();
    assert!(json["files"][0]["cert_blake3"].as_str().is_some());

    let single_cert = certs_dir.join("single.cert.json");
    assert!(single_cert.is_file());
    let (vc_code, vc_json, _) = run_oven_json(
        &root,
        &[
            "verify-cert",
            single_cert.to_str().unwrap(),
            "--source",
            single_path.to_str().unwrap(),
            "--both",
            "--format", "json",
        ],
    );
    assert_eq!(vc_code, 0, "verify-cert --both failed: {vc_json}");
    assert_eq!(vc_json["ok"], true);
    assert_eq!(vc_json["accepted"], true);
    assert_eq!(vc_json["agreed"], true);
    assert_eq!(vc_json["source_matched"], true);

    // 2. Multi-theorem file emits JSON array and verifies cleanly with `--both`
    let multi_certs_dir = dir.join("multi_certs");
    let (m_code, m_json, _) = run_oven_json(
        &root,
        &[
            "verify-artifact",
            "--format",
            "json",
            "--emit-certs",
            multi_certs_dir.to_str().unwrap(),
            multi_path.to_str().unwrap(),
        ],
    );
    assert_eq!(m_code, 0, "multi verify-artifact failed: {m_json}");
    assert_eq!(m_json["total_theorems"], 2);
    assert_eq!(m_json["certificates_verified"], 2);
    let multi_cert = multi_certs_dir.join("multi.cert.json");
    assert!(multi_cert.is_file());
    let parsed_arr: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&multi_cert).unwrap()).unwrap();
    assert!(parsed_arr.is_array(), "multi-theorem cert must be JSON array");
    let (mvc_code, mvc_json, _) = run_oven_json(
        &root,
        &[
            "verify-cert",
            multi_cert.to_str().unwrap(),
            "--source",
            multi_path.to_str().unwrap(),
            "--both",
            "--format", "json",
        ],
    );
    assert_eq!(mvc_code, 0, "multi verify-cert --both failed: {mvc_json}");
    assert_eq!(mvc_json["ok"], true);
    assert_eq!(mvc_json["agreed"], true);

    // 3. 1-byte flip in source -> E_CERT_SOURCE_MISMATCH AND different artifact_blake3
    let flipped_src = CLEAN_L3_SINGLE.replace("CleanPing", "CleanPinf");
    assert_ne!(flipped_src, CLEAN_L3_SINGLE);
    let flipped_path = dir.join("single.oven");
    fs::write(&flipped_path, &flipped_src).unwrap();

    let (flip_vc_code, flip_vc_json, _) = run_oven_json(
        &root,
        &[
            "verify-cert",
            single_cert.to_str().unwrap(),
            "--source",
            flipped_path.to_str().unwrap(),
            "--format", "json",
        ],
    );
    assert_ne!(flip_vc_code, 0, "flipped source MUST trigger mismatch");
    assert_eq!(flip_vc_json["diagnostic_code"], "E_CERT_SOURCE_MISMATCH");

    let (flip_va_code, flip_va_json, _) = run_oven_json(
        &root,
        &[
            "verify-artifact",
            "--format",
            "json",
            flipped_path.to_str().unwrap(),
        ],
    );
    assert_eq!(flip_va_code, 0);
    let new_blake3 = flip_va_json["artifact_blake3"].as_str().unwrap();
    assert_ne!(
        new_blake3, orig_blake3,
        "1-byte source flip MUST change artifact_blake3"
    );
}

/// Gate 4: Shared mutant suite parity (22/22 killed, 100.0%, bijection + axiom hygiene clean).
#[test]
fn gate4_shared_mutant_suite_and_lean_audit_parity() {
    let root = repo_root();
    let dir = temp_dir("gate4");
    let _guard = DirGuard(dir.clone());

    let l3_path = dir.join("clean.oven");
    let svg_path = dir.join("strict_gold.svg");
    fs::write(&l3_path, CLEAN_L3_SINGLE).unwrap();

    let (va_code, va_json, _) = run_oven_json(
        &root,
        &[
            "verify-artifact",
            "--format",
            "json",
            "--strict",
            "--out-badge",
            svg_path.to_str().unwrap(),
            l3_path.to_str().unwrap(),
        ],
    );
    assert_eq!(va_code, 0, "verify-artifact --strict failed: {va_json}");
    assert_eq!(va_json["ok"], true);
    // Wave 1' (Spec 15 F1): clean L3 V1/V2 awards Silver / Functional (Structurally Checked, V3 Pending).
    assert_eq!(va_json["badge_tier"], "Silver / Functional");
    assert_eq!(va_json["cert_backend"], "Structurally Checked (V3 Pending)");

    let sa = &va_json["strict_audit"];
    assert_eq!(sa["passed"], true);
    assert_eq!(sa["mutants_total"], 22);
    assert_eq!(sa["mutants_killed"], 22);
    assert_eq!(sa["mutation_kill_rate"], 100.0);
    assert_eq!(sa["lean_skipped"], false);
    assert_eq!(sa["lean_bijection_ok"], true);
    assert_eq!(sa["lean_axiom_hygiene_clean"], true);
    assert_eq!(sa["forbidden_axioms"].as_array().unwrap().len(), 0);

    let svg_text = fs::read_to_string(&svg_path).unwrap();
    assert!(
        svg_text.contains("ProofOven Functional · L3 Structurally Checked (V3 Pending)"),
        "expected Structurally Checked (V3 Pending) Silver SVG (Spec 15 F1), got:\n{svg_text}"
    );

    // Confirm 1-to-1 parity with `oven mutate --suite soundness`
    let (mut_code, mut_json, _) = run_oven_json(
        &root,
        &["mutate", "--suite", "soundness", "--format", "json"],
    );
    assert_eq!(mut_code, 0, "oven mutate failed: {mut_json}");
    assert_eq!(mut_json["total"], sa["mutants_total"]);
    assert_eq!(mut_json["killed"], sa["mutants_killed"]);
    assert_eq!(mut_json["kill_rate"], sa["mutation_kill_rate"]);
}

/// Gate 5: Determinism, path-normalized hashing, lockfile/manifest sensitivity, and XML escaping.
#[test]
fn gate5_determinism_hash_sensitivity_and_xml_escaping() {
    let dir = temp_dir("gate5");
    let _guard = DirGuard(dir.clone());

    let proj = dir.join("proj_a&b");
    fs::create_dir_all(&proj).unwrap();
    let oven_file = proj.join("main.oven");
    let kitchen_file = proj.join("ProofOven.kitchen");
    let lock_file = proj.join("proofoven.lock");

    fs::write(&oven_file, CLEAN_L3_SINGLE).unwrap();
    fs::write(
        &kitchen_file,
        "[project]\nname = \"det_test\"\nentry = \"main.oven\"\n",
    )
    .unwrap();
    fs::write(&lock_file, "version = 1\ndigest = \"abc123\"\n").unwrap();

    // 1. Single-file target: relative from proj, relative from dir, absolute from temp_dir
    let svg1 = dir.join("s1.svg");
    let svg2 = dir.join("s2.svg");
    let svg3 = dir.join("s3.svg");

    let (c1, j1, _) = run_oven_json(
        &proj,
        &[
            "verify-artifact",
            "--format",
            "json",
            "--out-badge",
            svg1.to_str().unwrap(),
            "main.oven",
        ],
    );
    let (c2, j2, _) = run_oven_json(
        &dir,
        &[
            "verify-artifact",
            "--format",
            "json",
            "--out-badge",
            svg2.to_str().unwrap(),
            "proj_a&b/main.oven",
        ],
    );
    let (c3, j3, _) = run_oven_json(
        &std::env::temp_dir(),
        &[
            "verify-artifact",
            "--format",
            "json",
            "--out-badge",
            svg3.to_str().unwrap(),
            oven_file.to_str().unwrap(),
        ],
    );
    assert_eq!((c1, c2, c3), (0, 0, 0));
    assert_eq!(j1["artifact_blake3"], j2["artifact_blake3"]);
    assert_eq!(j1["artifact_blake3"], j3["artifact_blake3"]);
    assert_eq!(j1["hashed_files"], j2["hashed_files"]);
    assert_eq!(j1["hashed_files"], j3["hashed_files"]);
    assert_eq!(j1["kitchen_manifest_included"], true);
    assert_eq!(j1["lockfile_included"], true);

    let s1_bytes = fs::read_to_string(&svg1).unwrap();
    let s2_bytes = fs::read_to_string(&svg2).unwrap();
    let s3_bytes = fs::read_to_string(&svg3).unwrap();
    assert_eq!(s1_bytes, s2_bytes, "SVG must be byte-identical across cwds");
    assert_eq!(s1_bytes, s3_bytes, "SVG must be byte-identical across cwds");

    // XML sanity check on rendered SVG
    assert!(s1_bytes.starts_with("<?xml version=\"1.0\" encoding=\"UTF-8\"?>"));
    assert!(s1_bytes.contains("<svg ") && s1_bytes.trim_end().ends_with("</svg>"));
    assert!(
        !s1_bytes.contains("&&") && !s1_bytes.contains("a&b"),
        "SVG must never contain raw unescaped ampersands"
    );

    // 2. Directory target hash sensitivity: kitchen, lockfile, .oven, and rename
    let (_, base_dir_json, _) = run_oven_json(
        &dir,
        &["verify-artifact", "--format", "json", proj.to_str().unwrap()],
    );
    let base_hash = base_dir_json["artifact_blake3"].as_str().unwrap().to_string();
    let hashed = base_dir_json["hashed_files"].as_array().unwrap();
    assert_eq!(hashed.len(), 3);
    assert!(hashed.iter().any(|v| v == "ProofOven.kitchen"));
    assert!(hashed.iter().any(|v| v == "proofoven.lock"));
    assert!(hashed.iter().any(|v| v == "main.oven"));

    // 1-byte change in ProofOven.kitchen
    fs::write(
        &kitchen_file,
        "[project]\nname = \"det_tesu\"\nentry = \"main.oven\"\n",
    )
    .unwrap();
    let (_, j_k, _) = run_oven_json(
        &dir,
        &["verify-artifact", "--format", "json", proj.to_str().unwrap()],
    );
    assert_ne!(j_k["artifact_blake3"].as_str().unwrap(), base_hash);
    fs::write(
        &kitchen_file,
        "[project]\nname = \"det_test\"\nentry = \"main.oven\"\n",
    )
    .unwrap();

    // 1-byte change in proofoven.lock
    fs::write(&lock_file, "version = 1\ndigest = \"abc124\"\n").unwrap();
    let (_, j_l, _) = run_oven_json(
        &dir,
        &["verify-artifact", "--format", "json", proj.to_str().unwrap()],
    );
    assert_ne!(j_l["artifact_blake3"].as_str().unwrap(), base_hash);
    fs::write(&lock_file, "version = 1\ndigest = \"abc123\"\n").unwrap();

    // 1-byte change in main.oven
    fs::write(&oven_file, CLEAN_L3_SINGLE.replace("2 + 2", "2 + 3")).unwrap();
    let (_, j_o, _) = run_oven_json(
        &dir,
        &["verify-artifact", "--format", "json", proj.to_str().unwrap()],
    );
    assert_ne!(j_o["artifact_blake3"].as_str().unwrap(), base_hash);
    fs::write(&oven_file, CLEAN_L3_SINGLE).unwrap();

    // Rename main.oven -> renamed.oven (identical contents)
    let renamed = proj.join("renamed.oven");
    fs::rename(&oven_file, &renamed).unwrap();
    let (_, j_r, _) = run_oven_json(
        &dir,
        &["verify-artifact", "--format", "json", proj.to_str().unwrap()],
    );
    assert_ne!(
        j_r["artifact_blake3"].as_str().unwrap(),
        base_hash,
        "renaming a file with identical bytes MUST change artifact_blake3"
    );
}

/// Gate 6: Performance check (single L3 file + full self-hosted stdlib directory).
#[test]
fn gate6_performance_budgets() {
    let root = repo_root();
    let dir = temp_dir("gate6");
    let _guard = DirGuard(dir.clone());

    let l3_path = dir.join("perf_l3.oven");
    fs::write(&l3_path, CLEAN_L3_SINGLE).unwrap();

    // Warmup run
    let (warm_code, _, _) = run_oven_json(
        &root,
        &["verify-artifact", "--format", "json", l3_path.to_str().unwrap()],
    );
    assert_eq!(warm_code, 0);

    // Timed warm single L3 file
    let t0 = Instant::now();
    let (c_single, j_single, _) = run_oven_json(
        &root,
        &["verify-artifact", "--format", "json", l3_path.to_str().unwrap()],
    );
    let wall_single_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let inner_single_ms = j_single["elapsed_ms"].as_f64().unwrap_or(9999.0);
    assert_eq!(c_single, 0);
    // Wave 1' (Spec 15 F1): clean L3 V1/V2 awards Silver / Functional; reverts to Gold / Certified in Slice 1.
    assert_eq!(j_single["badge_tier"], "Silver / Functional");
    eprintln!(
        "[Gate 6] Single L3 file: inner={inner_single_ms:.2} ms, wall={wall_single_ms:.2} ms"
    );
    assert!(
        wall_single_ms < 500.0,
        "single L3 file exceeded generous CI wall budget: {wall_single_ms:.2} ms"
    );

    // Full self-hosted stdlib directory (verifies all modules + timings regardless of upstream bit-security target updates)
    let stdlib_dir = root.join("compiler/crates/proofoven-eval/stdlib");
    let t1 = Instant::now();
    let (_c_std, j_std, _) = run_oven_json(
        &root,
        &[
            "verify-artifact",
            "--format",
            "json",
            stdlib_dir.to_str().unwrap(),
        ],
    );
    let wall_std_ms = t1.elapsed().as_secs_f64() * 1000.0;
    let inner_std_ms = j_std["elapsed_ms"].as_f64().unwrap_or(9999.0);
    assert!(
        j_std["files_checked"].as_u64().unwrap_or(0) >= 12,
        "expected >= 12 stdlib files, got: {j_std}"
    );
    // Wave 1' (Spec 15 F3): 4 verified-reduction stdlib modules certify cleanly; 8 fail-closed on unchecked tactics.
    assert!(
        j_std["certificates_verified"].as_u64().unwrap_or(0) >= 4,
        "expected >= 4 certified stdlib theorems under Wave 1' F3, got: {j_std}"
    );
    eprintln!(
        "[Gate 6] Full stdlib ({} files, {} theorems, {} certified, tier={}): inner={inner_std_ms:.2} ms, wall={wall_std_ms:.2} ms",
        j_std["files_checked"],
        j_std["total_theorems"],
        j_std["certificates_verified"],
        j_std["badge_tier"],
    );
    assert!(
        wall_std_ms < 1000.0,
        "full stdlib directory exceeded 1000 ms wall budget: {wall_std_ms:.2} ms"
    );

    // Multi-file clean Gold L3 directory (12 files) -> Gold / Certified under 1000 ms
    let multi_gold_dir = dir.join("multi_gold_12");
    fs::create_dir_all(&multi_gold_dir).unwrap();
    for i in 0..12 {
        fs::write(multi_gold_dir.join(format!("mod_{i:02}.oven")), CLEAN_L3_SINGLE).unwrap();
    }
    let t2 = Instant::now();
    let (c_mg, j_mg, _) = run_oven_json(
        &root,
        &[
            "verify-artifact",
            "--format",
            "json",
            multi_gold_dir.to_str().unwrap(),
        ],
    );
    let wall_mg_ms = t2.elapsed().as_secs_f64() * 1000.0;
    let inner_mg_ms = j_mg["elapsed_ms"].as_f64().unwrap_or(9999.0);
    assert_eq!(c_mg, 0, "multi-gold dir failed: {j_mg}");
    // Wave 1' (Spec 15 F1): clean L3 V1/V2 awards Silver / Functional; reverts to Gold / Certified in Slice 1.
    assert_eq!(j_mg["badge_tier"], "Silver / Functional");
    assert_eq!(j_mg["files_checked"], 12);
    assert_eq!(j_mg["certificates_verified"], 12);
    eprintln!(
        "[Gate 6] 12-file Gold L3 dir: inner={inner_mg_ms:.2} ms, wall={wall_mg_ms:.2} ms"
    );
    assert!(
        wall_mg_ms < 1000.0,
        "12-file Gold L3 dir exceeded 1000 ms wall budget: {wall_mg_ms:.2} ms"
    );
}
