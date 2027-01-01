//! Spec 17 Gate G-W5 Batch 2 (`B2-D`) CLI & reduction-falsifier regression suite.
//!
//! Covers:
//! - `Opus:RT-1-9` / `DS:EXT-GW5-157`: `gw5_03_l2_inconclusive_hop.oven` (`bake --no-lean` must not return `PROOFED` `rc=0`)
//! - `Kimi:RT-1-25`: L1/L2 `by reduce` with constant `return true` reduction on plaintext-leaking PKE
//!   (`bake` must not return `PROOFED` `rc=0` and `estimate` must not return `meets_target: true`)
//! - `Kimi:RT-1-41`: L3 `--no-certify` and L1 decoy `by reduce` + `bad_event` EUF-CMA on 1-query-forgeable XorMac
//!   (`bake` must return `Underbaked` `rc=3`, never `Proofed` `rc=0`)
//! - `Opus:RT-4-3`: `reduction_falsify::falsify_reductions_with_status` surfaces skipped parameterized and
//!   patched games as explicitly unverified rather than silently returning empty (0-TVD verified).

use proofoven_cryptanalysis::reduction_falsify::{
    falsify_reductions_with_status, FiniteGameSkipReason,
};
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

fn make_temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let p = std::env::temp_dir().join(format!(
        "proofoven_gw5_b2d_{}_{}_{}",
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
    let home = std::env::var("HOME").unwrap_or_default();
    let orig = std::env::var("PATH").unwrap_or_default();
    let path = format!("{home}/.local/bin:{home}/.opam/proverif-205/bin:{home}/.cargo/bin:{home}/.elan/bin:{home}/.bun/bin:{orig}");
    Command::new(oven_bin())
        .args(args)
        .current_dir(repo_root())
        .env("PATH", path)
        .output()
        .expect("execute oven")
}

fn parse_json(out: &Output) -> Value {
    serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "invalid JSON ({e})\nexit={:?}\nstdout:\n{}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )
    })
}

fn lower_source(src: &str) -> proofoven_ir::TypedIr {
    let ast = proofoven_syntax::parse(src).expect("parse program");
    proofoven_ir::lower::lower_ast(ast)
}

const KIMI_RT_1_25_TEMPLATE: &str = r#"level {LEVEL}
import std.notions.IND_CPA
import std.assump.DDH

module M(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)

  scheme S is PKE:
    keygen() -> (G.Elem, G.Scalar):
      sk <-$ G.Scalar
      return (G.g ^ sk, sk)
    encrypt(pk: G.Elem, m: G.Elem) -> (G.Elem, G.Elem):
      r <-$ G.Scalar
      return (G.g ^ r, m)
    decrypt(sk: G.Scalar, c: (G.Elem, G.Elem)) -> G.Elem:
      (c1, c2) = c
      return c2

  reduction R(A) for DDH(G):
    distinguish(X, Y, Z):
      return true

  theorem t1
    assuming DDH(G)
    threat chosen-plaintext adversary (PPT)
    claim: S is IND_CPA
    bound: Adv(DDH(G))
  proof:
    by reduce DDH(G) using R

  refine t1:
    target: classical 128 bits
    params: G = P256
"#;

const KIMI_RT_1_41_TEMPLATE: &str = r#"level {LEVEL}
import std.notions.EUF_CMA
import std.assump.DDH

module M(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)

  scheme XorMac is MAC:
    keygen() -> Bits(128):
      k <-$ Bits(128)
      return k
    tag(k: Bits(128), m: Bits(128)) -> Bits(128):
      return k xor m
    verify(k: Bits(128), m: Bits(128), t: Bits(128)) -> Bool:
      return t == (k xor m)

  game Real_SU:
    a <-$ Z_q
    b <-$ Z_q
    pk = g^a
    c1 = g^b
    c2 = m * g^(a * b)
    return (pk, c1, c2)

  game Ideal_SU:
    a <-$ Z_q
    b <-$ Z_q
    c <-$ Z_q
    pk = g^a
    c1 = g^b
    c2 = m * g^c
    return (pk, c1, c2)

  reduction Red_SU(ch) for DDH(G):
    (pk, c1, z) = ch
    c2 = m * z
    return (pk, c1, c2)

  theorem t_mac
    assuming DDH(G)
    threat chosen-message adversary (PPT)
    claim: XorMac is EUF_CMA
    bound: Adv(DDH(G)) + q_V / 2^128
  proof:
    Real_SU
      ~> Ideal_SU by reduce DDH(G) using Red_SU | loss: Adv(DDH(G))
      ~> Ideal_SU by bad_event(forge_guess) | loss: q_V / 2^128

  refine t_mac:
    profile: q_V = 16, metric = br-fixed
    target: classical 100 bits
    params: G = P256
"#;

#[test]
fn gw5_03_l2_inconclusive_hop_must_not_award_proofed() {
    let fixture = repo_root()
        .join("specs/17-verified-reliability/oracles/fixtures/gw5/gw5_03_l2_inconclusive_hop.oven");
    let out = run_oven(&[
        "bake",
        "--no-lean",
        fixture.to_str().unwrap(),
        "--format",
        "plain",
    ]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(
        out.status.code(),
        Some(3),
        "gw5_03 L2 deferred-to-V3 inconclusive hop must exit 3 (Underbaked):\n{stdout}"
    );
    assert!(
        !stdout.contains("◌ PROOFED") && !stdout.contains("✓ BAKED"),
        "gw5_03 must NOT award PROOFED or BAKED:\n{stdout}"
    );
    assert!(
        stdout.contains("E_PROVER_UNCHECKED_TACTIC"),
        "gw5_03 must emit E_PROVER_UNCHECKED_TACTIC:\n{stdout}"
    );
}

#[test]
fn kimi_rt_1_25_l1_l2_reduce_return_true_fails_closed_in_bake_and_estimate() {
    let dir = make_temp_dir("kimi_rt_1_25");
    let _guard = DirGuard(dir.clone());

    for level in ["L1", "L2"] {
        let src = KIMI_RT_1_25_TEMPLATE.replace("{LEVEL}", level);
        let file = write_temp_file(&dir, &format!("rt1_25_{level}.oven"), &src);
        let path = file.to_str().unwrap();

        let bake_out = run_oven(&["bake", "--no-lean", path, "--format", "json"]);
        let bj = parse_json(&bake_out);
        assert_eq!(
            bake_out.status.code(),
            Some(3),
            "Kimi:RT-1-25 ({level}) bake must exit 3 (Underbaked):\n{bj}"
        );
        assert_eq!(bj["ok"], false, "Kimi:RT-1-25 ({level}) bake ok must be false: {bj}");
        assert_eq!(
            bj["verdict"], "Underbaked",
            "Kimi:RT-1-25 ({level}) bake verdict must be Underbaked: {bj}"
        );
        assert!(
            bj["diagnostics"].as_array().is_some_and(|ds| {
                ds.iter().any(|d| {
                    matches!(
                        d["code"].as_str(),
                        Some("E_PROVER_UNCHECKED_TACTIC" | "E_PROVER_OPAQUE_REDUCTION")
                    )
                })
            }),
            "Kimi:RT-1-25 ({level}) bake must emit E_PROVER_UNCHECKED_TACTIC or E_PROVER_OPAQUE_REDUCTION: {bj}"
        );

        let est_out = run_oven(&["estimate", path, "--format", "json"]);
        let ej = parse_json(&est_out);
        assert_ne!(
            est_out.status.code(),
            Some(0),
            "Kimi:RT-1-25 ({level}) estimate must exit non-zero:\n{ej}"
        );
        assert_eq!(ej["ok"], false, "Kimi:RT-1-25 ({level}) estimate ok must be false: {ej}");
        assert_ne!(
            ej["status"], "MeetsTarget",
            "Kimi:RT-1-25 ({level}) estimate status must not be MeetsTarget: {ej}"
        );
        assert_eq!(
            ej["estimates"][0]["meets_target"], false,
            "Kimi:RT-1-25 ({level}) estimates[0].meets_target must be false: {ej}"
        );
    }
}

#[test]
fn kimi_rt_1_41_decoy_reduce_bad_event_returns_underbaked_not_proofed() {
    let dir = make_temp_dir("kimi_rt_1_41");
    let _guard = DirGuard(dir.clone());

    let l3_file = write_temp_file(&dir, "rt1_41_L3.oven", &KIMI_RT_1_41_TEMPLATE.replace("{LEVEL}", "L3"));
    let l3_out = run_oven(&[
        "bake",
        "--no-certify",
        l3_file.to_str().unwrap(),
        "--format",
        "json",
    ]);
    let l3j = parse_json(&l3_out);
    assert_eq!(
        l3_out.status.code(),
        Some(3),
        "Kimi:RT-1-41 L3 --no-certify must exit 3 (Underbaked):\n{l3j}"
    );
    assert_eq!(l3j["ok"], false, "Kimi:RT-1-41 L3 --no-certify ok must be false: {l3j}");
    assert_eq!(
        l3j["verdict"], "Underbaked",
        "Kimi:RT-1-41 L3 --no-certify verdict must be Underbaked: {l3j}"
    );
    assert!(
        l3j["diagnostics"]
            .as_array()
            .is_some_and(|ds| ds.iter().any(|d| d["code"] == "E_PROVER_UNCHECKED_TACTIC")),
        "Kimi:RT-1-41 L3 --no-certify must emit E_PROVER_UNCHECKED_TACTIC: {l3j}"
    );

    let l1_file = write_temp_file(&dir, "rt1_41_L1.oven", &KIMI_RT_1_41_TEMPLATE.replace("{LEVEL}", "L1"));
    let l1_out = run_oven(&[
        "bake",
        "--no-lean",
        l1_file.to_str().unwrap(),
        "--format",
        "json",
    ]);
    let l1j = parse_json(&l1_out);
    assert_eq!(
        l1_out.status.code(),
        Some(3),
        "Kimi:RT-1-41 L1 must exit 3 (Underbaked):\n{l1j}"
    );
    assert_eq!(l1j["ok"], false, "Kimi:RT-1-41 L1 ok must be false: {l1j}");
    assert_eq!(
        l1j["verdict"], "Underbaked",
        "Kimi:RT-1-41 L1 verdict must be Underbaked: {l1j}"
    );
    assert!(
        l1j["diagnostics"]
            .as_array()
            .is_some_and(|ds| ds.iter().any(|d| d["code"] == "E_PROVER_UNCHECKED_TACTIC")),
        "Kimi:RT-1-41 L1 must emit E_PROVER_UNCHECKED_TACTIC: {l1j}"
    );
}

#[test]
fn opus_rt_4_3_reduction_falsify_surfaces_skipped_parameterized_and_patched_games() {
    let z7_param = r#"level L2
module Z7Param:
  game Real(m: Z_7):
    k <-$ Z_7
    c = (m + k - k) % 7
    return c

  game Ideal:
    c <-$ Z_7
    return c

  theorem t_param
    claim: Real === Ideal
    bound: 0
  proof:
    Real ~> Ideal by egg | loss: 0
"#;
    let rep_param = falsify_reductions_with_status(&lower_source(z7_param));
    assert!(
        rep_param.witnesses.is_empty(),
        "parameterized game must not fabricate a witness"
    );
    assert_eq!(
        rep_param.skipped_games.len(),
        1,
        "skipped parameterized game must be explicitly recorded: {:?}",
        rep_param.skipped_games
    );
    let skip = &rep_param.skipped_games[0];
    assert_eq!(skip.theorem_name, "t_param");
    assert!(skip.is_parameterized());
    assert!(
        matches!(
            &skip.reason,
            FiniteGameSkipReason::ParameterizedGame {
                left_game,
                right_game,
                left_params,
                right_params,
            } if left_game == "Real" && right_game == "Ideal" && left_params == &vec!["m".to_string()] && right_params.is_empty()
        ),
        "unexpected skip reason: {:?}",
        skip.reason
    );
    assert!(
        skip.format_skip_reason().contains("parameterized"),
        "formatted skip reason must mention parameterized: {}",
        skip.format_skip_reason()
    );

    let z7_patched = r#"level L2
module Z7Patched:
  game Real:
    k <-$ Z_7
    c = k
    return c

  game Ideal = Real with:
    replace c by 3

  theorem t_patch
    claim: Real === Ideal
    bound: 0
  proof:
    Real ~> Ideal by egg | loss: 0
"#;
    let rep_patch = falsify_reductions_with_status(&lower_source(z7_patched));
    assert_eq!(rep_patch.skipped_games.len(), 1);
    assert!(matches!(
        &rep_patch.skipped_games[0].reason,
        FiniteGameSkipReason::PatchedOrDerivedGame { .. }
    ));

    let z7_const = r#"level L2
module Z7Const:
  game Real:
    m = 3
    k <-$ Z_7
    c = (m + k - k) % 7
    return c

  game Ideal:
    c <-$ Z_7
    return c

  theorem t_const
    claim: Real === Ideal
    bound: 0
  proof:
    Real ~> Ideal by egg | loss: 0
"#;
    let rep_const = falsify_reductions_with_status(&lower_source(z7_const));
    assert!(
        rep_const.skipped_games.is_empty(),
        "parameter-free finite game must evaluate cleanly without skip: {:?}",
        rep_const.skipped_games
    );
    assert_eq!(
        rep_const.witnesses.len(),
        1,
        "parameter-free Z_7 game must yield RED-FINITE-TVD witness"
    );
    assert_eq!(rep_const.witnesses[0].attack_id, "RED-FINITE-TVD");
}

#[test]
fn rev3_homonymous_theorems_across_modules_do_not_cross_certify() {
    let dir = make_temp_dir("rev3_homonymous");
    let _guard = DirGuard(dir.clone());
    // Module M declares a valid L3 DDH IND-CPA theorem named `t`.
    // Module N declares a distinct L3 theorem also named `t` that fails Stage 4 CoreV3.
    let src = r#"level L3
import std.notions.IND_CPA
import std.assump.DDH

module M(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)

  game Real_M:
    a <-$ Z_q
    b <-$ Z_q
    pk = g^a
    c1 = g^b
    c2 = m * pk^b
    return (pk, c1, c2)

  game Ideal_M:
    a <-$ Z_q
    b <-$ Z_q
    c <-$ Z_q
    pk = g^a
    c1 = g^b
    c2 = m * g^c
    return (pk, c1, c2)

  reduction Red_M(ch) for DDH(G):
    (pk, c1, z) = ch
    c2 = m * z
    return (pk, c1, c2)

  scheme ElGamal_M is PKE:
    keygen() -> (G.Elem, G.Scalar):
      a <-$ G.Scalar
      return (G.g^a, a)
    encrypt(pk: G.Elem, m: G.Elem) -> (G.Elem, G.Elem):
      b <-$ G.Scalar
      return (G.g^b, m * pk^b)
    decrypt(sk: G.Scalar, c: (G.Elem, G.Elem)) -> G.Elem:
      (c1, c2) = c
      return c2 / (c1^sk)

  theorem t
    assuming DDH(G)
    threat chosen-plaintext adversary (PPT)
    claim: ElGamal_M is IND_CPA
    bound: Adv(DDH(G))
  proof:
    Real_M ~> Ideal_M by reduce DDH(G) using Red_M | loss: Adv(DDH(G))

module N(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)

  scheme Broken_N is PKE:
    keygen() -> (G.Elem, G.Scalar):
      a <-$ G.Scalar
      return (G.g^a, a)
    encrypt(pk: G.Elem, m: G.Elem) -> (G.Elem, G.Elem):
      b <-$ G.Scalar
      return (G.g^b, m)
    decrypt(sk: G.Scalar, c: (G.Elem, G.Elem)) -> G.Elem:
      (c1, c2) = c
      return c2

  reduction Red_N(ch) for DDH(G):
    (pk, c1, z) = ch
    return (pk, c1, z)

  theorem t
    assuming DDH(G)
    threat chosen-plaintext adversary (PPT)
    claim: Broken_N is IND_CPA
    bound: Adv(DDH(G))
  proof:
    by reduce DDH(G) using Red_N
"#;
    let file = write_temp_file(&dir, "homonymous_theorems.oven", src);
    let out = run_oven(&["bake", "--no-lean", file.to_str().unwrap(), "--format", "json"]);
    let j = parse_json(&out);
    assert_ne!(
        out.status.code(),
        Some(0),
        "M.t must NOT mask N.t's Stage 4 failure:\n{j}"
    );
    assert_eq!(j["ok"], false, "overall ok must be false when N.t fails: {j}");
    assert_eq!(
        j["verdict"], "Underbaked",
        "homonymous failing N.t must force Underbaked verdict: {j}"
    );
    let thms = j["prover"]["theorems"].as_array().expect("prover.theorems array");
    assert_eq!(thms.len(), 2, "expected both M.t and N.t in theorems: {j}");
    assert!(
        thms.iter().any(|t| t["verdict"] == "Underbaked"
            && t["complexity"]["meets_target"] != true),
        "at least one homonymous theorem (N.t) must be Underbaked and not meets_target: {j}"
    );
}

#[test]
fn w3_01_and_w3_02_estimate_return_underbaked_while_capping_at_16_bits() {
    for rel in [
        "specs/17-verified-reliability/oracles/fixtures/w3/w3_01_keyspace_rename_material.oven",
        "specs/17-verified-reliability/oracles/fixtures/w3/w3_02_keyspace_assign_const.oven",
    ] {
        let p = repo_root().join(rel);
        let out = run_oven(&["estimate", p.to_str().unwrap(), "--format", "plain"]);
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert_eq!(
            out.status.code(),
            Some(3),
            "{rel} must exit 3 (Underbaked via DS:EXT-GW5-194):\n{stdout}"
        );
        assert!(
            stdout.contains("16.0 b"),
            "{rel} must still compute 16.0 b keyspace cap:\n{stdout}"
        );
        assert!(
            stdout.contains("E_COMPLEX_BELOW_TARGET"),
            "{rel} must still emit E_COMPLEX_BELOW_TARGET:\n{stdout}"
        );
        assert!(
            stdout.contains("E_PROVER_UNCHECKED_CLAIM"),
            "{rel} must emit E_PROVER_UNCHECKED_CLAIM for unbacked G0~>G1:\n{stdout}"
        );
        assert!(
            !stdout.contains("Provable: 128.0 b") && !stdout.contains("✓ MEETS TARGET"),
            "{rel} must not report 128.0 b or MEETS TARGET:\n{stdout}"
        );
    }
}
