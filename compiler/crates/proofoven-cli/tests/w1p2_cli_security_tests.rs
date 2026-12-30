//! Wave W1 Pass-2 Track 3 CLI security & UX regression tests:
//! - W1-P2-28: Forbid swallowing failed theorem certifications in multi-theorem files (V1/V2/V3)
//! - W1-P2-29: Harden `oven verify-cert --source` against multi-theorem omission & open `admit`s
//! - W1-P2-30: False `🔥 BURNT` -> `◔ UNDERBAKED` on valid L3 proof under `--cert-v2`, plus algebraic `(g^a)^b === g^(a*b)`
//! - W1-P2-07: Standalone `oven verify-cert` plain output explicitly shows unbound source notice

use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

static TMP_SEQ: AtomicUsize = AtomicUsize::new(0);

fn oven_bin() -> &'static str {
    env!("CARGO_BIN_EXE_oven")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("repo root must exist")
}

struct DirGuard(PathBuf);
impl Drop for DirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn make_temp_dir(tag: &str) -> (PathBuf, DirGuard) {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "po_w1p2_cli_{tag}_{}_{}",
        std::process::id(),
        n
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    (dir.clone(), DirGuard(dir))
}

fn run_oven(args: &[&str]) -> Output {
    let path_env = {
        let home = std::env::var("HOME").unwrap_or_default();
        let orig = std::env::var("PATH").unwrap_or_default();
        format!("{home}/.bun/bin:{home}/.elan/bin:{home}/.local/bin:{home}/.cargo/bin:{orig}")
    };
    Command::new(oven_bin())
        .current_dir(repo_root())
        .env("PATH", path_env)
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

fn write_file(dir: &Path, name: &str, content: &str) -> PathBuf {
    let p = dir.join(name);
    fs::write(&p, content).expect("write temp file");
    p
}

#[test]
fn w1_p2_28_multi_theorem_v2_does_not_swallow_uncertified_theorem() {
    let (dir, _guard) = make_temp_dir("multi_v2");
    // Theorem 1 (`swap_equiv`) synthesizes a valid V2 cert.
    // Theorem 2 (`ddh_red`) uses a challenge-tuple reduction that V2 cannot lower yet.
    // Before W1-P2-28, Theorem 2's synthesis failure was silently swallowed and bake returned exit 0!
    let spec = write_file(
        &dir,
        "multi_v2.oven",
        r#"level L3
import std.assump.DDH

module MultiV2(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)

  game A0:
    x <-$ Bits(128)
    y <-$ Bits(128)
    return x xor y

  game A1:
    y <-$ Bits(128)
    x <-$ Bits(128)
    return x xor y

  theorem swap_equiv
    threat unbounded passive
    claim: A0 === A1
    bound: 0
  proof:
    A0 ~> A1 by egg | loss: 0

  game Real_EG:
    a <-$ Z_q
    b <-$ Z_q
    pk = g^a
    c1 = g^b
    c2 = m * g^(a * b)
    return (pk, c1, c2)

  game Ideal_EG:
    a <-$ Z_q
    b <-$ Z_q
    c <-$ Z_q
    pk = g^a
    c1 = g^b
    c2 = m * g^c
    return (pk, c1, c2)

  reduction Red_EG(ch) for DDH(G):
    (pk, c1, z) = ch
    c2 = m * z
    return (pk, c1, c2)

  theorem ddh_red
    assuming DDH(G)
    threat chosen-plaintext adversary (PPT)
    claim: Real_EG ~=_c Ideal_EG
    bound: Adv(DDH(G))
  proof:
    Real_EG ~> Ideal_EG by reduce DDH(G) using Red_EG | loss: Adv(DDH(G))
"#,
    );

    let out = run_oven(&[
        "bake",
        spec.to_str().unwrap(),
        "--no-lean",
        "--cert-v2",
        "--format",
        "json",
    ]);
    assert_eq!(
        out.status.code(),
        Some(3),
        "W1-P2-28: multi-theorem --cert-v2 with uncertified 2nd theorem MUST exit 3 (Underbaked):\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let j = parse_json(&out);
    assert_eq!(j["verdict"], "Underbaked", "got: {j}");
    let diags = j["diagnostics"].as_array().expect("diagnostics array");
    assert!(
        diags.iter().any(|d| {
            d["code"] == "E_CERT_REJECTED"
                && d["message"].as_str().unwrap_or("").contains("ddh_red")
        }),
        "W1-P2-28: expected E_CERT_REJECTED naming `ddh_red`, got: {diags:?}"
    );
}

#[test]
fn w1_p2_29_verify_cert_source_rejects_omitted_theorems_and_open_admits() {
    let (dir, _guard) = make_temp_dir("source_omission");

    // 1. Multi-theorem V1/V2 file: emit full array cert, strip 2nd theorem so only 1st remains ->
    //    `verify-cert --source` MUST reject with E_CERT_SOURCE_MISMATCH naming omitted theorem!
    let multi_src = r#"level L3

module TwoTheorems:
  game A0:
    x <-$ Bits(128)
    y <-$ Bits(128)
    return x xor y

  game A1:
    y <-$ Bits(128)
    x <-$ Bits(128)
    return x xor y

  theorem thm_one
    threat unbounded passive
    claim: A0 === A1
    bound: 0
  proof:
    A0 ~> A1 by egg | loss: 0

  theorem thm_two
    threat unbounded passive
    claim: A1 === A0
    bound: 0
  proof:
    A1 ~> A0 by egg | loss: 0
"#;
    let multi_file = write_file(&dir, "two_theorems.oven", multi_src);

    for (tag, extra_bake_flags) in [("v1", vec!["--certify-rust"]), ("v2", vec!["--cert-v2", "--certify-rust"])] {
        let full_cert = dir.join(format!("full_{tag}.cert.json"));
        let mut args = vec!["bake", multi_file.to_str().unwrap()];
        args.extend(extra_bake_flags);
        args.extend(["--emit-cert", full_cert.to_str().unwrap(), "--format", "json"]);
        let bk = run_oven(&args);
        assert_eq!(
            bk.status.code(),
            Some(0),
            "[{tag}] bake two_theorems failed:\n{}",
            String::from_utf8_lossy(&bk.stdout)
        );

        // Full cert passes verify-cert --source
        let ok_vc = run_oven(&[
            "verify-cert",
            full_cert.to_str().unwrap(),
            "--source",
            multi_file.to_str().unwrap(),
            "--format",
            "json",
        ]);
        assert_eq!(
            ok_vc.status.code(),
            Some(0),
            "[{tag}] full cert verify-cert --source failed:\n{}",
            String::from_utf8_lossy(&ok_vc.stdout)
        );

        // Strip second theorem cert -> partial cert covering only `thm_one`
        let arr: Vec<Value> =
            serde_json::from_str(&fs::read_to_string(&full_cert).unwrap()).expect("cert array");
        assert_eq!(arr.len(), 2, "[{tag}] expected 2 certs");
        let partial_cert = write_file(
            &dir,
            &format!("partial_{tag}.cert.json"),
            &serde_json::to_string_pretty(&arr[0]).unwrap(),
        );

        let rej = run_oven(&[
            "verify-cert",
            partial_cert.to_str().unwrap(),
            "--source",
            multi_file.to_str().unwrap(),
            "--format",
            "json",
        ]);
        assert_ne!(
            rej.status.code(),
            Some(0),
            "[{tag}] W1-P2-29: partial cert omitting `thm_two` MUST fail verify-cert --source:\n{}",
            String::from_utf8_lossy(&rej.stdout)
        );
        let rj = parse_json(&rej);
        assert_eq!(rj["diagnostic_code"], "E_CERT_SOURCE_MISMATCH", "[{tag}]: {rj}");
        let reasons = rj["source_mismatch_reasons"]
            .as_array()
            .expect("source_mismatch_reasons")
            .iter()
            .filter_map(|v| v.as_str())
            .collect::<Vec<_>>()
            .join("\n");
        assert!(
            reasons.contains("thm_two"),
            "[{tag}] W1-P2-29: expected omitted `thm_two` in reasons:\n{reasons}"
        );
    }

    // 2. Source file with an open `admit` in a 2nd theorem (at L2 so bake emits cert for thm_one):
    //    `verify-cert --source` MUST reject because `<file.oven>` has an open admit!
    let admitted_src = r#"level L2

module WithAdmit:
  game A0:
    x <-$ Bits(128)
    y <-$ Bits(128)
    return x xor y

  game A1:
    y <-$ Bits(128)
    x <-$ Bits(128)
    return x xor y

  theorem thm_good
    threat unbounded passive
    claim: A0 === A1
    bound: 0
  proof:
    A0 ~> A1 by egg | loss: 0

  theorem thm_admitted
    threat unbounded passive
    claim: A0 === A1
    bound: 0
  proof:
    A0 ~> A1 by admit("open gap") | loss: 0
"#;
    let admit_file = write_file(&dir, "with_admit.oven", admitted_src);
    let admit_cert = dir.join("admit.cert.json");
    let _ = run_oven(&[
        "bake",
        admit_file.to_str().unwrap(),
        "--certify-rust",
        "--emit-cert",
        admit_cert.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert!(admit_cert.is_file(), "expected emitted cert for L2 file");
    let vc_admit = run_oven(&[
        "verify-cert",
        admit_cert.to_str().unwrap(),
        "--source",
        admit_file.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_ne!(
        vc_admit.status.code(),
        Some(0),
        "W1-P2-29: verify-cert --source MUST reject source containing open admit:\n{}",
        String::from_utf8_lossy(&vc_admit.stdout)
    );
    let aj = parse_json(&vc_admit);
    assert_eq!(aj["diagnostic_code"], "E_CERT_SOURCE_MISMATCH", "{aj}");
    let areasons = aj["source_mismatch_reasons"]
        .as_array()
        .expect("source_mismatch_reasons")
        .iter()
        .filter_map(|v| v.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        areasons.contains("admit"),
        "W1-P2-29: expected open admit mentioned in mismatch reasons:\n{areasons}"
    );
}

#[test]
fn w1_p2_30_cert_v2_unsupported_is_underbaked_not_burnt_and_algebraic_gexp_passes() {
    // 1. Existing oracle fixture `w1_38_rt10_bake_cert_v2_empty.oven` (valid Stage-3 ElGamal DDH
    //    whose challenge-tuple reduction is not lowered to V2):
    //    MUST fail closed (exit 3 != 0) with E_CERT_REJECTED and verdict `Underbaked` (NOT `Burnt`!).
    let out = run_oven(&[
        "bake",
        "--no-lean",
        "--cert-v2",
        "specs/17-verified-reliability/oracles/fixtures/w1/w1_38_rt10_bake_cert_v2_empty.oven",
        "--format",
        "json",
    ]);
    assert_eq!(
        out.status.code(),
        Some(3),
        "W1-P2-30: unsupported --cert-v2 pattern must exit 3 (Underbaked, not Burnt):\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let j = parse_json(&out);
    assert_eq!(
        j["verdict"], "Underbaked",
        "W1-P2-30: must be Underbaked (NOT Burnt): {j}"
    );
    assert!(
        j["diagnostics"]
            .as_array()
            .is_some_and(|ds| ds.iter().any(|d| d["code"] == "E_CERT_REJECTED")),
        "W1-P2-30: must still emit E_CERT_REJECTED (preserving w1_38_rt10_bake_cert_v2_empty): {j}"
    );

    // 2. Basic L3 algebraic game `(g^a)^b === g^(a * b)` synthesizes valid V2 cert and dual-verifies!
    let (dir, _guard) = make_temp_dir("alg_v2");
    let alg_file = write_file(
        &dir,
        "alg_gexp.oven",
        r#"level L3
module AlgGexp:
  game G0:
    a <-$ Z_q
    b <-$ Z_q
    return (g^a)^b

  game G1:
    a <-$ Z_q
    b <-$ Z_q
    return g^(a * b)

  theorem dh_exp_law
    threat unbounded passive
    claim: G0 === G1
    bound: 0
  proof:
    G0 ~> G1 by egg | loss: 0
"#,
    );
    let alg_out = run_oven(&[
        "bake",
        alg_file.to_str().unwrap(),
        "--cert-v2",
        "--certify-both",
        "--format",
        "json",
    ]);
    assert_eq!(
        alg_out.status.code(),
        Some(0),
        "W1-P2-30: algebraic (g^a)^b === g^(a*b) under --cert-v2 --certify-both must pass:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&alg_out.stdout),
        String::from_utf8_lossy(&alg_out.stderr)
    );
    let aj = parse_json(&alg_out);
    assert_eq!(aj["verdict"], "Proofed");
    let diffs = aj["differential_certs"].as_array().expect("differential_certs");
    assert_eq!(diffs.len(), 1);
    assert_eq!(diffs[0]["rust_ok"], true);
    assert_eq!(diffs[0]["lean_ok"], true);
    assert_eq!(diffs[0]["agreed"], true);
}

#[test]
fn w1_p2_07_standalone_verify_cert_plain_notes_unbound_source() {
    let (dir, _guard) = make_temp_dir("unbound_ux");

    // Emit V1, V2, V3, and V3Correct certs and run standalone `verify-cert <cert> --format plain`
    let v1_cert = dir.join("v1.cert.json");
    let v2_cert = dir.join("v2.cert.json");
    let v3_cert = dir.join("v3.cert.json");
    let corr_cert = dir.join("corr.cert.json");

    let simple_v2_src = write_file(
        &dir,
        "simple_v2.oven",
        r#"level L3
module SimpleV2:
  game G0:
    x <-$ Bits(128)
    y <-$ Bits(128)
    return x xor y
  game G1:
    y <-$ Bits(128)
    x <-$ Bits(128)
    return x xor y
  theorem swap_ok
    threat unbounded passive
    claim: G0 === G1
    bound: 0
  proof:
    G0 ~> G1 by egg | loss: 0
"#,
    );

    assert_eq!(
        run_oven(&[
            "bake",
            simple_v2_src.to_str().unwrap(),
            "--certify-rust",
            "--emit-cert",
            v1_cert.to_str().unwrap(),
            "--format",
            "json",
        ])
        .status
        .code(),
        Some(0)
    );
    assert_eq!(
        run_oven(&[
            "bake",
            simple_v2_src.to_str().unwrap(),
            "--cert-v2",
            "--certify-rust",
            "--emit-cert",
            v2_cert.to_str().unwrap(),
            "--format",
            "json",
        ])
        .status
        .code(),
        Some(0)
    );
    assert_eq!(
        run_oven(&[
            "bake",
            "tests/phase11_slice1/elgamal_ind_cpa_v3.oven",
            "--emit-cert",
            v3_cert.to_str().unwrap(),
            "--format",
            "json",
        ])
        .status
        .code(),
        Some(0)
    );
    assert_eq!(
        run_oven(&[
            "bake",
            "tests/phase11_wave7/xor_otp_symenc.oven",
            "--emit-cert",
            corr_cert.to_str().unwrap(),
            "--format",
            "json",
        ])
        .status
        .code(),
        Some(0)
    );

    for (tag, path) in [
        ("V1", &v1_cert),
        ("V2", &v2_cert),
        ("V3", &v3_cert),
        ("V3Correct", &corr_cert),
    ] {
        let out = run_oven(&["verify-cert", path.to_str().unwrap(), "--format", "plain"]);
        assert_eq!(
            out.status.code(),
            Some(0),
            "[{tag}] standalone verify-cert failed:\n{}",
            String::from_utf8_lossy(&out.stdout)
        );
        let txt = String::from_utf8_lossy(&out.stdout);
        assert!(
            txt.contains("Source   (unbound — pass --source <file.oven> to bind claims to source)"),
            "[{tag}] W1-P2-07: missing unbound source notice in plain output:\n{txt}"
        );
    }
}
