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

// ============================================================================
// G-W1 Track D External Security Regressions (G1, G2, G3, G4, G5, G7)
// ============================================================================

#[test]
fn gw1_g1_rejects_shadowed_vacuous_assumptions_across_slices() {
    let (dir, _guard) = make_temp_dir("gw1_g1_shadow");

    // 1. Slice 4: vacuous `OT_IND(D)` with identical `Real`/`Ideal` on different lines
    //    (previously bypassed `format!("{:?}", s.node)` due to differing spans!)
    let honest_hybrid = fs::read_to_string(
        repo_root().join("tests/phase11_slices234/hybrid_pke_kem_dem_v3.oven"),
    )
    .expect("read hybrid fixture");
    let vacuous_ot_ind = honest_hybrid.replace(
        r#"assumption OT_IND(D):
  game Real(A: adversary):
    k <-$ Bits(128)
    (m0, m1) <- A.choose()
    c <- D.encrypt(k, m0)
    out <- A.guess(c)
    return out

  game Ideal(A: adversary):
    k <-$ Bits(128)
    (m0, m1) <- A.choose()
    c <- D.encrypt(k, m1)
    out <- A.guess(c)
    return out"#,
        r#"assumption OT_IND(D):
  game Real(A: adversary):
    return false

  game Ideal(A: adversary):
    return false"#,
    );
    assert_ne!(vacuous_ot_ind, honest_hybrid);
    let f_vac_ot = write_file(&dir, "vacuous_ot_ind.oven", &vacuous_ot_ind);
    let out = run_oven(&["bake", f_vac_ot.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        out.status.code(),
        Some(0),
        "G1: vacuous OT_IND(D) on different lines MUST be rejected:\n{}",
        String::from_utf8_lossy(&out.stdout)
    );

    // 1b. Slice 4: `OT_IND(D)` encrypting `m0` in BOTH Real and Ideal (identical games on diff lines)
    let same_msg_ot = honest_hybrid.replace("c <- D.encrypt(k, m1)", "c <- D.encrypt(k, m0)");
    assert_ne!(same_msg_ot, honest_hybrid);
    let f_same_ot = write_file(&dir, "same_msg_ot_ind.oven", &same_msg_ot);
    let out_same = run_oven(&["bake", f_same_ot.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        out_same.status.code(),
        Some(0),
        "G1: OT_IND(D) encrypting m0 in both games MUST be rejected:\n{}",
        String::from_utf8_lossy(&out_same.stdout)
    );

    // 1c. Slice 4: local vacuous `assumption IND_CPA(K)` shadowing stdlib
    let vacuous_kem_ind = format!(
        "{}\n",
        honest_hybrid.replace(
            "import std.notions.IND_CPA",
            r#"import std.notions.IND_CPA

assumption IND_CPA(K):
  game Real(A: adversary):
    return false
  game Ideal(A: adversary):
    return true"#
        )
    );
    let f_vac_kem = write_file(&dir, "vacuous_kem_ind.oven", &vacuous_kem_ind);
    let out_kem = run_oven(&["bake", f_vac_kem.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        out_kem.status.code(),
        Some(0),
        "G1: shadowed vacuous IND_CPA(K) MUST be rejected:\n{}",
        String::from_utf8_lossy(&out_kem.stdout)
    );

    // 2. Slice 1: local vacuous `assumption DDH(G)` shadowing `std.assump.DDH`
    let honest_eg = fs::read_to_string(
        repo_root().join("tests/phase11_slice1/elgamal_ind_cpa_v3.oven"),
    )
    .expect("read elgamal fixture");
    let vacuous_ddh = honest_eg.replace(
        "import std.assump.DDH",
        r#"import std.assump.DDH

assumption DDH(G):
  game Real(B: adversary):
    return false
  game Ideal(B: adversary):
    return false"#,
    );
    assert_ne!(vacuous_ddh, honest_eg);
    let f_vac_ddh = write_file(&dir, "vacuous_ddh.oven", &vacuous_ddh);
    let out_ddh = run_oven(&["bake", f_vac_ddh.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        out_ddh.status.code(),
        Some(0),
        "G1: local vacuous DDH(G) shadowing stdlib MUST be rejected:\n{}",
        String::from_utf8_lossy(&out_ddh.stdout)
    );

    // 3. Slice 2: local vacuous `assumption PRF(F)` shadowing `std.assump.PRF`
    let honest_mac = fs::read_to_string(
        repo_root().join("tests/phase11_slices234/prf_mac_euf_cma_v3.oven"),
    )
    .expect("read mac fixture");
    let vacuous_prf = honest_mac.replace(
        "import std.assump.PRF",
        r#"import std.assump.PRF

assumption PRF(F):
  game Real(B: adversary):
    return false
  game Ideal(B: adversary):
    return false"#,
    );
    assert_ne!(vacuous_prf, honest_mac);
    let f_vac_prf = write_file(&dir, "vacuous_prf.oven", &vacuous_prf);
    let out_prf = run_oven(&["bake", f_vac_prf.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        out_prf.status.code(),
        Some(0),
        "G1: local vacuous PRF(F) shadowing stdlib MUST be rejected:\n{}",
        String::from_utf8_lossy(&out_prf.stdout)
    );
}

#[test]
fn gw1_g2_and_g3_hybrid_notion_enforcement_and_two_theorem_source_binding() {
    let (dir, _guard) = make_temp_dir("gw1_g2_g3_hybrid");
    let hybrid_fixture = repo_root().join("tests/phase11_slices234/hybrid_pke_kem_dem_v3.oven");
    let honest_hybrid = fs::read_to_string(&hybrid_fixture).expect("read hybrid fixture");

    // G2: `claim: HybridPKE is IND_CCA2` MUST be rejected!
    let cca2_claim = honest_hybrid.replace("claim: HybridPKE is IND_CPA", "claim: HybridPKE is IND_CCA2");
    assert_ne!(cca2_claim, honest_hybrid);
    let f_cca2 = write_file(&dir, "hybrid_cca2.oven", &cca2_claim);
    let out_cca2 = run_oven(&["bake", f_cca2.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        out_cca2.status.code(),
        Some(0),
        "G2: HybridPKE is IND_CCA2 MUST be rejected:\n{}",
        String::from_utf8_lossy(&out_cca2.stdout)
    );

    // Emit valid 1-theorem HybridPKE V3 cert
    let valid_cert = dir.join("hybrid_valid.cert.json");
    let bake_ok = run_oven(&[
        "bake",
        hybrid_fixture.to_str().unwrap(),
        "--no-lean",
        "--emit-cert",
        valid_cert.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(
        bake_ok.status.code(),
        Some(0),
        "canonical hybrid_pke_kem_dem_v3.oven must bake cleanly:\n{}",
        String::from_utf8_lossy(&bake_ok.stdout)
    );

    // G3a: Append a 2nd false `IND_CCA2` theorem on the same `HybridPKE` scheme ->
    // `verify-cert <valid_1_cert> --source <two_thm_file>` MUST reject with E_CERT_SOURCE_MISMATCH!
    let two_thm_false = format!(
        "{honest_hybrid}\n\n  theorem hybrid_pke_false_ind_cca2\n    assuming IND_CPA(K), OT_IND(D)\n    threat chosen-ciphertext adversary (PPT)\n    claim: HybridPKE is IND_CCA2\n    bound: Adv(IND_CPA(K)) + Adv(OT_IND(D))\n  proof:\n    by reduce IND_CPA(K) using R_KEM\n    by reduce OT_IND(D) using R_DEM\n"
    );
    let f_two_false = write_file(&dir, "hybrid_two_false.oven", &two_thm_false);
    let vc_false = run_oven(&[
        "verify-cert",
        valid_cert.to_str().unwrap(),
        "--source",
        f_two_false.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_ne!(
        vc_false.status.code(),
        Some(0),
        "G3: 1 HybridPKE cert MUST NOT verify against 2-theorem file with false IND_CCA2:\n{}",
        String::from_utf8_lossy(&vc_false.stdout)
    );
    let vj_false = parse_json(&vc_false);
    assert_eq!(vj_false["diagnostic_code"], "E_CERT_SOURCE_MISMATCH", "{vj_false}");

    // G3b: Even if BOTH theorems on `HybridPKE` are valid `IND_CPA`, 1 single cert MUST NOT cover 2 theorems!
    let two_thm_valid = format!(
        "{honest_hybrid}\n\n  theorem hybrid_pke_ind_cpa_dup\n    assuming IND_CPA(K), OT_IND(D)\n    threat chosen-plaintext adversary (PPT)\n    claim: HybridPKE is IND_CPA\n    bound: Adv(IND_CPA(K)) + Adv(OT_IND(D))\n  proof:\n    by reduce IND_CPA(K) using R_KEM\n    by reduce OT_IND(D) using R_DEM\n"
    );
    let f_two_valid = write_file(&dir, "hybrid_two_valid.oven", &two_thm_valid);
    let vc_dup = run_oven(&[
        "verify-cert",
        valid_cert.to_str().unwrap(),
        "--source",
        f_two_valid.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_ne!(
        vc_dup.status.code(),
        Some(0),
        "G3: 1 HybridPKE cert MUST NOT cover 2 theorems on same scheme_name:\n{}",
        String::from_utf8_lossy(&vc_dup.stdout)
    );
    let vj_dup = parse_json(&vc_dup);
    assert_eq!(vj_dup["diagnostic_code"], "E_CERT_SOURCE_MISMATCH", "{vj_dup}");
}

#[test]
fn gw1_g4_rejects_broken_reduction_dataflow_in_slices_2_and_4() {
    let (dir, _guard) = make_temp_dir("gw1_g4_reductions");
    let honest_hybrid = fs::read_to_string(
        repo_root().join("tests/phase11_slices234/hybrid_pke_kem_dem_v3.oven"),
    )
    .expect("read hybrid fixture");

    // 1a. Broken R_KEM: encrypts `m0` unconditionally instead of `if b then m1 else m0`
    let bad_rkem_m0 = honest_hybrid.replace(
        "c_dem <- D.encrypt(ss, if b then m1 else m0)",
        "c_dem <- D.encrypt(ss, m0)",
    );
    assert_ne!(bad_rkem_m0, honest_hybrid);
    let f1 = write_file(&dir, "bad_rkem_m0.oven", &bad_rkem_m0);
    let o1 = run_oven(&["bake", f1.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        o1.status.code(),
        Some(0),
        "G4: R_KEM with D.encrypt(ss, m0) MUST be rejected:\n{}",
        String::from_utf8_lossy(&o1.stdout)
    );

    // 1b. Broken R_KEM: passes `(pk, pk)` to `A.guess` instead of `(c_kem, c_dem)`
    let bad_rkem_guess = honest_hybrid.replace(
        "b2 <- A.guess((c_kem, c_dem))",
        "b2 <- A.guess((pk, pk))",
    );
    assert_ne!(bad_rkem_guess, honest_hybrid);
    let f2 = write_file(&dir, "bad_rkem_guess.oven", &bad_rkem_guess);
    let o2 = run_oven(&["bake", f2.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        o2.status.code(),
        Some(0),
        "G4: R_KEM with A.guess((pk, pk)) MUST be rejected:\n{}",
        String::from_utf8_lossy(&o2.stdout)
    );

    // 2a. Broken R_DEM: calls `K.encaps(sk)` instead of `K.encaps(pk)`!
    let bad_rdem_sk = honest_hybrid.replace(
        "(c_kem, ss_unused) <- K.encaps(pk)",
        "(c_kem, ss_unused) <- K.encaps(sk)",
    );
    assert_ne!(bad_rdem_sk, honest_hybrid);
    let f3 = write_file(&dir, "bad_rdem_sk.oven", &bad_rdem_sk);
    let o3 = run_oven(&["bake", f3.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        o3.status.code(),
        Some(0),
        "G4: R_DEM with K.encaps(sk) MUST be rejected:\n{}",
        String::from_utf8_lossy(&o3.stdout)
    );

    // 2b. Broken R_DEM: passes `(c_dem, c_dem)` to `A.guess`
    let bad_rdem_guess = honest_hybrid.replace(
        "b2 <- A.guess((c_kem, c_dem))",
        "b2 <- A.guess((c_dem, c_dem))",
    );
    assert_ne!(bad_rdem_guess, honest_hybrid);
    let f4 = write_file(&dir, "bad_rdem_guess.oven", &bad_rdem_guess);
    let o4 = run_oven(&["bake", f4.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        o4.status.code(),
        Some(0),
        "G4: R_DEM with A.guess((c_dem, c_dem)) MUST be rejected:\n{}",
        String::from_utf8_lossy(&o4.stdout)
    );

    // 3. Broken Slice 2 R_Mac: ignores adversary `A` completely, uses dummy `f(0x00:8)` and `not (0 in {0})`
    let honest_mac = fs::read_to_string(
        repo_root().join("tests/phase11_slices234/prf_mac_euf_cma_v3.oven"),
    )
    .expect("read mac fixture");
    let bad_rmac_no_adv = honest_mac.replace(
        r#"  reduction R_Mac(A) for PRF(F):
    distinguish(f):
      Q = {}
      m_q <- A.query()
      Q = Q union {m_q}
      t_q = f(m_q)
      (m, t) <- A.forge(t_q)
      return t == f(m) and not (m in Q)"#,
        r#"  reduction R_Mac(A) for PRF(F):
    distinguish(f):
      t0 = f(0x00:8)
      return not (0 in {0})"#,
    );
    assert_ne!(bad_rmac_no_adv, honest_mac);
    let f5 = write_file(&dir, "bad_rmac_no_adv.oven", &bad_rmac_no_adv);
    let o5 = run_oven(&["bake", f5.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        o5.status.code(),
        Some(0),
        "G4: R_Mac ignoring adversary A MUST be rejected:\n{}",
        String::from_utf8_lossy(&o5.stdout)
    );
}

#[test]
fn gw1_g5_rejects_nonlinear_cubic_corrupt_receiver_output_mod_7() {
    let (dir, _guard) = make_temp_dir("gw1_g5_sim_cubic");
    // Over Z(7), `pt^3 mod 7 == pt` for `pt ∈ {0, 1, 6}` (bypassing the old 4-point probe!),
    // but corrupts `pt ∈ {2, 3, 4, 5}`! Universal symbolic/exhaustive check MUST reject!
    let bad_sim = r#"level L3

module OtpCubicBug(secparam lambda = 128):
  functionality F_SMT:
    parties: Sender, Receiver
    leakage: msg_len: Nat

    on input(Sender, Send(msg)):
      leak(msg_len = len(msg))
      deliver(Receiver, Recv(msg))

  protocol OTPChannel
    realizes F_SMT
    threat unbounded passive
  :
    parties: Sender, Receiver
    pad <-$ Z(7)

    round 1:
      Sender:
        ct = (msg + pad) % 7
      Sender -> Receiver: ct

    round 2:
      Receiver:
        pt = (ct + 7 - pad) % 7
        bad = (pt * pt * pt) % 7
        output Recv(bad)

  simulator Sim_OTP for OTPChannel realizing F_SMT:
    sim_ct <-$ Z(7)
    output (msg_len, sim_ct)

  theorem otp_cubic_corrupt
    threat unbounded passive
    claim: OTPChannel realizes F_SMT
    bound: 0
  proof:
    case corrupt(Sender) using Sim_OTP:
      by stat_tvd (otp_uniform_mask)

    case corrupt(Receiver) using Sim_OTP:
      by stat_tvd (otp_uniform_mask)
"#;
    let f_sim = write_file(&dir, "otp_cubic_mod7.oven", bad_sim);
    let out = run_oven(&["bake", f_sim.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        out.status.code(),
        Some(0),
        "G5: Receiver output `(pt * pt * pt) % 7` MUST be rejected:\n{}",
        String::from_utf8_lossy(&out.stdout)
    );
}

#[test]
fn gw1_g7_v1_source_binding_rejects_forged_evidence_endpoints_and_empty_axioms() {
    use proofoven_certcheck::{
        CryptoConst, CryptoExpr, HopEvidence, ProofCertificateV1, ReductionEndpointTrace,
    };

    let (dir, _guard) = make_temp_dir("gw1_g7_v1_binding");

    // 1. Emit valid V1 cert for a CryptoExprEquiv theorem
    let eq_src = write_file(
        &dir,
        "v1_equiv.oven",
        r#"level L3
module V1Equiv:
  game A0:
    x <-$ Bits(128)
    y <-$ Bits(128)
    return x xor y
  game A1:
    y <-$ Bits(128)
    x <-$ Bits(128)
    return x xor y
  theorem xor_comm
    threat unbounded passive
    claim: A0 === A1
    bound: 0
  proof:
    A0 ~> A1 by egg | loss: 0
"#,
    );
    let eq_cert_path = dir.join("v1_equiv.cert.json");
    let bk = run_oven(&[
        "bake",
        eq_src.to_str().unwrap(),
        "--certify-rust",
        "--emit-cert",
        eq_cert_path.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(bk.status.code(), Some(0), "bake v1_equiv failed");

    let base_cert: ProofCertificateV1 =
        serde_json::from_str(&fs::read_to_string(&eq_cert_path).unwrap()).expect("parse v1 cert");

    // 1a. Forge `CryptoExprEquiv` endpoints to `0 == 0` with `steps: []`, re-seal digest!
    let mut forged_zero = base_cert.clone();
    forged_zero.hops[0].evidence = HopEvidence::CryptoExprEquiv {
        lhs: CryptoExpr::Const(CryptoConst::Zero),
        rhs: CryptoExpr::Const(CryptoConst::Zero),
        steps: Vec::new(),
        reversed: false,
    };
    forged_zero.seal_pure_digest();
    let f_zero = write_file(
        &dir,
        "forged_zero.cert.json",
        &serde_json::to_string_pretty(&forged_zero).unwrap(),
    );
    let vc_zero = run_oven(&[
        "verify-cert",
        f_zero.to_str().unwrap(),
        "--source",
        eq_src.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_ne!(
        vc_zero.status.code(),
        Some(0),
        "G7: forged 0==0 CryptoExprEquiv MUST fail verify-cert --source:\n{}",
        String::from_utf8_lossy(&vc_zero.stdout)
    );
    assert_eq!(parse_json(&vc_zero)["diagnostic_code"], "E_CERT_SOURCE_MISMATCH");

    // 1b. Forge `axioms: []`, re-seal digest!
    let mut forged_axioms = base_cert.clone();
    forged_axioms.axioms.clear();
    forged_axioms.seal_pure_digest();
    let f_ax = write_file(
        &dir,
        "forged_axioms.cert.json",
        &serde_json::to_string_pretty(&forged_axioms).unwrap(),
    );
    let vc_ax = run_oven(&[
        "verify-cert",
        f_ax.to_str().unwrap(),
        "--source",
        eq_src.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_ne!(
        vc_ax.status.code(),
        Some(0),
        "G7: tampered `axioms: []` MUST fail verify-cert --source:\n{}",
        String::from_utf8_lossy(&vc_ax.stdout)
    );
    assert_eq!(parse_json(&vc_ax)["diagnostic_code"], "E_CERT_SOURCE_MISMATCH");

    // 2. Emit valid V1 Reduction cert from `tests/phase09/elgamal_ddh_verified_reduction.oven`,
    //    then swap real/ideal traces AND replace trace with `x == x` (`steps: []`) -> MUST reject!
    let red_src = repo_root().join("tests/phase09/elgamal_ddh_verified_reduction.oven");
    let red_cert_path = dir.join("v1_red.cert.json");
    let bk_red = run_oven(&[
        "bake",
        red_src.to_str().unwrap(),
        "--certify-rust",
        "--emit-cert",
        red_cert_path.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(
        bk_red.status.code(),
        Some(0),
        "bake elgamal_ddh_verified_reduction failed:\n{}",
        String::from_utf8_lossy(&bk_red.stdout)
    );
    let red_cert: ProofCertificateV1 =
        serde_json::from_str(&fs::read_to_string(&red_cert_path).unwrap()).expect("parse v1 red cert");

    // 2a. Replace real_endpoint_trace with trivial `x == x` (`steps: []`)
    let mut forged_triv_red = red_cert.clone();
    if let HopEvidence::Reduction(ref mut r) = forged_triv_red.hops[0].evidence {
        r.real_endpoint_trace = Some(ReductionEndpointTrace {
            lhs: CryptoExpr::Var("x".to_string()),
            rhs: CryptoExpr::Var("x".to_string()),
            steps: Vec::new(),
        });
    } else {
        panic!("expected Reduction hop in elgamal_ddh_verified_reduction");
    }
    forged_triv_red.seal_pure_digest();
    let f_triv_red = write_file(
        &dir,
        "forged_triv_red.cert.json",
        &serde_json::to_string_pretty(&forged_triv_red).unwrap(),
    );
    let vc_triv = run_oven(&[
        "verify-cert",
        f_triv_red.to_str().unwrap(),
        "--source",
        red_src.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_ne!(
        vc_triv.status.code(),
        Some(0),
        "G7: forged x==x Reduction trace MUST fail verify-cert --source:\n{}",
        String::from_utf8_lossy(&vc_triv.stdout)
    );
    assert_eq!(parse_json(&vc_triv)["diagnostic_code"], "E_CERT_SOURCE_MISMATCH");

    // 2b. Swap real_endpoint_trace <-> ideal_endpoint_trace
    let mut forged_swap_red = red_cert.clone();
    if let HopEvidence::Reduction(ref mut r) = forged_swap_red.hops[0].evidence {
        std::mem::swap(&mut r.real_endpoint_trace, &mut r.ideal_endpoint_trace);
    }
    forged_swap_red.seal_pure_digest();
    let f_swap_red = write_file(
        &dir,
        "forged_swap_red.cert.json",
        &serde_json::to_string_pretty(&forged_swap_red).unwrap(),
    );
    let vc_swap = run_oven(&[
        "verify-cert",
        f_swap_red.to_str().unwrap(),
        "--source",
        red_src.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_ne!(
        vc_swap.status.code(),
        Some(0),
        "G7: swapped real/ideal Reduction traces MUST fail verify-cert --source:\n{}",
        String::from_utf8_lossy(&vc_swap.stdout)
    );
    assert_eq!(parse_json(&vc_swap)["diagnostic_code"], "E_CERT_SOURCE_MISMATCH");
}

// ============================================================================
// G-W1 Round-2 Track C Security Regressions (RT2-1-1, RT2-1-2, RT2-1-3, RT2-1-4, RT2-2-4)
// ============================================================================

#[test]
fn gw1_r2_rt2_1_1_ssa_provenance_blocks_dead_post_guess_encrypt_and_kem_spoof() {
    let (dir, _guard) = make_temp_dir("gw1_r2_rt2_1_1");
    let honest_hybrid = fs::read_to_string(
        repo_root().join("tests/phase11_slices234/hybrid_pke_kem_dem_v3.oven"),
    )
    .expect("read hybrid fixture");

    // 1. Exact RT2-1-1 exploit: feed A.guess(c0) fixed constant encryption, then execute
    //    dead post-guess `c_unused <- D.encrypt(k, m0)` vs `D.encrypt(k, m1)`.
    let rt2_1_1_dead_enc = honest_hybrid.replace(
        r#"assumption OT_IND(D):
  game Real(A: adversary):
    k <-$ Bits(128)
    (m0, m1) <- A.choose()
    c <- D.encrypt(k, m0)
    out <- A.guess(c)
    return out

  game Ideal(A: adversary):
    k <-$ Bits(128)
    (m0, m1) <- A.choose()
    c <- D.encrypt(k, m1)
    out <- A.guess(c)
    return out"#,
        r#"assumption OT_IND(D):
  game Real(A: adversary):
    k <-$ Bits(128)
    (m0, m1) <- A.choose()
    c0 <- D.encrypt(k, 0x00:8)
    out <- A.guess(c0)
    c_unused <- D.encrypt(k, m0)
    return out

  game Ideal(A: adversary):
    k <-$ Bits(128)
    (m0, m1) <- A.choose()
    c0 <- D.encrypt(k, 0x00:8)
    out <- A.guess(c0)
    c_unused <- D.encrypt(k, m1)
    return out"#,
    );
    assert_ne!(rt2_1_1_dead_enc, honest_hybrid);
    let f1 = write_file(&dir, "rt2_1_1_dead_enc.oven", &rt2_1_1_dead_enc);
    let o1 = run_oven(&["bake", f1.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        o1.status.code(),
        Some(0),
        "RT2-1-1: dead post-guess D.encrypt in OT_IND(D) MUST be rejected:\n{}",
        String::from_utf8_lossy(&o1.stdout)
    );

    // 2. Variant overwriting the same variable `c` after `out <- A.guess(c)`.
    let rt2_1_1_overwrite = rt2_1_1_dead_enc
        .replace("c0 <- D.encrypt(k, 0x00:8)", "c <- D.encrypt(k, 0x00:8)")
        .replace("out <- A.guess(c0)", "out <- A.guess(c)")
        .replace("c_unused <- D.encrypt", "c <- D.encrypt");
    let f2 = write_file(&dir, "rt2_1_1_overwrite.oven", &rt2_1_1_overwrite);
    let o2 = run_oven(&["bake", f2.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        o2.status.code(),
        Some(0),
        "RT2-1-1: post-guess overwrite of `c` in OT_IND(D) MUST be rejected:\n{}",
        String::from_utf8_lossy(&o2.stdout)
    );

    // 3. Symmetric KEM assumption attack: local `IND_CPA(K)` passing random `ss_r` in BOTH Real
    //    and Ideal, with dead post-distinguish `K.encaps` / mismatched `(pk2, c1, ss1)`.
    let rt2_1_1_kem_spoof = honest_hybrid.replace(
        "import std.notions.IND_CPA",
        r#"import std.notions.IND_CPA

assumption IND_CPA(K):
  game Real(A: adversary):
    (pk, sk) <- K.keygen()
    (c_kem, ss) <- K.encaps(pk)
    ss_r <-$ Bits(128)
    out <- A.distinguish(pk, c_kem, ss_r)
    out_dead <- A.distinguish(pk, c_kem, ss)
    return out
  game Ideal(A: adversary):
    (pk, sk) <- K.keygen()
    (c_kem, ss) <- K.encaps(pk)
    ss_r <-$ Bits(128)
    out <- A.distinguish(pk, c_kem, ss_r)
    return out"#,
    );
    let f3 = write_file(&dir, "rt2_1_1_kem_spoof.oven", &rt2_1_1_kem_spoof);
    let o3 = run_oven(&["bake", f3.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        o3.status.code(),
        Some(0),
        "RT2-1-1: dead post-distinguish A.distinguish in local IND_CPA(K) MUST be rejected:\n{}",
        String::from_utf8_lossy(&o3.stdout)
    );

    // Positive control: canonical HybridPKE fixture passes the Rust V3 pre-filter (`Proofed` without live Lean 4).
    let f_ok = write_file(&dir, "rt2_1_1_pos.oven", &honest_hybrid);
    let o_ok = run_oven(&["bake", f_ok.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_eq!(
        o_ok.status.code(),
        Some(0),
        "RT2-1-1 positive control must pass Rust V3 pre-filter:\n{}",
        String::from_utf8_lossy(&o_ok.stdout)
    );
    let j_ok = parse_json(&o_ok);
    assert_eq!(j_ok["verdict"], "Proofed");
    assert_eq!(j_ok["v3_semantic_certified"], true);
}

#[test]
fn gw1_r2_rt2_1_2_instance_id_provenance_blocks_two_coin_rkem() {
    let (dir, _guard) = make_temp_dir("gw1_r2_rt2_1_2");
    let honest_hybrid = fs::read_to_string(
        repo_root().join("tests/phase11_slices234/hybrid_pke_kem_dem_v3.oven"),
    )
    .expect("read hybrid fixture");

    // 1. Exact RT2-1-2 exploit: `b1` selects message in `D.encrypt`, independent `b_fresh` tested in `return`.
    let two_coin_rkem = honest_hybrid.replace(
        r#"  reduction R_KEM(A) for IND_CPA(K):
    distinguish(pk, c_kem, ss):
      (m0, m1) <- A.choose(pk)
      b <-$ Bool
      c_dem <- D.encrypt(ss, if b then m1 else m0)
      b2 <- A.guess((c_kem, c_dem))
      return b2 == b"#,
        r#"  reduction R_KEM(A) for IND_CPA(K):
    distinguish(pk, c_kem, ss):
      (m0, m1) <- A.choose(pk)
      b1 <-$ Bool
      c_dem <- D.encrypt(ss, if b1 then m1 else m0)
      b_fresh <-$ Bool
      b2 <- A.guess((c_kem, c_dem))
      return b2 == b_fresh"#,
    );
    assert_ne!(two_coin_rkem, honest_hybrid);
    let f1 = write_file(&dir, "rt2_1_2_two_coin.oven", &two_coin_rkem);
    let o1 = run_oven(&["bake", f1.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        o1.status.code(),
        Some(0),
        "RT2-1-2: two-coin R_KEM (`b1` vs `b_fresh`) MUST be rejected:\n{}",
        String::from_utf8_lossy(&o1.stdout)
    );

    // 2. Cross-choose message mixing: `m0` from 1st `A.choose(pk)` and `m1` from 2nd `A.choose(pk)`.
    let cross_choose_rkem = honest_hybrid.replace(
        r#"      (m0, m1) <- A.choose(pk)
      b <-$ Bool
      c_dem <- D.encrypt(ss, if b then m1 else m0)"#,
        r#"      (m0, m1_a) <- A.choose(pk)
      (m0_b, m1) <- A.choose(pk)
      b <-$ Bool
      c_dem <- D.encrypt(ss, if b then m1 else m0)"#,
    );
    assert_ne!(cross_choose_rkem, honest_hybrid);
    let f2 = write_file(&dir, "rt2_1_2_cross_choose.oven", &cross_choose_rkem);
    let o2 = run_oven(&["bake", f2.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        o2.status.code(),
        Some(0),
        "RT2-1-2: cross-choose `(m0, m1)` mixing in R_KEM MUST be rejected:\n{}",
        String::from_utf8_lossy(&o2.stdout)
    );

    // Positive control: matched coin `b1` used in BOTH `D.encrypt` and `return b2 == b1`.
    let matched_coin_rkem = two_coin_rkem.replace("return b2 == b_fresh", "return b2 == b1");
    let f_ok = write_file(&dir, "rt2_1_2_matched_coin.oven", &matched_coin_rkem);
    let o_ok = run_oven(&["bake", f_ok.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_eq!(
        o_ok.status.code(),
        Some(0),
        "RT2-1-2 positive control with matched `b1` must bake cleanly:\n{}",
        String::from_utf8_lossy(&o_ok.stdout)
    );
    let j_ok = parse_json(&o_ok);
    assert_eq!(j_ok["verdict"], "Proofed");
    assert_eq!(j_ok["v3_semantic_certified"], true);
}

#[test]
fn gw1_r2_rt2_1_3_call_site_ids_block_mismatched_keygen_and_two_encaps() {
    let (dir, _guard) = make_temp_dir("gw1_r2_rt2_1_3");
    let honest_hybrid = fs::read_to_string(
        repo_root().join("tests/phase11_slices234/hybrid_pke_kem_dem_v3.oven"),
    )
    .expect("read hybrid fixture");

    // 1. Exact RT2-1-3 exploit: `(pk1, sk1) <- K.keygen(); (pk2, sk2) <- K.keygen(); return (pk1, sk2)`.
    let mismatched_keygen = honest_hybrid.replace(
        r#"    keygen() -> (Bytes, Bytes):
      return K.keygen()"#,
        r#"    keygen() -> (Bytes, Bytes):
      (pk1, sk1) <- K.keygen()
      (pk2, sk2) <- K.keygen()
      return (pk1, sk2)"#,
    );
    assert_ne!(mismatched_keygen, honest_hybrid);
    let f1 = write_file(&dir, "rt2_1_3_mismatched_kg.oven", &mismatched_keygen);
    let o1 = run_oven(&["bake", f1.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        o1.status.code(),
        Some(0),
        "RT2-1-3: mismatched `(pk1, sk2)` from two K.keygen() calls MUST be rejected:\n{}",
        String::from_utf8_lossy(&o1.stdout)
    );

    // 2. Symmetric two-`K.encaps(pk)` mismatch in `encrypt`: `(c1, ss1) <- K.encaps(pk); (c2, ss2) <- K.encaps(pk); c_dem <- D.encrypt(ss2, m); return (c1, c_dem)`.
    let mismatched_encaps = honest_hybrid.replace(
        r#"    encrypt(pk: Bytes, m: Bytes) -> (Bytes, Bytes):
      (c_kem, ss) <- K.encaps(pk)
      c_dem <- D.encrypt(ss, m)
      return (c_kem, c_dem)"#,
        r#"    encrypt(pk: Bytes, m: Bytes) -> (Bytes, Bytes):
      (c_kem1, ss1) <- K.encaps(pk)
      (c_kem2, ss2) <- K.encaps(pk)
      c_dem <- D.encrypt(ss2, m)
      return (c_kem1, c_dem)"#,
    );
    assert_ne!(mismatched_encaps, honest_hybrid);
    let f2 = write_file(&dir, "rt2_1_3_mismatched_encaps.oven", &mismatched_encaps);
    let o2 = run_oven(&["bake", f2.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        o2.status.code(),
        Some(0),
        "RT2-1-3: mismatched `(c_kem1, D.encrypt(ss2, m))` from two K.encaps() calls MUST be rejected:\n{}",
        String::from_utf8_lossy(&o2.stdout)
    );

    // Positive control: matched `(pk1, sk1) <- K.keygen(); return (pk1, sk1)`.
    let matched_keygen = mismatched_keygen.replace("return (pk1, sk2)", "return (pk1, sk1)");
    let f_ok = write_file(&dir, "rt2_1_3_matched_kg.oven", &matched_keygen);
    let o_ok = run_oven(&["bake", f_ok.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_eq!(
        o_ok.status.code(),
        Some(0),
        "RT2-1-3 positive control with matched `(pk1, sk1)` must bake cleanly:\n{}",
        String::from_utf8_lossy(&o_ok.stdout)
    );
    let j_ok = parse_json(&o_ok);
    assert_eq!(j_ok["verdict"], "Proofed");
    assert_eq!(j_ok["v3_semantic_certified"], true);
}

#[test]
fn gw1_r2_rt2_1_4_mac_reduction_requires_true_euf_cma_oracle_simulation() {
    let (dir, _guard) = make_temp_dir("gw1_r2_rt2_1_4");
    let honest_mac = fs::read_to_string(
        repo_root().join("tests/phase11_slices234/prf_mac_euf_cma_v3.oven"),
    )
    .expect("read mac fixture");

    // 1. Exact RT2-1-4 exploit: omits `A.query()` and `f(m_q)`, passes constant 0x00..00 to `A.forge`.
    let unanswered_red = honest_mac.replace(
        r#"  reduction R_Mac(A) for PRF(F):
    distinguish(f):
      Q = {}
      m_q <- A.query()
      Q = Q union {m_q}
      t_q = f(m_q)
      (m, t) <- A.forge(t_q)
      return t == f(m) and not (m in Q)"#,
        r#"  reduction R_Mac(A) for PRF(F):
    distinguish(f):
      Q = {}
      (m, t) <- A.forge(0x00000000000000000000000000000000:128)
      return t == f(m) and not (m in Q)"#,
    );
    assert_ne!(unanswered_red, honest_mac);
    let f1 = write_file(&dir, "rt2_1_4_no_query.oven", &unanswered_red);
    let o1 = run_oven(&["bake", f1.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        o1.status.code(),
        Some(0),
        "RT2-1-4: R_Mac omitting A.query() and passing constant to A.forge MUST be rejected:\n{}",
        String::from_utf8_lossy(&o1.stdout)
    );

    // 2. Calls `m_q <- A.query()` and tracks `Q = Q union {m_q}`, but passes constant `0x00..00` instead of `f(m_q)`!
    let const_tag_red = honest_mac.replace(
        "(m, t) <- A.forge(t_q)",
        "(m, t) <- A.forge(0x00000000000000000000000000000000:128)",
    );
    assert_ne!(const_tag_red, honest_mac);
    let f2 = write_file(&dir, "rt2_1_4_const_tag.oven", &const_tag_red);
    let o2 = run_oven(&["bake", f2.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        o2.status.code(),
        Some(0),
        "RT2-1-4: R_Mac passing constant instead of f(m_q) to A.forge MUST be rejected:\n{}",
        String::from_utf8_lossy(&o2.stdout)
    );

    // 3. Calls `m_q <- A.query()` + `t_q = f(m_q)` + `A.forge(t_q)` but forgets `Q = Q union {m_q}` -> MUST reject!
    let forgot_q_red = honest_mac.replace("      Q = Q union {m_q}\n", "");
    assert_ne!(forgot_q_red, honest_mac);
    let f3 = write_file(&dir, "rt2_1_4_forgot_q.oven", &forgot_q_red);
    let o3 = run_oven(&["bake", f3.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        o3.status.code(),
        Some(0),
        "RT2-1-4: R_Mac omitting Q = Q union {{m_q}} MUST be rejected:\n{}",
        String::from_utf8_lossy(&o3.stdout)
    );

    // Positive control: canonical PRF-MAC fixture passes the Rust V3 pre-filter (`Proofed` without live Lean 4).
    let f_ok = write_file(&dir, "rt2_1_4_pos.oven", &honest_mac);
    let o_ok = run_oven(&["bake", f_ok.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_eq!(
        o_ok.status.code(),
        Some(0),
        "RT2-1-4 positive control must pass Rust V3 pre-filter:\n{}",
        String::from_utf8_lossy(&o_ok.stdout)
    );
    let j_ok = parse_json(&o_ok);
    assert_eq!(j_ok["verdict"], "Proofed");
    assert_eq!(j_ok["v3_semantic_certified"], true);
}

#[test]
fn gw1_r2_rt2_2_4_multi_case_v1_and_v2_source_binding_enforces_exact_bijection() {
    let (dir, _guard) = make_temp_dir("gw1_r2_rt2_2_4");

    // 1. Exact RT2-2-4 V1 exploit source (`G0(m) = m xor k` vs `G1(m) = u`, 2 cases: `honest`, `sim(Alice)`).
    let rt2_2_4_v1_src = r#"level L3
module MultiCaseV1(secparam lambda = 128):
  game G0(m: Bits(128)):
    k <-$ Bits(128)
    return m xor k

  game G1(m: Bits(128)):
    u <-$ Bits(128)
    return u

  theorem two_case_thm
    threat unbounded passive adversary
    claim: G0 === G1
    bound: 0
  proof:
    case honest:
      G0 ~> G1 by egg | loss: 0
    case sim(Alice):
      G0 ~> G1 by egg | loss: 0
"#;
    let v1_exact_file = write_file(&dir, "multi_case_v1_exact.oven", rt2_2_4_v1_src);
    let v1_exact_cert = dir.join("multi_case_v1_exact.cert.json");
    assert_eq!(
        run_oven(&[
            "bake",
            v1_exact_file.to_str().unwrap(),
            "--certify-rust",
            "--emit-cert",
            v1_exact_cert.to_str().unwrap(),
            "--format",
            "json",
        ])
        .status
        .code(),
        Some(0),
        "bake exact RT2-2-4 V1 multi-case file must succeed"
    );
    let v1_exact_arr: Vec<Value> =
        serde_json::from_str(&fs::read_to_string(&v1_exact_cert).unwrap()).expect("v1 array");
    assert_eq!(v1_exact_arr.len(), 2);
    let v1_exact_omitted = write_file(
        &dir,
        "multi_case_v1_exact_omitted.cert.json",
        &serde_json::to_string_pretty(&vec![v1_exact_arr[0].clone()]).unwrap(),
    );
    let v1_exact_rej = run_oven(&[
        "verify-cert",
        v1_exact_omitted.to_str().unwrap(),
        "--source",
        v1_exact_file.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_ne!(
        v1_exact_rej.status.code(),
        Some(0),
        "RT2-2-4 exact V1 partial omission MUST fail verify-cert --source:\n{}",
        String::from_utf8_lossy(&v1_exact_rej.stdout)
    );
    assert_eq!(parse_json(&v1_exact_rej)["diagnostic_code"], "E_CERT_SOURCE_MISMATCH");

    // 2. Multi-case source lowering cleanly to BOTH V1 and V2 (`--cert-v2`), testing full bijection,
    //    reversed bijection, partial case omission, duplicate case forgery, and V2 empty axioms!
    let multi_case_src = r#"level L3
module MultiCaseBijection(secparam lambda = 128):
  game G0:
    x <-$ Bits(128)
    y <-$ Bits(128)
    return x xor y

  game G1:
    y <-$ Bits(128)
    x <-$ Bits(128)
    return x xor y

  theorem two_case_thm
    threat unbounded passive adversary
    claim: G0 === G1
    bound: 0
  proof:
    case honest:
      G0 ~> G1 by egg | loss: 0
    case sim(Alice):
      G0 ~> G1 by egg | loss: 0
"#;
    let src_file = write_file(&dir, "multi_case_bijection.oven", multi_case_src);

    for (tag, extra_bake_flags) in [
        ("v1", vec!["--certify-rust"]),
        ("v2", vec!["--cert-v2", "--certify-rust"]),
    ] {
        let full_cert = dir.join(format!("multi_case_{tag}.cert.json"));
        let mut args = vec!["bake", src_file.to_str().unwrap()];
        args.extend(extra_bake_flags);
        args.extend(["--emit-cert", full_cert.to_str().unwrap(), "--format", "json"]);
        let bk = run_oven(&args);
        assert_eq!(
            bk.status.code(),
            Some(0),
            "[{tag}] bake multi_case_bijection failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&bk.stdout),
            String::from_utf8_lossy(&bk.stderr)
        );

        let arr: Vec<Value> =
            serde_json::from_str(&fs::read_to_string(&full_cert).unwrap()).expect("cert array");
        assert_eq!(arr.len(), 2, "[{tag}] expected 2 per-case certs");

        // Positive control 1: full 2-case cert passes verify-cert --source
        let ok_full = run_oven(&[
            "verify-cert",
            full_cert.to_str().unwrap(),
            "--source",
            src_file.to_str().unwrap(),
            "--format",
            "json",
        ]);
        assert_eq!(
            ok_full.status.code(),
            Some(0),
            "[{tag}] full multi-case cert must pass verify-cert --source:\n{}",
            String::from_utf8_lossy(&ok_full.stdout)
        );

        // Positive control 2: reversed-order 2-case cert still forms an exact 1-to-1 bijection!
        let rev_cert = write_file(
            &dir,
            &format!("multi_case_rev_{tag}.cert.json"),
            &serde_json::to_string_pretty(&vec![arr[1].clone(), arr[0].clone()]).unwrap(),
        );
        let ok_rev = run_oven(&[
            "verify-cert",
            rev_cert.to_str().unwrap(),
            "--source",
            src_file.to_str().unwrap(),
            "--format",
            "json",
        ]);
        assert_eq!(
            ok_rev.status.code(),
            Some(0),
            "[{tag}] reversed multi-case bijection must pass verify-cert --source:\n{}",
            String::from_utf8_lossy(&ok_rev.stdout)
        );

        // Exploit A (exact RT2-2-4): drop 2nd case (`two_case_thm__sim_Alice`) -> MUST reject!
        let omitted_cert = write_file(
            &dir,
            &format!("multi_case_omitted_{tag}.cert.json"),
            &serde_json::to_string_pretty(&vec![arr[0].clone()]).unwrap(),
        );
        let rej_omit = run_oven(&[
            "verify-cert",
            omitted_cert.to_str().unwrap(),
            "--source",
            src_file.to_str().unwrap(),
            "--format",
            "json",
        ]);
        assert_ne!(
            rej_omit.status.code(),
            Some(0),
            "[{tag}] RT2-2-4: omitting `two_case_thm__sim_Alice` MUST fail verify-cert --source:\n{}",
            String::from_utf8_lossy(&rej_omit.stdout)
        );
        let rj_omit = parse_json(&rej_omit);
        assert_eq!(rj_omit["diagnostic_code"], "E_CERT_SOURCE_MISMATCH", "[{tag}]: {rj_omit}");
        let reasons_omit = rj_omit["source_mismatch_reasons"]
            .as_array()
            .expect("source_mismatch_reasons")
            .iter()
            .filter_map(|v| v.as_str())
            .collect::<Vec<_>>()
            .join("\n");
        assert!(
            reasons_omit.contains("two_case_thm__sim_Alice"),
            "[{tag}] RT2-2-4: expected omitted case `two_case_thm__sim_Alice` in reasons:\n{reasons_omit}"
        );

        // Exploit B: duplicate 1st case twice `[arr[0], arr[0]]` -> MUST reject (breaks bijection)!
        let dup_cert = write_file(
            &dir,
            &format!("multi_case_dup_{tag}.cert.json"),
            &serde_json::to_string_pretty(&vec![arr[0].clone(), arr[0].clone()]).unwrap(),
        );
        let rej_dup = run_oven(&[
            "verify-cert",
            dup_cert.to_str().unwrap(),
            "--source",
            src_file.to_str().unwrap(),
            "--format",
            "json",
        ]);
        assert_ne!(
            rej_dup.status.code(),
            Some(0),
            "[{tag}] RT2-2-4: duplicating case 0 to forge 2-element bundle MUST fail verify-cert --source:\n{}",
            String::from_utf8_lossy(&rej_dup.stdout)
        );
        let rj_dup = parse_json(&rej_dup);
        assert_eq!(rj_dup["diagnostic_code"], "E_CERT_SOURCE_MISMATCH", "[{tag}]: {rj_dup}");
    }

    // Exploit C (V2 axioms hardening): tampering `axioms: []` on V2 cert MUST fail `--source`!
    let v2_full = dir.join("multi_case_v2.cert.json");
    let mut v2_certs: Vec<proofoven_certcheck::ProofCertificateV2> =
        serde_json::from_str(&fs::read_to_string(&v2_full).unwrap()).expect("parse v2 certs");
    v2_certs[0].axioms.clear();
    v2_certs[0].seal_pure_digest();
    let v2_empty_ax = write_file(
        &dir,
        "multi_case_v2_empty_axioms.cert.json",
        &serde_json::to_string_pretty(&v2_certs).unwrap(),
    );
    let rej_v2_ax = run_oven(&[
        "verify-cert",
        v2_empty_ax.to_str().unwrap(),
        "--source",
        src_file.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_ne!(
        rej_v2_ax.status.code(),
        Some(0),
        "RT2-2-4: V2 cert with tampered empty `axioms: []` MUST fail verify-cert --source:\n{}",
        String::from_utf8_lossy(&rej_v2_ax.stdout)
    );
    assert_eq!(parse_json(&rej_v2_ax)["diagnostic_code"], "E_CERT_SOURCE_MISMATCH");
}

#[test]
fn rt3_1_1_slice3_sim_corrupted_party_view_union_and_bidirectional_outputs() {
    let (dir, _guard) = make_temp_dir("rt3_1_1_sim_view");
    let honest_shamir =
        fs::read_to_string(repo_root().join("tests/phase11_slices234/shamir_2of3_sim_v3.oven"))
            .expect("read shamir fixture");
    let honest_otp =
        fs::read_to_string(repo_root().join("tests/phase11_slices234/otp_f_smt_sim_v3.oven"))
            .expect("read otp fixture");

    // Positive controls: honest Shamir and honest OTP bake cleanly.
    let f_ok_s = write_file(&dir, "honest_shamir.oven", &honest_shamir);
    let o_ok_s = run_oven(&["bake", f_ok_s.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_eq!(
        o_ok_s.status.code(),
        Some(0),
        "honest Shamir must pass:\n{}",
        String::from_utf8_lossy(&o_ok_s.stdout)
    );
    let f_ok_o = write_file(&dir, "honest_otp.oven", &honest_otp);
    let o_ok_o = run_oven(&["bake", f_ok_o.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_eq!(
        o_ok_o.status.code(),
        Some(0),
        "honest OTP must pass:\n{}",
        String::from_utf8_lossy(&o_ok_o.stdout)
    );

    // Exploit A: `P2` executes `leaked = secret` + `output secret` while `P1 -> P2: s2` is non-empty!
    let mut_a = honest_shamir.replace(
        "      P2:\n        output s2",
        "      P2:\n        leaked = secret\n        output secret",
    );
    assert_ne!(mut_a, honest_shamir);
    let fa = write_file(&dir, "shamir_p2_leaked_and_output_secret.oven", &mut_a);
    let oa = run_oven(&["bake", fa.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        oa.status.code(),
        Some(0),
        "RT3-1-1A: Shamir P2 `leaked = secret; output secret` MUST be rejected:\n{}",
        String::from_utf8_lossy(&oa.stdout)
    );

    // Exploit B: `P2` executes `leaked = secret` WITHOUT changing `output s2`!
    let mut_b = honest_shamir.replace(
        "      P2:\n        output s2",
        "      P2:\n        leaked = secret\n        output s2",
    );
    assert_ne!(mut_b, honest_shamir);
    let fb = write_file(&dir, "shamir_p2_leaked_only.oven", &mut_b);
    let ob = run_oven(&["bake", fb.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        ob.status.code(),
        Some(0),
        "RT3-1-1B: Shamir P2 `leaked = secret` without output change MUST be rejected:\n{}",
        String::from_utf8_lossy(&ob.stdout)
    );

    // Exploit C: `P2` executes `output secret` WITHOUT `leaked = secret`!
    let mut_c = honest_shamir.replace(
        "      P2:\n        output s2",
        "      P2:\n        output secret",
    );
    assert_ne!(mut_c, honest_shamir);
    let fc = write_file(&dir, "shamir_p2_output_secret_only.oven", &mut_c);
    let oc = run_oven(&["bake", fc.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        oc.status.code(),
        Some(0),
        "RT3-1-1C: Shamir P2 `output secret` MUST be rejected:\n{}",
        String::from_utf8_lossy(&oc.stdout)
    );

    // Exploit D: `P2` emits undeclared event `output Done(s2)` not in `F_SecretShare`!
    let mut_d = honest_shamir.replace(
        "      P2:\n        output s2",
        "      P2:\n        output Done(s2)",
    );
    assert_ne!(mut_d, honest_shamir);
    let fd = write_file(&dir, "shamir_p2_undeclared_event.oven", &mut_d);
    let od = run_oven(&["bake", fd.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        od.status.code(),
        Some(0),
        "RT3-1-1D: Shamir P2 undeclared event `output Done(s2)` MUST be rejected:\n{}",
        String::from_utf8_lossy(&od.stdout)
    );
}

#[test]
fn rt3_1_2_slice1_pke_canonical_role_aliases_and_mandatory_decrypt() {
    let (dir, _guard) = make_temp_dir("rt3_1_2_pke_roles");
    let base = r#"level L3
import std.notions.IND_CPA
import std.assump.DDH

module ElGamalAliasDemo(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)

  scheme MyElGamal is PKE:
    keygen() -> (G.Elem, G.Scalar):
      sk <-$ G.Scalar
      return (G.g ^ sk, sk)
    encrypt(pk: G.Elem, m: G.Elem) -> (G.Elem, G.Elem):
      r <-$ G.Scalar
      return (G.g ^ r, m * pk ^ r)
    __DECRYPT_METHOD__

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
"#;

    // Positive control: literal `decrypt` with valid ElGamal decryption passes!
    let ok_dec = base.replace(
        "__DECRYPT_METHOD__",
        "decrypt(sk: G.Scalar, c: (G.Elem, G.Elem)) -> G.Elem:\n      (c1, c2) = c\n      return c2 * (c1 ^ sk)^-1",
    );
    let f_ok = write_file(&dir, "elgamal_decrypt_ok.oven", &ok_dec);
    let o_ok = run_oven(&["bake", f_ok.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_eq!(
        o_ok.status.code(),
        Some(0),
        "RT3-1-2 positive control (literal `decrypt` with valid decrypt) must pass:\n{}",
        String::from_utf8_lossy(&o_ok.stdout)
    );

    // Kimi:RT-1-38: valid-body `dec` alias MUST be rejected because runtime namespace requires literal `decrypt`!
    let alias_dec_ok = base.replace(
        "__DECRYPT_METHOD__",
        "dec(sk: G.Scalar, c: (G.Elem, G.Elem)) -> G.Elem:\n      (c1, c2) = c\n      return c2 * (c1 ^ sk)^-1",
    );
    let f_alias_ok = write_file(&dir, "elgamal_dec_alias.oven", &alias_dec_ok);
    let o_alias_ok = run_oven(&["bake", f_alias_ok.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        o_alias_ok.status.code(),
        Some(0),
        "Kimi:RT-1-38: `dec` alias MUST be rejected in CoreV3 Slice 1 (runtime namespace requires literal `decrypt`):\n{}",
        String::from_utf8_lossy(&o_alias_ok.stdout)
    );

    // Exploit A0: literal `decrypt` with broken decrypt (`return c2`) MUST be rejected!
    let bad_lit = base.replace(
        "__DECRYPT_METHOD__",
        "decrypt(sk: G.Scalar, c: (G.Elem, G.Elem)) -> G.Elem:\n      (c1, c2) = c\n      return c2",
    );
    let f0 = write_file(&dir, "elgamal_decrypt_broken.oven", &bad_lit);
    let o0 = run_oven(&["bake", f0.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        o0.status.code(),
        Some(0),
        "RT3-1-2A0: literal `decrypt` with broken decrypt MUST be rejected:\n{}",
        String::from_utf8_lossy(&o0.stdout)
    );

    // Exploit A: `dec` alias with broken decrypt (`return c2`) MUST be rejected!
    let bad_dec = base.replace(
        "__DECRYPT_METHOD__",
        "dec(sk: G.Scalar, c: (G.Elem, G.Elem)) -> G.Elem:\n      (c1, c2) = c\n      return c2",
    );
    let fa = write_file(&dir, "elgamal_dec_broken.oven", &bad_dec);
    let oa = run_oven(&["bake", fa.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        oa.status.code(),
        Some(0),
        "RT3-1-2A: `dec` alias with broken decrypt MUST be rejected:\n{}",
        String::from_utf8_lossy(&oa.stdout)
    );

    // Exploit B: `decipher` alias with broken decrypt MUST be rejected!
    let bad_decipher = base.replace(
        "__DECRYPT_METHOD__",
        "decipher(sk: G.Scalar, c: (G.Elem, G.Elem)) -> G.Elem:\n      (c1, c2) = c\n      return c2",
    );
    let fb = write_file(&dir, "elgamal_decipher_broken.oven", &bad_decipher);
    let ob = run_oven(&["bake", fb.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        ob.status.code(),
        Some(0),
        "RT3-1-2B: `decipher` alias with broken decrypt MUST be rejected:\n{}",
        String::from_utf8_lossy(&ob.stdout)
    );

    // Exploit C: PKE scheme omitting `decrypt` altogether MUST be rejected!
    let missing_dec = base.replace("    __DECRYPT_METHOD__\n", "");
    let fc = write_file(&dir, "elgamal_no_decrypt.oven", &missing_dec);
    let oc = run_oven(&["bake", fc.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        oc.status.code(),
        Some(0),
        "RT3-1-2C: PKE scheme omitting decrypt MUST be rejected:\n{}",
        String::from_utf8_lossy(&oc.stdout)
    );
}

#[test]
fn rt3_1_3_correct_v3_no_ring_contagion_from_mod() {
    let (dir, _guard) = make_temp_dir("rt3_1_3_mod_poison");

    // Exploit A: `BrokenModPoison25` — `(pt % 25) + (key % 26)` evaluates `24 + 24 = 48`, NOT `23`!
    let poison_src = r#"level L3
@no_auto_test
scheme BrokenModPoison25 is SymEnc:
  fn keygen() -> Z_25:
    k <-$ Z_25
    return k
  fn encrypt(pt: Z_25, key: Z_25) -> Byte:
    return (pt % 25) + (key % 26)
  fn decrypt(ct: Byte, key: Z_25) -> Z_25:
    if ct == 48:
      return 0
    else:
      return (ct + 25 - key) % 25
"#;
    let fa = write_file(&dir, "broken_mod_poison_25.oven", poison_src);
    let oa = run_oven(&["bake", fa.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        oa.status.code(),
        Some(0),
        "RT3-1-3A: BrokenModPoison25 `(pt % 25) + (key % 26)` MUST be rejected:\n{}",
        String::from_utf8_lossy(&oa.stdout)
    );

    // Exploit B: Even with `-> Z_25` return type, `(pt % 25) + (key % 26)` must NOT invent outer `% 25`!
    let poison_z25 = r#"level L3
@no_auto_test
scheme BrokenModPoisonZ25 is SymEnc:
  fn keygen() -> Z_25:
    k <-$ Z_25
    return k
  fn encrypt(pt: Z_25, key: Z_25) -> Z_25:
    return (pt % 25) + (key % 26)
  fn decrypt(ct: Z_25, key: Z_25) -> Z_25:
    if ct == 48:
      return 0
    else:
      return (ct + 25 - key) % 25
"#;
    let fb = write_file(&dir, "broken_mod_poison_z25.oven", poison_z25);
    let ob = run_oven(&["bake", fb.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        ob.status.code(),
        Some(0),
        "RT3-1-3B: `(pt % 25) + (key % 26)` returning Z_25 MUST be rejected:\n{}",
        String::from_utf8_lossy(&ob.stdout)
    );

    // Positive control: genuine `SmallShift` with explicit `% 26` passes!
    let ok_shift = r#"level L3
scheme ValidShift26:
  fn keygen() -> Z_26:
    k <-$ Z_26
    return k
  fn encrypt(pt: Z_26, key: Z_26) -> Z_26:
    return (pt + key) % 26
  fn decrypt(ct: Z_26, key: Z_26) -> Z_26:
    return (ct + 26 - key) % 26
"#;
    let fok = write_file(&dir, "valid_shift_26.oven", ok_shift);
    let ook = run_oven(&["bake", fok.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_eq!(
        ook.status.code(),
        Some(0),
        "RT3-1-3 positive control must pass:\n{}",
        String::from_utf8_lossy(&ook.stdout)
    );
}

#[test]
fn rt_gw1_8_and_opus_r2_1_mac_reduction_assign_recv_symmetry_and_sample_clear() {
    let (dir, _guard) = make_temp_dir("rt_gw1_8_r2_1_mac");
    let honest_mac =
        fs::read_to_string(repo_root().join("tests/phase11_slices234/prf_mac_euf_cma_v3.oven"))
            .expect("read prf_mac fixture");

    // Positive control (`RT-GW1-8`): `m_q = A.query()` (Assign `=`) WITH `Q = Q union {m_q}` passes!
    let assign_ok = honest_mac.replace("m_q <- A.query()", "m_q = A.query()");
    assert_ne!(assign_ok, honest_mac);
    let f_ok = write_file(&dir, "mac_assign_ok.oven", &assign_ok);
    let o_ok = run_oven(&["bake", f_ok.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_eq!(
        o_ok.status.code(),
        Some(0),
        "RT-GW1-8 positive control (`m_q = A.query()` with Q update) must pass:\n{}",
        String::from_utf8_lossy(&o_ok.stdout)
    );

    // Exploit A (`RT-GW1-8`): `m_q = A.query()` WITHOUT `Q = Q union {m_q}` MUST be rejected!
    let assign_no_q = assign_ok.replace("      Q = Q union {m_q}\n", "");
    assert_ne!(assign_no_q, assign_ok);
    let fa = write_file(&dir, "mac_assign_no_q.oven", &assign_no_q);
    let oa = run_oven(&["bake", fa.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        oa.status.code(),
        Some(0),
        "RT-GW1-8: `m_q = A.query()` omitting `Q = Q union {{m_q}}` MUST be rejected:\n{}",
        String::from_utf8_lossy(&oa.stdout)
    );

    // Exploit B (`Opus R2-1`): Overwriting `t <-$ Bits(128)` via `Stmt::Sample` after `A.forge` MUST be rejected!
    let sample_overwrite_t = honest_mac.replace(
        "      return t == f(m) and not (m in Q)",
        "      t <-$ Bits(128)\n      return t == f(m) and not (m in Q)",
    );
    assert_ne!(sample_overwrite_t, honest_mac);
    let fb = write_file(&dir, "mac_sample_overwrite_t.oven", &sample_overwrite_t);
    let ob = run_oven(&["bake", fb.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        ob.status.code(),
        Some(0),
        "Opus R2-1: `t <-$ Bits(128)` clobbering forgery tag MUST be rejected:\n{}",
        String::from_utf8_lossy(&ob.stdout)
    );

    // Exploit C (`Opus R2-1`): Overwriting `Q <-$ Bits(128)` via `Stmt::Sample` after `Q = Q union {m_q}` MUST be rejected!
    let sample_overwrite_q = honest_mac.replace(
        "      return t == f(m) and not (m in Q)",
        "      Q <-$ Bits(128)\n      return t == f(m) and not (m in Q)",
    );
    assert_ne!(sample_overwrite_q, honest_mac);
    let fc = write_file(&dir, "mac_sample_overwrite_q.oven", &sample_overwrite_q);
    let oc = run_oven(&["bake", fc.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        oc.status.code(),
        Some(0),
        "Opus R2-1: `Q <-$ Bits(128)` clobbering query set MUST be rejected:\n{}",
        String::from_utf8_lossy(&oc.stdout)
    );
}

#[test]
fn opus_r2_2_duplicate_assumption_games_rejected() {
    let (dir, _guard) = make_temp_dir("opus_r2_2_dup_assump_games");
    let honest_hybrid = fs::read_to_string(
        repo_root().join("tests/phase11_slices234/hybrid_pke_kem_dem_v3.oven"),
    )
    .expect("read hybrid fixture");

    // Exploit A: Duplicate `game real` inside local `assumption OT_IND(D)` (case-insensitive collision)!
    let dup_dem_games = honest_hybrid.replace(
        "  game Ideal(A: adversary):",
        "  game real(A: adversary):\n    return false\n\n  game Ideal(A: adversary):",
    );
    assert_ne!(dup_dem_games, honest_hybrid);
    let fa = write_file(&dir, "hybrid_dup_dem_real.oven", &dup_dem_games);
    let oa = run_oven(&["bake", fa.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        oa.status.code(),
        Some(0),
        "Opus R2-2A: duplicate `Real`/`real` games in local DEM assumption MUST be rejected:\n{}",
        String::from_utf8_lossy(&oa.stdout)
    );

    // Exploit B: Local `assumption DDH(G)` with duplicate `game Real` + `game real` shadowing stdlib DDH!
    let honest_elgamal =
        fs::read_to_string(repo_root().join("tests/phase11_slice1/elgamal_ind_cpa_v3.oven"))
            .expect("read elgamal fixture");
    let dup_ddh = honest_elgamal.replace(
        "  scheme MyElGamal is PKE:",
        r#"  assumption DDH(G):
    game Real(A):
      return false
    game real(A):
      a <-$ G.Scalar
      b <-$ G.Scalar
      return A.distinguish(G.g ^ a, G.g ^ b, G.g ^ (a * b))
    game Ideal(A):
      a <-$ G.Scalar
      b <-$ G.Scalar
      c <-$ G.Scalar
      return A.distinguish(G.g ^ a, G.g ^ b, G.g ^ c)

  scheme MyElGamal is PKE:"#,
    );
    assert_ne!(dup_ddh, honest_elgamal);
    let fb = write_file(&dir, "elgamal_dup_ddh_real.oven", &dup_ddh);
    let ob = run_oven(&["bake", fb.to_str().unwrap(), "--no-lean", "--format", "json"]);
    assert_ne!(
        ob.status.code(),
        Some(0),
        "Opus R2-2B: duplicate `Real`/`real` games in local DDH assumption MUST be rejected:\n{}",
        String::from_utf8_lossy(&ob.stdout)
    );
}

#[test]
fn rt_gw1_9_v1_source_binding_rejects_forged_reduction_adversary_name() {
    use proofoven_certcheck::{HopEvidence, ProofCertificateV1};

    let (dir, _guard) = make_temp_dir("rt_gw1_9_adv_name");
    let src = repo_root().join("tests/phase09/elgamal_ddh_verified_reduction.oven");

    let cert_path = dir.join("v1_red_adv.cert.json");
    let bk = run_oven(&[
        "bake",
        src.to_str().unwrap(),
        "--certify-rust",
        "--emit-cert",
        cert_path.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(
        bk.status.code(),
        Some(0),
        "RT-GW1-9 positive bake failed:\n{}",
        String::from_utf8_lossy(&bk.stdout)
    );

    // Positive control: canonical cert passes `verify-cert --source`.
    let ok = run_oven(&[
        "verify-cert",
        cert_path.to_str().unwrap(),
        "--source",
        src.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(
        ok.status.code(),
        Some(0),
        "RT-GW1-9 positive verify-cert --source must pass:\n{}",
        String::from_utf8_lossy(&ok.stdout)
    );

    // Exploit: Tamper ONLY `ReductionEvidence.adversary_name` and re-seal digest!
    let mut cert: ProofCertificateV1 =
        serde_json::from_str(&fs::read_to_string(&cert_path).unwrap()).expect("parse v1 cert");
    let mut mutated = false;
    for hop in &mut cert.hops {
        if let HopEvidence::Reduction(ref mut r) = hop.evidence {
            r.adversary_name = "ForgedAdversaryB".to_string();
            mutated = true;
        }
    }
    assert!(mutated, "expected a Reduction hop in V1 cert");
    cert.seal_pure_digest();
    let forged_path = write_file(
        &dir,
        "v1_red_adv_forged.cert.json",
        &serde_json::to_string_pretty(&cert).unwrap(),
    );
    let rej = run_oven(&[
        "verify-cert",
        forged_path.to_str().unwrap(),
        "--source",
        src.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_ne!(
        rej.status.code(),
        Some(0),
        "RT-GW1-9: tampered `Reduction.adversary_name` MUST fail verify-cert --source:\n{}",
        String::from_utf8_lossy(&rej.stdout)
    );
    let rj = parse_json(&rej);
    assert_eq!(rj["diagnostic_code"], "E_CERT_SOURCE_MISMATCH", "{rj}");
    let reasons = rj["source_mismatch_reasons"]
        .as_array()
        .expect("source_mismatch_reasons")
        .iter()
        .filter_map(|v| v.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        reasons.contains("adversary_name"),
        "RT-GW1-9: expected `adversary_name` in mismatch reasons:\n{reasons}"
    );
}

#[test]
fn opus_r2_7_and_r2_8_v1_v2_theorem_case_collision_and_duplicate_module_theorems() {
    let (dir, _guard) = make_temp_dir("opus_r2_7_r2_8");

    // 1. Opus R2-7: `theorem T` (cases `honest`, `sim`, claim `G0 === G1`) collides in name with
    //    `theorem T__honest` (single-case, claim `X0 === X1`)!
    let r2_7_src = write_file(
        &dir,
        "r2_7_collision.oven",
        r#"level L3
module R27Collision(secparam lambda = 128):
  game G0:
    x <-$ Bits(128)
    y <-$ Bits(128)
    return x xor y

  game G1:
    y <-$ Bits(128)
    x <-$ Bits(128)
    return x xor y

  game X0:
    a <-$ Bits(128)
    b <-$ Bits(128)
    return a xor b

  game X1:
    b <-$ Bits(128)
    a <-$ Bits(128)
    return a xor b

  theorem T
    threat unbounded passive adversary
    claim: G0 === G1
    bound: 0
  proof:
    case honest:
      G0 ~> G1 by egg | loss: 0
    case sim:
      G0 ~> G1 by egg | loss: 0

  theorem T__honest
    threat unbounded passive adversary
    claim: X0 === X1
    bound: 0
  proof:
    X0 ~> X1 by egg | loss: 0
"#,
    );

    for (tag, extra_flags) in [
        ("v1", vec!["--certify-rust"]),
        ("v2", vec!["--cert-v2", "--certify-rust"]),
    ] {
        let cert_file = dir.join(format!("r2_7_{tag}.cert.json"));
        let mut args = vec!["bake", r2_7_src.to_str().unwrap()];
        args.extend(extra_flags);
        args.extend(["--emit-cert", cert_file.to_str().unwrap(), "--format", "json"]);
        let bk = run_oven(&args);
        assert_eq!(
            bk.status.code(),
            Some(0),
            "[R2-7 {tag}] bake failed:\n{}",
            String::from_utf8_lossy(&bk.stdout)
        );
        let arr: Vec<Value> =
            serde_json::from_str(&fs::read_to_string(&cert_file).unwrap()).expect("cert array");
        assert_eq!(arr.len(), 3, "[R2-7 {tag}] expected 3 certs (T__honest, T__sim, T__honest)");

        // Positive control: honest 3-cert bundle passes!
        let ok = run_oven(&[
            "verify-cert",
            cert_file.to_str().unwrap(),
            "--source",
            r2_7_src.to_str().unwrap(),
            "--format",
            "json",
        ]);
        assert_eq!(
            ok.status.code(),
            Some(0),
            "[R2-7 {tag}] honest 3-cert bundle must pass:\n{}",
            String::from_utf8_lossy(&ok.stdout)
        );

        // Exploit: replace `theorem T__honest` (arr[2], X0 === X1) with a copy of `T`'s `case honest` (arr[0], G0 === G1)!
        let forged = write_file(
            &dir,
            &format!("r2_7_forged_{tag}.cert.json"),
            &serde_json::to_string_pretty(&vec![arr[0].clone(), arr[1].clone(), arr[0].clone()])
                .unwrap(),
        );
        let rej = run_oven(&[
            "verify-cert",
            forged.to_str().unwrap(),
            "--source",
            r2_7_src.to_str().unwrap(),
            "--format",
            "json",
        ]);
        assert_ne!(
            rej.status.code(),
            Some(0),
            "[R2-7 {tag}] duplicating T's `case honest` cert to forge `theorem T__honest` MUST fail:\n{}",
            String::from_utf8_lossy(&rej.stdout)
        );
        assert_eq!(parse_json(&rej)["diagnostic_code"], "E_CERT_SOURCE_MISMATCH");
    }

    // 2. Opus R2-8: Two modules `ModA` and `ModB` both declare `theorem same_thm` with different claims!
    let mod_a_src = r#"level L3
module ModA(secparam lambda = 128):
  game A0:
    x <-$ Bits(128)
    y <-$ Bits(128)
    return x xor y

  game A1:
    y <-$ Bits(128)
    x <-$ Bits(128)
    return x xor y

  theorem same_thm
    threat unbounded passive adversary
    claim: A0 === A1
    bound: 0
  proof:
    A0 ~> A1 by egg | loss: 0
"#;
    let mod_b_src = r#"level L3
module ModB(secparam lambda = 128):
  game B0:
    u <-$ Bits(128)
    v <-$ Bits(128)
    return u xor v

  game B1:
    v <-$ Bits(128)
    u <-$ Bits(128)
    return u xor v

  theorem same_thm
    threat unbounded passive adversary
    claim: B0 === B1
    bound: 0
  proof:
    B0 ~> B1 by egg | loss: 0
"#;
    let r2_8_combined_text = format!(
        "{mod_a_src}\n{}",
        mod_b_src.strip_prefix("level L3\n").unwrap()
    );
    let r2_8_mod_a = write_file(&dir, "r2_8_mod_a.oven", mod_a_src);
    let r2_8_mod_b = write_file(&dir, "r2_8_mod_b.oven", mod_b_src);
    let r2_8_src = write_file(&dir, "r2_8_dup_modules.oven", &r2_8_combined_text);

    // Compute exact `typed_ir_blake3` of the combined 2-module file so our crafted
    // `[certA, certA]` exploit and `[certA, certB]` positive control pass digest checks
    // and directly exercise ordinal slot binding (`Opus R2-8`)!
    let combined_digest = {
        let ast = proofoven_syntax::parse(&r2_8_combined_text).expect("parse combined");
        proofoven_ir::lower_and_check(ast).ir.blake3_digest
    };

    // V1: bake ModA and ModB separately, rebind `typed_ir_blake3` to combined file
    let v1_a_path = dir.join("r2_8_v1_a.cert.json");
    let v1_b_path = dir.join("r2_8_v1_b.cert.json");
    assert_eq!(
        run_oven(&["bake", r2_8_mod_a.to_str().unwrap(), "--certify-rust", "--emit-cert", v1_a_path.to_str().unwrap(), "--format", "json"]).status.code(),
        Some(0)
    );
    assert_eq!(
        run_oven(&["bake", r2_8_mod_b.to_str().unwrap(), "--certify-rust", "--emit-cert", v1_b_path.to_str().unwrap(), "--format", "json"]).status.code(),
        Some(0)
    );
    let mut v1_a: proofoven_certcheck::ProofCertificateV1 =
        serde_json::from_str(&fs::read_to_string(&v1_a_path).unwrap()).unwrap();
    let mut v1_b: proofoven_certcheck::ProofCertificateV1 =
        serde_json::from_str(&fs::read_to_string(&v1_b_path).unwrap()).unwrap();
    v1_a.typed_ir_blake3 = combined_digest.clone();
    v1_a.seal_pure_digest();
    v1_b.typed_ir_blake3 = combined_digest.clone();
    v1_b.seal_pure_digest();

    // V1 Exploit (`Opus R2-8`): `[certA, certA]` MUST fail `verify-cert --source`!
    let v1_dup = write_file(
        &dir,
        "r2_8_dup_v1.cert.json",
        &serde_json::to_string_pretty(&vec![v1_a.clone(), v1_a.clone()]).unwrap(),
    );
    let rej_v1 = run_oven(&[
        "verify-cert",
        v1_dup.to_str().unwrap(),
        "--source",
        r2_8_src.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_ne!(
        rej_v1.status.code(),
        Some(0),
        "[R2-8 v1] duplicating ModA.same_thm [certA, certA] to shadow ModB.same_thm MUST fail:\n{}",
        String::from_utf8_lossy(&rej_v1.stdout)
    );
    let rj_v1 = parse_json(&rej_v1);
    assert_eq!(rj_v1["diagnostic_code"], "E_CERT_SOURCE_MISMATCH", "{rj_v1}");
    let reasons_v1 = rj_v1["source_mismatch_reasons"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|v| v.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        reasons_v1.contains("B0") && reasons_v1.contains("B1"),
        "[R2-8 v1] expected mismatch against ModB's B0 ~> B1:\n{reasons_v1}"
    );

    // V2: bake ModA and ModB separately, rebind `typed_ir_blake3` to combined file
    let v2_a_path = dir.join("r2_8_v2_a.cert.json");
    let v2_b_path = dir.join("r2_8_v2_b.cert.json");
    assert_eq!(
        run_oven(&["bake", r2_8_mod_a.to_str().unwrap(), "--cert-v2", "--certify-rust", "--emit-cert", v2_a_path.to_str().unwrap(), "--format", "json"]).status.code(),
        Some(0)
    );
    assert_eq!(
        run_oven(&["bake", r2_8_mod_b.to_str().unwrap(), "--cert-v2", "--certify-rust", "--emit-cert", v2_b_path.to_str().unwrap(), "--format", "json"]).status.code(),
        Some(0)
    );
    let mut v2_a: proofoven_certcheck::ProofCertificateV2 =
        serde_json::from_str(&fs::read_to_string(&v2_a_path).unwrap()).unwrap();
    let mut v2_b: proofoven_certcheck::ProofCertificateV2 =
        serde_json::from_str(&fs::read_to_string(&v2_b_path).unwrap()).unwrap();
    v2_a.typed_ir_blake3 = combined_digest.clone();
    v2_a.seal_pure_digest();
    v2_b.typed_ir_blake3 = combined_digest;
    v2_b.seal_pure_digest();

    // V2 Positive controls: BOTH `[certA, certB]` and reversed `[certB, certA]` pass!
    for (label, pair) in [
        ("fwd", vec![v2_a.clone(), v2_b.clone()]),
        ("rev", vec![v2_b.clone(), v2_a.clone()]),
    ] {
        let p = write_file(
            &dir,
            &format!("r2_8_{label}_v2.cert.json"),
            &serde_json::to_string_pretty(&pair).unwrap(),
        );
        let ok = run_oven(&[
            "verify-cert",
            p.to_str().unwrap(),
            "--source",
            r2_8_src.to_str().unwrap(),
            "--format",
            "json",
        ]);
        assert_eq!(
            ok.status.code(),
            Some(0),
            "[R2-8 v2 {label}] valid 2-module bundle must pass:\n{}",
            String::from_utf8_lossy(&ok.stdout)
        );
    }

    // V2 Exploit (`Opus R2-8`): `[certA, certA]` MUST fail `verify-cert --source`!
    let v2_dup = write_file(
        &dir,
        "r2_8_dup_v2.cert.json",
        &serde_json::to_string_pretty(&vec![v2_a.clone(), v2_a.clone()]).unwrap(),
    );
    let rej_v2 = run_oven(&[
        "verify-cert",
        v2_dup.to_str().unwrap(),
        "--source",
        r2_8_src.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_ne!(
        rej_v2.status.code(),
        Some(0),
        "[R2-8 v2] duplicating ModA.same_thm [certA, certA] to shadow ModB.same_thm MUST fail:\n{}",
        String::from_utf8_lossy(&rej_v2.stdout)
    );
    let rj_v2 = parse_json(&rej_v2);
    assert_eq!(rj_v2["diagnostic_code"], "E_CERT_SOURCE_MISMATCH", "{rj_v2}");
    let reasons_v2 = rj_v2["source_mismatch_reasons"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|v| v.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        reasons_v2.contains("B0") && reasons_v2.contains("B1"),
        "[R2-8 v2] expected mismatch against ModB's B0 ~> B1:\n{reasons_v2}"
    );
}

#[test]
fn opus_r2_9_correctness_cert_source_binding_rejects_source_with_security_theorems() {
    let (dir, _guard) = make_temp_dir("opus_r2_9_correct_thm");
    let pure_scheme_src = r#"level L3

scheme SmallShiftOnly:
  fn keygen() -> Z_26:
    k <-$ Z_26
    return k
  fn encrypt(pt: Z_26, key: Z_26) -> Z_26:
    return (pt + key) % 26
  fn decrypt(ct: Z_26, key: Z_26) -> Z_26:
    return (ct + 26 - key) % 26
"#;
    let pure_file = write_file(&dir, "pure_scheme.oven", pure_scheme_src);
    let cert_path = dir.join("pure_scheme.correct.cert.json");
    let bk = run_oven(&[
        "bake",
        pure_file.to_str().unwrap(),
        "--no-lean",
        "--emit-cert",
        cert_path.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(
        bk.status.code(),
        Some(0),
        "Opus R2-9 pure scheme bake failed:\n{}",
        String::from_utf8_lossy(&bk.stdout)
    );

    // Positive control: correctness cert verifies cleanly against pure scheme source!
    let ok = run_oven(&[
        "verify-cert",
        cert_path.to_str().unwrap(),
        "--source",
        pure_file.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(
        ok.status.code(),
        Some(0),
        "Opus R2-9 positive control must pass:\n{}",
        String::from_utf8_lossy(&ok.stdout)
    );

    // Exploit: same scheme PLUS an extra security `theorem extra_thm` in `--source`!
    let with_thm_src = format!(
        "{pure_scheme_src}\n\
game G0:\n  x <-$ Bits(128)\n  return x\n\
game G1:\n  x <-$ Bits(128)\n  return x\n\
theorem extra_thm\n  threat unbounded passive adversary\n  claim: G0 === G1\n  bound: 0\nproof:\n  G0 ~> G1 by egg | loss: 0\n"
    );
    let with_thm_file = write_file(&dir, "scheme_plus_theorem.oven", &with_thm_src);
    let rej = run_oven(&[
        "verify-cert",
        cert_path.to_str().unwrap(),
        "--source",
        with_thm_file.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_ne!(
        rej.status.code(),
        Some(0),
        "Opus R2-9: correctness-only cert MUST fail verify-cert --source when source declares security theorem `extra_thm`:\n{}",
        String::from_utf8_lossy(&rej.stdout)
    );
    let rj = parse_json(&rej);
    assert_eq!(rj["diagnostic_code"], "E_CERT_SOURCE_MISMATCH", "{rj}");
    let reasons = rj["source_mismatch_reasons"]
        .as_array()
        .expect("source_mismatch_reasons")
        .iter()
        .filter_map(|v| v.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        reasons.contains("extra_thm"),
        "Opus R2-9: expected `extra_thm` in mismatch reasons:\n{reasons}"
    );
}

#[test]
fn rt3_2_3_correct_v3_verify_cert_returns_exit_code_4_on_lean_divergence() {
    let (dir, _guard) = make_temp_dir("rt3_2_3_exit4");
    let src = write_file(
        &dir,
        "small_shift_div.oven",
        r#"level L3

scheme SmallShiftDiv:
  fn keygen() -> Z_26:
    k <-$ Z_26
    return k
  fn encrypt(pt: Z_26, key: Z_26) -> Z_26:
    return (pt + key) % 26
  fn decrypt(ct: Z_26, key: Z_26) -> Z_26:
    return (ct + 26 - key) % 26
"#,
    );
    let cert_path = dir.join("small_shift_div.correct.cert.json");
    let bk = run_oven(&[
        "bake",
        src.to_str().unwrap(),
        "--no-lean",
        "--emit-cert",
        cert_path.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(bk.status.code(), Some(0));

    // Create a minimal bogus `--lean-root` directory (has `lakefile.lean` so `find_lean_root`
    // accepts it, but lacks `ProofOven.Kernel.CoreV3Correct`), inducing a Rust=true vs Lean=false
    // divergence to verify exit code 4 and `E_CERTCHECK_LEAN_DIVERGENCE` reporting.
    let bogus_lean = dir.join("bogus_lean");
    fs::create_dir_all(&bogus_lean).expect("create bogus lean root");
    fs::write(bogus_lean.join("lakefile.lean"), "-- empty bogus lakefile\n")
        .expect("write bogus lakefile");

    let out_json = run_oven(&[
        "verify-cert",
        cert_path.to_str().unwrap(),
        "--both",
        "--lean-root",
        bogus_lean.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(
        out_json.status.code(),
        Some(4),
        "RT3-2-3: Rust/Lean divergence on ProofCertificateV3Correct MUST exit with code 4:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out_json.stdout),
        String::from_utf8_lossy(&out_json.stderr)
    );
    let j = parse_json(&out_json);
    assert_eq!(j["agreed"], false, "{j}");
    assert_eq!(j["parity_status"], "E_CERTCHECK_LEAN_DIVERGENCE", "{j}");
    assert_eq!(j["diagnostic_code"], "E_CERTCHECK_LEAN_DIVERGENCE", "{j}");

    let out_plain = run_oven(&[
        "verify-cert",
        cert_path.to_str().unwrap(),
        "--both",
        "--lean-root",
        bogus_lean.to_str().unwrap(),
        "--format",
        "plain",
    ]);
    assert_eq!(out_plain.status.code(), Some(4));
    let plain = String::from_utf8_lossy(&out_plain.stdout);
    assert!(
        plain.contains("E_CERTCHECK_LEAN_DIVERGENCE"),
        "RT3-2-3: plain output must report E_CERTCHECK_LEAN_DIVERGENCE:\n{plain}"
    );
}

#[test]
fn kimi_rt_2_4_v3_slices_1_2_4_source_rejects_badsym_and_failing_test() {
    let (dir, _guard) = make_temp_dir("rt_2_4");
    let bad_sym = r#"

scheme BadSymExtra is SymEnc:
  fn encrypt(m: Int, k: Int) -> Int:
    return m + k
  fn decrypt(c: Int, k: Int) -> Int:
    return c + k
"#;
    let fail_test = r#"

test "unrelated_failing_test":
  assert(2 + 2 == 5)
"#;

    let cases = [
        ("s1", "tests/phase11_slice1/elgamal_ind_cpa_v3.oven"),
        ("s2", "tests/phase11_slices234/prf_mac_euf_cma_v3.oven"),
        ("s4", "tests/phase11_slices234/hybrid_pke_kem_dem_v3.oven"),
    ];

    for (tag, rel_path) in cases {
        let clean_path = repo_root().join(rel_path);
        let clean_src = fs::read_to_string(&clean_path).expect("read clean fixture");
        let cert_path = dir.join(format!("{tag}.cert.json"));
        let bk = run_oven(&[
            "bake",
            clean_path.to_str().unwrap(),
            "--no-lean",
            "--emit-cert",
            cert_path.to_str().unwrap(),
            "--format",
            "json",
        ]);
        assert_eq!(
            bk.status.code(),
            Some(0),
            "RT-2-4 [{tag}] baseline bake failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&bk.stdout),
            String::from_utf8_lossy(&bk.stderr)
        );

        let clean_vc = run_oven(&[
            "verify-cert",
            cert_path.to_str().unwrap(),
            "--rust",
            "--source",
            clean_path.to_str().unwrap(),
            "--format",
            "json",
        ]);
        assert_eq!(
            clean_vc.status.code(),
            Some(0),
            "RT-2-4 [{tag}] clean verify-cert --source failed:\n{}",
            String::from_utf8_lossy(&clean_vc.stdout)
        );

        for (mut_tag, snippet, expected_code) in [
            ("badsym", bad_sym, "E_SCHEME_ROUNDTRIP_FAILED"),
            ("failtest", fail_test, "E_POLICY_TEST_FAILED"),
        ] {
            let mut_path = write_file(
                &dir,
                &format!("{tag}_{mut_tag}.oven"),
                &format!("{clean_src}{snippet}"),
            );
            for mode in ["--rust", "--both"] {
                let vc = run_oven(&[
                    "verify-cert",
                    cert_path.to_str().unwrap(),
                    mode,
                    "--source",
                    mut_path.to_str().unwrap(),
                    "--format",
                    "json",
                ]);
                assert_eq!(
                    vc.status.code(),
                    Some(3),
                    "RT-2-4 [{tag}/{mut_tag}/{mode}] MUST reject mutated source with rc=3:\nstdout:\n{}\nstderr:\n{}",
                    String::from_utf8_lossy(&vc.stdout),
                    String::from_utf8_lossy(&vc.stderr)
                );
                let j = parse_json(&vc);
                assert_eq!(j["ok"], false, "[{tag}/{mut_tag}/{mode}]: {j}");
                assert_eq!(j["source_matched"], false, "[{tag}/{mut_tag}/{mode}]: {j}");
                assert_eq!(
                    j["diagnostic_code"], "E_CERT_SOURCE_MISMATCH",
                    "[{tag}/{mut_tag}/{mode}]: {j}"
                );
                let reasons = j["source_mismatch_reasons"]
                    .as_array()
                    .expect("source_mismatch_reasons")
                    .iter()
                    .filter_map(|v| v.as_str())
                    .collect::<Vec<_>>()
                    .join("\n");
                assert!(
                    reasons.contains(expected_code),
                    "RT-2-4 [{tag}/{mut_tag}/{mode}] expected `{expected_code}` in reasons:\n{reasons}"
                );
            }
        }
    }
}

#[test]
fn kimi_rt_2_5_correct_v3_source_rejects_failing_inline_test() {
    let (dir, _guard) = make_temp_dir("rt_2_5");
    let clean_path = repo_root().join("tests/phase11_wave7/xor_otp_symenc.oven");
    let clean_src = fs::read_to_string(&clean_path).expect("read xor_otp fixture");
    let cert_path = dir.join("xor_otp.correct.cert.json");
    let bk = run_oven(&[
        "bake",
        clean_path.to_str().unwrap(),
        "--no-lean",
        "--emit-cert",
        cert_path.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(bk.status.code(), Some(0));

    let clean_vc = run_oven(&[
        "verify-cert",
        cert_path.to_str().unwrap(),
        "--rust",
        "--source",
        clean_path.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(clean_vc.status.code(), Some(0));

    let mut_path = write_file(
        &dir,
        "mut_corr_test.oven",
        &format!(
            "{clean_src}\n\ntest \"unrelated_failing_test\":\n  assert(2 + 2 == 5)\n"
        ),
    );
    for mode in ["--rust", "--both"] {
        let vc = run_oven(&[
            "verify-cert",
            cert_path.to_str().unwrap(),
            mode,
            "--source",
            mut_path.to_str().unwrap(),
            "--format",
            "json",
        ]);
        assert_eq!(
            vc.status.code(),
            Some(3),
            "RT-2-5 [{mode}] MUST reject failing inline test with rc=3:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&vc.stdout),
            String::from_utf8_lossy(&vc.stderr)
        );
        let j = parse_json(&vc);
        assert_eq!(j["ok"], false, "{j}");
        assert_eq!(j["source_matched"], false, "{j}");
        assert_eq!(j["diagnostic_code"], "E_CERT_SOURCE_MISMATCH", "{j}");
        let reasons = j["source_mismatch_reasons"]
            .as_array()
            .expect("source_mismatch_reasons")
            .iter()
            .filter_map(|v| v.as_str())
            .collect::<Vec<_>>()
            .join("\n");
        assert!(
            reasons.contains("E_POLICY_TEST_FAILED"),
            "RT-2-5 [{mode}] expected E_POLICY_TEST_FAILED in reasons:\n{reasons}"
        );
    }
}

#[test]
fn kimi_rt_1_30_cook_lean_verify_rejects_broken_scheme_and_failing_test() {
    let (dir, _guard) = make_temp_dir("rt_1_30");
    let scheme_tmpl = |level: &str| {
        format!(
            r#"level {level}
scheme BadSym is SymEnc:
  fn encrypt(m: Int, k: Int) -> Int:
    return m + k
  fn decrypt(c: Int, k: Int) -> Int:
    return c + k
game G1:
  x <-$ Bits(128)
  return x
game G2:
  y <-$ Bits(128)
  return y
theorem otp_t
  claim: G1 === G2
  bound: 0
proof:
  G1 ~> G2 by egg | loss: 0
"#
        )
    };
    let test_tmpl = |level: &str| {
        format!(
            r#"level {level}
game G1:
  k <-$ Bits(8)
  return k
game G2:
  k <-$ Bits(8)
  return k
theorem t_ok
  claim: G1 === G2
  bound: 0
proof:
  G1 ~> G2 by egg | loss: 0
test "bad_inline":
  assert(1 == 2)
"#
        )
    };

    let cases = [
        ("l3_scheme", scheme_tmpl("L3"), 5, "E_SCHEME_ROUNDTRIP_FAILED"),
        ("l2_scheme", scheme_tmpl("L2"), 5, "E_SCHEME_ROUNDTRIP_FAILED"),
        ("l3_test", test_tmpl("L3"), 1, "E_POLICY_TEST_FAILED"),
        ("l2_test", test_tmpl("L2"), 1, "E_POLICY_TEST_FAILED"),
    ];

    for (tag, src, expected_rc, expected_code) in cases {
        let path = write_file(&dir, &format!("{tag}.oven"), &src);
        let out_verify = run_oven(&[
            "cook",
            path.to_str().unwrap(),
            "--to",
            "lean",
            "--verify",
            "--format",
            "json",
        ]);
        assert_eq!(
            out_verify.status.code(),
            Some(expected_rc),
            "RT-1-30 [{tag}] --verify expected rc={expected_rc}:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out_verify.stdout),
            String::from_utf8_lossy(&out_verify.stderr)
        );
        let j = parse_json(&out_verify);
        assert_eq!(j["ok"], false, "[{tag}]: {j}");
        assert_eq!(j["verified"], false, "[{tag}]: {j}");
        assert_eq!(j["code"], expected_code, "[{tag}]: {j}");

        let out_noverify = run_oven(&[
            "cook",
            path.to_str().unwrap(),
            "--to",
            "lean",
            "--format",
            "json",
        ]);
        assert_eq!(
            out_noverify.status.code(),
            Some(expected_rc),
            "RT-1-30 [{tag}] without --verify expected rc={expected_rc}:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out_noverify.stdout),
            String::from_utf8_lossy(&out_noverify.stderr)
        );
        let j2 = parse_json(&out_noverify);
        assert_eq!(j2["ok"], false, "[{tag} no-verify]: {j2}");
        assert_eq!(j2["verified"], false, "[{tag} no-verify]: {j2}");
        assert_eq!(j2["code"], expected_code, "[{tag} no-verify]: {j2}");
    }
}

#[test]
fn opus_rt_2_2_v1_v2_source_binds_protocol_name_and_axioms() {
    let (dir, _guard) = make_temp_dir("rt_2_2");

    // V1 against canonical examples/12_ind_cpa_game_elgamal.oven
    let v1_src = repo_root().join("examples/12_ind_cpa_game_elgamal.oven");
    let v1_cert_path = dir.join("v1.cert.json");
    let bk_v1 = run_oven(&[
        "bake",
        v1_src.to_str().unwrap(),
        "--no-lean",
        "--emit-cert",
        v1_cert_path.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(bk_v1.status.code(), Some(0));

    let v1_clean_vc = run_oven(&[
        "verify-cert",
        v1_cert_path.to_str().unwrap(),
        "--rust",
        "--source",
        v1_src.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(v1_clean_vc.status.code(), Some(0));

    let v1_orig: proofoven_certcheck::ProofCertificateV1 =
        serde_json::from_str(&fs::read_to_string(&v1_cert_path).unwrap()).unwrap();

    let mut v1_pn = v1_orig.clone();
    v1_pn.protocol_name = "X25519_Handshake_Certified".to_string();
    v1_pn.seal_pure_digest();
    let v1_pn_path = write_file(
        &dir,
        "v1_forged_pn.json",
        &serde_json::to_string_pretty(&v1_pn).unwrap(),
    );
    let vc_v1_pn = run_oven(&[
        "verify-cert",
        v1_pn_path.to_str().unwrap(),
        "--rust",
        "--source",
        v1_src.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(
        vc_v1_pn.status.code(),
        Some(1),
        "RT-2-2 V1 forged protocol_name MUST be rejected:\n{}",
        String::from_utf8_lossy(&vc_v1_pn.stdout)
    );
    let j_v1_pn = parse_json(&vc_v1_pn);
    assert_eq!(j_v1_pn["diagnostic_code"], "E_CERT_SOURCE_MISMATCH", "{j_v1_pn}");
    assert!(
        j_v1_pn.to_string().contains("protocol_name"),
        "expected protocol_name mismatch reason: {j_v1_pn}"
    );

    let mut v1_dup_ax = v1_orig.clone();
    v1_dup_ax.axioms.push("propext".to_string());
    v1_dup_ax.seal_pure_digest();
    let v1_dup_ax_path = write_file(
        &dir,
        "v1_dup_ax.json",
        &serde_json::to_string_pretty(&v1_dup_ax).unwrap(),
    );
    let vc_v1_ax = run_oven(&[
        "verify-cert",
        v1_dup_ax_path.to_str().unwrap(),
        "--rust",
        "--source",
        v1_src.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(vc_v1_ax.status.code(), Some(1));
    let j_v1_ax = parse_json(&vc_v1_ax);
    assert_eq!(j_v1_ax["diagnostic_code"], "E_CERT_SOURCE_MISMATCH", "{j_v1_ax}");
    assert!(
        j_v1_ax.to_string().contains("duplicate axiom"),
        "expected duplicate axiom mismatch reason: {j_v1_ax}"
    );

    // V2 self-contained egg equivalence cert
    let v2_src = write_file(
        &dir,
        "v2_clean.oven",
        r#"level L3
module V2Proto:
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
"#,
    );
    let v2_cert_path = dir.join("v2.cert.json");
    let bk_v2 = run_oven(&[
        "bake",
        v2_src.to_str().unwrap(),
        "--no-lean",
        "--cert-v2",
        "--emit-cert",
        v2_cert_path.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(bk_v2.status.code(), Some(0));

    let v2_clean_vc = run_oven(&[
        "verify-cert",
        v2_cert_path.to_str().unwrap(),
        "--rust",
        "--source",
        v2_src.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(v2_clean_vc.status.code(), Some(0));

    let v2_raw = fs::read_to_string(&v2_cert_path).unwrap();
    let mut v2_orig: proofoven_certcheck::ProofCertificateV2 =
        if v2_raw.trim_start().starts_with('[') {
            serde_json::from_str::<Vec<proofoven_certcheck::ProofCertificateV2>>(&v2_raw)
                .unwrap()
                .remove(0)
        } else {
            serde_json::from_str(&v2_raw).unwrap()
        };
    v2_orig.protocol_name = "X25519_Handshake_Certified".to_string();
    v2_orig.seal_pure_digest();
    let v2_pn_path = write_file(
        &dir,
        "v2_forged_pn.json",
        &serde_json::to_string_pretty(&v2_orig).unwrap(),
    );
    let vc_v2_pn = run_oven(&[
        "verify-cert",
        v2_pn_path.to_str().unwrap(),
        "--rust",
        "--source",
        v2_src.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(
        vc_v2_pn.status.code(),
        Some(3),
        "RT-2-2 V2 forged protocol_name MUST be rejected:\n{}",
        String::from_utf8_lossy(&vc_v2_pn.stdout)
    );
    let j_v2_pn = parse_json(&vc_v2_pn);
    assert_eq!(j_v2_pn["diagnostic_code"], "E_CERT_SOURCE_MISMATCH", "{j_v2_pn}");
    assert!(
        j_v2_pn.to_string().contains("protocol_name"),
        "expected protocol_name mismatch reason: {j_v2_pn}"
    );
}

#[test]
fn opus_rt_4_7_v3_and_correct_both_runs_lean_even_when_rust_rejects() {
    let (dir, _guard) = make_temp_dir("rt_4_7");

    // 1) V3 Slice 2 (`ProofCertificateV3Mac`) mutated assumption_name = "EUF_CMA", re-sealed
    let mac_src = repo_root().join("tests/phase11_slices234/prf_mac_euf_cma_v3.oven");
    let mac_cert_path = dir.join("mac.cert.json");
    let bk_mac = run_oven(&[
        "bake",
        mac_src.to_str().unwrap(),
        "--no-lean",
        "--emit-cert",
        mac_cert_path.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(bk_mac.status.code(), Some(0));

    let mut mac_cert: proofoven_certcheck::core_v3_mac::ProofCertificateV3Mac =
        serde_json::from_str(&fs::read_to_string(&mac_cert_path).unwrap()).unwrap();
    mac_cert.assumption_name = "EUF_CMA".to_string();
    mac_cert.seal_core_blake3();
    let mac_mut_path = write_file(
        &dir,
        "mac_m026.json",
        &serde_json::to_string_pretty(&mac_cert).unwrap(),
    );

    let out_mac = run_oven(&[
        "verify-cert",
        mac_mut_path.to_str().unwrap(),
        "--both",
        "--format",
        "json",
    ]);
    let jm = parse_json(&out_mac);
    assert_eq!(jm["rust_ok"], false, "RT-4-7 MAC rust_ok must be false: {jm}");
    let mac_lean_results = jm["lean_results"]
        .as_array()
        .expect("RT-4-7 MAC --both MUST run Lean even when Rust rejects");
    assert_eq!(mac_lean_results.len(), 1, "{jm}");
    let mac_lean_ok = jm["lean_ok"].as_bool().expect("lean_ok bool");
    if mac_lean_ok {
        assert_eq!(out_mac.status.code(), Some(4), "{jm}");
        assert_eq!(jm["agreed"], false, "{jm}");
        assert_eq!(jm["diagnostic_code"], "E_CERTCHECK_LEAN_DIVERGENCE", "{jm}");
    } else {
        assert_eq!(out_mac.status.code(), Some(3), "{jm}");
        assert_eq!(jm["agreed"], true, "{jm}");
        assert_eq!(jm["parity_status"], "PARITY_OK", "{jm}");
    }

    // 2) Tier D (`ProofCertificateV3Correct`) mutated scheme_name, re-sealed
    let corr_src = repo_root().join("tests/phase11_wave7/xor_otp_symenc.oven");
    let corr_cert_path = dir.join("corr.cert.json");
    let bk_corr = run_oven(&[
        "bake",
        corr_src.to_str().unwrap(),
        "--no-lean",
        "--emit-cert",
        corr_cert_path.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(bk_corr.status.code(), Some(0));

    let mut corr_cert: proofoven_certcheck::core_v3_correct::ProofCertificateV3Correct =
        serde_json::from_str(&fs::read_to_string(&corr_cert_path).unwrap()).unwrap();
    corr_cert.scheme_name = "TamperedSchemeName".to_string();
    corr_cert.seal_core_blake3();
    let corr_mut_path = write_file(
        &dir,
        "corr_tampered.json",
        &serde_json::to_string_pretty(&corr_cert).unwrap(),
    );

    let out_corr = run_oven(&[
        "verify-cert",
        corr_mut_path.to_str().unwrap(),
        "--both",
        "--format",
        "json",
    ]);
    let jc = parse_json(&out_corr);
    assert_eq!(jc["rust_ok"], false, "RT-4-7 Correct rust_ok must be false: {jc}");
    let corr_lean_results = jc["lean_results"]
        .as_array()
        .expect("RT-4-7 Correct --both MUST run Lean even when Rust rejects");
    assert_eq!(corr_lean_results.len(), 1, "{jc}");
    let corr_lean_ok = jc["lean_ok"].as_bool().expect("lean_ok bool");
    if corr_lean_ok {
        assert_eq!(out_corr.status.code(), Some(4), "{jc}");
        assert_eq!(jc["agreed"], false, "{jc}");
        assert_eq!(jc["diagnostic_code"], "E_CERTCHECK_LEAN_DIVERGENCE", "{jc}");
    } else {
        assert_eq!(out_corr.status.code(), Some(3), "{jc}");
        assert_eq!(jc["agreed"], true, "{jc}");
        assert_eq!(jc["parity_status"], "PARITY_OK", "{jc}");
    }

    // 3) Malformed / unknown field still rejects at parse time without invoking Lean
    let mut bad_val: Value = serde_json::from_str(&fs::read_to_string(&mac_cert_path).unwrap()).unwrap();
    bad_val["unexpected_extra_field"] = Value::Bool(true);
    let bad_path = write_file(
        &dir,
        "mac_unknown_field.json",
        &serde_json::to_string_pretty(&bad_val).unwrap(),
    );
    let out_bad = run_oven(&[
        "verify-cert",
        bad_path.to_str().unwrap(),
        "--both",
        "--format",
        "json",
    ]);
    assert_eq!(out_bad.status.code(), Some(3));
    let jb = parse_json(&out_bad);
    assert!(jb.get("lean_results").is_none(), "parse failure must not run Lean: {jb}");
}

#[test]
fn kimi_rt_3_14_bake_does_not_fabricate_counterexample_on_lowering_failure() {
    let (dir, _guard) = make_temp_dir("rt_3_14");
    let clean = fs::read_to_string(repo_root().join("tests/phase11_slice1/elgamal_ind_cpa_v3.oven"))
        .expect("read elgamal fixture");
    let mutated = clean.replace("(c1, c2) = c", "c1 = c.0\n      c2 = c.1");
    assert_ne!(clean, mutated);
    let path = write_file(&dir, "elgamal_tuple_proj.oven", &mutated);

    let out = run_oven(&[
        "bake",
        path.to_str().unwrap(),
        "--no-lean",
        "--format",
        "json",
    ]);
    let j = parse_json(&out);
    if out.status.code() != Some(0) {
        let diags = j["diagnostics"].as_array().expect("diagnostics array");
        for d in diags {
            if d["code"] == "E_PROVER_REDUCTION_ENDPOINT_MISMATCH" {
                let msg = d["message"].as_str().unwrap_or("");
                assert!(
                    !msg.contains("counterexample:") && !msg.contains("advantage curve"),
                    "RT-3-14: MUST NOT fabricate counterexample curve on lowering failure:\n{msg}"
                );
            }
        }
    }
}
