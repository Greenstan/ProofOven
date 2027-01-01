//! Gate G-W5 Batch 5A regression tests for `oven cook` and `oven estimate`:
//! - FAM-23 (`DS:EXT-GW5-171`): `oven cook` enforces Stage-1 errors (type mismatch, Burnt nonce reuse) across targets.
//! - FAM-43 (`DS:EXT-GW5-138`): `cook --to rust --verify-aeneas` fails closed on missing/empty artifacts or failed Lean check.
//! - FAM-43 (`DS:EXT-GW5-166`): `cook --to bin` routes function-only `.oven` files to embedded-VM so `--eval` works.
//! - FAM-24 (`Kimi:RT-4-11`): `estimate` fails closed on omitted/admitted proofs and emits `W_ESTIMATE_CONDITIONAL` in JSON.
//! - FAM-29 (`DS:EXT-GW5-193`): `estimate --scheme md5 --plot` omits unrelated MLWE curve/exports.
//! - FAM-29 (`DS:EXT-GW5-141`): explicit `--target-bits` overrides source `refine target:`.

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

fn make_temp_dir(label: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "oven_gw5_b5a_cook_est_{label}_{}_{}",
        std::process::id(),
        n
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn write_file(dir: &Path, name: &str, content: &str) -> PathBuf {
    let p = dir.join(name);
    fs::write(&p, content).unwrap();
    p
}

fn run_oven(args: &[&str]) -> Output {
    Command::new(oven_bin())
        .current_dir(repo_root())
        .args(args)
        .output()
        .expect("failed to execute oven")
}

fn parse_json(out: &Output) -> serde_json::Value {
    serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "invalid JSON ({e})\nstatus: {:?}\nstdout:\n{}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )
    })
}

const PURE_XOR_OVEN: &str = r#"level L1
fn xor_byte(a: Byte, b: Byte) -> Byte:
  return a xor b
"#;

#[test]
fn cook_rejects_type_mismatch_on_lean_latex_and_rust_targets() {
    let dir = make_temp_dir("cook_typeerr");
    let _guard = DirGuard(dir.clone());
    let src = r#"level L2
fn bad() -> Int:
  return "oops"
game G:
  return 0
theorem t
  claim: G ~=_s G
  bound: 0
proof:
"#;
    let file = write_file(&dir, "cook_typeerr.oven", src);
    let p = file.to_str().unwrap();

    for args in [
        vec!["cook", "--to", "lean", "--format", "json", p],
        vec!["cook", "--to", "lean", "--verify", "--format", "json", p],
        vec!["cook", "--to", "latex", "--format", "json", p],
        vec!["cook", "--to", "rust", "--format", "json", p],
    ] {
        let out = run_oven(&args);
        assert_eq!(
            out.status.code(),
            Some(1),
            "args {args:?} must fail with exit 1\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let j = parse_json(&out);
        assert_eq!(j["ok"], false, "args {args:?}: {j}");
        assert_eq!(j["verified"], false, "args {args:?}: {j}");
        assert_eq!(j["exit_code"], 1, "args {args:?}: {j}");
        assert_eq!(j["verdict"], "Raw", "args {args:?}: {j}");
        assert!(
            j["diagnostics"]
                .as_array()
                .is_some_and(|ds| ds.iter().any(|d| d["code"] == "E_TYPE_MISMATCH")),
            "args {args:?} must report E_TYPE_MISMATCH: {j}"
        );
    }
}

#[test]
fn cook_rejects_nonce_reuse_burnt_on_lean_latex_and_rust_targets() {
    let dir = make_temp_dir("cook_nonce");
    let _guard = DirGuard(dir.clone());
    let src = r#"level L2
fn ttp(m1: Bits(128), m2: Bits(128)):
  pad <-$ Bits(128)
  c1 = m1 xor pad
  c2 = m2 xor pad
  return (c1, c2)
"#;
    let file = write_file(&dir, "cook_nonce.oven", src);
    let p = file.to_str().unwrap();

    for args in [
        vec!["cook", "--to", "lean", "--format", "json", p],
        vec!["cook", "--to", "lean", "--verify", "--format", "json", p],
        vec!["cook", "--to", "latex", "--format", "json", p],
        vec!["cook", "--to", "rust", "--format", "json", p],
    ] {
        let out = run_oven(&args);
        assert_eq!(
            out.status.code(),
            Some(5),
            "args {args:?} must fail with exit 5 (Burnt)\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let j = parse_json(&out);
        assert_eq!(j["ok"], false, "args {args:?}: {j}");
        assert_eq!(j["verified"], false, "args {args:?}: {j}");
        assert_eq!(j["exit_code"], 5, "args {args:?}: {j}");
        assert_eq!(j["verdict"], "Burnt", "args {args:?}: {j}");
        assert!(
            j["diagnostics"]
                .as_array()
                .is_some_and(|ds| ds.iter().any(|d| d["code"] == "E_TYPE_NONCE_REUSE")),
            "args {args:?} must report E_TYPE_NONCE_REUSE: {j}"
        );
    }
}

#[cfg(unix)]
#[test]
fn cook_rust_verify_aeneas_rejects_exit0_mocks_with_missing_empty_or_invalid_artifacts() {
    use std::os::unix::fs::PermissionsExt;

    let cases = [
        (
            "no_artifacts",
            "#!/bin/sh\nexit 0\n",
            "#!/bin/sh\nexit 0\n",
        ),
        (
            "empty_llbc",
            "#!/bin/sh\nwhile [ $# -gt 0 ]; do\n  if [ \"$1\" = \"--dest-file\" ]; then shift; : > \"$1\"; exit 0; fi\n  shift\ndone\nexit 0\n",
            "#!/bin/sh\ndest=\".\"\nwhile [ $# -gt 0 ]; do\n  if [ \"$1\" = \"-dest\" ]; then shift; dest=\"$1\"; fi\n  shift\ndone\nprintf '-- ok\\n' > \"$dest/Out.lean\"\nexit 0\n",
        ),
        (
            "empty_lean",
            "#!/bin/sh\nwhile [ $# -gt 0 ]; do\n  if [ \"$1\" = \"--dest-file\" ]; then shift; printf '{\"llbc\":true}\\n' > \"$1\"; exit 0; fi\n  shift\ndone\nexit 0\n",
            "#!/bin/sh\ndest=\".\"\nwhile [ $# -gt 0 ]; do\n  if [ \"$1\" = \"-dest\" ]; then shift; dest=\"$1\"; fi\n  shift\ndone\n: > \"$dest/Out.lean\"\nexit 0\n",
        ),
        (
            "invalid_lean",
            "#!/bin/sh\nwhile [ $# -gt 0 ]; do\n  if [ \"$1\" = \"--dest-file\" ]; then shift; printf '{\"llbc\":true}\\n' > \"$1\"; exit 0; fi\n  shift\ndone\nexit 0\n",
            "#!/bin/sh\ndest=\".\"\nwhile [ $# -gt 0 ]; do\n  if [ \"$1\" = \"-dest\" ]; then shift; dest=\"$1\"; fi\n  shift\ndone\nprintf 'theorem bad : 1 = 2 := by rfl\\n' > \"$dest/Out.lean\"\nexit 0\n",
        ),
    ];

    for (label, charon_script, aeneas_script) in cases {
        let dir = make_temp_dir(&format!("aeneas_{label}"));
        let _guard = DirGuard(dir.clone());
        let src_path = write_file(&dir, "pure_xor.oven", PURE_XOR_OVEN);
        let out_dir = dir.join("out");
        let pack_bin = dir.join("pantry").join("packs").join("verify-rust").join("bin");
        fs::create_dir_all(&pack_bin).unwrap();

        let charon_sh = pack_bin.join("charon");
        fs::write(&charon_sh, charon_script).unwrap();
        fs::set_permissions(&charon_sh, fs::Permissions::from_mode(0o755)).unwrap();

        let aeneas_sh = pack_bin.join("aeneas");
        fs::write(&aeneas_sh, aeneas_script).unwrap();
        fs::set_permissions(&aeneas_sh, fs::Permissions::from_mode(0o755)).unwrap();

        for fmt in ["json", "plain"] {
            let out = Command::new(oven_bin())
                .current_dir(repo_root())
                .env("PROOFOVEN_PANTRY_DIR", dir.join("pantry"))
                .args([
                    "cook",
                    "--to",
                    "rust",
                    "--verify-aeneas",
                    "--format",
                    fmt,
                    "--out",
                ])
                .arg(&out_dir)
                .arg(&src_path)
                .output()
                .expect("run oven cook --to rust --verify-aeneas");

            let stdout = String::from_utf8_lossy(&out.stdout);
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                !out.status.success(),
                "{label} ({fmt}) must exit non-zero\nstdout:\n{stdout}\nstderr:\n{stderr}"
            );
            assert!(
                !stdout.contains("VERIFIED") && !stderr.contains("VERIFIED"),
                "{label} ({fmt}) must never print VERIFIED\nstdout:\n{stdout}\nstderr:\n{stderr}"
            );
            if fmt == "json" {
                let j = parse_json(&out);
                assert_eq!(j["ok"], false, "{label}: {j}");
                assert_ne!(j["aeneas"]["status"], "verified", "{label}: {j}");
            }
        }
    }
}

#[test]
fn cook_to_bin_function_only_file_supports_eval_harness() {
    let dir = make_temp_dir("cook_bin_fn_only");
    let _guard = DirGuard(dir.clone());
    let src_path = write_file(
        &dir,
        "fn_only.oven",
        "level L1\nfn foo() -> Int:\n  return 111\n",
    );
    let bin_path = dir.join("fn_only_bin");

    let cook_out = run_oven(&[
        "cook",
        "--to",
        "bin",
        "--format",
        "json",
        "--out",
        bin_path.to_str().unwrap(),
        src_path.to_str().unwrap(),
    ]);
    assert_eq!(
        cook_out.status.code(),
        Some(0),
        "cook --to bin failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&cook_out.stdout),
        String::from_utf8_lossy(&cook_out.stderr)
    );
    let j = parse_json(&cook_out);
    assert_eq!(j["ok"], true, "{j}");
    assert_eq!(j["backend"], "embedded-vm", "{j}");

    let eval_out = Command::new(&bin_path)
        .current_dir(&dir)
        .args(["--eval", "foo()"])
        .output()
        .expect("execute cooked binary");
    assert!(
        eval_out.status.success(),
        "cooked binary --eval failed: {}",
        String::from_utf8_lossy(&eval_out.stderr)
    );
    let stdout = String::from_utf8_lossy(&eval_out.stdout);
    assert!(
        stdout.contains("111"),
        "expected `111` from `--eval 'foo()'`, got: {stdout:?}"
    );
}

#[test]
fn estimate_omitted_and_admitted_proofs_fail_closed_with_w_estimate_conditional() {
    let dir = make_temp_dir("est_admit_omit");
    let _guard = DirGuard(dir.clone());

    let omitted_src = r#"level L2
game R:
  return 1
game I:
  return 0
theorem t_false
  claim: R ~=_c I
  bound: 2^-128
"#;
    let admitted_src = r#"level L2
game R:
  return 1
game I:
  return 0
theorem t_false
  claim: R ~=_c I
  bound: 2^-128
proof:
  R ~> I by admit("stub") | loss: 0
"#;

    for (label, src) in [("omitted", omitted_src), ("admitted", admitted_src)] {
        let path = write_file(&dir, &format!("{label}.oven"), src);
        let out = run_oven(&["estimate", "--format", "json", path.to_str().unwrap()]);
        assert_eq!(
            out.status.code(),
            Some(3),
            "{label}: expected exit 3\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let j = parse_json(&out);
        assert_eq!(j["ok"], false, "{label}: {j}");
        assert_eq!(j["exit_code"], 3, "{label}: {j}");
        assert_ne!(j["status"], "MeetsTarget", "{label}: {j}");
        assert_eq!(j["status"], "Unverified", "{label}: {j}");
        assert_eq!(j["estimates"][0]["meets_target"], false, "{label}: {j}");
        assert!(
            j["diagnostics"]
                .as_array()
                .is_some_and(|ds| ds.iter().any(|d| d["code"] == "W_ESTIMATE_CONDITIONAL")),
            "{label}: expected W_ESTIMATE_CONDITIONAL in JSON diagnostics: {j}"
        );
    }
}

#[test]
fn estimate_scheme_md5_plot_omits_mlwe_curve_and_exports() {
    let dir = make_temp_dir("est_md5_plot");
    let _guard = DirGuard(dir.clone());
    let svg_path = dir.join("md5.svg");
    let tex_path = dir.join("md5.tex");

    let out = run_oven(&[
        "estimate",
        "--scheme",
        "md5",
        "--plot",
        "--export-svg",
        svg_path.to_str().unwrap(),
        "--export-pgfplots",
        tex_path.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(out.status.code(), Some(4));
    let j = parse_json(&out);
    assert_eq!(j["ok"], false, "{j}");
    assert_eq!(j["family"], "Broken", "{j}");
    assert!(j["plot"].is_null(), "md5 plot must be null, not MLWE: {j}");
    assert!(j["exported_svg"].is_null(), "md5 exported_svg must be null: {j}");
    assert!(
        j["exported_pgfplots"].is_null(),
        "md5 exported_pgfplots must be null: {j}"
    );
    assert!(!svg_path.exists(), "must not emit MLWE SVG for md5");
    assert!(!tex_path.exists(), "must not emit MLWE PGFPlots for md5");
    let raw_json = String::from_utf8_lossy(&out.stdout);
    assert!(
        !raw_json.contains("MLWE"),
        "md5 JSON output must never contain MLWE curve: {raw_json}"
    );

    let plain = run_oven(&["estimate", "--scheme", "md5", "--plot", "--format", "plain"]);
    assert_eq!(plain.status.code(), Some(4));
    let plain_txt = String::from_utf8_lossy(&plain.stdout);
    assert!(
        !plain_txt.contains("MLWE"),
        "md5 plain output must never contain MLWE curve:\n{plain_txt}"
    );
}

#[test]
fn estimate_explicit_target_bits_overrides_refine_target() {
    let dir = make_temp_dir("est_target_override");
    let _guard = DirGuard(dir.clone());
    let src = r#"level L2
import std.assump.DDH
import std.ec.P256

game G:
  k <-$ Bits(128)
  return k

theorem t
  assuming DDH(P256)
  claim: G ~= G
  bound: Adv(DDH(P256))
proof:
  G ~> G by egg | loss: 0

refine t:
  target: classical 128 bits
"#;
    let file = write_file(&dir, "refine_128.oven", src);
    let p = file.to_str().unwrap();

    let default_out = run_oven(&["estimate", "--format", "json", p]);
    assert_eq!(
        default_out.status.code(),
        Some(0),
        "default estimate should honor refine target 128\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&default_out.stdout),
        String::from_utf8_lossy(&default_out.stderr)
    );
    let dj = parse_json(&default_out);
    assert_eq!(dj["status"], "MeetsTarget", "{dj}");

    let override_out = run_oven(&[
        "estimate",
        "--target-bits",
        "256",
        "--format",
        "json",
        p,
    ]);
    assert_eq!(
        override_out.status.code(),
        Some(4),
        "explicit --target-bits 256 must override refine target 128\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&override_out.stdout),
        String::from_utf8_lossy(&override_out.stderr)
    );
    let oj = parse_json(&override_out);
    assert_eq!(oj["ok"], false, "{oj}");
    assert_eq!(oj["status"], "BelowTarget", "{oj}");
    assert_ne!(oj["status"], "MeetsTarget", "{oj}");
    assert_eq!(oj["estimates"][0]["meets_target"], false, "{oj}");
}
