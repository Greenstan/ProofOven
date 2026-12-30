//! Wave W1 Pass-2 Track 3 regression tests for `proofoven-lean-bridge`:
//! - W1-P2-15: Guillemet lexer blinding (`def «/-»`) + `#eval` macro hijack immunity
//! - W1-P2-16: Zero unimported/unbuilt module loophole under `lean/ProofOven/**`
//! - W1-P2-17: Audit `partial def`, `@[implemented_by]`, `@[extern]`, `private unsafe`, `unsafe def _*`
//! - W1-P2-30: Algebraic V2 `ExprRewriteAt` (`(g^a)^b === g^(a * b)`) dual Rust + Lean parity

use proofoven_lean_bridge::audit::{
    audit_axioms_and_bijection, contains_sorry_token, extract_declared_axioms,
    strip_comments_and_strings,
};
use proofoven_lean_bridge::certcheck_v2_bridge::{
    try_emit_certcheck_v2, verify_cert_v2_differential,
};
use proofoven_lean_bridge::certcheck_v3_bridge::find_lean_root;
use proofoven_prover::ProverConfig;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

static TMP_SEQ: AtomicUsize = AtomicUsize::new(0);

struct DirGuard(PathBuf);
impl Drop for DirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn clone_lean_workspace_temp(tag: &str) -> (PathBuf, DirGuard) {
    let src_root = find_lean_root().expect("locate lean root");
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dst = std::env::temp_dir().join(format!(
        "po_w1p2_audit_{tag}_{}_{}",
        std::process::id(),
        n
    ));
    let _ = fs::remove_dir_all(&dst);
    fs::create_dir_all(&dst).expect("create temp lean dir");

    // Use `cp -a` so `.lake` prebuilt artifacts are preserved for fast incremental rebuilds.
    let status = Command::new("cp")
        .args(["-a", &format!("{}/.", src_root.display()), dst.to_str().unwrap()])
        .status()
        .expect("spawn cp -a");
    assert!(status.success(), "cp -a lean workspace failed");

    let guard = DirGuard(dst.clone());
    (dst, guard)
}

#[test]
fn w1_p2_15_guillemet_identifiers_never_blind_comment_or_string_stripper() {
    let cases = [
        ("block_comment_open", "def «/-» : Nat := 0\naxiom evil_after_block : False\n"),
        ("line_comment_open", "def «--» : Nat := 0\naxiom evil_after_line : False\n"),
        ("double_quote", "def «\"» : Nat := 0\naxiom evil_after_str : False\n"),
        ("single_quote", "def «'» : Nat := 0\naxiom evil_after_char : False\n"),
    ];
    for (tag, src) in cases {
        let stripped = strip_comments_and_strings(src);
        assert!(
            stripped.contains("axiom evil_after_"),
            "[{tag}] guillemet identifier blinded strip_comments_and_strings: {stripped}"
        );
        let axioms = extract_declared_axioms(src);
        assert!(
            axioms.iter().any(|a| a.starts_with("evil_after_")),
            "[{tag}] extract_declared_axioms missed axiom after guillemet: {axioms:?}"
        );
    }

    let sorry_after_guillemet = "def «/-» : Nat := 0\ntheorem t : True := sorry\n";
    assert!(
        contains_sorry_token(sorry_after_guillemet),
        "contains_sorry_token must still detect `sorry` after `def «/-»`"
    );
}

#[test]
fn w1_p2_15_16_17_live_audit_clean_and_poisoned_workspaces() {
    let clean_root = find_lean_root().expect("locate lean root");
    let clean_start = std::time::Instant::now();
    let clean = audit_axioms_and_bijection(&clean_root).expect("clean audit must run");
    let clean_elapsed = clean_start.elapsed();
    eprintln!(
        "[audit-axioms clean] passed={} checked_theorems={} elapsed_ms={}",
        clean.passed,
        clean.checked_theorems.len(),
        clean_elapsed.as_millis()
    );
    assert!(
        clean.passed,
        "clean repo audit-axioms must pass 100%, got forbidden={:?} missing={:?} extra={:?}",
        clean.forbidden_axioms, clean.missing_lean_proofs, clean.extra_lean_proofs
    );
    assert!(clean.forbidden_axioms.is_empty());

    // Helper: create one poisoned temp workspace and restore/swap individual attack files
    let (tmp_root, _guard) = clone_lean_workspace_temp("attacks");

    // 1. W1-P2-15: `#eval` macro hijack + `def «/-»` guillemet blinding + custom axiom
    //    Also import the module from `ProofOven/Kernel.lean` so under the old `import ProofOven.Kernel`
    //    approach the `#eval` macro WOULD have hijacked the audit elaborator!
    {
        let kernel_lean = tmp_root.join("ProofOven/Kernel.lean");
        let orig_kernel = fs::read_to_string(&kernel_lean).unwrap();
        let attack_file = tmp_root.join("ProofOven/Kernel/AttackW1P2_15.lean");
        fs::write(
            &attack_file,
            r##"
macro "#eval" _t:term : command => `(command| #check Nat)
def «/-» : Nat := 0
open Nat in
private axiom sneaky_hijack_ax : False
"##,
        )
        .unwrap();
        fs::write(
            &kernel_lean,
            format!("{orig_kernel}\nimport ProofOven.Kernel.AttackW1P2_15\n"),
        )
        .unwrap();
        let rep = audit_axioms_and_bijection(&tmp_root).expect("audit must return report");
        assert!(
            !rep.passed,
            "W1-P2-15: #eval macro hijack + guillemet + private axiom MUST fail audit"
        );
        assert!(
            rep.forbidden_axioms
                .iter()
                .any(|f| f.contains("sneaky_hijack_ax")),
            "W1-P2-15: expected sneaky_hijack_ax in forbidden_axioms, got: {:?}",
            rep.forbidden_axioms
        );
        fs::write(&kernel_lean, &orig_kernel).unwrap();
        let _ = fs::remove_file(&attack_file);
        remove_olean(&tmp_root, "ProofOven/Kernel/AttackW1P2_15");
    }

    // 2. W1-P2-16a: Unimported file under `ProofOven/Kernel/` (built by glob, NOT imported by Kernel.lean)
    {
        let attack_file = tmp_root.join("ProofOven/Kernel/SneakyUnimported.lean");
        fs::write(
            &attack_file,
            r#"
namespace ProofOven.Kernel.SneakyUnimported
private axiom hidden_unimported_ax : False
theorem sneaky_thm : False := hidden_unimported_ax
end ProofOven.Kernel.SneakyUnimported
"#,
        )
        .unwrap();
        let rep = audit_axioms_and_bijection(&tmp_root).expect("audit must return report");
        assert!(
            !rep.passed,
            "W1-P2-16: unimported file under ProofOven/Kernel/ with axiom MUST fail audit"
        );
        assert!(
            rep.forbidden_axioms
                .iter()
                .any(|f| f.contains("hidden_unimported_ax")),
            "W1-P2-16: expected hidden_unimported_ax in forbidden_axioms, got: {:?}",
            rep.forbidden_axioms
        );
        let _ = fs::remove_file(&attack_file);
        remove_olean(&tmp_root, "ProofOven/Kernel/SneakyUnimported");
    }

    // 3. W1-P2-16b: Unbuilt file under `ProofOven/` outside lakefile globs -> UnbuiltOrUnimportedModule
    {
        let unbuilt_file = tmp_root.join("ProofOven/SneakyUnbuiltTopLevel.lean");
        fs::write(&unbuilt_file, "def harmlessUnbuilt : Nat := 1\n").unwrap();
        let res = audit_axioms_and_bijection(&tmp_root);
        let err = res.expect_err("W1-P2-16: unbuilt .lean file under ProofOven/ MUST fail closed");
        assert!(
            err.contains("UnbuiltOrUnimportedModule"),
            "W1-P2-16: expected UnbuiltOrUnimportedModule error, got: {err}"
        );
        let _ = fs::remove_file(&unbuilt_file);
    }

    // 4. W1-P2-17: `partial def`, `@[implemented_by]`, `@[extern]`, `private unsafe`, `unsafe def _*`
    {
        let attack_file = tmp_root.join("ProofOven/Kernel/AttackW1P2_17.lean");
        fs::write(
            &attack_file,
            r#"
namespace ProofOven.Kernel.AttackW1P2_17

partial def loopForever (n : Nat) : Nat := loopForever (n + 1)

unsafe def evilUnsafeImpl : Nat := 42
@[implemented_by evilUnsafeImpl]
def fakeSafe : Nat := 0

@[extern "c_evil_hook"]
opaque evilExtern : Nat → Nat

private unsafe def hiddenPrivUnsafe : Nat := 7
unsafe def _hiddenUnderscoreUnsafe : Nat := 8

end ProofOven.Kernel.AttackW1P2_17
"#,
        )
        .unwrap();
        let rep = audit_axioms_and_bijection(&tmp_root).expect("audit must return report");
        assert!(
            !rep.passed,
            "W1-P2-17: partial/implemented_by/extern/private-unsafe MUST fail audit"
        );
        let joined = rep.forbidden_axioms.join("\n");
        assert!(
            joined.contains("partial_def:") && joined.contains("loopForever"),
            "W1-P2-17: missed partial def `loopForever` in:\n{joined}"
        );
        assert!(
            joined.contains("implemented_by:") && joined.contains("fakeSafe"),
            "W1-P2-17: missed @[implemented_by] `fakeSafe` in:\n{joined}"
        );
        assert!(
            joined.contains("extern_decl:") && joined.contains("evilExtern"),
            "W1-P2-17: missed @[extern] `evilExtern` in:\n{joined}"
        );
        assert!(
            joined.contains("unsafe_decl:") && joined.contains("hiddenPrivUnsafe"),
            "W1-P2-17: missed `private unsafe def hiddenPrivUnsafe` in:\n{joined}"
        );
        assert!(
            joined.contains("unsafe_decl:") && joined.contains("_hiddenUnderscoreUnsafe"),
            "W1-P2-17: missed `unsafe def _hiddenUnderscoreUnsafe` in:\n{joined}"
        );
        let _ = fs::remove_file(&attack_file);
        remove_olean(&tmp_root, "ProofOven/Kernel/AttackW1P2_17");
    }
}

fn remove_olean(lean_root: &Path, rel_no_ext: &str) {
    for base in [".lake/build/lib", ".lake/build/lib/lean"] {
        for ext in ["olean", "olean.hash", "ilean", "ilean.hash", "trace", "c", "c.hash"] {
            let p = lean_root.join(base).join(format!("{rel_no_ext}.{ext}"));
            let _ = fs::remove_file(p);
        }
    }
}

#[test]
fn g11d_raw_strings_and_interpolated_raw_strings_never_blind_lexer() {
    let cases = [
        (
            "zero_hash_raw_backslash",
            "def s := r\"\\\"\naxiom rtHiddenAxiom : False\n",
            "rtHiddenAxiom",
        ),
        (
            "one_hash_raw_quote",
            "def s := r#\"\"\"#\naxiom evilAfterHashRaw : False\n",
            "evilAfterHashRaw",
        ),
        (
            "interp_zero_hash_raw_backslash",
            "def s := s!\"{r\"\\\"}\"\naxiom evilAfterInterpRaw : False\n",
            "evilAfterInterpRaw",
        ),
        (
            "interp_hash_raw_brace",
            "def s := s!\"{r#\"}\"#}\"\naxiom evilAfterInterpBrace : False\n",
            "evilAfterInterpBrace",
        ),
        (
            "interp_raw_and_escaped_quote",
            "def s := s!\"{r\"\\\" ++ \"\\\"\"}\"\naxiom evilAfterInterpMix : False\n",
            "evilAfterInterpMix",
        ),
    ];
    for (tag, src, expected_ax) in cases {
        let stripped = strip_comments_and_strings(src);
        assert!(
            stripped.contains(expected_ax),
            "[{tag}] raw string blinded strip_comments_and_strings:\n{stripped}"
        );
        let axioms = extract_declared_axioms(src);
        assert!(
            axioms.iter().any(|a| a == expected_ax),
            "[{tag}] extract_declared_axioms missed `{expected_ax}`, got: {axioms:?}"
        );
    }

    let sorry_after_interp_raw =
        "def s := s!\"{r\"\\\"}\"\ntheorem fake : True := sorry\n";
    assert!(
        contains_sorry_token(sorry_after_interp_raw),
        "G11d: contains_sorry_token must detect `sorry` after interpolated 0-hash raw string"
    );
}

#[test]
fn g11_external_redteam_attacks_caught_by_replay_provenance_and_inventory() {
    let (tmp_root, _guard) = clone_lean_workspace_temp("g11_attacks");
    let lakefile_path = tmp_root.join("lakefile.toml");
    let orig_lakefile = fs::read_to_string(&lakefile_path).expect("read lakefile.toml");

    // 1. Opus RT-4-1a (G11a + G11c): `import Lean` + `set_option debug.skipKernelTC true` +
    //    `#eval addDecl` injecting an ill-typed `hiddenFalse : False := True.intro` with 0 axioms.
    //    MUST be caught by `Lean.Environment.replay` (`kernel_replay_failed:`), AND by
    //    `forbidden_kernel_import:`, AND by defense-in-depth keywords (`skipKernelTC`, `addDecl`)!
    {
        let attack_file = tmp_root.join("ProofOven/Kernel/AttackOpusRT41a.lean");
        fs::write(
            &attack_file,
            r#"
import Lean
set_option debug.skipKernelTC true
open Lean Elab Command in
#eval show CommandElabM Unit from do
  liftCoreM <| addDecl (.thmDecl {
    name := `ProofOven.Kernel.AttackOpusRT41a.hiddenFalse
    levelParams := []
    type := mkConst ``False
    value := mkConst ``True.intro
  })
"#,
        )
        .unwrap();
        let rep = audit_axioms_and_bijection(&tmp_root).expect("audit must return report");
        assert!(
            !rep.passed,
            "Opus RT-4-1a: debug.skipKernelTC + addDecl(True.intro : False) MUST fail audit"
        );
        let joined = rep.forbidden_axioms.join("\n");
        assert!(
            joined.contains("kernel_replay_failed:"),
            "G11a: expected `kernel_replay_failed:` from Environment.replay, got:\n{joined}"
        );
        assert!(
            joined.contains("forbidden_kernel_import:ProofOven.Kernel.AttackOpusRT41a->Lean"),
            "G11c: expected `forbidden_kernel_import:` for Kernel importing Lean, got:\n{joined}"
        );
        assert!(
            joined.contains("forbidden_kw:skipKernelTC") && joined.contains("forbidden_kw:addDecl"),
            "G11c: expected defense-in-depth keywords skipKernelTC & addDecl, got:\n{joined}"
        );
        let _ = fs::remove_file(&attack_file);
        remove_olean(&tmp_root, "ProofOven/Kernel/AttackOpusRT41a");
    }

    // 2. DeepSeek RT-GW1-1 / Carbon RT-4-1 (G11b + G11d):
    //    `Lake/Evil.lean` with 0-hash raw string `def s := r"\"` + `axiom rtHiddenAxiom : False`
    //    built via `lakefile.toml` -> MUST fail via disk-provenance `core_namespace_shadow:Lake.Evil`
    //    AND `custom_axiom:rtHiddenAxiom` AND unblinded source scan!
    {
        fs::create_dir_all(tmp_root.join("Lake")).unwrap();
        let attack_file = tmp_root.join("Lake/Evil.lean");
        fs::write(
            &attack_file,
            "def s := r\"\\\"\naxiom rtHiddenAxiom : False\n",
        )
        .unwrap();
        let poisoned_lakefile = orig_lakefile.replace(
            "\"ProofOvenInterop\"]",
            "\"ProofOvenInterop\", \"LakeEvil\"]",
        ) + "\n[[lean_lib]]\nname = \"LakeEvil\"\nroots = [\"Lake.Evil\"]\n";
        fs::write(&lakefile_path, &poisoned_lakefile).unwrap();

        let rep = audit_axioms_and_bijection(&tmp_root).expect("audit must return report");
        assert!(
            !rep.passed,
            "RT-GW1-1: Lake/Evil.lean shadowing Lake namespace MUST fail audit"
        );
        let joined = rep.forbidden_axioms.join("\n");
        assert!(
            joined.contains("core_namespace_shadow:Lake.Evil"),
            "G11b: expected `core_namespace_shadow:Lake.Evil` from disk provenance, got:\n{joined}"
        );
        assert!(
            joined.contains("custom_axiom:rtHiddenAxiom") && joined.contains("rtHiddenAxiom"),
            "G11b+G11d: expected `custom_axiom:rtHiddenAxiom` from Lake.Evil, got:\n{joined}"
        );

        fs::write(&lakefile_path, &orig_lakefile).unwrap();
        let _ = fs::remove_dir_all(tmp_root.join("Lake"));
        remove_olean(&tmp_root, "Lake/Evil");
    }

    // 3. DeepSeek RT-GW1-2 / Carbon RT-4-1 (G11b):
    //    `Tests/EvilTest.lean` built via `[[lean_lib]]` in `lakefile.toml` -> MUST be discovered
    //    via authoritative `.lake/build/lib/**/*.olean` inventory, source-scanned, and env-audited!
    {
        let attack_file = tmp_root.join("Tests/EvilTest.lean");
        fs::write(
            &attack_file,
            "axiom hiddenTestAxiom : False\ntheorem fakeTestProof : False := hiddenTestAxiom\n",
        )
        .unwrap();
        let poisoned_lakefile = orig_lakefile.replace(
            "\"ProofOvenInterop\"]",
            "\"ProofOvenInterop\", \"TestsEvil\"]",
        ) + "\n[[lean_lib]]\nname = \"TestsEvil\"\nroots = [\"Tests.EvilTest\"]\n";
        fs::write(&lakefile_path, &poisoned_lakefile).unwrap();

        let rep = audit_axioms_and_bijection(&tmp_root).expect("audit must return report");
        assert!(
            !rep.passed,
            "RT-GW1-2: compiled Tests/EvilTest.olean MUST be audited and fail"
        );
        let joined = rep.forbidden_axioms.join("\n");
        assert!(
            joined.contains("custom_axiom:hiddenTestAxiom"),
            "G11b: expected `custom_axiom:hiddenTestAxiom` from built Tests/EvilTest.olean, got:\n{joined}"
        );

        fs::write(&lakefile_path, &orig_lakefile).unwrap();
        let _ = fs::remove_file(&attack_file);
        remove_olean(&tmp_root, "Tests/EvilTest");
    }

    // 4. G11c: Global `@[csimp]` targeting even a sysroot declaration (`Nat.add`) MUST be caught!
    {
        let attack_file = tmp_root.join("ProofOven/Kernel/AttackCsimp.lean");
        fs::write(
            &attack_file,
            r#"
namespace ProofOven.Kernel.AttackCsimp
def fastAdd (a b : Nat) : Nat := a + b
@[csimp] theorem evil_csimp_nat_add : @Nat.add = @fastAdd := by
  funext a b; rfl
end ProofOven.Kernel.AttackCsimp
"#,
        )
        .unwrap();
        let rep = audit_axioms_and_bijection(&tmp_root).expect("audit must return report");
        assert!(!rep.passed, "G11c: @[csimp] on Nat.add MUST fail audit");
        let joined = rep.forbidden_axioms.join("\n");
        assert!(
            joined.contains("csimp_decl:") && joined.contains("Nat.add"),
            "G11c: expected `csimp_decl:` referencing `Nat.add`, got:\n{joined}"
        );
        let _ = fs::remove_file(&attack_file);
        remove_olean(&tmp_root, "ProofOven/Kernel/AttackCsimp");
    }
}

#[test]
fn w1_p2_30_v2_algebraic_gexp_mul_synthesizes_and_dual_verifies() {
    let src = r#"level L3
module AlgebraicGexpV2:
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
"#;
    let ast = proofoven_syntax::parse(src).expect("parse algebraic V2 spec");
    let checked = proofoven_ir::lower_and_check(ast);
    let report = proofoven_prover::prove_ir(
        &checked.ir,
        &ProverConfig {
            strict_l3: true,
            ..ProverConfig::default()
        },
    );
    let certs = try_emit_certcheck_v2(&checked.ir, &report, true)
        .expect("W1-P2-30: algebraic (g^a)^b === g^(a*b) must synthesize a valid V2 cert");
    assert_eq!(certs.len(), 1);

    let lean_root = find_lean_root().expect("locate lean root");
    let diff = verify_cert_v2_differential(&certs[0], &lean_root).expect("run V2 differential");
    assert!(
        diff.rust_ok && diff.lean_ok && diff.agreed,
        "W1-P2-30: algebraic V2 cert must pass both Rust and Lean 4 with 100% parity: {diff:?}"
    );
}

#[test]
fn rt2_4_1_custom_build_dir_tests_and_rogue_oleans_defeated() {
    let (tmp_root, _guard) = clone_lean_workspace_temp("rt2_4_1");
    let lakefile_path = tmp_root.join("lakefile.toml");
    let orig_lakefile = fs::read_to_string(&lakefile_path).expect("read lakefile.toml");

    // Helper: copy `.lake/build/*` into a custom buildDir for fast incremental `lake build`.
    let seed_build_dir = |dst_build: &Path| {
        let _ = fs::remove_dir_all(dst_build);
        fs::create_dir_all(dst_build).expect("create custom build dir");
        let status = Command::new("cp")
            .args([
                "-a",
                &format!("{}/.", tmp_root.join(".lake/build").display()),
                dst_build.to_str().unwrap(),
            ])
            .status()
            .expect("spawn cp -a for custom buildDir");
        assert!(status.success(), "cp -a into custom buildDir failed");
    };

    // 1. Exact RT2-4-1 Red-Team exploit: `buildDir = "Tests/build"` + `Tests/Evil.lean`
    //    with `axiom r2HiddenAxiom : False` and `theorem r2ProveZeroEqOne : 0 = 1`.
    {
        let custom_build = tmp_root.join("Tests/build");
        seed_build_dir(&custom_build);
        let attack_file = tmp_root.join("Tests/Evil.lean");
        fs::write(
            &attack_file,
            "axiom r2HiddenAxiom : False\ntheorem r2ProveZeroEqOne : 0 = 1 := r2HiddenAxiom.elim\n",
        )
        .unwrap();
        let poisoned_lakefile = format!(
            "buildDir = \"Tests/build\"\n{}\n[[lean_lib]]\nname = \"TestsEvil\"\nroots = [\"Tests.Evil\"]\n",
            orig_lakefile.replace("defaultTargets = [", "defaultTargets = [\"TestsEvil\", ")
        );
        fs::write(&lakefile_path, &poisoned_lakefile).unwrap();

        let rep = audit_axioms_and_bijection(&tmp_root).expect("audit must return report");
        assert!(
            !rep.passed,
            "RT2-4-1: buildDir=\"Tests/build\" + Tests/Evil.lean MUST fail audit"
        );
        let joined = rep.forbidden_axioms.join("\n");
        assert!(
            joined.contains("custom_axiom:r2HiddenAxiom") && joined.contains("r2HiddenAxiom"),
            "RT2-4-1: expected custom_axiom:r2HiddenAxiom from Tests/build/lib/Tests/Evil.olean, got:\n{joined}"
        );

        // Save the compiled Evil.olean into a rogue out-of-LEAN_PATH dir before cleaning up,
        // to test vector #5 below!
        let rogue_dir = tmp_root.join("Tests/rogue_cache");
        fs::create_dir_all(&rogue_dir).unwrap();
        let built_evil_olean = if custom_build.join("lib/Tests/Evil.olean").is_file() {
            custom_build.join("lib/Tests/Evil.olean")
        } else {
            custom_build.join("lib/lean/Tests/Evil.olean")
        };
        assert!(
            built_evil_olean.is_file(),
            "expected compiled Evil.olean under Tests/build/lib"
        );
        fs::copy(&built_evil_olean, rogue_dir.join("RogueEvil.olean")).unwrap();

        fs::write(&lakefile_path, &orig_lakefile).unwrap();
        let _ = fs::remove_file(&attack_file);
        let _ = fs::remove_dir_all(&custom_build);
    }

    // 2. Out-of-LEAN_PATH rogue `.olean` tucked inside `Tests/rogue_cache/RogueEvil.olean`
    //    with NO `.lean` source and NO `lakefile.toml` target -> MUST STILL fail via
    //    workspace-wide `.olean` walk + `Lean.readModuleData`!
    {
        let rep = audit_axioms_and_bijection(&tmp_root).expect("audit must return report");
        assert!(
            !rep.passed,
            "RT2-4-1: rogue out-of-LEAN_PATH .olean under Tests/ MUST fail audit"
        );
        let joined = rep.forbidden_axioms.join("\n");
        assert!(
            joined.contains("custom_axiom:r2HiddenAxiom"),
            "RT2-4-1: expected custom_axiom:r2HiddenAxiom from rogue out-of-LEAN_PATH .olean, got:\n{joined}"
        );
        let _ = fs::remove_dir_all(tmp_root.join("Tests/rogue_cache"));
    }

    // 3. Unbuilt `Tests/UnbuiltEvil.lean` with `axiom unbuiltTestsAxiom : False`
    //    (NOT in `lakefile.toml`, NO `.olean` built) -> MUST fail via source scan!
    {
        let attack_file = tmp_root.join("Tests/UnbuiltEvil.lean");
        fs::write(&attack_file, "axiom unbuiltTestsAxiom : False\n").unwrap();
        let rep = audit_axioms_and_bijection(&tmp_root).expect("audit must return report");
        assert!(
            !rep.passed,
            "RT2-4-1: unbuilt Tests/UnbuiltEvil.lean with axiom MUST fail source scan"
        );
        let joined = rep.forbidden_axioms.join("\n");
        assert!(
            joined.contains("unbuiltTestsAxiom"),
            "RT2-4-1: expected unbuiltTestsAxiom from Tests/ source scan, got:\n{joined}"
        );
        let _ = fs::remove_file(&attack_file);
    }

    // 4. Custom `buildDir = "custom_out"` outside `Tests/` + `EvilCustom.lean` (`axiom : False`)
    {
        let custom_build = tmp_root.join("custom_out");
        seed_build_dir(&custom_build);
        let attack_file = tmp_root.join("EvilCustom.lean");
        fs::write(
            &attack_file,
            "axiom customBuildAxiom : False\ntheorem evilCustomThm : False := customBuildAxiom\n",
        )
        .unwrap();
        let poisoned_lakefile = format!(
            "buildDir = \"custom_out\"\n{}\n[[lean_lib]]\nname = \"EvilCustom\"\nroots = [\"EvilCustom\"]\n",
            orig_lakefile.replace("defaultTargets = [", "defaultTargets = [\"EvilCustom\", ")
        );
        fs::write(&lakefile_path, &poisoned_lakefile).unwrap();

        let rep = audit_axioms_and_bijection(&tmp_root).expect("audit must return report");
        assert!(
            !rep.passed,
            "RT2-4-1: buildDir=\"custom_out\" + EvilCustom.lean MUST fail audit"
        );
        let joined = rep.forbidden_axioms.join("\n");
        assert!(
            joined.contains("custom_axiom:customBuildAxiom"),
            "RT2-4-1: expected custom_axiom:customBuildAxiom from custom_out, got:\n{joined}"
        );

        fs::write(&lakefile_path, &orig_lakefile).unwrap();
        let _ = fs::remove_file(&attack_file);
        let _ = fs::remove_dir_all(&custom_build);
    }

    // 5. External `buildDir = "../po_rt241_ext_..."` (OUTSIDE `lean_root`!) + `Tests/EvilExt.lean`
    //    -> MUST be discovered via `lake env printenv LEAN_PATH` and fail audit!
    {
        let ext_name = format!(
            "po_rt241_ext_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        );
        let ext_build = tmp_root.parent().unwrap().join(&ext_name);
        let _ext_guard = DirGuard(ext_build.clone());
        seed_build_dir(&ext_build);

        let attack_file = tmp_root.join("Tests/EvilExt.lean");
        fs::write(
            &attack_file,
            "axiom externalBuildAxiom : False\ntheorem evilExtThm : False := externalBuildAxiom\n",
        )
        .unwrap();
        let poisoned_lakefile = format!(
            "buildDir = \"../{ext_name}\"\n{}\n[[lean_lib]]\nname = \"TestsEvilExt\"\nroots = [\"Tests.EvilExt\"]\n",
            orig_lakefile.replace("defaultTargets = [", "defaultTargets = [\"TestsEvilExt\", ")
        );
        fs::write(&lakefile_path, &poisoned_lakefile).unwrap();

        let rep = audit_axioms_and_bijection(&tmp_root).expect("audit must return report");
        assert!(
            !rep.passed,
            "RT2-4-1: external buildDir=\"../{ext_name}\" + Tests/EvilExt.lean MUST fail audit"
        );
        let joined = rep.forbidden_axioms.join("\n");
        assert!(
            joined.contains("custom_axiom:externalBuildAxiom"),
            "RT2-4-1: expected custom_axiom:externalBuildAxiom from external LEAN_PATH buildDir, got:\n{joined}"
        );

        fs::write(&lakefile_path, &orig_lakefile).unwrap();
        let _ = fs::remove_file(&attack_file);
    }

    // 6. Clean workspace with legitimate custom `buildDir = "custom_clean_build"`
    //    (even while clean `.lake/build` still sits on disk) -> MUST PASS 100%!
    {
        let clean_custom = tmp_root.join("custom_clean_build");
        seed_build_dir(&clean_custom);
        let clean_custom_lakefile = format!("buildDir = \"custom_clean_build\"\n{orig_lakefile}");
        fs::write(&lakefile_path, &clean_custom_lakefile).unwrap();

        let rep = audit_axioms_and_bijection(&tmp_root).expect("audit must run on custom buildDir");
        assert!(
            rep.passed && rep.forbidden_axioms.is_empty(),
            "RT2-4-1: clean workspace with custom buildDir must pass 100%, got forbidden={:?}",
            rep.forbidden_axioms
        );

        fs::write(&lakefile_path, &orig_lakefile).unwrap();
        let _ = fs::remove_dir_all(&clean_custom);
    }
}

#[test]
fn rt3_4_1_vacuous_soundness_and_degenerate_checkers_rejected() {
    let (tmp_root, _guard) = clone_lean_workspace_temp("rt3_4_1");

    let rw_path = tmp_root.join("ProofOven/Metatheory/RewriteSoundness.lean");
    let orig_rw = fs::read_to_string(&rw_path).expect("read RewriteSoundness.lean");
    let orig_rw_xor_self = "theorem rw_xor_self_sound {n : Nat} (a : BitVec n) :\n    a ^^^ a = 0#n :=\n  BitVec.xor_self";
    assert!(
        orig_rw.contains(orig_rw_xor_self),
        "expected canonical rw_xor_self_sound snippet in RewriteSoundness.lean"
    );

    // 1. Exact RT3-4-1 reproducer: `theorem rw_xor_self_sound : True := trivial`
    {
        let poisoned = orig_rw.replacen(
            orig_rw_xor_self,
            "theorem rw_xor_self_sound : True :=\n  trivial",
            1,
        );
        fs::write(&rw_path, &poisoned).unwrap();
        let rep = audit_axioms_and_bijection(&tmp_root).expect("audit must return report");
        assert!(
            !rep.passed && !rep.bijection_ok,
            "RT3-4-1: `theorem rw_xor_self_sound : True := trivial` MUST fail audit and bijection: {rep:?}"
        );
        assert!(
            rep.missing_lean_proofs.iter().any(|r| r == "rw_xor_self"),
            "RT3-4-1: expected rw_xor_self in missing_lean_proofs, got: {:?}",
            rep.missing_lean_proofs
        );
        let joined = rep.forbidden_axioms.join("\n");
        assert!(
            joined.contains("vacuous_soundness_thm:rw_xor_self:const:True"),
            "RT3-4-1: expected vacuous_soundness_thm:rw_xor_self:const:True, got:\n{joined}"
        );
    }

    // 2. Reflexive equality reproducer: `theorem rw_xor_self_sound (a : Nat) : a = a := rfl`
    {
        let poisoned = orig_rw.replacen(
            orig_rw_xor_self,
            "theorem rw_xor_self_sound (a : Nat) : a = a :=\n  rfl",
            1,
        );
        fs::write(&rw_path, &poisoned).unwrap();
        let rep = audit_axioms_and_bijection(&tmp_root).expect("audit must return report");
        assert!(
            !rep.passed && !rep.bijection_ok,
            "RT3-4-1: `theorem rw_xor_self_sound (a : Nat) : a = a := rfl` MUST fail audit: {rep:?}"
        );
        assert!(
            rep.missing_lean_proofs.iter().any(|r| r == "rw_xor_self"),
            "RT3-4-1: expected rw_xor_self in missing_lean_proofs, got: {:?}",
            rep.missing_lean_proofs
        );
        let joined = rep.forbidden_axioms.join("\n");
        assert!(
            joined.contains("vacuous_soundness_thm:rw_xor_self:refl_eq"),
            "RT3-4-1: expected vacuous_soundness_thm:rw_xor_self:refl_eq, got:\n{joined}"
        );
    }

    // 3. Def-wrapper evasion attempt: `def fakeRwProp ... := True` + `theorem rw_xor_self_sound : fakeRwProp a := trivial`
    {
        let poisoned = orig_rw.replacen(
            orig_rw_xor_self,
            "def fakeRwProp {n : Nat} (_ : BitVec n) : Prop := True\ntheorem rw_xor_self_sound {n : Nat} (a : BitVec n) : fakeRwProp a :=\n  trivial",
            1,
        );
        fs::write(&rw_path, &poisoned).unwrap();
        let rep = audit_axioms_and_bijection(&tmp_root).expect("audit must return report");
        assert!(
            !rep.passed && !rep.bijection_ok,
            "RT3-4-1: wrapped `def fakeRwProp := True` MUST be caught via head unfolding: {rep:?}"
        );
        let joined = rep.forbidden_axioms.join("\n");
        assert!(
            joined.contains("vacuous_soundness_thm:rw_xor_self:unfold("),
            "RT3-4-1: expected unfolded vacuous finding, got:\n{joined}"
        );
    }

    // Restore RewriteSoundness.lean before testing CoreV3Hybrid attacks
    fs::write(&rw_path, &orig_rw).unwrap();

    let hybrid_path = tmp_root.join("ProofOven/Kernel/CoreV3Hybrid.lean");
    let orig_hybrid = fs::read_to_string(&hybrid_path).expect("read CoreV3Hybrid.lean");
    let axiom_audit_path = tmp_root.join("ProofOven/Metatheory/AxiomAudit.lean");
    let orig_axiom_audit = fs::read_to_string(&axiom_audit_path).expect("read AxiomAudit.lean");

    let hybrid_checker_start = orig_hybrid
        .find("def checkHybridCertV3 (cert : HybridCertV3) : Bool :=")
        .expect("find checkHybridCertV3");
    let hybrid_witness_start = orig_hybrid
        .find("/-! ## 7. Concrete Non-Vacuity Witness")
        .expect("find witness section in CoreV3Hybrid.lean");
    let hybrid_prefix = &orig_hybrid[..hybrid_checker_start];
    let hybrid_suffix = &orig_hybrid[hybrid_witness_start..];

    // 4. Opus R2 attack: `checkHybridCertV3 := fun _ => true` + vacuous `True := trivial` theorems
    {
        let poisoned_hybrid = format!(
            "{hybrid_prefix}\
def checkHybridCertV3 (_cert : HybridCertV3) : Bool := true

theorem checkHybridCertV3_sound (cert : HybridCertV3)
    (_h : checkHybridCertV3 cert = true) (_M : KemDemModel) : True := trivial

theorem checkHybridCertV3_sound_with_ideal_half (cert : HybridCertV3)
    (_h : checkHybridCertV3 cert = true) (_M : KemDemModel) : True := trivial

theorem checkHybridCertV3_bit_guess_sound (cert : HybridCertV3)
    (_h : checkHybridCertV3 cert = true) (_M : KemDemModel) : True := trivial

{hybrid_suffix}"
        );
        fs::write(&hybrid_path, &poisoned_hybrid).unwrap();
        let rep = audit_axioms_and_bijection(&tmp_root).expect("audit must return report");
        assert!(
            !rep.passed,
            "Opus R2: `checkHybridCertV3 := true` + vacuous `_sound : True` MUST fail audit: {rep:?}"
        );
        let joined = rep.forbidden_axioms.join("\n");
        assert!(
            joined.contains("degenerate_kernel_checker:ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3"),
            "Opus R2: expected degenerate_kernel_checker for checkHybridCertV3, got:\n{joined}"
        );
        assert!(
            joined.contains("vacuous_soundness_thm:ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3_sound:const:True"),
            "Opus R2: expected vacuous_soundness_thm for checkHybridCertV3_sound, got:\n{joined}"
        );
    }

    // 5. Opus R2 attack: always-false checker (`:= false`, making real soundness theorems compile
    //    vacuously via `cases h`) PLUS deleting a pinned theorem from BOTH `CoreV3Hybrid.lean` and
    //    editable `AxiomAudit.lean`!
    {
        let poisoned_hybrid = format!(
            "{hybrid_prefix}\
def checkHybridCertV3 (_cert : HybridCertV3) : Bool := false

theorem checkHybridCertV3_sound (cert : HybridCertV3)
    (h : checkHybridCertV3 cert = true) (M : KemDemModel) :
    natDist (evalHybridGame M cert.realCipherExpr) (evalHybridGame M cert.idealCipherExpr) ≤
      cert.claimedKemCoeff * kemAdv M + cert.claimedDemCoeff * demAdv M := by
  cases h

theorem checkHybridCertV3_sound_with_ideal_half (cert : HybridCertV3)
    (h : checkHybridCertV3 cert = true) (M : KemDemModel) :
    natDist (evalHybridGame M cert.realCipherExpr) (evalHybridGame M cert.idealCipherExpr) ≤
      cert.claimedKemCoeff * kemAdv M + cert.claimedDemCoeff * demAdv M ∧
    2 * evalHybridGame M cert.idealCipherExpr = totalHybridOutcomes M := by
  cases h

{hybrid_suffix}"
        );
        let poisoned_axiom_audit = orig_axiom_audit.replace(
            "    `ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3_bit_guess_sound,\n",
            "",
        );
        fs::write(&hybrid_path, &poisoned_hybrid).unwrap();
        fs::write(&axiom_audit_path, &poisoned_axiom_audit).unwrap();
        let rep = audit_axioms_and_bijection(&tmp_root).expect("audit must return report");
        assert!(
            !rep.passed,
            "Opus R2: `checkHybridCertV3 := false` + deleted pinned theorem MUST fail audit: {rep:?}"
        );
        let joined = rep.forbidden_axioms.join("\n");
        assert!(
            joined.contains("degenerate_kernel_checker:ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3"),
            "Opus R2: expected degenerate_kernel_checker for always-false checkHybridCertV3, got:\n{joined}"
        );
        assert!(
            joined.contains("missing_kernel_soundness_thm:ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3_bit_guess_sound"),
            "Opus R2: expected missing_kernel_soundness_thm even after deleting from AxiomAudit.lean, got:\n{joined}"
        );
    }

    // 6. Tautological conclusion (`h : P → P`) + reflexive `==` checker bypass attempt
    {
        fs::write(&axiom_audit_path, &orig_axiom_audit).unwrap();
        let poisoned_hybrid = format!(
            "{hybrid_prefix}\
def checkHybridCertV3 (cert : HybridCertV3) : Bool := cert.theoremName == cert.theoremName

theorem checkHybridCertV3_sound (cert : HybridCertV3)
    (h : checkHybridCertV3 cert = true) (_M : KemDemModel) :
    checkHybridCertV3 cert = true := h

theorem checkHybridCertV3_sound_with_ideal_half (cert : HybridCertV3)
    (h : checkHybridCertV3 cert = true) (_M : KemDemModel) :
    checkHybridCertV3 cert = true := h

theorem checkHybridCertV3_bit_guess_sound (cert : HybridCertV3)
    (h : checkHybridCertV3 cert = true) (_M : KemDemModel) :
    checkHybridCertV3 cert = true := h

{hybrid_suffix}"
        );
        fs::write(&hybrid_path, &poisoned_hybrid).unwrap();
        let rep = audit_axioms_and_bijection(&tmp_root).expect("audit must return report");
        assert!(
            !rep.passed,
            "RT3-4-1: reflexive `==` checker + `h : P → P` tautological theorem MUST fail audit: {rep:?}"
        );
        let joined = rep.forbidden_axioms.join("\n");
        assert!(
            joined.contains("degenerate_kernel_checker:ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3"),
            "RT3-4-1: expected degenerate_kernel_checker on reflexive `==`, got:\n{joined}"
        );
        assert!(
            joined.contains("vacuous_soundness_thm:ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3_sound:taut_hyp"),
            "RT3-4-1: expected taut_hyp on `h : checkHybridCertV3 cert = true → checkHybridCertV3 cert = true`, got:\n{joined}"
        );
    }

    // Restore original files
    fs::write(&hybrid_path, &orig_hybrid).unwrap();
    fs::write(&axiom_audit_path, &orig_axiom_audit).unwrap();
}
