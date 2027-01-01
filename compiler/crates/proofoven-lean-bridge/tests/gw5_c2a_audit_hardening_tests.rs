//! Spec 17 Wave C2A-4 regression tests for `proofoven-lean-bridge::audit`:
//! - Lean 4 raw string literals (`r#"..."#`, `r##"..."##`, etc.) never cause false positives
//!   for forbidden keywords inside raw strings.
//! - Forbidden keywords (`unsafe`, `axiom`, etc.) immediately after raw strings or after raw
//!   strings containing nested quotes/hashes are always caught.
//! - Unclosed raw strings terminate cleanly without panicking or looping infinitely.

use proofoven_lean_bridge::audit::{
    audit_axioms_and_bijection, contains_sorry_token, extract_declared_axioms,
    extract_forbidden_source_keywords, strip_comments_and_strings,
};
use proofoven_lean_bridge::certcheck_v3_bridge::find_lean_root;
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
        "po_gw5_c2a_audit_{tag}_{}_{}",
        std::process::id(),
        n
    ));
    let _ = fs::remove_dir_all(&dst);
    fs::create_dir_all(&dst).expect("create temp lean dir");

    let status = Command::new("cp")
        .args([
            "-a",
            &format!("{}/.", src_root.display()),
            dst.to_str().unwrap(),
        ])
        .status()
        .expect("spawn cp -a");
    assert!(status.success(), "cp -a lean workspace failed");

    (dst.clone(), DirGuard(dst))
}

fn write_rogue_olean(lean_root: &Path, out_path: &Path, lean_script: &str) {
    use std::io::Write;
    use std::process::Stdio;

    if let Some(parent) = out_path.parent() {
        fs::create_dir_all(parent).expect("create rogue olean dir");
    }
    let rendered = lean_script.replace("__OUT_PATH__", &out_path.to_string_lossy());
    let lake_bin = proofoven_lean_bridge::runner::find_lake().expect("locate lake binary");
    let mut cmd = Command::new(&lake_bin);
    cmd.args(["env", "lean", "--stdin"])
        .current_dir(lean_root)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if let Some(dir) = lake_bin.parent() {
        let mut paths = vec![dir.to_path_buf()];
        if let Some(cur) = std::env::var_os("PATH") {
            paths.extend(std::env::split_paths(&cur));
        }
        if let Ok(joined) = std::env::join_paths(paths) {
            cmd.env("PATH", joined);
        }
    }
    let mut child = cmd.spawn().expect("spawn lake env lean to build rogue olean");
    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(rendered.as_bytes())
            .expect("write rogue olean script to stdin");
    }
    let output = child
        .wait_with_output()
        .expect("wait for lake env lean rogue olean builder");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "failed to build rogue olean {}:\nstdout:\n{stdout}\nstderr:\n{stderr}",
        out_path.display()
    );
    assert!(
        out_path.is_file(),
        "rogue olean was not created: {}",
        out_path.display()
    );
}

#[test]
fn c2a_raw_strings_do_not_flag_inner_forbidden_keywords() {
    let single_hash = "def msg := r#\"unsafe def x := 1\"#\n";
    assert!(
        extract_forbidden_source_keywords(single_hash).is_empty(),
        "forbidden keyword inside r#\"...\"# must not be flagged: {:?}",
        extract_forbidden_source_keywords(single_hash)
    );
    assert!(
        extract_declared_axioms(single_hash).is_empty(),
        "axiom keyword inside r#\"...\"# must not be flagged"
    );

    let double_hash = "def msg := r##\"axiom bad : False\"##\n";
    assert!(
        extract_forbidden_source_keywords(double_hash).is_empty(),
        "forbidden keyword inside r##\"...\"## must not be flagged"
    );
    assert!(
        extract_declared_axioms(double_hash).is_empty(),
        "axiom inside r##\"...\"## must not be flagged: {:?}",
        extract_declared_axioms(double_hash)
    );
    assert!(
        !contains_sorry_token("def msg := r##\"sorry admit\"##\n"),
        "sorry/admit inside r##\"...\"## must not be flagged"
    );
}

#[test]
fn c2a_forbidden_keyword_immediately_after_raw_string_is_caught() {
    let src = "let s := r#\"hello\"#; unsafe def y := 1\n";
    let hits = extract_forbidden_source_keywords(src);
    assert_eq!(
        hits,
        vec!["forbidden_kw:unsafe".to_string()],
        "expected unsafe after raw string to be caught, got: {hits:?}"
    );

    let no_space = "def s := r#\"hello\"#unsafe\n";
    assert_eq!(
        extract_forbidden_source_keywords(no_space),
        vec!["forbidden_kw:unsafe".to_string()],
        "expected unsafe immediately abutting closing \"# to be caught"
    );

    let after_interp = "def s := s!\"{r#\"hello\"#}\"; partial def loop := loop\n";
    assert_eq!(
        extract_forbidden_source_keywords(after_interp),
        vec!["forbidden_kw:partial".to_string()],
        "expected partial after interpolated raw string to be caught"
    );
}

#[test]
fn c2a_nested_quotes_and_hashes_inside_raw_string_cannot_hide_trailing_axiom() {
    let src = "def s := r##\"foo \"# bar\"## axiom evil : False\n";
    let stripped = strip_comments_and_strings(src);
    assert!(
        stripped.contains("axiom evil"),
        "expected trailing `axiom evil` to survive stripping, got: {stripped:?}"
    );
    let axioms = extract_declared_axioms(src);
    assert_eq!(
        axioms,
        vec!["evil".to_string()],
        "expected `evil` axiom after nested \"# in r##\"...\"##, got: {axioms:?}"
    );

    let kw_src = "def s := r##\"foo \"# \"bar\"## unsafe def z := 0\n";
    assert_eq!(
        extract_forbidden_source_keywords(kw_src),
        vec!["forbidden_kw:unsafe".to_string()],
        "expected `unsafe` after nested quotes/hashes in r##\"...\"## to be caught"
    );
}

#[test]
fn c2a_unclosed_raw_string_terminates_cleanly_without_panic() {
    let src = "let s := r#\"oops";
    let stripped = strip_comments_and_strings(src);
    assert!(
        !stripped.contains("oops"),
        "unclosed raw string body should be consumed cleanly, got: {stripped:?}"
    );
    assert!(extract_forbidden_source_keywords(src).is_empty());
    assert!(extract_declared_axioms(src).is_empty());

    let interp_unclosed = "let s := s!\"{r#\"oops";
    let _ = strip_comments_and_strings(interp_unclosed);
    assert!(extract_forbidden_source_keywords(interp_unclosed).is_empty());
    assert!(extract_declared_axioms(interp_unclosed).is_empty());
}

#[test]
fn d4_m5_extract_declared_axioms_handles_delimiters_and_guillemets() {
    let cases = [
        ("semicolon_no_space", "def x := 0;axiom evil : False\n"),
        ("paren_wrapped", "(axiom evil : False)\n"),
        ("guillemet_abutted", "axiom«evil» : False\n"),
        ("guillemet_spaced", "axiom «evil» : False\n"),
        ("brace_delimited", "{axiom evil : False}\n"),
        ("bracket_delimited", "[axiom evil : False]\n"),
        ("comma_delimited", "def a := 1,axiom evil : False\n"),
        ("colon_tight", "axiom evil:False\n"),
    ];
    for (tag, src) in cases {
        let axioms = extract_declared_axioms(src);
        assert_eq!(
            axioms,
            vec!["evil".to_string()],
            "[{tag}] expected extract_declared_axioms to catch `evil`, got: {axioms:?}"
        );
    }

    assert!(
        extract_declared_axioms("def «axiom» : Nat := 0\n").is_empty(),
        "guillemet-escaped identifier «axiom» must not trigger axiom detection"
    );

    let namespaced = "namespace Foo\naxiom«evil» : False\nend Foo\n";
    assert_eq!(
        extract_declared_axioms(namespaced),
        vec!["Foo.evil".to_string()]
    );
}

#[test]
fn d4_m3_unsound_elambda_self_dep_domain_rejected() {
    let (tmp_root, _guard) = clone_lean_workspace_temp("d4_m3_elambda");
    let rogue_olean = tmp_root.join("Tests/rogue_cache/RogueElambdaM3.olean");

    let build_rogue_script = r#"
import Lean
open Lean

#eval show IO Unit from do
  let fooName := `ProofOven.Kernel.FakeElambdaParent
  let elamName := `ProofOven.Kernel.FakeElambdaParent._elambda_9
  let cstageName := `ProofOven.Kernel.FakeElambdaParent._elambda_9._cstage1
  let fooCi : ConstantInfo := .defnInfo {
    name := fooName
    levelParams := []
    type := mkConst ``Nat
    value := mkNatLit 0
    hints := .abbrev
    safety := .safe
  }
  -- ∀ (α : Type) (f : α → α), α : α appears in f's own domain (not a pure codomain target).
  let elamType : Expr :=
    .forallE `α (.sort (.succ .zero))
      (.forallE `f (.forallE `x (.bvar 0) (.bvar 1) .default) (.bvar 1) .default)
      .default
  let elamCi : ConstantInfo := .axiomInfo {
    name := elamName
    levelParams := []
    type := elamType
    isUnsafe := true
  }
  let cstageCi : ConstantInfo := .defnInfo {
    name := cstageName
    levelParams := []
    type := mkConst ``Nat
    value := mkNatLit 0
    hints := .abbrev
    safety := .unsafe
  }
  let md : ModuleData := {
    imports := #[{ module := `Init }]
    constNames := #[fooName, elamName, cstageName]
    constants := #[fooCi, elamCi, cstageCi]
    extraConstNames := #[]
    entries := #[]
  }
  saveModuleData (System.FilePath.mk "__OUT_PATH__") `RogueElambdaM3 md
"#;
    write_rogue_olean(&tmp_root, &rogue_olean, build_rogue_script);

    let rep = audit_axioms_and_bijection(&tmp_root).expect("audit must return report");
    assert!(
        !rep.passed,
        "D4 MEDIUM #3: unsound `_elambda_9 : ∀ (α : Type) (f : α → α), α` MUST fail audit: {rep:?}"
    );
    let joined = rep.forbidden_axioms.join("\n");
    assert!(
        joined.contains("custom_axiom:ProofOven.Kernel.FakeElambdaParent._elambda_9"),
        "D4 MEDIUM #3: expected custom_axiom:ProofOven.Kernel.FakeElambdaParent._elambda_9, got:\n{joined}"
    );
}

#[test]
fn d4_l11_repr_inst_dead_let_does_not_exempt_partial_def() {
    let (tmp_root, _guard) = clone_lean_workspace_temp("d4_l11_repr");
    let rogue_olean = tmp_root.join("Tests/rogue_cache/RogueReprL11.olean");

    let build_rogue_script = r#"
import Lean
open Lean

#eval show IO Unit from do
  let indName := `ProofOven.Kernel.FakeReprDummy
  let indCi : ConstantInfo := .inductInfo {
    name := indName
    levelParams := []
    type := .sort (.succ .zero)
    numParams := 0
    numIndices := 0
    all := [indName]
    ctors := [indName ++ `mk]
    numNested := 0
    isRec := false
    isUnsafe := false
    isReflexive := false
  }
  let reprParent := addMacroScope `Dummy
    (Name.str
      (Name.str
        (Name.str (Name.num (Name.str (Name.str .anonymous "_private") "Dummy") 0) "ProofOven")
        "Kernel")
      "reprFakeReprDummy")
    1
  let reprType : Expr :=
    .forallE `x (mkConst indName)
      (.forallE `p (mkConst ``Nat) (mkConst ``Std.Format) .default)
      .default
  let inhDefault : Expr :=
    mkApp2 (mkConst ``Inhabited.default [.succ .zero]) reprType (mkConst ``instInhabitedForall)
  let reprParentCi : ConstantInfo := .opaqueInfo {
    name := reprParent
    levelParams := []
    type := reprType
    value := inhDefault
    isUnsafe := false
    all := [reprParent]
  }
  let unsafeRecName := Name.str reprParent "_unsafe_rec"
  let safeNilLam : Expr :=
    .lam `x (mkConst indName)
      (.lam `p (mkConst ``Nat) (mkConst ``Std.Format.nil) .default)
      .default
  let unsafeRecCi : ConstantInfo := .defnInfo {
    name := unsafeRecName
    levelParams := []
    type := reprType
    value := safeNilLam
    hints := .opaque
    safety := .unsafe
  }
  -- Safe Repr instance whose reprPrec returns Std.Format.nil while referencing reprParent in a dead let.
  let deadLetReprPrec : Expr :=
    .lam `x (mkConst indName)
      (.lam `p (mkConst ``Nat)
        (.letE `dead reprType (mkConst reprParent) (mkConst ``Std.Format.nil) false)
        .default)
      .default
  let instName := `ProofOven.Kernel.instReprFakeReprDummy
  let instVal : Expr := mkApp2 (mkConst ``Repr.mk [.zero]) (mkConst indName) deadLetReprPrec
  let instType : Expr := mkApp (mkConst ``Repr [.zero]) (mkConst indName)
  let instCi : ConstantInfo := .defnInfo {
    name := instName
    levelParams := []
    type := instType
    value := instVal
    hints := .abbrev
    safety := .safe
  }
  let md : ModuleData := {
    imports := #[{ module := `Init }]
    constNames := #[indName, reprParent, unsafeRecName, instName]
    constants := #[indCi, reprParentCi, unsafeRecCi, instCi]
    extraConstNames := #[]
    entries := #[]
  }
  saveModuleData (System.FilePath.mk "__OUT_PATH__") `RogueReprL11 md
"#;
    write_rogue_olean(&tmp_root, &rogue_olean, build_rogue_script);

    let rep = audit_axioms_and_bijection(&tmp_root).expect("audit must return report");
    assert!(
        !rep.passed,
        "D4 LOW #11: Repr instance dead-let reference MUST NOT exempt unrelated private partial def: {rep:?}"
    );
    let joined = rep.forbidden_axioms.join("\n");
    assert!(
        joined.contains("partial_def:") && joined.contains("reprFakeReprDummy"),
        "D4 LOW #11: expected partial_def mentioning reprFakeReprDummy, got:\n{joined}"
    );
}

#[test]
fn c4_elambda_uninhabited_domain_rejected() {
    let (tmp_root, _guard) = clone_lean_workspace_temp("c4_elambda_false");
    let rogue_olean = tmp_root.join("Tests/rogue_cache/RogueElambdaFalse.olean");

    let build_rogue_script = r#"
import Lean
open Lean

#eval show IO Unit from do
  let fooName := `ProofOven.Kernel.FakeElambdaFalseParent
  let elamName := `ProofOven.Kernel.FakeElambdaFalseParent._elambda_7
  let cstageName := `ProofOven.Kernel.FakeElambdaFalseParent._elambda_7._cstage1
  let fooCi : ConstantInfo := .defnInfo {
    name := fooName
    levelParams := []
    type := mkConst ``Nat
    value := mkNatLit 0
    hints := .abbrev
    safety := .safe
  }
  -- ∀ (α : Type) (f : False → α), α : uninhabited arrow domain MUST NOT justify returning α.
  let elamType : Expr :=
    .forallE `α (.sort (.succ .zero))
      (.forallE `f (.forallE `h (mkConst ``False) (.bvar 1) .default) (.bvar 1) .default)
      .default
  let elamCi : ConstantInfo := .axiomInfo {
    name := elamName
    levelParams := []
    type := elamType
    isUnsafe := true
  }
  let cstageCi : ConstantInfo := .defnInfo {
    name := cstageName
    levelParams := []
    type := mkConst ``Nat
    value := mkNatLit 0
    hints := .abbrev
    safety := .unsafe
  }
  let md : ModuleData := {
    imports := #[{ module := `Init }]
    constNames := #[fooName, elamName, cstageName]
    constants := #[fooCi, elamCi, cstageCi]
    extraConstNames := #[]
    entries := #[]
  }
  saveModuleData (System.FilePath.mk "__OUT_PATH__") `RogueElambdaFalse md
"#;
    write_rogue_olean(&tmp_root, &rogue_olean, build_rogue_script);

    let rep = audit_axioms_and_bijection(&tmp_root).expect("audit must return report");
    assert!(
        !rep.passed,
        "C4 cleanup: unsound `_elambda_7 : ∀ (α : Type) (f : False → α), α` MUST fail audit: {rep:?}"
    );
    let joined = rep.forbidden_axioms.join("\n");
    assert!(
        joined.contains("custom_axiom:ProofOven.Kernel.FakeElambdaFalseParent._elambda_7"),
        "C4 cleanup: expected custom_axiom:ProofOven.Kernel.FakeElambdaFalseParent._elambda_7, got:\n{joined}"
    );
}
