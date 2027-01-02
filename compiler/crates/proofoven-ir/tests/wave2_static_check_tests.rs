use proofoven_ir::type_canon::{
    canonicalize_type, types_compatible, CanonType, FnSig, ModSpec, TypeAliasTable,
};
use proofoven_ir::{lower_and_check, DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::{Expr, Span, Spanned, TypeArg, TypeExpr};
use std::fs;
use std::path::{Path, PathBuf};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .and_then(Path::parent)
        .expect("workspace root")
        .to_path_buf()
}

fn check_src(src: &str) -> Vec<DiagnosticEnvelope> {
    let ast = proofoven_syntax::parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}\nsrc:\n{src}"));
    lower_and_check(ast).diagnostics
}

fn codes(diags: &[DiagnosticEnvelope]) -> Vec<&str> {
    diags.iter().map(|d| d.code.as_str()).collect()
}

fn collect_oven_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();
    for path in paths {
        if path.is_dir() {
            if path.file_name().and_then(|n| n.to_str()) == Some("audit") {
                continue;
            }
            collect_oven_files(&path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("oven") {
            out.push(path);
        }
    }
}

// ---------------------------------------------------------------------------
// 1. J.7-3 Canonical TypeExpr & Alias Expansion (DCL-25, G12)
// ---------------------------------------------------------------------------

#[test]
fn type_canon_normalizes_zmod_field_byte_bytes_and_aliases() {
    let empty = TypeAliasTable::new();

    // Z_26 == Z(26) -> ZMod(Const(26))
    let z_26 = TypeExpr::Named {
        path: vec!["Z_26".to_string()],
        args: vec![],
    };
    let z_call_26 = TypeExpr::Named {
        path: vec!["Z".to_string()],
        args: vec![TypeArg::Expr(Spanned::new(Expr::Int(26), Span::default()))],
    };
    assert_eq!(
        canonicalize_type(&z_26, &empty),
        CanonType::ZMod(ModSpec::Const(26))
    );
    assert_eq!(
        canonicalize_type(&z_26, &empty),
        canonicalize_type(&z_call_26, &empty)
    );

    // Z_q == Z(q) -> ZMod(Symbolic("q"))
    let z_q = TypeExpr::Named {
        path: vec!["Z_q".to_string()],
        args: vec![],
    };
    let z_call_q = TypeExpr::Named {
        path: vec!["Z".to_string()],
        args: vec![TypeArg::Expr(Spanned::new(
            Expr::Ident("q".to_string()),
            Span::default(),
        ))],
    };
    assert_eq!(
        canonicalize_type(&z_q, &empty),
        CanonType::ZMod(ModSpec::Symbolic("q".to_string()))
    );
    assert_eq!(
        canonicalize_type(&z_q, &empty),
        canonicalize_type(&z_call_q, &empty)
    );

    // F_p == F(p) -> Field(Symbolic("p"))
    let f_p = TypeExpr::Named {
        path: vec!["F_p".to_string()],
        args: vec![],
    };
    let f_call_p = TypeExpr::Named {
        path: vec!["F".to_string()],
        args: vec![TypeArg::Expr(Spanned::new(
            Expr::Ident("p".to_string()),
            Span::default(),
        ))],
    };
    assert_eq!(
        canonicalize_type(&f_p, &empty),
        CanonType::Field(ModSpec::Symbolic("p".to_string()))
    );
    assert_eq!(
        canonicalize_type(&f_p, &empty),
        canonicalize_type(&f_call_p, &empty)
    );

    // DCL-25: recursive alias expansion + cycle safety
    let mut aliases = TypeAliasTable::new();
    aliases.insert(
        "MyByte",
        TypeExpr::Named {
            path: vec!["Byte".to_string()],
            args: vec![],
        },
    );
    aliases.insert(
        "MyByte2",
        TypeExpr::Named {
            path: vec!["MyByte".to_string()],
            args: vec![],
        },
    );
    aliases.insert(
        "CycleA",
        TypeExpr::Named {
            path: vec!["CycleB".to_string()],
            args: vec![],
        },
    );
    aliases.insert(
        "CycleB",
        TypeExpr::Named {
            path: vec!["CycleA".to_string()],
            args: vec![],
        },
    );
    let my_byte2 = TypeExpr::Named {
        path: vec!["MyByte2".to_string()],
        args: vec![],
    };
    assert_eq!(canonicalize_type(&my_byte2, &aliases), CanonType::Byte);

    // Cycle terminates safely without stack overflow
    let cyc = TypeExpr::Named {
        path: vec!["CycleA".to_string()],
        args: vec![],
    };
    assert_eq!(
        canonicalize_type(&cyc, &aliases),
        CanonType::Named("CycleA".to_string())
    );

    // G12 compatibility rules
    assert!(types_compatible(&CanonType::Byte, &CanonType::Bits(Some(8))));
    assert!(types_compatible(&CanonType::Bits(Some(8)), &CanonType::Byte));
    assert!(types_compatible(&CanonType::Byte, &CanonType::Int));
    let byte_arr = CanonType::Array(Box::new(CanonType::Byte), Some(16));
    assert!(types_compatible(&byte_arr, &CanonType::Bytes));
    assert!(types_compatible(&byte_arr, &CanonType::Bits(Some(128))));

    // Strict incompatibilities
    assert!(!types_compatible(&CanonType::Int, &CanonType::Str));
    assert!(!types_compatible(&CanonType::Int, &CanonType::Bool));
    assert!(!types_compatible(&CanonType::Bool, &CanonType::Str));
    assert!(!types_compatible(&CanonType::Bytes, &CanonType::Str));
    assert!(!types_compatible(&CanonType::Bits(Some(8)), &CanonType::Str));
    assert!(!types_compatible(&CanonType::Int, &CanonType::Bytes));

    // FnSig basic sanity
    let sig = FnSig {
        params: vec![
            ("a".to_string(), CanonType::Int, false),
            ("b".to_string(), CanonType::Int, true),
        ],
        ret: CanonType::Int,
    };
    assert_eq!(sig.min_arity(), 1);
    assert_eq!(sig.max_arity(), 2);
}

#[test]
fn type_alias_works_in_oven_source_typechecking() {
    let ok_src = r#"
level L1
type MyByte = Byte
const B: MyByte = 0x42
fn id_byte(x: MyByte) -> Bits(8):
  return x
"#;
    let ok_diags = check_src(ok_src);
    assert!(
        !codes(&ok_diags).contains(&"E_TYPE_MISMATCH"),
        "expected no E_TYPE_MISMATCH for MyByte == Byte == Bits(8), got: {ok_diags:?}"
    );

    let bad_src = r#"
level L1
type MyByte = Byte
const B: MyByte = "not a byte"
"#;
    let bad_diags = check_src(bad_src);
    assert!(
        codes(&bad_diags).contains(&"E_TYPE_MISMATCH"),
        "expected E_TYPE_MISMATCH for MyByte = Str, got: {bad_diags:?}"
    );
}

// ---------------------------------------------------------------------------
// 2. CHK-01 + DCL-28 Bidirectional Typechecking & Call Arity
// ---------------------------------------------------------------------------

#[test]
fn chk01_const_return_assign_op_and_cond_mismatches() {
    let cases = [
        ("fn return mismatch", "level L1\nfn bad(x: Int) -> Int:\n  return \"hi\"\n"),
        ("const int from str", "level L1\nconst C: Int = \"hi\"\n"),
        ("const bits overflow", "level L1\nconst K: Bits(8) = 0x1FF\n"),
        ("const bits from str", "level L1\nconst B: Bits(8) = \"not bits\"\n"),
        ("typed assign bool = int", "level L1\nfn f():\n  y: Bool = 7\n  return y\n"),
        ("typed assign int = str", "level L1\nfn f():\n  x: Int = \"hello\"\n  return x\n"),
        ("arith bool + int", "level L1\nfn f():\n  return 1 + true\n"),
        ("arith int + str", "level L1\nfn f():\n  return 1 + \"a\"\n"),
        ("ordered str < int", "level L1\nfn f():\n  return \"a\" < 3\n"),
        ("ordered bool < int", "level L1\nfn f():\n  return true < 1\n"),
        ("if non-bool int", "level L1\nfn f():\n  if 42:\n    return 1\n  return 0\n"),
        ("while non-bool str", "level L1\nfn f():\n  while \"hi\":\n    break\n"),
        ("logical non-bool", "level L1\nfn f():\n  return 1 and 2\n"),
    ];

    for (label, src) in cases {
        let diags = check_src(src);
        assert!(
            codes(&diags).contains(&"E_TYPE_MISMATCH"),
            "[{label}] expected E_TYPE_MISMATCH, got: {diags:?}"
        );
        let d = diags.iter().find(|d| d.code == "E_TYPE_MISMATCH").unwrap();
        assert_eq!(d.verdict_impact, OvenVerdict::Raw);
    }

    // Valid Bits(8) literal within range must NOT emit E_TYPE_MISMATCH
    let ok_bits = "level L1\nconst K: Bits(8) = bits(0xFF, 8)\nconst Z: Bits(8) = bits(0, 8)\n";
    let ok_diags = check_src(ok_bits);
    assert!(
        !codes(&ok_diags).contains(&"E_TYPE_MISMATCH"),
        "0xFF fits in Bits(8), got: {ok_diags:?}"
    );
}

#[test]
fn chk02_local_fn_arity_mismatch_detected() {
    let too_few = r#"
level L1
fn add2(a: Int, b: Int) -> Int:
  return a + b
fn caller() -> Int:
  return add2(1)
"#;
    let d_few = check_src(too_few);
    assert!(
        codes(&d_few).contains(&"E_TYPE_ARITY_MISMATCH"),
        "expected E_TYPE_ARITY_MISMATCH for too few args, got: {d_few:?}"
    );

    let too_many = r#"
level L1
fn add2(a: Int, b: Int) -> Int:
  return a + b
fn caller() -> Int:
  return add2(1, 2, 3)
"#;
    let d_many = check_src(too_many);
    assert!(
        codes(&d_many).contains(&"E_TYPE_ARITY_MISMATCH"),
        "expected E_TYPE_ARITY_MISMATCH for too many args, got: {d_many:?}"
    );

    let bad_named = r#"
level L1
fn add2(a: Int, b: Int) -> Int:
  return a + b
fn caller() -> Int:
  return add2(a = 1, bogus = 2)
"#;
    let d_named = check_src(bad_named);
    assert!(
        codes(&d_named).contains(&"E_TYPE_ARITY_MISMATCH"),
        "expected E_TYPE_ARITY_MISMATCH for unknown named arg, got: {d_named:?}"
    );

    // Default parameter respected
    let with_default = r#"
level L1
fn inc(a: Int, step: Int = 1) -> Int:
  return a + step
fn caller() -> Int:
  return inc(10)
"#;
    let d_def = check_src(with_default);
    assert!(
        !codes(&d_def).contains(&"E_TYPE_ARITY_MISMATCH"),
        "default arg should be optional, got: {d_def:?}"
    );
}

// ---------------------------------------------------------------------------
// 3. CHK-04 + DCL-16 Import Validation & Name Resolution
// ---------------------------------------------------------------------------

#[test]
fn chk04_import_not_found_on_bad_std_imports() {
    let bad_member = "level L1\nimport std.math.{does_not_exist}\n";
    let d1 = check_src(bad_member);
    assert!(
        codes(&d1).contains(&"E_IMPORT_NOT_FOUND"),
        "expected E_IMPORT_NOT_FOUND for std.math.does_not_exist, got: {d1:?}"
    );

    let bad_ns = "level L1\nimport std.bogus.Foo\n";
    let d2 = check_src(bad_ns);
    assert!(
        codes(&d2).contains(&"E_IMPORT_NOT_FOUND"),
        "expected E_IMPORT_NOT_FOUND for std.bogus.Foo, got: {d2:?}"
    );

    let valid_imports = r#"
level L1
import std.math.{crt, mod_pow, is_prime}
import std.crypto.AES_GCM
import std.assump.{DDH, MLWE}
import std.io
import std.oracle.ROM
"#;
    let d_ok = check_src(valid_imports);
    assert!(
        !codes(&d_ok).contains(&"E_IMPORT_NOT_FOUND"),
        "valid std imports must not fail, got: {d_ok:?}"
    );
}

#[test]
fn chk04_name_undefined_at_l1_to_l3_and_allowed_at_l0() {
    let src_l1 = r#"
level L1
fn f(x: Int) -> Int:
  return undefined_name + x
"#;
    let d_l1 = check_src(src_l1);
    assert!(
        codes(&d_l1).contains(&"E_NAME_UNDEFINED"),
        "expected E_NAME_UNDEFINED at L1, got: {d_l1:?}"
    );

    let src_const = r#"
level L2
const X = missing_const + 1
"#;
    let d_const = check_src(src_const);
    assert!(
        codes(&d_const).contains(&"E_NAME_UNDEFINED"),
        "expected E_NAME_UNDEFINED in const at L2, got: {d_const:?}"
    );

    let src_test = r#"
level L1
test "typo":
  total = 10
  assert(toatl == 10)
"#;
    let d_test = check_src(src_test);
    let undef = d_test
        .iter()
        .find(|d| d.code == "E_NAME_UNDEFINED")
        .expect("expected E_NAME_UNDEFINED in test");
    assert!(
        undef.message.contains("total"),
        "expected did-you-mean suggestion for 'total', got: {}",
        undef.message
    );

    // At L0 (sketch mode), unresolved identifiers are permitted
    let src_l0 = r#"
level L0
fn sketch_fn(x: Int) -> Int:
  return undefined_helper(x)
"#;
    let d_l0 = check_src(src_l0);
    assert!(
        !codes(&d_l0).contains(&"E_NAME_UNDEFINED"),
        "L0 sketch must allow unresolved identifiers, got: {d_l0:?}"
    );
}

// ---------------------------------------------------------------------------
// 4. DCL-04 Duplicate Declarations & DCL-17 Single `level`
// ---------------------------------------------------------------------------

#[test]
fn dcl04_duplicate_declarations_in_same_scope() {
    let dup_const = "level L1\nconst A = 1\nconst A = 2\n";
    assert!(codes(&check_src(dup_const)).contains(&"E_DUPLICATE_DECL"));

    let dup_fn = "level L1\nfn f():\n  return 1\nfn f():\n  return 2\n";
    assert!(codes(&check_src(dup_fn)).contains(&"E_DUPLICATE_DECL"));

    let dup_field = "level L1\nstruct S:\n  x: Int\n  x: Int\n";
    assert!(codes(&check_src(dup_field)).contains(&"E_DUPLICATE_DECL"));

    let dup_variant = "level L1\nenum E:\n  A\n  A\n";
    assert!(codes(&check_src(dup_variant)).contains(&"E_DUPLICATE_DECL"));

    // Separate sibling modules may declare same-named items without E_DUPLICATE_DECL
    let sibling_mods = r#"
level L1
module M1:
  fn helper() -> Int:
    return 1
module M2:
  fn helper() -> Int:
    return 2
"#;
    let d_sib = check_src(sibling_mods);
    assert!(
        !codes(&d_sib).contains(&"E_DUPLICATE_DECL"),
        "sibling modules have independent scopes, got: {d_sib:?}"
    );
}

#[test]
fn dcl17_duplicate_and_nested_level_directives() {
    let dup_level = "level L1\nlevel L2\nconst X = 1\n";
    let d1 = check_src(dup_level);
    assert!(
        codes(&d1).contains(&"E_LEVEL_DUPLICATE"),
        "expected E_LEVEL_DUPLICATE for duplicate top-level level, got: {d1:?}"
    );

    let nested_level = "level L2\nmodule M:\n  level L3\n  const X = 1\n";
    let d2 = check_src(nested_level);
    assert!(
        codes(&d2).contains(&"E_LEVEL_DUPLICATE"),
        "expected E_LEVEL_DUPLICATE for level nested inside module, got: {d2:?}"
    );
}

// ---------------------------------------------------------------------------
// 5. PRO-05 `realizes` Target Must Be a Declared `functionality` + MF-08
// ---------------------------------------------------------------------------

#[test]
fn pro05_unknown_realizes_target_and_mf08_full_static_errors() {
    let missing_func = r#"
level L2
protocol P realizes F_Missing:
  parties: A, B
  round 1:
    A -> B: 1
"#;
    let d_p = check_src(missing_func);
    let err = d_p
        .iter()
        .find(|d| d.code == "E_ADEQ_UNKNOWN_REALIZES")
        .expect("expected E_ADEQ_UNKNOWN_REALIZES for protocol P realizes F_Missing");
    assert_eq!(err.verdict_impact, OvenVerdict::Underbaked);

    // Spec 15 MF-08 fixture must now emit E_NAME_UNDEFINED, E_TYPE_MISMATCH, AND E_ADEQ_UNKNOWN_REALIZES
    let mf08_path = repo_root()
        .join("specs/15-semantic-core-and-security-notions/fixtures/must_fail/mf08_typos_and_undefined.oven");
    let mf08_src = fs::read_to_string(&mf08_path).expect("read mf08");
    let mf08_diags = check_src(&mf08_src);
    let mf08_codes = codes(&mf08_diags);
    assert!(
        mf08_codes.contains(&"E_NAME_UNDEFINED"),
        "mf08 must emit E_NAME_UNDEFINED, got: {mf08_diags:?}"
    );
    assert!(
        mf08_codes.contains(&"E_TYPE_MISMATCH"),
        "mf08 must emit E_TYPE_MISMATCH, got: {mf08_diags:?}"
    );
    assert!(
        mf08_codes.contains(&"E_ADEQ_UNKNOWN_REALIZES"),
        "mf08 must emit E_ADEQ_UNKNOWN_REALIZES, got: {mf08_diags:?}"
    );
}

// ---------------------------------------------------------------------------
// 6. Full Corpus Zero-False-Positive Sweep
// ---------------------------------------------------------------------------

#[test]
fn wave2_corpus_zero_false_positives() {
    let root = repo_root();
    let mut files = Vec::new();
    collect_oven_files(&root.join("tests"), &mut files);
    collect_oven_files(&root.join("benchmarks"), &mut files);
    collect_oven_files(
        &root.join("compiler/crates/proofoven-eval/stdlib"),
        &mut files,
    );

    assert!(
        files.len() >= 50,
        "expected >= 50 corpus .oven files, found {}",
        files.len()
    );

    const WAVE2_CODES: &[&str] = &[
        "E_TYPE_MISMATCH",
        "E_TYPE_ARITY_MISMATCH",
        "E_NAME_UNDEFINED",
        "E_IMPORT_NOT_FOUND",
        "E_DUPLICATE_DECL",
        "E_LEVEL_DUPLICATE",
        "E_ADEQ_UNKNOWN_REALIZES",
    ];

    let mut hits: Vec<(String, String, String)> = Vec::new();
    for path in &files {
        let rel = path
            .strip_prefix(&root)
            .unwrap_or(path)
            .display()
            .to_string();
        let src = fs::read_to_string(path).unwrap_or_else(|e| panic!("read {rel}: {e}"));
        let Ok(ast) = proofoven_syntax::parse(&src) else {
            continue;
        };
        let res = lower_and_check(ast);
        for d in res.diagnostics {
            if WAVE2_CODES.contains(&d.code.as_str()) {
                hits.push((rel.clone(), d.code, d.message));
            }
        }
    }

    assert!(
        hits.is_empty(),
        "Wave 2 static checks produced {} hit(s) on corpus files:\n{:#?}",
        hits.len(),
        hits
    );
}

// ---------------------------------------------------------------------------
// CHK-07: Bits(n) vs Int literal-only comparisons + strict returns/assignments
// @allow-chk07: this test intentionally contains an ill-typed `b: Bits(8) = 5` fixture
// ---------------------------------------------------------------------------

#[test]
fn chk07_bits_int_typechecking_rule() {
    assert!(!types_compatible(&CanonType::Bits(Some(1)), &CanonType::Int));
    assert!(!types_compatible(&CanonType::Int, &CanonType::Bits(Some(8))));
    assert!(!types_compatible(&CanonType::Bits(Some(8)), &CanonType::Nat));
    assert!(!types_compatible(&CanonType::Bits(Some(8)), &CanonType::ZMod(ModSpec::Const(26))));
    assert!(!types_compatible(&CanonType::Bits(Some(8)), &CanonType::Field(ModSpec::Const(2))));

    let mismatch = |src: &str| -> Vec<String> {
        check_src(src)
            .into_iter()
            .filter(|d| d.code == "E_TYPE_MISMATCH")
            .map(|d| d.message)
            .collect()
    };
    let ok = |src: &str| -> bool { mismatch(src).is_empty() };

    // A `-> Int` function returning Bits is E_TYPE_MISMATCH.
    let errs = mismatch(
        "level L1\nfn coin() -> Int:\n  b <-$ Bits(1)\n  return b\n",
    );
    assert!(
        errs.iter().any(|m| m.contains("expects `Int`, got `Bits(1)`")),
        "expected Int-return mismatch, got: {errs:?}"
    );
    assert!(ok("level L1\nfn coin() -> Bits(1):\n  b <-$ Bits(1)\n  return b\n"));

    // Bits vs Int literal fits -> allowed; too wide -> E_TYPE_MISMATCH; non-literal -> E_TYPE_MISMATCH.
    assert!(ok("level L1\nfn f(b: Bits(1)) -> Bool:\n  return b == 1\n"));
    assert!(ok("level L1\nfn f(b: Bits(8)) -> Bool:\n  return b < 255\n"));
    let too_wide = mismatch("level L1\nfn f(b: Bits(1)) -> Bool:\n  return b == 2\n");
    assert!(
        too_wide.iter().any(|m| m.contains("does not fit") && m.contains("Bits(1)")),
        "expected too-wide literal diagnostic, got: {too_wide:?}"
    );
    // Literals wider than 128 bits are measured by bit length, not truncated to u128.
    assert!(ok(
        "level L1\nfn f(b: Bits(256)) -> Bool:\n  return b == 115792089237316195423570985008687907853269984665640564039457584007913129639935\n"
    ));
    let wide = mismatch(
        "level L1\nfn f(b: Bits(130)) -> Bool:\n  return b == 1361129467683753853853498429727072845824\n",
    );
    assert!(
        wide.iter().any(|m| m.contains("does not fit") && m.contains("Bits(130)")),
        "2^130 must not fit in Bits(130), got: {wide:?}"
    );
    let neg = mismatch("level L1\nfn f(b: Bits(8)) -> Bool:\n  return b == -1\n");
    assert!(
        neg.iter().any(|m| m.contains("negative")),
        "negative literal vs Bits must be rejected as negative, got: {neg:?}"
    );
    let non_lit = mismatch(
        "level L1\nfn f(b: Bits(1), x: Int) -> Bool:\n  return b == x\n",
    );
    assert!(
        non_lit.iter().any(|m| m.contains("int()") && m.contains("bits()")),
        "expected explicit conversion hint, got: {non_lit:?}"
    );
    assert!(ok("level L1\nfn f(b: Bits(1), x: Int) -> Bool:\n  return int(b) == x\n"));
    assert!(ok("level L1\nfn f(b: Bits(8)) -> Int:\n  return int(b)\n"));
    assert!(ok("level L1\nfn f(x: Int) -> Bits(8):\n  return bits(x, 8)\n"));
    assert!(ok("level L1\nfn f(x: Int) -> Bool:\n  return bits(x, 8) == 1\n"));

    // Strict assignment/return in both directions without explicit conversion.
    let errs = mismatch("level L1\nfn f() -> Bits(8):\n  return 5\n");
    assert!(!errs.is_empty(), "expected strict return mismatch for Int -> Bits(8)");
    let errs = mismatch("level L1\nfn f():\n  b: Bits(8) = 5\n");
    assert!(!errs.is_empty(), "expected strict assignment mismatch for Int -> Bits(8)");
    let errs = mismatch("level L1\nfn f(b: Bits(8)):\n  x: Int = b\n");
    assert!(!errs.is_empty(), "expected strict assignment mismatch for Bits -> Int");

    // Ordering still rejects Bool, and incompatible families are rejected.
    assert!(!mismatch("level L1\nfn f() -> Bool:\n  return true < 1\n").is_empty());
    assert!(!mismatch("level L1\nfn f() -> Bool:\n  return 1 < \"a\"\n").is_empty());
}

#[test]
fn multidimensional_array_display_and_indexing() {
    let ty_src = "level L1\nfn f(rks: Byte[11][4][4]) -> Byte[4][4]:\n  return rks[0]\n";
    let diags = check_src(ty_src);
    assert!(
        diags.iter().all(|d| d.code != "E_TYPE_MISMATCH"),
        "rks[0] on Byte[11][4][4] must have type Byte[4][4], got: {diags:?}"
    );
    let ast = proofoven_syntax::parse(ty_src).expect("parse");
    let proofoven_syntax::TopDecl::Fn { params, .. } = &ast.items[1].node else {
        panic!("expected fn");
    };
    let canon = canonicalize_type(
        params[0].ty.as_ref().expect("param ty"),
        &TypeAliasTable::default(),
    );
    assert_eq!(canon.to_string(), "Byte[11][4][4]");

    let bad_src = "level L1\nfn f(rks: Byte[11][4][4]) -> Byte[11][4]:\n  return rks[0]\n";
    let bad_diags = check_src(bad_src);
    assert!(
        bad_diags.iter().any(|d| d.code == "E_TYPE_MISMATCH"),
        "rks[0] must NOT match Byte[11][4], got: {bad_diags:?}"
    );
}
