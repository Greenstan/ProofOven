use proofoven_eval::{roast_file, roast_file_ast_only, EvalOptions, Value};
use proofoven_syntax::{parse, SourceFile};
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

static TMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let id = TMP_COUNTER.fetch_add(1, Ordering::SeqCst);
        let dir = std::env::temp_dir().join(format!(
            "proofoven_w5e_{prefix}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self { path: dir }
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn parse_ok(src: &str) -> SourceFile {
    parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}\nsrc:\n{src}"))
}

fn vm_opts() -> EvalOptions {
    EvalOptions {
        vm_strict: true,
        ..EvalOptions::default()
    }
}

fn assert_vm_ast_eq(label: &str, src: &str) -> Value {
    let ast = parse_ok(src);
    let vm_rep = roast_file(&ast, vm_opts())
        .unwrap_or_else(|e| panic!("[{label}] VM execution failed: {e}"));
    let ast_rep = roast_file_ast_only(&ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("[{label}] AST execution failed: {e}"));
    assert_eq!(
        vm_rep.last_value, ast_rep.last_value,
        "[{label}] VM vs AST mismatch: vm={:?}, ast={:?}",
        vm_rep.last_value, ast_rep.last_value
    );
    vm_rep.last_value
}

fn assert_vm_ast_err_contains(label: &str, src: &str, needle: &str) {
    let ast = parse_ok(src);
    let vm_err = roast_file(&ast, vm_opts())
        .expect_err(&format!("[{label}] expected VM error containing '{needle}'"));
    let ast_err = roast_file_ast_only(&ast, EvalOptions::default())
        .expect_err(&format!("[{label}] expected AST error containing '{needle}'"));
    assert!(
        vm_err.contains(needle),
        "[{label}] VM error '{vm_err}' did not contain '{needle}'"
    );
    assert!(
        ast_err.contains(needle),
        "[{label}] AST error '{ast_err}' did not contain '{needle}'"
    );
}

#[test]
fn w7_j_01_struct_field_assignment_rejects_undeclared_fields() {
    // Exercise VM Op::FieldSetLocal directly under vm_strict: true (using S(1) / S({...})).
    let missing_field_vm = r#"
struct S:
  a: Int

fn f() -> Int:
  s = S(1)
  s.b = 2
  s.a

f()
"#;
    assert_vm_ast_err_contains("struct_missing_field_vm", missing_field_vm, "has no field 'b'");

    // Also test record-literal syntax `S { a: 1 }` (matching corpus case J_neg_pat_field_b).
    let missing_field_lit = r#"
struct S:
  a: Int

fn f() -> Int:
  s = S { a: 1 }
  s.b = 2
  s.a

f()
"#;
    let lit_ast = parse_ok(missing_field_lit);
    let vm_err = roast_file(&lit_ast, EvalOptions::default())
        .expect_err("expected error for S { a: 1 }; s.b = 2");
    let ast_err = roast_file_ast_only(&lit_ast, EvalOptions::default())
        .expect_err("expected AST error for S { a: 1 }; s.b = 2");
    assert!(vm_err.contains("has no field 'b'"), "unexpected err: {vm_err}");
    assert!(ast_err.contains("has no field 'b'"), "unexpected ast err: {ast_err}");

    let spoof_type = r#"
struct S:
  a: Int

fn f() -> Int:
  s = S(1)
  s.__type = "Map"
  s.a

f()
"#;
    assert_vm_ast_err_contains("struct_spoof_type", spoof_type, "has no field '__type'");

    let module_missing_field = r#"
module M:
  struct Header:
    tag: Int
    len: Int

fn f() -> Int:
  h = M.Header(1, 2)
  h.extra = 9
  h.tag

f()
"#;
    assert_vm_ast_err_contains("module_struct_missing", module_missing_field, "has no field 'extra'");

    // Nested compound struct field assignment through list element (AST nested path)
    let nested_missing = r#"
struct S:
  a: Int

fn f() -> Int:
  xs = [S(1)]
  xs[0].b += 2
  xs[0].a

f()
"#;
    let ast = parse_ok(nested_missing);
    let ast_err = roast_file_ast_only(&ast, EvalOptions::default())
        .expect_err("expected nested struct field assignment error");
    assert!(
        ast_err.contains("field 'b' not found") || ast_err.contains("has no field 'b'"),
        "unexpected nested error: {ast_err}"
    );
    let vm_err = roast_file(&ast, EvalOptions::default())
        .expect_err("expected nested struct field assignment error in default mode");
    assert!(
        vm_err.contains("field 'b' not found") || vm_err.contains("has no field 'b'"),
        "unexpected nested vm error: {vm_err}"
    );

    // Declared fields (including one omitted at construction), module struct declared field,
    // and plain untyped maps remain assignable.
    let valid_cases = r#"
struct S:
  a: Int
  b: Int

module M:
  struct Header:
    tag: Int
    len: Int

fn f() -> (Int, Int, Int, Int):
  s = S(1, 2)
  s.a = 10
  s.b = 20
  h = M.Header(3, 4)
  h.tag = 30
  mp = { "x": 1 }
  mp.y = 40
  (s.a, s.b, h.tag, mp.y)

f()
"#;
    let got = assert_vm_ast_eq("struct_valid_and_plain_map", valid_cases);
    assert_eq!(
        got,
        Value::Tuple(vec![
            Value::Int(10),
            Value::Int(20),
            Value::Int(30),
            Value::Int(40),
        ])
    );
}

#[test]
fn w7_j_01_struct_ctor_map_cannot_spoof_metadata() {
    let src = r#"
struct S:
  a: Int

fn f() -> Int:
  s = S({ "a": 1, "__type": "Map" })
  s.b = 2
  s.a

f()
"#;
    assert_vm_ast_err_contains("struct_ctor_spoof", src, "has no field '__type'");
}

#[test]
fn w7_l_01_absolute_allow_io_dirs_with_relative_base_dir_and_sandbox() {
    let tmp = TempDir::new("io_abs");
    let fixtures = tmp.path.join("fixtures");
    let outside = tmp.path.join("outside");
    fs::create_dir_all(&fixtures).unwrap();
    fs::create_dir_all(&outside).unwrap();
    fs::write(fixtures.join("obj.json"), r#"{"name":"oven","bits":256}"#).unwrap();
    fs::write(fixtures.join("vecs.hex"), "# comment\n0xdeadbeef\n").unwrap();
    fs::write(outside.join("secret.json"), r#"{"secret":true}"#).unwrap();

    // Use a relative base_dir against an absolute allow_io_dir, matching what
    // proofoven-cli's apply_eval_overrides produces for relative --manifest paths.
    let cwd = std::env::current_dir().unwrap();
    let rel_base = tmp.path.strip_prefix(&cwd).ok().map(|p| p.display().to_string());
    let abs_fixtures = fs::canonicalize(&fixtures).unwrap().display().to_string();
    let opts = EvalOptions {
        allow_io: true,
        base_dir: rel_base.or_else(|| Some(tmp.path.display().to_string())),
        allow_io_dirs: vec![abs_fixtures],
        vm_strict: true,
        ..EvalOptions::default()
    };

    let ok_ast = parse_ok(
        r#"
fn check() -> (Str, Int):
  obj = io.read_json("fixtures/obj.json")
  vecs = io.read_hex_lines("fixtures/vecs.hex")
  (obj["name"], len(vecs))
check()
"#,
    );
    let vm_rep = roast_file(&ok_ast, opts.clone()).expect("vm io read failed");
    let ast_rep = roast_file_ast_only(&ok_ast, opts.clone()).expect("ast io read failed");
    assert_eq!(
        vm_rep.last_value,
        Value::Tuple(vec![Value::Str("oven".to_string()), Value::Int(1)])
    );
    assert_eq!(vm_rep.last_value, ast_rep.last_value);

    // Traversal outside allow_io_dirs must remain blocked.
    let trav_ast = parse_ok(r#"io.read_json("fixtures/../outside/secret.json")"#);
    let err = roast_file(&trav_ast, opts).expect_err("traversal must be blocked");
    assert!(
        err.contains("sandbox error") && err.contains("allow_io_dirs"),
        "unexpected traversal error: {err}"
    );
}

#[test]
fn w7_l_02_hex_decode_rejects_odd_length() {
    assert_vm_ast_err_contains("odd_hex", r#"fn f(): Hex.decode("abc")
f()"#, "odd-length");
    assert_vm_ast_err_contains("odd_hex_prefix", r#"fn f(): Hex.decode("0xabc")
f()"#, "odd-length");
    assert_vm_ast_err_contains("odd_hex_spaces", r#"fn f(): Hex.decode("a b c")
f()"#, "odd-length");
    assert_vm_ast_err_contains("odd_hex_underscore", r#"fn f(): Hex.decode("a_b_c")
f()"#, "odd-length");

    let valid = r#"
fn f() -> (Bytes, Bytes, Bytes):
  (Hex.decode(""), Hex.decode("0a 0b"), Hex.decode("0xdead_beef"))
f()
"#;
    assert_eq!(
        assert_vm_ast_eq("even_hex_valid", valid),
        Value::Tuple(vec![
            Value::Bytes(vec![]),
            Value::Bytes(vec![0x0a, 0x0b]),
            Value::Bytes(vec![0xde, 0xad, 0xbe, 0xef]),
        ])
    );

    let tmp = TempDir::new("odd_hex_io");
    fs::write(tmp.path.join("bad.hex"), "abc\n").unwrap();
    let opts = EvalOptions {
        allow_io: true,
        base_dir: Some(tmp.path.display().to_string()),
        allow_io_dirs: vec![tmp.path.display().to_string()],
        ..EvalOptions::default()
    };
    let ast = parse_ok(r#"io.read_hex_lines("bad.hex")"#);
    let err = roast_file(&ast, opts).expect_err("odd-length line in read_hex_lines must fail");
    assert!(err.contains("odd-length"), "unexpected error: {err}");
}

#[test]
fn w7_l_03_alpha26_decode_rejects_out_of_range() {
    assert_vm_ast_err_contains(
        "alpha26_neg",
        r#"fn f(): Alpha26.decode([-1])
f()"#,
        "out of range",
    );
    assert_vm_ast_err_contains(
        "alpha26_26",
        r#"fn f(): Alpha26.decode([26])
f()"#,
        "out of range",
    );
    assert_vm_ast_err_contains(
        "alpha26_both",
        r#"fn f(): Alpha26.decode([-1, 26])
f()"#,
        "out of range",
    );

    assert_eq!(
        assert_vm_ast_eq(
            "alpha26_valid",
            r#"fn f() -> Str: Alpha26.decode([0, 12, 25])
f()"#,
        ),
        Value::Str("AMZ".to_string())
    );
}

#[test]
fn w7_l_04_str_enforces_exact_arity() {
    assert_vm_ast_err_contains("str_0", r#"fn f(): str()
f()"#, "expects 1 argument");
    assert_vm_ast_err_contains("str_2", r#"fn f(): str(1, 2)
f()"#, "expects 1 argument");
    assert_vm_ast_err_contains(
        "str_3",
        r#"fn f(): str("a", "b", "c")
f()"#,
        "expects 1 argument",
    );

    assert_eq!(
        assert_vm_ast_eq(
            "str_1_valid",
            r#"fn f() -> (Str, Str): (str(42), str("hello"))
f()"#,
        ),
        Value::Tuple(vec![
            Value::Str("42".to_string()),
            Value::Str("hello".to_string()),
        ])
    );
}

#[test]
fn w7_l_05_list_accepts_ranges_and_reversed_ranges() {
    let src = r#"
fn f() -> (Int[*], Int[*], Int[*], Int[*], Int[*]):
  (
    list(1..4),
    list(reversed(1..4)),
    list(1..=4),
    list(reversed(1..=4)),
    list(reversed(4..1))
  )
f()
"#;
    assert_eq!(
        assert_vm_ast_eq("list_ranges", src),
        Value::Tuple(vec![
            Value::List(vec![Value::Int(1), Value::Int(2), Value::Int(3)]),
            Value::List(vec![Value::Int(3), Value::Int(2), Value::Int(1)]),
            Value::List(vec![
                Value::Int(1),
                Value::Int(2),
                Value::Int(3),
                Value::Int(4),
            ]),
            Value::List(vec![
                Value::Int(4),
                Value::Int(3),
                Value::Int(2),
                Value::Int(1),
            ]),
            Value::List(vec![]),
        ])
    );
}
