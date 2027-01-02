use proofoven_eval::{EvalOptions, Value, roast_file, roast_file_ast_only};
use proofoven_syntax::parse;

fn assert_vm_ast_eq(label: &str, src: &str) -> Value {
    let ast = parse(src).unwrap_or_else(|e| panic!("[{label}] parse failed: {e:?}"));
    let vm = roast_file(&ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("[{label}] VM failed: {e}"));
    let ast_only = roast_file_ast_only(&ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("[{label}] AST failed: {e}"));
    assert_eq!(vm.last_value, ast_only.last_value, "[{label}] value mismatch");
    assert_eq!(vm.prints, ast_only.prints, "[{label}] prints mismatch");
    vm.last_value
}

fn assert_vm_ast_err(label: &str, src: &str) {
    let ast = parse(src).unwrap_or_else(|e| panic!("[{label}] parse failed: {e:?}"));
    let vm = roast_file(&ast, EvalOptions::default());
    let ast_only = roast_file_ast_only(&ast, EvalOptions::default());
    assert!(vm.is_err(), "[{label}] expected VM error, got {vm:?}");
    assert!(ast_only.is_err(), "[{label}] expected AST error, got {ast_only:?}");
}

#[test]
fn w6_17_r5calc01_inclusive_slice_vm_and_ast() {
    let src = r#"
fn check_slices() -> (Int[*], Int[*], Bytes, Str, Int[*], Int[*], Int[*]):
  xs = [10, 20, 30, 40]
  bs = Hex("01020304")
  s = "abcd"
  return (
    xs[1..=2],
    xs[..=2],
    bs[0..=3],
    s[1..=2],
    xs[0..=-1],
    xs[1..=99],
    xs[1..2]
  )

check_slices()
"#;
    let val = assert_vm_ast_eq("w6_17_inclusive_slice", src);
    assert_eq!(
        val,
        Value::Tuple(vec![
            Value::List(vec![Value::Int(20), Value::Int(30)]),
            Value::List(vec![Value::Int(10), Value::Int(20), Value::Int(30)]),
            Value::Bytes(vec![1, 2, 3, 4]),
            Value::Str("bc".to_string()),
            Value::List(vec![]),
            Value::List(vec![Value::Int(20), Value::Int(30), Value::Int(40)]),
            Value::List(vec![Value::Int(20)]),
        ])
    );

    let max_end_src = r#"
fn check_max_end() -> Int[*]:
  xs = [10, 20, 30]
  hi = 170141183460469231731687303715884105727
  return xs[1..=hi]

check_max_end()
"#;
    let max_val = assert_vm_ast_eq("w6_17_i128_max_end", max_end_src);
    assert_eq!(max_val, Value::List(vec![Value::Int(20), Value::Int(30)]));
}

#[test]
fn w6_18_aud_syn01_nested_lvalue_vm_and_ast() {
    let src = r#"
fn mutate() -> (Int[*][*], Int, Int, Int):
  a = [[1, 2], [3, 4]]
  a[1][0] = 9
  a[0][1] = 7
  a[1][1] += 10
  objs = [{ field: 10 }, { field: 20 }]
  objs[1].field = 42
  o = { inner: { x: 5 } }
  o.inner.x = 99
  m = [[0, 0], [0, 0]]
  c = 1
  r = 0
  m[c][r] += 1
  return (a, objs[1].field, o.inner.x, m[1][0])

mutate()
"#;
    let val = assert_vm_ast_eq("w6_18_nested_lvalue", src);
    assert_eq!(
        val,
        Value::Tuple(vec![
            Value::List(vec![
                Value::List(vec![Value::Int(1), Value::Int(7)]),
                Value::List(vec![Value::Int(9), Value::Int(14)]),
            ]),
            Value::Int(42),
            Value::Int(99),
            Value::Int(1),
        ])
    );

    assert_vm_ast_err(
        "w6_18_missing_intermediate_field",
        r#"
fn bad() -> Int:
  o = { a: 1 }
  o.missing.x = 9
  return 0
bad()
"#,
    );
    assert_vm_ast_err(
        "w6_18_oob_intermediate_index",
        r#"
fn bad() -> Int:
  a = [[1, 2]]
  a[5][0] = 9
  return 0
bad()
"#,
    );
    assert_vm_ast_err(
        "w6_18_wrong_intermediate_type",
        r#"
fn bad() -> Int:
  a = [42]
  a[0][1] = 9
  return 0
bad()
"#,
    );
}

#[test]
fn w6_07_r2cmp01_unqual_and_qual_enum_match() {
    let src = r#"
enum Auth:
  Allow
  Deny

enum E:
  A(Int, Int)
  B(Int)

enum Other:
  A(Int, Int)

fn check_unqual(x: Auth) -> Str:
  match x:
    Allow => "ALLOWED"
    Deny => "DENIED"

fn check_qual(x: Auth) -> Str:
  match x:
    Auth.Allow => "ALLOWED"
    Auth.Deny => "DENIED"

fn check_payload(e: E) -> Int:
  match e:
    Other.A(x, y) => -1
    E.A(x, y) => x + y
    E.B(z) => z

module M:
  enum Gate:
    Open
    Closed
  fn status(g: Gate) -> Str:
    match g:
      Open => "OPEN"
      Closed => "CLOSED"

fn check_all() -> (Str, Str, Int, Str):
  return (
    check_unqual(Auth.Deny),
    check_qual(Auth.Deny),
    check_payload(E.A(20, 22)),
    M.status(M.Gate.Closed)
  )

check_all()
"#;
    let val = assert_vm_ast_eq("w6_07_enum_match", src);
    assert_eq!(
        val,
        Value::Tuple(vec![
            Value::Str("DENIED".to_string()),
            Value::Str("DENIED".to_string()),
            Value::Int(42),
            Value::Str("CLOSED".to_string()),
        ])
    );
}
