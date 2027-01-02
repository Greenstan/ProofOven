use proofoven_eval::{roast_file, roast_file_ast_only, run_tests, EvalOptions, Value};
use proofoven_syntax::{
    parse, BinOp, CallArg, Expr, Param, SourceFile, Span, Spanned, Stmt, TopDecl, UnaryOp,
};
use std::fs;
use std::path::PathBuf;

fn parse_ok(src: &str) -> SourceFile {
    parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}\nsrc:\n{src}"))
}

fn sp<T>(node: T) -> Spanned<T> {
    Spanned::new(node, Span::default())
}

fn assert_vm_ast_eq(label: &str, ast: &SourceFile) -> Value {
    let vm_rep = roast_file(ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("[{label}] VM execution failed: {e}"));
    let ast_rep = roast_file_ast_only(ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("[{label}] AST execution failed: {e}"));
    assert_eq!(
        vm_rep.last_value, ast_rep.last_value,
        "[{label}] VM vs AST mismatch: vm={:?}, ast={:?}",
        vm_rep.last_value, ast_rep.last_value
    );
    vm_rep.last_value
}

fn assert_vm_ast_err_contains(label: &str, ast: &SourceFile, needle: &str) {
    let vm_err = roast_file(ast, EvalOptions::default())
        .expect_err(&format!("[{label}] expected VM error containing '{needle}'"));
    let ast_err = roast_file_ast_only(ast, EvalOptions::default())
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
fn test_spec13_section2_scheme_collision_vm_and_ast() {
    let src = r#"
scheme MyShift:
  fn encrypt(pt: Int[*], k: Int) -> Int[*]:
    [ (c + k) % 26 | c in pt ]
  fn decrypt(ct: Int[*], k: Int) -> Int[*]:
    [ (c - k + 26) % 26 | c in ct ]

scheme MyRot:
  fn encrypt(pt: Int[*], k: Int) -> Int[*]:
    [ (c + 1) % 26 | c in pt ]

fn check() -> Bool:
  a = MyShift.encrypt([0, 1, 2], 3)
  b = MyRot.encrypt([0, 1, 2], 3)
  c = MyShift.decrypt(a, 3)
  assert(a == [3, 4, 5])
  assert(b == [1, 2, 3])
  assert(c == [0, 1, 2])
  true

check()
"#;
    let ast = parse_ok(src);
    let val = assert_vm_ast_eq("scheme_collision", &ast);
    assert_eq!(val, Value::Bool(true));
}

#[test]
fn test_bare_scheme_method_does_not_leak_to_global_scope() {
    let src = r#"
scheme MyShift:
  fn encrypt(pt: Int[*], k: Int) -> Int[*]:
    [ (c + k) % 26 | c in pt ]

fn call_bare() -> Int[*]:
  encrypt([0, 1, 2], 3)

call_bare()
"#;
    let ast = parse_ok(src);
    assert_vm_ast_err_contains("bare_scheme_method", &ast, "undefined identifier: encrypt");
}

#[test]
fn test_two_module_collision_and_no_bare_leak_vm_and_ast() {
    let src = r#"
module M1:
  fn helper(x: Int) -> Int:
    x + 1

module M2:
  fn helper(x: Int) -> Int:
    x + 100

fn check() -> (Int, Int):
  (M1.helper(1), M2.helper(1))

check()
"#;
    let ast = parse_ok(src);
    let val = assert_vm_ast_eq("two_module_collision", &ast);
    assert_eq!(val, Value::Tuple(vec![Value::Int(2), Value::Int(101)]));

    let leak_src = r#"
module M1:
  fn helper(x: Int) -> Int:
    x + 1

fn call_bare() -> Int:
  helper(1)

call_bare()
"#;
    let leak_ast = parse_ok(leak_src);
    assert_vm_ast_err_contains("bare_module_member", &leak_ast, "undefined identifier: helper");
}

#[test]
fn test_nested_module_and_full_member_exports_dcl08() {
    let src = r#"
module Outer:
  const BASE = 10
  module Inner:
    const STEP = 5
    fn get() -> Int:
      BASE + STEP

module M:
  const K = 42
  type Elem = Byte
  struct Header:
    tag: Int
    len: Int
  enum Status:
    Ok
    Fail
  sbox MySBox(x: Int) -> Int = [10, 20, 30, 40]
  scheme SubScheme:
    fn enc(x: Int, k: Int) -> Int:
      x + k + K

fn check() -> Bool:
  assert(Outer.Inner.get() == 15)
  assert(Outer.BASE == 10)
  assert(Outer.Inner.STEP == 5)
  assert(M.K == 42)
  assert(M.MySBox(1) == 20)
  assert(M.SubScheme.enc(1, 2) == 45)
  h = M.Header(7, 16)
  assert(h.tag == 7 and h.len == 16)
  st = M.Status.Ok
  assert(st.__name == "Ok")
  true

check()
"#;
    let ast = parse_ok(src);
    let val = assert_vm_ast_eq("nested_and_full_exports", &ast);
    assert_eq!(val, Value::Bool(true));

    // Verify nested members never leaked bare
    let leak_inner = parse_ok(
        r#"
module Outer:
  module Inner:
    fn get() -> Int:
      7
Inner.get()
"#,
    );
    assert_vm_ast_err_contains("nested_inner_no_leak", &leak_inner, "undefined identifier: Inner");
}

#[test]
fn test_scheme_and_module_parameter_defaults_and_instantiation_error_dcl09() {
    let src = r#"
scheme Shift(n: Nat = 26):
  fn enc(x: Int) -> Int:
    (x + n) % 26
  fn modulus() -> Int:
    n

module Config(secparam lambda = 128, delta = 4):
  fn total() -> Int:
    lambda + delta

fn check() -> Bool:
  assert(Shift.enc(5) == 5)
  assert(Shift.modulus() == 26)
  assert(Shift.n == 26)
  assert(Config.total() == 132)
  assert(Config.lambda == 128)
  assert(Config.delta == 4)
  true

check()
"#;
    let ast = parse_ok(src);
    let val = assert_vm_ast_eq("param_defaults", &ast);
    assert_eq!(val, Value::Bool(true));

    // Calling Shift(13) must produce clear instantiation-not-supported error in both VM and AST
    let scheme_call_ast = parse_ok(
        r#"
scheme Shift(n: Nat = 26):
  fn enc(x: Int) -> Int:
    (x + n) % 26

fn bad() -> Int:
  Shift(13).enc(1)

bad()
"#,
    );
    assert_vm_ast_err_contains(
        "scheme_instantiation_err",
        &scheme_call_ast,
        "parameterized scheme instantiation is not yet supported",
    );

    // Calling Config(64) must produce clear module instantiation-not-supported error in both VM and AST
    let mod_call_ast = parse_ok(
        r#"
module Config(secparam lambda = 128):
  fn bits() -> Int:
    lambda

fn bad() -> Int:
  Config(64).bits()

bad()
"#,
    );
    assert_vm_ast_err_contains(
        "module_instantiation_err",
        &mod_call_ast,
        "parameterized module instantiation is not yet supported",
    );
}

#[test]
fn test_sibling_resolution_and_shadowing_inside_schemes() {
    let src = r#"
fn helper(x: Int) -> Int:
  9999

scheme S1:
  const OFFSET = 10
  fn helper(x: Int) -> Int:
    x + OFFSET
  fn compute(x: Int) -> Int:
    helper(x) * 2
  fn shadowed_param(OFFSET: Int) -> Int:
    OFFSET + 1
  fn shadowed_local(x: Int) -> Int:
    before = OFFSET
    OFFSET = x
    before + OFFSET

scheme S2:
  const OFFSET = 100
  fn helper(x: Int) -> Int:
    x + OFFSET
  fn compute(x: Int) -> Int:
    helper(x) * 2

fn check() -> Bool:
  assert(helper(1) == 9999)
  assert(S1.compute(5) == 30)
  assert(S2.compute(5) == 210)
  assert(S1.shadowed_param(3) == 4)
  assert(S1.shadowed_local(7) == 17)
  true

check()
"#;
    let ast = parse_ok(src);
    let val = assert_vm_ast_eq("sibling_resolution_and_shadowing", &ast);
    assert_eq!(val, Value::Bool(true));
}

#[test]
fn test_scheme_alias_and_deferred_function_inverse_vm_and_ast() {
    // Build AST explicitly containing `TopDecl::SchemeAlias` and `UnaryOp::Inv`
    // so both `enc_alias = encrypt`, `encrypt = free_helper`, and `decrypt = encrypt^-1`
    // are exercised end-to-end in BOTH VM and AST.
    let mut ast = parse_ok(
        r#"
fn free_helper(x: Int, k: Int) -> Int:
  x + k + 100

scheme S1:
  fn encrypt(x: Int, k: Int) -> Int:
    x + k

scheme S2:
  const TAG = 7

fn check() -> Bool:
  assert(S1.encrypt(10, 5) == 15)
  assert(S1.enc_alias(10, 5) == 15)
  assert(S1.call_alias(10, 5) == 16)
  assert(S2.encrypt(10, 5) == 115)
  true

check()
"#,
    );

    // Inject `TopDecl::SchemeAlias` members and a sibling caller into S1 and S2:
    //   S1: `enc_alias = encrypt`, `decrypt = encrypt^-1`, `fn call_alias(x, k): enc_alias(x, k) + 1`
    //   S2: `encrypt = free_helper`
    for item in &mut ast.items {
        if let TopDecl::Scheme { name, body, .. } = &mut item.node {
            if name == "S1" {
                body.push(sp(TopDecl::SchemeAlias {
                    attrs: Vec::new(),
                    name: "enc_alias".to_string(),
                    value: sp(Expr::Ident("encrypt".to_string())),
                }));
                body.push(sp(TopDecl::SchemeAlias {
                    attrs: Vec::new(),
                    name: "decrypt".to_string(),
                    value: sp(Expr::Unary {
                        op: UnaryOp::Inv,
                        expr: Box::new(sp(Expr::Ident("encrypt".to_string()))),
                    }),
                }));
                body.push(sp(TopDecl::Fn {
                    attrs: Vec::new(),
                    name: "call_alias".to_string(),
                    params: vec![
                        Param {
                            name: "x".to_string(),
                            ty: None,
                            default: None,
                            is_secparam: false,
                            is_const: false,
                            attrs: Vec::new(),
                        },
                        Param {
                            name: "k".to_string(),
                            ty: None,
                            default: None,
                            is_secparam: false,
                            is_const: false,
                            attrs: Vec::new(),
                        },
                    ],
                    ret: None,
                    cost: None,
                    decreases: None,
                    body: vec![sp(Stmt::Expr(sp(Expr::Binary {
                        op: BinOp::Add,
                        lhs: Box::new(sp(Expr::Call {
                            callee: Box::new(sp(Expr::Ident("enc_alias".to_string()))),
                            using: Vec::new(),
                            args: vec![
                                CallArg {
                                    name: None,
                                    value: sp(Expr::Ident("x".to_string())),
                                },
                                CallArg {
                                    name: None,
                                    value: sp(Expr::Ident("k".to_string())),
                                },
                            ],
                        })),
                        rhs: Box::new(sp(Expr::Int(1))),
                    })))],
                }));
            } else if name == "S2" {
                body.push(sp(TopDecl::SchemeAlias {
                    attrs: Vec::new(),
                    name: "encrypt".to_string(),
                    value: sp(Expr::Ident("free_helper".to_string())),
                }));
            }
        }
    }

    // S1.encrypt and S1.enc_alias and S2.encrypt all succeed even though S1 defines `decrypt = encrypt^-1`!
    let val = assert_vm_ast_eq("scheme_alias_and_lazy_inv", &ast);
    assert_eq!(val, Value::Bool(true));

    // Calling S1.decrypt(...) returns the clear deferred error in BOTH VM and AST!
    let mut call_inv_ast = ast.clone();
    call_inv_ast.items.pop(); // remove `check()`
    call_inv_ast.items.push(sp(TopDecl::Fn {
        attrs: Vec::new(),
        name: "call_dec".to_string(),
        params: Vec::new(),
        ret: None,
        cost: None,
        decreases: None,
        body: vec![sp(Stmt::Expr(sp(Expr::Call {
            callee: Box::new(sp(Expr::Field {
                base: Box::new(sp(Expr::Ident("S1".to_string()))),
                field: "decrypt".to_string(),
            })),
            using: Vec::new(),
            args: vec![
                CallArg {
                    name: None,
                    value: sp(Expr::Int(15)),
                },
                CallArg {
                    name: None,
                    value: sp(Expr::Int(5)),
                },
            ],
        })))],
    }));
    call_inv_ast.items.push(sp(TopDecl::Stmt(Stmt::Expr(sp(
        Expr::Call {
            callee: Box::new(sp(Expr::Ident("call_dec".to_string()))),
            using: Vec::new(),
            args: Vec::new(),
        },
    )))));
    // Wave 6 Tier C derives the inverse of `encrypt(x, k) = x + k` over Int.
    let inv_val = assert_vm_ast_eq("scheme_inv_tier_c", &call_inv_ast);
    assert_eq!(inv_val, Value::Int(10));
}

#[test]
fn test_impl_blocks_completely_ignored_at_runtime_d1() {
    let src = r#"
impl Foo for Bar:
  fn leaked_impl_fn(x: Int) -> Int:
    x + 1

fn call_impl() -> Int:
  leaked_impl_fn(5)

call_impl()
"#;
    let ast = parse_ok(src);
    assert_vm_ast_err_contains(
        "impl_block_ignored",
        &ast,
        "undefined identifier: leaked_impl_fn",
    );
}

#[test]
fn test_unary_inv_on_modint_gf_and_matrix_vm_and_ast() {
    // 1. Test parsed `x^-1` expressions on ModInt, GF, and Matrix (over Z(26), Z(17), GF(2^8))
    let src = r#"
field Z17 = Z(17)
field Z26 = Z(26)
field F = GF(2^8)

fn check_algebraic_inv() -> Bool:
  // ModInt: 3^-1 mod 17 == 6 (3 * 6 = 18 = 1 mod 17)
  x = Z17(3)
  y = Z17(5)
  assert(x^-1 == Z17(6))
  assert(x^-1 * x == Z17(1))
  assert(x^-1 * y == Z17(13))
  assert(-(x^-1) == Z17(11))
  assert((x)^-1 == Z17(6))

  // GF(2^8): a^-1 * a == 1
  a = F(0x53)
  assert(a^-1 * a == F(1))
  assert((a)^-1 == F(0xca))

  // Matrix over Z(26) (Hill cipher key with composite modulus 26)
  H = Matrix(Z26, [[3, 3], [2, 5]])
  H_inv = H^-1
  assert(H_inv * H == [[Z26(1), Z26(0)], [Z26(0), Z26(1)]])
  assert(H * H_inv == [[Z26(1), Z26(0)], [Z26(0), Z26(1)]])

  // Matrix over Z(17)
  M = Matrix(Z17, [[3, 5], [7, 11]])
  M_inv = M^-1
  assert(M_inv * M == [[Z17(1), Z17(0)], [Z17(0), Z17(1)]])

  // Matrix over GF(2^8) (AES MixColumns MDS matrix)
  MDS = Matrix(F, [[2,3,1,1],[1,2,3,1],[1,1,2,3],[3,1,1,2]])
  MDS_inv = MDS^-1
  prod = MDS_inv * MDS
  assert(prod[0][0] == F(1) and prod[1][1] == F(1) and prod[2][2] == F(1) and prod[3][3] == F(1))
  assert(prod[0][1] == F(0) and prod[2][3] == F(0))
  true

check_algebraic_inv()
"#;
    let ast = parse_ok(src);
    let val = assert_vm_ast_eq("algebraic_inv_parsed", &ast);
    assert_eq!(val, Value::Bool(true));

    // 2. Also explicitly construct `Expr::Unary { op: UnaryOp::Inv, .. }` AST nodes
    // to exercise `Op::Inv` in VM and `UnaryOp::Inv` in AST directly!
    let mut unary_ast = parse_ok(
        r#"
field Z17 = Z(17)
field F = GF(2^8)

fn test_unary_inv_node(x, y, a, m) -> (Int, Int, Int, Int):
  (0, 0, 0, 0)

test_unary_inv_node(Z17(3), Z17(5), F(0x53), Matrix(Z17, [[3, 5], [7, 11]]))
"#,
    );
    // Replace body of `test_unary_inv_node` with expressions using `UnaryOp::Inv`:
    //   (x^-1 * y, -x^-1, (a)^-1 * a, (m^-1 * m)[0][0])
    for item in &mut unary_ast.items {
        if let TopDecl::Fn { name, body, .. } = &mut item.node {
            if name == "test_unary_inv_node" {
                let x_inv = sp(Expr::Unary {
                    op: UnaryOp::Inv,
                    expr: Box::new(sp(Expr::Ident("x".to_string()))),
                });
                let term1 = sp(Expr::Binary {
                    op: BinOp::Mul,
                    lhs: Box::new(x_inv.clone()),
                    rhs: Box::new(sp(Expr::Ident("y".to_string()))),
                });
                let term2 = sp(Expr::Unary {
                    op: UnaryOp::Neg,
                    expr: Box::new(x_inv),
                });
                let a_inv = sp(Expr::Unary {
                    op: UnaryOp::Inv,
                    expr: Box::new(sp(Expr::Ident("a".to_string()))),
                });
                let term3 = sp(Expr::Binary {
                    op: BinOp::Mul,
                    lhs: Box::new(a_inv),
                    rhs: Box::new(sp(Expr::Ident("a".to_string()))),
                });
                let m_inv = sp(Expr::Unary {
                    op: UnaryOp::Inv,
                    expr: Box::new(sp(Expr::Ident("m".to_string()))),
                });
                let m_prod = sp(Expr::Binary {
                    op: BinOp::Mul,
                    lhs: Box::new(m_inv),
                    rhs: Box::new(sp(Expr::Ident("m".to_string()))),
                });
                let term4 = sp(Expr::Index {
                    base: Box::new(sp(Expr::Index {
                        base: Box::new(m_prod),
                        index: Box::new(sp(Expr::Int(0))),
                    })),
                    index: Box::new(sp(Expr::Int(0))),
                });
                *body = vec![sp(Stmt::Expr(sp(Expr::Tuple(vec![
                    term1, term2, term3, term4,
                ]))))];
            }
        }
    }
    let val2 = assert_vm_ast_eq("explicit_unary_op_inv", &unary_ast);
    if let Value::Tuple(xs) = val2 {
        assert_eq!(xs.len(), 4);
        assert_eq!(xs[0].as_i128().unwrap(), 13);
        assert_eq!(xs[1].as_i128().unwrap(), 11);
        assert_eq!(xs[2].as_i128().unwrap(), 1);
        assert_eq!(xs[3].as_i128().unwrap(), 1);
    } else {
        panic!("expected 4-tuple, got {val2:?}");
    }
}

#[test]
fn test_first_class_scheme_passed_to_higher_order_fn_vm_and_ast() {
    let src = r#"
scheme MyShift:
  fn encrypt(pt: Int[*], k: Int) -> Int[*]:
    [ (c + k) % 26 | c in pt ]
  fn decrypt(ct: Int[*], k: Int) -> Int[*]:
    [ (c - k + 26) % 26 | c in ct ]

scheme MyXor:
  fn encrypt(pt: Int[*], k: Int) -> Int[*]:
    [ c xor k | c in pt ]
  fn decrypt(ct: Int[*], k: Int) -> Int[*]:
    [ c xor k | c in ct ]

fn roundtrip(S, m, k):
  S.decrypt(S.encrypt(m, k), k)

fn check() -> Bool:
  assert(roundtrip(MyShift, [0, 5, 25], 7) == [0, 5, 25])
  assert(roundtrip(MyXor, [1, 2, 3], 42) == [1, 2, 3])
  true

check()
"#;
    let ast = parse_ok(src);
    let val = assert_vm_ast_eq("first_class_scheme_hof", &ast);
    assert_eq!(val, Value::Bool(true));
}

#[test]
fn test_tests_and_properties_inside_scheme_and_module_execute() {
    let src = r#"
@no_auto_test
scheme Shift26(n: Nat = 26):
  fn helper(x: Int) -> Int:
    x % n
  fn encrypt(pt: Int[*], k: Int) -> Int[*]:
    [ helper(c + k) | c in pt ]
  fn decrypt(ct: Int[*], k: Int) -> Int[*]:
    [ helper(c - k + n) | c in ct ]

  test "scheme inline test sees siblings":
    ct = encrypt([0, 1, 2], 3)
    assert(ct == [3, 4, 5])
    assert(decrypt(ct, 3) == [0, 1, 2])

  property "scheme inline property" (trials = 10):
    k <-$ uniform(0..26)
    m <-$ uniform(0..26)
    ct = encrypt([m], k)
    assert(decrypt(ct, k) == [m])

module ModTests(offset = 7):
  fn add_off(x: Int) -> Int:
    x + offset

  test "module inline test sees siblings":
    assert(add_off(5) == 12)
"#;
    let ast = parse_ok(src);
    let outcomes = run_tests(&ast, EvalOptions::default()).expect("run_tests failed");
    assert_eq!(outcomes.len(), 3, "expected 3 tests/properties, got {outcomes:?}");
    for o in &outcomes {
        assert!(o.passed, "test '{}' failed: {:?}", o.name, o.error);
    }
}

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(tag: &str) -> Self {
        let mut p = std::env::temp_dir();
        let pid = std::process::id();
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap_or_default()
            .as_nanos();
        p.push(format!("proofoven_wave3_{tag}_{pid}_{nanos}"));
        fs::create_dir_all(&p).expect("create temp dir");
        Self { path: p }
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

#[test]
fn test_cross_file_import_scoping_no_collision_for_schemes_and_modules() {
    let dir = TempDir::new("import_scope");
    fs::write(
        dir.path.join("mod_a.oven"),
        r#"
scheme MyShift(n: Nat = 26):
  const BIAS = 1
  fn helper(x: Int) -> Int:
    x + BIAS
  fn encrypt(x: Int, k: Int) -> Int:
    (helper(x) + k) % n

module Utils:
  const FACTOR = 2
  fn apply(x: Int) -> Int:
    x * FACTOR
"#,
    )
    .expect("write mod_a");

    fs::write(
        dir.path.join("mod_b.oven"),
        r#"
scheme MyShift(n: Nat = 100):
  const BIAS = 10
  fn helper(x: Int) -> Int:
    x + BIAS
  fn encrypt(x: Int, k: Int) -> Int:
    (helper(x) + k) % n

module Utils:
  const FACTOR = 50
  fn apply(x: Int) -> Int:
    x * FACTOR
"#,
    )
    .expect("write mod_b");

    let main_src = r#"
import mod_a
import mod_b

fn check() -> Bool:
  assert(mod_a.MyShift.encrypt(2, 3) == 6)
  assert(mod_b.MyShift.encrypt(2, 3) == 15)
  assert(mod_a.MyShift.BIAS == 1)
  assert(mod_b.MyShift.BIAS == 10)
  assert(mod_a.Utils.apply(3) == 6)
  assert(mod_b.Utils.apply(3) == 150)
  true

check()
"#;
    let ast = parse_ok(main_src);
    let mut opts = EvalOptions::default();
    opts.base_dir = Some(dir.path.to_string_lossy().into_owned());
    let vm_rep = roast_file(&ast, opts.clone()).expect("VM import test failed");
    let ast_rep = roast_file_ast_only(&ast, opts).expect("AST import test failed");
    assert_eq!(vm_rep.last_value, Value::Bool(true));
    assert_eq!(ast_rep.last_value, Value::Bool(true));
}
