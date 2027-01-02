use proofoven_eval::{roast_file, roast_file_ast_only, EvalOptions, EvalSession, Value};
use proofoven_syntax::{parse, SourceFile, TopDecl};

fn parse_ok(src: &str) -> SourceFile {
    parse(src).unwrap_or_else(|errs| panic!("parse errors: {errs:?}"))
}

fn run_inline_tests(ast: &SourceFile, use_vm: bool) -> Vec<(String, bool, Option<String>)> {
    let mut opts = EvalOptions::default();
    opts.seed = 0xCAFE_BABE_1234_5678;
    let mut base = EvalSession::new(opts.clone()).with_vm(use_vm);
    base.load_file(ast).expect("load_file failed");
    let defs = base.tests.clone();
    let mut out = Vec::with_capacity(defs.len());
    for (idx, td) in defs.iter().enumerate() {
        let seed = opts
            .seed
            .wrapping_add((idx as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let mut s = base.fork_with_seed(seed);
        s.reset_for_trial(seed);
        s.push_scope();
        let res = s.eval_block_cf(&td.body);
        s.pop_scope();
        match res {
            Ok(_) => out.push((td.name.clone(), true, None)),
            Err(cf) => out.push((td.name.clone(), false, Some(cf.into_error_string()))),
        }
    }
    out
}

fn assert_vm_ast_identical(label: &str, src: &str) -> Value {
    let ast = parse_ok(src);
    let vm_rep = roast_file(&ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("[{label}] VM failed: {e}"));
    let ast_rep = roast_file_ast_only(&ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("[{label}] AST failed: {e}"));
    assert_eq!(vm_rep.last_value, ast_rep.last_value, "[{label}] last_value mismatch");
    assert_eq!(vm_rep.prints, ast_rep.prints, "[{label}] prints mismatch");
    vm_rep.last_value
}

fn assert_vm_ast_both_err(label: &str, src: &str, needle: &str) {
    let ast = parse_ok(src);
    let vm_err = roast_file(&ast, EvalOptions::default())
        .expect_err(&format!("[{label}] expected VM error"));
    let ast_err = roast_file_ast_only(&ast, EvalOptions::default())
        .expect_err(&format!("[{label}] expected AST error"));
    assert!(
        vm_err.contains(needle),
        "[{label}] VM error '{vm_err}' missing '{needle}'"
    );
    assert!(
        ast_err.contains(needle),
        "[{label}] AST error '{ast_err}' missing '{needle}'"
    );
}

#[test]
fn diff_phase02_ergonomics_corpus_all_four_files() {
    let files = [
        (
            "aes128_ergonomic",
            include_str!("../../../../tests/phase02_ergonomics/aes128_ergonomic.oven"),
        ),
        (
            "arrays_and_shapes",
            include_str!("../../../../tests/phase02_ergonomics/arrays_and_shapes.oven"),
        ),
        (
            "byte_and_ops",
            include_str!("../../../../tests/phase02_ergonomics/byte_and_ops.oven"),
        ),
        (
            "gf_and_matrix",
            include_str!("../../../../tests/phase02_ergonomics/gf_and_matrix.oven"),
        ),
    ];

    for (label, src) in files {
        let ast = parse_ok(src);
        let vm_out = run_inline_tests(&ast, true);
        let ast_out = run_inline_tests(&ast, false);
        assert!(!vm_out.is_empty(), "[{label}] expected at least one test");
        assert_eq!(vm_out, ast_out, "[{label}] VM vs AST test mismatch");
        for (name, passed, err) in &vm_out {
            assert!(*passed, "[{label}] test '{name}' failed: {err:?}");
        }
    }
}

#[test]
fn diff_compact_26_line_aes128_and_vm_compilation() {
    let src = r#"
field F = GF(2^8, X^8 + X^4 + X^3 + X + 1)
const MDS = Matrix(F, [[2,3,1,1],[1,2,3,1],[1,1,2,3],[3,1,1,2]])

fn sbox(x: Byte) -> Byte:
  b = if x == 0 then F(0) else F(x)^-1
  b xor (b <<< 1) xor (b <<< 2) xor (b <<< 3) xor (b <<< 4) xor 0x63

fn shift_rows(s: Byte[4][4]) -> Byte[4][4]:
  [[ s[(c + r) % 4][r] | r in 0..4 ] | c in 0..4]

fn mix_col(col: Byte[4]) -> Byte[4]:
  MDS * col

fn mix_cols(st: Byte[4][4]) -> Byte[4][4]:
  st.map(mix_col)

fn expand_key(key: Byte[16]) -> Byte[4][4][11]:
  w = chunks(key, 4)
  for i in 4..44:
    t = w[i - 1]
    if i % 4 == 0:
      t = rotl(t, 1).map(sbox)
      t[0] xor= Byte(F(2)^(i / 4 - 1))
    w[i] = w[i - 4] xor t
  chunks(w, 4)

fn aes128_encrypt(pt: Byte[16], key: Byte[16]) -> Byte[16]:
  rks = expand_key(key)
  st = chunks(pt, 4) |> xor(rks[0])
  for r in 1..10:
    st = st.map(sbox) |> shift_rows |> mix_cols |> xor(rks[r])
  st.map(sbox) |> shift_rows |> xor(rks[10]) |> flatten

aes128_encrypt(
  hex"00112233 44556677 8899aabb ccddeeff",
  hex"00010203 04050607 08090a0b 0c0d0e0f"
)
"#;
    let val = assert_vm_ast_identical("compact_aes128", src);
    assert_eq!(
        val,
        Value::Bytes(vec![
            0x69, 0xc4, 0xe0, 0xd8, 0x6a, 0x7b, 0x04, 0x30,
            0xd8, 0xcd, 0xb7, 0x80, 0x70, 0xb4, 0xc5, 0x5a,
        ])
    );

    // Verify all core AES functions actually compiled to VM bytecode (not AST fallback!)
    let ast = parse_ok(src);
    let mut sess = EvalSession::new(EvalOptions::default()).with_vm(true);
    sess.load_file(&ast).unwrap();
    sess.ensure_vm_compiled();
    for fname in [
        "sbox",
        "shift_rows",
        "mix_col",
        "mix_cols",
        "expand_key",
        "aes128_encrypt",
    ] {
        let id = *sess
            .vm_fn_ids
            .get(fname)
            .unwrap_or_else(|| panic!("missing vm_fn_id for {fname}"));
        assert!(
            sess.vm_chunks.get(id).and_then(|c| c.as_ref()).is_some(),
            "function '{fname}' did not compile to VM bytecode!"
        );
    }
}

#[test]
fn diff_hex_bytes_and_pattern_matching() {
    let src = r#"
fn classify(b: Byte[2]) -> Int:
  match b:
    hex"0000" => 1
    hex"cafe" => 2
    hex"de ad" => 3
    _ => 0

fn run() -> Int[4]:
  [
    classify(hex"0000"),
    classify(hex"ca fe"),
    classify(HEX"DE_AD"),
    classify(hex"1234")
  ]

run()
"#;
    let v = assert_vm_ast_identical("hex_pattern_match", src);
    assert_eq!(
        v,
        Value::List(vec![
            Value::Int(1),
            Value::Int(2),
            Value::Int(3),
            Value::Int(0),
        ])
    );
}

#[test]
fn diff_byte_width_coercion_and_arithmetic_widening() {
    let src = r#"
fn coerce_param(x: Byte) -> Byte:
  return x

fn coerce_ret(x: Int) -> Byte:
  x

fn byte_ops(a: Byte) -> (Byte, Byte, Byte, Byte, Byte, Byte, Int, Int):
  s1 = a << 1
  s8 = a << 8
  r1 = a <<< 1
  rr1 = a >>> 1
  inv = ~a
  x = a xor 0xFF
  // Arithmetic widens to Int (never overflows mod 256!)
  sum_wide = a + Byte(0xFF)
  neg_wide = -a
  (s1, s8, r1, rr1, inv, x, sum_wide, neg_wide)

fn sum_bytes(bs: Byte[4]) -> Int:
  acc = 0
  for i in 0..len(bs):
    acc += bs[i]
  acc

fn test_all() -> Bool:
  assert(coerce_param(0xFF) == Byte(0xFF))
  assert(coerce_ret(255) == Byte(255))
  (s1, s8, r1, rr1, inv, x, sw, nw) = byte_ops(Byte(0x81))
  assert(s1 == Byte(0x02))
  assert(s8 == Byte(0x00))
  assert(r1 == Byte(0x03))
  assert(rr1 == Byte(0xc0))
  assert(inv == Byte(0x7e))
  assert(x == Byte(0x7e))
  assert(sw == 0x81 + 0xFF)
  assert(nw == -0x81)
  assert(sum_bytes(hex"ffff ffff") == 1020)
  // Bytes[i] returns Value::Byte so shift wraps at 8 bits
  bs = hex"8001"
  assert((bs[0] << 1) == Byte(0x00))
  assert((bs[1] >>> 1) == Byte(0x80))
  assert(bs == [0x80, 0x01])
  assert(bs == [Byte(0x80), Byte(0x01)])
  true

test_all()
"#;
    let v = assert_vm_ast_identical("byte_width_and_widening", src);
    assert_eq!(v, Value::Bool(true));

    // Also verify runtime Value::Byte variant directly for indexing & coercion
    let ast = parse_ok(r#"fn id_b(x: Byte) -> Byte: x
(hex"ab"[0], id_b(0xab))"#);
    let vm_rep = roast_file(&ast, EvalOptions::default()).unwrap();
    let ast_rep = roast_file_ast_only(&ast, EvalOptions::default()).unwrap();
    assert_eq!(
        vm_rep.last_value,
        Value::Tuple(vec![Value::Byte(0xab), Value::Byte(0xab)])
    );
    assert_eq!(vm_rep.last_value, ast_rep.last_value);
}

#[test]
fn diff_gf_default_poly_gf64_and_errors() {
    let src = r#"
field F8 = GF(2^8)
field F64 = GF(2^64, X^64 + X^4 + X^3 + X + 1)

fn check_gf() -> Bool:
  // Default GF(2^8) uses AES polynomial 0x11B
  assert(F8(0x57) * F8(0x83) == 0xc1)
  assert(F8(0x57) * F8(0x83) == Byte(0xc1))
  assert(-F8(0x57) == F8(0x57))
  assert((F8(0x53)^-2) * (F8(0x53)^2) == F8(1))
  // Bitwise and cyclic rotation on GfElem
  g = F8(0x81)
  assert((g <<< 1) == F8(0x03))
  assert((g >>> 1) == F8(0xc0))
  assert((~g) == F8(0x7e))
  assert((g << 1) == F8(0x02))
  assert((g >> 1) == F8(0x40))
  // GF(2^64) arithmetic and EEA inverse
  a = F64(0x123456789abcdef1)
  ai = a^-1
  assert(a * ai == F64(1))
  assert((a * F64(7)) / F64(7) == a)
  // std.math.GF & std.math.Z access
  F_std = std.math.GF(2^8)
  assert(F_std(0x57) * F_std(0x83) == 0xc1)
  Z_std = std.math.Z(17)
  assert(Z_std(3) * Z_std(3)^-1 == 1)
  true

check_gf()
"#;
    let v = assert_vm_ast_identical("gf_default_and_64", src);
    assert_eq!(v, Value::Bool(true));

    // Error cases: 0^-1 in GF, incompatible GF fields, non-invertible in Z(n)
    assert_vm_ast_both_err(
        "gf_zero_inv",
        "field F = GF(2^8)\nfn f(): F(0)^-1\nf()",
        "division by zero",
    );
    assert_vm_ast_both_err(
        "gf_mismatch",
        "field A = GF(2^4, X^4 + X + 1)\nfield B = GF(2^8)\nfn f(): A(1) * B(1)\nf()",
        "incompatible GF",
    );
    assert_vm_ast_both_err(
        "z_non_inv",
        "field R = Z(12)\nfn f(): R(4)^-1\nf()",
        "modular inverse",
    );
}

#[test]
fn diff_matrix_z_int_and_std_linalg() {
    let src = r#"
field Z17 = Z(17)
field Z12 = Z(12)

fn check_matrices() -> Bool:
  // Plain integer Matrix (no field)
  A = std.linalg.Matrix([[1, 2], [3, 4]])
  B = Matrix([[2, 0], [1, 2]])
  assert(A * B == [[4, 4], [10, 8]])
  assert(A + B == [[3, 2], [4, 6]])
  assert(A - B == [[-1, 2], [2, 2]])
  assert(A[0][1] == 2 and A[1][0] == 3)
  assert(len(A) == 2)
  assert(A.T == [[1, 3], [2, 4]])
  assert(det(A) == -2)
  assert(A * [5, 6] == [17, 39])
  assert(2 * A == [[2, 4], [6, 8]])

  // Matrix over Z(17)
  MZ = Matrix(Z17, [[3, 5], [7, 11]])
  // det = 33 - 35 = -2 == 15 (mod 17)
  assert(det(MZ) == Z17(15))
  assert(det(MZ) == 15)
  assert(MZ * [1, 2] == [Z17(13), Z17(12)])

  // Matrix over composite ring Z(12): Bareiss det works even when pivots aren't units!
  MC = Matrix(Z12, [[2, 4], [3, 5]])
  // det = 10 - 12 = -2 == 10 (mod 12)
  assert(det(MC) == Z12(10))

  // Matrix * Bytes
  field F = GF(2^8)
  MDS = Matrix(F, [[2,3,1,1],[1,2,3,1],[1,1,2,3],[3,1,1,2]])
  assert(MDS * hex"d4bf5d30" == [F(0x04), F(0x66), F(0x81), F(0xe5)])
  true

check_matrices()
"#;
    let v = assert_vm_ast_identical("matrix_z_int_linalg", src);
    assert_eq!(v, Value::Bool(true));
}

#[test]
fn diff_shapes_map_broadcast_and_nested_compound_assign() {
    let src = r#"
type Col4 = Byte[4]

fn inc(x: Int) -> Int:
  x + 1

fn rev_col(c: Col4) -> Col4:
  [c[3], c[2], c[1], c[0]]

fn test_shapes_and_nested_assign() -> Bool:
  // reshape with list of dims (3D)
  r3 = reshape([1, 2, 3, 4, 5, 6, 7, 8], [2, 2, 2])
  assert(r3 == [[[1, 2], [3, 4]], [[5, 6], [7, 8]]])
  assert(flatten(r3) == [1, 2, 3, 4, 5, 6, 7, 8])

  // .map with type alias to Array should map at depth 1 (not auto-broadcast to Byte!)
  st = chunks(hex"01020304 05060708", 4)
  assert(st.map(rev_col) == [[Byte(4), Byte(3), Byte(2), Byte(1)], [Byte(8), Byte(7), Byte(6), Byte(5)]])

  // .map, .map2d, .map_deep inside a VM-compiled function
  m = [[1, 2], [3, 4]]
  assert(m.map(inc) == [[2, 3], [4, 5]])
  assert(m.map2d(inc) == [[2, 3], [4, 5]])
  assert(r3.map_deep(inc) == [[[2, 3], [4, 5]], [[6, 7], [8, 9]]])

  // Nested 2D compound assignments in VM and AST
  m[0][1] += 10
  m[1][0] *= 3
  m[1][1] xor= 0x0f
  assert(m == [[1, 12], [9, 11]])

  // Mixed list xor bytes
  assert(([Byte(0x0f), Byte(0xf0)] xor hex"ffff") == [Byte(0xf0), Byte(0x0f)])
  assert((hex"ffff" xor [Byte(0x0f), Byte(0xf0)]) == [Byte(0xf0), Byte(0x0f)])

  // Compound xor= on Bytes
  bs = hex"01020304"
  bs[1] xor= 0xff
  assert(bs == hex"01fd0304")
  true

fn test_deep_nested_field_assign() -> Bool:
  obj = { sub: { count: 10 }, arr: [1, 2, 3] }
  obj.sub.count += 5
  obj.arr[2] *= 10
  assert(obj.sub.count == 15)
  assert(obj.arr == [1, 2, 30])
  true

test_shapes_and_nested_assign() and test_deep_nested_field_assign()
"#;
    let v = assert_vm_ast_identical("shapes_and_nested_assign", src);
    assert_eq!(v, Value::Bool(true));

    // Verify `test_shapes_and_nested_assign` compiled to VM bytecode!
    let ast = parse_ok(src);
    let mut sess = EvalSession::new(EvalOptions::default()).with_vm(true);
    sess.load_file(&ast).unwrap();
    sess.ensure_vm_compiled();
    let id = *sess.vm_fn_ids.get("test_shapes_and_nested_assign").unwrap();
    assert!(
        sess.vm_chunks.get(id).and_then(|c| c.as_ref()).is_some(),
        "test_shapes_and_nested_assign should compile natively to VM bytecode"
    );
    // Also check TopDecl::Stmt wasn't broken
    assert!(matches!(ast.items.last().unwrap().node, TopDecl::Stmt(_)));
}
