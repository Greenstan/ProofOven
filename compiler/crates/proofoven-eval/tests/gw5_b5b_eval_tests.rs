#![forbid(unsafe_code)]

//! Spec 17 Batch 5B regression tests (`FAM-39` + `FAM-43` runtime sandbox):
//! 1. `DS:EXT-GW5-45`: stdlib bounds hardening (`pad_10star`, `to_bytes_be`/`le`, `__bit_slice`, `to_bits`).
//! 2. `DS:EXT-GW5-95`: VM vs AST parity on out-of-range `Byte` bitwise ops.
//! 3. `Kimi:RT-4-16` & `Q4:EXT-GW5-02`: eager `Range` materialization cap in AST and VM.
//! 4. `Kimi:RT-4-24` & `Kimi:RT-7-14`: `Bits(N)` / `Bytes(N)` concrete width cap & overflow safety.
//! 5. `Q3.8:EXT-GW5-24`: `len(Range)` exact cardinality and clean `str(Range)` display.
//! 6. `Kimi:RT-4-17` & `Q3.8:EXT-GW5-18/19`: `big_o` / `vary` reversed, huge, and list handling.
//! 7. `Q3.8:EXT-GW5-20`: default IO sandbox when `allow_io_dirs` is empty.

use proofoven_eval::stdlib::dist;
use proofoven_eval::{
    roast_file, roast_file_ast_only, run_benches, EvalOptions, EvalSession, Value,
};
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
            "proofoven_gw5_b5b_{prefix}_{}_{id}",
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
    let vm = roast_file(&ast, vm_opts())
        .unwrap_or_else(|e| panic!("[{label}] VM failed: {e}"));
    let tree = roast_file_ast_only(&ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("[{label}] AST failed: {e}"));
    assert_eq!(
        vm.last_value, tree.last_value,
        "[{label}] VM/AST mismatch: vm={:?}, ast={:?}",
        vm.last_value, tree.last_value
    );
    vm.last_value
}

fn assert_vm_ast_err_contains(label: &str, src: &str, needle: &str) {
    let ast = parse_ok(src);
    let vm_err = roast_file(&ast, vm_opts())
        .expect_err(&format!("[{label}] VM unexpectedly succeeded"));
    let ast_err = roast_file_ast_only(&ast, EvalOptions::default())
        .expect_err(&format!("[{label}] AST unexpectedly succeeded"));
    assert!(
        vm_err.contains(needle),
        "[{label}] VM err missing `{needle}`: {vm_err}"
    );
    assert!(
        ast_err.contains(needle),
        "[{label}] AST err missing `{needle}`: {ast_err}"
    );
}

// --- 1. DS:EXT-GW5-45: stdlib bounds hardening ---

#[test]
fn ext_gw5_45_pad_10star_rejects_zero_neg_and_overflow_block_sizes() {
    assert_vm_ast_err_contains(
        "pad_10star_zero",
        r#"pad_10star(hex"00", 0)"#,
        "block size must be > 0",
    );
    assert_vm_ast_err_contains(
        "pad_10star_neg",
        r#"pad_10star(hex"00", -4)"#,
        "block size must be > 0",
    );
    assert_vm_ast_err_contains(
        "pad_10star_u64_wrap",
        r#"pad_10star(hex"00", 18446744073709551616)"#,
        "block size must be in 1..=",
    );
    assert_vm_ast_err_contains(
        "pad_10star_over_max",
        r#"pad_10star(hex"00", 65536)"#,
        "block size must be in 1..=",
    );
    let padded = assert_vm_ast_eq("pad_10star_valid", r#"pad_10star(hex"01", 4)"#);
    assert_eq!(padded, Value::Bytes(vec![0x01, 0x80, 0x00, 0x00]));
    let exact = assert_vm_ast_eq("pad_10star_exact", r#"pad_10star(hex"010203", 4)"#);
    assert_eq!(exact, Value::Bytes(vec![0x01, 0x02, 0x03, 0x80]));
}

#[test]
fn ext_gw5_45_to_bytes_rejects_neg_zero_and_huge_lengths() {
    for op in ["to_bytes_be", "to_bytes_le"] {
        assert_vm_ast_err_contains(
            &format!("{op}_neg"),
            &format!("{op}(0, -1)"),
            "positive integer",
        );
        assert_vm_ast_err_contains(
            &format!("{op}_zero"),
            &format!("{op}(0, 0)"),
            "positive integer",
        );
        assert_vm_ast_err_contains(
            &format!("{op}_huge"),
            &format!("{op}(0, 3000000000)"),
            "exceeds maximum",
        );
        assert_vm_ast_err_contains(
            &format!("{op}_u64_wrap"),
            &format!("{op}(0, 18446744073709551616)"),
            "too large",
        );
    }
    let be = assert_vm_ast_eq("to_bytes_be_ok", "to_bytes_be(0x1234, 4)");
    assert_eq!(be, Value::Bytes(vec![0x00, 0x00, 0x12, 0x34]));
    let le = assert_vm_ast_eq("to_bytes_le_ok", "to_bytes_le(0x1234, 4)");
    assert_eq!(le, Value::Bytes(vec![0x34, 0x12, 0x00, 0x00]));
}

#[test]
fn ext_gw5_45_bit_slice_bounds_and_width_caps() {
    assert_vm_ast_err_contains(
        "bit_slice_int_huge_width",
        "__bit_slice(255, 0, 1000000000000)",
        "exceeds maximum",
    );
    assert_vm_ast_err_contains(
        "bit_slice_bytes_oob",
        r#"__bit_slice(hex"ab", 4, 8)"#,
        "out of bounds",
    );
    assert_vm_ast_err_contains(
        "bit_slice_neg_start",
        r#"__bit_slice(hex"ab", -1, 4)"#,
        "non-negative",
    );
    assert_vm_ast_err_contains(
        "bit_slice_neg_width",
        r#"__bit_slice(hex"ab", 0, -1)"#,
        "non-negative",
    );
    // Unaligned window slicing on Bytes matches full bit semantics.
    let seg = assert_vm_ast_eq("bit_slice_unaligned", r#"__bit_slice(hex"abcd", 4, 8)"#);
    assert_eq!(seg, Value::Int(0xbc));
    // Non-negative Int sliced past its MSB returns 0 without huge shift.
    let high = assert_vm_ast_eq("bit_slice_past_msb", "__bit_slice(255, 1000000000000, 8)");
    assert_eq!(high, Value::Int(0));
    // Negative Int with huge start is rejected cleanly.
    assert_vm_ast_err_contains(
        "bit_slice_neg_int_huge_start",
        "__bit_slice(-1, 1000000000000, 8)",
        "exceeds maximum",
    );
}

// --- 2. DS:EXT-GW5-95: VM vs AST Byte bitwise parity ---

#[test]
fn ext_gw5_95_vm_and_ast_reject_out_of_range_byte_bitwise_ops() {
    let cases = [
        (
            "xor_byte_int",
            "fn f() -> Byte:\n  b: Byte = 1\n  i: Int = 300\n  return b xor i\nf()",
        ),
        (
            "xor_int_byte",
            "fn f() -> Byte:\n  b: Byte = 1\n  i: Int = 300\n  return i xor b\nf()",
        ),
        (
            "xor_imm",
            "fn f() -> Byte:\n  b: Byte = 1\n  return b xor 300\nf()",
        ),
        (
            "xor_neg",
            "fn f() -> Byte:\n  b: Byte = 1\n  i: Int = -1\n  return b xor i\nf()",
        ),
        (
            "and_byte_int",
            "fn f() -> Byte:\n  b: Byte = 1\n  i: Int = 300\n  return b & i\nf()",
        ),
        (
            "and_imm",
            "fn f() -> Byte:\n  b: Byte = 1\n  return b & 300\nf()",
        ),
        (
            "or_byte_int",
            "fn f() -> Byte:\n  b: Byte = 1\n  i: Int = 300\n  return b | i\nf()",
        ),
        (
            "or_imm",
            "fn f() -> Byte:\n  b: Byte = 1\n  return b | 300\nf()",
        ),
        (
            "local_xor_local",
            "fn f() -> Byte:\n  b: Byte = 1\n  i: Int = 300\n  b = b xor i\n  return b\nf()",
        ),
        (
            "local_xor_imm",
            "fn f() -> Byte:\n  b: Byte = 1\n  b = b xor 300\n  return b\nf()",
        ),
    ];
    for (label, src) in cases {
        assert_vm_ast_err_contains(label, src, "Byte value out of range");
    }
    // In-range values continue to succeed identically in VM and AST.
    let ok = assert_vm_ast_eq(
        "byte_xor_in_range",
        "fn f() -> Byte:\n  b: Byte = 0x0f\n  i: Int = 0xf0\n  return b xor i\nf()",
    );
    assert_eq!(ok, Value::Byte(0xff));
}

// --- 3. Kimi:RT-4-16 & Q4:EXT-GW5-02: eager Range materialization cap ---

#[test]
fn rt_4_16_ext_gw5_02_huge_range_materialization_fails_cleanly() {
    assert_vm_ast_err_contains(
        "list_huge_range",
        "list(0..1000000000000)",
        "exceeds materialization limit",
    );
    assert_vm_ast_err_contains(
        "list_huge_range_inc",
        "list(0..=1000000000000)",
        "exceeds materialization limit",
    );
    assert_vm_ast_err_contains(
        "list_reversed_huge_range",
        "list(reversed(0..1000000000000))",
        "exceeds materialization limit",
    );
    assert_vm_ast_err_contains(
        "comp_huge_range",
        "[x | x in 0..1000000000000]",
        "exceeds materialization limit",
    );
    assert_vm_ast_err_contains(
        "range_fn_huge",
        "range(0, 1000000000000)",
        "exceeds limit",
    );
    let ok = assert_vm_ast_eq("list_small_range", "list(0..5)");
    assert_eq!(
        ok,
        Value::List((0..5).map(Value::Int).collect())
    );
}

// --- 4. Kimi:RT-4-24 & Kimi:RT-7-14: Bits(N) / Bytes(N) width cap ---

#[test]
fn rt_4_24_rt_7_14_bits_bytes_width_cap_prevents_wrap_and_oom() {
    let mut session = EvalSession::new(EvalOptions::default());
    let two_63_plus_8 = (1i128 << 63) + 8;
    let two_64 = 1i128 << 64;
    for bad in [
        -1i128,
        (dist::MAX_CONCRETE_BITS as i128) + 1,
        two_63_plus_8,
        two_64,
        two_64 + 8,
    ] {
        let mut m = std::collections::BTreeMap::new();
        m.insert("__type".to_string(), Value::Str("BitsDomain".to_string()));
        m.insert("width".to_string(), Value::Int(bad));
        let err = dist::sample_from_value(&Value::Map(m), &mut session)
            .expect_err(&format!("BitsDomain({bad}) must fail"));
        assert!(
            err.contains("width out of range"),
            "unexpected error for Bits({bad}): {err}"
        );
    }
    // Valid Bits(128) still samples 16 bytes.
    let mut m = std::collections::BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("BitsDomain".to_string()));
    m.insert("width".to_string(), Value::Int(128));
    match dist::sample_from_value(&Value::Map(m), &mut session).expect("Bits(128) must succeed") {
        Value::Bytes(bs) => assert_eq!(bs.len(), 16),
        other => panic!("expected Bytes(16), got {other:?}"),
    }
    // Domain constructors reject excessive/wrapping widths too.
    assert_vm_ast_err_contains(
        "bits_type_2_64",
        "Bits(18446744073709551616)",
        "width out of range",
    );
    assert_vm_ast_err_contains(
        "bytes_type_over_cap",
        "Bytes(200000)",
        "length out of range",
    );
}

// --- 5. Q3.8:EXT-GW5-24: len(Range) and str(Range) ---

#[test]
fn ext_gw5_24_len_and_str_on_ranges() {
    assert_eq!(assert_vm_ast_eq("len_excl", "len(0..5)"), Value::Int(5));
    assert_eq!(assert_vm_ast_eq("len_incl", "len(0..=3)"), Value::Int(4));
    assert_eq!(
        assert_vm_ast_eq("len_rev", "len(reversed(1..4))"),
        Value::Int(3)
    );
    assert_eq!(assert_vm_ast_eq("len_empty", "len(5..2)"), Value::Int(0));
    assert_eq!(assert_vm_ast_eq("len_empty_eq", "len(5..5)"), Value::Int(0));
    assert_eq!(assert_vm_ast_eq("len_single", "len(5..=5)"), Value::Int(1));
    assert_eq!(
        assert_vm_ast_eq("len_huge_o1", "len(0..1000000000000)"),
        Value::Int(1_000_000_000_000)
    );
    assert_eq!(
        assert_vm_ast_eq("str_excl", "str(0..5)"),
        Value::Str("0..5".to_string())
    );
    assert_eq!(
        assert_vm_ast_eq("str_incl", "str(0..=3)"),
        Value::Str("0..=3".to_string())
    );
    assert_eq!(
        assert_vm_ast_eq("str_rev", "str(reversed(1..4))"),
        Value::Str("reversed(1..4)".to_string())
    );
}

// --- 6. Kimi:RT-4-17 & Q3.8:EXT-GW5-18/19: big_o / vary guards ---

#[test]
fn rt_4_17_ext_gw5_18_19_bigo_vary_guards() {
    let rev_src = r#"
fn f(n: Int) -> Int:
  return n * n
bench "rev":
  big_o(f, vary = (n: 3..2))
"#;
    let err = run_benches(&parse_ok(rev_src), EvalOptions::default())
        .expect_err("reversed vary range must error instead of panicking");
    assert!(err.contains("empty or reversed"), "unexpected err: {err}");

    let rev_big_src = r#"
fn f(n: Int) -> Int:
  return n
bench "rev_big":
  big_o(f, vary = (n: 16..1))
"#;
    let err = run_benches(&parse_ok(rev_big_src), EvalOptions::default())
        .expect_err("16..1 vary range must error");
    assert!(err.contains("empty or reversed"), "unexpected err: {err}");

    let huge_src = r#"
fn f(n: Int) -> Int:
  return n
bench "huge":
  big_o(f, vary = (n: 1..1000000000))
"#;
    let err = run_benches(&parse_ok(huge_src), EvalOptions::default())
        .expect_err("huge vary range must error");
    assert!(err.contains("exceeds maximum"), "unexpected err: {err}");

    let bad_list_src = r#"
fn f(n: Int) -> Int:
  return n
bench "bad_list":
  big_o(f, vary = (n: ["a", "b"]))
"#;
    let err = run_benches(&parse_ok(bad_list_src), EvalOptions::default())
        .expect_err("non-integer vary list must error");
    assert!(err.contains("only integers"), "unexpected err: {err}");

    let ok_list_src = r#"
fn f(n: Int) -> Int:
  return n * n
bench "list_ok":
  big_o(f, vary = (n: [1, 1000]))
"#;
    let outcomes = run_benches(&parse_ok(ok_list_src), EvalOptions::default())
        .expect("integer vary list must succeed");
    assert_eq!(outcomes.len(), 1);
    assert!(
        outcomes[0].summary.contains("n=1000:"),
        "expected explicit sample n=1000 in summary, got: {}",
        outcomes[0].summary
    );
}

// --- 7. Q3.8:EXT-GW5-20: default IO sandbox ---

#[test]
fn ext_gw5_20_default_sandbox_blocks_reads_outside_base_dir() {
    let root = TempDir::new("sbx_root");
    let outside = TempDir::new("sbx_outside");
    let inside_file = root.path.join("local.csv");
    let outside_file = outside.path.join("secret.csv");
    fs::write(&inside_file, "a,b\n1,2\n").expect("write inside");
    fs::write(&outside_file, "secret,val\n").expect("write outside");

    let opts = EvalOptions {
        allow_io: true,
        base_dir: Some(root.path.display().to_string()),
        allow_io_dirs: Vec::new(),
        ..EvalOptions::default()
    };

    // Inside base_dir succeeds.
    let ok_ast = parse_ok(r#"io.read_csv("local.csv")"#);
    let rep = roast_file(&ok_ast, opts.clone()).expect("read inside base_dir must succeed");
    assert!(matches!(rep.last_value, Value::List(_)));

    // Absolute path outside base_dir is denied.
    let abs_outside = outside_file.display().to_string().replace('\\', "/");
    let abs_ast = parse_ok(&format!(r#"io.read_csv("{abs_outside}")"#));
    let err_abs = roast_file(&abs_ast, opts.clone())
        .expect_err("absolute path outside base_dir must be denied");
    assert!(err_abs.contains("sandbox error"), "unexpected err: {err_abs}");

    // Relative traversal outside base_dir is denied.
    let trav_ast = parse_ok(r#"io.read_csv("../sbx_outside_nope/secret.csv")"#);
    let err_trav = roast_file(&trav_ast, opts)
        .expect_err("traversal outside base_dir must be denied");
    assert!(err_trav.contains("sandbox error"), "unexpected err: {err_trav}");
}
