use proofoven_eval::{eval_expr, roast_file, run_sweep, EvalOptions, Value};
use proofoven_syntax::parse;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("proofoven_eval_{prefix}_{pid}_{id}"));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }

    fn write(&self, rel: &str, content: &str) -> PathBuf {
        let full = self.path.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).expect("create parent dirs");
        }
        fs::write(&full, content).expect("write temp file");
        full
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn parse_ok(src: &str) -> proofoven_syntax::SourceFile {
    parse(src).unwrap_or_else(|errs| panic!("parse errors: {errs:?}"))
}

fn parse_single_expr(src: &str) -> proofoven_syntax::Spanned<proofoven_syntax::Expr> {
    let f = parse_ok(src);
    match &f.items[0].node {
        proofoven_syntax::TopDecl::Stmt(proofoven_syntax::Stmt::Expr(e)) => e.clone(),
        other => panic!("expected expr stmt, got {other:?}"),
    }
}

#[test]
fn test_multifile_import_namespace_alias_group_and_transitive() {
    let dir = TempDir::new("imports");
    dir.write(
        "helper.oven",
        r#"
const SECRET_CONST = 19
fn double_it(x: Int) -> Int:
  return x * 2
fn add_secret(x: Int) -> Int:
  return x + SECRET_CONST
"#,
    );
    dir.write(
        "sub/mod_a/mod.oven",
        r#"
import leaf
fn triple_plus_leaf(x: Int) -> Int:
  return x * 3 + leaf.LEAF_VAL
"#,
    );
    dir.write(
        "sub/mod_a/leaf.oven",
        r#"
const LEAF_VAL = 7
"#,
    );
    let main_src = r#"
import helper
import sub.mod_a as m
import helper.{double_it, SECRET_CONST}

a = helper.add_secret(1)
b = m.triple_plus_leaf(4)
c = double_it(5) + SECRET_CONST
(a, b, c)
"#;
    let ast = parse_ok(main_src);
    let mut opts = EvalOptions::default();
    opts.base_dir = Some(dir.path.to_string_lossy().into_owned());
    let report = roast_file(&ast, opts).expect("multifile roast_file failed");
    assert_eq!(
        report.last_value,
        Value::Tuple(vec![Value::Int(20), Value::Int(19), Value::Int(29)])
    );
}

#[test]
fn test_multifile_import_search_dirs_and_missing_symbol_error() {
    let main_dir = TempDir::new("search_main");
    let lib_dir = TempDir::new("search_lib");
    lib_dir.write(
        "math_helpers.oven",
        r#"
const MOD_P = 7
fn add_mod(x: Int, y: Int) -> Int:
  return (x + y) % MOD_P
fn mul_mod(x: Int, y: Int) -> Int:
  return (x * y) % MOD_P
"#,
    );

    let ok_ast = parse_ok(
        r#"
import math_helpers.{add_mod, mul_mod}
(add_mod(5, 4), mul_mod(3, 5))
"#,
    );
    let mut opts = EvalOptions::default();
    opts.base_dir = Some(main_dir.path.to_string_lossy().into_owned());
    opts.search_dirs = vec![lib_dir.path.to_string_lossy().into_owned()];
    let report = roast_file(&ok_ast, opts.clone()).expect("search_dirs import failed");
    assert_eq!(
        report.last_value,
        Value::Tuple(vec![Value::Int(2), Value::Int(1)])
    );

    let bad_ast = parse_ok("import math_helpers.{does_not_exist}\n");
    let err = roast_file(&bad_ast, opts).unwrap_err();
    assert!(
        err.contains("does_not_exist"),
        "expected missing symbol error, got: {err}"
    );
}

#[test]
fn test_multifile_import_diamond_loads_once_and_no_fn_collision() {
    let dir = TempDir::new("diamond");
    dir.write(
        "d.oven",
        r#"
print("loaded_d")
fn val() -> Int:
  return 10
"#,
    );
    dir.write(
        "b.oven",
        r#"
import d
fn get() -> Int:
  return d.val() + 1
"#,
    );
    dir.write(
        "c.oven",
        r#"
import d
fn get() -> Int:
  return d.val() + 2
"#,
    );
    let ast = parse_ok(
        r#"
import b
import c
(b.get(), c.get())
"#,
    );
    let mut opts = EvalOptions::default();
    opts.base_dir = Some(dir.path.to_string_lossy().into_owned());
    let report = roast_file(&ast, opts).expect("diamond import failed");
    assert_eq!(
        report.last_value,
        Value::Tuple(vec![Value::Int(11), Value::Int(12)])
    );
    assert_eq!(
        report.prints.iter().filter(|s| s.as_str() == "loaded_d").count(),
        1,
        "diamond dependency d.oven should execute exactly once, prints={:?}",
        report.prints
    );
}

#[test]
fn test_multifile_circular_import_detected() {
    let dir = TempDir::new("cycle");
    dir.write(
        "a.oven",
        r#"
import b
fn fa() -> Int:
  return 1
"#,
    );
    dir.write(
        "b.oven",
        r#"
import a
fn fb() -> Int:
  return 2
"#,
    );
    let ast = parse_ok("import a\na.fa()\n");
    let mut opts = EvalOptions::default();
    opts.base_dir = Some(dir.path.to_string_lossy().into_owned());
    let err = roast_file(&ast, opts).unwrap_err();
    assert!(
        err.to_ascii_lowercase().contains("circular import"),
        "expected circular import error, got: {err}"
    );
}

#[test]
fn test_allow_io_dirs_sandbox_allows_inside_and_rejects_outside_and_traversal() {
    let root = TempDir::new("sandbox");
    let allowed_dir = root.path.join("allowed");
    let secret_dir = root.path.join("secret");
    fs::create_dir_all(&allowed_dir).unwrap();
    fs::create_dir_all(&secret_dir).unwrap();
    fs::write(allowed_dir.join("ok.json"), r#"{"status": "ok", "n": 42}"#).unwrap();
    fs::write(allowed_dir.join("rows.csv"), "a,b\n1,2\n").unwrap();
    fs::write(allowed_dir.join("vecs.hex"), "deadbeef\n# comment\ncafebabe\n").unwrap();
    fs::write(secret_dir.join("nope.json"), r#"{"secret": true}"#).unwrap();

    // Allowed sibling directory with similar prefix must still be rejected
    let evil_prefix_dir = root.path.join("allowed_evil");
    fs::create_dir_all(&evil_prefix_dir).unwrap();
    fs::write(evil_prefix_dir.join("nope.json"), r#"{"evil": true}"#).unwrap();

    let mut opts = EvalOptions::default();
    opts.base_dir = Some(root.path.to_string_lossy().into_owned());
    opts.allow_io_dirs = vec!["allowed".to_string()];

    let ok_json = eval_expr(None, &parse_single_expr(r#"io.read_json("allowed/ok.json")"#), opts.clone())
        .expect("reading inside allow_io_dirs must succeed");
    match ok_json.last_value {
        Value::Map(m) => {
            assert_eq!(m.get("status"), Some(&Value::Str("ok".to_string())));
            assert_eq!(m.get("n"), Some(&Value::Int(42)));
        }
        other => panic!("expected Map, got {other:?}"),
    }

    let ok_csv = eval_expr(None, &parse_single_expr(r#"io.read_csv("allowed/rows.csv")"#), opts.clone())
        .expect("csv inside allow_io_dirs must succeed");
    assert!(matches!(ok_csv.last_value, Value::List(ref r) if r.len() == 2));

    let ok_hex = eval_expr(None, &parse_single_expr(r#"io.read_hex_lines("allowed/vecs.hex")"#), opts.clone())
        .expect("hex lines inside allow_io_dirs must succeed");
    assert!(matches!(ok_hex.last_value, Value::List(ref r) if r.len() == 2));

    // Direct outside path
    let err_outside = eval_expr(None, &parse_single_expr(r#"io.read_json("secret/nope.json")"#), opts.clone())
        .unwrap_err();
    assert!(
        err_outside.contains("sandbox error") && err_outside.contains("allow_io_dirs"),
        "unexpected error: {err_outside}"
    );

    // Path traversal using ../
    let err_trav = eval_expr(
        None,
        &parse_single_expr(r#"io.read_json("allowed/../secret/nope.json")"#),
        opts.clone(),
    )
    .unwrap_err();
    assert!(
        err_trav.contains("sandbox error") && err_trav.contains("allow_io_dirs"),
        "unexpected traversal error: {err_trav}"
    );

    // Sibling prefix collision (/allowed_evil vs /allowed)
    let err_prefix = eval_expr(
        None,
        &parse_single_expr(r#"io.read_csv("allowed_evil/nope.json")"#),
        opts.clone(),
    )
    .unwrap_err();
    assert!(
        err_prefix.contains("sandbox error") && err_prefix.contains("allow_io_dirs"),
        "unexpected prefix error: {err_prefix}"
    );

    // allow_io = false still rejects even inside allow_io_dirs
    opts.allow_io = false;
    let err_disabled = eval_expr(
        None,
        &parse_single_expr(r#"io.read_hex_lines("allowed/vecs.hex")"#),
        opts,
    )
    .unwrap_err();
    assert!(err_disabled.contains("allow_io is false"), "unexpected: {err_disabled}");
}

#[test]
fn test_scenario_filter_and_input_override_and_sweep() {
    let src = r#"
protocol EchoSecret():
  round 1:
    P:
      r <-$ uniform(0..1000)
      pub_val = sk + 1
      output pub_val

module Suite:
  scenario "s_alpha" for EchoSecret():
    inputs:
      P.sk = 10
    parties: P honest
    step round 1
    expect: no_abort

  scenario "s_beta" for EchoSecret():
    inputs:
      P.sk = 99
    parties: P honest
    step round 1
    expect: no_abort
"#;
    let ast = parse_ok(src);

    // Select s_alpha (inside Module)
    let mut opts = EvalOptions::default();
    opts.scenario_filter = Some("s_alpha".to_string());
    let rep = roast_file(&ast, opts).expect("s_alpha failed");
    assert_eq!(rep.party_views["P"].inputs.get("sk"), Some(&"10".to_string()));
    assert_eq!(rep.party_views["P"].outputs, vec!["11".to_string()]);

    // Select s_beta with input override P.sk=42
    let mut opts_ov = EvalOptions::default();
    opts_ov.scenario_filter = Some("s_beta".to_string());
    opts_ov.input_overrides.insert("P.sk".to_string(), "42".to_string());
    let rep_ov = roast_file(&ast, opts_ov).expect("s_beta override failed");
    assert_eq!(rep_ov.party_views["P"].inputs.get("sk"), Some(&"42".to_string()));
    assert_eq!(rep_ov.party_views["P"].outputs, vec!["43".to_string()]);

    // Nonexistent scenario returns error
    let mut opts_missing = EvalOptions::default();
    opts_missing.scenario_filter = Some("does_not_exist".to_string());
    let err = roast_file(&ast, opts_missing).unwrap_err();
    assert!(err.contains("does_not_exist"), "unexpected error: {err}");

    // Sweep honors scenario_filter
    let mut opts_sweep = EvalOptions::default();
    opts_sweep.scenario_filter = Some("s_alpha".to_string());
    let sw = run_sweep(&ast, None, 16, opts_sweep).expect("sweep scenario_filter failed");
    assert_eq!(sw.runs, 16);
    assert_eq!(sw.passed, 16);

    let mut opts_sweep_bad = EvalOptions::default();
    opts_sweep_bad.scenario_filter = Some("missing_sc".to_string());
    assert!(run_sweep(&ast, None, 4, opts_sweep_bad).is_err());
}

#[test]
fn test_gen_override_and_random_inputs_determinism() {
    let src = r#"
fn gen_fn(r: Int) -> Int:
  return r * 100 + 7

protocol ShapeEcho():
  round 1:
    P:
      res_tuple = (sk, tag, items, elems)
      output res_tuple

scenario "shape_sc" for ShapeEcho() [seed = 0x1234]:
  inputs:
    P.sk = 5
    P.tag = 0x01020304:32
    P.items = [1, 2, 3]
    P.elems = {10, 20, 30, 40}
  parties: P honest
  step round 1
  expect: no_abort
"#;
    let ast = parse_ok(src);

    // gen_override drives inputs via gen_fn(r)
    let mut opts_gen = EvalOptions::default();
    opts_gen.scenario_filter = Some("shape_sc".to_string());
    opts_gen.gen_override = Some("gen_fn".to_string());
    let rep_gen = roast_file(&ast, opts_gen).expect("gen_override failed");
    assert_eq!(rep_gen.party_views["P"].inputs.get("sk"), Some(&"107".to_string()));
    assert_eq!(rep_gen.party_views["P"].inputs.get("tag"), Some(&"207".to_string()));
    assert_eq!(rep_gen.party_views["P"].inputs.get("items"), Some(&"307".to_string()));
    assert_eq!(rep_gen.party_views["P"].inputs.get("elems"), Some(&"407".to_string()));

    // random_inputs: same seed -> identical; different seed -> different; preserves shapes
    let mut o1 = EvalOptions::default();
    o1.scenario_filter = Some("shape_sc".to_string());
    o1.random_inputs = true;
    o1.seed = 777;
    let r1 = roast_file(&ast, o1.clone()).expect("rand run 1");
    let r1_again = roast_file(&ast, o1).expect("rand run 1 repeat");
    assert_eq!(r1.party_views["P"].inputs, r1_again.party_views["P"].inputs);

    let mut o2 = EvalOptions::default();
    o2.scenario_filter = Some("shape_sc".to_string());
    o2.random_inputs = true;
    o2.seed = 888;
    let r2 = roast_file(&ast, o2).expect("rand run 2");
    assert_ne!(r1.party_views["P"].inputs, r2.party_views["P"].inputs);

    // Check output shape preservation on r1
    let pv_out = &r1.party_views["P"].outputs[0];
    assert_ne!(pv_out, "(5, 0x01020304, [1, 2, 3], {10, 20, 30, 40})");
    if let Value::Map(top) = &r1.last_value {
        if let Some(Value::Map(pmap)) = top.get("P") {
            match pmap.get("output") {
                Some(Value::Tuple(parts)) => {
                    assert_eq!(parts.len(), 4);
                    match &parts[0] {
                        // EV-03: random ints use the full Int domain, not a 4-digit shrink.
                        Value::Int(n) => assert!(*n >= 0 && *n > 9_999, "unexpected int {n}"),
                        other => panic!("expected Int, got {other:?}"),
                    }
                    match &parts[1] {
                        Value::Bits { width, bytes } => {
                            assert_eq!(*width, 32);
                            assert_eq!(bytes.len(), 4);
                        }
                        other => panic!("expected Bits(32), got {other:?}"),
                    }
                    match &parts[2] {
                        Value::List(xs) => assert_eq!(xs.len(), 3),
                        other => panic!("expected List(3), got {other:?}"),
                    }
                    match &parts[3] {
                        Value::Set(xs) => assert_eq!(xs.len(), 4),
                        other => panic!("expected Set(4), got {other:?}"),
                    }
                }
                other => panic!("expected Tuple output, got {other:?}"),
            }
        } else {
            panic!("missing P map");
        }
    } else {
        panic!("expected Map result");
    }
}

#[test]
fn test_redact_secrets_masks_sensitive_fields_and_preserves_public() {
    let src = r#"
protocol SecretDemo():
  round 1:
    P:
      nonce <-$ uniform(100000..999999)
      leak(sk = sk, pk = pk, nonce = nonce)
      pub_out = pk + 1
      output pub_out

scenario "redact_sc" for SecretDemo():
  inputs:
    P.sk = 987654321
    P.pk = 111
    P.session_key = 555666
    P.secret_val = 4242
    P.priv_exp = 777888
    P.public_id = 333
  parties: P honest
  step round 1
  expect: no_abort
"#;
    let ast = parse_ok(src);

    let mut opts = EvalOptions::default();
    opts.scenario_filter = Some("redact_sc".to_string());
    opts.redact_secrets = true;
    let rep = roast_file(&ast, opts).expect("redact_sc failed");

    let pv = &rep.party_views["P"];
    assert_eq!(pv.inputs.get("sk"), Some(&"<REDACTED>".to_string()));
    assert_eq!(pv.inputs.get("session_key"), Some(&"<REDACTED>".to_string()));
    assert_eq!(pv.inputs.get("secret_val"), Some(&"<REDACTED>".to_string()));
    assert_eq!(pv.inputs.get("priv_exp"), Some(&"<REDACTED>".to_string()));
    // Public fields and outputs must be preserved
    assert_eq!(pv.inputs.get("pk"), Some(&"111".to_string()));
    assert_eq!(pv.inputs.get("public_id"), Some(&"333".to_string()));
    assert_eq!(pv.outputs, vec!["112".to_string()]);
    // Coins must be redacted
    assert!(!pv.coins.is_empty());
    for (_label, cval) in &pv.coins {
        assert_eq!(cval, "<REDACTED>");
    }
    // State snapshots must redact secret keys
    for (_round, snap) in &pv.state_snapshots {
        assert_eq!(snap.get("sk"), Some(&"<REDACTED>".to_string()));
        assert_eq!(snap.get("nonce"), Some(&"<REDACTED>".to_string()));
        assert_eq!(snap.get("pk"), Some(&"111".to_string()));
    }
    // Trace leak event must redact sk and nonce, keep pk
    let leak_ev = rep.trace.iter().find(|e| e.kind == "leak").expect("leak trace");
    assert!(leak_ev.detail.contains("sk=<REDACTED>"), "detail={}", leak_ev.detail);
    assert!(leak_ev.detail.contains("nonce=<REDACTED>"), "detail={}", leak_ev.detail);
    assert!(leak_ev.detail.contains("pk=111"), "detail={}", leak_ev.detail);
    // PartyViewVal embedded inside last_value must also be redacted
    if let Value::Map(top) = &rep.last_value {
        if let Some(Value::Map(views)) = top.get("views") {
            if let Some(Value::PartyViewVal(epv)) = views.get("P") {
                assert_eq!(epv.inputs.get("sk"), Some(&"<REDACTED>".to_string()));
                assert_eq!(epv.inputs.get("pk"), Some(&"111".to_string()));
            } else {
                panic!("missing views.P PartyViewVal");
            }
        } else {
            panic!("missing views map");
        }
    }
}
