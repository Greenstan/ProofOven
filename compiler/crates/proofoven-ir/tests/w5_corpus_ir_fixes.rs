//! Focused regression tests for Spec 17 Wave W5-D IR/static-check fixes
//! (`W6-J-03`, `W6-J-04`, `W6-K-01`, `W6-K-04`, `W6-K-05`, `W6-K-07`, `W6-K-08`,
//!  `W6-K-10`, `W6-K-11`, `W6-K-12`, `W6-K-14`, `W6-K-15`, `W6-K-16`).

use proofoven_ir::diag::{DiagnosticEnvelope, Severity};
use proofoven_ir::lower_and_check;
use proofoven_syntax::parse;

fn check_src(src: &str) -> Vec<DiagnosticEnvelope> {
    let ast = parse(src).unwrap_or_else(|e| panic!("unexpected parse error for:\n{src}\n{e:#?}"));
    lower_and_check(ast).diagnostics
}

fn error_codes(diags: &[DiagnosticEnvelope]) -> Vec<&str> {
    diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.code.as_str())
        .collect()
}

fn assert_has_error(src: &str, expected_code: &str, expected_substr: &str) {
    let diags = check_src(src);
    let hit = diags.iter().any(|d| {
        d.severity == Severity::Error
            && d.code == expected_code
            && d.message.contains(expected_substr)
    });
    assert!(
        hit,
        "expected error ({expected_code}, containing {expected_substr:?}) for:\n{src}\ngot: {diags:#?}"
    );
}

#[test]
fn w6_j_03_k_12_break_and_continue_outside_loop_rejected() {
    for src in [
        "level L1\nfn f() -> Int:\n  break 1\n",
        "level L1\nbreak\n",
        "level L1\nfn f():\n  continue\n",
        "level L1\nfn f() -> Int:\n  break\n  return 0\n",
        "level L1\nfn f() -> Int:\n  continue\n  return 0\n",
        "level L1\nfn f():\n  loop:\n    g = () =>:\n      break\n",
    ] {
        let diags = check_src(src);
        assert!(
            !error_codes(&diags).is_empty(),
            "expected error for break/continue outside loop:\n{src}\ngot: {diags:#?}"
        );
    }

    let ok = check_src(
        "level L1\nfn f() -> Int:\n  loop:\n    if true:\n      continue\n    break 1\n",
    );
    assert!(error_codes(&ok).is_empty(), "unexpected errors: {ok:#?}");
}

#[test]
fn w6_j_04_top_level_return_rejected() {
    assert_has_error("level L1\nreturn 7\n", "E_TYPE_MISMATCH", "`return`");
    let ok = check_src("level L1\nfn f() -> Int:\n  return 7\n");
    assert!(error_codes(&ok).is_empty(), "unexpected errors: {ok:#?}");
}

#[test]
fn w6_k_01_top_level_scheme_alias_checks_cleanly() {
    let ok = check_src(
        "level L1\nscheme BaseSym:\n  fn id(x: Int) -> Int:\n    return x\nscheme SymAlias = BaseSym\n",
    );
    assert!(error_codes(&ok).is_empty(), "unexpected errors: {ok:#?}");
}

#[test]
fn rt_w5_11_scheme_alias_target_validation() {
    // Ordinary `fn` (called or bare) must NOT be accepted as a top-level or module-level scheme alias.
    assert_has_error(
        "level L1\nfn not_a_scheme(x: Int) -> Int:\n  return x\nscheme Alias = not_a_scheme(1)\n",
        "E_TYPE_MISMATCH",
        "scheme alias 'Alias'",
    );
    assert_has_error(
        "level L1\nfn not_a_scheme(x: Int) -> Int:\n  return x\nscheme Alias = not_a_scheme\n",
        "E_TYPE_MISMATCH",
        "scheme alias 'Alias'",
    );
    assert_has_error(
        "level L1\nmodule M:\n  fn helper(x: Int) -> Int:\n    return x\n  scheme Bad = helper(1)\n",
        "E_TYPE_MISMATCH",
        "scheme alias 'Bad'",
    );
    // Declared scheme alias, chained alias, algebra, sbox, and stdlib scheme/primitive all pass.
    let ok = check_src(
        "level L1\n\
         scheme BaseSym:\n  fn id(x: Int) -> Int:\n    return x\n\
         scheme SymAlias = BaseSym\n\
         scheme ChainedAlias = SymAlias\n\
         algebra G = Ristretto255\n\
         scheme AlgAlias = G\n\
         sbox Tiny(x: Bits(2)) -> Bits(2) = [0, 1, 2, 3]\n\
         scheme SboxAlias = Tiny\n\
         scheme StdAlias = AES_GCM\n",
    );
    assert!(error_codes(&ok).is_empty(), "unexpected errors: {ok:#?}");
    // Scheme-body derived members like `n = 128` and `decrypt = encrypt^-1` remain untouched.
    let ok_member = check_src(
        "level L1\nscheme ToySym is SymEnc:\n  n = 128\n  keygen() -> Int:\n    k <-$ uniform(0..256)\n    return k\n  encrypt(k: Int, m: Int) -> Int:\n    return (m + k) % 256\n  decrypt = encrypt^-1\n",
    );
    assert!(
        error_codes(&ok_member).is_empty(),
        "unexpected errors for scheme-body members: {ok_member:#?}"
    );
}

#[test]
fn w6_k_04_secparam_bad_values_rejected() {
    assert_has_error(
        "level L1\nsecparam lambda = \"oops\"\n",
        "E_TYPE_MISMATCH",
        "positive integer",
    );
    assert_has_error(
        "level L1\nsecparam lambda = -16\n",
        "E_TYPE_MISMATCH",
        "positive integer",
    );
    assert_has_error(
        "level L1\nsecparam lambda = 0\n",
        "E_TYPE_MISMATCH",
        "positive integer",
    );
    let ok = check_src("level L1\nsecparam lambda = 128\n");
    assert!(error_codes(&ok).is_empty(), "unexpected errors: {ok:#?}");
}

#[test]
fn w6_k_05_type_alias_unknown_target_rejected() {
    assert_has_error(
        "level L1\ntype BadRef = NoSuchTypeXYZ\n",
        "E_NAME_UNDEFINED",
        "NoSuchTypeXYZ",
    );
    let ok = check_src(
        "level L1\ntype Word32 = Bits(32)\nstruct Pair:\n  a: Int\ntype PairAlias = Pair\n",
    );
    assert!(error_codes(&ok).is_empty(), "unexpected errors: {ok:#?}");
}

#[test]
fn w6_k_07_algebra_unknown_curve_rejected() {
    assert_has_error(
        "level L1\nalgebra G = UnknownCurveXYZ\n",
        "E_NAME_UNDEFINED",
        "UnknownCurveXYZ",
    );
    let ok = check_src(
        "level L1\nalgebra G_Plain = Ristretto255\nalgebra H : PrimeOrderGroup(128)\n",
    );
    assert!(error_codes(&ok).is_empty(), "unexpected errors: {ok:#?}");
}

#[test]
fn w6_k_08_sbox_table_len_mismatch_rejected() {
    assert_has_error(
        "level L1\nsbox Tiny(x: Byte) -> Byte = [0, 1, 2]\n",
        "E_TYPE_MISMATCH",
        "requires 256 entries",
    );
    assert_has_error(
        "level L1\nsbox Nibble(x: Bits(4)) -> Bits(4) = [0, 1, 2]\n",
        "E_TYPE_MISMATCH",
        "requires 16 entries",
    );
    let ok = check_src(
        "level L1\nsbox TinyOk(x: Bits(2)) -> Bits(2) = [0, 1, 2, 3]\n",
    );
    assert!(error_codes(&ok).is_empty(), "unexpected errors: {ok:#?}");
}

#[test]
fn w6_k_10_output_undefined_symbol_rejected() {
    assert_has_error(
        "level L1\nprotocol P:\n  round 1:\n    A:\n      output missing_sym_xyz\n",
        "E_NAME_UNDEFINED",
        "missing_sym_xyz",
    );
    let ok = check_src(
        "level L1\nprotocol P:\n  round 1:\n    A:\n      x = 42\n      output x\n",
    );
    assert!(error_codes(&ok).is_empty(), "unexpected errors: {ok:#?}");
}

#[test]
fn w6_k_11_leak_undefined_symbol_rejected() {
    assert_has_error(
        "level L1\nfunctionality F:\n  parties: A\n  on input(A, Go(x)):\n    leak(no_such_leak_sym)\n",
        "E_NAME_UNDEFINED",
        "no_such_leak_sym",
    );
    let ok = check_src(
        "level L1\nfunctionality F:\n  parties: A\n  leakage: sz: Nat\n  on input(A, Go(x)):\n    leak(sz = |x|)\n",
    );
    assert!(error_codes(&ok).is_empty(), "unexpected errors: {ok:#?}");
}

#[test]
fn w6_k_14_step_round_undefined_rejected() {
    assert_has_error(
        "level L1\nprotocol P:\n  round 1:\n    A: output 1\nscenario \"s\" for P:\n  step round missing_r\n",
        "E_NAME_UNDEFINED",
        "missing_r",
    );
    let ok = check_src(
        "level L1\nprotocol P:\n  round 1:\n    A: output 1\nscenario \"s\" for P:\n  for r in 1..=1:\n    step round r\n",
    );
    assert!(error_codes(&ok).is_empty(), "unexpected errors: {ok:#?}");
}

#[test]
fn w6_k_15_bench_undefined_symbols_rejected() {
    assert_has_error(
        "level L1\nbench \"b\":\n  time(no_such_time_fn())\n",
        "E_NAME_UNDEFINED",
        "no_such_time_fn",
    );
    assert_has_error(
        "level L1\nbench \"b\":\n  plot(xs = no_such_xs, ys = [1, 2])\n",
        "E_NAME_UNDEFINED",
        "no_such_xs",
    );
    let ok = check_src(
        "level L1\nfn f(n: Int) -> Int:\n  return n + 1\nbench \"b\":\n  time(f(1), iters = 2, device = cpu)\n  big_o(f, vary = (n: 1..8))\n  plot(xs = [1, 2], ys = [2, 3])\n",
    );
    assert!(error_codes(&ok).is_empty(), "unexpected errors: {ok:#?}");
}

#[test]
fn w6_k_16_protocol_state_undefined_initializer_rejected() {
    assert_has_error(
        "level L1\nprotocol P:\n  state: x = no_such_init_xyz\n  round 1:\n    A: output 1\n",
        "E_NAME_UNDEFINED",
        "no_such_init_xyz",
    );
    let ok = check_src(
        "level L1\nprotocol P:\n  state: x = 0\n  round 1:\n    A: output x\n",
    );
    assert!(error_codes(&ok).is_empty(), "unexpected errors: {ok:#?}");
}

#[test]
fn w5_d_sweep_all_tracked_w6_j_and_k_corpus_cases() {
    let manifest_dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir
        .ancestors()
        .nth(3)
        .expect("repo root")
        .to_path_buf();

    let mut checked = 0usize;
    let mut mismatches = Vec::new();
    for dir_name in ["J_lang_syntax", "K_lang_decls"] {
        let dir = repo_root
            .join("specs/17-verified-reliability/corpus")
            .join(dir_name);
        let mut entries: Vec<_> = std::fs::read_dir(&dir)
            .unwrap_or_else(|e| panic!("read {}: {e}", dir.display()))
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| {
                p.file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n.ends_with(".expect.toml"))
            })
            .collect();
        entries.sort();

        for expect_path in entries {
            let meta = std::fs::read_to_string(&expect_path).unwrap();
            let is_tracked = meta.contains("tracked_bug = \"W6-");
            let is_illformed = meta.contains("expected_verdict = \"MODEL-ILLFORMED\"");
            let is_ok = meta.contains("expected_verdict = \"OK\"");
            if !is_tracked && !is_ok {
                continue;
            }
            let oven_name = expect_path
                .file_name()
                .unwrap()
                .to_str()
                .unwrap()
                .trim_end_matches(".expect.toml");
            let oven_path = dir.join(format!("{oven_name}.oven"));
            if !oven_path.exists() {
                continue;
            }
            let src = std::fs::read_to_string(&oven_path).unwrap();
            let has_error = match parse(&src) {
                Err(_) => true,
                Ok(ast) => lower_and_check(ast)
                    .diagnostics
                    .iter()
                    .any(|d| d.severity == Severity::Error),
            };
            checked += 1;
            if is_illformed && !has_error {
                mismatches.push(format!("{dir_name}/{oven_name}: expected MODEL-ILLFORMED (error), got OK"));
            } else if is_ok && has_error {
                let detail = match parse(&src) {
                    Err(e) => format!("parse errs: {:?}", e.iter().map(|x| &x.message).collect::<Vec<_>>()),
                    Ok(ast) => format!(
                        "check errs: {:?}",
                        lower_and_check(ast)
                            .diagnostics
                            .into_iter()
                            .filter(|d| d.severity == Severity::Error)
                            .map(|d| (d.code, d.message))
                            .collect::<Vec<_>>()
                    ),
                };
                mismatches.push(format!("{dir_name}/{oven_name}: expected OK, got error ({detail})"));
            }
        }
    }

    assert!(checked >= 46, "expected >= 46 corpus cases checked, got {checked}");
    assert!(
        mismatches.is_empty(),
        "W5-D corpus sweep mismatches ({}/{}):\n{}",
        mismatches.len(),
        checked,
        mismatches.join("\n")
    );
}
