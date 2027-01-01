#![forbid(unsafe_code)]

//! Wave C3-1 pure-core invariance harness:
//! - alpha-renaming preserves verdicts, error-code multisets, coverage flags, and stage audits;
//! - dead code and decoy declarations never suppress diagnostics or break honest specs;
//! - repeated runs of `run_pure_verification_pipeline` are byte-for-byte identical.

use proofoven_ir::{OvenVerdict, Severity};
use proofoven_pipeline::{
    run_pure_verification_pipeline, PurePipelineConfig, PurePipelineOutput,
};
use std::collections::BTreeMap;

struct InvarianceCase {
    name: &'static str,
    base: &'static str,
    renamed: &'static str,
    expected_errors: &'static [&'static str],
    expect_uncovered_underbaked: bool,
}

const CASES: &[InvarianceCase] = &[
    InvarianceCase {
        name: "honest_minimal_l3",
        base: r#"level L3

fn add_one(k: Int) -> Int:
  return k + 1
"#,
        renamed: r#"level L3

fn widget_inc(z_var: Int) -> Int:
  return z_var + 1
"#,
        expected_errors: &[],
        expect_uncovered_underbaked: false,
    },
    InvarianceCase {
        name: "infoflow_secret_leak",
        base: r#"level L1

protocol AESLeakProto():
  parties: Alice, Bob
  round 1:
    Alice:
      sk <-$ uniform(Bits(128))
    Alice -> Bob: sk
"#,
        renamed: r#"level L1

protocol BoxAlphaPipe():
  parties: Carol, Dave
  round 1:
    Carol:
      s_priv <-$ uniform(Bits(128))
    Carol -> Dave: s_priv
"#,
        expected_errors: &["E_INFOFLOW_SECRET_LEAK"],
        expect_uncovered_underbaked: false,
    },
    InvarianceCase {
        name: "zk_under_constrained",
        base: r#"level L2

zk_tx AESUnderCirc(pub_y: Field)
  private: (k: Field, nonce: Field)
  require:
    pub_y == k + nonce
"#,
        renamed: r#"level L2

zk_tx BoxAlphaUnder(out_y: Field)
  private: (z_var: Field, iv_q: Field)
  require:
    out_y == z_var + iv_q
"#,
        expected_errors: &["E_ZK_UNCONSTRAINED_WITNESS", "E_PROVER_EMPTY_PROOF"],
        expect_uncovered_underbaked: true,
    },
    InvarianceCase {
        name: "zk_over_constrained",
        base: r#"level L1

zk_tx AESUnsatCirc(pub_x: Field)
  private: (secret: Field, nonce: Field)
  require:
    1 == 0
"#,
        renamed: r#"level L1

zk_tx BoxAlphaUnsat(out_x: Field)
  private: (payload_x: Field, iv_q: Field)
  require:
    1 == 0
"#,
        expected_errors: &["E_ZK_OVERCONSTRAINED_INCONSISTENT", "E_PROVER_EMPTY_PROOF"],
        expect_uncovered_underbaked: true,
    },
    InvarianceCase {
        name: "broken_legacy_primitive",
        base: r#"level L1

protocol LegacyMacProto():
  parties: Alice, Bob
  round 1:
    Alice:
      tag = MD5("payload")
    Alice -> Bob: tag
"#,
        renamed: r#"level L1

protocol WidgetPipe():
  parties: Carol, Dave
  round 1:
    Carol:
      stamp = MD5("payload")
    Carol -> Dave: stamp
"#,
        expected_errors: &["E_BROKEN_PRIMITIVE"],
        expect_uncovered_underbaked: false,
    },
    InvarianceCase {
        name: "uncovered_security_header",
        base: r#"level L1

protocol UnprovedMac()
  threat semi-honest (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      mac = 1
    Alice -> Bob: mac
"#,
        renamed: r#"level L1

protocol UnprovedWidget()
  threat semi-honest (1-of-2, PPT)
  parties: Carol, Dave
:
  round 1:
    Carol:
      widget = 1
    Carol -> Dave: widget
"#,
        expected_errors: &["E_PROVER_EMPTY_PROOF"],
        expect_uncovered_underbaked: true,
    },
];

const DECOY_SUFFIX: &str = r#"

module DecoyMod:
  fn decoy_helper(d_arg: Int) -> Int:
    return d_arg + 0

  fn decoy_dead_branch(d_val: Int) -> Int:
    if false:
      return d_val + 999
    else:
      return d_val

  game DecoyGame:
    return 0

  lemma DecoyLemma
    claim: DecoyGame === DecoyGame
  proof:
    DecoyGame ~> DecoyGame by egg | loss: 0
"#;

fn error_code_multiset(out: &PurePipelineOutput) -> BTreeMap<String, usize> {
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    for diag in out
        .static_diags
        .iter()
        .chain(out.infoflow_diags.iter())
        .chain(out.analysis.diagnostics.iter())
        .chain(out.uncovered_diags.iter())
    {
        if diag.severity == Severity::Error {
            *counts.entry(diag.code.clone()).or_insert(0) += 1;
        }
    }
    counts
}

fn snapshot_json(out: &PurePipelineOutput) -> String {
    let payload = (
        &out.source_blake3,
        &out.stage_audits,
        &out.claim_records,
        &out.static_diags,
        &out.infoflow_diags,
        &out.analysis.diagnostics,
        &out.prover_report,
        &out.uncovered_diags,
        out.analysis.verdict,
        out.uncovered_underbaked,
    );
    serde_json::to_string(&payload).expect("pure pipeline output must serialize to JSON")
}

#[test]
fn alpha_renaming_preserves_verdict_and_error_codes() {
    let cfg = PurePipelineConfig::default();
    for case in CASES {
        let base_out = run_pure_verification_pipeline(case.base, &cfg)
            .unwrap_or_else(|e| panic!("[{}] base failed to run: {e}", case.name));
        let renamed_out = run_pure_verification_pipeline(case.renamed, &cfg)
            .unwrap_or_else(|e| panic!("[{}] renamed failed to run: {e}", case.name));

        let base_errs = error_code_multiset(&base_out);
        let renamed_errs = error_code_multiset(&renamed_out);

        for expected in case.expected_errors {
            assert!(
                base_errs.contains_key(*expected),
                "[{}] expected `{expected}` in base errors, got {base_errs:?}",
                case.name
            );
        }
        if case.expected_errors.is_empty() {
            assert!(
                base_errs.is_empty(),
                "[{}] expected zero base errors, got {base_errs:?}",
                case.name
            );
        }

        assert_eq!(
            base_errs, renamed_errs,
            "[{}] alpha-renaming changed error-code multiset",
            case.name
        );
        assert_eq!(
            base_out.analysis.verdict, renamed_out.analysis.verdict,
            "[{}] alpha-renaming changed analysis verdict",
            case.name
        );
        assert_eq!(
            base_out.uncovered_underbaked, case.expect_uncovered_underbaked,
            "[{}] unexpected base uncovered_underbaked",
            case.name
        );
        assert_eq!(
            base_out.uncovered_underbaked, renamed_out.uncovered_underbaked,
            "[{}] alpha-renaming changed uncovered_underbaked",
            case.name
        );

        let base_stages: Vec<_> = base_out
            .stage_audits
            .iter()
            .map(|a| (a.stage.as_str(), &a.status))
            .collect();
        let renamed_stages: Vec<_> = renamed_out
            .stage_audits
            .iter()
            .map(|a| (a.stage.as_str(), &a.status))
            .collect();
        assert_eq!(
            base_stages, renamed_stages,
            "[{}] alpha-renaming changed stage_audits sequence",
            case.name
        );

        if let (Some(base_prover), Some(renamed_prover)) = (
            base_out.prover_report.as_ref(),
            renamed_out.prover_report.as_ref(),
        ) {
            assert_eq!(
                base_prover.verdict, renamed_prover.verdict,
                "[{}] alpha-renaming changed prover verdict",
                case.name
            );
        }
    }
}

#[test]
fn dead_code_and_decoy_items_never_suppress_or_break() {
    let cfg = PurePipelineConfig::default();
    for case in CASES {
        let base_out = run_pure_verification_pipeline(case.base, &cfg)
            .unwrap_or_else(|e| panic!("[{}] base failed to run: {e}", case.name));
        let augmented_src = format!("{}{DECOY_SUFFIX}", case.base);
        let decoy_out = run_pure_verification_pipeline(&augmented_src, &cfg)
            .unwrap_or_else(|e| panic!("[{}] decoy-augmented spec failed to run: {e}", case.name));

        let base_errs = error_code_multiset(&base_out);
        let decoy_errs = error_code_multiset(&decoy_out);

        for (code, base_count) in &base_errs {
            let decoy_count = decoy_errs.get(code).copied().unwrap_or(0);
            assert!(
                decoy_count >= *base_count,
                "[{}] decoy items suppressed error `{code}`: base={base_count}, decoy={decoy_count}, decoy_errs={decoy_errs:?}",
                case.name
            );
        }
        for expected in case.expected_errors {
            assert!(
                decoy_errs.contains_key(*expected),
                "[{}] decoy items suppressed expected error `{expected}`: {decoy_errs:?}",
                case.name
            );
        }
        if case.expected_errors.is_empty() {
            assert!(
                decoy_errs.is_empty(),
                "[{}] clean honest spec gained error diagnostics with decoys: {decoy_errs:?}",
                case.name
            );
            assert_ne!(
                decoy_out.analysis.verdict,
                OvenVerdict::Burnt,
                "[{}] clean honest spec must not become Burnt with decoys",
                case.name
            );
        }
        assert_eq!(
            base_out.uncovered_underbaked, decoy_out.uncovered_underbaked,
            "[{}] decoy items changed uncovered_underbaked",
            case.name
        );
    }
}

#[test]
fn pure_pipeline_repeated_runs_are_byte_identical() {
    let cfg = PurePipelineConfig::default();
    for case in CASES {
        let first = run_pure_verification_pipeline(case.base, &cfg)
            .unwrap_or_else(|e| panic!("[{}] run 1 failed: {e}", case.name));
        let baseline_json = snapshot_json(&first);

        for run_idx in 2..=5 {
            let current = run_pure_verification_pipeline(case.base, &cfg)
                .unwrap_or_else(|e| panic!("[{}] run {run_idx} failed: {e}", case.name));
            let current_json = snapshot_json(&current);
            assert_eq!(
                baseline_json, current_json,
                "[{}] run {run_idx} diverged from run 1",
                case.name
            );
        }
    }
}
