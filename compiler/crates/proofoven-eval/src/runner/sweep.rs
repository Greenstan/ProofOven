use crate::eval::EvalSession;
use crate::value::{EvalOptions, SweepReport, Value};
use proofoven_syntax::{Expr, SourceFile, Spanned};
#[cfg(feature = "parallel")]
use rayon::prelude::*;
use web_time::Instant;

pub fn execute_sweep(
    ast: &SourceFile,
    expr: Option<&Spanned<Expr>>,
    runs: usize,
    opts: EvalOptions,
) -> Result<SweepReport, String> {
    let mut template = EvalSession::new(opts.clone());
    template.load_file(ast)?;
    let selected_scenario = if expr.is_none() {
        if let Some(target_name) = opts.scenario_filter.as_deref() {
            let sc = template
                .scenarios
                .iter()
                .find(|s| s.name == target_name)
                .cloned()
                .ok_or_else(|| {
                    let available: Vec<&str> =
                        template.scenarios.iter().map(|s| s.name.as_str()).collect();
                    format!(
                        "scenario '{target_name}' not found (available: [{}])",
                        available.join(", ")
                    )
                })?;
            Some(sc)
        } else {
            template.scenarios.first().cloned()
        }
    } else {
        None
    };
    if expr.is_none() && selected_scenario.is_none() {
        return Err(
            "sweep requires a target: provide `--expr <Bool predicate>` or declare/select a `scenario` block"
                .to_string(),
        );
    }
    if let Some(e) = expr {
        let mut probe = template.fork_with_seed(opts.seed);
        probe.reset_step_budget();
        match probe.eval_expr(e) {
            Ok(Value::Bool(_)) => {}
            Ok(other) => {
                return Err(format!(
                    "sweep `--expr` must evaluate to Bool, got {}",
                    other.type_name()
                ));
            }
            Err(err) => {
                return Err(format!("sweep `--expr` evaluation failed: {err}"));
            }
        }
    }
    let t0 = Instant::now();
    #[cfg(feature = "parallel")]
    let results: Vec<(bool, u64)> = (0..runs)
        .into_par_iter()
        .map_init(
            || template.fork_with_seed(opts.seed),
            |s, i| {
                let seed = opts
                    .seed
                    .wrapping_add((i as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
                s.reset_for_trial(seed);
                let before = s.op_count;
                let ok = if let Some(e) = expr {
                    matches!(s.eval_expr(e), Ok(Value::Bool(true)))
                } else if let Some(ref sc) = selected_scenario {
                    s.run_scenario(sc).is_ok()
                } else {
                    false
                };
                (ok, s.op_count - before)
            },
        )
        .collect();
    #[cfg(not(feature = "parallel"))]
    let results: Vec<(bool, u64)> = {
        let mut s = template.fork_with_seed(opts.seed);
        (0..runs)
            .map(|i| {
                let seed = opts
                    .seed
                    .wrapping_add((i as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
                s.reset_for_trial(seed);
                let before = s.op_count;
                let ok = if let Some(e) = expr {
                    matches!(s.eval_expr(e), Ok(Value::Bool(true)))
                } else if let Some(ref sc) = selected_scenario {
                    s.run_scenario(sc).is_ok()
                } else {
                    false
                };
                (ok, s.op_count - before)
            })
            .collect()
    };
    let duration_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let passed = results.iter().filter(|(ok, _)| *ok).count();
    let failed = runs - passed;
    let total_ops: u64 = results.iter().map(|(_, ops)| *ops).sum();
    let mean_ops = if runs > 0 {
        (total_ops as f64) / (runs as f64)
    } else {
        0.0
    };
    let throughput_per_sec = if duration_ms > 0.0 {
        (runs as f64) / (duration_ms / 1000.0)
    } else {
        0.0
    };
    Ok(SweepReport {
        runs,
        passed,
        failed,
        mean_ops,
        duration_ms,
        throughput_per_sec,
    })
}
