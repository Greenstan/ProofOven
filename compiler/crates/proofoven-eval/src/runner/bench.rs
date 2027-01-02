use crate::eval::{BenchDef, EvalSession};
use crate::stdlib::dist;
use crate::value::{BenchOutcome, EvalOptions, Value};
use proofoven_ir::bigo::{MAX_BIGO_INPUT_VALUE, MAX_VARY_SPAN};
use proofoven_syntax::{CallArg, Expr, SourceFile, Spanned, Stmt};
use web_time::Instant;

pub fn execute_benches(ast: &SourceFile, opts: EvalOptions) -> Result<Vec<BenchOutcome>, String> {
    let mut base = EvalSession::new(opts);
    base.load_file(ast)?;
    let defs = base.benches.clone();
    let mut outcomes = Vec::new();
    for bd in &defs {
        outcomes.extend(run_single_bench(&base, bd)?);
    }
    Ok(outcomes)
}

fn run_single_bench(base: &EvalSession, bd: &BenchDef) -> Result<Vec<BenchOutcome>, String> {
    let mut s = base.fork_with_seed(base.opts.seed);
    s.push_scope();
    let mut outcomes = Vec::new();
    for st in &bd.body {
        match &st.node {
            Stmt::Time {
                expr,
                iters,
                device,
            } => {
                let dev = device
                    .clone()
                    .unwrap_or_else(|| s.opts.device.clone());
                let mut actual_dev = dev.clone();
                let mut note = String::new();
                if dev.eq_ignore_ascii_case("gpu") {
                    actual_dev = "cpu".to_string();
                    note = " [W_GPU_FALLBACK_CPU]".to_string();
                }
                let n_iters = match iters {
                    Some(e) => s.eval_expr(e)?.as_i128()?.max(1) as usize,
                    None => 100,
                };
                // Warmup once
                s.reset_step_budget();
                let _ = s.eval_expr(expr)?;
                let t0 = Instant::now();
                let mut executed = 0usize;
                for _ in 0..n_iters {
                    s.reset_step_budget();
                    let _ = s.eval_expr(expr)?;
                    executed += 1;
                    // Guard against excessively long wall-clock benchmarks in unit test mode (> 0.5s)
                    if executed >= 10 && t0.elapsed().as_millis() > 500 {
                        break;
                    }
                }
                let elapsed_ns = t0.elapsed().as_secs_f64() * 1e9;
                let ns_per_op = elapsed_ns / (executed.max(1) as f64);
                outcomes.push(BenchOutcome {
                    name: bd.name.clone(),
                    kind: "time".to_string(),
                    summary: format!(
                        "{:.1} ns/op ({executed}/{n_iters} iters){note}",
                        ns_per_op
                    ),
                    ns_per_op: Some(ns_per_op),
                    empirical_bigo: None,
                    device: actual_dev,
                });
            }
            Stmt::BigO { target, vary } => {
                let outcome = run_bigo_sweep(&mut s, &bd.name, target, vary)?;
                outcomes.push(outcome);
            }
            Stmt::Plot { args } => {
                let summary = render_ascii_plot(&mut s, args)?;
                outcomes.push(BenchOutcome {
                    name: bd.name.clone(),
                    kind: "plot".to_string(),
                    summary,
                    ns_per_op: None,
                    empirical_bigo: None,
                    device: s.opts.device.clone(),
                });
            }
            other => {
                let _ = s.eval_stmt_cf(other).map_err(|e| e.into_error_string())?;
            }
        }
    }
    s.pop_scope();
    Ok(outcomes)
}

fn run_bigo_sweep(
    s: &mut EvalSession,
    bench_name: &str,
    target: &Spanned<Expr>,
    vary: &[(String, Spanned<Expr>)],
) -> Result<BenchOutcome, String> {
    let target_name = match &target.node {
        Expr::Ident(n) => n.clone(),
        _ => format!("{:?}", target.node),
    };
    let Some((var_name, range_expr)) = vary.first() else {
        return Ok(BenchOutcome {
            name: bench_name.to_string(),
            kind: "bigo".to_string(),
            summary: format!("{target_name}: O(1) (no vary range)"),
            ns_per_op: None,
            empirical_bigo: Some("O(1)".to_string()),
            device: s.opts.device.clone(),
        });
    };
    let range_val = s.eval_expr(range_expr)?;
    let (sizes, spec_desc) = if let Some((start, end, inc, rev)) = match &range_val {
        Value::Range {
            start,
            end,
            inclusive,
            step,
        } => Some((*start, *end, *inclusive, *step < 0)),
        v if dist::is_range_value(v) => dist::range_bounds(v).ok(),
        _ => None,
    } {
        let sep = if inc { "..=" } else { ".." };
        let eff_end = if inc {
            end
        } else {
            end.checked_sub(1)
                .ok_or_else(|| format!("bigo: invalid vary range bound {end}"))?
        };
        if eff_end < start {
            return Err(format!(
                "bigo: vary range `{var_name}: {start}{sep}{end}` is empty or reversed (start must be <= end)"
            ));
        }
        if start < 0 {
            return Err(format!(
                "bigo: vary range `{var_name}` must have non-negative start, got {start}"
            ));
        }
        let lo = usize::try_from(start.max(1))
            .map_err(|_| format!("bigo: vary range start {start} is too large"))?;
        let hi_raw = eff_end.max(start.max(1));
        if hi_raw > MAX_BIGO_INPUT_VALUE {
            return Err(format!(
                "bigo: vary range `{var_name}` upper bound {end} exceeds maximum ({MAX_BIGO_INPUT_VALUE})"
            ));
        }
        let hi = usize::try_from(hi_raw).map_err(|_| {
            format!("bigo: vary range `{var_name}` upper bound {end} exceeds maximum ({MAX_BIGO_INPUT_VALUE})")
        })?;
        let mut pts = Vec::new();
        if lo == hi {
            pts.push(lo);
        } else {
            for k in 0..6usize {
                let frac = (k as f64) / 5.0;
                let sz = ((lo as f64) * ((hi as f64 / lo as f64).powf(frac))).round() as usize;
                let sz = sz.clamp(lo, hi);
                if pts.last().copied() != Some(sz) {
                    pts.push(sz);
                }
            }
        }
        if rev {
            pts.reverse();
        }
        (pts, format!("{start}{sep}{end}"))
    } else if let Value::List(xs) = &range_val {
        if xs.is_empty() {
            return Err(format!("bigo: vary list `{var_name}` cannot be empty"));
        }
        if (xs.len() as i128) > MAX_VARY_SPAN {
            return Err(format!(
                "bigo: vary list `{var_name}` length {} exceeds maximum ({MAX_VARY_SPAN})",
                xs.len()
            ));
        }
        let mut pts = Vec::with_capacity(xs.len());
        for item in xs {
            let n = item.as_i128().map_err(|_| {
                format!(
                    "bigo: vary list `{var_name}` must contain only integers, got {}",
                    item.type_name()
                )
            })?;
            if n < 0 {
                return Err(format!(
                    "bigo: vary list `{var_name}` values must be non-negative, got {n}"
                ));
            }
            if n > MAX_BIGO_INPUT_VALUE {
                return Err(format!(
                    "bigo: vary value {n} exceeds maximum ({MAX_BIGO_INPUT_VALUE})"
                ));
            }
            let sz = usize::try_from(n).map_err(|_| {
                format!("bigo: vary value {n} exceeds maximum ({MAX_BIGO_INPUT_VALUE})")
            })?;
            pts.push(sz);
        }
        (pts.clone(), format!("{pts:?}"))
    } else {
        return Err(format!(
            "bigo: vary `{var_name}` must be an integer range or list, got {}",
            range_val.type_name()
        ));
    };
    let mut points: Vec<(f64, f64)> = Vec::new();
    for sz in &sizes {
        let ops = measure_target_ops(s, &target_name, var_name, *sz)?;
        points.push((*sz as f64, ops as f64));
    }
    let bigo = fit_bigo(&points);
    let summary = format!(
        "{target_name} varying {var_name} in {spec_desc}: {bigo} (samples: {})",
        points
            .iter()
            .map(|(n, o)| format!("n={n:.0}:{o:.0}ops"))
            .collect::<Vec<_>>()
            .join(", ")
    );
    Ok(BenchOutcome {
        name: bench_name.to_string(),
        kind: "bigo".to_string(),
        summary,
        ns_per_op: None,
        empirical_bigo: Some(bigo),
        device: s.opts.device.clone(),
    })
}

fn measure_target_ops(
    s: &mut EvalSession,
    target: &str,
    var: &str,
    size: usize,
) -> Result<u64, String> {
    if (size as i128) > MAX_BIGO_INPUT_VALUE {
        return Err(format!(
            "bigo: probe size {size} exceeds maximum ({MAX_BIGO_INPUT_VALUE})"
        ));
    }
    let mut trial = s.fork_with_seed(s.opts.seed);
    trial.reset_step_budget();
    let before = trial.op_count;
    let res = match target {
        "caesar_enc" => {
            let pt = Value::List((0..size).map(|i| Value::Int((i % 26) as i128)).collect());
            trial.call_fn("caesar_enc", vec![pt, Value::Int(3)])
        }
        "vigenere_enc" => {
            let pt = Value::List((0..size).map(|i| Value::Int((i % 26) as i128)).collect());
            let k = Value::List(vec![Value::Int(11), Value::Int(4), Value::Int(12)]);
            trial.call_fn("vigenere_enc", vec![pt, k])
        }
        "feistel_enc" => {
            let keys = Value::List((0..size).map(|i| Value::Int(i as i128)).collect());
            let f = trial
                .lookup_var("toy_noninv_fn")
                .or_else(|| trial.lookup_var("sha_round_fn"))
                .unwrap_or(Value::BuiltinFn("SHA256".to_string()));
            let blk = Value::Tuple(vec![Value::Int(1), Value::Int(2)]);
            trial.call_fn("feistel_enc", vec![Value::Int(size as i128), f, blk, keys])
        }
        "shamir_reconstruct" => {
            let shares = Value::List(
                (1..=size)
                    .map(|i| Value::Tuple(vec![Value::Int(i as i128), Value::Int((i * 7) as i128)]))
                    .collect(),
            );
            trial.call_fn("shamir_reconstruct", vec![shares])
        }
        _ => {
            // Generic probe for user-defined targets: measure a real call at this `size`,
            // trying a scalar argument and then a list argument so both arithmetic-style
            // (`fn f(n: Int)`) and collection-style (`fn f(xs: List)`) targets work.
            let xs = Value::List((0..size).map(|i| Value::Int(i as i128)).collect());
            let candidates = [Value::Int(size as i128), xs];
            let mut last_err = None;
            let mut out = None;
            for arg in candidates {
                let mut probe = s.fork_with_seed(s.opts.seed);
                probe.reset_step_budget();
                let p_before = probe.op_count;
                match probe.call_fn(target, vec![arg]) {
                    Ok(_) => {
                        let ops = (probe.op_count - p_before).max(1);
                        out = Some(ops);
                        break;
                    }
                    Err(err) => last_err = Some(err),
                }
            }
            match out {
                Some(ops) => return Ok(ops),
                None => Err(last_err.unwrap_or_else(|| format!("undefined function: {target}"))),
            }
        }
    };
    match res {
        Ok(_) => Ok((trial.op_count - before).max(1)),
        Err(err) => Err(format!(
            "bigo: failed to measure `{target}` with `{var} = {size}`: {err}"
        )),
    }
}

fn fit_bigo(points: &[(f64, f64)]) -> String {
    if points.len() < 2 {
        return "O(1)".to_string();
    }
    let xs: Vec<f64> = points.iter().map(|(n, _)| n.max(1.0).ln()).collect();
    let ys: Vec<f64> = points.iter().map(|(_, o)| o.max(1.0).ln()).collect();
    let xm = xs.iter().sum::<f64>() / (xs.len() as f64);
    let ym = ys.iter().sum::<f64>() / (ys.len() as f64);
    let num: f64 = xs.iter().zip(ys.iter()).map(|(x, y)| (x - xm) * (y - ym)).sum();
    let den: f64 = xs.iter().map(|x| (x - xm) * (x - xm)).sum();
    let slope = if den.abs() < 1e-12 { 0.0 } else { num / den };
    if slope < 0.25 {
        "O(1)".to_string()
    } else if slope < 1.25 {
        "O(n)".to_string()
    } else if slope < 1.6 {
        "O(n log n)".to_string()
    } else if slope < 2.5 {
        "O(n^2)".to_string()
    } else {
        "O(n^3)".to_string()
    }
}

fn render_ascii_plot(s: &mut EvalSession, args: &[CallArg]) -> Result<String, String> {
    let mut xs = Vec::new();
    let mut ys = Vec::new();
    for a in args {
        let v = s.eval_expr(&a.value)?;
        if let Value::List(items) = v {
            let nums: Vec<f64> = items
                .iter()
                .filter_map(|x| crate::stdlib::value_to_f64(x).ok())
                .collect();
            match a.name.as_deref() {
                Some("xs") => xs = nums,
                Some("ys") => ys = nums,
                _ if ys.is_empty() => ys = nums,
                _ => {}
            }
        }
    }
    if ys.is_empty() {
        return Ok("(empty plot)".to_string());
    }
    let blocks = ['▁', '▂', '▃', '▄', '▅', '▆', '▇', '█'];
    let lo = ys.iter().copied().fold(f64::INFINITY, f64::min);
    let hi = ys.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    let span = (hi - lo).max(1e-9);
    let spark: String = ys
        .iter()
        .map(|y| {
            let idx = (((y - lo) / span) * ((blocks.len() - 1) as f64)).round() as usize;
            blocks[idx.min(blocks.len() - 1)]
        })
        .collect();
    let x_info = if !xs.is_empty() {
        format!(" x=[{:.0}..{:.0}]", xs[0], xs[xs.len() - 1])
    } else {
        String::new()
    };
    Ok(format!("{spark} y=[{lo:.1}..{hi:.1}]{x_info}"))
}
