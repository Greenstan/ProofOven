use crate::kitchen::{resolve_dir_against_manifest, ResolvedConfig};
use crate::render::{render_parse_errors, RenderConfig};
use crate::sarif::{build_sarif_parse_errors, build_sarif_single_error};
use proofoven_eval::EvalOptions;
use proofoven_ir::bigo::{MAX_BIGO_INPUT_VALUE, MAX_VARY_SPAN};
use proofoven_ir::{lower_and_check, DiagnosticEnvelope, Effect, OvenVerdict, Severity, TypedIr};
use proofoven_prover::SecurityMetric;
use proofoven_syntax::{
    BinOp, Expr, Level, ParseError, Pattern, SourceFile, Spanned, Stmt, TopDecl, UnaryOp,
};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

pub struct LoadedFile {
    pub path: String,
    pub source: String,
    pub ast: SourceFile,
    pub ir: TypedIr,
    pub diagnostics: Vec<DiagnosticEnvelope>,
    pub elapsed_ms: f64,
}

pub fn parse_seed(raw: Option<&str>) -> Result<u64, String> {
    match raw {
        None => Ok(EvalOptions::default().seed),
        Some(s) => {
            let trimmed = s.trim();
            if let Some(hex) = trimmed.strip_prefix("0x").or_else(|| trimmed.strip_prefix("0X")) {
                u64::from_str_radix(hex, 16)
                    .map_err(|e| format!("invalid hex seed `{trimmed}`: {e}"))
            } else {
                trimmed
                    .parse::<u64>()
                    .map_err(|e| format!("invalid integer seed `{trimmed}`: {e}"))
            }
        }
    }
}

pub fn normalize_device(raw: &str) -> Result<String, String> {
    match raw.to_ascii_lowercase().as_str() {
        "auto" => Ok("cpu".to_string()),
        "cpu" => Ok("cpu".to_string()),
        "gpu" => Ok("gpu".to_string()),
        other => Err(format!("invalid --device `{other}` (expected auto|cpu|gpu)")),
    }
}

pub fn parse_level(raw: &str) -> Result<Level, String> {
    match raw.to_ascii_uppercase().as_str() {
        "L0" => Ok(Level::L0),
        "L1" => Ok(Level::L1),
        "L2" => Ok(Level::L2),
        "L3" => Ok(Level::L3),
        other => Err(format!("invalid level `{other}` (expected L0|L1|L2|L3)")),
    }
}

pub fn level_name(level: Level) -> &'static str {
    match level {
        Level::L0 => "L0",
        Level::L1 => "L1",
        Level::L2 => "L2",
        Level::L3 => "L3",
    }
}

pub fn parse_metric(raw: &str) -> Result<SecurityMetric, String> {
    match raw.to_ascii_lowercase().as_str() {
        "br-fixed" | "br" | "brfixed" => Ok(SecurityMetric::BrFixed),
        "mw-workfactor" | "mw" | "mwworkfactor" => Ok(SecurityMetric::MwWorkfactor),
        other => Err(format!(
            "invalid --metric `{other}` (expected br-fixed|mw-workfactor)"
        )),
    }
}

pub fn metric_label(metric: SecurityMetric) -> &'static str {
    match metric {
        SecurityMetric::BrFixed => "br-fixed",
        SecurityMetric::MwWorkfactor => "mw-workfactor",
    }
}

pub(crate) fn is_valid_lean_root(dir: &Path) -> bool {
    dir.is_dir() && (dir.join("lakefile.toml").is_file() || dir.join("lakefile.lean").is_file())
}

/// Locate the ProofOven `lean/` Lake workspace directory.
pub fn find_lean_root(explicit: Option<&Path>) -> Option<PathBuf> {
    if let Some(p) = explicit {
        return Some(p.to_path_buf());
    }
    if let Ok(mut cur) = std::env::current_dir() {
        loop {
            let cand = cur.join("lean");
            if is_valid_lean_root(&cand) {
                return Some(cand);
            }
            if !cur.pop() {
                break;
            }
        }
    }
    if let Ok(exe) = std::env::current_exe() {
        let mut cur = exe.parent().map(Path::to_path_buf);
        while let Some(dir) = cur {
            let cand = dir.join("lean");
            if is_valid_lean_root(&cand) {
                return Some(cand);
            }
            cur = dir.parent().map(Path::to_path_buf);
        }
    }
    let manifest_fallback = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../lean");
    if is_valid_lean_root(&manifest_fallback) {
        return manifest_fallback.canonicalize().ok().or(Some(manifest_fallback));
    }
    None
}

pub fn parse_using_overrides(items: &[String]) -> Result<BTreeMap<String, String>, String> {
    let mut map = BTreeMap::new();
    for item in items {
        let (k, v) = item
            .split_once('=')
            .ok_or_else(|| format!("invalid --using override `{item}` (expected KEY=VALUE)"))?;
        map.insert(k.trim().to_string(), v.trim().to_string());
    }
    Ok(map)
}

pub fn parse_input_overrides(items: &[String]) -> Result<BTreeMap<String, String>, String> {
    let mut map = BTreeMap::new();
    for item in items {
        let (k, v) = item.split_once('=').ok_or_else(|| {
            format!("invalid --input override `{item}` (expected Party.port=VALUE)")
        })?;
        let key = k.trim();
        if key.is_empty() {
            return Err(format!(
                "invalid --input override `{item}` (empty key before `=`)"
            ));
        }
        map.insert(key.to_string(), v.trim().to_string());
    }
    Ok(map)
}

use std::sync::atomic::{AtomicBool, Ordering};

static VM_STRICT_OVERRIDE: AtomicBool = AtomicBool::new(false);

/// Set by the global CLI `--vm-strict` flag before command dispatch.
pub fn set_vm_strict_override(enabled: bool) {
    VM_STRICT_OVERRIDE.store(enabled, Ordering::Relaxed);
}

fn build_eval_options_inner(
    seed: Option<&str>,
    device: &str,
    using: &[String],
    default_os_entropy: bool,
) -> Result<EvalOptions, String> {
    let mut opts = EvalOptions::default();
    if let Some(raw) = seed {
        opts.seed_explicit = true;
        let trimmed = raw.trim();
        if trimmed.eq_ignore_ascii_case("os") || trimmed.eq_ignore_ascii_case("random") {
            opts = opts.with_os_entropy();
            if let Some(bytes) = opts.seed_bytes {
                let mut head = [0u8; 8];
                head.copy_from_slice(&bytes[..8]);
                opts.seed = u64::from_le_bytes(head);
            }
        } else {
            opts.seed = parse_seed(Some(trimmed))?;
        }
    } else if default_os_entropy {
        // D4: security-relevant evaluator commands default to OS entropy; fixed
        // seed is opt-in via `--seed <n>` and labelled deterministic in output.
        opts = opts.with_os_entropy();
        if let Some(bytes) = opts.seed_bytes {
            let mut head = [0u8; 8];
            head.copy_from_slice(&bytes[..8]);
            opts.seed = u64::from_le_bytes(head);
        }
    } else {
        // `test`/properties keep a fixed deterministic seed and print a notice.
        opts.seed = parse_seed(None)?;
    }
    opts.device = normalize_device(device)?;
    opts.using_overrides = parse_using_overrides(using)?;
    opts.vm_strict = VM_STRICT_OVERRIDE.load(Ordering::Relaxed);
    Ok(opts)
}

/// Default evaluator options for security-relevant commands (roast/eval/trace/bench):
/// OS entropy when no `--seed` is supplied.
pub fn build_eval_options(
    seed: Option<&str>,
    device: &str,
    using: &[String],
) -> Result<EvalOptions, String> {
    build_eval_options_inner(seed, device, using, true)
}

/// Fixed reproducible default for `test`/property blocks (prints a notice).
pub fn build_eval_options_fixed(
    seed: Option<&str>,
    device: &str,
    using: &[String],
) -> Result<EvalOptions, String> {
    build_eval_options_inner(seed, device, using, false)
}

/// Absolutize a directory entry against `manifest_dir` (or current working directory).
fn absolutize_sandbox_dir(d: &str, manifest_dir: Option<&Path>) -> String {
    let resolved = resolve_dir_against_manifest(d, manifest_dir);
    let abs = if resolved.is_absolute() {
        resolved
    } else if let Ok(cwd) = std::env::current_dir() {
        cwd.join(resolved)
    } else {
        resolved
    };
    abs.display().to_string()
}

/// Discover the nearest `ProofOven.kitchen` for `file` (walking `file`'s ancestors first,
/// then falling back to `cwd` ancestors).
pub fn discover_kitchen_for_path(file: Option<&Path>) -> Option<(ResolvedConfig, PathBuf)> {
    if let Some(p) = file {
        let abs = if p.is_absolute() {
            p.to_path_buf()
        } else if let Ok(cwd) = std::env::current_dir() {
            cwd.join(p)
        } else {
            p.to_path_buf()
        };
        let start = if abs.is_dir() {
            Some(abs)
        } else {
            abs.parent().map(Path::to_path_buf)
        };
        if let Some(mut cur) = start {
            loop {
                let candidate = cur.join("ProofOven.kitchen");
                if candidate.is_file() {
                    if let Ok(Some(loaded)) =
                        crate::kitchen::discover_kitchen(Some(&candidate), None)
                    {
                        return Some((loaded.resolved, loaded.dir));
                    }
                    break;
                }
                if !cur.pop() {
                    break;
                }
            }
        }
    }
    crate::kitchen::discover_kitchen(None, None)
        .ok()
        .flatten()
        .map(|k| (k.resolved, k.dir))
}

/// Apply manifest `allow_io_dirs` (or a default script-dir / cwd `["."]` sandbox)
/// and `base_dir` uniformly across evaluator entrypoints.
///
/// Guarantees `opts.allow_io_dirs` is never left empty so `proofoven-eval`'s
/// filesystem sandbox fails closed even when no `ProofOven.kitchen` is present.
pub fn apply_io_sandbox(
    opts: &mut EvalOptions,
    file: Option<&Path>,
    resolved: &ResolvedConfig,
    manifest_dir: Option<&Path>,
) {
    let dir_for_base = file.map(|p| {
        p.parent()
            .filter(|parent| !parent.as_os_str().is_empty())
            .map(|parent| parent.display().to_string())
            .unwrap_or_else(|| ".".to_string())
    });
    if opts.base_dir.is_none() || file.is_some() {
        opts.base_dir = dir_for_base;
    }

    if !resolved.allow_io_dirs.is_empty() {
        opts.allow_io_dirs = resolved
            .allow_io_dirs
            .iter()
            .map(|d| absolutize_sandbox_dir(d, manifest_dir))
            .collect();
    } else if manifest_dir.is_none()
        && let Some((file_resolved, file_manifest_dir)) = discover_kitchen_for_path(file)
        && !file_resolved.allow_io_dirs.is_empty()
    {
        opts.allow_io_dirs = file_resolved
            .allow_io_dirs
            .iter()
            .map(|d| absolutize_sandbox_dir(d, Some(&file_manifest_dir)))
            .collect();
    } else {
        let default_dir = file
            .and_then(|p| p.parent())
            .filter(|parent| !parent.as_os_str().is_empty())
            .map(|parent| {
                if parent.is_absolute() {
                    parent.to_path_buf()
                } else if let Ok(cwd) = std::env::current_dir() {
                    cwd.join(parent)
                } else {
                    parent.to_path_buf()
                }
            })
            .unwrap_or_else(|| std::env::current_dir().unwrap_or_else(|_| PathBuf::from(".")));
        opts.allow_io_dirs = vec![default_dir.display().to_string()];
    }
}

/// Apply explicit manifest configuration (from `--manifest` / `--profile`) when
/// provided, otherwise discover the nearest `ProofOven.kitchen` for `file` (or `cwd`).
/// Guarantees `opts.allow_io_dirs` is always populated so the FS sandbox fails closed.
pub fn apply_manifest_or_discovered_io_sandbox(
    opts: &mut EvalOptions,
    file: Option<&Path>,
    resolved: &ResolvedConfig,
    manifest_dir: Option<&Path>,
) {
    if manifest_dir.is_some() || !resolved.allow_io_dirs.is_empty() || !resolved.src_dirs.is_empty() {
        opts.max_steps = resolved.max_steps;
        opts.search_dirs = resolved
            .src_dirs
            .iter()
            .map(|d| absolutize_sandbox_dir(d, manifest_dir))
            .collect();
        apply_io_sandbox(opts, file, resolved, manifest_dir);
    } else {
        apply_discovered_io_sandbox(opts, file);
    }
}

/// Discover manifest configuration for `file` (or `cwd`) and apply the unified
/// IO sandbox + `max_steps`/`search_dirs` defaults. Used by entrypoints (`eval`,
/// `repl`, `kernel`) that do not receive a pre-loaded `ResolvedConfig`.
pub fn apply_discovered_io_sandbox(opts: &mut EvalOptions, file: Option<&Path>) {
    if let Some((resolved, manifest_dir)) = discover_kitchen_for_path(file) {
        opts.max_steps = resolved.max_steps;
        opts.search_dirs = resolved
            .src_dirs
            .iter()
            .map(|d| absolutize_sandbox_dir(d, Some(&manifest_dir)))
            .collect();
        apply_io_sandbox(opts, file, &resolved, Some(&manifest_dir));
    } else {
        let default_resolved = ResolvedConfig::default();
        apply_io_sandbox(opts, file, &default_resolved, None);
    }
}

enum ConstInt {
    Val(i128),
    Overflow(String),
    Unknown,
}

fn eval_const_i128(expr: &Expr, env: &BTreeMap<String, i128>) -> ConstInt {
    match expr {
        Expr::Int(n) => ConstInt::Val(*n),
        Expr::BigInt(raw) => ConstInt::Overflow(raw.clone()),
        Expr::Ident(name) => match env.get(name) {
            Some(v) => ConstInt::Val(*v),
            None => ConstInt::Unknown,
        },
        Expr::Unary {
            op: UnaryOp::Neg,
            expr,
        } => match eval_const_i128(&expr.node, env) {
            ConstInt::Val(v) => match v.checked_neg() {
                Some(n) => ConstInt::Val(n),
                None => ConstInt::Overflow(format!("-{v}")),
            },
            other => other,
        },
        Expr::Binary { op, lhs, rhs } => {
            let l = match eval_const_i128(&lhs.node, env) {
                ConstInt::Val(v) => v,
                other => return other,
            };
            let r = match eval_const_i128(&rhs.node, env) {
                ConstInt::Val(v) => v,
                other => return other,
            };
            let res = match op {
                BinOp::Add => l.checked_add(r),
                BinOp::Sub => l.checked_sub(r),
                BinOp::Mul => l.checked_mul(r),
                BinOp::Div if r != 0 => l.checked_div(r),
                BinOp::Mod if r != 0 => l.checked_rem(r),
                BinOp::Pow if r >= 0 => {
                    if let Ok(exp) = u32::try_from(r) {
                        l.checked_pow(exp)
                    } else {
                        None
                    }
                }
                BinOp::Shl if r >= 0 => {
                    if r >= 127 {
                        None
                    } else if let Some(factor) = 1i128.checked_shl(r as u32) {
                        l.checked_mul(factor)
                    } else {
                        None
                    }
                }
                _ => return ConstInt::Unknown,
            };
            match res {
                Some(v) => ConstInt::Val(v),
                None => ConstInt::Overflow(format!("{l} {op:?} {r}")),
            }
        }
        _ => ConstInt::Unknown,
    }
}

fn validate_vary_bound(
    bench_name: &str,
    var_name: &str,
    label: &str,
    val: ConstInt,
) -> Result<Option<i128>, String> {
    match val {
        ConstInt::Overflow(raw) => Err(format!(
            "invalid vary range in bench `{bench_name}` for `{var_name}`: {label} bound `{raw}` exceeds maximum allowed value ({MAX_BIGO_INPUT_VALUE})"
        )),
        ConstInt::Val(v) => {
            if v < 0 {
                return Err(format!(
                    "invalid vary range in bench `{bench_name}` for `{var_name}`: {label} bound ({v}) must be non-negative"
                ));
            }
            if v > MAX_BIGO_INPUT_VALUE {
                return Err(format!(
                    "invalid vary range in bench `{bench_name}` for `{var_name}`: {label} bound ({v}) exceeds maximum allowed value ({MAX_BIGO_INPUT_VALUE})"
                ));
            }
            Ok(Some(v))
        }
        ConstInt::Unknown => Ok(None),
    }
}

fn validate_single_vary(
    bench_name: &str,
    var_name: &str,
    range_expr: &Spanned<Expr>,
    env: &BTreeMap<String, i128>,
) -> Result<(), String> {
    match &range_expr.node {
        Expr::Range {
            start,
            end,
            inclusive,
        } => {
            let lo = validate_vary_bound(
                bench_name,
                var_name,
                "start",
                eval_const_i128(&start.node, env),
            )?;
            let hi = validate_vary_bound(
                bench_name,
                var_name,
                "end",
                eval_const_i128(&end.node, env),
            )?;
            if let (Some(lo), Some(hi)) = (lo, hi) {
                if lo > hi {
                    return Err(format!(
                        "invalid vary range in bench `{bench_name}` for `{var_name}`: min ({lo}) > max ({hi})"
                    ));
                }
                let span = hi - lo + if *inclusive { 1 } else { 0 };
                if span > MAX_VARY_SPAN {
                    return Err(format!(
                        "invalid vary range in bench `{bench_name}` for `{var_name}`: span ({span}) exceeds maximum allowed span ({MAX_VARY_SPAN})"
                    ));
                }
            }
            Ok(())
        }
        Expr::List(items) => {
            if items.is_empty() {
                return Err(format!(
                    "invalid vary list in bench `{bench_name}` for `{var_name}`: list cannot be empty"
                ));
            }
            for item in items {
                match eval_const_i128(&item.node, env) {
                    val @ (ConstInt::Val(_) | ConstInt::Overflow(_)) => {
                        let _ = validate_vary_bound(bench_name, var_name, "element", val)?;
                    }
                    ConstInt::Unknown => {}
                }
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn validate_stmts_vary(
    bench_name: &str,
    stmts: &[Spanned<Stmt>],
    env: &mut BTreeMap<String, i128>,
) -> Result<(), String> {
    for st in stmts {
        match &st.node {
            Stmt::BigO { vary, .. } => {
                for (var_name, range_expr) in vary {
                    validate_single_vary(bench_name, var_name, range_expr, env)?;
                }
            }
            Stmt::Assign {
                pattern: Pattern::Ident(name),
                value,
                ..
            } => {
                if let ConstInt::Val(v) = eval_const_i128(&value.node, env) {
                    env.insert(name.clone(), v);
                } else {
                    env.remove(name);
                }
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                let mut then_env = env.clone();
                validate_stmts_vary(bench_name, then_branch, &mut then_env)?;
                if let Some(eb) = else_branch {
                    let mut else_env = env.clone();
                    validate_stmts_vary(bench_name, eb, &mut else_env)?;
                }
            }
            Stmt::For { body, .. }
            | Stmt::While { body, .. }
            | Stmt::Loop { body } => {
                let mut inner_env = env.clone();
                validate_stmts_vary(bench_name, body, &mut inner_env)?;
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    let mut arm_env = env.clone();
                    validate_stmts_vary(bench_name, body, &mut arm_env)?;
                }
            }
            _ => {}
        }
    }
    Ok(())
}

fn collect_const_ints(items: &[Spanned<TopDecl>], env: &mut BTreeMap<String, i128>) {
    for item in items {
        match &item.node {
            TopDecl::Const { name, value, .. } => {
                if let ConstInt::Val(v) = eval_const_i128(&value.node, env) {
                    env.insert(name.clone(), v);
                }
            }
            TopDecl::Stmt(Stmt::Assign {
                pattern: Pattern::Ident(name),
                value,
                ..
            }) => {
                if let ConstInt::Val(v) = eval_const_i128(&value.node, env) {
                    env.insert(name.clone(), v);
                }
            }
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Impl { body, .. } => {
                let mut inner = env.clone();
                collect_const_ints(body, &mut inner);
            }
            _ => {}
        }
    }
}

fn validate_decls_vary(items: &[Spanned<TopDecl>], base_env: &BTreeMap<String, i128>) -> Result<(), String> {
    for item in items {
        match &item.node {
            TopDecl::Bench { name, body, .. } => {
                let bench_name = name.as_deref().unwrap_or("<bench>");
                let mut env = base_env.clone();
                validate_stmts_vary(bench_name, body, &mut env)?;
            }
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Impl { body, .. } => {
                let mut inner = base_env.clone();
                collect_const_ints(body, &mut inner);
                validate_decls_vary(body, &inner)?;
            }
            _ => {}
        }
    }
    Ok(())
}

/// Validate `big_o(..., vary = ...)` bounds across all `bench` blocks in `ast`,
/// rejecting reversed ranges (`min > max`), negative bounds, empty lists, and
/// oversized bounds before handing the AST to `proofoven_eval::run_benches`.
pub fn validate_bench_vary_ranges(ast: &SourceFile) -> Result<(), String> {
    let mut base_env = BTreeMap::new();
    collect_const_ints(&ast.items, &mut base_env);
    validate_decls_vary(&ast.items, &base_env)
}

#[allow(clippy::too_many_arguments)]
pub fn apply_eval_overrides(
    opts: &mut EvalOptions,
    file: Option<&Path>,
    resolved: &ResolvedConfig,
    manifest_dir: Option<&Path>,
    scenario_filter: Option<&str>,
    input_overrides: &[String],
    gen_override: Option<&str>,
    random_inputs: bool,
    redact_secrets: bool,
) -> Result<(), String> {
    opts.max_steps = resolved.max_steps;
    opts.search_dirs = resolved
        .src_dirs
        .iter()
        .map(|d| absolutize_sandbox_dir(d, manifest_dir))
        .collect();
    apply_io_sandbox(opts, file, resolved, manifest_dir);
    opts.scenario_filter = scenario_filter.map(str::to_string);
    opts.input_overrides = parse_input_overrides(input_overrides)?;
    opts.gen_override = gen_override.map(str::to_string);
    opts.random_inputs = random_inputs;
    opts.redact_secrets = redact_secrets;
    Ok(())
}

pub fn read_source_file(path: &Path) -> Result<(String, String), String> {
    let source = fs::read_to_string(path)
        .map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;
    Ok((path.display().to_string(), source))
}

pub fn parse_file_only(
    path: &Path,
    cfg: &RenderConfig,
) -> Result<(String, String, SourceFile), i32> {
    let (display, source) = match read_source_file(path) {
        Ok(x) => x,
        Err(msg) => {
            emit_io_error(&display_or_path(path), &msg, cfg);
            return Err(1);
        }
    };
    match proofoven_syntax::parse(&source) {
        Ok(ast) => Ok((display, source, ast)),
        Err(errs) => {
            emit_parse_errors(&display, &source, &errs, cfg);
            Err(1)
        }
    }
}

pub fn parse_and_lower_file(path: &Path, cfg: &RenderConfig) -> Result<LoadedFile, i32> {
    let start = Instant::now();
    let (display, source) = match read_source_file(path) {
        Ok(x) => x,
        Err(msg) => {
            emit_io_error(&display_or_path(path), &msg, cfg);
            return Err(1);
        }
    };
    let ast = match proofoven_syntax::parse(&source) {
        Ok(a) => a,
        Err(errs) => {
            emit_parse_errors(&display, &source, &errs, cfg);
            return Err(1);
        }
    };
    let compiled = lower_and_check(ast.clone());
    let mut diagnostics = compiled.diagnostics;
    diagnostics.extend(crate::compile::validate_file_imports(
        path,
        &ast,
        compiled.ir.level,
        None,
        None,
    ));
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    Ok(LoadedFile {
        path: display,
        source,
        ast,
        ir: compiled.ir,
        diagnostics,
        elapsed_ms,
    })
}

fn display_or_path(path: &Path) -> String {
    path.display().to_string()
}

pub fn validate_target_bits(target: &str, target_bits: f64, cfg: &RenderConfig) -> bool {
    if !target_bits.is_finite() || target_bits < 0.0 || target_bits.is_sign_negative() {
        emit_io_error(
            target,
            &format!(
                "invalid --target-bits value `{target_bits}` (must be a finite non-negative number)"
            ),
            cfg,
        );
        return false;
    }
    true
}

pub fn emit_io_error(target: &str, msg: &str, cfg: &RenderConfig) {
    if cfg.is_sarif() {
        cfg.print_json(&build_sarif_single_error(target, "E_IO_OR_CLI", msg));
    } else if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": false,
            "verdict": OvenVerdict::Raw,
            "exit_code": 1,
            "target": target,
            "error": msg,
        }));
    } else {
        eprintln!("{} {msg}", cfg.bright_red("error:"));
    }
}

pub fn emit_parse_errors(filename: &str, source: &str, errors: &[ParseError], cfg: &RenderConfig) {
    if cfg.is_sarif() {
        cfg.print_json(&build_sarif_parse_errors(filename, source, errors));
    } else if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": false,
            "verdict": OvenVerdict::Raw,
            "exit_code": 1,
            "file": filename,
            "parse_errors": errors,
        }));
    } else {
        print!("{}", render_parse_errors(filename, source, errors, cfg));
    }
}

pub fn effect_label(e: &Effect) -> String {
    match e {
        Effect::Pure => "Pure".to_string(),
        Effect::Prob => "Prob".to_string(),
        Effect::State => "State".to_string(),
        Effect::Oracle(o) => format!("Oracle<{o}>"),
        Effect::Network => "Network".to_string(),
        Effect::Abort => "Abort".to_string(),
        Effect::Trace => "Trace".to_string(),
        Effect::Io => "Io".to_string(),
        Effect::Quantum => "Quantum".to_string(),
    }
}

pub fn worst_diagnostic_verdict(diags: &[DiagnosticEnvelope]) -> Option<OvenVerdict> {
    diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.verdict_impact)
        .max()
}

/// Outcome of a non-certifying command (`check`, `lint`, `estimate`).
///
/// These commands never certify security, so they report a plain status rather
/// than a bake verdict: `✓ BAKED` is reserved for `oven bake` (see
/// `certify_verdict` in `bake.rs`). Serialized as the JSON `"status"` field.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize)]
pub enum CheckStatus {
    /// No errors and no warnings.
    Ok,
    /// No errors, but at least one warning.
    Warnings,
    /// The command failed (errors, or warnings under `--deny-warnings`).
    Failed,
    /// `estimate`: every estimate reaches the target bit-security.
    MeetsTarget,
    /// `estimate`: some estimate falls below the target bit-security.
    BelowTarget,
}

/// The problem verdict to report alongside a [`CheckStatus`], if any.
/// Clean outcomes (`Baked`, `Proofed`, `NoClaims`, `ParBaked`) are not problems
/// and map to `None`, which serializes as JSON `null`.
pub fn problem_verdict(verdict: Option<OvenVerdict>) -> Option<OvenVerdict> {
    verdict.filter(|v| {
        !matches!(
            v,
            OvenVerdict::Baked
                | OvenVerdict::Proofed
                | OvenVerdict::NoClaims
                | OvenVerdict::ParBaked
        )
    })
}

/// Badge text and border colour for a `check`/`lint` card.
pub fn check_status_badge(
    status: CheckStatus,
    problem: Option<OvenVerdict>,
    errors: usize,
    warnings: usize,
    cfg: &RenderConfig,
) -> (String, (u8, u8, u8)) {
    if let Some(v) = problem {
        return (cfg.verdict_badge(v), cfg.verdict_border_rgb(v));
    }
    let count = |n: usize, word: &str| format!("{n} {word}{}", if n == 1 { "" } else { "S" });
    match status {
        CheckStatus::Ok => (cfg.emerald("✓ OK"), (52, 211, 153)),
        CheckStatus::MeetsTarget => (cfg.emerald("✓ MEETS TARGET"), (52, 211, 153)),
        CheckStatus::Warnings => (
            cfg.amber(&format!("⚠ {}", count(warnings, "WARNING"))),
            (245, 194, 66),
        ),
        CheckStatus::Failed | CheckStatus::BelowTarget if errors > 0 => (
            cfg.crimson(&format!("✗ {}", count(errors, "ERROR"))),
            (239, 68, 68),
        ),
        CheckStatus::Failed | CheckStatus::BelowTarget => (
            cfg.crimson(&format!("✗ {} DENIED", count(warnings, "WARNING"))),
            (239, 68, 68),
        ),
    }
}

/// Status, problem verdict and badge for an `oven estimate` result.
/// `BurntWeak` (below target) is kept as the problem verdict; meeting the target
/// is reported as `MeetsTarget`, never as `✓ BAKED`.
pub fn estimate_outcome(
    verdict: OvenVerdict,
    conditional_on: &[String],
    cfg: &RenderConfig,
) -> (CheckStatus, Option<OvenVerdict>, String, (u8, u8, u8)) {
    let problem = problem_verdict(Some(verdict));
    let status = match problem {
        Some(OvenVerdict::BurntWeak) => CheckStatus::BelowTarget,
        Some(_) => CheckStatus::Failed,
        None => CheckStatus::MeetsTarget,
    };
    let (badge, border) = if problem.is_none() && !conditional_on.is_empty() {
        (
            cfg.amber(&format!("conditional on {}", conditional_on.join(", "))),
            (245, 194, 66),
        )
    } else {
        check_status_badge(status, problem, 0, 0, cfg)
    };
    (status, problem, badge, border)
}

pub fn dedup_diagnostics(diags: Vec<DiagnosticEnvelope>) -> Vec<DiagnosticEnvelope> {
    let mut seen = std::collections::BTreeSet::new();
    let mut out = Vec::new();
    for d in diags {
        let key = (
            d.code.clone(),
            d.primary_span.start,
            d.primary_span.end,
            d.message.clone(),
        );
        if seen.insert(key) {
            out.push(d);
        }
    }
    out
}

pub fn short_digest(hex: &str) -> &str {
    if hex.len() > 16 {
        &hex[..16]
    } else {
        hex
    }
}
