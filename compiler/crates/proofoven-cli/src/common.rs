use crate::kitchen::{resolve_dir_against_manifest, ResolvedConfig};
use crate::render::{render_parse_errors, RenderConfig};
use crate::sarif::{build_sarif_parse_errors, build_sarif_single_error};
use proofoven_eval::EvalOptions;
use proofoven_ir::{lower_and_check, DiagnosticEnvelope, Effect, OvenVerdict, Severity, TypedIr};
use proofoven_prover::SecurityMetric;
use proofoven_syntax::{Level, ParseError, SourceFile};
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
    opts.base_dir = file.map(|p| {
        p.parent()
            .filter(|parent| !parent.as_os_str().is_empty())
            .map(|parent| parent.display().to_string())
            .unwrap_or_else(|| ".".to_string())
    });
    let absolutize_dir = |d: &str| {
        let resolved = resolve_dir_against_manifest(d, manifest_dir);
        let abs = if resolved.is_absolute() {
            resolved
        } else if let Ok(cwd) = std::env::current_dir() {
            cwd.join(resolved)
        } else {
            resolved
        };
        abs.display().to_string()
    };
    opts.search_dirs = resolved
        .src_dirs
        .iter()
        .map(|d| absolutize_dir(d))
        .collect();
    opts.allow_io_dirs = resolved
        .allow_io_dirs
        .iter()
        .map(|d| absolutize_dir(d))
        .collect();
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
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    Ok(LoadedFile {
        path: display,
        source,
        ast,
        ir: compiled.ir,
        diagnostics: compiled.diagnostics,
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
    let mut seen = std::collections::HashSet::new();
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
