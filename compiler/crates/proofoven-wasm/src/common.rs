use proofoven_ir::{ClaimProvenance, DiagnosticEnvelope, OvenVerdict, Severity};
use proofoven_syntax::{Level, ParseError};
use serde::Serialize;

#[derive(Serialize)]
pub(crate) struct WasmDiag {
    pub(crate) code: String,
    pub(crate) severity: String,
    pub(crate) message: String,
    pub(crate) line: usize,
    pub(crate) col: usize,
    hint: Option<String>,
}

fn byte_offset_to_line_col(source: &str, offset: usize) -> (usize, usize) {
    let clamped = offset.min(source.len());
    let mut line = 1usize;
    let mut col = 1usize;
    for (i, ch) in source.char_indices() {
        if i >= clamped {
            break;
        }
        if ch == '\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    (line, col)
}

pub(crate) fn parse_errors_to_diags(source: &str, errs: &[ParseError]) -> Vec<WasmDiag> {
    errs.iter()
        .map(|e| {
            let (line, col) = byte_offset_to_line_col(source, e.span.start);
            WasmDiag {
                code: "E_SYN_PARSE".to_string(),
                severity: "error".to_string(),
                message: e.message.clone(),
                line,
                col,
                hint: None,
            }
        })
        .collect()
}

pub(crate) fn env_diags_to_wasm(source: &str, diags: &[DiagnosticEnvelope]) -> Vec<WasmDiag> {
    diags
        .iter()
        .map(|d| {
            let (line, col) = byte_offset_to_line_col(source, d.primary_span.start);
            let severity = match d.severity {
                Severity::Error => "error",
                Severity::Warning => "warning",
                Severity::Note => "info",
            }
            .to_string();
            let hint = if d.repair_recipe.is_empty() {
                None
            } else {
                Some(d.repair_recipe.join(" "))
            };
            WasmDiag {
                code: d.code.clone(),
                severity,
                message: d.message.clone(),
                line,
                col,
                hint,
            }
        })
        .collect()
}

pub(crate) fn parse_seed(seed_hex: &str) -> u64 {
    let trimmed = seed_hex.trim();
    if trimmed.is_empty() {
        return 0x5052_4F4F_4630_3031;
    }
    let stripped = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
        .unwrap_or(trimmed);
    u64::from_str_radix(stripped, 16).unwrap_or(0x5052_4F4F_4630_3031)
}

pub(crate) fn to_json<T: Serialize>(v: &T) -> String {
    serde_json::to_string(v).unwrap_or_else(|e| format!(r#"{{"ok":false,"error":"{e}"}}"#))
}

pub(crate) fn wasm_provenance() -> ClaimProvenance {
    ClaimProvenance::AssumedOrUnchecked {
        reason: "browser WASM subset (EXPERIMENTAL — no live Lean 4 or external engines)"
            .to_string(),
    }
}

/// Fold every `Severity::Error` diagnostic into an accumulated `OvenVerdict`, taking the
/// worst (highest-severity) verdict impact. Any `Severity::Error` whose declared
/// `verdict_impact` is non-failing (`Baked`/`Proofed`/`NoClaims`/`ParBaked`) is promoted
/// fail-closed to `OvenVerdict::Raw` so an error diagnostic can NEVER yield a passing verdict.
pub(crate) fn fold_error_diagnostics(base: OvenVerdict, diags: &[DiagnosticEnvelope]) -> (OvenVerdict, bool) {
    let mut worst = base;
    let mut has_error = false;
    for d in diags {
        if d.severity == Severity::Error {
            has_error = true;
            let impact = match d.verdict_impact {
                OvenVerdict::Baked
                | OvenVerdict::Proofed
                | OvenVerdict::NoClaims
                | OvenVerdict::ParBaked => OvenVerdict::Raw,
                failing => failing,
            };
            if impact > worst {
                worst = impact;
            }
        }
    }
    (worst, has_error)
}

/// Return true if `v` represents a failing bake outcome (`Raw`, `Burnt`, `BurntWeak`, `Underbaked`).
pub(crate) fn is_failing_verdict(v: OvenVerdict) -> bool {
    matches!(
        v,
        OvenVerdict::Raw
            | OvenVerdict::Burnt
            | OvenVerdict::BurntWeak
            | OvenVerdict::Underbaked
    )
}

/// Cap browser WASM verdicts: the browser build never runs the Lean 4 kernel, so it
/// can never award `Baked`. Clean results without theorems/protocols report `NoClaims`,
/// and clean results with claims report `Proofed`.
pub(crate) fn cap_wasm_verdict(v: OvenVerdict, has_claims: bool) -> OvenVerdict {
    match v {
        OvenVerdict::Baked => {
            if has_claims {
                OvenVerdict::Proofed
            } else {
                OvenVerdict::NoClaims
            }
        }
        other => other,
    }
}

/// Validate caller-supplied `target_bits`, rejecting non-finite or negative values
/// (including `-0.0`) instead of silently coercing them to `128.0`.
pub(crate) fn validate_target_bits(target_bits: f64) -> Result<f64, String> {
    if !target_bits.is_finite() || target_bits < 0.0 || target_bits.is_sign_negative() {
        return Err(format!(
            "invalid target_bits `{target_bits}`: must be finite and non-negative"
        ));
    }
    Ok(target_bits)
}

pub(crate) fn invalid_target_bits_diag(msg: &str) -> WasmDiag {
    WasmDiag {
        code: "E_ATTR_INVALID_ARG".to_string(),
        severity: "error".to_string(),
        message: msg.to_string(),
        line: 1,
        col: 1,
        hint: Some("Pass a finite non-negative target_bits value (e.g. 128.0).".to_string()),
    }
}

pub(crate) fn promote_verdict(cur: OvenVerdict, next: OvenVerdict) -> OvenVerdict {
    if next > cur { next } else { cur }
}

pub(crate) fn wasm_level_name(level: Level) -> &'static str {
    match level {
        Level::L0 => "L0",
        Level::L1 => "L1",
        Level::L2 => "L2",
        Level::L3 => "L3",
    }
}
