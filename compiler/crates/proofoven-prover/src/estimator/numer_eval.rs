use std::collections::BTreeMap;

use super::lookup::normalize_ident_key;
use super::numer::{NumerParser, NumerShape};

#[allow(clippy::too_many_arguments)]
pub(super) fn lookup_symbol_log2(
    sym: &str,
    delta: f64,
    delta_defined: bool,
    q_param: f64,
    q_defined: bool,
    q_h: f64,
    q_h_defined: bool,
    lambda_opt: Option<f64>,
    explicit_params: &BTreeMap<String, String>,
    on_missing: &mut dyn FnMut(&str),
) -> Option<f64> {
    let norm = normalize_ident_key(sym);
    // Prefer exact raw string in `explicit_params` (canonical normalized lookup)
    // so huge powers like `q_H = 2^2000` stay exact in log2 space without overflowing `f64`.
    if let Some(raw_val) = explicit_params.get(&norm).or_else(|| {
        explicit_params
            .iter()
            .find(|(k, _)| normalize_ident_key(k) == norm)
            .map(|(_, v)| v)
    }) {
        if let Some(log2_v) = eval_log2_numeric_str(raw_val) {
            return Some(log2_v);
        }
    }
    match norm.as_str() {
        "delta" => {
            if delta_defined && delta > 0.0 && delta.is_finite() {
                Some(delta.log2())
            } else {
                on_missing("delta");
                None
            }
        }
        "qh" => {
            if q_h_defined && q_h > 0.0 && q_h.is_finite() {
                Some(q_h.log2())
            } else {
                on_missing(sym);
                None
            }
        }
        "q" => {
            // AUD-EST-9: `q` is separate from `q_H`.
            if q_defined && q_param > 0.0 && q_param.is_finite() {
                Some(q_param.log2())
            } else {
                on_missing(sym);
                None
            }
        }
        "lambda" => {
            if let Some(l) = lambda_opt
                && l > 0.0
                && l.is_finite()
            {
                Some(l.log2())
            } else {
                on_missing("lambda");
                None
            }
        }
        _ => {
            on_missing(sym);
            None
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn lookup_symbol_value(
    sym: &str,
    delta: f64,
    delta_defined: bool,
    q_param: f64,
    q_defined: bool,
    q_h: f64,
    q_h_defined: bool,
    lambda_opt: Option<f64>,
    explicit_params: &BTreeMap<String, String>,
    on_missing: &mut dyn FnMut(&str),
) -> Option<f64> {
    if let Some(log2_v) = lookup_symbol_log2(
        sym,
        delta,
        delta_defined,
        q_param,
        q_defined,
        q_h,
        q_h_defined,
        lambda_opt,
        explicit_params,
        on_missing,
    ) {
        let v = 2.0_f64.powf(log2_v);
        if v.is_finite() {
            return Some(v);
        }
        return Some(f64::MAX);
    }
    None
}

#[allow(clippy::too_many_arguments)]
pub(super) fn eval_numer_expr_log2(
    numer: &str,
    delta: f64,
    delta_defined: bool,
    q_param: f64,
    q_defined: bool,
    q_h: f64,
    q_h_defined: bool,
    lambda_opt: Option<f64>,
    explicit_params: &BTreeMap<String, String>,
    on_missing: &mut dyn FnMut(&str),
) -> Result<(f64, NumerShape), String> {
    let trimmed = numer.trim();
    if trimmed.is_empty() {
        return Err("empty numerator".to_string());
    }
    let mut parser = NumerParser {
        bytes: trimmed.as_bytes(),
        pos: 0,
        delta,
        delta_defined,
        q_param,
        q_defined,
        q_h,
        q_h_defined,
        lambda_opt,
        explicit_params,
        on_missing,
        saw_missing: false,
    };
    let val = parser.parse_add()?;
    parser.skip_ws();
    if parser.pos != parser.bytes.len() {
        return Err(format!(
            "unexpected trailing '{}'",
            &trimmed[parser.pos..]
        ));
    }
    if val.is_zero && !parser.saw_missing {
        return Ok((
            f64::NEG_INFINITY,
            NumerShape::Poly {
                degree: val.query_degree(),
            },
        ));
    }
    if !val.log2_val.is_finite() {
        return Err("numeric overflow".to_string());
    }
    Ok((
        val.log2_val,
        NumerShape::Poly {
            degree: val.query_degree(),
        },
    ))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn eval_sym_coeff(
    coeff: &crate::bound_algebra::SymCoeff,
    delta: f64,
    delta_defined: bool,
    q_param: f64,
    q_defined: bool,
    q_h: f64,
    q_h_defined: bool,
    lambda_opt: Option<f64>,
    explicit_params: &BTreeMap<String, String>,
) -> (f64, Vec<String>) {
    let mut sum = 0.0;
    let mut missing = Vec::new();
    for (mono, &c) in &coeff.terms {
        let mut prod = c;
        for (var, &pow) in mono {
            let mut miss = |sym: &str| {
                if !missing.iter().any(|m: &String| m == sym) {
                    missing.push(sym.to_string());
                }
            };
            if let Some(v) = lookup_symbol_value(
                var,
                delta,
                delta_defined,
                q_param,
                q_defined,
                q_h,
                q_h_defined,
                lambda_opt,
                explicit_params,
                &mut miss,
            ) {
                prod *= v.powi(pow as i32);
            } else {
                prod = 0.0;
            }
        }
        sum += prod;
    }
    (sum, missing)
}


/// Evaluate a numeric literal/expression directly in log2 space so huge moduli
/// (e.g. `2^100`, `2^40 + 3329`, `1099511631105`) never truncate or overflow (`DEEP-LAT-01`).
pub fn eval_log2_numeric_str(s: &str) -> Option<f64> {
    let trimmed = s.trim();
    if trimmed.is_empty() {
        return None;
    }
    let mut no_op = |_sym: &str| {};
    let empty = BTreeMap::new();
    let mut parser = NumerParser {
        bytes: trimmed.as_bytes(),
        pos: 0,
        delta: 1.0,
        delta_defined: false,
        q_param: 1.0,
        q_defined: false,
        q_h: 1.0,
        q_h_defined: false,
        lambda_opt: None,
        explicit_params: &empty,
        on_missing: &mut no_op,
        saw_missing: false,
    };
    let val = parser.parse_add().ok()?;
    parser.skip_ws();
    if parser.pos != parser.bytes.len() || parser.saw_missing {
        return None;
    }
    if val.is_zero || val.is_neg || !val.log2_val.is_finite() {
        return None;
    }
    Some(val.log2_val)
}


pub fn eval_numeric_str(s: &str) -> Option<f64> {
    let trimmed = s.trim();
    if trimmed.is_empty() {
        return None;
    }
    if let Ok(v) = trimmed.parse::<f64>() {
        return v.is_finite().then_some(v);
    }
    let mut no_op = |_sym: &str| {};
    let empty = BTreeMap::new();
    let mut parser = NumerParser {
        bytes: trimmed.as_bytes(),
        pos: 0,
        delta: 1.0,
        delta_defined: false,
        q_param: 1.0,
        q_defined: false,
        q_h: 1.0,
        q_h_defined: false,
        lambda_opt: None,
        explicit_params: &empty,
        on_missing: &mut no_op,
        saw_missing: false,
    };
    let val = parser.parse_add().ok()?;
    parser.skip_ws();
    if parser.pos != parser.bytes.len() || parser.saw_missing {
        return None;
    }
    if val.is_zero {
        return Some(0.0);
    }
    let mag = 2.0_f64.powf(val.log2_val);
    if !mag.is_finite() {
        return None;
    }
    Some(if val.is_neg { -mag } else { mag })
}

