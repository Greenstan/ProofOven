use proofoven_ir::assumptions::assumption_tokens;

use crate::types::SecurityMetric;

use super::detect::{detect_curve_name, detect_rsa_bits, detect_sym_name};
use super::numer_eval::{eval_log2_numeric_str, eval_numeric_str};
use super::types::{key_norm, RefineProfile};

impl RefineProfile {
    pub(super) fn apply_profile_pair(&mut self, key: &str, val: &str) {
        let kn = key_norm(key);
        // AUD-EST-5: detect contradictory case-only duplicate keys within `profile:`
        // (e.g. `q_V = 16` vs `Q_V = 2^40`), isolated from algebraic `params:` keys.
        if let Some((prev_k, prev_v)) = self
            .explicit_profile_params
            .iter()
            .find(|(k, _)| key_norm(k) == kn && k.as_str() != key)
        {
            let same_num = match (eval_log2_numeric_str(prev_v), eval_log2_numeric_str(val)) {
                (Some(a), Some(b)) => (a - b).abs() <= 1e-9,
                _ => prev_v.trim() == val.trim(),
            };
            if !same_num {
                self.invalid_profile_params.push((
                    key.to_string(),
                    format!("contradictory duplicate profile key '{key}={val}' conflicts with '{prev_k}={prev_v}'"),
                ));
            }
        }

        let is_query_key = kn == "qh"
            || kn == "q"
            || key.starts_with("q_")
            || key.starts_with("Q_");

        if is_query_key {
            let valid_log2 = eval_log2_numeric_str(val);
            if valid_log2.is_none_or(|l2| !l2.is_finite() || l2 < -1e-9) {
                self.invalid_profile_params.push((
                    key.to_string(),
                    format!("invalid query count '{key} = {val}': must be finite and >= 1"),
                ));
            }
        }

        match kn.as_str() {
            "delta" => {
                let v = eval_numeric_str(val);
                if v.is_none_or(|x| !x.is_finite() || x < 1.0 - 1e-12) {
                    self.invalid_profile_params.push((
                        key.to_string(),
                        format!(
                            "invalid profile parameter '{key} = {val}': must be finite and >= 1 (bound algebra assumes symbolic multipliers >= 1)"
                        ),
                    ));
                }
                self.delta = v;
                self.explicit_params.insert(key.to_string(), val.to_string());
                self.explicit_profile_params
                    .insert(key.to_string(), val.to_string());
            }
            "qh" => {
                // Separate `q_H` from `q` (`AUD-EST-9`).
                self.q_h = eval_numeric_str(val).or_else(|| {
                    eval_log2_numeric_str(val)
                        .filter(|l2| l2.is_finite() && *l2 >= -1e-9)
                        .map(|_| f64::MAX)
                });
                self.explicit_params.insert(key.to_string(), val.to_string());
                self.explicit_profile_params
                    .insert(key.to_string(), val.to_string());
            }
            "q" => {
                // Separate `q` from `q_H` (`AUD-EST-9`).
                self.q = eval_numeric_str(val).or_else(|| {
                    eval_log2_numeric_str(val)
                        .filter(|l2| l2.is_finite() && *l2 >= -1e-9)
                        .map(|_| f64::MAX)
                });
                self.explicit_params.insert(key.to_string(), val.to_string());
                self.explicit_profile_params
                    .insert(key.to_string(), val.to_string());
            }
            "lambda" => {
                let v = eval_numeric_str(val);
                if v.is_none_or(|x| !x.is_finite() || x <= 0.0) {
                    self.invalid_profile_params.push((
                        key.to_string(),
                        format!("invalid profile parameter '{key} = {val}': must be finite and > 0"),
                    ));
                }
                self.lambda = v;
                self.lambda_explicit_in_refine = true;
            }
            "metric" => {
                // Invalid values are rejected by the parser; never coerce silently.
                self.metric = match key_norm(val).as_str() {
                    "brfixed" | "br" => Some(SecurityMetric::BrFixed),
                    "mwworkfactor" | "mw" => Some(SecurityMetric::MwWorkfactor),
                    _ => self.metric,
                };
            }
            _ => {
                self.explicit_params
                    .insert(key.to_string(), val.to_string());
                self.explicit_profile_params
                    .insert(key.to_string(), val.to_string());
            }
        }
    }

    pub(super) fn parse_profile_kv(&mut self, text: &str) {
        for item in text.split(',') {
            let Some((k, v)) = item.split_once('=') else {
                continue;
            };
            self.apply_profile_pair(k.trim(), v.trim());
        }
    }

    pub(super) fn parse_target(&mut self, text: &str) {
        let words: Vec<String> = assumption_tokens(text);
        if words
            .iter()
            .any(|w| matches!(w.as_str(), "quantum" | "pq" | "qrom" | "postquantum"))
        {
            self.quantum_target = true;
        }
        // Extract first number (e.g. "classical 128 bits" -> 128.0).
        for tok in text.split_whitespace() {
            if let Ok(v) = tok.parse::<f64>() {
                self.target_bits = Some(v);
                break;
            }
        }
    }

    pub(super) fn parse_params_kv(&mut self, text: &str) {
        for item in text.split(',') {
            let trimmed = item.trim();
            if let Some((k, v)) = trimmed.split_once('=') {
                self.apply_param_pair(k.trim(), v.trim());
            } else if let Some(curve) = detect_curve_name(trimmed) {
                self.group_param = Some(curve);
            } else if let Some(bits) = detect_rsa_bits(trimmed) {
                self.rsa_bits = Some(bits);
            } else if let Some(sym) = detect_sym_name(trimmed) {
                self.sym_param = Some(sym);
            }
        }
    }

    pub(super) fn apply_param_pair(&mut self, key: &str, val: &str) {
        self.explicit_algebraic_params
            .insert(key_norm(key), val.to_string());
        if let Some(curve) = detect_curve_name(val) {
            self.group_param = Some(curve);
        }
        if let Some(bits) = detect_rsa_bits(val) {
            self.rsa_bits = Some(bits);
        }
        if let Some(sym) = detect_sym_name(val) {
            self.sym_param = Some(sym);
        }
        match key {
            "n" => {
                match eval_numeric_str(val) {
                    Some(nv)
                        if nv.is_finite()
                            && nv >= 1.0
                            && (nv - nv.round()).abs() < 1e-9
                            && nv <= u32::MAX as f64 =>
                    {
                        self.param_n = Some(nv.round() as u32);
                    }
                    _ => {
                        self.invalid_params.push((
                            key.to_string(),
                            format!("invalid lattice dimension n = '{val}': must be a finite positive integer"),
                        ));
                    }
                }
            }
            "k" => {
                match eval_numeric_str(val) {
                    Some(kv)
                        if kv.is_finite()
                            && kv >= 1.0
                            && (kv - kv.round()).abs() < 1e-9
                            && kv <= u32::MAX as f64 =>
                    {
                        self.param_k = Some(kv.round() as u32);
                    }
                    _ => {
                        self.invalid_params.push((
                            key.to_string(),
                            format!("invalid lattice rank k = '{val}': must be a finite positive integer"),
                        ));
                    }
                }
            }
            "q" => {
                match eval_log2_numeric_str(val) {
                    Some(log2_q) if log2_q.is_finite() => {
                        self.param_q_log2 = Some(log2_q);
                        if log2_q < 3.0_f64.log2() - 1e-9 {
                            self.invalid_params.push((
                                key.to_string(),
                                format!("invalid modulus q = '{val}': must be >= 3"),
                            ));
                        }
                        self.param_q = eval_numeric_str(val).and_then(|qv| {
                            if qv.is_finite()
                                && qv >= 0.0
                                && qv <= u64::MAX as f64
                                && (qv - qv.round()).abs() < 1e-6
                            {
                                Some(qv.round() as u64)
                            } else {
                                None
                            }
                        });
                    }
                    _ => {
                        self.param_q_log2 = None;
                        self.param_q = None;
                        self.invalid_params.push((
                            key.to_string(),
                            format!("invalid modulus q = '{val}': must be a finite integer >= 3"),
                        ));
                    }
                }
            }
            "m" => {
                match eval_numeric_str(val) {
                    Some(mv)
                        if mv.is_finite()
                            && mv >= 1.0
                            && (mv - mv.round()).abs() < 1e-9
                            && mv <= usize::MAX as f64 =>
                    {
                        self.param_m = Some(mv.round() as usize);
                    }
                    _ => {
                        self.invalid_params.push((
                            key.to_string(),
                            format!("invalid sample count m = '{val}': must be a finite positive integer"),
                        ));
                    }
                }
            }
            "eta" => {
                match eval_numeric_str(val) {
                    Some(ev) if ev.is_finite() => {
                        self.param_eta = Some(ev);
                    }
                    _ => {
                        self.invalid_params.push((
                            key.to_string(),
                            format!("invalid CBD parameter eta = '{val}': must be finite"),
                        ));
                    }
                }
            }
            "sigma" => {
                match eval_numeric_str(val) {
                    Some(sv) if sv.is_finite() => {
                        self.param_sigma = Some(sv);
                    }
                    _ => {
                        self.invalid_params.push((
                            key.to_string(),
                            format!("invalid noise parameter sigma = '{val}': must be finite"),
                        ));
                    }
                }
            }
            "secret_sigma" => {
                match eval_numeric_str(val) {
                    Some(sv) if sv.is_finite() => {
                        self.param_secret_sigma = Some(sv);
                    }
                    _ => {
                        self.invalid_params.push((
                            key.to_string(),
                            format!("invalid secret noise parameter secret_sigma = '{val}': must be finite"),
                        ));
                    }
                }
            }
            "beta" | "beta_sis" => {
                match eval_numeric_str(val) {
                    Some(bv) if bv.is_finite() => {
                        self.param_beta_sis = Some(bv);
                    }
                    _ => {
                        self.invalid_params.push((
                            key.to_string(),
                            format!("invalid SIS norm bound {key} = '{val}': must be finite"),
                        ));
                    }
                }
            }
            "N" | "n_rsa" | "modulus" | "rsa_bits" | "n_bits" => {
                if let Some(bits) = detect_rsa_bits(val).or_else(|| eval_numeric_str(val)) {
                    self.rsa_bits = Some(bits);
                } else {
                    self.invalid_params.push((
                        key.to_string(),
                        format!("invalid modulus bit length {key} = '{val}'"),
                    ));
                }
            }
            "G" => {
                if self.group_param.is_none() {
                    self.group_param = Some(val.to_string());
                }
            }
            _ => {}
        }
    }

    pub(super) fn parse_estimators_inline(&mut self, raw: &str) {
        let mut s = raw.trim();
        if let Some(stripped) = s.strip_prefix('{') {
            s = stripped.trim();
            if let Some(stripped2) = s.strip_suffix('}') {
                s = stripped2.trim();
            }
        } else if s.ends_with('}') && s.find('{').is_none() {
            s = s.trim_end_matches('}').trim();
        }
        let mut depth = 0i32;
        let mut start = 0usize;
        for (idx, ch) in s.char_indices() {
            match ch {
                '(' | '[' | '{' => depth += 1,
                ')' | ']' | '}' => depth -= 1,
                ',' | ';' if depth <= 0 => {
                    self.parse_estimator_entry(&s[start..idx]);
                    start = idx + ch.len_utf8();
                }
                _ => {}
            }
        }
        if start < s.len() {
            self.parse_estimator_entry(&s[start..]);
        }
    }

    fn parse_estimator_entry(&mut self, raw_line: &str) {
        let without_comment = raw_line.split("//").next().unwrap_or(raw_line).trim();
        let cleaned = without_comment
            .trim_end_matches([',', ';'])
            .trim();
        if cleaned.is_empty() {
            return;
        }
        let pair = split_top_level_kv(cleaned, '=')
            .or_else(|| split_top_level_kv(cleaned, ':'));
        if let Some((lhs, rhs)) = pair {
            let k = lhs.trim().trim_matches('"').to_string();
            let v = rhs.trim().trim_matches('"').to_string();
            if !k.is_empty() && !v.is_empty() {
                self.estimators.insert(k, v);
            }
        }
    }
}

fn split_top_level_kv(s: &str, sep: char) -> Option<(&str, &str)> {
    let mut depth = 0i32;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            c if c == sep && depth == 0 => {
                return Some((&s[..idx], &s[idx + ch.len_utf8()..]));
            }
            _ => {}
        }
    }
    None
}

