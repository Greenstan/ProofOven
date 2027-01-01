use std::collections::BTreeMap;
use std::f64::consts::LN_2;

use super::lookup::normalize_ident_key;
use super::numer_eval::lookup_symbol_log2;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum NumerShape {
    Poly { degree: usize },
}

#[derive(Debug, Clone)]
pub(super) struct NumerVal {
    pub(super) log2_val: f64,
    var_degrees: BTreeMap<String, i32>,
    pub(super) is_zero: bool,
    pub(super) is_neg: bool,
    is_monomial: bool,
}

impl NumerVal {
    fn zero() -> Self {
        Self {
            log2_val: f64::NEG_INFINITY,
            var_degrees: BTreeMap::new(),
            is_zero: true,
            is_neg: false,
            is_monomial: false,
        }
    }

    fn from_num(v: f64) -> Option<Self> {
        if !v.is_finite() {
            None
        } else if v == 0.0 {
            Some(Self::zero())
        } else {
            Some(Self {
                log2_val: v.abs().log2(),
                var_degrees: BTreeMap::new(),
                is_zero: false,
                is_neg: v < 0.0,
                is_monomial: true,
            })
        }
    }

    fn from_var_log2(log2_v: f64, var_key: String) -> Option<Self> {
        if !log2_v.is_finite() {
            return None;
        }
        let mut var_degrees = BTreeMap::new();
        var_degrees.insert(var_key, 1);
        Some(Self {
            log2_val: log2_v,
            var_degrees,
            is_zero: false,
            is_neg: false,
            is_monomial: true,
        })
    }

    pub(super) fn query_degree(&self) -> usize {
        self.var_degrees
            .values()
            .copied()
            .max()
            .unwrap_or(0)
            .max(0) as usize
    }
}

fn merge_var_degrees_max(
    a: &BTreeMap<String, i32>,
    b: &BTreeMap<String, i32>,
) -> BTreeMap<String, i32> {
    let mut out = a.clone();
    for (k, &v) in b {
        let entry = out.entry(k.clone()).or_insert(0);
        if v > *entry {
            *entry = v;
        }
    }
    out.retain(|_, v| *v > 0);
    out
}

fn merge_var_degrees_add(
    a: &BTreeMap<String, i32>,
    b: &BTreeMap<String, i32>,
) -> BTreeMap<String, i32> {
    let mut out = a.clone();
    for (k, &v) in b {
        let entry = out.entry(k.clone()).or_insert(0);
        *entry = entry.saturating_add(v);
    }
    out.retain(|_, v| *v > 0);
    out
}

fn log2_sum(a: f64, b: f64) -> f64 {
    if !a.is_finite() {
        return b;
    }
    if !b.is_finite() {
        return a;
    }
    let (hi, lo) = if a >= b { (a, b) } else { (b, a) };
    hi + (-(hi - lo) * LN_2).exp().ln_1p() / LN_2
}

pub(super) struct NumerParser<'a> {
    pub(super) bytes: &'a [u8],
    pub(super) pos: usize,
    pub(super) delta: f64,
    pub(super) delta_defined: bool,
    pub(super) q_param: f64,
    pub(super) q_defined: bool,
    pub(super) q_h: f64,
    pub(super) q_h_defined: bool,
    pub(super) lambda_opt: Option<f64>,
    pub(super) explicit_params: &'a BTreeMap<String, String>,
    pub(super) on_missing: &'a mut dyn FnMut(&str),
    pub(super) saw_missing: bool,
}

impl<'a> NumerParser<'a> {
    pub(super) fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.bytes.get(self.pos).copied()
    }

    fn eat(&mut self, ch: u8) -> bool {
        if self.peek() == Some(ch) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    pub(super) fn parse_add(&mut self) -> Result<NumerVal, String> {
        let mut acc = self.parse_mul()?;
        loop {
            let is_sub = if self.eat(b'+') {
                false
            } else if self.eat(b'-') {
                true
            } else {
                break;
            };
            let mut rhs = self.parse_mul()?;
            if is_sub && !rhs.is_zero {
                rhs.is_neg = !rhs.is_neg;
            }
            // Exact `(value, query_degree)` algebra: adding zero preserves the surviving
            // term verbatim, and exact cancellation produces `(0, degree = 0)`.
            acc = if acc.is_zero {
                rhs
            } else if rhs.is_zero {
                acc
            } else if acc.is_neg == rhs.is_neg {
                let log2_val = log2_sum(acc.log2_val, rhs.log2_val);
                if !log2_val.is_finite() {
                    return Err("numeric overflow".to_string());
                }
                NumerVal {
                    log2_val,
                    var_degrees: merge_var_degrees_max(&acc.var_degrees, &rhs.var_degrees),
                    is_zero: false,
                    is_neg: acc.is_neg,
                    is_monomial: false,
                }
            } else {
                let (hi, lo, neg) = if acc.log2_val >= rhs.log2_val {
                    (acc.log2_val, rhs.log2_val, acc.is_neg)
                } else {
                    (rhs.log2_val, acc.log2_val, rhs.is_neg)
                };
                let diff = (-(hi - lo) * LN_2).exp();
                let rem = (1.0 - diff).max(0.0);
                if rem == 0.0 {
                    NumerVal::zero()
                } else {
                    let log2_val = hi + rem.log2();
                    if !log2_val.is_finite() {
                        return Err("numeric overflow".to_string());
                    }
                    NumerVal {
                        log2_val,
                        var_degrees: merge_var_degrees_max(&acc.var_degrees, &rhs.var_degrees),
                        is_zero: false,
                        is_neg: neg,
                        is_monomial: false,
                    }
                }
            };
        }
        Ok(acc)
    }

    fn parse_mul(&mut self) -> Result<NumerVal, String> {
        let mut acc = self.parse_pow()?;
        loop {
            if self.eat(b'*') {
                let rhs = self.parse_pow()?;
                if acc.is_zero || rhs.is_zero {
                    // A zero factor annihilates query degree: `0 * q_H^2 -> (0, 0)`.
                    acc = NumerVal::zero();
                } else {
                    let log2_val = acc.log2_val + rhs.log2_val;
                    if !log2_val.is_finite() {
                        return Err("numeric overflow".to_string());
                    }
                    acc = NumerVal {
                        log2_val,
                        var_degrees: merge_var_degrees_add(&acc.var_degrees, &rhs.var_degrees),
                        is_zero: false,
                        is_neg: acc.is_neg ^ rhs.is_neg,
                        is_monomial: acc.is_monomial && rhs.is_monomial,
                    };
                }
            } else if self.eat(b'/') {
                let rhs = self.parse_pow()?;
                if rhs.is_zero {
                    return Err("division by zero".to_string());
                }
                if acc.is_zero {
                    acc = NumerVal::zero();
                } else {
                    let log2_val = acc.log2_val - rhs.log2_val;
                    if !log2_val.is_finite() {
                        return Err("numeric overflow".to_string());
                    }
                    // DS:EXT-GW5-15 / RT-W14-29: Subtract divisor exponents ONLY per matching
                    // variable key when `rhs` is a genuine positive monomial fully covered by
                    // `acc.var_degrees`; `delta^2` can never cancel `q_H^2`, and compound
                    // expressions like `q_H^2 * 0 + 1` or `q_H^2 - (q_H^2 - 1)` never cancel.
                    let (var_degrees, is_monomial) =
                        if rhs.var_degrees.is_empty() && rhs.is_monomial && !rhs.is_neg {
                            (acc.var_degrees.clone(), acc.is_monomial)
                        } else if rhs.is_monomial
                            && !rhs.is_neg
                            && rhs
                                .var_degrees
                                .iter()
                                .all(|(k, &rv)| acc.var_degrees.get(k).copied().unwrap_or(0) >= rv)
                        {
                            let mut next = acc.var_degrees.clone();
                            for (k, &rv) in &rhs.var_degrees {
                                let rem = next.get(k).copied().unwrap_or(0) - rv;
                                if rem <= 0 {
                                    next.remove(k);
                                } else {
                                    next.insert(k.clone(), rem);
                                }
                            }
                            (next, acc.is_monomial)
                        } else {
                            (acc.var_degrees.clone(), false)
                        };
                    acc = NumerVal {
                        log2_val,
                        var_degrees,
                        is_zero: false,
                        is_neg: acc.is_neg ^ rhs.is_neg,
                        is_monomial,
                    };
                }
            } else {
                break;
            }
        }
        Ok(acc)
    }

    fn parse_pow(&mut self) -> Result<NumerVal, String> {
        let base = self.parse_unary()?;
        if self.eat(b'^') {
            let exp_val = self.parse_pow()?;
            let exp_f = if exp_val.is_zero {
                0.0
            } else {
                let mag = 2.0_f64.powf(exp_val.log2_val);
                if !mag.is_finite() {
                    return Err("exponent overflow".to_string());
                }
                if exp_val.is_neg { -mag } else { mag }
            };
            if exp_f == 0.0 {
                return Ok(NumerVal {
                    log2_val: 0.0,
                    var_degrees: BTreeMap::new(),
                    is_zero: false,
                    is_neg: false,
                    is_monomial: true,
                });
            }
            if base.is_zero {
                if exp_f < 0.0 {
                    return Err("negative power of zero".to_string());
                }
                return Ok(NumerVal::zero());
            }
            let log2_val = base.log2_val * exp_f;
            if !log2_val.is_finite() {
                return Err("numeric overflow".to_string());
            }
            let (var_degrees, is_monomial) = if exp_f < 0.0 {
                (BTreeMap::new(), false)
            } else if (exp_f - exp_f.round()).abs() <= 1e-9 {
                let scale = exp_f.round().clamp(0.0, i32::MAX as f64) as i32;
                let mut next = BTreeMap::new();
                for (k, &v) in &base.var_degrees {
                    let nv = v.saturating_mul(scale);
                    if nv > 0 {
                        next.insert(k.clone(), nv);
                    }
                }
                (next, base.is_monomial)
            } else {
                let scale = exp_f.ceil().clamp(0.0, i32::MAX as f64) as i32;
                let mut next = BTreeMap::new();
                for (k, &v) in &base.var_degrees {
                    let nv = v.saturating_mul(scale);
                    if nv > 0 {
                        next.insert(k.clone(), nv);
                    }
                }
                (next, false)
            };
            Ok(NumerVal {
                log2_val,
                var_degrees,
                is_zero: false,
                is_neg: base.is_neg && (exp_f.round() as i64).abs() % 2 == 1,
                is_monomial,
            })
        } else {
            Ok(base)
        }
    }

    fn parse_unary(&mut self) -> Result<NumerVal, String> {
        if self.eat(b'+') {
            self.parse_unary()
        } else if self.eat(b'-') {
            let mut v = self.parse_unary()?;
            if !v.is_zero {
                v.is_neg = !v.is_neg;
            }
            Ok(v)
        } else {
            self.parse_atom()
        }
    }

    fn parse_atom(&mut self) -> Result<NumerVal, String> {
        self.skip_ws();
        if self.eat(b'(') {
            let v = self.parse_add()?;
            if !self.eat(b')') {
                return Err("unclosed '('".to_string());
            }
            return Ok(v);
        }
        let start = self.pos;
        if let Some(&b) = self.bytes.get(self.pos) {
            if b.is_ascii_digit() || b == b'.' {
                while self.pos < self.bytes.len() {
                    let c = self.bytes[self.pos];
                    if c.is_ascii_digit() || c == b'.' || c == b'_' {
                        self.pos += 1;
                    } else if (c == b'e' || c == b'E')
                        && self
                            .bytes
                            .get(self.pos + 1)
                            .is_some_and(|n| n.is_ascii_digit() || *n == b'+' || *n == b'-')
                    {
                        self.pos += 1;
                        if self.pos < self.bytes.len()
                            && matches!(self.bytes[self.pos], b'+' | b'-')
                        {
                            self.pos += 1;
                        }
                    } else {
                        break;
                    }
                }
                let raw = std::str::from_utf8(&self.bytes[start..self.pos])
                    .map_err(|_| "invalid utf8".to_string())?
                    .replace('_', "");
                let val = raw
                    .parse::<f64>()
                    .map_err(|_| format!("invalid numeric literal '{raw}'"))?;
                return NumerVal::from_num(val)
                    .ok_or_else(|| format!("non-finite numeric literal '{raw}'"));
            }
            if b.is_ascii_alphabetic() || b == b'_' {
                while self.pos < self.bytes.len() {
                    let c = self.bytes[self.pos];
                    if c.is_ascii_alphanumeric() || c == b'_' || c == b'.' {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
                let ident = std::str::from_utf8(&self.bytes[start..self.pos])
                    .map_err(|_| "invalid utf8".to_string())?;
                if let Some(log2_v) = lookup_symbol_log2(
                    ident,
                    self.delta,
                    self.delta_defined,
                    self.q_param,
                    self.q_defined,
                    self.q_h,
                    self.q_h_defined,
                    self.lambda_opt,
                    self.explicit_params,
                    self.on_missing,
                ) {
                    return NumerVal::from_var_log2(log2_v, normalize_ident_key(ident))
                        .ok_or_else(|| format!("non-finite symbol value for '{ident}'"));
                }
                self.saw_missing = true;
                let mut var_degrees = BTreeMap::new();
                var_degrees.insert(normalize_ident_key(ident), 1);
                return Ok(NumerVal {
                    log2_val: 0.0,
                    var_degrees,
                    is_zero: false,
                    is_neg: false,
                    is_monomial: false,
                });
            }
        }
        Err(format!(
            "unexpected token at '{}'",
            std::str::from_utf8(&self.bytes[self.pos..]).unwrap_or("")
        ))
    }
}
