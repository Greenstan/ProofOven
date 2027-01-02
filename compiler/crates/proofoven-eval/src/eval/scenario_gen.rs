use super::session::EvalSession;
use crate::stdlib::{crypto, dist, set_dedup, values_equal};
use crate::value::Value;
use num_bigint::BigInt;
use num_traits::Zero;
use proofoven_syntax::{Expr, Spanned};
use rand::{Rng, RngCore};

impl EvalSession {
    pub(super) fn eval_override_expr(&mut self, key: &str, expr_src: &str) -> Result<Value, String> {
        let expr = proofoven_syntax::parse_expr(expr_src).map_err(|errs| {
            format!("invalid input override expression for '{key}': '{expr_src}': {errs:?}")
        })?;
        self.eval_expr(&expr)
    }

    pub(super) fn eval_generator_for_bind(
        &mut self,
        index: Option<&Spanned<Expr>>,
        gen_expr: &Spanned<Expr>,
    ) -> Result<Value, String> {
        if let Some(idx) = index {
            if let Expr::Range { .. } = &idx.node {
                let mut it = self
                    .eval_iterable_lazy(idx)
                    .map_err(|e| e.into_error_string())?;
                let mut out = Vec::new();
                while let Some(r) = it.next_value() {
                    self.tick().map_err(|e| e.into_error_string())?;
                    self.push_scope();
                    self.define_local("r".to_string(), r);
                    let res = self.eval_expr(gen_expr);
                    self.pop_scope();
                    out.push(res?);
                }
                return Ok(Value::List(out));
            }
            let r = self.eval_expr(idx)?;
            self.push_scope();
            self.define_local("r".to_string(), r);
            let res = self.eval_expr(gen_expr);
            self.pop_scope();
            return res;
        }
        self.eval_expr(gen_expr)
    }

    pub(super) fn eval_gen_override_for_bind(
        &mut self,
        gen_callee: &Value,
        index: Option<&Spanned<Expr>>,
        fallback_r: i128,
    ) -> Result<Value, String> {
        if let Some(idx) = index {
            if let Expr::Range { .. } = &idx.node {
                let mut it = self
                    .eval_iterable_lazy(idx)
                    .map_err(|e| e.into_error_string())?;
                let mut out = Vec::new();
                while let Some(r) = it.next_value() {
                    self.tick().map_err(|e| e.into_error_string())?;
                    out.push(self.invoke_value(gen_callee, vec![r], Vec::new(), Vec::new())?);
                }
                return Ok(Value::List(out));
            }
            let r = self.eval_expr(idx)?;
            return self.invoke_value(gen_callee, vec![r], Vec::new(), Vec::new());
        }
        self.invoke_value(gen_callee, vec![Value::Int(fallback_r)], Vec::new(), Vec::new())
    }

    fn randomize_like(&mut self, val: &Value) -> Value {
        self.randomize_like_with_width(val, None)
    }

    /// Draw a fresh random value of the same value shape/declared width as `val`.
    /// Used by `--random-inputs`; integer/EC-scalar inputs use their full type domain
    /// (never a 4-digit shrink), and `Expr::Bits` widths are preserved exactly.
    pub(super) fn randomize_like_with_width(&mut self, val: &Value, width: Option<usize>) -> Value {
        if let Some(w) = width {
            match val {
                Value::Int(_) => {
                    let v = if w == 0 {
                        0u128
                    } else if w >= 128 {
                        self.random_u128()
                    } else {
                        let limit = 1u128 << w;
                        let mask = limit - 1;
                        self.random_u128() & mask
                    };
                    return Value::Int(v as i128);
                }
                Value::Bits { width, .. } => {
                    let nbytes = (*width + 7) / 8;
                    let mut buf = vec![0u8; nbytes];
                    self.rng.fill_bytes(&mut buf);
                    Value::mask_bits_msb(*width, &mut buf);
                    return Value::Bits {
                        width: *width,
                        bytes: buf,
                    };
                }
                Value::Bytes(_) => {
                    let nbytes = (w + 7) / 8;
                    let mut buf = vec![0u8; nbytes];
                    self.rng.fill_bytes(&mut buf);
                    let rem = w % 8;
                    if rem != 0 && !buf.is_empty() {
                        buf[0] &= (1u8 << rem) - 1;
                    }
                    return Value::Bytes(buf);
                }
                _ => {}
            }
        }
        if crypto::is_ec_point(val) {
            let curve = match val {
                Value::Map(m) => m
                    .get("curve")
                    .and_then(|v| v.as_str().ok())
                    .unwrap_or("P256")
                    .to_string(),
                _ => "P256".to_string(),
            };
            let order = crypto::ec_order_for_curve(&curve);
            if order > BigInt::from(1) {
                let mut k = dist::sample_bigint_below(&order, self);
                if k.is_zero() {
                    k = BigInt::from(1);
                }
                return crypto::ec_scalar_mul(val, &k).unwrap_or_else(|_| val.clone());
            }
            return val.clone();
        }
        match val {
            Value::Byte(_) => Value::Byte(self.rng.r#gen()),
            Value::Int(_) => {
                // `Int` is an unbounded integer type; sample its full positive i128 domain
                // rather than shrinking keys to 1..10000.
                let v = self.random_u128() & ((1u128 << 127) - 1);
                Value::Int(v as i128)
            }
            Value::BigInt(b) => {
                let bits = (b.bits() as usize).max(128).min(4096);
                let modulus = BigInt::from(1u8) << bits;
                Value::BigInt(dist::sample_bigint_below(&modulus, self))
            }
            Value::Bool(_) => Value::Bool(self.rng.gen_bool(0.5)),
            Value::Float(_) => Value::Float((self.rng.next_u64() as f64) / (u64::MAX as f64)),
            Value::Bits { width, .. } => {
                let nbytes = (*width + 7) / 8;
                let mut out = vec![0u8; nbytes];
                self.rng.fill_bytes(&mut out);
                Value::mask_bits_msb(*width, &mut out);
                Value::Bits {
                    width: *width,
                    bytes: out,
                }
            }
            Value::Bytes(bs) => {
                let mut out = vec![0u8; bs.len()];
                self.rng.fill_bytes(&mut out);
                Value::Bytes(out)
            }
            Value::Str(st) => {
                let n = st.chars().count().max(1);
                let out: String = (0..n)
                    .map(|_| (b'a' + dist::sample_u32_below(26, self) as u8) as char)
                    .collect();
                Value::Str(out)
            }
            Value::GfElem { deg, poly, .. } => {
                let mask = if *deg >= 64 {
                    u64::MAX
                } else {
                    (1u64 << (*deg as u32)) - 1
                };
                Value::GfElem {
                    val: self.rng.next_u64() & mask,
                    deg: *deg,
                    poly: *poly,
                }
            }
            Value::ModInt { modulus, .. } => Value::ModInt {
                val: dist::sample_bigint_below(modulus, self),
                modulus: modulus.clone(),
            },
            Value::Set(xs) => {
                let target_len = xs.len();
                if target_len == 0 {
                    return Value::Set(Vec::new());
                }
                let mut out = Vec::with_capacity(target_len);
                let mut attempts = 0usize;
                let max_attempts = target_len.saturating_mul(256).saturating_add(256);
                while out.len() < target_len && attempts < max_attempts {
                    attempts += 1;
                    let cand = self.randomize_like(&xs[attempts % xs.len()]);
                    if !out.iter().any(|existing| values_equal(existing, &cand)) {
                        out.push(cand);
                    }
                }
                if out.is_empty() {
                    Value::Set(xs.clone())
                } else {
                    Value::Set(set_dedup(out))
                }
            }
            Value::List(xs) => Value::List(xs.iter().map(|x| self.randomize_like(x)).collect()),
            Value::Tuple(xs) => Value::Tuple(xs.iter().map(|x| self.randomize_like(x)).collect()),
            Value::Struct { name, fields } => {
                let out = fields
                    .iter()
                    .map(|(k, v)| (k.clone(), self.randomize_like(v)))
                    .collect();
                Value::Struct {
                    name: name.clone(),
                    fields: out,
                }
            }
            Value::Map(m) => {
                // User record maps: randomize payload fields while preserving internal tags.
                if m.contains_key("__type") {
                    return val.clone();
                }
                let out = m
                    .iter()
                    .map(|(k, v)| (k.clone(), self.randomize_like(v)))
                    .collect();
                Value::Map(out)
            }
            other => other.clone(),
        }
    }

    fn random_u128(&mut self) -> u128 {
        let hi = self.rng.next_u64() as u128;
        let lo = self.rng.next_u64() as u128;
        (hi << 64) | lo
    }
}
