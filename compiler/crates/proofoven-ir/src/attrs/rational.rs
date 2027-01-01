use proofoven_syntax::{BinOp, Expr, UnaryOp};

// ---------------------------------------------------------------------------
// Exact arbitrary-precision positive rational evaluator (no f64!)
// ---------------------------------------------------------------------------

const MAX_RATIONAL_EXP: u32 = 16_384;

/// Exact unsigned big integer in base 10^9 (pure safe Rust, wasm32-clean).
#[derive(Debug, Clone, PartialEq, Eq)]
struct BigNat {
    /// Little-endian base-1_000_000_000 limbs, trimmed so the top limb is non-zero.
    limbs: Vec<u32>,
}

const LIMB_BASE: u64 = 1_000_000_000;

impl BigNat {
    fn zero() -> Self {
        Self { limbs: Vec::new() }
    }

    fn one() -> Self {
        Self { limbs: vec![1] }
    }

    fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    fn from_u128(mut v: u128) -> Self {
        let mut limbs = Vec::new();
        while v > 0 {
            limbs.push((v % LIMB_BASE as u128) as u32);
            v /= LIMB_BASE as u128;
        }
        Self { limbs }
    }

    fn parse_str(raw: &str) -> Option<Self> {
        let cleaned: String = raw.chars().filter(|&c| c != '_').collect();
        if let Some(hex) = cleaned.strip_prefix("0x").or_else(|| cleaned.strip_prefix("0X")) {
            return Self::parse_radix(hex, 16);
        }
        if let Some(bin) = cleaned.strip_prefix("0b").or_else(|| cleaned.strip_prefix("0B")) {
            return Self::parse_radix(bin, 2);
        }
        if let Some(oct) = cleaned.strip_prefix("0o").or_else(|| cleaned.strip_prefix("0O")) {
            return Self::parse_radix(oct, 8);
        }
        Self::parse_radix(&cleaned, 10)
    }

    fn parse_radix(digits: &str, radix: u32) -> Option<Self> {
        if digits.is_empty() {
            return None;
        }
        let mut acc = Self::zero();
        for ch in digits.chars() {
            let d = ch.to_digit(radix)?;
            acc = acc.mul_u32(radix).add_u32(d);
        }
        Some(acc)
    }

    fn trim(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
    }

    fn add_u32(&self, v: u32) -> Self {
        let mut out = self.limbs.clone();
        let mut carry = v as u64;
        for limb in &mut out {
            let sum = *limb as u64 + carry;
            *limb = (sum % LIMB_BASE) as u32;
            carry = sum / LIMB_BASE;
            if carry == 0 {
                break;
            }
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        let mut res = Self { limbs: out };
        res.trim();
        res
    }

    fn mul_u32(&self, k: u32) -> Self {
        if self.is_zero() || k == 0 {
            return Self::zero();
        }
        let mut out = Vec::with_capacity(self.limbs.len() + 1);
        let mut carry = 0u64;
        for &limb in &self.limbs {
            let prod = limb as u64 * k as u64 + carry;
            out.push((prod % LIMB_BASE) as u32);
            carry = prod / LIMB_BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        let mut res = Self { limbs: out };
        res.trim();
        res
    }

    fn add(&self, other: &Self) -> Self {
        let n = self.limbs.len().max(other.limbs.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u64;
        for i in 0..n {
            let a = *self.limbs.get(i).unwrap_or(&0) as u64;
            let b = *other.limbs.get(i).unwrap_or(&0) as u64;
            let sum = a + b + carry;
            out.push((sum % LIMB_BASE) as u32);
            carry = sum / LIMB_BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        let mut res = Self { limbs: out };
        res.trim();
        res
    }

    fn cmp_mag(&self, other: &Self) -> std::cmp::Ordering {
        match self.limbs.len().cmp(&other.limbs.len()) {
            std::cmp::Ordering::Equal => {
                for (a, b) in self.limbs.iter().rev().zip(other.limbs.iter().rev()) {
                    match a.cmp(b) {
                        std::cmp::Ordering::Equal => continue,
                        ord => return ord,
                    }
                }
                std::cmp::Ordering::Equal
            }
            ord => ord,
        }
    }

    /// Precondition: `self >= other`.
    fn sub_ge(&self, other: &Self) -> Self {
        let mut out = Vec::with_capacity(self.limbs.len());
        let mut borrow = 0i64;
        for i in 0..self.limbs.len() {
            let a = self.limbs[i] as i64;
            let b = *other.limbs.get(i).unwrap_or(&0) as i64;
            let mut diff = a - b - borrow;
            if diff < 0 {
                diff += LIMB_BASE as i64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(diff as u32);
        }
        let mut res = Self { limbs: out };
        res.trim();
        res
    }

    fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let mut out = vec![0u64; self.limbs.len() + other.limbs.len()];
        for (i, &a) in self.limbs.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &b) in other.limbs.iter().enumerate() {
                let cur = out[i + j] + (a as u64) * (b as u64) + carry;
                out[i + j] = cur % LIMB_BASE;
                carry = cur / LIMB_BASE;
            }
            let mut k = i + other.limbs.len();
            while carry > 0 {
                let cur = out[k] + carry;
                out[k] = cur % LIMB_BASE;
                carry = cur / LIMB_BASE;
                k += 1;
            }
        }
        let mut res = Self {
            limbs: out.into_iter().map(|v| v as u32).collect(),
        };
        res.trim();
        res
    }

    fn pow(&self, mut exp: u32) -> Self {
        let mut result = Self::one();
        let mut base = self.clone();
        while exp > 0 {
            if exp & 1 == 1 {
                result = result.mul(&base);
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul(&base);
            }
        }
        result
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ExactRational {
    neg: bool,
    num: BigNat,
    den: BigNat,
}

impl ExactRational {
    fn from_i128(v: i128) -> Self {
        if v == 0 {
            Self {
                neg: false,
                num: BigNat::zero(),
                den: BigNat::one(),
            }
        } else {
            Self {
                neg: v < 0,
                num: BigNat::from_u128(v.unsigned_abs()),
                den: BigNat::one(),
            }
        }
    }

    fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    fn is_positive(&self) -> bool {
        !self.neg && !self.num.is_zero()
    }

    fn is_strictly_less_than_one(&self) -> bool {
        self.neg || self.num.is_zero() || self.num.cmp_mag(&self.den) == std::cmp::Ordering::Less
    }

    fn negate(self) -> Self {
        if self.is_zero() {
            self
        } else {
            Self {
                neg: !self.neg,
                num: self.num,
                den: self.den,
            }
        }
    }

    fn add(&self, other: &Self) -> Self {
        let lhs_num = self.num.mul(&other.den);
        let rhs_num = other.num.mul(&self.den);
        let den = self.den.mul(&other.den);
        if self.neg == other.neg {
            let num = lhs_num.add(&rhs_num);
            Self {
                neg: self.neg && !num.is_zero(),
                num,
                den,
            }
        } else {
            match lhs_num.cmp_mag(&rhs_num) {
                std::cmp::Ordering::Equal => Self {
                    neg: false,
                    num: BigNat::zero(),
                    den: BigNat::one(),
                },
                std::cmp::Ordering::Greater => Self {
                    neg: self.neg,
                    num: lhs_num.sub_ge(&rhs_num),
                    den,
                },
                std::cmp::Ordering::Less => Self {
                    neg: other.neg,
                    num: rhs_num.sub_ge(&lhs_num),
                    den,
                },
            }
        }
    }

    fn mul(&self, other: &Self) -> Self {
        let num = self.num.mul(&other.num);
        if num.is_zero() {
            Self {
                neg: false,
                num,
                den: BigNat::one(),
            }
        } else {
            Self {
                neg: self.neg ^ other.neg,
                num,
                den: self.den.mul(&other.den),
            }
        }
    }

    fn div(&self, other: &Self) -> Result<Self, String> {
        if other.is_zero() {
            return Err("division by zero".to_string());
        }
        let inv = Self {
            neg: other.neg,
            num: other.den.clone(),
            den: other.num.clone(),
        };
        Ok(self.mul(&inv))
    }

    fn pow_i32(&self, exp: i32) -> Result<Self, String> {
        let abs_exp = exp.unsigned_abs();
        if abs_exp > MAX_RATIONAL_EXP {
            return Err(format!(
                "exponent {exp} exceeds maximum magnitude {MAX_RATIONAL_EXP}"
            ));
        }
        if exp == 0 {
            return Ok(Self::from_i128(1));
        }
        if exp < 0 && self.is_zero() {
            return Err("zero raised to a negative power".to_string());
        }
        let (base_num, base_den) = if exp > 0 {
            (&self.num, &self.den)
        } else {
            (&self.den, &self.num)
        };
        let num = base_num.pow(abs_exp);
        let den = base_den.pow(abs_exp);
        let neg = self.neg && (abs_exp & 1 == 1) && !num.is_zero();
        Ok(Self { neg, num, den })
    }
}

/// Validated exact positive rational constant (no floating-point approximation).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PositiveRational {
    _inner: ExactRational,
}

impl PositiveRational {
    /// Returns `true` iff this positive rational is strictly less than `1` (`0 < x < 1`).
    pub fn is_strictly_less_than_one(&self) -> bool {
        self._inner.is_strictly_less_than_one()
    }
}

/// Evaluate a constant expression as an exact positive rational (for `@correctness(delta = ...)`).
pub fn eval_positive_rational(expr: &Expr) -> Result<PositiveRational, String> {
    let val = eval_exact_rational(expr)?;
    if !val.is_positive() {
        return Err("expected a strictly positive rational (> 0)".to_string());
    }
    Ok(PositiveRational { _inner: val })
}

fn eval_exact_rational(expr: &Expr) -> Result<ExactRational, String> {
    match expr {
        Expr::Int(n) => Ok(ExactRational::from_i128(*n)),
        Expr::BigInt(raw) => {
            let num = BigNat::parse_str(raw)
                .ok_or_else(|| format!("invalid integer literal '{raw}'"))?;
            Ok(ExactRational {
                neg: false,
                num,
                den: BigNat::one(),
            })
        }
        Expr::Float(f) => Err(format!(
            "floating-point literal `{f}` is not allowed; use an exact rational such as `2^-128` or `1 / 1024`"
        )),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr,
        } => Ok(eval_exact_rational(&expr.node)?.negate()),
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Add => Ok(eval_exact_rational(&lhs.node)?.add(&eval_exact_rational(&rhs.node)?)),
            BinOp::Sub => Ok(eval_exact_rational(&lhs.node)?
                .add(&eval_exact_rational(&rhs.node)?.negate())),
            BinOp::Mul => Ok(eval_exact_rational(&lhs.node)?.mul(&eval_exact_rational(&rhs.node)?)),
            BinOp::Div => eval_exact_rational(&lhs.node)?.div(&eval_exact_rational(&rhs.node)?),
            BinOp::Pow => {
                let base = eval_exact_rational(&lhs.node)?;
                let exp = eval_exact_i32(&rhs.node)?;
                base.pow_i32(exp)
            }
            _ => Err("unsupported operator in exact rational expression".to_string()),
        },
        _ => Err("expected an exact rational constant expression (e.g. `2^-128` or `1 / 1024`)".to_string()),
    }
}

fn eval_exact_i32(expr: &Expr) -> Result<i32, String> {
    match expr {
        Expr::Int(n) => i32::try_from(*n)
            .map_err(|_| format!("exponent `{n}` out of supported integer range")),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr,
        } => {
            let inner = eval_exact_i32(&expr.node)?;
            inner
                .checked_neg()
                .ok_or_else(|| "exponent overflow".to_string())
        }
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => eval_exact_i32(&lhs.node)?
            .checked_add(eval_exact_i32(&rhs.node)?)
            .ok_or_else(|| "exponent overflow".to_string()),
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => eval_exact_i32(&lhs.node)?
            .checked_sub(eval_exact_i32(&rhs.node)?)
            .ok_or_else(|| "exponent overflow".to_string()),
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => eval_exact_i32(&lhs.node)?
            .checked_mul(eval_exact_i32(&rhs.node)?)
            .ok_or_else(|| "exponent overflow".to_string()),
        _ => Err("exponent in exact rational must be a constant integer".to_string()),
    }
}
