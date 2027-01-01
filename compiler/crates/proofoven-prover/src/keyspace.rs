//! Key-space derivation from scheme `keygen`/key parameter types and from
//! theorem-game key samples / keyed primitive calls.

use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::primitives::{lookup_primitive_or_alias, PrimitiveInfo, PrimitiveKind};
use proofoven_ir::stdlib_api::{
    canonical_named_param, lookup_arg_order, lookup_arg_order_owner_method, ArgOrderMode,
};
use proofoven_syntax::{BinOp, Expr, Param, Pattern, Spanned, Stmt, TypeArg, TypeExpr};

use crate::bound_algebra::format_expr_compact;
use crate::estimator::eval_numeric_str;

pub type NumericEnv = BTreeMap<String, f64>;
pub type TypeAliasEnv = BTreeMap<String, TypeExpr>;
pub type FnDefs = BTreeMap<String, (Vec<Param>, Vec<Spanned<Stmt>>)>;

const MAX_CONST_BITS: usize = 4096;
const MAX_BIT_INTERVALS: usize = 64;
const MAX_HELPER_DEPTH: usize = 16;

/// Arbitrary-width non-negative integer constant (little-endian 64-bit limbs),
/// bounded to `MAX_CONST_BITS` so pathological shifts/exponents cannot OOM.
#[derive(Debug, Clone, PartialEq, Eq)]
struct ConstBits {
    words: Vec<u64>,
}

impl ConstBits {
    fn zero() -> Self {
        Self { words: Vec::new() }
    }

    fn one() -> Self {
        Self { words: vec![1] }
    }

    fn from_u128(v: u128) -> Self {
        if v == 0 {
            Self::zero()
        } else {
            let mut out = Self {
                words: vec![v as u64, (v >> 64) as u64],
            };
            out.normalize();
            out
        }
    }

    fn normalize(&mut self) {
        while self.words.last() == Some(&0) {
            self.words.pop();
        }
    }

    fn is_zero(&self) -> bool {
        self.words.is_empty()
    }

    fn is_one(&self) -> bool {
        self.words.len() == 1 && self.words[0] == 1
    }

    fn bit_len(&self) -> usize {
        match self.words.last() {
            None => 0,
            Some(&top) => (self.words.len() - 1) * 64 + (64 - top.leading_zeros() as usize),
        }
    }

    fn count_ones(&self) -> usize {
        self.words.iter().map(|w| w.count_ones() as usize).sum()
    }

    fn low_bits_ones_count(&self, width: usize) -> usize {
        if width == 0 || self.words.is_empty() {
            return 0;
        }
        let full_words = width / 64;
        let rem_bits = width % 64;
        let mut total = 0usize;
        for &w in self.words.iter().take(full_words) {
            total += w.count_ones() as usize;
        }
        if rem_bits > 0
            && let Some(&w) = self.words.get(full_words)
        {
            let mask = (1u64 << rem_bits) - 1;
            total += (w & mask).count_ones() as usize;
        }
        total
    }

    /// Return sorted non-overlapping half-open intervals `[lo, hi)` of set bits,
    /// or `None` if there are more than `MAX_BIT_INTERVALS` disjoint runs.
    fn set_bit_intervals(&self, max_intervals: usize) -> Option<Vec<(u64, u64)>> {
        let mut intervals: Vec<(u64, u64)> = Vec::new();
        let mut run_start: Option<u64> = None;
        for (wi, &word) in self.words.iter().enumerate() {
            let base = (wi as u64) * 64;
            if word == 0 {
                if let Some(st) = run_start.take() {
                    intervals.push((st, base));
                    if intervals.len() > max_intervals {
                        return None;
                    }
                }
                continue;
            }
            if word == u64::MAX {
                if run_start.is_none() {
                    run_start = Some(base);
                }
                continue;
            }
            for bi in 0..64u64 {
                let is_set = (word >> bi) & 1 == 1;
                let pos = base + bi;
                if is_set {
                    if run_start.is_none() {
                        run_start = Some(pos);
                    }
                } else if let Some(st) = run_start.take() {
                    intervals.push((st, pos));
                    if intervals.len() > max_intervals {
                        return None;
                    }
                }
            }
        }
        if let Some(st) = run_start {
            intervals.push((st, (self.words.len() as u64) * 64));
            if intervals.len() > max_intervals {
                return None;
            }
        }
        Some(intervals)
    }

    fn get_bit(&self, idx: usize) -> bool {
        let wi = idx / 64;
        let bi = idx % 64;
        self.words.get(wi).is_some_and(|w| (w >> bi) & 1 == 1)
    }

    fn set_bit(&mut self, idx: usize) {
        if idx >= MAX_CONST_BITS {
            return;
        }
        let wi = idx / 64;
        let bi = idx % 64;
        if self.words.len() <= wi {
            self.words.resize(wi + 1, 0);
        }
        self.words[wi] |= 1u64 << bi;
    }

    fn to_u128(&self) -> Option<u128> {
        if self.words.len() > 2 {
            return None;
        }
        let lo = self.words.first().copied().unwrap_or(0) as u128;
        let hi = self.words.get(1).copied().unwrap_or(0) as u128;
        Some(lo | (hi << 64))
    }

    fn to_usize(&self) -> Option<usize> {
        self.to_u128().and_then(|v| usize::try_from(v).ok())
    }

    fn to_f64_lossy(&self) -> f64 {
        let mut acc = 0.0_f64;
        for &w in self.words.iter().rev() {
            acc = acc * 18_446_744_073_709_551_616.0 + (w as f64);
        }
        acc
    }

    fn log2_approx(&self) -> Option<f64> {
        let bl = self.bit_len();
        if bl == 0 {
            return None;
        }
        if bl <= 1020 {
            let v = self.to_f64_lossy();
            if v.is_finite() && v > 0.0 {
                return Some(v.log2());
            }
        }
        let top_idx = bl - 1;
        let shift = top_idx.saturating_sub(52);
        let top = self.shr(shift).to_u128()? as f64;
        Some(top.log2() + (shift as f64))
    }

    fn from_be_bytes(bs: &[u8]) -> Option<Self> {
        if bs.len() * 8 > MAX_CONST_BITS {
            return None;
        }
        let mut words = Vec::with_capacity(bs.len().div_ceil(8));
        let mut cur = 0u64;
        let mut shift = 0u32;
        for &b in bs.iter().rev() {
            cur |= (b as u64) << shift;
            shift += 8;
            if shift == 64 {
                words.push(cur);
                cur = 0;
                shift = 0;
            }
        }
        if shift > 0 {
            words.push(cur);
        }
        let mut out = Self { words };
        out.normalize();
        Some(out)
    }

    fn add(&self, other: &Self) -> Option<Self> {
        let len = self.words.len().max(other.words.len());
        let mut words = Vec::with_capacity(len + 1);
        let mut carry = 0u128;
        for i in 0..len {
            let a = self.words.get(i).copied().unwrap_or(0) as u128;
            let b = other.words.get(i).copied().unwrap_or(0) as u128;
            let sum = a + b + carry;
            words.push(sum as u64);
            carry = sum >> 64;
        }
        if carry > 0 {
            words.push(carry as u64);
        }
        let mut out = Self { words };
        out.normalize();
        (out.bit_len() <= MAX_CONST_BITS).then_some(out)
    }

    fn cmp_val(&self, other: &Self) -> std::cmp::Ordering {
        match self.words.len().cmp(&other.words.len()) {
            std::cmp::Ordering::Equal => {
                for i in (0..self.words.len()).rev() {
                    match self.words[i].cmp(&other.words[i]) {
                        std::cmp::Ordering::Equal => continue,
                        ord => return ord,
                    }
                }
                std::cmp::Ordering::Equal
            }
            ord => ord,
        }
    }

    fn sub_checked(&self, other: &Self) -> Option<Self> {
        if self.cmp_val(other) == std::cmp::Ordering::Less {
            return None;
        }
        let mut words = Vec::with_capacity(self.words.len());
        let mut borrow = 0i128;
        for i in 0..self.words.len() {
            let a = self.words[i] as i128;
            let b = other.words.get(i).copied().unwrap_or(0) as i128;
            let mut diff = a - b - borrow;
            if diff < 0 {
                diff += 1i128 << 64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            words.push(diff as u64);
        }
        let mut out = Self { words };
        out.normalize();
        Some(out)
    }

    fn mul_small(&self, m: u64) -> Option<Self> {
        if self.is_zero() || m == 0 {
            return Some(Self::zero());
        }
        let mut words = Vec::with_capacity(self.words.len() + 1);
        let mut carry = 0u128;
        for &w in &self.words {
            let prod = (w as u128) * (m as u128) + carry;
            words.push(prod as u64);
            carry = prod >> 64;
        }
        if carry > 0 {
            words.push(carry as u64);
        }
        let mut out = Self { words };
        out.normalize();
        (out.bit_len() <= MAX_CONST_BITS).then_some(out)
    }

    fn mul_checked(&self, other: &Self) -> Option<Self> {
        if self.is_zero() || other.is_zero() {
            return Some(Self::zero());
        }
        if self.bit_len() + other.bit_len() > MAX_CONST_BITS + 1 {
            return None;
        }
        let mut words = vec![0u64; self.words.len() + other.words.len()];
        for (i, &a) in self.words.iter().enumerate() {
            let mut carry = 0u128;
            for (j, &b) in other.words.iter().enumerate() {
                let cur = (words[i + j] as u128) + (a as u128) * (b as u128) + carry;
                words[i + j] = cur as u64;
                carry = cur >> 64;
            }
            if carry > 0 {
                words[i + other.words.len()] =
                    words[i + other.words.len()].wrapping_add(carry as u64);
            }
        }
        let mut out = Self { words };
        out.normalize();
        (out.bit_len() <= MAX_CONST_BITS).then_some(out)
    }

    fn bit_and(&self, other: &Self) -> Self {
        let len = self.words.len().min(other.words.len());
        let mut words = Vec::with_capacity(len);
        for i in 0..len {
            words.push(self.words[i] & other.words[i]);
        }
        let mut out = Self { words };
        out.normalize();
        out
    }

    fn bit_or(&self, other: &Self) -> Self {
        let len = self.words.len().max(other.words.len());
        let mut words = Vec::with_capacity(len);
        for i in 0..len {
            let a = self.words.get(i).copied().unwrap_or(0);
            let b = other.words.get(i).copied().unwrap_or(0);
            words.push(a | b);
        }
        let mut out = Self { words };
        out.normalize();
        out
    }

    fn bit_xor(&self, other: &Self) -> Self {
        let len = self.words.len().max(other.words.len());
        let mut words = Vec::with_capacity(len);
        for i in 0..len {
            let a = self.words.get(i).copied().unwrap_or(0);
            let b = other.words.get(i).copied().unwrap_or(0);
            words.push(a ^ b);
        }
        let mut out = Self { words };
        out.normalize();
        out
    }

    fn shl_checked(&self, shift: usize) -> Option<Self> {
        if self.is_zero() {
            return Some(Self::zero());
        }
        if self.bit_len().saturating_add(shift) > MAX_CONST_BITS {
            return None;
        }
        let word_shift = shift / 64;
        let bit_shift = shift % 64;
        let mut words = vec![0u64; self.words.len() + word_shift + usize::from(bit_shift > 0)];
        for (i, &w) in self.words.iter().enumerate() {
            words[i + word_shift] |= w << bit_shift;
            if bit_shift > 0 {
                words[i + word_shift + 1] |= w >> (64 - bit_shift);
            }
        }
        let mut out = Self { words };
        out.normalize();
        Some(out)
    }

    fn shr(&self, shift: usize) -> Self {
        let word_shift = shift / 64;
        if word_shift >= self.words.len() {
            return Self::zero();
        }
        let bit_shift = shift % 64;
        let mut words = Vec::with_capacity(self.words.len() - word_shift);
        for i in word_shift..self.words.len() {
            let mut v = self.words[i] >> bit_shift;
            if bit_shift > 0
                && let Some(&hi) = self.words.get(i + 1)
            {
                v |= hi << (64 - bit_shift);
            }
            words.push(v);
        }
        let mut out = Self { words };
        out.normalize();
        out
    }

    fn truncate_bits(&self, width: usize) -> Self {
        if width == 0 || self.words.is_empty() {
            return Self::zero();
        }
        let full_words = width / 64;
        let rem_bits = width % 64;
        let mut words: Vec<u64> = self.words.iter().take(full_words).copied().collect();
        if rem_bits > 0
            && let Some(&w) = self.words.get(full_words)
        {
            words.push(w & ((1u64 << rem_bits) - 1));
        }
        let mut out = Self { words };
        out.normalize();
        out
    }

    fn div_rem(&self, divisor: &Self) -> Option<(Self, Self)> {
        if divisor.is_zero() {
            return None;
        }
        if self.cmp_val(divisor) == std::cmp::Ordering::Less {
            return Some((Self::zero(), self.clone()));
        }
        if let (Some(a), Some(b)) = (self.to_u128(), divisor.to_u128()) {
            return Some((Self::from_u128(a / b), Self::from_u128(a % b)));
        }
        let mut q = Self::zero();
        let mut r = Self::zero();
        for i in (0..self.bit_len()).rev() {
            r = r.shl_checked(1)?;
            if self.get_bit(i) {
                r.set_bit(0);
            }
            if r.cmp_val(divisor) != std::cmp::Ordering::Less {
                r = r.sub_checked(divisor)?;
                q.set_bit(i);
            }
        }
        q.normalize();
        r.normalize();
        Some((q, r))
    }

    fn gcd(mut a: Self, mut b: Self) -> Self {
        if let (Some(x), Some(y)) = (a.to_u128(), b.to_u128()) {
            let mut m = x;
            let mut n = y;
            while n != 0 {
                let t = m % n;
                m = n;
                n = t;
            }
            return Self::from_u128(m);
        }
        while !b.is_zero() {
            let Some((_, r)) = a.div_rem(&b) else {
                return Self::one();
            };
            a = b;
            b = r;
        }
        a
    }

    fn pow_checked(&self, exp: usize) -> Option<Self> {
        if exp == 0 {
            return Some(Self::one());
        }
        if self.is_zero() {
            return Some(Self::zero());
        }
        if self.is_one() {
            return Some(Self::one());
        }
        let mut base = self.clone();
        let mut res = Self::one();
        let mut e = exp;
        while e > 0 {
            if e & 1 == 1 {
                res = res.mul_checked(&base)?;
            }
            e >>= 1;
            if e > 0 {
                base = base.mul_checked(&base)?;
            }
        }
        Some(res)
    }

    fn parse_str(raw: &str) -> Option<Self> {
        let cleaned = raw.trim().replace('_', "");
        let s = cleaned.split(':').next().unwrap_or(&cleaned).trim();
        if s.is_empty() {
            return None;
        }
        if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
            if hex.is_empty() || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
                return None;
            }
            let padded = if hex.len() % 2 == 1 {
                format!("0{hex}")
            } else {
                hex.to_string()
            };
            let mut bytes = Vec::with_capacity(padded.len() / 2);
            for chunk in padded.as_bytes().chunks_exact(2) {
                let hi = (chunk[0] as char).to_digit(16)? as u8;
                let lo = (chunk[1] as char).to_digit(16)? as u8;
                bytes.push((hi << 4) | lo);
            }
            return Self::from_be_bytes(&bytes);
        }
        if let Some(bin) = s.strip_prefix("0b").or_else(|| s.strip_prefix("0B")) {
            if bin.is_empty() || !bin.bytes().all(|b| matches!(b, b'0' | b'1')) {
                return None;
            }
            if bin.len() > MAX_CONST_BITS {
                return None;
            }
            let mut out = Self::zero();
            for (idx, b) in bin.bytes().rev().enumerate() {
                if b == b'1' {
                    out.set_bit(idx);
                }
            }
            out.normalize();
            return Some(out);
        }
        if !s.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        let mut acc = Self::zero();
        for ch in s.bytes() {
            let d = (ch - b'0') as u64;
            acc = acc.mul_small(10)?;
            acc = acc.add(&Self::from_u128(d as u128))?;
        }
        Some(acc)
    }
}

pub(crate) fn eval_expr_numeric(expr: &Expr, env: &NumericEnv) -> Option<f64> {
    match expr {
        Expr::Int(n) => Some(*n as f64),
        Expr::BigInt(s) => s.trim().parse::<f64>().ok(),
        Expr::Float(x) => Some(*x),
        Expr::Ident(id) => env.get(id).copied(),
        Expr::Unary { expr, .. } => eval_expr_numeric(&expr.node, env).map(|v| -v),
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_expr_numeric(&lhs.node, env)?;
            let r = eval_expr_numeric(&rhs.node, env)?;
            match op {
                BinOp::Add => Some(l + r),
                BinOp::Sub => Some(l - r),
                BinOp::Mul => Some(l * r),
                BinOp::Div if r.abs() > 1e-12 => Some(l / r),
                BinOp::Pow => Some(l.powf(r)),
                BinOp::Mod if r.abs() > 1e-12 => Some(l % r),
                BinOp::Shl => Some(l * (2.0_f64).powf(r)),
                BinOp::Shr => Some(l / (2.0_f64).powf(r)),
                _ => None,
            }
        }
        _ => eval_numeric_str(&format_expr_compact(expr)),
    }
}


pub(crate) fn type_arg_numeric(arg: &TypeArg, env: &NumericEnv) -> Option<f64> {
    match arg {
        TypeArg::Expr(e) => eval_expr_numeric(&e.node, env),
        TypeArg::Type(TypeExpr::Named { path, .. }) if path.len() == 1 => {
            let name = &path[0];
            name.parse::<f64>()
                .ok()
                .or_else(|| env.get(name).copied())
        }
        TypeArg::Named { value, .. } => type_arg_numeric(value, env),
        _ => None,
    }
}

#[allow(dead_code)]
pub(crate) fn eval_type_bits(ty: &TypeExpr, env: &NumericEnv) -> Option<f64> {
    eval_type_bits_with_aliases(ty, env, &TypeAliasEnv::new())
}

pub(crate) fn eval_type_bits_with_aliases(
    ty: &TypeExpr,
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
) -> Option<f64> {
    let mut visited = BTreeSet::new();
    eval_type_bits_inner(ty, env, aliases, &mut visited)
}

fn lookup_type_alias<'a>(path: &[String], aliases: &'a TypeAliasEnv) -> Option<(String, &'a TypeExpr)> {
    let joined = path.join(".");
    if let Some(t) = aliases.get(&joined) {
        return Some((joined, t));
    }
    if let Some(last) = path.last() {
        if let Some(t) = aliases.get(last) {
            return Some((last.clone(), t));
        }
        let norm = proofoven_ir::assumptions::normalize_ident_key(last);
        if let Some((k, t)) = aliases
            .iter()
            .find(|(k, _)| proofoven_ir::assumptions::normalize_ident_key(k) == norm)
        {
            return Some((k.clone(), t));
        }
    }
    let norm_joined = proofoven_ir::assumptions::normalize_ident_key(&joined);
    aliases
        .iter()
        .find(|(k, _)| proofoven_ir::assumptions::normalize_ident_key(k) == norm_joined)
        .map(|(k, t)| (k.clone(), t))
}

fn eval_type_bits_inner(
    ty: &TypeExpr,
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
    visited: &mut BTreeSet<String>,
) -> Option<f64> {
    match ty {
        TypeExpr::Bits(Some(e)) => eval_expr_numeric(&e.node, env),
        TypeExpr::Bits(None) => None,
        TypeExpr::Word(e) => eval_expr_numeric(&e.node, env),
        TypeExpr::Array { elem, len } => {
            let l = len.as_ref().and_then(|e| eval_expr_numeric(&e.node, env))?;
            let eb = eval_type_bits_inner(elem, env, aliases, visited)?;
            Some(l * eb)
        }
        TypeExpr::Tuple(ts) => {
            if ts.is_empty() {
                return Some(0.0);
            }
            let mut sum = 0.0;
            for t in ts {
                sum += eval_type_bits_inner(t, env, aliases, visited)?;
            }
            Some(sum)
        }
        TypeExpr::Named { path, args } => {
            let last_raw = path.last()?;
            let last = proofoven_ir::assumptions::normalize_ident_key(last_raw);
            match last.as_str() {
                "bool" => Some(1.0),
                "byte" | "u8" => Some(8.0),
                "u16" => Some(16.0),
                "u32" => Some(32.0),
                "u64" => Some(64.0),
                "word" => type_arg_numeric(args.first()?, env),
                "bits" | "bitvec" => type_arg_numeric(args.first()?, env),
                "bytes" => type_arg_numeric(args.first()?, env).map(|n| 8.0 * n),
                "z" => {
                    let q = type_arg_numeric(args.first()?, env)?;
                    if q.is_finite() && q >= 0.0 {
                        Some(if q <= 1.0 { 0.0 } else { q.log2() })
                    } else {
                        None
                    }
                }
                _ => {
                    if let Some((alias_key, target)) = lookup_type_alias(path, aliases) {
                        if !visited.insert(alias_key.clone()) {
                            return None;
                        }
                        let res = eval_type_bits_inner(target, env, aliases, visited);
                        visited.remove(&alias_key);
                        return res;
                    }
                    if let Some(suffix) = last.strip_prefix("z") {
                        if !suffix.is_empty() {
                            if let Ok(q) = suffix.parse::<f64>() {
                                if q.is_finite() && q >= 0.0 {
                                    return Some(if q <= 1.0 { 0.0 } else { q.log2() });
                                }
                            }
                            if let Some(q) = env.get(suffix) {
                                if q.is_finite() && *q >= 0.0 {
                                    return Some(if *q <= 1.0 { 0.0 } else { q.log2() });
                                }
                            }
                        }
                    }
                    None
                }
            }
        }
        TypeExpr::Fn { .. } | TypeExpr::Circuit { .. } | TypeExpr::Share { .. } => None,
    }
}

pub(crate) fn is_key_param_name(name: &str) -> bool {
    let norm = proofoven_ir::assumptions::normalize_ident_key(name);
    matches!(
        norm.as_str(),
        "key" | "k" | "sk" | "secret" | "secretkey" | "keybytes" | "keybits" | "seed"
    ) || norm.starts_with("key")
        || norm.ends_with("key")
        || norm.starts_with("sk")
}

fn callee_root_name(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(id) => Some(id.clone()),
        Expr::Field { base, field } => {
            let mut s = callee_root_name(&base.node)?;
            s.push('.');
            s.push_str(field);
            Some(s)
        }
        _ => None,
    }
}

fn call_callee_last(expr: &Expr) -> Option<String> {
    let full = callee_root_name(expr)?;
    Some(full.rsplit('.').next().unwrap_or(&full).to_string())
}

/// Entropy bits of a sampling distribution expression such as `Bits(16)`,
/// `Byte`, `Bytes(16)`, `Z_26`, `Z(2^64)`, `0..256`, or `uniform(0..16)`.
pub fn dist_bits(expr: &Expr, env: &NumericEnv) -> Option<f64> {
    match expr {
        Expr::Bits { width, .. } => width.map(|w| w as f64),
        Expr::Int(_) | Expr::BigInt(_) | Expr::Float(_) | Expr::HexBytes(_) => Some(0.0),
        Expr::Range {
            start,
            end,
            inclusive,
        } => {
            let lo = eval_expr_numeric(&start.node, env)?;
            let hi = eval_expr_numeric(&end.node, env)?;
            let count = if *inclusive { hi - lo + 1.0 } else { hi - lo };
            if !count.is_finite() {
                None
            } else if count >= 1.0 {
                Some(count.log2())
            } else {
                Some(0.0)
            }
        }
        Expr::Ident(name) => {
            let norm = proofoven_ir::assumptions::normalize_ident_key(name);
            match norm.as_str() {
                "bool" | "bit" => Some(1.0),
                "byte" | "u8" => Some(8.0),
                "u16" => Some(16.0),
                "u32" => Some(32.0),
                "u64" => Some(64.0),
                _ => norm
                    .strip_prefix('z')
                    .filter(|s| !s.is_empty())
                    .and_then(|s| {
                        s.parse::<f64>()
                            .ok()
                            .or_else(|| env.get(s).copied())
                            .or_else(|| {
                                env.iter()
                                    .find(|(k, _)| {
                                        proofoven_ir::assumptions::normalize_ident_key(k) == s
                                    })
                                    .map(|(_, v)| *v)
                            })
                    })
                    .filter(|q| q.is_finite() && *q >= 0.0)
                    .map(|q| if q <= 1.0 { 0.0 } else { q.log2() }),
            }
        }
        Expr::Call { callee, args, .. } => {
            let name = call_callee_last(&callee.node)?;
            let norm = proofoven_ir::assumptions::normalize_ident_key(&name);
            let first_expr = args.first().map(|a| &a.value.node);
            let first = first_expr.and_then(|e| eval_expr_numeric(e, env));
            match norm.as_str() {
                "bits" | "bitvec" | "word" => first,
                "bytes" => first.map(|n| 8.0 * n),
                "z" | "zmod" | "zq" => first
                    .filter(|q| q.is_finite() && *q >= 0.0)
                    .map(|q| if q <= 1.0 { 0.0 } else { q.log2() }),
                "uniform" => match first_expr? {
                    Expr::Range { .. } => dist_bits(first_expr?, env),
                    other => first
                        .filter(|q| q.is_finite() && *q >= 0.0)
                        .map(|q| if q <= 1.0 { 0.0 } else { q.log2() })
                        .or_else(|| dist_bits(other, env)),
                },
                _ => None,
            }
        }
        _ => None,
    }
}

/// Shared distribution entropy resolver for `estimator.rs::sample_dist_key_bits`
/// (`DS:EXT-GW5-98`). Resolves `Z_q` with scoped const `q`, `uniform(2^16)`,
/// `Bits(n)`, `Bytes(n)`, `Byte`, etc.
pub(crate) fn dist_bits_for_estimator(dist: &Expr, env: &NumericEnv) -> Option<f64> {
    dist_bits(dist, env)
}

pub(crate) fn is_symmetric_tuple_key_scheme_kind(kind: &str) -> bool {
    matches!(
        proofoven_ir::assumptions::normalize_ident_key(kind).as_str(),
        "symenc" | "mac" | "aead" | "blockcipher" | "streamcipher" | "prf" | "prp" | "kdf"
    )
}

/// Evaluate secret-key bit length for a `keygen()`/`gen()` return type.
/// For symmetric schemes (`SymEnc`, `MAC`, `AEAD`, `BlockCipher`, `StreamCipher`,
/// `PRF`, `PRP`, `KDF`), tuple components represent parts of a single secret key
/// and are summed (`(Bits(8), Bits(8))` -> `16.0` b; keygen body entropy still
/// catches duplicated/correlated elements). For asymmetric schemes (or unknown kind),
/// returns the minimum evaluable component so `(pk, sk)` and `(sk, pk)` yield `sk`.
#[allow(dead_code)]
pub(crate) fn eval_secret_key_type_bits(
    ty: &TypeExpr,
    scheme_kind: Option<&str>,
    env: &NumericEnv,
) -> Option<f64> {
    eval_secret_key_type_bits_with_aliases(ty, scheme_kind, env, &TypeAliasEnv::new())
}

pub(crate) fn eval_secret_key_type_bits_with_aliases(
    ty: &TypeExpr,
    scheme_kind: Option<&str>,
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
) -> Option<f64> {
    let resolved_tuple = match ty {
        TypeExpr::Tuple(ts) => Some(ts),
        TypeExpr::Named { path, .. } => {
            let mut visited = BTreeSet::new();
            let mut out = None;
            if let Some((k, target)) = lookup_type_alias(path, aliases) {
                visited.insert(k);
                let mut cur = target;
                while let TypeExpr::Named { path: np, .. } = cur {
                    if let Some((nk, nt)) = lookup_type_alias(np, aliases) {
                        if !visited.insert(nk) {
                            return None;
                        }
                        cur = nt;
                    } else {
                        break;
                    }
                }
                if let TypeExpr::Tuple(ts) = cur {
                    out = Some(ts);
                }
            }
            out
        }
        _ => None,
    };
    if let Some(ts) = resolved_tuple {
        if scheme_kind.is_some_and(is_symmetric_tuple_key_scheme_kind) {
            if ts.is_empty() {
                return Some(0.0);
            }
            let mut sum = 0.0;
            for t in ts {
                sum += eval_type_bits_with_aliases(t, env, aliases)?;
            }
            return (sum.is_finite() && sum >= 0.0).then_some(sum);
        }
        return ts
            .iter()
            .filter_map(|t| eval_type_bits_with_aliases(t, env, aliases))
            .filter(|b| b.is_finite() && *b >= 0.0)
            .reduce(f64::min);
    }
    eval_type_bits_with_aliases(ty, env, aliases)
}

#[derive(Debug, Clone, PartialEq)]
enum SourceBits {
    /// Sorted, merged, non-overlapping half-open bit intervals `[lo, hi)` of the original source.
    Intervals(Vec<(u64, u64)>),
    /// Unstructured upper bound when exact bit positions are destroyed (e.g., arithmetic/hash).
    Cap(f64),
}

/// Maps output bit positions `[out_lo, out_lo + len)` (LSB-0) linearly to
/// source bit positions `[src_lo, src_lo + len)` of source `src`.
#[derive(Debug, Clone, PartialEq, Eq)]
struct BitSeg {
    out_lo: u64,
    len: u64,
    src: String,
    src_lo: u64,
}

type SourceMap = BTreeMap<String, SourceBits>;

#[derive(Debug, Clone)]
struct EntropyVal {
    bits_upper: f64,
    sources: SourceMap,             // unique independent sampled/param source -> surviving bits
    bit_map: Option<Vec<BitSeg>>,   // exact output-bit -> source-bit mapping when preserved
    expr_key: Option<String>,       // canonical expression string for identical-operand checks
    max_width: Option<f64>,         // static container width bound if known
    const_bits: Option<ConstBits>,  // exact non-negative integer constant (up to MAX_CONST_BITS)
    neg_of: Option<String>,         // expr_key negated by unary `-` or `0 - x`
    const_factor: Option<ConstBits>, // known multiplicative integer factor on `x * c` / `x << s`
    tuple_elems: Option<Vec<EntropyVal>>,
    list_elems: Option<Vec<EntropyVal>>,
}

type EntropyEnv = BTreeMap<String, EntropyVal>;

fn merge_intervals(mut vs: Vec<(u64, u64)>) -> Vec<(u64, u64)> {
    vs.retain(|(lo, hi)| lo < hi);
    if vs.len() <= 1 {
        return vs;
    }
    vs.sort_unstable();
    let mut out: Vec<(u64, u64)> = Vec::with_capacity(vs.len());
    for (lo, hi) in vs {
        if let Some(last) = out.last_mut()
            && lo <= last.1
        {
            last.1 = last.1.max(hi);
        } else {
            out.push((lo, hi));
        }
    }
    out
}

fn interval_bits(vs: &[(u64, u64)]) -> f64 {
    vs.iter()
        .map(|(lo, hi)| hi.saturating_sub(*lo) as f64)
        .sum()
}

fn source_bits_count(sb: &SourceBits) -> f64 {
    match sb {
        SourceBits::Intervals(vs) => interval_bits(vs),
        SourceBits::Cap(c) => {
            if c.is_finite() && *c > 0.0 {
                *c
            } else {
                0.0
            }
        }
    }
}

fn union_source_bits(a: &SourceBits, b: &SourceBits) -> SourceBits {
    match (a, b) {
        (SourceBits::Intervals(ia), SourceBits::Intervals(ib)) => {
            let mut combined = Vec::with_capacity(ia.len() + ib.len());
            combined.extend_from_slice(ia);
            combined.extend_from_slice(ib);
            let merged = merge_intervals(combined);
            if merged.len() <= MAX_BIT_INTERVALS {
                SourceBits::Intervals(merged)
            } else {
                SourceBits::Cap(interval_bits(&merged))
            }
        }
        _ => SourceBits::Cap(source_bits_count(a).max(source_bits_count(b))),
    }
}

fn combine_sources(s1: &SourceMap, s2: &SourceMap) -> SourceMap {
    let mut out = s1.clone();
    for (k, v) in s2 {
        out.entry(k.clone())
            .and_modify(|prev| *prev = union_source_bits(prev, v))
            .or_insert_with(|| v.clone());
    }
    out
}

fn sum_sources(s: &SourceMap) -> f64 {
    s.values()
        .map(source_bits_count)
        .filter(|v| v.is_finite() && *v > 0.0)
        .sum()
}

fn make_source_entropy(
    src_key: String,
    bits: f64,
    expr_key: Option<String>,
) -> EntropyVal {
    let mut sources = SourceMap::new();
    let bit_map = if bits.is_finite() && bits > 0.0 {
        if (bits - bits.round()).abs() < 1e-9 && bits <= (MAX_CONST_BITS as f64) {
            let w = bits.round() as u64;
            sources.insert(src_key.clone(), SourceBits::Intervals(vec![(0, w)]));
            Some(vec![BitSeg {
                out_lo: 0,
                len: w,
                src: src_key,
                src_lo: 0,
            }])
        } else {
            sources.insert(src_key, SourceBits::Cap(bits));
            None
        }
    } else {
        Some(Vec::new())
    };
    EntropyVal {
        bits_upper: bits,
        sources,
        bit_map,
        expr_key,
        max_width: Some(bits),
        const_bits: None,
        neg_of: None,
        const_factor: None,
        tuple_elems: None,
        list_elems: None,
    }
}

fn bit_map_to_sources(segs: &[BitSeg]) -> SourceMap {
    let mut raw: BTreeMap<String, Vec<(u64, u64)>> = BTreeMap::new();
    for seg in segs {
        if seg.len == 0 {
            continue;
        }
        let src_hi = seg.src_lo.saturating_add(seg.len);
        raw.entry(seg.src.clone())
            .or_default()
            .push((seg.src_lo, src_hi));
    }
    let mut out = SourceMap::new();
    for (k, ivs) in raw {
        let merged = merge_intervals(ivs);
        if merged.len() <= MAX_BIT_INTERVALS {
            out.insert(k, SourceBits::Intervals(merged));
        } else {
            out.insert(k, SourceBits::Cap(interval_bits(&merged)));
        }
    }
    out
}

fn intersect_intervals(a: &[(u64, u64)], b: &[(u64, u64)]) -> Vec<(u64, u64)> {
    let mut out = Vec::new();
    let (mut i, mut j) = (0usize, 0usize);
    while i < a.len() && j < b.len() {
        let lo = a[i].0.max(b[j].0);
        let hi = a[i].1.min(b[j].1);
        if lo < hi {
            out.push((lo, hi));
        }
        if a[i].1 < b[j].1 {
            i += 1;
        } else {
            j += 1;
        }
    }
    out
}

fn subtract_intervals(seg: (u64, u64), cut: &[(u64, u64)]) -> Vec<(u64, u64)> {
    let (mut cur, end) = seg;
    let mut out = Vec::new();
    for &(cl, ch) in cut {
        if ch <= cur {
            continue;
        }
        if cl >= end {
            break;
        }
        if cl > cur {
            out.push((cur, cl));
        }
        cur = cur.max(ch);
        if cur >= end {
            break;
        }
    }
    if cur < end {
        out.push((cur, end));
    }
    out
}

fn mask_bit_map(segs: &[BitSeg], mask_ivs: &[(u64, u64)]) -> Option<Vec<BitSeg>> {
    let mut out = Vec::new();
    for seg in segs {
        let seg_hi = seg.out_lo.saturating_add(seg.len);
        for (ol, oh) in intersect_intervals(&[(seg.out_lo, seg_hi)], mask_ivs) {
            out.push(BitSeg {
                out_lo: ol,
                len: oh - ol,
                src: seg.src.clone(),
                src_lo: seg.src_lo.saturating_add(ol - seg.out_lo),
            });
            if out.len() > MAX_BIT_INTERVALS {
                return None;
            }
        }
    }
    out.sort_by_key(|s| s.out_lo);
    Some(out)
}

fn clear_mask_from_bit_map(segs: &[BitSeg], mask_ivs: &[(u64, u64)]) -> Option<Vec<BitSeg>> {
    let mut out = Vec::new();
    for seg in segs {
        let seg_hi = seg.out_lo.saturating_add(seg.len);
        for (ol, oh) in subtract_intervals((seg.out_lo, seg_hi), mask_ivs) {
            out.push(BitSeg {
                out_lo: ol,
                len: oh - ol,
                src: seg.src.clone(),
                src_lo: seg.src_lo.saturating_add(ol - seg.out_lo),
            });
            if out.len() > MAX_BIT_INTERVALS {
                return None;
            }
        }
    }
    out.sort_by_key(|s| s.out_lo);
    Some(out)
}

fn shift_left_bit_map(segs: &[BitSeg], shift: u64, width: Option<u64>) -> Option<Vec<BitSeg>> {
    let mut out = Vec::new();
    for seg in segs {
        let new_lo = seg.out_lo.checked_add(shift)?;
        let new_hi = new_lo.checked_add(seg.len)?;
        let (cl, ch) = match width {
            Some(w) => (new_lo.min(w), new_hi.min(w)),
            None => (new_lo, new_hi),
        };
        if cl < ch {
            out.push(BitSeg {
                out_lo: cl,
                len: ch - cl,
                src: seg.src.clone(),
                src_lo: seg.src_lo.saturating_add(cl - new_lo),
            });
            if out.len() > MAX_BIT_INTERVALS {
                return None;
            }
        }
    }
    out.sort_by_key(|s| s.out_lo);
    Some(out)
}

fn shift_right_bit_map(segs: &[BitSeg], shift: u64) -> Option<Vec<BitSeg>> {
    let mut out = Vec::new();
    for seg in segs {
        let seg_hi = seg.out_lo.saturating_add(seg.len);
        if seg_hi <= shift {
            continue;
        }
        let cl = seg.out_lo.max(shift);
        out.push(BitSeg {
            out_lo: cl - shift,
            len: seg_hi - cl,
            src: seg.src.clone(),
            src_lo: seg.src_lo.saturating_add(cl - seg.out_lo),
        });
        if out.len() > MAX_BIT_INTERVALS {
            return None;
        }
    }
    out.sort_by_key(|s| s.out_lo);
    Some(out)
}

fn slice_bit_map(segs: &[BitSeg], start: u64, width: u64) -> Option<Vec<BitSeg>> {
    if width == 0 {
        return Some(Vec::new());
    }
    let end = start.saturating_add(width);
    let masked = mask_bit_map(segs, &[(start, end)])?;
    shift_right_bit_map(&masked, start)
}

fn union_disjoint_bit_maps(a: &[BitSeg], b: &[BitSeg]) -> Option<Vec<BitSeg>> {
    let mut all = Vec::with_capacity(a.len() + b.len());
    all.extend_from_slice(a);
    all.extend_from_slice(b);
    all.sort_by_key(|s| (s.out_lo, s.len));
    let mut out: Vec<BitSeg> = Vec::with_capacity(all.len());
    for seg in all {
        if seg.len == 0 {
            continue;
        }
        if let Some(prev) = out.last_mut() {
            let prev_hi = prev.out_lo.saturating_add(prev.len);
            if seg.out_lo < prev_hi {
                // Overlapping output bits: keep only if exact duplicate segment.
                if *prev == seg {
                    continue;
                }
                return None;
            }
            if seg.out_lo == prev_hi
                && prev.src == seg.src
                && prev.src_lo.saturating_add(prev.len) == seg.src_lo
            {
                prev.len = prev.len.saturating_add(seg.len);
                continue;
            }
        }
        out.push(seg);
        if out.len() > MAX_BIT_INTERVALS {
            return None;
        }
    }
    Some(out)
}

fn union_out_bit_width(a: &[BitSeg], b: &[BitSeg]) -> f64 {
    let mut ivs = Vec::with_capacity(a.len() + b.len());
    for seg in a.iter().chain(b.iter()) {
        if seg.len > 0 {
            ivs.push((seg.out_lo, seg.out_lo.saturating_add(seg.len)));
        }
    }
    let merged = merge_intervals(ivs);
    interval_bits(&merged)
}

fn cap_sources_total(sources: &SourceMap, cap: f64) -> SourceMap {
    let mut out = SourceMap::new();
    for (k, v) in sources {
        let cur = source_bits_count(v);
        if cur > cap {
            out.insert(k.clone(), SourceBits::Cap(cap.max(0.0)));
        } else {
            out.insert(k.clone(), v.clone());
        }
    }
    out
}

fn slice_entropy_val(base_ev: EntropyVal, start: u64, width: u64, expr_key: String) -> EntropyVal {
    let wf = width as f64;
    let max_width = Some(base_ev.max_width.map_or(wf, |prev| prev.min(wf)));
    let (bit_map, sources) = match base_ev.bit_map.as_deref() {
        Some(segs) => match slice_bit_map(segs, start, width) {
            Some(sliced) => {
                let s = bit_map_to_sources(&sliced);
                (Some(sliced), s)
            }
            None => (None, cap_sources_total(&base_ev.sources, wf)),
        },
        None => (None, cap_sources_total(&base_ev.sources, wf)),
    };
    let bits_upper = cap_by_width(base_ev.bits_upper.min(sum_sources(&sources)).min(wf), max_width);
    EntropyVal {
        bits_upper,
        sources,
        bit_map,
        expr_key: Some(expr_key),
        max_width,
        const_bits: base_ev.const_bits.as_ref().map(|cb| {
            let su = usize::try_from(start).unwrap_or(MAX_CONST_BITS);
            let wu = usize::try_from(width).unwrap_or(MAX_CONST_BITS);
            cb.shr(su).truncate_bits(wu)
        }),
        neg_of: None,
        const_factor: None,
        tuple_elems: None,
        list_elems: None,
    }
}

fn cap_by_width(bits: f64, width: Option<f64>) -> f64 {
    match width {
        Some(w) if w.is_finite() => bits.min(w.max(0.0)),
        _ => bits,
    }
}

fn zero_entropy(expr_key: Option<String>, max_width: Option<f64>) -> EntropyVal {
    EntropyVal {
        bits_upper: 0.0,
        sources: SourceMap::new(),
        bit_map: Some(Vec::new()),
        expr_key,
        max_width,
        const_bits: None,
        neg_of: None,
        const_factor: None,
        tuple_elems: None,
        list_elems: None,
    }
}

fn cutoff_entropy(expr_key: Option<String>) -> EntropyVal {
    EntropyVal {
        bits_upper: 0.0,
        sources: SourceMap::new(),
        bit_map: None,
        expr_key,
        max_width: None,
        const_bits: None,
        neg_of: None,
        const_factor: None,
        tuple_elems: None,
        list_elems: None,
    }
}

fn zero_const_entropy(
    val: ConstBits,
    expr_key: Option<String>,
    max_width: Option<f64>,
) -> EntropyVal {
    let mut ev = zero_entropy(expr_key, max_width);
    ev.const_bits = Some(val);
    ev
}

fn canonical_expr_key(expr: &Expr) -> String {
    format_expr_compact(expr)
}

fn same_expr_key(
    lhs_raw: &str,
    rhs_raw: &str,
    lhs_val: Option<&EntropyVal>,
    rhs_val: Option<&EntropyVal>,
) -> bool {
    if !lhs_raw.is_empty() && lhs_raw == rhs_raw {
        return true;
    }
    matches!(
        (
            lhs_val.and_then(|v| v.expr_key.as_deref()),
            rhs_val.and_then(|v| v.expr_key.as_deref()),
        ),
        (Some(lk), Some(rk)) if !lk.is_empty() && lk == rk
    )
}

fn merge_entropy_vec(a: Option<&[EntropyVal]>, b: Option<&[EntropyVal]>) -> Option<Vec<EntropyVal>> {
    match (a, b) {
        (Some(xa), Some(xb)) if xa.len() == xb.len() => Some(
            xa.iter()
                .zip(xb.iter())
                .map(|(ea, eb)| merge_entropy_val(ea, eb))
                .collect(),
        ),
        _ => None,
    }
}

fn merge_entropy_val(a: &EntropyVal, b: &EntropyVal) -> EntropyVal {
    let expr_key = if a.expr_key.is_some() && a.expr_key == b.expr_key {
        a.expr_key.clone()
    } else {
        None
    };
    let max_width = match (a.max_width, b.max_width) {
        (Some(wa), Some(wb)) => Some(wa.min(wb)),
        _ => None,
    };
    let const_bits = if a.const_bits.is_some() && a.const_bits == b.const_bits {
        a.const_bits.clone()
    } else {
        None
    };
    let neg_of = if a.neg_of.is_some() && a.neg_of == b.neg_of {
        a.neg_of.clone()
    } else {
        None
    };
    let const_factor = if a.const_factor.is_some() && a.const_factor == b.const_factor {
        a.const_factor.clone()
    } else {
        None
    };
    let weaker = if a.bits_upper <= b.bits_upper { a } else { b };
    EntropyVal {
        bits_upper: weaker.bits_upper,
        sources: weaker.sources.clone(),
        bit_map: weaker.bit_map.clone(),
        expr_key,
        max_width,
        const_bits,
        neg_of,
        const_factor,
        tuple_elems: merge_entropy_vec(a.tuple_elems.as_deref(), b.tuple_elems.as_deref()),
        list_elems: merge_entropy_vec(a.list_elems.as_deref(), b.list_elems.as_deref()),
    }
}

fn merge_entropy_envs(before: &EntropyEnv, branches: &[EntropyEnv]) -> EntropyEnv {
    let mut keys = std::collections::BTreeSet::new();
    for k in before.keys() {
        keys.insert(k.clone());
    }
    for br in branches {
        for k in br.keys() {
            keys.insert(k.clone());
        }
    }
    let mut out = EntropyEnv::new();
    for k in keys {
        let mut merged: Option<EntropyVal> = None;
        for br in branches {
            let candidate = br.get(&k).or_else(|| before.get(&k));
            if let Some(ev) = candidate {
                merged = Some(match merged {
                    Some(prev) => merge_entropy_val(&prev, ev),
                    None => ev.clone(),
                });
            }
        }
        if let Some(ev) = merged {
            out.insert(k, ev);
        }
    }
    out
}

fn eval_fn_return_entropy(
    callee_expr: &Expr,
    args: &[proofoven_syntax::CallArg],
    caller_entropy: &EntropyEnv,
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
    fn_defs: &FnDefs,
    depth: usize,
) -> Option<EntropyVal> {
    let full = callee_root_name(callee_expr)?;
    let (params, body) = fn_defs.get(&full).or_else(|| {
        if full.contains('.') {
            None
        } else {
            fn_defs.get(full.as_str())
        }
    })?;
    if depth >= MAX_HELPER_DEPTH {
        // DS:EXT-GW5-14 / Kimi:RT-7-3: fail closed at helper depth cutoff
        // instead of returning `None` (which fell back to nominal 128 bits).
        return Some(cutoff_entropy(Some(canonical_expr_key(callee_expr))));
    }
    let mut fn_env = EntropyEnv::new();
    let mut pos_idx = 0usize;
    for arg in args {
        let bound_name = if let Some(n) = &arg.name {
            params.iter().find(|p| &p.name == n).map(|p| p.name.clone())
        } else {
            let p = params.get(pos_idx).map(|p| p.name.clone());
            pos_idx += 1;
            p
        };
        if let Some(pname) = bound_name {
            if let Some(ev) = expr_entropy_val(
                &arg.value.node,
                caller_entropy,
                env,
                aliases,
                fn_defs,
                depth + 1,
            ) {
                fn_env.insert(pname, ev);
            }
        }
    }
    let mut returns = Vec::new();
    let mut next_id = 0usize;
    let ns = format!("fn#{depth}#");
    let mut dummy_keys = Vec::new();
    collect_fn_returns(
        body,
        &mut fn_env,
        env,
        aliases,
        fn_defs,
        depth + 1,
        &ns,
        &mut next_id,
        &mut dummy_keys,
        &mut returns,
    );
    let mut merged: Option<EntropyVal> = None;
    for r in returns {
        merged = Some(match merged {
            Some(prev) => merge_entropy_val(&prev, &r),
            None => r,
        });
    }
    merged
}

fn collect_pattern_idents(pattern: &Pattern, out: &mut BTreeSet<String>) {
    match pattern {
        Pattern::Ident(name) => {
            out.insert(name.clone());
        }
        Pattern::Tuple(pats) => {
            for p in pats {
                collect_pattern_idents(p, out);
            }
        }
        Pattern::Constructor { args, .. } => {
            for p in args {
                collect_pattern_idents(p, out);
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn bind_match_pattern_from_val(
    pattern: &Pattern,
    scrutinee_expr: &Expr,
    ev: Option<&EntropyVal>,
    entropy: &mut EntropyEnv,
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
    fn_defs: &FnDefs,
    depth: usize,
) {
    match pattern {
        Pattern::Ident(var) => match ev {
            Some(val) => {
                entropy.insert(var.clone(), val.clone());
            }
            None => {
                entropy.remove(var);
            }
        },
        Pattern::Wildcard | Pattern::Literal(_) => {}
        Pattern::Tuple(pats) => {
            if let Some(val) = ev
                && let Some(elems) = &val.tuple_elems
                && elems.len() == pats.len()
            {
                for (p, el) in pats.iter().zip(elems.iter()) {
                    bind_match_pattern_from_val(
                        p,
                        scrutinee_expr,
                        Some(el),
                        entropy,
                        env,
                        aliases,
                        fn_defs,
                        depth,
                    );
                }
            } else if let Expr::Tuple(es) = scrutinee_expr
                && es.len() == pats.len()
            {
                for (p, e) in pats.iter().zip(es.iter()) {
                    let sub_ev = expr_entropy_val(&e.node, entropy, env, aliases, fn_defs, depth);
                    bind_match_pattern_from_val(
                        p,
                        &e.node,
                        sub_ev.as_ref(),
                        entropy,
                        env,
                        aliases,
                        fn_defs,
                        depth,
                    );
                }
            } else {
                for p in pats {
                    bind_match_pattern_from_val(
                        p,
                        scrutinee_expr,
                        ev,
                        entropy,
                        env,
                        aliases,
                        fn_defs,
                        depth,
                    );
                }
            }
        }
        Pattern::Constructor { args, .. } => {
            if let Expr::Call { args: call_args, .. } = scrutinee_expr
                && call_args.len() == args.len()
            {
                for (p, ca) in args.iter().zip(call_args.iter()) {
                    let sub_ev =
                        expr_entropy_val(&ca.value.node, entropy, env, aliases, fn_defs, depth);
                    bind_match_pattern_from_val(
                        p,
                        &ca.value.node,
                        sub_ev.as_ref().or(ev),
                        entropy,
                        env,
                        aliases,
                        fn_defs,
                        depth,
                    );
                }
            } else {
                for p in args {
                    bind_match_pattern_from_val(
                        p,
                        scrutinee_expr,
                        ev,
                        entropy,
                        env,
                        aliases,
                        fn_defs,
                        depth,
                    );
                }
            }
        }
        Pattern::Index { .. } | Pattern::Field { .. } => {}
    }
}

fn restore_pattern_scoped_vars(
    arm_env: &mut EntropyEnv,
    outer: &EntropyEnv,
    pat_vars: &BTreeSet<String>,
) {
    for v in pat_vars {
        match outer.get(v) {
            Some(prev) => {
                arm_env.insert(v.clone(), prev.clone());
            }
            None => {
                arm_env.remove(v);
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_fn_returns(
    stmts: &[Spanned<Stmt>],
    entropy: &mut EntropyEnv,
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
    fn_defs: &FnDefs,
    depth: usize,
    ns: &str,
    next_sample_id: &mut usize,
    out_keys: &mut Vec<f64>,
    returns: &mut Vec<EntropyVal>,
) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, ty, value } => {
                record_assign_pattern(
                    pattern,
                    ty.as_ref(),
                    &value.node,
                    entropy,
                    env,
                    aliases,
                    fn_defs,
                    depth,
                );
            }
            Stmt::Recv { pattern, source, .. } => {
                record_assign_pattern(
                    pattern,
                    None,
                    &source.node,
                    entropy,
                    env,
                    aliases,
                    fn_defs,
                    depth,
                );
            }
            Stmt::Sample { pattern, dist } => {
                record_sample_pattern(pattern, &dist.node, env, ns, next_sample_id, entropy);
            }
            Stmt::Return(Some(e)) => {
                if let Some(ev) = expr_entropy_val(&e.node, entropy, env, aliases, fn_defs, depth) {
                    returns.push(ev);
                }
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                let mut then_env = entropy.clone();
                collect_fn_returns(
                    then_branch,
                    &mut then_env,
                    env,
                    aliases,
                    fn_defs,
                    depth,
                    ns,
                    next_sample_id,
                    out_keys,
                    returns,
                );
                let mut else_env = entropy.clone();
                if let Some(eb) = else_branch {
                    collect_fn_returns(
                        eb,
                        &mut else_env,
                        env,
                        aliases,
                        fn_defs,
                        depth,
                        ns,
                        next_sample_id,
                        out_keys,
                        returns,
                    );
                }
                *entropy = merge_entropy_envs(entropy, &[then_env, else_env]);
            }
            Stmt::Match { scrutinee, arms } => {
                if !arms.is_empty() {
                    let scrut_ev =
                        expr_entropy_val(&scrutinee.node, entropy, env, aliases, fn_defs, depth);
                    let mut branch_envs = Vec::with_capacity(arms.len());
                    for (pat, body) in arms {
                        let mut arm_env = entropy.clone();
                        let mut pat_vars = BTreeSet::new();
                        collect_pattern_idents(pat, &mut pat_vars);
                        bind_match_pattern_from_val(
                            pat,
                            &scrutinee.node,
                            scrut_ev.as_ref(),
                            &mut arm_env,
                            env,
                            aliases,
                            fn_defs,
                            depth,
                        );
                        collect_fn_returns(
                            body,
                            &mut arm_env,
                            env,
                            aliases,
                            fn_defs,
                            depth,
                            ns,
                            next_sample_id,
                            out_keys,
                            returns,
                        );
                        restore_pattern_scoped_vars(&mut arm_env, entropy, &pat_vars);
                        branch_envs.push(arm_env);
                    }
                    *entropy = merge_entropy_envs(entropy, &branch_envs);
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                let mut loop_env = entropy.clone();
                collect_fn_returns(
                    body,
                    &mut loop_env,
                    env,
                    aliases,
                    fn_defs,
                    depth,
                    ns,
                    next_sample_id,
                    out_keys,
                    returns,
                );
                *entropy = merge_entropy_envs(entropy, &[entropy.clone(), loop_env]);
            }
            _ => {}
        }
    }
}

fn eval_const_bits_opt(expr: &Expr, env: &NumericEnv) -> Option<ConstBits> {
    match expr {
        Expr::Int(n) if *n >= 0 => Some(ConstBits::from_u128(*n as u128)),
        Expr::BigInt(s) => ConstBits::parse_str(s),
        Expr::Bits { raw, .. } => ConstBits::parse_str(raw),
        Expr::HexBytes(bs) => ConstBits::from_be_bytes(bs),
        _ => eval_expr_numeric(expr, env).and_then(|v| {
            if v.is_finite() && v >= 0.0 && (v - v.round()).abs() < 1e-9 && v <= (u128::MAX as f64)
            {
                Some(ConstBits::from_u128(v.round() as u128))
            } else {
                None
            }
        }),
    }
}

#[allow(clippy::too_many_arguments)]
fn eval_conversion_builtin_entropy(
    callee_expr: &Expr,
    args: &[proofoven_syntax::CallArg],
    entropy: &EntropyEnv,
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
    fn_defs: &FnDefs,
    depth: usize,
    full_expr: &Expr,
) -> Option<EntropyVal> {
    let full = callee_root_name(callee_expr)?;
    let short = full.rsplit('.').next().unwrap_or(&full);
    if fn_defs.contains_key(&full) || fn_defs.contains_key(short) {
        return None;
    }
    let norm = proofoven_ir::assumptions::normalize_ident_key(short);
    let preserves_bit_order = match norm.as_str() {
        "int" | "nat" | "bits" | "bytes" | "word" | "byte" | "tobytesbe" | "frombytesbe" => true,
        "tobytesle" | "frombytesle" => false,
        _ => return None,
    };
    let first_arg = args.first()?;
    let mut ev = expr_entropy_val(&first_arg.value.node, entropy, env, aliases, fn_defs, depth)?;
    let explicit_width = match norm.as_str() {
        "byte" => Some(8.0),
        "bits" | "word" => args
            .get(1)
            .and_then(|a| eval_expr_numeric(&a.value.node, env))
            .filter(|w| w.is_finite() && *w >= 0.0),
        "tobytesbe" | "tobytesle" => args
            .get(1)
            .and_then(|a| eval_expr_numeric(&a.value.node, env))
            .filter(|w| w.is_finite() && *w >= 0.0)
            .map(|n| n * 8.0),
        _ => None,
    };
    if !preserves_bit_order {
        ev.bit_map = None;
    }
    if let Some(w) = explicit_width {
        let wu = if w >= (MAX_CONST_BITS as f64) {
            MAX_CONST_BITS as u64
        } else {
            w.round() as u64
        };
        if ev.max_width.is_some_and(|prev| w < prev) {
            ev = slice_entropy_val(ev, 0, wu, canonical_expr_key(full_expr));
        } else {
            ev.max_width = Some(w);
            ev.bits_upper = cap_by_width(ev.bits_upper.min(sum_sources(&ev.sources)), ev.max_width);
            ev.expr_key = Some(canonical_expr_key(full_expr));
        }
    } else {
        ev.expr_key = Some(canonical_expr_key(full_expr));
    }
    Some(ev)
}

fn expr_entropy_val(
    expr: &Expr,
    entropy: &EntropyEnv,
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
    fn_defs: &FnDefs,
    depth: usize,
) -> Option<EntropyVal> {
    match expr {
        Expr::Ident(id) => match entropy.get(id) {
            Some(ev) => Some(ev.clone()),
            None => env.get(id).map(|&v| {
                let c = if v.is_finite()
                    && v >= 0.0
                    && (v - v.round()).abs() < 1e-9
                    && v <= (u128::MAX as f64)
                {
                    Some(ConstBits::from_u128(v.round() as u128))
                } else {
                    None
                };
                match c {
                    Some(cv) => zero_const_entropy(cv, Some(id.clone()), None),
                    None => zero_entropy(Some(id.clone()), None),
                }
            }),
        },
        Expr::Bits { raw, width } => match ConstBits::parse_str(raw) {
            Some(cv) => Some(zero_const_entropy(
                cv,
                Some(canonical_expr_key(expr)),
                width.map(|w| w as f64),
            )),
            None => Some(zero_entropy(
                Some(canonical_expr_key(expr)),
                width.map(|w| w as f64),
            )),
        },
        Expr::Int(n) => {
            if *n >= 0 {
                Some(zero_const_entropy(
                    ConstBits::from_u128(*n as u128),
                    Some(canonical_expr_key(expr)),
                    None,
                ))
            } else {
                Some(zero_entropy(Some(canonical_expr_key(expr)), None))
            }
        }
        Expr::BigInt(s) => match ConstBits::parse_str(s) {
            Some(cv) => Some(zero_const_entropy(cv, Some(canonical_expr_key(expr)), None)),
            None => Some(zero_entropy(Some(canonical_expr_key(expr)), None)),
        },
        Expr::HexBytes(bs) => match ConstBits::from_be_bytes(bs) {
            Some(cv) => Some(zero_const_entropy(
                cv,
                Some(canonical_expr_key(expr)),
                Some((bs.len() * 8) as f64),
            )),
            None => Some(zero_entropy(
                Some(canonical_expr_key(expr)),
                Some((bs.len() * 8) as f64),
            )),
        },
        Expr::Float(_) | Expr::Bool(_) | Expr::Str(_) => {
            Some(zero_entropy(Some(canonical_expr_key(expr)), None))
        }
        Expr::Tuple(xs) => {
            let elems: Option<Vec<EntropyVal>> = xs
                .iter()
                .map(|x| expr_entropy_val(&x.node, entropy, env, aliases, fn_defs, depth))
                .collect();
            let elems = elems?;
            let mut sources = SourceMap::new();
            let mut width_sum = Some(0.0);
            for el in &elems {
                sources = combine_sources(&sources, &el.sources);
                width_sum = match (width_sum, el.max_width) {
                    (Some(ws), Some(ew)) => Some(ws + ew),
                    _ => None,
                };
            }
            let bits_upper = cap_by_width(sum_sources(&sources), width_sum);
            Some(EntropyVal {
                bits_upper,
                sources,
                bit_map: None,
                expr_key: Some(canonical_expr_key(expr)),
                max_width: width_sum,
                const_bits: None,
                neg_of: None,
                const_factor: None,
                tuple_elems: Some(elems),
                list_elems: None,
            })
        }
        Expr::List(xs) => {
            let elems: Option<Vec<EntropyVal>> = xs
                .iter()
                .map(|x| expr_entropy_val(&x.node, entropy, env, aliases, fn_defs, depth))
                .collect();
            let elems = elems?;
            let mut sources = SourceMap::new();
            let mut width_sum = Some(0.0);
            for el in &elems {
                sources = combine_sources(&sources, &el.sources);
                width_sum = match (width_sum, el.max_width) {
                    (Some(ws), Some(ew)) => Some(ws + ew),
                    _ => None,
                };
            }
            let bits_upper = cap_by_width(sum_sources(&sources), width_sum);
            Some(EntropyVal {
                bits_upper,
                sources,
                bit_map: None,
                expr_key: Some(canonical_expr_key(expr)),
                max_width: width_sum,
                const_bits: None,
                neg_of: None,
                const_factor: None,
                tuple_elems: None,
                list_elems: Some(elems),
            })
        }
        Expr::Binary { op, lhs, rhs } => {
            let l_raw = canonical_expr_key(&lhs.node);
            let r_raw = canonical_expr_key(&rhs.node);
            let l_opt = expr_entropy_val(&lhs.node, entropy, env, aliases, fn_defs, depth);
            let r_opt = expr_entropy_val(&rhs.node, entropy, env, aliases, fn_defs, depth);
            let combined_w_max = match (
                l_opt.as_ref().and_then(|v| v.max_width),
                r_opt.as_ref().and_then(|v| v.max_width),
            ) {
                (Some(lw), Some(rw)) => Some(lw.max(rw)),
                (Some(_), None) | (None, Some(_)) | (None, None) => None,
            };
            match op {
                BinOp::Xor => {
                    if let Some(l) = l_opt.as_ref()
                        && let Some(r) = r_opt.as_ref()
                    {
                        if r.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                            return Some(l.clone());
                        }
                        if l.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                            return Some(r.clone());
                        }
                    }
                    if same_expr_key(&l_raw, &r_raw, l_opt.as_ref(), r_opt.as_ref()) {
                        return Some(zero_const_entropy(
                            ConstBits::zero(),
                            Some("0".to_string()),
                            combined_w_max,
                        ));
                    }
                    let l = l_opt?;
                    let r = r_opt?;
                    let sources = combine_sources(&l.sources, &r.sources);
                    let bit_map = match (&l.const_bits, &r.const_bits) {
                        (Some(_), Some(_)) => Some(Vec::new()),
                        (None, Some(_)) => l.bit_map.clone(),
                        (Some(_), None) => r.bit_map.clone(),
                        (None, None) => match (l.bit_map.as_deref(), r.bit_map.as_deref()) {
                            (Some(lb), Some(rb)) => union_disjoint_bit_maps(lb, rb),
                            _ => None,
                        },
                    };
                    let max_width = combined_w_max;
                    let mut bits_upper = cap_by_width(sum_sources(&sources), max_width);
                    if let (None, None) = (&l.const_bits, &r.const_bits)
                        && let (Some(lb), Some(rb)) = (l.bit_map.as_deref(), r.bit_map.as_deref())
                    {
                        bits_upper = bits_upper.min(union_out_bit_width(lb, rb));
                    }
                    Some(EntropyVal {
                        bits_upper,
                        sources,
                        bit_map,
                        expr_key: Some(canonical_expr_key(expr)),
                        max_width,
                        const_bits: match (&l.const_bits, &r.const_bits) {
                            (Some(a), Some(b)) => Some(a.bit_xor(b)),
                            _ => None,
                        },
                        neg_of: None,
                        const_factor: None,
                        tuple_elems: None,
                        list_elems: None,
                    })
                }
                BinOp::Concat => {
                    let l = l_opt?;
                    let r = r_opt?;
                    let max_width = match (l.max_width, r.max_width) {
                        (Some(lw), Some(rw)) => Some(lw + rw),
                        _ => None,
                    };
                    let bit_map = match (l.bit_map.as_deref(), r.bit_map.as_deref(), r.max_width) {
                        (Some(lb), Some(rb), Some(rw))
                            if rw.is_finite()
                                && rw >= 0.0
                                && (rw - rw.round()).abs() < 1e-9 =>
                        {
                            let rwu = rw.round() as u64;
                            shift_left_bit_map(lb, rwu, None)
                                .and_then(|shifted| union_disjoint_bit_maps(&shifted, rb))
                        }
                        _ => None,
                    };
                    let const_bits = match (&l.const_bits, &r.const_bits, r.max_width) {
                        (Some(a), Some(b), Some(rw))
                            if rw.is_finite()
                                && rw >= 0.0
                                && rw <= (MAX_CONST_BITS as f64)
                                && (rw - rw.round()).abs() < 1e-9 =>
                        {
                            let rwu = rw.round() as usize;
                            a.shl_checked(rwu).map(|s| s.bit_or(b))
                        }
                        _ => None,
                    };
                    let sources = combine_sources(&l.sources, &r.sources);
                    let identical = same_expr_key(&l_raw, &r_raw, Some(&l), Some(&r));
                    let combined_bits = if identical {
                        l.bits_upper.max(r.bits_upper)
                    } else {
                        (l.bits_upper + r.bits_upper).min(sum_sources(&sources))
                    };
                    let bits_upper = cap_by_width(combined_bits, max_width);
                    Some(EntropyVal {
                        bits_upper,
                        sources,
                        bit_map,
                        expr_key: Some(canonical_expr_key(expr)),
                        max_width,
                        const_bits,
                        neg_of: None,
                        const_factor: None,
                        tuple_elems: None,
                        list_elems: None,
                    })
                }
                BinOp::Sub => {
                    if let Some(l) = l_opt.as_ref()
                        && let Some(r) = r_opt.as_ref()
                    {
                        if r.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                            return Some(l.clone());
                        }
                        if l.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                            let mut neg = r.clone();
                            neg.neg_of = r.expr_key.clone().or_else(|| Some(r_raw.clone()));
                            neg.expr_key = Some(canonical_expr_key(expr));
                            neg.bit_map = None;
                            neg.const_bits = if r.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                                Some(ConstBits::zero())
                            } else {
                                None
                            };
                            return Some(neg);
                        }
                    }
                    if same_expr_key(&l_raw, &r_raw, l_opt.as_ref(), r_opt.as_ref()) {
                        return Some(zero_const_entropy(
                            ConstBits::zero(),
                            Some("0".to_string()),
                            combined_w_max,
                        ));
                    }
                    let l = l_opt?;
                    let r = r_opt?;
                    let sources = combine_sources(&l.sources, &r.sources);
                    let max_width = combined_w_max;
                    let bits_upper = cap_by_width(sum_sources(&sources), max_width);
                    Some(EntropyVal {
                        bits_upper,
                        sources,
                        bit_map: None,
                        expr_key: Some(canonical_expr_key(expr)),
                        max_width,
                        const_bits: match (&l.const_bits, &r.const_bits) {
                            (Some(a), Some(b)) => a.sub_checked(b),
                            _ => None,
                        },
                        neg_of: None,
                        const_factor: None,
                        tuple_elems: None,
                        list_elems: None,
                    })
                }
                BinOp::Add => {
                    if let Some(l) = l_opt.as_ref()
                        && let Some(r) = r_opt.as_ref()
                    {
                        if r.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                            return Some(l.clone());
                        }
                        if l.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                            return Some(r.clone());
                        }
                        let l_cancels_r = l.neg_of.as_deref().is_some_and(|n| {
                            r.expr_key.as_deref() == Some(n) || r_raw == n
                        });
                        let r_cancels_l = r.neg_of.as_deref().is_some_and(|n| {
                            l.expr_key.as_deref() == Some(n) || l_raw == n
                        });
                        if l_cancels_r || r_cancels_l {
                            return Some(zero_const_entropy(
                                ConstBits::zero(),
                                Some("0".to_string()),
                                combined_w_max,
                            ));
                        }
                    }
                    let l = l_opt?;
                    let r = r_opt?;
                    let sources = combine_sources(&l.sources, &r.sources);
                    let max_width = combined_w_max;
                    let identical = same_expr_key(&l_raw, &r_raw, Some(&l), Some(&r));
                    let raw_bits = if identical {
                        l.bits_upper.max(r.bits_upper)
                    } else {
                        sum_sources(&sources)
                    };
                    let bits_upper = cap_by_width(raw_bits, max_width);
                    Some(EntropyVal {
                        bits_upper,
                        sources,
                        bit_map: None,
                        expr_key: Some(canonical_expr_key(expr)),
                        max_width,
                        const_bits: match (&l.const_bits, &r.const_bits) {
                            (Some(a), Some(b)) => a.add(b),
                            _ => None,
                        },
                        neg_of: None,
                        const_factor: None,
                        tuple_elems: None,
                        list_elems: None,
                    })
                }
                BinOp::BitAnd => {
                    let l = l_opt?;
                    let r = r_opt?;
                    if l.const_bits.as_ref().is_some_and(ConstBits::is_zero)
                        || r.const_bits.as_ref().is_some_and(ConstBits::is_zero)
                    {
                        return Some(zero_const_entropy(
                            ConstBits::zero(),
                            Some("0".to_string()),
                            combined_w_max,
                        ));
                    }
                    if let (Some(a), Some(b)) = (&l.const_bits, &r.const_bits) {
                        return Some(zero_const_entropy(
                            a.bit_and(b),
                            Some(canonical_expr_key(expr)),
                            combined_w_max,
                        ));
                    }
                    if same_expr_key(&l_raw, &r_raw, Some(&l), Some(&r)) {
                        return Some(l);
                    }
                    // Kimi:RT-3-9: When one operand is a constant mask, intersect the other
                    // operand's surviving bit provenance with the mask's set bits instead of
                    // taking `min(x.bits_upper, mask.bits_upper = 0.0)`.
                    let masked_pair = match (&l.const_bits, &r.const_bits) {
                        (None, Some(m)) => Some((&l, m)),
                        (Some(m), None) => Some((&r, m)),
                        _ => None,
                    };
                    if let Some((val, mask)) = masked_pair {
                        let mask_pop = mask.count_ones() as f64;
                        let mask_bl = mask.bit_len() as f64;
                        let max_width = Some(val.max_width.map_or(mask_bl, |w| w.min(mask_bl)));
                        let (bit_map, sources) = match (
                            val.bit_map.as_deref(),
                            mask.set_bit_intervals(MAX_BIT_INTERVALS),
                        ) {
                            (Some(segs), Some(mask_ivs)) => match mask_bit_map(segs, &mask_ivs) {
                                Some(ms) => {
                                    let s = bit_map_to_sources(&ms);
                                    (Some(ms), s)
                                }
                                None => (None, cap_sources_total(&val.sources, mask_pop)),
                            },
                            _ => (None, cap_sources_total(&val.sources, mask_pop)),
                        };
                        let bits_upper = cap_by_width(
                            val.bits_upper.min(sum_sources(&sources)).min(mask_pop),
                            max_width,
                        );
                        return Some(EntropyVal {
                            bits_upper,
                            sources,
                            bit_map,
                            expr_key: Some(canonical_expr_key(expr)),
                            max_width,
                            const_bits: None,
                            neg_of: None,
                            const_factor: None,
                            tuple_elems: None,
                            list_elems: None,
                        });
                    }
                    let sources = combine_sources(&l.sources, &r.sources);
                    let max_width = combined_w_max;
                    let bits_upper = cap_by_width(
                        l.bits_upper.min(r.bits_upper).min(sum_sources(&sources)),
                        max_width,
                    );
                    Some(EntropyVal {
                        bits_upper,
                        sources,
                        bit_map: None,
                        expr_key: Some(canonical_expr_key(expr)),
                        max_width,
                        const_bits: None,
                        neg_of: None,
                        const_factor: None,
                        tuple_elems: None,
                        list_elems: None,
                    })
                }
                BinOp::BitOr => {
                    let l = l_opt?;
                    let r = r_opt?;
                    if r.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                        return Some(l);
                    }
                    if l.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                        return Some(r);
                    }
                    if let (Some(a), Some(b)) = (&l.const_bits, &r.const_bits) {
                        return Some(zero_const_entropy(
                            a.bit_or(b),
                            Some(canonical_expr_key(expr)),
                            combined_w_max,
                        ));
                    }
                    if same_expr_key(&l_raw, &r_raw, Some(&l), Some(&r)) {
                        return Some(l);
                    }
                    let const_or_pair = match (&l.const_bits, &r.const_bits) {
                        (Some(m), None) => Some((&r, m)),
                        (None, Some(m)) => Some((&l, m)),
                        _ => None,
                    };
                    if let Some((val, mask)) = const_or_pair {
                        let max_width = combined_w_max;
                        let (bit_map, sources) = match (
                            val.bit_map.as_deref(),
                            mask.set_bit_intervals(MAX_BIT_INTERVALS),
                        ) {
                            (Some(segs), Some(mask_ivs)) => {
                                match clear_mask_from_bit_map(segs, &mask_ivs) {
                                    Some(cleared) => {
                                        let s = bit_map_to_sources(&cleared);
                                        (Some(cleared), s)
                                    }
                                    None => (None, val.sources.clone()),
                                }
                            }
                            _ => (None, val.sources.clone()),
                        };
                        let mut bits_upper = cap_by_width(
                            val.bits_upper.min(sum_sources(&sources)),
                            max_width,
                        );
                        if let Some(w) = val.max_width
                            && w.is_finite()
                            && w >= 0.0
                            && w <= MAX_CONST_BITS as f64
                        {
                            let wu = w.round() as usize;
                            let fixed_ones = mask.low_bits_ones_count(wu);
                            let free_bits = wu.saturating_sub(fixed_ones) as f64;
                            bits_upper = bits_upper.min(free_bits);
                        }
                        return Some(EntropyVal {
                            bits_upper,
                            sources,
                            bit_map,
                            expr_key: Some(canonical_expr_key(expr)),
                            max_width,
                            const_bits: None,
                            neg_of: None,
                            const_factor: None,
                            tuple_elems: None,
                            list_elems: None,
                        });
                    }
                    let sources = combine_sources(&l.sources, &r.sources);
                    let bit_map = match (l.bit_map.as_deref(), r.bit_map.as_deref()) {
                        (Some(lb), Some(rb)) => union_disjoint_bit_maps(lb, rb),
                        _ => None,
                    };
                    let max_width = combined_w_max;
                    let mut bits_upper = cap_by_width(
                        (l.bits_upper + r.bits_upper).min(sum_sources(&sources)),
                        max_width,
                    );
                    if let (Some(lb), Some(rb)) = (l.bit_map.as_deref(), r.bit_map.as_deref()) {
                        bits_upper = bits_upper.min(union_out_bit_width(lb, rb));
                    }
                    Some(EntropyVal {
                        bits_upper,
                        sources,
                        bit_map,
                        expr_key: Some(canonical_expr_key(expr)),
                        max_width,
                        const_bits: None,
                        neg_of: None,
                        const_factor: None,
                        tuple_elems: None,
                        list_elems: None,
                    })
                }
                BinOp::Mul => {
                    let l = l_opt?;
                    let r = r_opt?;
                    if l.const_bits.as_ref().is_some_and(ConstBits::is_zero)
                        || r.const_bits.as_ref().is_some_and(ConstBits::is_zero)
                    {
                        return Some(zero_const_entropy(
                            ConstBits::zero(),
                            Some("0".to_string()),
                            combined_w_max,
                        ));
                    }
                    if r.const_bits.as_ref().is_some_and(ConstBits::is_one) {
                        return Some(l);
                    }
                    if l.const_bits.as_ref().is_some_and(ConstBits::is_one) {
                        return Some(r);
                    }
                    let const_bits = match (&l.const_bits, &r.const_bits) {
                        (Some(a), Some(b)) => a.mul_checked(b),
                        _ => None,
                    };
                    let const_factor = match (&l.const_bits, &r.const_bits) {
                        (Some(c), _) if !c.is_zero() => r
                            .const_factor
                            .clone()
                            .unwrap_or_else(ConstBits::one)
                            .mul_checked(c),
                        (_, Some(c)) if !c.is_zero() => l
                            .const_factor
                            .clone()
                            .unwrap_or_else(ConstBits::one)
                            .mul_checked(c),
                        _ => match (&l.const_factor, &r.const_factor) {
                            (Some(a), Some(b)) => a.mul_checked(b),
                            (Some(a), None) | (None, Some(a)) => Some(a.clone()),
                            (None, None) => None,
                        },
                    };
                    let sources = combine_sources(&l.sources, &r.sources);
                    let max_width = match (l.max_width, r.max_width) {
                        (Some(lw), Some(rw)) => Some(lw + rw),
                        _ => None,
                    };
                    let bits_upper = cap_by_width(sum_sources(&sources), max_width);
                    Some(EntropyVal {
                        bits_upper,
                        sources,
                        bit_map: None,
                        expr_key: Some(canonical_expr_key(expr)),
                        max_width,
                        const_bits,
                        neg_of: None,
                        const_factor,
                        tuple_elems: None,
                        list_elems: None,
                    })
                }
                BinOp::Div => {
                    if same_expr_key(&l_raw, &r_raw, l_opt.as_ref(), r_opt.as_ref()) {
                        return Some(zero_const_entropy(
                            ConstBits::one(),
                            Some("1".to_string()),
                            combined_w_max,
                        ));
                    }
                    let l = l_opt?;
                    let r = r_opt?;
                    if r.const_bits.as_ref().is_some_and(ConstBits::is_one) {
                        return Some(l);
                    }
                    if l.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                        return Some(zero_const_entropy(
                            ConstBits::zero(),
                            Some("0".to_string()),
                            l.max_width,
                        ));
                    }
                    if let (Some(a), Some(b)) = (&l.const_bits, &r.const_bits)
                        && !b.is_zero()
                        && let Some((q, _)) = a.div_rem(b)
                    {
                        return Some(zero_const_entropy(
                            q,
                            Some(canonical_expr_key(expr)),
                            l.max_width,
                        ));
                    }
                    let sources = combine_sources(&l.sources, &r.sources);
                    let mut max_width = l.max_width;
                    let mut bits_upper = l.bits_upper.min(sum_sources(&sources));
                    if let (Some(w), Some(d)) = (l.max_width, &r.const_bits)
                        && let Some(log2_d) = d.log2_approx()
                        && log2_d > 0.0
                    {
                        let capped = (w - log2_d).max(0.0);
                        max_width = Some(capped);
                        bits_upper = bits_upper.min(capped);
                    }
                    bits_upper = cap_by_width(bits_upper, max_width);
                    Some(EntropyVal {
                        bits_upper,
                        sources,
                        bit_map: None,
                        expr_key: Some(canonical_expr_key(expr)),
                        max_width,
                        const_bits: None,
                        neg_of: None,
                        const_factor: None,
                        tuple_elems: None,
                        list_elems: None,
                    })
                }
                BinOp::Pow => {
                    let r = r_opt?;
                    if r.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                        return Some(zero_const_entropy(
                            ConstBits::one(),
                            Some("1".to_string()),
                            combined_w_max,
                        ));
                    }
                    let l = l_opt?;
                    if r.const_bits.as_ref().is_some_and(ConstBits::is_one) {
                        return Some(l);
                    }
                    if l.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                        return Some(zero_const_entropy(
                            ConstBits::zero(),
                            Some("0".to_string()),
                            l.max_width,
                        ));
                    }
                    if l.const_bits.as_ref().is_some_and(ConstBits::is_one) {
                        return Some(zero_const_entropy(
                            ConstBits::one(),
                            Some("1".to_string()),
                            l.max_width,
                        ));
                    }
                    let const_bits = match (&l.const_bits, &r.const_bits) {
                        (Some(a), Some(b)) => b.to_usize().and_then(|e| a.pow_checked(e)),
                        _ => None,
                    };
                    let sources = combine_sources(&l.sources, &r.sources);
                    let bits_upper = if const_bits.is_some()
                        || (l.const_bits.is_some() && r.const_bits.is_some())
                    {
                        0.0
                    } else {
                        sum_sources(&sources)
                    };
                    Some(EntropyVal {
                        bits_upper,
                        sources,
                        bit_map: None,
                        expr_key: Some(canonical_expr_key(expr)),
                        max_width: None,
                        const_bits,
                        neg_of: None,
                        const_factor: None,
                        tuple_elems: None,
                        list_elems: None,
                    })
                }
                BinOp::Mod => {
                    // DS:EXT-GW5-132 / Kimi:RT-7-2: `k % k == 0` identically.
                    if same_expr_key(&l_raw, &r_raw, l_opt.as_ref(), r_opt.as_ref()) {
                        return Some(zero_const_entropy(
                            ConstBits::zero(),
                            Some("0".to_string()),
                            combined_w_max,
                        ));
                    }
                    let l = l_opt?;
                    let r = r_opt?;
                    if l.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                        return Some(zero_const_entropy(
                            ConstBits::zero(),
                            Some("0".to_string()),
                            Some(0.0),
                        ));
                    }
                    let mod_val = r
                        .const_bits
                        .clone()
                        .or_else(|| eval_const_bits_opt(&rhs.node, env));
                    if let Some(m) = mod_val {
                        if m.is_zero() || m.is_one() {
                            return Some(zero_const_entropy(
                                ConstBits::zero(),
                                Some("0".to_string()),
                                Some(0.0),
                            ));
                        }
                        let factor = l.const_factor.clone().unwrap_or_else(ConstBits::one);
                        let g = ConstBits::gcd(factor, m.clone());
                        let eff_m = m.div_rem(&g).map(|(q, _)| q).unwrap_or_else(|| m.clone());
                        if eff_m.is_zero() || eff_m.is_one() {
                            return Some(zero_const_entropy(
                                ConstBits::zero(),
                                Some("0".to_string()),
                                Some(0.0),
                            ));
                        }
                        let cap_bits = eff_m.log2_approx().unwrap_or(0.0);
                        let sources = combine_sources(&l.sources, &r.sources);
                        let max_width = Some(l.max_width.map_or(cap_bits, |w| w.min(cap_bits)));
                        let bits_upper = l.bits_upper.min(cap_bits);
                        return Some(EntropyVal {
                            bits_upper: cap_by_width(bits_upper, max_width),
                            sources,
                            bit_map: None,
                            expr_key: Some(canonical_expr_key(expr)),
                            max_width,
                            const_bits: l
                                .const_bits
                                .as_ref()
                                .and_then(|lv| lv.div_rem(&m).map(|(_, rem)| rem)),
                            neg_of: None,
                            const_factor: None,
                            tuple_elems: None,
                            list_elems: None,
                        });
                    }
                    let sources = combine_sources(&l.sources, &r.sources);
                    let max_width = match (l.max_width, r.max_width) {
                        (Some(lw), Some(rw)) => Some(lw.min(rw)),
                        (Some(lw), None) => Some(lw),
                        (None, Some(rw)) => Some(rw),
                        (None, None) => None,
                    };
                    let bits_upper = cap_by_width(sum_sources(&sources), max_width);
                    Some(EntropyVal {
                        bits_upper,
                        sources,
                        bit_map: None,
                        expr_key: Some(canonical_expr_key(expr)),
                        max_width,
                        const_bits: None,
                        neg_of: None,
                        const_factor: None,
                        tuple_elems: None,
                        list_elems: None,
                    })
                }
                BinOp::Shr => {
                    let l = l_opt?;
                    let r = r_opt?;
                    let shift = r
                        .const_bits
                        .as_ref()
                        .map(ConstBits::to_f64_lossy)
                        .or_else(|| eval_expr_numeric(&rhs.node, env));
                    // Preserve the container width (matching `BinOp::Shl`): shifting right
                    // clears the high bits of the value rather than narrowing its type width,
                    // so `((k >> 64) << 64) | (k & 0xffffffffffffffff)` retains all 128 bits.
                    let max_width = l.max_width;
                    let (bit_map, sources) = match (l.bit_map.as_deref(), shift) {
                        (Some(segs), Some(s))
                            if s.is_finite() && s >= 0.0 && (s - s.round()).abs() < 1e-9 =>
                        {
                            let su = if s >= (MAX_CONST_BITS as f64) {
                                MAX_CONST_BITS as u64
                            } else {
                                s.round() as u64
                            };
                            match shift_right_bit_map(segs, su) {
                                Some(shifted) => {
                                    let src = bit_map_to_sources(&shifted);
                                    (Some(shifted), src)
                                }
                                None => (None, combine_sources(&l.sources, &r.sources)),
                            }
                        }
                        _ => (None, combine_sources(&l.sources, &r.sources)),
                    };
                    let bits_upper = match (l.max_width, shift) {
                        (Some(w), Some(s)) if w.is_finite() && s.is_finite() && s >= 0.0 => {
                            cap_by_width(
                                l.bits_upper.min(sum_sources(&sources)).min((w - s).max(0.0)),
                                max_width,
                            )
                        }
                        _ => cap_by_width(sum_sources(&sources), max_width),
                    };
                    Some(EntropyVal {
                        bits_upper,
                        sources,
                        bit_map,
                        expr_key: Some(canonical_expr_key(expr)),
                        max_width,
                        const_bits: match (&l.const_bits, shift) {
                            (Some(lv), Some(s)) if s.is_finite() && s >= 0.0 => {
                                let su = if s >= MAX_CONST_BITS as f64 {
                                    MAX_CONST_BITS
                                } else {
                                    s.round() as usize
                                };
                                Some(lv.shr(su))
                            }
                            _ => None,
                        },
                        neg_of: None,
                        const_factor: None,
                        tuple_elems: None,
                        list_elems: None,
                    })
                }
                BinOp::Shl => {
                    let l = l_opt?;
                    let r = r_opt?;
                    let shift = r
                        .const_bits
                        .clone()
                        .or_else(|| eval_const_bits_opt(&rhs.node, env));
                    let shift_f = shift
                        .as_ref()
                        .map(ConstBits::to_f64_lossy)
                        .or_else(|| eval_expr_numeric(&rhs.node, env));
                    if let (Some(w), Some(s)) = (l.max_width, shift_f)
                        && w.is_finite()
                        && s.is_finite()
                        && s >= w
                    {
                        return Some(zero_const_entropy(
                            ConstBits::zero(),
                            Some("0".to_string()),
                            l.max_width,
                        ));
                    }
                    let const_factor = match &shift {
                        Some(cb) => cb.to_usize().and_then(|s| {
                            l.const_factor
                                .clone()
                                .unwrap_or_else(ConstBits::one)
                                .shl_checked(s)
                        }),
                        None => l.const_factor.clone(),
                    };
                    let (bit_map, sources) = match (l.bit_map.as_deref(), shift_f) {
                        (Some(segs), Some(s))
                            if s.is_finite() && s >= 0.0 && (s - s.round()).abs() < 1e-9 =>
                        {
                            let su = if s >= (MAX_CONST_BITS as f64) {
                                MAX_CONST_BITS as u64
                            } else {
                                s.round() as u64
                            };
                            let width_u = l.max_width.and_then(|w| {
                                (w.is_finite() && w >= 0.0 && w <= (MAX_CONST_BITS as f64))
                                    .then_some(w.round() as u64)
                            });
                            match shift_left_bit_map(segs, su, width_u) {
                                Some(shifted) => {
                                    let src = bit_map_to_sources(&shifted);
                                    (Some(shifted), src)
                                }
                                None => (None, combine_sources(&l.sources, &r.sources)),
                            }
                        }
                        _ => (None, combine_sources(&l.sources, &r.sources)),
                    };
                    let mut bits_upper = cap_by_width(sum_sources(&sources), l.max_width);
                    // In ProofOven fixed-width semantics (`eval_bin_shl`), `x << s` shifts out
                    // the top `s` bits and fills the low `s` bits with zeros.
                    if let (Some(w), Some(s)) = (l.max_width, shift_f)
                        && w.is_finite()
                        && s.is_finite()
                        && s >= 0.0
                    {
                        bits_upper = bits_upper.min(l.bits_upper).min((w - s).max(0.0));
                    }
                    let const_bits = match (&l.const_bits, &shift) {
                        (Some(lv), Some(cb)) => cb.to_usize().and_then(|s| {
                            let shifted = lv.shl_checked(s)?;
                            if let Some(w) = l.max_width
                                && w.is_finite()
                                && w >= 0.0
                                && w <= MAX_CONST_BITS as f64
                            {
                                Some(shifted.truncate_bits(w.round() as usize))
                            } else {
                                Some(shifted)
                            }
                        }),
                        _ => None,
                    };
                    Some(EntropyVal {
                        bits_upper,
                        sources,
                        bit_map,
                        expr_key: Some(canonical_expr_key(expr)),
                        max_width: l.max_width,
                        const_bits,
                        neg_of: None,
                        const_factor,
                        tuple_elems: None,
                        list_elems: None,
                    })
                }
                _ => {
                    let l = l_opt?;
                    let r = r_opt?;
                    let sources = combine_sources(&l.sources, &r.sources);
                    let max_width = match (l.max_width, r.max_width) {
                        (Some(lw), Some(rw)) => Some(lw.max(rw)),
                        _ => None,
                    };
                    let bits_upper = cap_by_width(sum_sources(&sources), max_width);
                    Some(EntropyVal {
                        bits_upper,
                        sources,
                        bit_map: None,
                        expr_key: Some(canonical_expr_key(expr)),
                        max_width,
                        const_bits: None,
                        neg_of: None,
                        const_factor: None,
                        tuple_elems: None,
                        list_elems: None,
                    })
                }
            }
        }
        Expr::Unary { op, expr: inner } => {
            let mut ev = expr_entropy_val(&inner.node, entropy, env, aliases, fn_defs, depth)?;
            if matches!(op, proofoven_syntax::UnaryOp::Neg) {
                ev.neg_of = ev
                    .expr_key
                    .clone()
                    .or_else(|| Some(canonical_expr_key(&inner.node)));
                ev.bit_map = None;
                if !ev.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                    ev.const_bits = None;
                }
                ev.const_factor = None;
            }
            ev.expr_key = Some(canonical_expr_key(expr));
            Some(ev)
        }
        Expr::Index { base, index } => {
            let base_ev = expr_entropy_val(&base.node, entropy, env, aliases, fn_defs, depth)?;
            let idx_opt = eval_expr_numeric(&index.node, env)
                .filter(|f| f.is_finite() && *f >= 0.0 && (*f - f.round()).abs() < 1e-9)
                .map(|f| f.round() as u64);
            if let Some(elems) = base_ev
                .list_elems
                .as_ref()
                .or(base_ev.tuple_elems.as_ref())
                && let Some(idx_u) = idx_opt
                && let Some(el) = elems.get(idx_u as usize)
            {
                return Some(el.clone());
            }
            if let Some(idx_u) = idx_opt {
                return Some(slice_entropy_val(
                    base_ev,
                    idx_u.saturating_mul(8),
                    8,
                    canonical_expr_key(expr),
                ));
            }
            let max_width = Some(base_ev.max_width.map_or(8.0, |w| w.min(8.0)));
            let sources = cap_sources_total(&base_ev.sources, 8.0);
            let bits_upper = base_ev.bits_upper.min(8.0);
            Some(EntropyVal {
                bits_upper,
                sources,
                bit_map: None,
                expr_key: Some(canonical_expr_key(expr)),
                max_width,
                const_bits: None,
                neg_of: None,
                const_factor: None,
                tuple_elems: None,
                list_elems: None,
            })
        }
        Expr::Slice { base, start, end } => {
            let base_ev = expr_entropy_val(&base.node, entropy, env, aliases, fn_defs, depth)?;
            let lo = match start {
                Some(s) => eval_expr_numeric(&s.node, env),
                None => Some(0.0),
            };
            let hi = match end {
                Some(e) => eval_expr_numeric(&e.node, env),
                None => base_ev.max_width.map(|w| w / 8.0),
            };
            if let (Some(lo_v), Some(hi_v)) = (lo, hi)
                && lo_v.is_finite()
                && hi_v.is_finite()
            {
                let start_bits = (lo_v.max(0.0) * 8.0).round() as u64;
                let width_bits = ((hi_v - lo_v).max(0.0) * 8.0).round() as u64;
                Some(slice_entropy_val(
                    base_ev,
                    start_bits,
                    width_bits,
                    canonical_expr_key(expr),
                ))
            } else {
                Some(EntropyVal {
                    bits_upper: base_ev.bits_upper,
                    sources: base_ev.sources,
                    bit_map: None,
                    expr_key: Some(canonical_expr_key(expr)),
                    max_width: base_ev.max_width,
                    const_bits: None,
                    neg_of: None,
                    const_factor: None,
                    tuple_elems: None,
                    list_elems: None,
                })
            }
        }
        Expr::Call { callee, args, .. }
            if matches!(&callee.node, Expr::Ident(id) if id == "__bit_slice")
                && args.len() == 3 =>
        {
            // EVL-10: `a[i : w]` lowers to `__bit_slice(a, i, w)` where `i` is bit offset
            // and `w` is bit width.
            let base_ev =
                expr_entropy_val(&args[0].value.node, entropy, env, aliases, fn_defs, depth)?;
            let start_opt = eval_expr_numeric(&args[1].value.node, env)
                .filter(|s| s.is_finite() && *s >= 0.0)
                .map(|s| s.round() as u64);
            let width_opt = eval_expr_numeric(&args[2].value.node, env)
                .filter(|w| w.is_finite() && *w >= 0.0)
                .map(|w| w.round() as u64);
            if let (Some(start_bits), Some(width_bits)) = (start_opt, width_opt) {
                Some(slice_entropy_val(
                    base_ev,
                    start_bits,
                    width_bits,
                    canonical_expr_key(expr),
                ))
            } else if let Some(width_bits) = width_opt {
                let wf = width_bits as f64;
                let max_width = Some(base_ev.max_width.map_or(wf, |prev| prev.min(wf)));
                let sources = cap_sources_total(&base_ev.sources, wf);
                Some(EntropyVal {
                    bits_upper: cap_by_width(base_ev.bits_upper.min(wf), max_width),
                    sources,
                    bit_map: None,
                    expr_key: Some(canonical_expr_key(expr)),
                    max_width,
                    const_bits: None,
                    neg_of: None,
                    const_factor: None,
                    tuple_elems: None,
                    list_elems: None,
                })
            } else {
                Some(EntropyVal {
                    bits_upper: base_ev.bits_upper,
                    sources: base_ev.sources,
                    bit_map: None,
                    expr_key: Some(canonical_expr_key(expr)),
                    max_width: base_ev.max_width,
                    const_bits: None,
                    neg_of: None,
                    const_factor: None,
                    tuple_elems: None,
                    list_elems: None,
                })
            }
        }
        Expr::Call { callee, args, .. } => eval_conversion_builtin_entropy(
            &callee.node,
            args,
            entropy,
            env,
            aliases,
            fn_defs,
            depth,
            expr,
        )
        .or_else(|| {
            eval_fn_return_entropy(&callee.node, args, entropy, env, aliases, fn_defs, depth)
        }),
        _ => None,
    }
}

fn is_keyed_primitive(p: &PrimitiveInfo) -> bool {
    p.signature.key_bits > 0
        && matches!(
            p.kind,
            PrimitiveKind::BlockCipher
                | PrimitiveKind::StreamCipher
                | PrimitiveKind::Aead
                | PrimitiveKind::SymEncMode
                | PrimitiveKind::Mac
                | PrimitiveKind::Kdf
                | PrimitiveKind::PuncturedPrf
                | PrimitiveKind::ClassicalCipher
        )
}

fn find_callee_primitive(expr: &Expr) -> Option<(&'static PrimitiveInfo, Option<String>)> {
    let full = callee_root_name(expr)?;
    let segs: Vec<&str> = full.split('.').collect();
    for (i, seg) in segs.iter().enumerate() {
        let prim = lookup_primitive_or_alias(seg).or_else(|| {
            proofoven_ir::assumptions::lookup_stdlib_primitive_name(seg)
                .and_then(lookup_primitive_or_alias)
        });
        if let Some(p) = prim {
            let method = segs.get(i + 1).map(|m| (*m).to_string());
            return Some((p, method));
        }
    }
    None
}

fn bind_shared_sample_pattern(
    pattern: &Pattern,
    ev: &EntropyVal,
    entropy: &mut EntropyEnv,
) {
    match pattern {
        Pattern::Ident(name) => {
            entropy.insert(name.clone(), ev.clone());
        }
        Pattern::Tuple(pats) => {
            for p in pats {
                bind_shared_sample_pattern(p, ev, entropy);
            }
        }
        _ => {}
    }
}

fn record_sample_pattern(
    pattern: &Pattern,
    dist: &Expr,
    env: &NumericEnv,
    ns: &str,
    next_sample_id: &mut usize,
    entropy: &mut EntropyEnv,
) {
    match pattern {
        Pattern::Ident(name) => {
            if let Some(bits) = dist_bits(dist, env) {
                let id = *next_sample_id;
                *next_sample_id += 1;
                let src_key = format!("{ns}sample#{id}");
                entropy.insert(
                    name.clone(),
                    make_source_entropy(src_key.clone(), bits, Some(src_key)),
                );
            } else {
                entropy.remove(name);
            }
        }
        Pattern::Tuple(pats) => {
            if let Expr::Tuple(ds) = dist
                && ds.len() == pats.len()
            {
                for (p, d) in pats.iter().zip(ds.iter()) {
                    record_sample_pattern(p, &d.node, env, ns, next_sample_id, entropy);
                }
            } else if let Some(bits) = dist_bits(dist, env) {
                // H2: Unpacking a non-tuple distribution `(a, b) <-$ Bits(16)` shares ONE
                // sample#id across all bound elements so `a || b` never double-counts entropy.
                let id = *next_sample_id;
                *next_sample_id += 1;
                let src_key = format!("{ns}sample#{id}");
                let shared = make_source_entropy(src_key.clone(), bits, Some(src_key));
                for p in pats {
                    bind_shared_sample_pattern(p, &shared, entropy);
                }
            } else {
                for p in pats {
                    record_sample_pattern(p, dist, env, ns, next_sample_id, entropy);
                }
            }
        }
        _ => {}
    }
}

fn bind_tuple_pattern_from_val(
    pattern: &Pattern,
    ev: &EntropyVal,
    entropy: &mut EntropyEnv,
) {
    match pattern {
        Pattern::Ident(var) => {
            entropy.insert(var.clone(), ev.clone());
        }
        Pattern::Tuple(pats) => {
            if let Some(elems) = &ev.tuple_elems
                && elems.len() == pats.len()
            {
                for (p, el) in pats.iter().zip(elems.iter()) {
                    bind_tuple_pattern_from_val(p, el, entropy);
                }
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn record_assign_pattern(
    pattern: &Pattern,
    ty: Option<&TypeExpr>,
    value: &Expr,
    entropy: &mut EntropyEnv,
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
    fn_defs: &FnDefs,
    depth: usize,
) {
    match pattern {
        Pattern::Ident(var) => {
            if let Some(mut ev) = expr_entropy_val(value, entropy, env, aliases, fn_defs, depth) {
                if let Some(t) = ty
                    && let Some(w) = eval_type_bits_with_aliases(t, env, aliases)
                {
                    if ev.max_width.is_some_and(|prev| w < prev) && w.is_finite() && w >= 0.0 {
                        let wu = if w >= (MAX_CONST_BITS as f64) {
                            MAX_CONST_BITS as u64
                        } else {
                            w.round() as u64
                        };
                        let key = ev.expr_key.clone().unwrap_or_default();
                        ev = slice_entropy_val(ev, 0, wu, key);
                    } else {
                        ev.max_width = Some(ev.max_width.map_or(w, |prev| prev.min(w)));
                        ev.bits_upper = cap_by_width(ev.bits_upper, ev.max_width);
                    }
                }
                entropy.insert(var.clone(), ev);
            } else {
                entropy.remove(var);
            }
        }
        Pattern::Tuple(pats) => {
            if let Expr::Tuple(vs) = value
                && vs.len() == pats.len()
            {
                for (p, v) in pats.iter().zip(vs.iter()) {
                    record_assign_pattern(p, None, &v.node, entropy, env, aliases, fn_defs, depth);
                }
            } else if let Some(ev) = expr_entropy_val(value, entropy, env, aliases, fn_defs, depth) {
                bind_tuple_pattern_from_val(pattern, &ev, entropy);
            } else {
                for p in pats {
                    if let Pattern::Ident(var) = p {
                        entropy.remove(var);
                    }
                }
            }
        }
        _ => {}
    }
}

fn visit_expr_keys(
    expr: &Expr,
    entropy: &EntropyEnv,
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
    fn_defs: &FnDefs,
    out: &mut Vec<f64>,
) {
    match expr {
        Expr::Call { callee, using, args } => {
            if let Some((prim, method)) = find_callee_primitive(&callee.node)
                && is_keyed_primitive(prim)
            {
                let spec = match method.as_deref() {
                    Some(m) => lookup_arg_order_owner_method(prim.name, m),
                    None => lookup_arg_order(prim.name),
                };
                let mut found_named_key = false;
                for arg in args {
                    let is_key_arg = match arg.name.as_deref() {
                        Some(n) => {
                            if let Some(s) = spec {
                                canonical_named_param(s, n) == Some("key")
                            } else {
                                n == "key" || is_key_param_name(n)
                            }
                        }
                        None => false,
                    };
                    if is_key_arg {
                        found_named_key = true;
                        if let Some(ev) =
                            expr_entropy_val(&arg.value.node, entropy, env, aliases, fn_defs, 0)
                        {
                            out.push(ev.bits_upper);
                        }
                    }
                }
                if !found_named_key {
                    let pos_args: Vec<&proofoven_syntax::CallArg> =
                        args.iter().filter(|a| a.name.is_none()).collect();
                    let chosen = if let Some(s) = spec {
                        if s.mode == ArgOrderMode::PreferredKeyFirst
                            || s.params == s.current_params
                        {
                            s.params
                                .iter()
                                .position(|p| *p == "key")
                                .and_then(|idx| pos_args.get(idx).copied())
                        } else {
                            let key_named_pos = pos_args.iter().copied().find(|a| {
                                matches!(&a.value.node, Expr::Ident(id) if is_key_param_name(id))
                            });
                            key_named_pos.or_else(|| {
                                s.current_params
                                    .iter()
                                    .position(|p| *p == "key")
                                    .and_then(|idx| pos_args.get(idx).copied())
                            })
                        }
                    } else {
                        pos_args
                            .iter()
                            .copied()
                            .find(|a| {
                                matches!(&a.value.node, Expr::Ident(id) if is_key_param_name(id))
                            })
                            .or_else(|| {
                                if pos_args.len() >= 2 {
                                    pos_args.first().copied()
                                } else {
                                    None
                                }
                            })
                    };
                    if let Some(arg) = chosen
                        && let Some(ev) =
                            expr_entropy_val(&arg.value.node, entropy, env, aliases, fn_defs, 0)
                    {
                        out.push(ev.bits_upper);
                    }
                }
            }
            for arg in args {
                visit_expr_keys(&arg.value.node, entropy, env, aliases, fn_defs, out);
            }
            for (_, e) in using {
                visit_expr_keys(&e.node, entropy, env, aliases, fn_defs, out);
            }
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => visit_expr_keys(&expr.node, entropy, env, aliases, fn_defs, out),
        Expr::Binary { lhs, rhs, .. } => {
            visit_expr_keys(&lhs.node, entropy, env, aliases, fn_defs, out);
            visit_expr_keys(&rhs.node, entropy, env, aliases, fn_defs, out);
        }
        Expr::Field { base, .. } => visit_expr_keys(&base.node, entropy, env, aliases, fn_defs, out),
        Expr::Index { base, index } => {
            visit_expr_keys(&base.node, entropy, env, aliases, fn_defs, out);
            visit_expr_keys(&index.node, entropy, env, aliases, fn_defs, out);
        }
        Expr::Slice { base, start, end } => {
            visit_expr_keys(&base.node, entropy, env, aliases, fn_defs, out);
            if let Some(s) = start {
                visit_expr_keys(&s.node, entropy, env, aliases, fn_defs, out);
            }
            if let Some(e) = end {
                visit_expr_keys(&e.node, entropy, env, aliases, fn_defs, out);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                visit_expr_keys(&x.node, entropy, env, aliases, fn_defs, out);
            }
        }
        Expr::Map(xs) => {
            for (k, v) in xs {
                visit_expr_keys(&k.node, entropy, env, aliases, fn_defs, out);
                visit_expr_keys(&v.node, entropy, env, aliases, fn_defs, out);
            }
        }
        Expr::ListComp { elem, iter, filter, .. }
        | Expr::SetComp { elem, iter, filter, .. } => {
            visit_expr_keys(&elem.node, entropy, env, aliases, fn_defs, out);
            visit_expr_keys(&iter.node, entropy, env, aliases, fn_defs, out);
            if let Some(f) = filter {
                visit_expr_keys(&f.node, entropy, env, aliases, fn_defs, out);
            }
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            visit_expr_keys(&cond.node, entropy, env, aliases, fn_defs, out);
            visit_expr_keys(&then_expr.node, entropy, env, aliases, fn_defs, out);
            visit_expr_keys(&else_expr.node, entropy, env, aliases, fn_defs, out);
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn visit_stmt_keys(
    stmts: &[Spanned<Stmt>],
    entropy: &mut EntropyEnv,
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
    fn_defs: &FnDefs,
    next_sample_id: &mut usize,
    out: &mut Vec<f64>,
) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, ty, value } => {
                visit_expr_keys(&value.node, entropy, env, aliases, fn_defs, out);
                record_assign_pattern(
                    pattern,
                    ty.as_ref(),
                    &value.node,
                    entropy,
                    env,
                    aliases,
                    fn_defs,
                    0,
                );
            }
            Stmt::Sample { pattern, dist } => {
                visit_expr_keys(&dist.node, entropy, env, aliases, fn_defs, out);
                record_sample_pattern(pattern, &dist.node, env, "", next_sample_id, entropy);
            }
            Stmt::Recv { pattern, source, .. } => {
                // DS:EXT-GW5-48: bind/overwrite pattern vars from received source entropy
                // so `k <- 0:128` replaces stale 128-bit entropy with 0.0 b.
                visit_expr_keys(&source.node, entropy, env, aliases, fn_defs, out);
                record_assign_pattern(pattern, None, &source.node, entropy, env, aliases, fn_defs, 0);
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                visit_expr_keys(&cond.node, entropy, env, aliases, fn_defs, out)
            }
            Stmt::Print(xs) | Stmt::Log(xs) => {
                for x in xs {
                    visit_expr_keys(&x.node, entropy, env, aliases, fn_defs, out);
                }
            }
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Send { msg: e, .. } | Stmt::Deliver { msg: e, .. } => {
                visit_expr_keys(&e.node, entropy, env, aliases, fn_defs, out)
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args {
                    visit_expr_keys(&a.value.node, entropy, env, aliases, fn_defs, out);
                }
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                visit_expr_keys(&e.node, entropy, env, aliases, fn_defs, out)
            }
            Stmt::For { iter, body, .. } => {
                visit_expr_keys(&iter.node, entropy, env, aliases, fn_defs, out);
                let mut loop_env = entropy.clone();
                visit_stmt_keys(body, &mut loop_env, env, aliases, fn_defs, next_sample_id, out);
                let merged = merge_entropy_envs(entropy, &[entropy.clone(), loop_env]);
                *entropy = merged;
            }
            Stmt::While { cond, body, .. } => {
                visit_expr_keys(&cond.node, entropy, env, aliases, fn_defs, out);
                let mut loop_env = entropy.clone();
                visit_stmt_keys(body, &mut loop_env, env, aliases, fn_defs, next_sample_id, out);
                let merged = merge_entropy_envs(entropy, &[entropy.clone(), loop_env]);
                *entropy = merged;
            }
            Stmt::Loop { body } => {
                let mut loop_env = entropy.clone();
                visit_stmt_keys(body, &mut loop_env, env, aliases, fn_defs, next_sample_id, out);
                let merged = merge_entropy_envs(entropy, &[entropy.clone(), loop_env]);
                *entropy = merged;
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                visit_expr_keys(&cond.node, entropy, env, aliases, fn_defs, out);
                let mut then_env = entropy.clone();
                visit_stmt_keys(then_branch, &mut then_env, env, aliases, fn_defs, next_sample_id, out);
                let mut else_env = entropy.clone();
                if let Some(eb) = else_branch {
                    visit_stmt_keys(eb, &mut else_env, env, aliases, fn_defs, next_sample_id, out);
                }
                let merged = merge_entropy_envs(entropy, &[then_env, else_env]);
                *entropy = merged;
            }
            Stmt::Match { scrutinee, arms } => {
                visit_expr_keys(&scrutinee.node, entropy, env, aliases, fn_defs, out);
                if !arms.is_empty() {
                    let scrut_ev =
                        expr_entropy_val(&scrutinee.node, entropy, env, aliases, fn_defs, 0);
                    let mut branch_envs = Vec::with_capacity(arms.len());
                    for (pat, body) in arms {
                        let mut arm_env = entropy.clone();
                        let mut pat_vars = BTreeSet::new();
                        collect_pattern_idents(pat, &mut pat_vars);
                        bind_match_pattern_from_val(
                            pat,
                            &scrutinee.node,
                            scrut_ev.as_ref(),
                            &mut arm_env,
                            env,
                            aliases,
                            fn_defs,
                            0,
                        );
                        visit_stmt_keys(
                            body,
                            &mut arm_env,
                            env,
                            aliases,
                            fn_defs,
                            next_sample_id,
                            out,
                        );
                        restore_pattern_scoped_vars(&mut arm_env, entropy, &pat_vars);
                        branch_envs.push(arm_env);
                    }
                    let merged = merge_entropy_envs(entropy, &branch_envs);
                    *entropy = merged;
                }
            }
            Stmt::Expr(e) => visit_expr_keys(&e.node, entropy, env, aliases, fn_defs, out),
            _ => {}
        }
    }
}

fn seed_param_entropy(
    params: &[Param],
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
) -> EntropyEnv {
    let mut entropy = EntropyEnv::new();
    for p in params {
        if let Some(ty) = &p.ty
            && let Some(bits) = eval_type_bits_with_aliases(ty, env, aliases)
        {
            let src_key = format!("param:{}", p.name);
            entropy.insert(
                p.name.clone(),
                make_source_entropy(src_key.clone(), bits, Some(src_key)),
            );
        }
    }
    entropy
}

/// Derive the minimum key entropy observed inside a scheme method body by
/// seeding every typed parameter with its bit width and tracing `Stmt::Sample`
/// and `Stmt::Assign` through keyed catalog primitive calls.
#[allow(dead_code)]
pub(crate) fn scheme_method_keyspace_bits_with_fns(
    params: &[Param],
    body: &[Spanned<Stmt>],
    env: &NumericEnv,
    fn_defs: &FnDefs,
) -> Option<f64> {
    scheme_method_keyspace_bits_with_aliases(params, body, env, &TypeAliasEnv::new(), fn_defs)
}

pub(crate) fn scheme_method_keyspace_bits_with_aliases(
    params: &[Param],
    body: &[Spanned<Stmt>],
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
    fn_defs: &FnDefs,
) -> Option<f64> {
    let mut entropy = seed_param_entropy(params, env, aliases);
    let mut keys = Vec::new();
    let mut next_sample_id = 0usize;
    visit_stmt_keys(
        body,
        &mut entropy,
        env,
        aliases,
        fn_defs,
        &mut next_sample_id,
        &mut keys,
    );
    keys.into_iter()
        .filter(|b| b.is_finite() && *b >= 0.0)
        .reduce(f64::min)
}

/// Derive the minimum return-value entropy (in bits) of a `keygen()`/`gen()`
/// method body (`Kimi:RT-7-4`). For asymmetric schemes returning `(pk, sk)`,
/// takes the minimum across tuple elements; for symmetric schemes, uses the
/// deduplicated joint entropy so `(k, k)` does not double-count `k`.
pub(crate) fn keygen_return_entropy_bits_with_aliases(
    params: &[Param],
    body: &[Spanned<Stmt>],
    scheme_kind: Option<&str>,
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
    fn_defs: &FnDefs,
) -> Option<f64> {
    let mut entropy = seed_param_entropy(params, env, aliases);
    let mut returns = Vec::new();
    let mut dummy_keys = Vec::new();
    let mut next_sample_id = 0usize;
    collect_fn_returns(
        body,
        &mut entropy,
        env,
        aliases,
        fn_defs,
        0,
        "keygen#",
        &mut next_sample_id,
        &mut dummy_keys,
        &mut returns,
    );
    let is_sym = scheme_kind.is_some_and(is_symmetric_tuple_key_scheme_kind);
    returns
        .into_iter()
        .filter_map(|ev| {
            if !is_sym
                && let Some(elems) = ev.tuple_elems
            {
                elems
                    .into_iter()
                    .map(|el| el.bits_upper)
                    .filter(|b| b.is_finite() && *b >= 0.0)
                    .reduce(f64::min)
            } else {
                (ev.bits_upper.is_finite() && ev.bits_upper >= 0.0).then_some(ev.bits_upper)
            }
        })
        .reduce(f64::min)
}

/// Derive the minimum return-value bit-width bound of a `mac`/`tag` method body
/// (`Opus:RT-7-1`, `DS:EXT-GW5-107`). Uses `max_width` when known, falling back
/// to `bits_upper`.
pub(crate) fn method_return_width_bits_with_aliases(
    params: &[Param],
    body: &[Spanned<Stmt>],
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
    fn_defs: &FnDefs,
) -> Option<f64> {
    let mut entropy = seed_param_entropy(params, env, aliases);
    let mut returns = Vec::new();
    let mut dummy_keys = Vec::new();
    let mut next_sample_id = 0usize;
    collect_fn_returns(
        body,
        &mut entropy,
        env,
        aliases,
        fn_defs,
        0,
        "ret#",
        &mut next_sample_id,
        &mut dummy_keys,
        &mut returns,
    );
    returns
        .into_iter()
        .filter_map(|ev| ev.max_width.or(Some(ev.bits_upper)))
        .filter(|b| b.is_finite() && *b >= 0.0)
        .reduce(f64::min)
}

/// Derive the minimum key entropy observed in a game body by tracing `key`
/// arguments passed to catalogued keyed primitives back to sampled/assigned
/// variables using independent-source entropy tracking.
pub(crate) fn game_keyspace_bits_with_fns(
    body: &[Spanned<Stmt>],
    env: &NumericEnv,
    fn_defs: &FnDefs,
) -> Option<f64> {
    game_keyspace_bits_with_aliases(body, env, &TypeAliasEnv::new(), fn_defs)
}

pub(crate) fn game_keyspace_bits_with_aliases(
    body: &[Spanned<Stmt>],
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
    fn_defs: &FnDefs,
) -> Option<f64> {
    let mut entropy = EntropyEnv::new();
    let mut keys = Vec::new();
    let mut next_sample_id = 0usize;
    visit_stmt_keys(
        body,
        &mut entropy,
        env,
        aliases,
        fn_defs,
        &mut next_sample_id,
        &mut keys,
    );
    keys.into_iter()
        .filter(|b| b.is_finite() && *b >= 0.0)
        .reduce(f64::min)
}

pub fn game_keyspace_bits(body: &[Spanned<Stmt>], env: &NumericEnv) -> Option<f64> {
    game_keyspace_bits_with_fns(body, env, &FnDefs::new())
}
