use proofoven_prover::bound_algebra::format_expr_compact;
use proofoven_syntax::{BinOp, Expr, UnaryOp};
use std::collections::{BTreeMap, BTreeSet};

// ============================================================================
// C. Slice 3: `.oven -> ProofCertificateV3Sim` (`CoreV3Sim`)
// ============================================================================

pub(super) fn parse_threshold_from_threat(threat: Option<&str>, total_parties: u64) -> u64 {
    if let Some(t) = threat {
        let bytes = t.as_bytes();
        for i in 0..bytes.len() {
            if t[i..].starts_with("-of-") {
                let mut start = i;
                while start > 0 && bytes[start - 1].is_ascii_digit() {
                    start -= 1;
                }
                if start < i {
                    if let Ok(k) = t[start..i].parse::<u64>() {
                        return k;
                    }
                }
            }
        }
    }
    if total_parties >= 1 {
        1
    } else {
        0
    }
}

pub(super) fn extract_z_modulus_strict(dist: &Expr) -> Result<u64, String> {
    match dist {
        Expr::Call { callee, args, .. } => {
            if let Expr::Ident(name) = &callee.node {
                if (name == "Z" || name == "ZMod") && args.len() == 1 {
                    if let Expr::Int(q) = args[0].value.node {
                        if q >= 2 {
                            return Ok(q as u64);
                        }
                        return Err(format!(
                            "invalid modular sampling domain `{name}({q})`: modulus must be >= 2"
                        ));
                    }
                }
            }
            Err(format!(
                "unsupported sampling distribution `{}` in CoreV3Sim (requires Z(q) with q >= 2)",
                format_expr_compact(dist)
            ))
        }
        other => Err(format!(
            "unsupported sampling distribution `{}` in CoreV3Sim (requires Z(q) with q >= 2)",
            format_expr_compact(other)
        )),
    }
}

pub(super) fn mod_inv_u64(a: u64, m: u64) -> Option<u64> {
    if m <= 1 || a == 0 {
        return None;
    }
    let a = (a % m) as i128;
    let m_i = m as i128;
    let (mut t, mut new_t) = (0i128, 1i128);
    let (mut r, mut new_r) = (m_i, a);
    while new_r != 0 {
        let q = r / new_r;
        let tmp_t = t - q * new_t;
        t = new_t;
        new_t = tmp_t;
        let tmp_r = r - q * new_r;
        r = new_r;
        new_r = tmp_r;
    }
    if r != 1 {
        return None;
    }
    if t < 0 {
        t += m_i;
    }
    Some(t as u64)
}

fn mod_pow_u64(mut base: u64, mut exp: u64, q: u64) -> u64 {
    if q == 1 {
        return 0;
    }
    let mut acc: u128 = 1;
    let q128 = q as u128;
    base %= q;
    let mut b128 = base as u128;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = (acc * b128) % q128;
        }
        b128 = (b128 * b128) % q128;
        exp >>= 1;
    }
    acc as u64
}

/// Evaluate a raw protocol expression modulo `q` under a concrete assignment to honest inputs
/// and random samples (used to verify honest delivery correctness in `AUD-SIM-2` / `DEEP-KRN-03` / `G5`).
pub(super) fn eval_raw_mod_expr(
    expr: &Expr,
    q: u64,
    raw_env: &BTreeMap<String, Expr>,
    vals: &BTreeMap<String, u64>,
    visiting: &mut BTreeSet<String>,
) -> Option<u64> {
    let q_i = q as i128;
    match expr {
        Expr::Int(n) => Some(((n % q_i) + q_i) as u64 % q),
        Expr::Ident(name) => {
            if let Some(&v) = vals.get(name) {
                return Some(v % q);
            }
            if let Some(rhs) = raw_env.get(name) {
                if visiting.insert(name.clone()) {
                    let res = eval_raw_mod_expr(rhs, q, raw_env, vals, visiting);
                    visiting.remove(name);
                    return res;
                }
            }
            None
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => {
            let v = eval_raw_mod_expr(&inner.node, q, raw_env, vals, visiting)?;
            Some((q - (v % q)) % q)
        }
        Expr::Binary { op, lhs, rhs } => {
            match op {
                BinOp::Add => {
                    let l = eval_raw_mod_expr(&lhs.node, q, raw_env, vals, visiting)?;
                    let r = eval_raw_mod_expr(&rhs.node, q, raw_env, vals, visiting)?;
                    Some((l + r) % q)
                }
                BinOp::Sub => {
                    let l = eval_raw_mod_expr(&lhs.node, q, raw_env, vals, visiting)?;
                    let r = eval_raw_mod_expr(&rhs.node, q, raw_env, vals, visiting)?;
                    Some((l + q - (r % q)) % q)
                }
                BinOp::Mul => {
                    let l = eval_raw_mod_expr(&lhs.node, q, raw_env, vals, visiting)?;
                    let r = eval_raw_mod_expr(&rhs.node, q, raw_env, vals, visiting)?;
                    Some(((l as u128 * r as u128) % (q as u128)) as u64)
                }
                BinOp::Pow => {
                    let l = eval_raw_mod_expr(&lhs.node, q, raw_env, vals, visiting)?;
                    let exp = match &rhs.node {
                        Expr::Int(e) if *e >= 0 && *e <= 1024 => *e as u64,
                        _ => return None,
                    };
                    Some(mod_pow_u64(l, exp, q))
                }
                BinOp::Mod => {
                    let l = eval_raw_mod_expr(&lhs.node, q, raw_env, vals, visiting)?;
                    let mod_rhs = match &rhs.node {
                        Expr::Int(m) if *m > 0 => u64::try_from(*m).ok()?,
                        _ => return None,
                    };
                    if mod_rhs != q {
                        return None;
                    }
                    Some(l % q)
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// Canonical symbolic affine normal form `constant + sum_v coeff[v] * v (mod q)` for universal
/// domain-wide honest-output verification (G5: replaces 4-point numeric probe).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct AffineModQ {
    constant: u64,
    coeffs: BTreeMap<String, u64>,
}

impl AffineModQ {
    fn from_const(c: i128, q: u64) -> Self {
        let q_i = q as i128;
        Self {
            constant: (((c % q_i) + q_i) % q_i) as u64,
            coeffs: BTreeMap::new(),
        }
    }

    fn from_var(name: String, q: u64) -> Self {
        let mut coeffs = BTreeMap::new();
        if q > 1 {
            coeffs.insert(name, 1);
        }
        Self {
            constant: 0,
            coeffs,
        }
    }

    fn add(&self, other: &Self, q: u64) -> Self {
        let constant = (self.constant + other.constant) % q;
        let mut coeffs = self.coeffs.clone();
        for (k, &v) in &other.coeffs {
            let sum = (coeffs.get(k).copied().unwrap_or(0) + v) % q;
            if sum == 0 {
                coeffs.remove(k);
            } else {
                coeffs.insert(k.clone(), sum);
            }
        }
        Self { constant, coeffs }
    }

    fn neg(&self, q: u64) -> Self {
        let constant = (q - (self.constant % q)) % q;
        let mut coeffs = BTreeMap::new();
        for (k, &v) in &self.coeffs {
            let nv = (q - (v % q)) % q;
            if nv != 0 {
                coeffs.insert(k.clone(), nv);
            }
        }
        Self { constant, coeffs }
    }

    fn sub(&self, other: &Self, q: u64) -> Self {
        self.add(&other.neg(q), q)
    }

    fn scale(&self, factor: u64, q: u64) -> Self {
        let f = factor as u128;
        let q128 = q as u128;
        let constant = ((self.constant as u128 * f) % q128) as u64;
        let mut coeffs = BTreeMap::new();
        for (k, &v) in &self.coeffs {
            let nv = ((v as u128 * f) % q128) as u64;
            if nv != 0 {
                coeffs.insert(k.clone(), nv);
            }
        }
        Self { constant, coeffs }
    }
}

pub(super) fn lower_affine_mod_q(
    expr: &Expr,
    q: u64,
    raw_env: &BTreeMap<String, Expr>,
    known_vars: &BTreeSet<String>,
    visiting: &mut BTreeSet<String>,
) -> Option<AffineModQ> {
    match expr {
        Expr::Int(n) => Some(AffineModQ::from_const(*n, q)),
        Expr::Ident(name) => {
            if let Some(rhs) = raw_env.get(name) {
                if visiting.insert(name.clone()) {
                    let res = lower_affine_mod_q(rhs, q, raw_env, known_vars, visiting);
                    visiting.remove(name);
                    return res;
                }
                return None;
            }
            if known_vars.contains(name) {
                Some(AffineModQ::from_var(name.clone(), q))
            } else {
                None
            }
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => Some(lower_affine_mod_q(&inner.node, q, raw_env, known_vars, visiting)?.neg(q)),
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Add => {
                let l = lower_affine_mod_q(&lhs.node, q, raw_env, known_vars, visiting)?;
                let r = lower_affine_mod_q(&rhs.node, q, raw_env, known_vars, visiting)?;
                Some(l.add(&r, q))
            }
            BinOp::Sub => {
                let l = lower_affine_mod_q(&lhs.node, q, raw_env, known_vars, visiting)?;
                let r = lower_affine_mod_q(&rhs.node, q, raw_env, known_vars, visiting)?;
                Some(l.sub(&r, q))
            }
            BinOp::Mul => {
                let l = lower_affine_mod_q(&lhs.node, q, raw_env, known_vars, visiting)?;
                let r = lower_affine_mod_q(&rhs.node, q, raw_env, known_vars, visiting)?;
                if l.coeffs.is_empty() {
                    Some(r.scale(l.constant, q))
                } else if r.coeffs.is_empty() {
                    Some(l.scale(r.constant, q))
                } else {
                    // Non-linear multiplication (e.g. `pt * pt`) cannot be reduced to affine form.
                    None
                }
            }
            BinOp::Mod => {
                let mod_rhs = match &rhs.node {
                    Expr::Int(m) if *m > 0 => u64::try_from(*m).ok()?,
                    _ => return None,
                };
                if mod_rhs != q {
                    return None;
                }
                lower_affine_mod_q(&lhs.node, q, raw_env, known_vars, visiting)
            }
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn collect_free_raw_vars(
    expr: &Expr,
    raw_env: &BTreeMap<String, Expr>,
    known_vars: &BTreeSet<String>,
    visiting: &mut BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    match expr {
        Expr::Ident(name) => {
            if let Some(rhs) = raw_env.get(name) {
                if visiting.insert(name.clone()) {
                    collect_free_raw_vars(rhs, raw_env, known_vars, visiting, out);
                    visiting.remove(name);
                }
            } else if known_vars.contains(name) {
                out.insert(name.clone());
            }
        }
        Expr::Unary { expr: inner, .. } => {
            collect_free_raw_vars(&inner.node, raw_env, known_vars, visiting, out);
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_free_raw_vars(&lhs.node, raw_env, known_vars, visiting, out);
            collect_free_raw_vars(&rhs.node, raw_env, known_vars, visiting, out);
        }
        _ => {}
    }
}
