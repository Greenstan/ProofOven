//! QF_BV (quantifier-free bit-vector) Tseitin bit-blaster and solver backed by
//! the pure-Rust CDCL SAT+LRAT engine.

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::lrat::{LratProof, verify_lrat};
use crate::sat::{CnfFormula, Lit, SatResult, SolverConfig, solve_sat_with_config};

/// Quantifier-free bit-vector expression (bit-width `1..=64`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum BvExpr {
    /// Named bit-vector variable with bit-width `1..=64`.
    Var(String, u8),
    /// Constant bit-vector value with bit-width `1..=64`.
    Const(u64, u8),
    /// Bitwise NOT.
    Not(Box<BvExpr>),
    /// Bitwise AND.
    And(Box<BvExpr>, Box<BvExpr>),
    /// Bitwise OR.
    Or(Box<BvExpr>, Box<BvExpr>),
    /// Bitwise XOR.
    Xor(Box<BvExpr>, Box<BvExpr>),
    /// Modular addition (ripple-carry adder).
    Add(Box<BvExpr>, Box<BvExpr>),
    /// Modular subtraction (two's complement).
    Sub(Box<BvExpr>, Box<BvExpr>),
    /// Logical shift left by a constant amount.
    ShlConst(Box<BvExpr>, u8),
    /// Logical shift right by a constant amount.
    ShrConst(Box<BvExpr>, u8),
    /// Rotate left by a constant amount.
    RotLConst(Box<BvExpr>, u8),
    /// Rotate right by a constant amount.
    RotRConst(Box<BvExpr>, u8),
    /// Bit-vector concatenation `Concat(hi, lo)` (SMT-LIB order: `hi` in upper bits, `lo` in lower bits).
    Concat(Box<BvExpr>, Box<BvExpr>),
    /// Bit-slice extraction `lo..=hi` (inclusive, width `hi - lo + 1`).
    Extract {
        expr: Box<BvExpr>,
        hi: u8,
        lo: u8,
    },
}

#[inline]
fn width_mask(width: u8) -> u64 {
    if width >= 64 {
        u64::MAX
    } else if width == 0 {
        0
    } else {
        (1u64 << width) - 1
    }
}

impl BvExpr {
    /// Return the bit-width of this expression.
    pub fn width(&self) -> u8 {
        match self {
            BvExpr::Var(_, w) | BvExpr::Const(_, w) => *w,
            BvExpr::Not(a)
            | BvExpr::ShlConst(a, _)
            | BvExpr::ShrConst(a, _)
            | BvExpr::RotLConst(a, _)
            | BvExpr::RotRConst(a, _) => a.width(),
            BvExpr::And(a, _)
            | BvExpr::Or(a, _)
            | BvExpr::Xor(a, _)
            | BvExpr::Add(a, _)
            | BvExpr::Sub(a, _) => a.width(),
            BvExpr::Concat(hi, lo) => hi.width().saturating_add(lo.width()),
            BvExpr::Extract { hi, lo, .. } => {
                if *hi < *lo {
                    0
                } else {
                    (*hi - *lo).saturating_add(1)
                }
            }
        }
    }

    /// Concretely evaluate this bit-vector expression under `env`.
    pub fn eval(&self, env: &BTreeMap<String, u64>) -> u64 {
        let w = self.width();
        let mask = width_mask(w);
        match self {
            BvExpr::Var(name, _) => env.get(name).copied().unwrap_or(0) & mask,
            BvExpr::Const(val, _) => *val & mask,
            BvExpr::Not(a) => (!a.eval(env)) & mask,
            BvExpr::And(a, b) => (a.eval(env) & b.eval(env)) & mask,
            BvExpr::Or(a, b) => (a.eval(env) | b.eval(env)) & mask,
            BvExpr::Xor(a, b) => (a.eval(env) ^ b.eval(env)) & mask,
            BvExpr::Add(a, b) => a.eval(env).wrapping_add(b.eval(env)) & mask,
            BvExpr::Sub(a, b) => a.eval(env).wrapping_sub(b.eval(env)) & mask,
            BvExpr::ShlConst(a, k) => {
                if *k >= w || *k >= 64 {
                    0
                } else {
                    (a.eval(env) << *k) & mask
                }
            }
            BvExpr::ShrConst(a, k) => {
                if *k >= w || *k >= 64 {
                    0
                } else {
                    (a.eval(env) & mask) >> *k
                }
            }
            BvExpr::RotLConst(a, k) => {
                if w == 0 || w > 64 {
                    return 0;
                }
                let r = (*k as u32) % (w as u32);
                let v = a.eval(env) & mask;
                if r == 0 {
                    v
                } else {
                    ((v << r) | (v >> ((w as u32) - r))) & mask
                }
            }
            BvExpr::RotRConst(a, k) => {
                if w == 0 || w > 64 {
                    return 0;
                }
                let r = (*k as u32) % (w as u32);
                let v = a.eval(env) & mask;
                if r == 0 {
                    v
                } else {
                    ((v >> r) | (v << ((w as u32) - r))) & mask
                }
            }
            BvExpr::Concat(hi, lo) => {
                let lo_w = lo.width();
                let hi_val = hi.eval(env);
                let lo_val = lo.eval(env);
                if lo_w >= 64 {
                    lo_val & mask
                } else {
                    ((hi_val << lo_w) | lo_val) & mask
                }
            }
            BvExpr::Extract { expr, hi, lo } => {
                if *hi < *lo || *lo >= 64 {
                    return 0;
                }
                let slice_w = (*hi - *lo).saturating_add(1);
                let slice_mask = width_mask(slice_w);
                (expr.eval(env) >> *lo) & slice_mask
            }
        }
    }
}

/// Quantifier-free bit-vector constraint.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum BvConstraint {
    Eq(BvExpr, BvExpr),
    Ne(BvExpr, BvExpr),
    Ult(BvExpr, BvExpr),
    Ule(BvExpr, BvExpr),
    And(Vec<BvConstraint>),
    Or(Vec<BvConstraint>),
    Not(Box<BvConstraint>),
}

impl BvConstraint {
    /// Concretely evaluate this constraint under `env`.
    pub fn eval(&self, env: &BTreeMap<String, u64>) -> bool {
        match self {
            BvConstraint::Eq(a, b) => a.eval(env) == b.eval(env),
            BvConstraint::Ne(a, b) => a.eval(env) != b.eval(env),
            BvConstraint::Ult(a, b) => a.eval(env) < b.eval(env),
            BvConstraint::Ule(a, b) => a.eval(env) <= b.eval(env),
            BvConstraint::And(cs) => cs.iter().all(|c| c.eval(env)),
            BvConstraint::Or(cs) => cs.iter().any(|c| c.eval(env)),
            BvConstraint::Not(c) => !c.eval(env),
        }
    }
}

/// Mapping from QF_BV variable names to their bit-level SAT variable indices (LSB first).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct BvMapping {
    pub vars: BTreeMap<String, Vec<Lit>>,
}

impl BvMapping {
    /// Decode a SAT model (0-indexed assignment) back into concrete `u64` bit-vector values.
    pub fn decode_model(&self, assignment: &[bool]) -> BTreeMap<String, u64> {
        let mut out = BTreeMap::new();
        for (name, bits) in &self.vars {
            let mut val = 0u64;
            for (i, &lit) in bits.iter().enumerate() {
                let var = lit.unsigned_abs() as usize;
                let bit = assignment.get(var.wrapping_sub(1)).copied().unwrap_or(false);
                let bit = if lit > 0 { bit } else { !bit };
                if bit && i < 64 {
                    val |= 1u64 << i;
                }
            }
            out.insert(name.clone(), val);
        }
        out
    }
}

/// Result of QF_BV solving.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum BvResult {
    /// Satisfiable with concretely verified variable assignments.
    Sat(BTreeMap<String, u64>),
    /// Unsatisfiable with an independently verified LRAT proof for the bit-blasted CNF.
    Unsat(LratProof),
    /// Solver hit its safety budget or encountered an invalid/ill-typed constraint.
    Unknown,
}

struct BitBlaster {
    num_vars: usize,
    clauses: Vec<Vec<Lit>>,
    true_lit: Option<Lit>,
    vars: BTreeMap<String, Vec<Lit>>,
}

impl BitBlaster {
    fn new() -> Self {
        Self {
            num_vars: 0,
            clauses: Vec::new(),
            true_lit: None,
            vars: BTreeMap::new(),
        }
    }

    fn fresh_var(&mut self) -> Lit {
        self.num_vars += 1;
        self.num_vars as Lit
    }

    fn get_true(&mut self) -> Lit {
        if let Some(t) = self.true_lit {
            return t;
        }
        let t = self.fresh_var();
        self.clauses.push(vec![t]);
        self.true_lit = Some(t);
        t
    }

    fn get_false(&mut self) -> Lit {
        -self.get_true()
    }

    fn is_true_const(&self, lit: Lit) -> bool {
        self.true_lit == Some(lit)
    }

    fn is_false_const(&self, lit: Lit) -> bool {
        self.true_lit == Some(-lit)
    }

    fn mk_and(&mut self, a: Lit, b: Lit) -> Lit {
        if self.is_false_const(a) || self.is_false_const(b) || a == -b {
            return self.get_false();
        }
        if self.is_true_const(a) || a == b {
            return b;
        }
        if self.is_true_const(b) {
            return a;
        }
        let y = self.fresh_var();
        self.clauses.push(vec![-y, a]);
        self.clauses.push(vec![-y, b]);
        self.clauses.push(vec![y, -a, -b]);
        y
    }

    fn mk_or(&mut self, a: Lit, b: Lit) -> Lit {
        if self.is_true_const(a) || self.is_true_const(b) || a == -b {
            return self.get_true();
        }
        if self.is_false_const(a) || a == b {
            return b;
        }
        if self.is_false_const(b) {
            return a;
        }
        let y = self.fresh_var();
        self.clauses.push(vec![y, -a]);
        self.clauses.push(vec![y, -b]);
        self.clauses.push(vec![-y, a, b]);
        y
    }

    fn mk_xor(&mut self, a: Lit, b: Lit) -> Lit {
        if a == b {
            return self.get_false();
        }
        if a == -b {
            return self.get_true();
        }
        if self.is_false_const(a) {
            return b;
        }
        if self.is_false_const(b) {
            return a;
        }
        if self.is_true_const(a) {
            return -b;
        }
        if self.is_true_const(b) {
            return -a;
        }
        let y = self.fresh_var();
        self.clauses.push(vec![-y, a, b]);
        self.clauses.push(vec![-y, -a, -b]);
        self.clauses.push(vec![y, -a, b]);
        self.clauses.push(vec![y, a, -b]);
        y
    }

    fn mk_xnor(&mut self, a: Lit, b: Lit) -> Lit {
        -self.mk_xor(a, b)
    }

    fn mk_and_many(&mut self, lits: &[Lit]) -> Lit {
        if lits.is_empty() {
            return self.get_true();
        }
        let mut filtered = Vec::with_capacity(lits.len());
        for &l in lits {
            if self.is_false_const(l) {
                return self.get_false();
            }
            if !self.is_true_const(l) {
                filtered.push(l);
            }
        }
        if filtered.is_empty() {
            return self.get_true();
        }
        if filtered.len() == 1 {
            return filtered[0];
        }
        let y = self.fresh_var();
        let mut big = Vec::with_capacity(filtered.len() + 1);
        big.push(y);
        for &l in &filtered {
            self.clauses.push(vec![-y, l]);
            big.push(-l);
        }
        self.clauses.push(big);
        y
    }

    fn mk_or_many(&mut self, lits: &[Lit]) -> Lit {
        if lits.is_empty() {
            return self.get_false();
        }
        let mut filtered = Vec::with_capacity(lits.len());
        for &l in lits {
            if self.is_true_const(l) {
                return self.get_true();
            }
            if !self.is_false_const(l) {
                filtered.push(l);
            }
        }
        if filtered.is_empty() {
            return self.get_false();
        }
        if filtered.len() == 1 {
            return filtered[0];
        }
        let y = self.fresh_var();
        let mut big = Vec::with_capacity(filtered.len() + 1);
        big.push(-y);
        for &l in &filtered {
            self.clauses.push(vec![y, -l]);
            big.push(l);
        }
        self.clauses.push(big);
        y
    }

    fn blast_adder(&mut self, a: &[Lit], b: &[Lit], mut carry: Lit) -> Vec<Lit> {
        let w = a.len();
        let mut sum = Vec::with_capacity(w);
        for i in 0..w {
            let axb = self.mk_xor(a[i], b[i]);
            let s_i = self.mk_xor(axb, carry);
            sum.push(s_i);
            if i + 1 < w {
                let ab = self.mk_and(a[i], b[i]);
                let c_axb = self.mk_and(carry, axb);
                carry = self.mk_or(ab, c_axb);
            }
        }
        sum
    }

    fn blast_expr(&mut self, expr: &BvExpr) -> Result<Vec<Lit>, String> {
        match expr {
            BvExpr::Var(name, w) => {
                if *w == 0 || *w > 64 {
                    return Err(format!("invalid width {} for variable '{}'", w, name));
                }
                if let Some(existing) = self.vars.get(name) {
                    if existing.len() != *w as usize {
                        return Err(format!(
                            "variable '{}' used with conflicting widths {} and {}",
                            name,
                            existing.len(),
                            w
                        ));
                    }
                    return Ok(existing.clone());
                }
                let mut bits = Vec::with_capacity(*w as usize);
                for _ in 0..*w {
                    bits.push(self.fresh_var());
                }
                self.vars.insert(name.clone(), bits.clone());
                Ok(bits)
            }
            BvExpr::Const(val, w) => {
                if *w == 0 || *w > 64 {
                    return Err(format!("invalid width {} for constant", w));
                }
                let t = self.get_true();
                let f = -t;
                let mut bits = Vec::with_capacity(*w as usize);
                for i in 0..*w {
                    if (*val >> i) & 1 == 1 {
                        bits.push(t);
                    } else {
                        bits.push(f);
                    }
                }
                Ok(bits)
            }
            BvExpr::Not(a) => {
                let bits = self.blast_expr(a)?;
                Ok(bits.into_iter().map(|l| -l).collect())
            }
            BvExpr::And(a, b) => {
                let ab = self.blast_expr(a)?;
                let bb = self.blast_expr(b)?;
                if ab.len() != bb.len() {
                    return Err(format!("And width mismatch: {} vs {}", ab.len(), bb.len()));
                }
                Ok(ab
                    .iter()
                    .zip(bb.iter())
                    .map(|(&x, &y)| self.mk_and(x, y))
                    .collect())
            }
            BvExpr::Or(a, b) => {
                let ab = self.blast_expr(a)?;
                let bb = self.blast_expr(b)?;
                if ab.len() != bb.len() {
                    return Err(format!("Or width mismatch: {} vs {}", ab.len(), bb.len()));
                }
                Ok(ab
                    .iter()
                    .zip(bb.iter())
                    .map(|(&x, &y)| self.mk_or(x, y))
                    .collect())
            }
            BvExpr::Xor(a, b) => {
                let ab = self.blast_expr(a)?;
                let bb = self.blast_expr(b)?;
                if ab.len() != bb.len() {
                    return Err(format!("Xor width mismatch: {} vs {}", ab.len(), bb.len()));
                }
                Ok(ab
                    .iter()
                    .zip(bb.iter())
                    .map(|(&x, &y)| self.mk_xor(x, y))
                    .collect())
            }
            BvExpr::Add(a, b) => {
                let ab = self.blast_expr(a)?;
                let bb = self.blast_expr(b)?;
                if ab.len() != bb.len() {
                    return Err(format!("Add width mismatch: {} vs {}", ab.len(), bb.len()));
                }
                let f = self.get_false();
                Ok(self.blast_adder(&ab, &bb, f))
            }
            BvExpr::Sub(a, b) => {
                let ab = self.blast_expr(a)?;
                let bb = self.blast_expr(b)?;
                if ab.len() != bb.len() {
                    return Err(format!("Sub width mismatch: {} vs {}", ab.len(), bb.len()));
                }
                let nb: Vec<Lit> = bb.into_iter().map(|l| -l).collect();
                let t = self.get_true();
                Ok(self.blast_adder(&ab, &nb, t))
            }
            BvExpr::ShlConst(a, k) => {
                let ab = self.blast_expr(a)?;
                let w = ab.len();
                let k = *k as usize;
                let f = self.get_false();
                let mut out = Vec::with_capacity(w);
                for i in 0..w {
                    if i < k {
                        out.push(f);
                    } else {
                        out.push(ab[i - k]);
                    }
                }
                Ok(out)
            }
            BvExpr::ShrConst(a, k) => {
                let ab = self.blast_expr(a)?;
                let w = ab.len();
                let k = *k as usize;
                let f = self.get_false();
                let mut out = Vec::with_capacity(w);
                for i in 0..w {
                    if i + k < w {
                        out.push(ab[i + k]);
                    } else {
                        out.push(f);
                    }
                }
                Ok(out)
            }
            BvExpr::RotLConst(a, k) => {
                let ab = self.blast_expr(a)?;
                let w = ab.len();
                let r = (*k as usize) % w;
                let mut out = Vec::with_capacity(w);
                for i in 0..w {
                    out.push(ab[(i + w - r) % w]);
                }
                Ok(out)
            }
            BvExpr::RotRConst(a, k) => {
                let ab = self.blast_expr(a)?;
                let w = ab.len();
                let r = (*k as usize) % w;
                let mut out = Vec::with_capacity(w);
                for i in 0..w {
                    out.push(ab[(i + r) % w]);
                }
                Ok(out)
            }
            BvExpr::Concat(hi, lo) => {
                let hi_bits = self.blast_expr(hi)?;
                let lo_bits = self.blast_expr(lo)?;
                let total = hi_bits.len() + lo_bits.len();
                if total == 0 || total > 64 {
                    return Err(format!("Concat resulting width {} out of range 1..=64", total));
                }
                let mut out = Vec::with_capacity(total);
                out.extend_from_slice(&lo_bits);
                out.extend_from_slice(&hi_bits);
                Ok(out)
            }
            BvExpr::Extract { expr, hi, lo } => {
                let bits = self.blast_expr(expr)?;
                if lo > hi || (*hi as usize) >= bits.len() {
                    return Err(format!(
                        "Extract bounds [{hi}:{lo}] invalid for width {}",
                        bits.len()
                    ));
                }
                Ok(bits[(*lo as usize)..=(*hi as usize)].to_vec())
            }
        }
    }

    fn blast_ult(&mut self, a: &[Lit], b: &[Lit]) -> Lit {
        let mut lt = self.get_false();
        for i in 0..a.len() {
            let a_lt_b = self.mk_and(-a[i], b[i]);
            let a_eq_b = self.mk_xnor(a[i], b[i]);
            let eq_and_lt = self.mk_and(a_eq_b, lt);
            lt = self.mk_or(a_lt_b, eq_and_lt);
        }
        lt
    }

    fn blast_constraint(&mut self, c: &BvConstraint) -> Result<Lit, String> {
        match c {
            BvConstraint::Eq(a, b) => {
                let ab = self.blast_expr(a)?;
                let bb = self.blast_expr(b)?;
                if ab.len() != bb.len() {
                    return Err(format!("Eq width mismatch: {} vs {}", ab.len(), bb.len()));
                }
                let eqs: Vec<Lit> = ab
                    .iter()
                    .zip(bb.iter())
                    .map(|(&x, &y)| self.mk_xnor(x, y))
                    .collect();
                Ok(self.mk_and_many(&eqs))
            }
            BvConstraint::Ne(a, b) => {
                let ab = self.blast_expr(a)?;
                let bb = self.blast_expr(b)?;
                if ab.len() != bb.len() {
                    return Err(format!("Ne width mismatch: {} vs {}", ab.len(), bb.len()));
                }
                let diffs: Vec<Lit> = ab
                    .iter()
                    .zip(bb.iter())
                    .map(|(&x, &y)| self.mk_xor(x, y))
                    .collect();
                Ok(self.mk_or_many(&diffs))
            }
            BvConstraint::Ult(a, b) => {
                let ab = self.blast_expr(a)?;
                let bb = self.blast_expr(b)?;
                if ab.len() != bb.len() {
                    return Err(format!("Ult width mismatch: {} vs {}", ab.len(), bb.len()));
                }
                Ok(self.blast_ult(&ab, &bb))
            }
            BvConstraint::Ule(a, b) => {
                let ab = self.blast_expr(a)?;
                let bb = self.blast_expr(b)?;
                if ab.len() != bb.len() {
                    return Err(format!("Ule width mismatch: {} vs {}", ab.len(), bb.len()));
                }
                Ok(-self.blast_ult(&bb, &ab))
            }
            BvConstraint::And(cs) => {
                let mut lits = Vec::with_capacity(cs.len());
                for sub in cs {
                    lits.push(self.blast_constraint(sub)?);
                }
                Ok(self.mk_and_many(&lits))
            }
            BvConstraint::Or(cs) => {
                let mut lits = Vec::with_capacity(cs.len());
                for sub in cs {
                    lits.push(self.blast_constraint(sub)?);
                }
                Ok(self.mk_or_many(&lits))
            }
            BvConstraint::Not(sub) => Ok(-self.blast_constraint(sub)?),
        }
    }
}

/// Bit-blast a conjunction of `BvConstraint`s into an equisatisfiable `CnfFormula`
/// and variable-to-literal mapping.
pub fn bitblast(constraints: &[BvConstraint]) -> Result<(CnfFormula, BvMapping), String> {
    let mut blaster = BitBlaster::new();
    for c in constraints {
        let lit = blaster.blast_constraint(c)?;
        blaster.clauses.push(vec![lit]);
    }
    let formula = CnfFormula {
        num_vars: blaster.num_vars,
        clauses: blaster.clauses,
    };
    let mapping = BvMapping { vars: blaster.vars };
    Ok((formula, mapping))
}

/// Solve a conjunction of `BvConstraint`s with default SAT solver budgets.
///
/// - On `Sat(model)`, every constraint is concretely re-evaluated on `model`
///   to guarantee zero false positives.
/// - On `Unsat(proof)`, the LRAT proof is independently verified against the
///   bit-blasted CNF before returning.
pub fn solve_bv(constraints: &[BvConstraint]) -> BvResult {
    solve_bv_with_config(constraints, SolverConfig::default())
}

/// Solve a conjunction of `BvConstraint`s with explicit SAT solver budgets.
pub fn solve_bv_with_config(constraints: &[BvConstraint], config: SolverConfig) -> BvResult {
    let Ok((cnf, mapping)) = bitblast(constraints) else {
        return BvResult::Unknown;
    };

    match solve_sat_with_config(&cnf, config) {
        SatResult::Sat(sat_model) => {
            let bv_model = mapping.decode_model(&sat_model);
            if constraints.iter().all(|c| c.eval(&bv_model)) {
                BvResult::Sat(bv_model)
            } else {
                // Defensive check: never return an unverified model.
                BvResult::Unknown
            }
        }
        SatResult::Unsat(proof) => {
            if verify_lrat(&cnf, &proof).is_ok() {
                BvResult::Unsat(proof)
            } else {
                BvResult::Unknown
            }
        }
        SatResult::Unknown => BvResult::Unknown,
    }
}
