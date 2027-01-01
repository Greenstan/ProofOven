//! Tier 1: Exact sparse Gauss-Jordan elimination (RREF) and affine linear forms over F_p.

use super::field_fp::{
    fp_add, fp_inv, fp_mul, fp_neg, fp_norm, fp_pow, fp_sub, parse_bigint_literal,
};
use super::LinearFpResult;
use num_bigint::BigInt;
use num_traits::{One, Zero};
use proofoven_syntax::*;
use std::collections::BTreeMap;

/// Exact sparse Gauss-Jordan elimination (RREF) over $\mathbb{F}_p$.
///
/// Each row is `(sparse_coeffs, rhs)` encoding $\sum_{(j, c)} c \cdot x_j \equiv \text{rhs} \pmod p$.
pub fn solve_linear_fp_system(
    num_vars: usize,
    rows: &[(Vec<(usize, BigInt)>, BigInt)],
    prime: &BigInt,
) -> LinearFpResult {
    let mut matrix: Vec<(BTreeMap<usize, BigInt>, BigInt)> = Vec::with_capacity(rows.len());
    for (coeffs, rhs) in rows {
        let mut row_map: BTreeMap<usize, BigInt> = BTreeMap::new();
        for (col, val) in coeffs {
            if *col < num_vars {
                let entry = row_map.entry(*col).or_insert_with(BigInt::zero);
                *entry = fp_add(entry, val, prime);
                if entry.is_zero() {
                    row_map.remove(col);
                }
            }
        }
        matrix.push((row_map, fp_norm(rhs, prime)));
    }

    let mut pivot_row = 0usize;
    let mut pivot_cols: Vec<usize> = Vec::new();
    let mut col_to_pivot_row: BTreeMap<usize, usize> = BTreeMap::new();
    let zero = BigInt::zero();

    for col in 0..num_vars {
        let Some(found) = (pivot_row..matrix.len()).find(|&r| {
            matrix[r]
                .0
                .get(&col)
                .is_some_and(|v| !v.is_zero())
        }) else {
            continue;
        };

        matrix.swap(pivot_row, found);

        let piv_val = matrix[pivot_row]
            .0
            .get(&col)
            .cloned()
            .unwrap_or_else(BigInt::zero);
        let Some(inv) = fp_inv(&piv_val, prime) else {
            continue;
        };

        // Normalize pivot row so pivot entry becomes 1
        for val in matrix[pivot_row].0.values_mut() {
            *val = fp_mul(val, &inv, prime);
        }
        matrix[pivot_row].1 = fp_mul(&matrix[pivot_row].1, &inv, prime);

        let piv_entries: Vec<(usize, BigInt)> = matrix[pivot_row]
            .0
            .iter()
            .filter(|(c, _)| **c != col)
            .map(|(c, v)| (*c, v.clone()))
            .collect();
        let piv_rhs = matrix[pivot_row].1.clone();

        // Eliminate `col` from all other rows (full Gauss-Jordan RREF)
        for (r_idx, row) in matrix.iter_mut().enumerate() {
            if r_idx == pivot_row {
                continue;
            }
            if let Some(factor) = row.0.remove(&col) {
                if factor.is_zero() {
                    continue;
                }
                for (c, pv) in &piv_entries {
                    let cur = row.0.get(c).unwrap_or(&zero);
                    let updated = fp_sub(cur, &fp_mul(&factor, pv, prime), prime);
                    if updated.is_zero() {
                        row.0.remove(c);
                    } else {
                        row.0.insert(*c, updated);
                    }
                }
                row.1 = fp_sub(&row.1, &fp_mul(&factor, &piv_rhs, prime), prime);
            }
        }

        pivot_cols.push(col);
        col_to_pivot_row.insert(col, pivot_row);
        pivot_row += 1;
        if pivot_row == matrix.len() {
            break;
        }
    }

    let rank = pivot_row;

    // Check for contradiction row [0 ... 0 | rhs != 0]
    for row in matrix.iter().skip(rank) {
        if !row.1.is_zero() {
            return LinearFpResult::Inconsistent {
                rank,
                contradiction_rhs: row.1.clone(),
            };
        }
    }

    // Particular solution (setting all free variables to 0)
    let mut particular = vec![BigInt::zero(); num_vars];
    for (r_idx, &pcol) in pivot_cols.iter().enumerate() {
        particular[pcol] = matrix[r_idx].1.clone();
    }

    let free_cols: Vec<usize> = (0..num_vars)
        .filter(|c| !col_to_pivot_row.contains_key(c))
        .collect();

    if free_cols.is_empty() {
        return LinearFpResult::Unique {
            rank,
            solution: particular,
        };
    }

    // Extract nullspace basis: one vector per free column
    let mut nullspace_basis = Vec::with_capacity(free_cols.len());
    for &fcol in &free_cols {
        let mut vec = vec![BigInt::zero(); num_vars];
        vec[fcol] = BigInt::one();
        for (r_idx, &pcol) in pivot_cols.iter().enumerate() {
            if let Some(coeff) = matrix[r_idx].0.get(&fcol) {
                vec[pcol] = fp_neg(coeff, prime);
            }
        }
        nullspace_basis.push(vec);
    }

    LinearFpResult::UnderDetermined {
        rank,
        dof: free_cols.len(),
        particular,
        nullspace_basis,
    }
}

/// Affine linear expression over $\mathbb{F}_p$: $\sum c_k v_k + \text{constant}$.
#[derive(Debug, Clone)]
pub(super) struct LinearForm {
pub(super)     coeffs: BTreeMap<String, BigInt>,
pub(super)     constant: BigInt,
}

impl LinearForm {
pub(super)     fn constant(c: BigInt, p: &BigInt) -> Self {
        Self {
            coeffs: BTreeMap::new(),
            constant: fp_norm(&c, p),
        }
    }

    fn var(name: String) -> Self {
        let mut coeffs = BTreeMap::new();
        coeffs.insert(name, BigInt::one());
        Self {
            coeffs,
            constant: BigInt::zero(),
        }
    }

pub(super)     fn is_constant(&self) -> bool {
        self.coeffs.is_empty()
    }

    fn add(&self, other: &Self, p: &BigInt) -> Self {
        let mut coeffs = self.coeffs.clone();
        for (k, v) in &other.coeffs {
            let entry = coeffs.entry(k.clone()).or_insert_with(BigInt::zero);
            *entry = fp_add(entry, v, p);
            if entry.is_zero() {
                coeffs.remove(k);
            }
        }
        Self {
            coeffs,
            constant: fp_add(&self.constant, &other.constant, p),
        }
    }

pub(super)     fn sub(&self, other: &Self, p: &BigInt) -> Self {
        let mut coeffs = self.coeffs.clone();
        for (k, v) in &other.coeffs {
            let entry = coeffs.entry(k.clone()).or_insert_with(BigInt::zero);
            *entry = fp_sub(entry, v, p);
            if entry.is_zero() {
                coeffs.remove(k);
            }
        }
        Self {
            coeffs,
            constant: fp_sub(&self.constant, &other.constant, p),
        }
    }

    fn scale(&self, factor: &BigInt, p: &BigInt) -> Self {
        let f = fp_norm(factor, p);
        if f.is_zero() {
            return Self::constant(BigInt::zero(), p);
        }
        let mut coeffs = BTreeMap::new();
        for (k, v) in &self.coeffs {
            let nv = fp_mul(v, &f, p);
            if !nv.is_zero() {
                coeffs.insert(k.clone(), nv);
            }
        }
        Self {
            coeffs,
            constant: fp_mul(&self.constant, &f, p),
        }
    }
}

pub(super) fn parse_linear_fp_expr(expr: &Expr, p: &BigInt) -> Option<LinearForm> {
    match expr {
        Expr::Int(n) => Some(LinearForm::constant(BigInt::from(*n), p)),
        Expr::BigInt(s) => Some(LinearForm::constant(parse_bigint_literal(s)?, p)),
        Expr::Bool(b) => Some(LinearForm::constant(BigInt::from(if *b { 1 } else { 0 }), p)),
        Expr::Ident(v) => Some(LinearForm::var(v.clone())),
        Expr::Field { base, field } => {
            if let Expr::Ident(b) = &base.node {
                Some(LinearForm::var(format!("{b}.{field}")))
            } else {
                None
            }
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            expr,
        } => {
            let inner = parse_linear_fp_expr(&expr.node, p)?;
            Some(inner.scale(&fp_neg(&BigInt::one(), p), p))
        }
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Add => {
                let l = parse_linear_fp_expr(&lhs.node, p)?;
                let r = parse_linear_fp_expr(&rhs.node, p)?;
                Some(l.add(&r, p))
            }
            BinOp::Sub => {
                let l = parse_linear_fp_expr(&lhs.node, p)?;
                let r = parse_linear_fp_expr(&rhs.node, p)?;
                Some(l.sub(&r, p))
            }
            BinOp::Mul => {
                let l = parse_linear_fp_expr(&lhs.node, p)?;
                let r = parse_linear_fp_expr(&rhs.node, p)?;
                if l.is_constant() {
                    Some(r.scale(&l.constant, p))
                } else if r.is_constant() {
                    Some(l.scale(&r.constant, p))
                } else {
                    None
                }
            }
            BinOp::Div => {
                let l = parse_linear_fp_expr(&lhs.node, p)?;
                let r = parse_linear_fp_expr(&rhs.node, p)?;
                if r.is_constant() {
                    let inv = fp_inv(&r.constant, p)?;
                    Some(l.scale(&inv, p))
                } else {
                    None
                }
            }
            BinOp::Pow => {
                let l = parse_linear_fp_expr(&lhs.node, p)?;
                let r = parse_linear_fp_expr(&rhs.node, p)?;
                if r.is_constant() {
                    if r.constant.is_zero() {
                        return Some(LinearForm::constant(BigInt::one(), p));
                    }
                    if r.constant == BigInt::one() {
                        return Some(l);
                    }
                    if l.is_constant() {
                        return Some(LinearForm::constant(fp_pow(&l.constant, &r.constant, p)?, p));
                    }
                }
                None
            }
            _ => None,
        },
        _ => None,
    }
}

/// Parse an equality constraint `lhs == rhs` into `LinearForm` representing `lhs - rhs == 0 (mod p)`.
pub(super) fn parse_linear_fp_equation(eq: &Expr, p: &BigInt) -> Option<LinearForm> {
    let Expr::Binary {
        op: BinOp::Eq,
        lhs,
        rhs,
    } = eq
    else {
        return None;
    };
    let l = parse_linear_fp_expr(&lhs.node, p)?;
    let r = parse_linear_fp_expr(&rhs.node, p)?;
    Some(l.sub(&r, p))
}
