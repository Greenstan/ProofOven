//! 3-tier AC4-style F_p + SAT dual-witness ZK circuit verifier and concurrent ROS protocol detector.
//!
//! Tier 1: Exact sparse Gauss-Jordan RREF over F_p (`solve_linear_fp_system`) catching both
//!         rank-deficient / linearly dependent systems and over-constrained inconsistent systems.
//! Tier 2: AC4 input-dependent rank drops (`E_ZK_INPUT_RANK_DROP`) and quadratic multi-root
//!         indeterminacy (`E_ZK_QUADRATIC_MULTIROOT`) with concrete mod-p AST re-evaluation.
//! Tier 3: Boolean / bit-decomposition dual-witness verification (`verify_boolean_gadget_uniqueness`)
//!         via `proofoven-solver` QF_BV bit-blasting with SAT dual-witness extraction and
//!         LRAT-certified uniqueness on UNSAT.

use num_bigint::{BigInt, Sign};
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use proofoven_ir::TypedIr;
use proofoven_solver::bv::{BvConstraint, BvExpr, BvResult};
use proofoven_solver::{bitblast, solve_bv, verify_lrat};
use proofoven_syntax::*;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Default prime field modulus for exact F_p algebraic verification ($2^{16} + 1$).
pub const DEFAULT_ZK_PRIME: u64 = 65_537;

/// Finding emitted by `UnderConstrainedCircuitDetector`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ZkFinding {
    pub code: String,
    pub severity: String,
    pub target: String,
    pub witness_var: String,
    pub message: String,
    pub counterexample: Option<String>,
    pub repair_hint: String,
}

/// LRAT-certified uniqueness record produced by Tier 3 SAT/QF_BV verification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ZkUniquenessCertificate {
    pub target: String,
    pub prime: String,
    pub lrat_steps: usize,
    pub lrat_verified: bool,
}

/// Exact result of Tier 1 sparse Gauss-Jordan elimination (RREF) over $\mathbb{F}_p$.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LinearFpResult {
    /// System has a contradiction row `[0 ... 0 | rhs]` with `rhs != 0 (mod p)`.
    Inconsistent {
        rank: usize,
        contradiction_rhs: BigInt,
    },
    /// Full-rank consistent linear system with a unique solution over $\mathbb{F}_p$.
    Unique {
        rank: usize,
        solution: Vec<BigInt>,
    },
    /// Rank-deficient consistent linear system (`rank < num_vars`) with a particular solution
    /// and a basis of non-zero nullspace vectors.
    UnderDetermined {
        rank: usize,
        dof: usize,
        particular: Vec<BigInt>,
        nullspace_basis: Vec<Vec<BigInt>>,
    },
}

/// Result of Tier 3 boolean/bit-decomposition dual-witness verification via `proofoven-solver`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BooleanGadgetResult {
    /// Circuit is not a translatable boolean/bit gadget within the `<= 16` variable bound.
    NotApplicable,
    /// SAT: found a concrete dual witness `(public_inputs, w1, w2)` with `w1 != w2` verified over F_p.
    DualWitnessFound {
        public_inputs: BTreeMap<String, u64>,
        w1: BTreeMap<String, u64>,
        w2: BTreeMap<String, u64>,
    },
    /// UNSAT: no two distinct boolean witnesses satisfy identical public inputs, certified by LRAT.
    UniqueLratCertified {
        lrat_steps: usize,
        verified: bool,
    },
}

/// Finding emitted by `ConcurrentRosDetector`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RosFinding {
    pub code: String,
    pub severity: String,
    pub target: String,
    pub message: String,
    pub concurrency_evidence: String,
    pub repair_hint: String,
}

/// 3-tier AC4-style F_p + SAT dual-witness detector for under-constrained & inconsistent
/// ZK circuits (`zk_tx`, `@circuit` functions, and ZK circuit protocols).
#[derive(Debug, Default, Clone)]
pub struct UnderConstrainedCircuitDetector;

impl UnderConstrainedCircuitDetector {
    pub fn new() -> Self {
        Self
    }

    /// Analyze all `zk_tx`, circuit `fn`, and circuit `protocol` declarations in `source` and `ir`.
    pub fn analyze(&self, source: &SourceFile, ir: &TypedIr) -> Vec<ZkFinding> {
        self.analyze_with_certificates(source, ir).0
    }

    /// Analyze all circuit declarations and also return any Tier 3 LRAT-certified uniqueness
    /// certificates produced on boolean/bit-decomposition gadgets.
    pub fn analyze_with_certificates(
        &self,
        source: &SourceFile,
        ir: &TypedIr,
    ) -> (Vec<ZkFinding>, Vec<ZkUniquenessCertificate>) {
        let mut findings = Vec::new();
        let mut certificates = Vec::new();
        let items = if source.items.is_empty() {
            &ir.ast.items
        } else {
            &source.items
        };
        let decls = collect_top_decls(items);
        let top_prime = detect_top_level_prime(&decls);

        for decl in decls {
            match &decl.node {
                TopDecl::ZkTx {
                    attrs,
                    name,
                    public_params,
                    private_params,
                    state,
                    requires,
                } => {
                    let pub_names: Vec<String> =
                        public_params.iter().map(|p| p.name.clone()).collect();
                    let priv_names: Vec<String> =
                        private_params.iter().map(|p| p.name.clone()).collect();
                    let prime = detect_circuit_prime(
                        attrs,
                        state,
                        public_params,
                        private_params,
                        top_prime.as_ref(),
                    );
                    analyze_circuit(
                        name,
                        &pub_names,
                        &priv_names,
                        requires,
                        &prime,
                        &mut findings,
                        &mut certificates,
                    );
                }
                TopDecl::Fn {
                    attrs,
                    name,
                    params,
                    ret,
                    body,
                    ..
                } if is_circuit_fn(attrs, name, ret) => {
                    let (pub_names, priv_names) = partition_fn_circuit_params(params);
                    let prime = detect_circuit_prime(attrs, &[], params, &[], top_prime.as_ref());
                    analyze_circuit(
                        name,
                        &pub_names,
                        &priv_names,
                        body,
                        &prime,
                        &mut findings,
                        &mut certificates,
                    );
                }
                TopDecl::Protocol {
                    attrs,
                    name,
                    params,
                    body,
                    ..
                } if is_circuit_proto(attrs, name) => {
                    let (pub_names, priv_names) = partition_fn_circuit_params(params);
                    let mut stmts = Vec::new();
                    collect_proto_stmts_as_stmts(body, &mut stmts);
                    let prime = detect_circuit_prime(attrs, &[], params, &[], top_prime.as_ref());
                    analyze_circuit(
                        name,
                        &pub_names,
                        &priv_names,
                        &stmts,
                        &prime,
                        &mut findings,
                        &mut certificates,
                    );
                }
                _ => {}
            }
        }

        (findings, certificates)
    }
}

fn is_circuit_fn(attrs: &[Attr], name: &str, ret: &Option<TypeExpr>) -> bool {
    if attrs.iter().any(|a| {
        matches!(
            a.name.to_ascii_lowercase().as_str(),
            "circuit" | "zk" | "r1cs" | "plonk" | "zk_circuit"
        )
    }) {
        return true;
    }
    if matches!(ret, Some(TypeExpr::Circuit { .. })) {
        return true;
    }
    let lower = name.to_ascii_lowercase();
    lower.contains("circuit")
        || lower.starts_with("zk_")
        || lower.contains("r1cs")
        || lower.contains("plonk")
}

fn is_circuit_proto(attrs: &[Attr], name: &str) -> bool {
    if attrs.iter().any(|a| {
        matches!(
            a.name.to_ascii_lowercase().as_str(),
            "circuit" | "zk_circuit" | "r1cs" | "plonk"
        )
    }) {
        return true;
    }
    let lower = name.to_ascii_lowercase();
    lower.contains("circuit") || lower.contains("zk_circuit")
}

fn partition_fn_circuit_params(params: &[Param]) -> (Vec<String>, Vec<String>) {
    let mut public_names = Vec::new();
    let mut private_names = Vec::new();

    for p in params {
        let lower = p.name.to_ascii_lowercase();
        let ty_is_private = p.ty.as_ref().is_some_and(type_mentions_private);
        let ty_is_public = p.ty.as_ref().is_some_and(type_mentions_public);

        if ty_is_public
            || lower.starts_with("pub_")
            || matches!(
                lower.as_str(),
                "root"
                    | "nullifier"
                    | "recipient"
                    | "commitment"
                    | "new_commit"
                    | "pk"
                    | "stmt"
                    | "public_input"
            )
        {
            public_names.push(p.name.clone());
        } else if ty_is_private
            || lower.starts_with("priv_")
            || lower.starts_with("wit_")
            || lower.starts_with("secret")
            || is_amount_like(&p.name)
            || matches!(
                lower.as_str(),
                "sk" | "witness" | "note" | "path" | "blinding" | "nonce" | "preimage" | "salt"
            )
        {
            private_names.push(p.name.clone());
        } else {
            public_names.push(p.name.clone());
        }
    }

    (public_names, private_names)
}

fn type_mentions_private(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { path, .. } => path.iter().any(|seg| {
            let l = seg.to_ascii_lowercase();
            l.contains("private") || l.contains("witness") || l.contains("secret")
        }),
        _ => false,
    }
}

fn type_mentions_public(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { path, .. } => path.iter().any(|seg| {
            let l = seg.to_ascii_lowercase();
            l.contains("public")
        }),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Exact F_p Field Arithmetic & Prime Detection
// ---------------------------------------------------------------------------

fn fp_norm(x: &BigInt, p: &BigInt) -> BigInt {
    let r = x % p;
    if r.is_negative() {
        r + p
    } else {
        r
    }
}

fn fp_add(a: &BigInt, b: &BigInt, p: &BigInt) -> BigInt {
    fp_norm(&(a + b), p)
}

fn fp_sub(a: &BigInt, b: &BigInt, p: &BigInt) -> BigInt {
    fp_norm(&(a - b), p)
}

fn fp_mul(a: &BigInt, b: &BigInt, p: &BigInt) -> BigInt {
    fp_norm(&(a * b), p)
}

fn fp_neg(a: &BigInt, p: &BigInt) -> BigInt {
    let n = fp_norm(a, p);
    if n.is_zero() {
        n
    } else {
        p - n
    }
}

fn fp_inv(a: &BigInt, p: &BigInt) -> Option<BigInt> {
    let a_norm = fp_norm(a, p);
    if a_norm.is_zero() {
        return None;
    }
    let egcd = a_norm.extended_gcd(p);
    if egcd.gcd == BigInt::one() {
        Some(fp_norm(&egcd.x, p))
    } else {
        None
    }
}

fn fp_pow(base: &BigInt, exp: &BigInt, p: &BigInt) -> Option<BigInt> {
    let b = fp_norm(base, p);
    if exp.is_negative() {
        let inv = fp_inv(&b, p)?;
        let pos_exp = -exp;
        Some(inv.modpow(&pos_exp, p))
    } else {
        Some(b.modpow(exp, p))
    }
}

/// Compute a square root `r` of `a` mod odd prime `p` via Tonelli-Shanks (`r^2 == a (mod p)`).
fn fp_sqrt(a: &BigInt, p: &BigInt) -> Option<BigInt> {
    let n = fp_norm(a, p);
    if n.is_zero() {
        return Some(BigInt::zero());
    }
    let two = BigInt::from(2u32);
    if p <= &two {
        return None;
    }
    let p_minus_1: BigInt = p - BigInt::one();
    let half_pm1: BigInt = &p_minus_1 >> 1usize;
    // Euler's criterion: n^((p-1)/2) == 1 (mod p)
    if n.modpow(&half_pm1, p) != BigInt::one() {
        return None;
    }

    // Factor p - 1 = q * 2^s with q odd
    let mut q = p_minus_1.clone();
    let mut s = 0usize;
    while (&q & BigInt::one()).is_zero() {
        q >>= 1usize;
        s += 1;
    }

    if s == 1 {
        let exp: BigInt = (p + BigInt::one()) >> 2usize;
        let r = n.modpow(&exp, p);
        return if fp_mul(&r, &r, p) == n { Some(r) } else { None };
    }

    // Find a quadratic non-residue z
    let mut z = BigInt::from(2u32);
    while z.modpow(&half_pm1, p) != p_minus_1 {
        z += BigInt::one();
    }

    let mut m = s;
    let mut c = z.modpow(&q, p);
    let mut t = n.modpow(&q, p);
    let mut r = n.modpow(&((&q + BigInt::one()) >> 1usize), p);

    while t != BigInt::one() {
        let mut i = 1usize;
        let mut t2i = fp_mul(&t, &t, p);
        while t2i != BigInt::one() {
            t2i = fp_mul(&t2i, &t2i, p);
            i += 1;
            if i >= m {
                return None;
            }
        }
        let exp = BigInt::one() << (m - i - 1);
        let b = c.modpow(&exp, p);
        m = i;
        c = fp_mul(&b, &b, p);
        t = fp_mul(&t, &c, p);
        r = fp_mul(&r, &b, p);
    }

    if fp_mul(&r, &r, p) == n {
        // Normalize to the smaller canonical root min(r, p - r)
        let neg_r = fp_neg(&r, p);
        Some(if r <= neg_r { r } else { neg_r })
    } else {
        None
    }
}

fn parse_bigint_literal(s: &str) -> Option<BigInt> {
    let cleaned = s.replace('_', "");
    if let Some(hex) = cleaned
        .strip_prefix("0x")
        .or_else(|| cleaned.strip_prefix("0X"))
    {
        BigInt::parse_bytes(hex.as_bytes(), 16)
    } else {
        BigInt::parse_bytes(cleaned.as_bytes(), 10)
    }
}

fn eval_const_bigint(expr: &Expr) -> Option<BigInt> {
    match expr {
        Expr::Int(n) => Some(BigInt::from(*n)),
        Expr::BigInt(s) => parse_bigint_literal(s),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr,
        } => Some(-eval_const_bigint(&expr.node)?),
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_const_bigint(&lhs.node)?;
            let r = eval_const_bigint(&rhs.node)?;
            match op {
                BinOp::Add => Some(l + r),
                BinOp::Sub => Some(l - r),
                BinOp::Mul => Some(l * r),
                BinOp::Pow => {
                    let e = r.to_u32()?;
                    if e > 512 {
                        return None;
                    }
                    Some(l.pow(e))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn is_probable_prime(n: &BigInt) -> bool {
    let two = BigInt::from(2u32);
    let three = BigInt::from(3u32);
    if n < &two {
        return false;
    }
    if n == &two || n == &three {
        return true;
    }
    if (n & BigInt::one()).is_zero() {
        return false;
    }
    for small in [3u32, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        let sp = BigInt::from(small);
        if n == &sp {
            return true;
        }
        if (n % &sp).is_zero() {
            return false;
        }
    }
    // Deterministic Miller-Rabin bases (exact for all 64-bit numbers and very strong beyond)
    let n_minus_1: BigInt = n - BigInt::one();
    let mut d = n_minus_1.clone();
    let mut r = 0usize;
    while (&d & BigInt::one()).is_zero() {
        d >>= 1usize;
        r += 1;
    }
    for base in [2u32, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        let a = BigInt::from(base);
        if &a >= n {
            continue;
        }
        let mut x = a.modpow(&d, n);
        if x == BigInt::one() || x == n_minus_1 {
            continue;
        }
        let mut composite = true;
        for _ in 0..r.saturating_sub(1) {
            x = fp_mul(&x, &x, n);
            if x == n_minus_1 {
                composite = false;
                break;
            }
        }
        if composite {
            return false;
        }
    }
    true
}

fn detect_top_level_prime(decls: &[&Spanned<TopDecl>]) -> Option<BigInt> {
    for d in decls {
        if let TopDecl::Const { name, value, .. } = &d.node {
            let upper = name.to_ascii_uppercase();
            if matches!(
                upper.as_str(),
                "FIELD_PRIME" | "ZK_PRIME" | "PRIME_MODULUS" | "MODULUS_P"
            ) {
                if let Some(cand) = eval_const_bigint(&value.node) {
                    if cand > BigInt::from(2u32) && is_probable_prime(&cand) {
                        return Some(cand);
                    }
                }
            }
        }
    }
    None
}

fn detect_circuit_prime(
    attrs: &[Attr],
    state: &[(String, Spanned<Expr>)],
    public_params: &[Param],
    private_params: &[Param],
    top_prime: Option<&BigInt>,
) -> BigInt {
    for attr in attrs {
        if matches!(
            attr.name.to_ascii_lowercase().as_str(),
            "prime" | "field" | "modulus" | "fp"
        ) {
            if let Some(arg) = attr.args.first() {
                if let Some(cand) = eval_const_bigint(&arg.value.node) {
                    if cand > BigInt::from(2u32) && is_probable_prime(&cand) {
                        return cand;
                    }
                }
            }
        }
    }
    for (k, v) in state {
        if matches!(
            k.to_ascii_lowercase().as_str(),
            "p" | "prime" | "modulus" | "field_prime"
        ) {
            if let Some(cand) = eval_const_bigint(&v.node) {
                if cand > BigInt::from(2u32) && is_probable_prime(&cand) {
                    return cand;
                }
            }
        }
    }
    for param in public_params.iter().chain(private_params.iter()) {
        if let Some(TypeExpr::Named { path, args }) = &param.ty {
            let is_field = path.iter().any(|s| {
                matches!(
                    s.to_ascii_lowercase().as_str(),
                    "field" | "fp" | "gf" | "zp"
                )
            });
            if is_field {
                for a in args {
                    if let Some(e) = unwrap_type_arg_expr(a) {
                        if let Some(cand) = eval_const_bigint(&e.node) {
                            if cand > BigInt::from(2u32) && is_probable_prime(&cand) {
                                return cand;
                            }
                        }
                    }
                }
            }
        }
    }
    top_prime
        .cloned()
        .unwrap_or_else(|| BigInt::from(DEFAULT_ZK_PRIME))
}

fn unwrap_type_arg_expr(arg: &TypeArg) -> Option<&Spanned<Expr>> {
    match arg {
        TypeArg::Expr(e) => Some(e),
        TypeArg::Named { value, .. } => unwrap_type_arg_expr(value),
        TypeArg::Type(_) | TypeArg::Star => None,
    }
}

// ---------------------------------------------------------------------------
// Tier 1: Exact Sparse Gauss-Jordan Elimination (RREF) over F_p
// ---------------------------------------------------------------------------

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
struct LinearForm {
    coeffs: BTreeMap<String, BigInt>,
    constant: BigInt,
}

impl LinearForm {
    fn constant(c: BigInt, p: &BigInt) -> Self {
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

    fn is_constant(&self) -> bool {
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

    fn sub(&self, other: &Self, p: &BigInt) -> Self {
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

fn parse_linear_fp_expr(expr: &Expr, p: &BigInt) -> Option<LinearForm> {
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
fn parse_linear_fp_equation(eq: &Expr, p: &BigInt) -> Option<LinearForm> {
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

// ---------------------------------------------------------------------------
// Concrete F_p AST Evaluator & Dual-Witness Verifier
// ---------------------------------------------------------------------------

fn is_opaque_predicate_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    matches!(
        lower.as_str(),
        "merkle_verify"
            | "range_check"
            | "in_range"
            | "check_bound"
            | "verify_sig"
            | "verify_proof"
            | "nonneg"
            | "non_neg"
            | "assert"
            | "require"
            | "verify"
    ) || lower.contains("verify")
        || lower.contains("range")
        || lower.contains("check_bound")
}

/// Concretely evaluate an arithmetic/cryptographic expression over $\mathbb{F}_p$.
fn eval_fp_expr(expr: &Expr, env: &BTreeMap<String, BigInt>, p: &BigInt) -> Option<BigInt> {
    match expr {
        Expr::Int(n) => Some(fp_norm(&BigInt::from(*n), p)),
        Expr::BigInt(s) => Some(fp_norm(&parse_bigint_literal(s)?, p)),
        Expr::Bool(b) => Some(BigInt::from(if *b { 1u32 } else { 0u32 })),
        Expr::Ident(v) => env.get(v).map(|val| fp_norm(val, p)),
        Expr::Field { base, field } => {
            if let Expr::Ident(b) = &base.node {
                env.get(&format!("{b}.{field}")).map(|val| fp_norm(val, p))
            } else {
                None
            }
        }
        Expr::Unary { op, expr } => {
            let v = eval_fp_expr(&expr.node, env, p)?;
            match op {
                UnaryOp::Neg => Some(fp_neg(&v, p)),
                UnaryOp::BitNot => {
                    if v <= BigInt::one() {
                        Some(fp_sub(&BigInt::one(), &v, p))
                    } else {
                        Some(fp_sub(&(p - BigInt::one()), &v, p))
                    }
                }
                UnaryOp::Not => Some(if v.is_zero() {
                    BigInt::one()
                } else {
                    BigInt::zero()
                }),
                UnaryOp::Inv => fp_inv(&v, p),
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_fp_expr(&lhs.node, env, p)?;
            let r = eval_fp_expr(&rhs.node, env, p)?;
            match op {
                BinOp::Add => Some(fp_add(&l, &r, p)),
                BinOp::Sub => Some(fp_sub(&l, &r, p)),
                BinOp::Mul => Some(fp_mul(&l, &r, p)),
                BinOp::Div => Some(fp_mul(&l, &fp_inv(&r, p)?, p)),
                BinOp::Mod => {
                    if r.is_zero() {
                        None
                    } else {
                        Some(fp_norm(&(l % r), p))
                    }
                }
                BinOp::Pow => fp_pow(&l, &r, p),
                BinOp::Xor => Some(fp_norm(&(l ^ r), p)),
                BinOp::BitAnd => Some(fp_norm(&(l & r), p)),
                BinOp::BitOr => Some(fp_norm(&(l | r), p)),
                _ => None,
            }
        }
        Expr::Call { callee, args, .. } => {
            let cname = callee_name(&callee.node);
            if cname.is_empty() || is_opaque_predicate_name(&cname) {
                return None;
            }
            // Deterministic finite-field instantiation of pure hash/commitment functions
            let mut hasher = blake3::Hasher::new();
            hasher.update(b"ProofOven-ZK-Fp-Model:");
            hasher.update(cname.as_bytes());
            hasher.update(b":");
            for a in args {
                let v = eval_fp_expr(&a.value.node, env, p)?;
                let (_, bytes) = v.to_bytes_be();
                hasher.update(&(bytes.len() as u64).to_be_bytes());
                hasher.update(&bytes);
            }
            let digest = hasher.finalize();
            let val = BigInt::from_bytes_be(Sign::Plus, &digest.as_bytes()[..16]);
            Some(fp_norm(&val, p))
        }
        _ => None,
    }
}

/// Concretely evaluate a constraint expression over $\mathbb{F}_p$.
fn eval_fp_constraint(expr: &Expr, env: &BTreeMap<String, BigInt>, p: &BigInt) -> Option<bool> {
    match expr {
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Eq => Some(eval_fp_expr(&lhs.node, env, p)? == eval_fp_expr(&rhs.node, env, p)?),
            BinOp::Ne => Some(eval_fp_expr(&lhs.node, env, p)? != eval_fp_expr(&rhs.node, env, p)?),
            BinOp::Lt => Some(eval_fp_expr(&lhs.node, env, p)? < eval_fp_expr(&rhs.node, env, p)?),
            BinOp::Le => Some(eval_fp_expr(&lhs.node, env, p)? <= eval_fp_expr(&rhs.node, env, p)?),
            BinOp::Gt => Some(eval_fp_expr(&lhs.node, env, p)? > eval_fp_expr(&rhs.node, env, p)?),
            BinOp::Ge => Some(eval_fp_expr(&lhs.node, env, p)? >= eval_fp_expr(&rhs.node, env, p)?),
            BinOp::And => Some(
                eval_fp_constraint(&lhs.node, env, p)? && eval_fp_constraint(&rhs.node, env, p)?,
            ),
            BinOp::Or => Some(
                eval_fp_constraint(&lhs.node, env, p)? || eval_fp_constraint(&rhs.node, env, p)?,
            ),
            _ => None,
        },
        Expr::Unary {
            op: UnaryOp::Not,
            expr,
        } => Some(!eval_fp_constraint(&expr.node, env, p)?),
        Expr::Bool(b) => Some(*b),
        _ => None,
    }
}

/// Concretely verify that `w1 != w2 (mod p)` and that BOTH `(pub_env, w1)` and `(pub_env, w2)`
/// satisfy EVERY constraint in `equations` over $\mathbb{F}_p$.
fn verify_dual_witnesses(
    equations: &[Expr],
    private_params: &[String],
    pub_env: &BTreeMap<String, BigInt>,
    w1: &BTreeMap<String, BigInt>,
    w2: &BTreeMap<String, BigInt>,
    p: &BigInt,
) -> bool {
    let mut differing_vars = BTreeSet::new();
    for v in private_params {
        let v1 = w1.get(v).map(|x| fp_norm(x, p));
        let v2 = w2.get(v).map(|x| fp_norm(x, p));
        match (v1, v2) {
            (Some(a), Some(b)) => {
                if a != b {
                    differing_vars.insert(v.clone());
                }
            }
            _ => return false,
        }
    }
    if differing_vars.is_empty() {
        return false;
    }

    let mut env1 = pub_env.clone();
    for (k, v) in w1 {
        env1.insert(k.clone(), fp_norm(v, p));
    }
    let mut env2 = pub_env.clone();
    for (k, v) in w2 {
        env2.insert(k.clone(), fp_norm(v, p));
    }

    for eq in equations {
        match (
            eval_fp_constraint(eq, &env1, p),
            eval_fp_constraint(eq, &env2, p),
        ) {
            (Some(true), Some(true)) => {}
            (None, None) => {
                // Only accept an opaque predicate call (e.g. `merkle_verify(...)`) if none of its
                // referenced variables differ between w1 and w2.
                if matches!(eq, Expr::Call { .. }) {
                    let mut refs = BTreeSet::new();
                    collect_expr_refs(eq, &mut refs);
                    if !refs.is_disjoint(&differing_vars) {
                        return false;
                    }
                } else {
                    return false;
                }
            }
            _ => return false,
        }
    }

    true
}

fn format_assignment(map: &BTreeMap<String, BigInt>, p: &BigInt) -> String {
    map.iter()
        .map(|(k, v)| format!("{k} = {}", fp_norm(v, p)))
        .collect::<Vec<_>>()
        .join(", ")
}

fn format_u64_assignment(map: &BTreeMap<String, u64>) -> String {
    map.iter()
        .map(|(k, v)| format!("{k} = {v}"))
        .collect::<Vec<_>>()
        .join(", ")
}

// ---------------------------------------------------------------------------
// Local Assignment Inlining
// ---------------------------------------------------------------------------

fn substitute_expr_locals(
    expr: &Expr,
    locals: &BTreeMap<String, Expr>,
    depth: usize,
) -> Expr {
    if depth == 0 || locals.is_empty() {
        return expr.clone();
    }
    match expr {
        Expr::Ident(name) => {
            if let Some(rep) = locals.get(name) {
                substitute_expr_locals(rep, locals, depth - 1)
            } else {
                expr.clone()
            }
        }
        Expr::Unary { op, expr: inner } => Expr::Unary {
            op: *op,
            expr: Box::new(Spanned::new(
                substitute_expr_locals(&inner.node, locals, depth - 1),
                inner.span,
            )),
        },
        Expr::Binary { op, lhs, rhs } => Expr::Binary {
            op: *op,
            lhs: Box::new(Spanned::new(
                substitute_expr_locals(&lhs.node, locals, depth - 1),
                lhs.span,
            )),
            rhs: Box::new(Spanned::new(
                substitute_expr_locals(&rhs.node, locals, depth - 1),
                rhs.span,
            )),
        },
        Expr::Call {
            callee,
            using,
            args,
        } => Expr::Call {
            callee: callee.clone(),
            using: using.clone(),
            args: args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: Spanned::new(
                        substitute_expr_locals(&a.value.node, locals, depth - 1),
                        a.value.span,
                    ),
                })
                .collect(),
        },
        _ => expr.clone(),
    }
}

// ---------------------------------------------------------------------------
// Tier 2 Helpers: Input-Dependent Rank Drops & Quadratic Multi-Root
// ---------------------------------------------------------------------------

fn is_zero_literal(expr: &Expr) -> bool {
    match expr {
        Expr::Int(0) => true,
        Expr::BigInt(s) => parse_bigint_literal(s).is_some_and(|v| v.is_zero()),
        _ => false,
    }
}

fn flatten_mul_factors<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Binary {
        op: BinOp::Mul,
        lhs,
        rhs,
    } = expr
    {
        flatten_mul_factors(&lhs.node, out);
        flatten_mul_factors(&rhs.node, out);
    } else {
        out.push(expr);
    }
}

/// Solve a non-constant linear form `sum c_i * v_i + const == 0 (mod p)` over `vars`
/// to obtain a concrete assignment making the form evaluate to `0 (mod p)`.
fn solve_single_linear_form_zero(
    form: &LinearForm,
    p: &BigInt,
) -> Option<BTreeMap<String, BigInt>> {
    if form.coeffs.is_empty() {
        return None;
    }
    let mut env = BTreeMap::new();
    let mut iter = form.coeffs.iter();
    let (first_var, first_coeff) = iter.next()?;
    let inv = fp_inv(first_coeff, p)?;
    // Set remaining variables in this factor to 0, solve `first_coeff * first_var + constant == 0`
    for (other_var, _) in iter {
        env.insert(other_var.clone(), BigInt::zero());
    }
    let val = fp_mul(&fp_neg(&form.constant, p), &inv, p);
    env.insert(first_var.clone(), val);
    Some(env)
}

/// Recognize `w * w` or `w^2` (or `(-w) * (-w)`), returning `w`.
fn extract_squared_var(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => match (&lhs.node, &rhs.node) {
            (Expr::Ident(a), Expr::Ident(b)) if a == b => Some(a.clone()),
            (
                Expr::Unary {
                    op: UnaryOp::Neg,
                    expr: a,
                },
                Expr::Unary {
                    op: UnaryOp::Neg,
                    expr: b,
                },
            ) => match (&a.node, &b.node) {
                (Expr::Ident(na), Expr::Ident(nb)) if na == nb => Some(na.clone()),
                _ => None,
            },
            _ => None,
        },
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs,
        } => {
            let exp_is_two = matches!(rhs.node, Expr::Int(2))
                || matches!(&rhs.node, Expr::BigInt(s) if parse_bigint_literal(s) == Some(BigInt::from(2u32)));
            if exp_is_two {
                if let Expr::Ident(w) = &lhs.node {
                    return Some(w.clone());
                }
            }
            None
        }
        _ => None,
    }
}

/// Extract `(w, rhs_expr)` from `w^2 == rhs`, `w*w == rhs`, `w^2 - rhs == 0`, etc.,
/// ensuring `w` is a private witness and `rhs_expr` does not reference `w`.
fn extract_quadratic_witness_eq<'a>(
    eq: &'a Expr,
    priv_set: &BTreeSet<&str>,
) -> Option<(String, &'a Expr)> {
    let Expr::Binary {
        op: BinOp::Eq,
        lhs,
        rhs,
    } = eq
    else {
        return None;
    };

    let check = |w: String, other: &'a Expr| -> Option<(String, &'a Expr)> {
        if !priv_set.contains(w.as_str()) {
            return None;
        }
        let mut refs = BTreeSet::new();
        collect_expr_refs(other, &mut refs);
        if refs.contains(&w) {
            return None;
        }
        Some((w, other))
    };

    if let Some(w) = extract_squared_var(&lhs.node) {
        return check(w, &rhs.node);
    }
    if let Some(w) = extract_squared_var(&rhs.node) {
        return check(w, &lhs.node);
    }
    if is_zero_literal(&rhs.node) {
        if let Expr::Binary {
            op: BinOp::Sub,
            lhs: a,
            rhs: b,
        } = &lhs.node
        {
            if let Some(w) = extract_squared_var(&a.node) {
                return check(w, &b.node);
            }
            if let Some(w) = extract_squared_var(&b.node) {
                return check(w, &a.node);
            }
        }
    }
    if is_zero_literal(&lhs.node) {
        if let Expr::Binary {
            op: BinOp::Sub,
            lhs: a,
            rhs: b,
        } = &rhs.node
        {
            if let Some(w) = extract_squared_var(&a.node) {
                return check(w, &b.node);
            }
            if let Some(w) = extract_squared_var(&b.node) {
                return check(w, &a.node);
            }
        }
    }

    None
}

// ---------------------------------------------------------------------------
// Tier 3: Boolean / Bit-Decomposition Dual-Witness via `proofoven-solver`
// ---------------------------------------------------------------------------

/// Detect boolean constraint `b * (b - 1) == 0`, `(b - 1) * b == 0`, `b * (1 - b) == 0`,
/// `b * b == b`, `b^2 == b`, `b^2 - b == 0`, etc., returning the boolean variable name `b`.
fn extract_boolean_constraint_var(eq: &Expr) -> Option<String> {
    let Expr::Binary {
        op: BinOp::Eq,
        lhs,
        rhs,
    } = eq
    else {
        return None;
    };

    // Case 1: `b * b == b`, `b == b * b`, `b^2 == b`, `b == b^2`
    if let (Some(w), Expr::Ident(v)) = (extract_squared_var(&lhs.node), &rhs.node) {
        if w == *v {
            return Some(w);
        }
    }
    if let (Expr::Ident(v), Some(w)) = (&lhs.node, extract_squared_var(&rhs.node)) {
        if w == *v {
            return Some(w);
        }
    }

    // Case 2: `expr == 0` or `0 == expr`
    let zero_side = if is_zero_literal(&rhs.node) {
        Some(&lhs.node)
    } else if is_zero_literal(&lhs.node) {
        Some(&rhs.node)
    } else {
        None
    }?;

    match zero_side {
        // `b * (b - 1)`, `(b - 1) * b`, `b * (1 - b)`, `(1 - b) * b`
        Expr::Binary {
            op: BinOp::Mul,
            lhs: a,
            rhs: b,
        } => {
            if let Some(v) = match_var_times_var_minus_one(&a.node, &b.node)
                .or_else(|| match_var_times_var_minus_one(&b.node, &a.node))
            {
                return Some(v);
            }
            None
        }
        // `b*b - b`, `b^2 - b`, `b - b*b`, `b - b^2`
        Expr::Binary {
            op: BinOp::Sub,
            lhs: a,
            rhs: b,
        } => {
            if let (Some(w), Expr::Ident(v)) = (extract_squared_var(&a.node), &b.node) {
                if w == *v {
                    return Some(w);
                }
            }
            if let (Expr::Ident(v), Some(w)) = (&a.node, extract_squared_var(&b.node)) {
                if w == *v {
                    return Some(w);
                }
            }
            None
        }
        _ => None,
    }
}

fn match_var_times_var_minus_one(var_expr: &Expr, factor_expr: &Expr) -> Option<String> {
    let Expr::Ident(v) = var_expr else {
        return None;
    };
    let Expr::Binary {
        op: BinOp::Sub,
        lhs,
        rhs,
    } = factor_expr
    else {
        return None;
    };
    match (&lhs.node, &rhs.node) {
        (Expr::Ident(a), Expr::Int(1)) if a == v => Some(v.clone()),
        (Expr::Int(1), Expr::Ident(a)) if a == v => Some(v.clone()),
        _ => None,
    }
}

fn bv_var_name(name: &str, priv_set: &BTreeSet<&str>, copy_suffix: &str) -> String {
    if priv_set.contains(name) {
        format!("{name}__{copy_suffix}")
    } else {
        name.to_string()
    }
}

/// Translate a 1-bit boolean expression into `BvExpr` (width 1).
fn translate_expr_to_bv1(
    expr: &Expr,
    priv_set: &BTreeSet<&str>,
    copy_suffix: &str,
) -> Option<BvExpr> {
    match expr {
        Expr::Int(0) | Expr::Bool(false) => Some(BvExpr::Const(0, 1)),
        Expr::Int(1) | Expr::Bool(true) => Some(BvExpr::Const(1, 1)),
        Expr::Ident(name) => Some(BvExpr::Var(bv_var_name(name, priv_set, copy_suffix), 1)),
        Expr::Unary {
            op: UnaryOp::Not | UnaryOp::BitNot,
            expr,
        } => Some(BvExpr::Not(Box::new(translate_expr_to_bv1(
            &expr.node,
            priv_set,
            copy_suffix,
        )?))),
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Xor => Some(BvExpr::Xor(
                Box::new(translate_expr_to_bv1(&lhs.node, priv_set, copy_suffix)?),
                Box::new(translate_expr_to_bv1(&rhs.node, priv_set, copy_suffix)?),
            )),
            BinOp::BitAnd | BinOp::Mul => Some(BvExpr::And(
                Box::new(translate_expr_to_bv1(&lhs.node, priv_set, copy_suffix)?),
                Box::new(translate_expr_to_bv1(&rhs.node, priv_set, copy_suffix)?),
            )),
            BinOp::BitOr => Some(BvExpr::Or(
                Box::new(translate_expr_to_bv1(&lhs.node, priv_set, copy_suffix)?),
                Box::new(translate_expr_to_bv1(&rhs.node, priv_set, copy_suffix)?),
            )),
            // `1 - b` on a boolean is `!b`
            BinOp::Sub if matches!(lhs.node, Expr::Int(1)) => Some(BvExpr::Not(Box::new(
                translate_expr_to_bv1(&rhs.node, priv_set, copy_suffix)?,
            ))),
            _ => None,
        },
        _ => None,
    }
}

fn translate_eq_to_bv1(
    eq: &Expr,
    priv_set: &BTreeSet<&str>,
    copy_suffix: &str,
) -> Option<BvConstraint> {
    let Expr::Binary {
        op: BinOp::Eq,
        lhs,
        rhs,
    } = eq
    else {
        return None;
    };
    let l = translate_expr_to_bv1(&lhs.node, priv_set, copy_suffix)?;
    let r = translate_expr_to_bv1(&rhs.node, priv_set, copy_suffix)?;
    Some(BvConstraint::Eq(l, r))
}

fn bv_zext_1_to_w(bit: BvExpr, width: u8) -> BvExpr {
    if width <= 1 {
        bit
    } else {
        BvExpr::Concat(Box::new(BvExpr::Const(0, width - 1)), Box::new(bit))
    }
}

fn bv_scale_const_u64(expr: BvExpr, coeff: u64, width: u8) -> BvExpr {
    if coeff == 0 {
        return BvExpr::Const(0, width);
    }
    if coeff == 1 {
        return expr;
    }
    let mut acc: Option<BvExpr> = None;
    for bit_idx in 0..16u8 {
        if ((coeff >> bit_idx) & 1) == 1 {
            let term = if bit_idx == 0 {
                expr.clone()
            } else {
                BvExpr::ShlConst(Box::new(expr.clone()), bit_idx)
            };
            acc = Some(match acc {
                None => term,
                Some(prev) => BvExpr::Add(Box::new(prev), Box::new(term)),
            });
        }
    }
    acc.unwrap_or_else(|| BvExpr::Const(0, width))
}

/// Translate a multi-bit linear/bit-decomposition expression over 1-bit boolean private vars
/// and `width`-bit public vars (e.g. `b0 + 2*b1 + 4*b2 == pub`, `a + b == pub`).
fn translate_expr_to_bv_wide(
    expr: &Expr,
    priv_set: &BTreeSet<&str>,
    copy_suffix: &str,
    width: u8,
) -> Option<BvExpr> {
    match expr {
        Expr::Int(n) if *n >= 0 && *n <= 4095 => Some(BvExpr::Const(*n as u64, width)),
        Expr::Bool(b) => Some(BvExpr::Const(if *b { 1 } else { 0 }, width)),
        Expr::Ident(name) => {
            if priv_set.contains(name.as_str()) {
                Some(bv_zext_1_to_w(
                    BvExpr::Var(bv_var_name(name, priv_set, copy_suffix), 1),
                    width,
                ))
            } else {
                Some(BvExpr::Var(name.clone(), width))
            }
        }
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Add => Some(BvExpr::Add(
                Box::new(translate_expr_to_bv_wide(&lhs.node, priv_set, copy_suffix, width)?),
                Box::new(translate_expr_to_bv_wide(&rhs.node, priv_set, copy_suffix, width)?),
            )),
            BinOp::Sub => Some(BvExpr::Sub(
                Box::new(translate_expr_to_bv_wide(&lhs.node, priv_set, copy_suffix, width)?),
                Box::new(translate_expr_to_bv_wide(&rhs.node, priv_set, copy_suffix, width)?),
            )),
            BinOp::Mul => {
                if let Expr::Int(c) = lhs.node {
                    if (0..=4095).contains(&c) {
                        let r = translate_expr_to_bv_wide(&rhs.node, priv_set, copy_suffix, width)?;
                        return Some(bv_scale_const_u64(r, c as u64, width));
                    }
                }
                if let Expr::Int(c) = rhs.node {
                    if (0..=4095).contains(&c) {
                        let l = translate_expr_to_bv_wide(&lhs.node, priv_set, copy_suffix, width)?;
                        return Some(bv_scale_const_u64(l, c as u64, width));
                    }
                }
                // Product of two 1-bit boolean expressions
                let l1 = translate_expr_to_bv1(&lhs.node, priv_set, copy_suffix)?;
                let r1 = translate_expr_to_bv1(&rhs.node, priv_set, copy_suffix)?;
                Some(bv_zext_1_to_w(BvExpr::And(Box::new(l1), Box::new(r1)), width))
            }
            BinOp::Xor | BinOp::BitAnd | BinOp::BitOr => {
                let b1 = translate_expr_to_bv1(expr, priv_set, copy_suffix)?;
                Some(bv_zext_1_to_w(b1, width))
            }
            _ => None,
        },
        _ => None,
    }
}

fn translate_eq_to_bv_wide(
    eq: &Expr,
    priv_set: &BTreeSet<&str>,
    copy_suffix: &str,
    width: u8,
) -> Option<BvConstraint> {
    let Expr::Binary {
        op: BinOp::Eq,
        lhs,
        rhs,
    } = eq
    else {
        return None;
    };
    let l = translate_expr_to_bv_wide(&lhs.node, priv_set, copy_suffix, width)?;
    let r = translate_expr_to_bv_wide(&rhs.node, priv_set, copy_suffix, width)?;
    Some(BvConstraint::Eq(l, r))
}

/// Tier 3: Boolean / bit-decomposition dual-witness verifier backed by `proofoven-solver`.
///
/// Encodes $\exists w_1 \neq w_2.\; C(x, w_1) \wedge C(x, w_2)$ into `BvConstraint` (1-bit private
/// witness variables), runs `proofoven_solver::solve_bv`:
/// - `Sat(model)` -> verifies concrete `(w1, w2)` against all original AST constraints mod `prime`.
/// - `Unsat(lrat_proof)` -> independently verifies `lrat_proof` with `proofoven_solver::verify_lrat`
///   and returns `BooleanGadgetResult::UniqueLratCertified`.
pub fn verify_boolean_gadget_uniqueness(
    public_params: &[String],
    private_params: &[String],
    equations: &[Expr],
    prime: &BigInt,
) -> BooleanGadgetResult {
    if private_params.is_empty() || private_params.len() > 16 {
        return BooleanGadgetResult::NotApplicable;
    }

    let priv_set: BTreeSet<&str> = private_params.iter().map(|s| s.as_str()).collect();
    let mut bool_vars: BTreeSet<String> = BTreeSet::new();
    let mut other_eqs: Vec<&Expr> = Vec::new();

    for eq in equations {
        if let Some(bvar) = extract_boolean_constraint_var(eq) {
            bool_vars.insert(bvar);
        } else {
            other_eqs.push(eq);
        }
    }

    // Require at least one boolean constraint AND that every private witness is boolean-constrained.
    if bool_vars.is_empty() || !private_params.iter().all(|w| bool_vars.contains(w)) {
        return BooleanGadgetResult::NotApplicable;
    }

    // Try pure 1-bit mode first (ideal for `a xor b == pub`, `a == pub`, `a & b == pub`, etc.).
    let mut bv_constraints: Vec<BvConstraint> = Vec::new();
    let mut pure_1bit_ok = true;
    for eq in &other_eqs {
        if let (Some(c1), Some(c2)) = (
            translate_eq_to_bv1(eq, &priv_set, "w1"),
            translate_eq_to_bv1(eq, &priv_set, "w2"),
        ) {
            bv_constraints.push(c1);
            bv_constraints.push(c2);
        } else {
            pure_1bit_ok = false;
            break;
        }
    }

    // Fallback to 16-bit multi-bit linear bit-decomposition mode (`b0 + 2*b1 == pub`, etc.).
    if !pure_1bit_ok {
        bv_constraints.clear();
        let wide_width = 16u8;
        // Require prime > 2^16 so 16-bit non-wrapping sums are exact in F_p
        if prime < &BigInt::from(65_537u64) {
            return BooleanGadgetResult::NotApplicable;
        }
        for eq in &other_eqs {
            if let (Some(c1), Some(c2)) = (
                translate_eq_to_bv_wide(eq, &priv_set, "w1", wide_width),
                translate_eq_to_bv_wide(eq, &priv_set, "w2", wide_width),
            ) {
                bv_constraints.push(c1);
                bv_constraints.push(c2);
            } else {
                return BooleanGadgetResult::NotApplicable;
            }
        }
    }

    // Distinct witness clause: w1 != w2
    let diff_clauses: Vec<BvConstraint> = private_params
        .iter()
        .map(|w| {
            BvConstraint::Ne(
                BvExpr::Var(format!("{w}__w1"), 1),
                BvExpr::Var(format!("{w}__w2"), 1),
            )
        })
        .collect();
    bv_constraints.push(BvConstraint::Or(diff_clauses));

    match solve_bv(&bv_constraints) {
        BvResult::Sat(model) => {
            let mut public_inputs = BTreeMap::new();
            let mut pub_big = BTreeMap::new();
            for p in public_params {
                let val = model.get(p).copied().unwrap_or(0);
                public_inputs.insert(p.clone(), val);
                pub_big.insert(p.clone(), BigInt::from(val));
            }
            let mut w1 = BTreeMap::new();
            let mut w2 = BTreeMap::new();
            let mut w1_big = BTreeMap::new();
            let mut w2_big = BTreeMap::new();
            for w in private_params {
                let v1 = model.get(&format!("{w}__w1")).copied().unwrap_or(0);
                let v2 = model.get(&format!("{w}__w2")).copied().unwrap_or(0);
                w1.insert(w.clone(), v1);
                w2.insert(w.clone(), v2);
                w1_big.insert(w.clone(), BigInt::from(v1));
                w2_big.insert(w.clone(), BigInt::from(v2));
            }
            // Concretely verify against the original AST equations over F_p
            if verify_dual_witnesses(equations, private_params, &pub_big, &w1_big, &w2_big, prime) {
                BooleanGadgetResult::DualWitnessFound {
                    public_inputs,
                    w1,
                    w2,
                }
            } else {
                BooleanGadgetResult::NotApplicable
            }
        }
        BvResult::Unsat(lrat_proof) => {
            // Independently verify LRAT proof against the bit-blasted CNF
            if let Ok((cnf, _)) = bitblast(&bv_constraints) {
                if verify_lrat(&cnf, &lrat_proof).is_ok() {
                    return BooleanGadgetResult::UniqueLratCertified {
                        lrat_steps: lrat_proof.steps.len(),
                        verified: true,
                    };
                }
            }
            BooleanGadgetResult::NotApplicable
        }
        BvResult::Unknown => BooleanGadgetResult::NotApplicable,
    }
}

// ---------------------------------------------------------------------------
// Circuit Analysis Orchestrator (Tiers 1 + 2 + 3 + Range/Public Checks)
// ---------------------------------------------------------------------------

fn synthesize_concrete_pub_and_witness(
    public_params: &[String],
    private_params: &[String],
    equations: &[Expr],
    base_pub: Option<&BTreeMap<String, BigInt>>,
    base_priv: Option<&BTreeMap<String, BigInt>>,
    vary_witness: &str,
    prime: &BigInt,
) -> Option<(
    BTreeMap<String, BigInt>,
    BTreeMap<String, BigInt>,
    BTreeMap<String, BigInt>,
)> {
    let pub_set: BTreeSet<&str> = public_params.iter().map(|s| s.as_str()).collect();
    let mut pub_env: BTreeMap<String, BigInt> = BTreeMap::new();
    for p in public_params {
        let v = base_pub
            .and_then(|m| m.get(p))
            .cloned()
            .unwrap_or_else(BigInt::one);
        pub_env.insert(p.clone(), fp_norm(&v, prime));
    }

    let mut w1: BTreeMap<String, BigInt> = BTreeMap::new();
    let mut w2: BTreeMap<String, BigInt> = BTreeMap::new();
    for w in private_params {
        if w == vary_witness {
            w1.insert(w.clone(), BigInt::zero());
            w2.insert(w.clone(), BigInt::one());
        } else {
            let v = base_priv
                .and_then(|m| m.get(w))
                .cloned()
                .unwrap_or_else(BigInt::one);
            let vn = fp_norm(&v, prime);
            w1.insert(w.clone(), vn.clone());
            w2.insert(w.clone(), vn);
        }
    }

    // Solve public output equalities of the form `pub_var == expr(priv, other_pub)`
    for _ in 0..4 {
        let mut combined = pub_env.clone();
        for (k, v) in &w1 {
            combined.insert(k.clone(), v.clone());
        }
        let mut changed = false;
        for eq in equations {
            if let Expr::Binary {
                op: BinOp::Eq,
                lhs,
                rhs,
            } = eq
            {
                if let Expr::Ident(pvar) = &lhs.node {
                    if pub_set.contains(pvar.as_str()) {
                        let mut rhs_refs = BTreeSet::new();
                        collect_expr_refs(&rhs.node, &mut rhs_refs);
                        if !rhs_refs.contains(pvar) {
                            if let Some(val) = eval_fp_expr(&rhs.node, &combined, prime) {
                                if pub_env.get(pvar) != Some(&val) {
                                    pub_env.insert(pvar.clone(), val);
                                    changed = true;
                                }
                            }
                        }
                    }
                } else if let Expr::Ident(pvar) = &rhs.node {
                    if pub_set.contains(pvar.as_str()) {
                        let mut lhs_refs = BTreeSet::new();
                        collect_expr_refs(&lhs.node, &mut lhs_refs);
                        if !lhs_refs.contains(pvar) {
                            if let Some(val) = eval_fp_expr(&lhs.node, &combined, prime) {
                                if pub_env.get(pvar) != Some(&val) {
                                    pub_env.insert(pvar.clone(), val);
                                    changed = true;
                                }
                            }
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    if verify_dual_witnesses(equations, private_params, &pub_env, &w1, &w2, prime) {
        Some((pub_env, w1, w2))
    } else {
        None
    }
}

/// Solve linear equations for remaining private witnesses given fixed `pub_env` and fixed private assignments.
fn fill_other_private_witnesses(
    private_params: &[String],
    linear_forms: &[LinearForm],
    pub_env: &BTreeMap<String, BigInt>,
    fixed_priv: &BTreeMap<String, BigInt>,
    prime: &BigInt,
) -> BTreeMap<String, BigInt> {
    let mut out = fixed_priv.clone();
    let free_priv: Vec<String> = private_params
        .iter()
        .filter(|w| !fixed_priv.contains_key(w.as_str()))
        .cloned()
        .collect();
    if free_priv.is_empty() {
        return out;
    }

    let free_idx: BTreeMap<&str, usize> = free_priv
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();
    let mut rows: Vec<(Vec<(usize, BigInt)>, BigInt)> = Vec::new();
    for form in linear_forms {
        let mut row = Vec::new();
        let mut known_sum = form.constant.clone();
        for (v, c) in &form.coeffs {
            if let Some(&idx) = free_idx.get(v.as_str()) {
                row.push((idx, c.clone()));
            } else if let Some(val) = fixed_priv.get(v).or_else(|| pub_env.get(v)) {
                known_sum = fp_add(&known_sum, &fp_mul(c, val, prime), prime);
            }
        }
        if !row.is_empty() {
            rows.push((row, fp_neg(&known_sum, prime)));
        }
    }

    match solve_linear_fp_system(free_priv.len(), &rows, prime) {
        LinearFpResult::Unique { solution, .. } => {
            for (w, val) in free_priv.iter().zip(solution) {
                out.insert(w.clone(), val);
            }
        }
        LinearFpResult::UnderDetermined { particular, .. } => {
            for (w, val) in free_priv.iter().zip(particular) {
                out.insert(w.clone(), val);
            }
        }
        LinearFpResult::Inconsistent { .. } => {
            for w in &free_priv {
                out.insert(w.clone(), BigInt::zero());
            }
        }
    }

    out
}

fn analyze_circuit(
    target: &str,
    public_params: &[String],
    private_params: &[String],
    stmts: &[Spanned<Stmt>],
    prime: &BigInt,
    findings: &mut Vec<ZkFinding>,
    certificates: &mut Vec<ZkUniquenessCertificate>,
) {
    let priv_set: BTreeSet<&str> = private_params.iter().map(|s| s.as_str()).collect();
    let pub_set: BTreeSet<&str> = public_params.iter().map(|s| s.as_str()).collect();

    // 1. Track local variable dependencies & expression definitions through assignments.
    let mut local_deps: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut local_exprs: BTreeMap<String, Expr> = BTreeMap::new();
    let mut constraint_exprs: Vec<&Expr> = Vec::new();
    let mut arith_vars: BTreeSet<String> = BTreeSet::new();
    let mut range_checked_vars: BTreeSet<String> = BTreeSet::new();

    collect_circuit_info(
        stmts,
        &mut local_deps,
        &mut local_exprs,
        &mut constraint_exprs,
        &mut arith_vars,
        &mut range_checked_vars,
    );

    // Avoid shadowing parameters with local definitions
    for p in public_params.iter().chain(private_params.iter()) {
        local_exprs.remove(p);
    }

    let expanded_deps = expand_dependencies(&local_deps);

    // Split top-level conjunctions (`and`) into individual constraint expressions, inline locals,
    // and deduplicate.
    let mut raw_equations: Vec<&Expr> = Vec::new();
    for expr in &constraint_exprs {
        split_conjuncts(expr, &mut raw_equations);
    }

    let mut unique_eq_keys: BTreeSet<String> = BTreeSet::new();
    let mut equations: Vec<Expr> = Vec::new();
    let mut constrained_vars: BTreeSet<String> = BTreeSet::new();

    for raw_eq in &raw_equations {
        let unwrapped = unwrap_constraint_call(raw_eq);
        let inlined = substitute_expr_locals(unwrapped, &local_exprs, 16);
        let key = canonical_expr_key(&inlined);
        if unique_eq_keys.insert(key) {
            equations.push(inlined.clone());
        }
        let mut refs = BTreeSet::new();
        collect_expr_refs(raw_eq, &mut refs);
        collect_expr_refs(&inlined, &mut refs);
        for r in refs {
            constrained_vars.insert(r.clone());
            if let Some(deps) = expanded_deps.get(&r) {
                constrained_vars.extend(deps.iter().cloned());
            }
        }
    }

    // Expand arithmetic and range-checked sets through local dependencies too.
    let mut expanded_arith = arith_vars.clone();
    for v in &arith_vars {
        if let Some(deps) = expanded_deps.get(v) {
            expanded_arith.extend(deps.iter().cloned());
        }
    }
    let mut expanded_range_checked = range_checked_vars.clone();
    for v in &range_checked_vars {
        if let Some(deps) = expanded_deps.get(v) {
            expanded_range_checked.extend(deps.iter().cloned());
        }
    }

    let num_private = private_params.len();
    let num_constraints = equations.len();

    // Parse all linear equality constraints over F_p.
    let mut linear_forms: Vec<LinearForm> = Vec::new();
    let mut non_linear_eq_count = 0usize;
    for eq in &equations {
        if let Some(lf) = parse_linear_fp_equation(eq, prime) {
            linear_forms.push(lf);
        } else {
            non_linear_eq_count += 1;
        }
    }
    let all_constraints_linear = !equations.is_empty() && non_linear_eq_count == 0;

    // -----------------------------------------------------------------------
    // TIER 1: Exact Sparse Gauss-Jordan over F_p (`solve_linear_fp_system`)
    // -----------------------------------------------------------------------
    let mut is_inconsistent = false;
    let mut tier1_pub_env: Option<BTreeMap<String, BigInt>> = None;
    let mut tier1_priv_particular: Option<BTreeMap<String, BigInt>> = None;
    let mut tier1_linear_unique = false;
    let mut reported_underdetermined = false;
    let mut verified_dual_witness_cache: Option<(
        BTreeMap<String, BigInt>,
        BTreeMap<String, BigInt>,
        BTreeMap<String, BigInt>,
    )> = None;

    if !linear_forms.is_empty() {
        // Step 1a: Joint RREF over `[private_params..., public_params...]` to detect unconditional
        // inconsistency and synthesize a valid public test point `pub_env`.
        let joint_vars: Vec<String> = private_params
            .iter()
            .chain(public_params.iter())
            .cloned()
            .collect();
        let joint_idx: BTreeMap<&str, usize> = joint_vars
            .iter()
            .enumerate()
            .map(|(i, s)| (s.as_str(), i))
            .collect();

        let mut joint_rows: Vec<(Vec<(usize, BigInt)>, BigInt)> = Vec::new();
        let mut all_vars_known = true;
        for lf in &linear_forms {
            let mut row = Vec::new();
            for (v, c) in &lf.coeffs {
                if let Some(&idx) = joint_idx.get(v.as_str()) {
                    row.push((idx, c.clone()));
                } else {
                    all_vars_known = false;
                }
            }
            if all_vars_known {
                joint_rows.push((row, fp_neg(&lf.constant, prime)));
            }
        }

        if all_vars_known && !joint_rows.is_empty() {
            match solve_linear_fp_system(joint_vars.len(), &joint_rows, prime) {
                LinearFpResult::Inconsistent {
                    rank,
                    contradiction_rhs,
                } => {
                    is_inconsistent = true;
                    findings.push(ZkFinding {
                        code: "E_ZK_OVERCONSTRAINED_INCONSISTENT".to_string(),
                        severity: "error".to_string(),
                        target: target.to_string(),
                        witness_var: private_params.join(", "),
                        message: format!(
                            "Circuit `{target}` is over-constrained / inconsistent over F_{prime} \
                             (DoS completeness bug): sparse Gauss-Jordan RREF (rank = {rank}) derived \
                             contradiction 0 == {contradiction_rhs} (mod {prime}); no valid witness exists."
                        ),
                        counterexample: Some(format!(
                            "RREF over F_{prime} produced contradiction row [0 ... 0 | {contradiction_rhs}] \
                             (0 == {contradiction_rhs} mod {prime}); solution set is empty."
                        )),
                        repair_hint: "Remove or reconcile the contradictory equality constraints in `require:` so honest provers can satisfy the circuit."
                            .to_string(),
                    });
                }
                LinearFpResult::Unique { solution, .. } => {
                    let mut pub_env = BTreeMap::new();
                    for (offset, pvar) in public_params.iter().enumerate() {
                        pub_env.insert(pvar.clone(), solution[num_private + offset].clone());
                    }
                    tier1_pub_env = Some(pub_env);
                }
                LinearFpResult::UnderDetermined {
                    particular,
                    nullspace_basis,
                    ..
                } => {
                    // Start from particular solution and shift free public variables to 1 for a clean test point.
                    let mut joint_pt = particular;
                    for basis_vec in &nullspace_basis {
                        let is_free_pub = (num_private..joint_vars.len())
                            .any(|idx| basis_vec[idx] == BigInt::one());
                        if is_free_pub {
                            for (slot, delta) in joint_pt.iter_mut().zip(basis_vec.iter()) {
                                *slot = fp_add(slot, delta, prime);
                            }
                        }
                    }
                    let mut pub_env = BTreeMap::new();
                    for (offset, pvar) in public_params.iter().enumerate() {
                        pub_env.insert(pvar.clone(), joint_pt[num_private + offset].clone());
                    }
                    tier1_pub_env = Some(pub_env);
                }
            }
        }

        // Step 1b: Fix public inputs to `pub_env` and run exact private-only RREF over F_p.
        if !is_inconsistent && num_private > 0 {
            let pub_env = tier1_pub_env.clone().unwrap_or_else(|| {
                public_params
                    .iter()
                    .map(|p| (p.clone(), BigInt::one()))
                    .collect()
            });
            let priv_idx: BTreeMap<&str, usize> = private_params
                .iter()
                .enumerate()
                .map(|(i, s)| (s.as_str(), i))
                .collect();

            let mut priv_rows: Vec<(Vec<(usize, BigInt)>, BigInt)> = Vec::new();
            for lf in &linear_forms {
                let mut row = Vec::new();
                let mut known_const = lf.constant.clone();
                let mut ok = true;
                for (v, c) in &lf.coeffs {
                    if let Some(&idx) = priv_idx.get(v.as_str()) {
                        row.push((idx, c.clone()));
                    } else if let Some(pval) = pub_env.get(v) {
                        known_const = fp_add(&known_const, &fp_mul(c, pval, prime), prime);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    priv_rows.push((row, fp_neg(&known_const, prime)));
                }
            }

            match solve_linear_fp_system(num_private, &priv_rows, prime) {
                LinearFpResult::Inconsistent {
                    rank,
                    contradiction_rhs,
                } => {
                    is_inconsistent = true;
                    findings.push(ZkFinding {
                        code: "E_ZK_OVERCONSTRAINED_INCONSISTENT".to_string(),
                        severity: "error".to_string(),
                        target: target.to_string(),
                        witness_var: private_params.join(", "),
                        message: format!(
                            "Circuit `{target}` is over-constrained / inconsistent over F_{prime} \
                             (rank = {rank}, contradiction 0 == {contradiction_rhs} mod {prime})."
                        ),
                        counterexample: Some(format!(
                            "RREF over F_{prime} produced contradiction row [0 ... 0 | {contradiction_rhs}]."
                        )),
                        repair_hint: "Reconcile the conflicting linear constraints in `require:`."
                            .to_string(),
                    });
                }
                LinearFpResult::Unique { solution, .. } => {
                    let mut pmap = BTreeMap::new();
                    for (w, val) in private_params.iter().zip(solution) {
                        pmap.insert(w.clone(), val);
                    }
                    tier1_priv_particular = Some(pmap);
                    if all_constraints_linear {
                        tier1_linear_unique = true;
                    }
                }
                LinearFpResult::UnderDetermined {
                    rank,
                    dof,
                    particular,
                    nullspace_basis,
                } => {
                    let mut w1_map = BTreeMap::new();
                    for (w, val) in private_params.iter().zip(&particular) {
                        w1_map.insert(w.clone(), val.clone());
                    }
                    tier1_priv_particular = Some(w1_map.clone());

                    // Try each nullspace basis vector and concretely verify against ALL equations.
                    for basis_vec in &nullspace_basis {
                        let mut w2_map = BTreeMap::new();
                        for (i, w) in private_params.iter().enumerate() {
                            w2_map.insert(w.clone(), fp_add(&particular[i], &basis_vec[i], prime));
                        }
                        if verify_dual_witnesses(
                            &equations,
                            private_params,
                            &pub_env,
                            &w1_map,
                            &w2_map,
                            prime,
                        ) {
                            verified_dual_witness_cache =
                                Some((pub_env.clone(), w1_map.clone(), w2_map.clone()));
                            let pub_prefix = if pub_env.is_empty() {
                                String::new()
                            } else {
                                format!(" at public=({})", format_assignment(&pub_env, prime))
                            };
                            findings.push(ZkFinding {
                                code: "E_ZK_UNDERDETERMINED_SYSTEM".to_string(),
                                severity: "error".to_string(),
                                target: target.to_string(),
                                witness_var: private_params.join(", "),
                                message: format!(
                                    "Circuit `{target}` is rank-deficient over F_{prime}: \
                                     exact linear rank = {rank} < {num_private} private witness(es) \
                                     (dof = {dof} degree(s) of freedom), yielding verified witness malleability."
                                ),
                                counterexample: Some(format!(
                                    "Verified F_{prime} dual witnesses{pub_prefix} (rank = {rank} < {num_private}, dof = {dof}): \
                                     w1 = ({}) != w2 = ({}); both satisfy all {num_constraints} constraint(s) mod {prime}.",
                                    format_assignment(&w1_map, prime),
                                    format_assignment(&w2_map, prime),
                                )),
                                repair_hint: format!(
                                    "Add at least {dof} linearly independent constraint(s) in `require:` so the F_{prime} constraint matrix reaches full rank {num_private}."
                                ),
                            });
                            reported_underdetermined = true;
                            break;
                        }
                    }
                }
            }
        }
    }

    // -----------------------------------------------------------------------
    // Completely Unconstrained Private Witness Check (with Concrete Verification)
    // -----------------------------------------------------------------------
    if !is_inconsistent {
        for w in private_params {
            if !constrained_vars.contains(w) {
                let verified = synthesize_concrete_pub_and_witness(
                    public_params,
                    private_params,
                    &equations,
                    tier1_pub_env.as_ref(),
                    tier1_priv_particular.as_ref(),
                    w,
                    prime,
                );
                let ce = verified.as_ref().map(|(pub_env, w1, w2)| {
                    let pub_prefix = if pub_env.is_empty() {
                        String::new()
                    } else {
                        format!(" at public=({})", format_assignment(pub_env, prime))
                    };
                    format!(
                        "Verified F_{prime} dual witnesses{pub_prefix}: \
                         w1 = ({}) != w2 = ({}); both satisfy all {num_constraints} constraint(s) mod {prime}.",
                        format_assignment(w1, prime),
                        format_assignment(w2, prime),
                    )
                });
                if verified_dual_witness_cache.is_none() {
                    verified_dual_witness_cache = verified;
                }
                findings.push(ZkFinding {
                    code: "E_ZK_UNCONSTRAINED_WITNESS".to_string(),
                    severity: "error".to_string(),
                    target: target.to_string(),
                    witness_var: w.clone(),
                    message: format!(
                        "Private witness `{w}` in `{target}` never appears in any require/verify/assert constraint; \
                         an attacker can substitute arbitrary values for `{w}` without invalidating the proof."
                    ),
                    counterexample: ce,
                    repair_hint: format!(
                        "Bind private witness `{w}` in a deterministic `require:` equality or commitment check."
                    ),
                });
            }
        }
    }

    // -----------------------------------------------------------------------
    // TIER 2: AC4 Input-Dependent Rank Drops & Quadratic Multi-Root Detection
    // -----------------------------------------------------------------------
    let mut has_tier2_finding = false;

    if !is_inconsistent && !tier1_linear_unique {
        // Tier 2a: Input-triggered rank drop (`w * (pub - c) == 0`, `w * pub == 0`, etc.)
        let mut reported_rank_drops: BTreeSet<(String, String)> = BTreeSet::new();
        for eq in &equations {
            let Expr::Binary {
                op: BinOp::Eq,
                lhs,
                rhs,
            } = eq
            else {
                continue;
            };
            let prod_expr = if is_zero_literal(&rhs.node) {
                &lhs.node
            } else if is_zero_literal(&lhs.node) {
                &rhs.node
            } else {
                continue;
            };

            let mut factors = Vec::new();
            flatten_mul_factors(prod_expr, &mut factors);
            if factors.len() < 2 {
                continue;
            }

            let mut pub_linear_factors: Vec<LinearForm> = Vec::new();
            let mut priv_factor_vars: BTreeSet<String> = BTreeSet::new();

            for fac in &factors {
                let mut refs = BTreeSet::new();
                collect_expr_refs(fac, &mut refs);
                let has_priv = refs.iter().any(|r| priv_set.contains(r.as_str()));
                let has_pub = refs.iter().any(|r| pub_set.contains(r.as_str()));
                if has_priv {
                    for r in refs {
                        if priv_set.contains(r.as_str()) {
                            priv_factor_vars.insert(r);
                        }
                    }
                } else if has_pub {
                    if let Some(lf) = parse_linear_fp_expr(fac, prime) {
                        if !lf.is_constant()
                            && lf.coeffs.keys().all(|k| pub_set.contains(k.as_str()))
                        {
                            pub_linear_factors.push(lf);
                        }
                    }
                }
            }

            if pub_linear_factors.is_empty() || priv_factor_vars.is_empty() {
                continue;
            }

            for pf in &pub_linear_factors {
                let Some(trigger_pub) = solve_single_linear_form_zero(pf, prime) else {
                    continue;
                };
                let mut pub_env = tier1_pub_env.clone().unwrap_or_default();
                for p in public_params {
                    pub_env.entry(p.clone()).or_insert_with(BigInt::one);
                }
                for (k, v) in &trigger_pub {
                    pub_env.insert(k.clone(), v.clone());
                }
                let trigger_desc = format_assignment(&trigger_pub, prime);

                for w in &priv_factor_vars {
                    if !reported_rank_drops.insert((w.clone(), trigger_desc.clone())) {
                        continue;
                    }
                    let mut fixed1 = BTreeMap::new();
                    fixed1.insert(w.clone(), BigInt::zero());
                    let w1 = fill_other_private_witnesses(
                        private_params,
                        &linear_forms,
                        &pub_env,
                        &fixed1,
                        prime,
                    );

                    let mut fixed2 = BTreeMap::new();
                    fixed2.insert(w.clone(), BigInt::one());
                    let w2 = fill_other_private_witnesses(
                        private_params,
                        &linear_forms,
                        &pub_env,
                        &fixed2,
                        prime,
                    );

                    if verify_dual_witnesses(&equations, private_params, &pub_env, &w1, &w2, prime)
                    {
                        has_tier2_finding = true;
                        findings.push(ZkFinding {
                            code: "E_ZK_INPUT_RANK_DROP".to_string(),
                            severity: "error".to_string(),
                            target: target.to_string(),
                            witness_var: w.clone(),
                            message: format!(
                                "Input-triggered rank drop on private witness `{w}` in `{target}`: \
                                 setting public input ({trigger_desc}) zeros the multiplicative coefficient of `{w}` \
                                 (0 == 0 mod {prime}), leaving `{w}` completely unconstrained."
                            ),
                            counterexample: Some(format!(
                                "Verified F_{prime} input rank-drop dual witnesses at public=({}): \
                                 w1 = ({}) != w2 = ({}); both satisfy all {num_constraints} constraint(s) with 0 == 0 mod {prime}.",
                                format_assignment(&pub_env, prime),
                                format_assignment(&w1, prime),
                                format_assignment(&w2, prime),
                            )),
                            repair_hint: format!(
                                "Guard the degenerate input branch ({trigger_desc}) with a complete IsZero/inverse gadget \
                                 or add an auxiliary constraint pinning `{w}` when ({trigger_desc}) holds."
                            ),
                        });
                    }
                }
            }
        }

        // Tier 2b: Quadratic multi-root indeterminacy (`w * w == expr` or `w^2 == expr`)
        let mut reported_quad_vars: BTreeSet<String> = BTreeSet::new();
        for eq in &equations {
            let Some((w, rhs_expr)) = extract_quadratic_witness_eq(eq, &priv_set) else {
                continue;
            };
            if expanded_range_checked.contains(&w) || !reported_quad_vars.insert(w.clone()) {
                continue;
            }

            // Try to synthesize verified dual roots (w1, w2 = p - w1) with w1 != w2 (mod p).
            let candidate = synthesize_quadratic_dual_witness(
                &w,
                rhs_expr,
                public_params,
                private_params,
                &linear_forms,
                &equations,
                prime,
            );

            if let Some((pub_env, w1, w2, sq_val)) = candidate {
                has_tier2_finding = true;
                let w1_val = fp_norm(&w1[&w], prime);
                let w2_val = fp_norm(&w2[&w], prime);
                let pub_prefix = if pub_env.is_empty() {
                    String::new()
                } else {
                    format!(" at public=({})", format_assignment(&pub_env, prime))
                };
                findings.push(ZkFinding {
                    code: "E_ZK_QUADRATIC_MULTIROOT".to_string(),
                    severity: "error".to_string(),
                    target: target.to_string(),
                    witness_var: w.clone(),
                    message: format!(
                        "Quadratic multi-root indeterminacy on private witness `{w}` in `{target}`: \
                         `{w}^2 == rhs` admits both `{w} = {w1_val}` and `{w} = {w2_val}` (p - {w1_val}) mod {prime} \
                         with no sign/range check pinning a unique root."
                    ),
                    counterexample: Some(format!(
                        "Verified F_{prime} quadratic multi-root dual witnesses{pub_prefix}: \
                         w1 = ({}) != w2 = ({}) [p - {w1_val}]; both satisfy {w}^2 == {sq_val} (mod {prime}) \
                         and all {num_constraints} constraint(s).",
                        format_assignment(&w1, prime),
                        format_assignment(&w2, prime),
                    )),
                    repair_hint: format!(
                        "Pin a canonical sign/half-field root for `{w}` with a range check (e.g. `0 <= {w}` and `{w} <= (p - 1) / 2`) or canonical parity bit."
                    ),
                });
            }
        }
    }

    // -----------------------------------------------------------------------
    // TIER 3: Boolean / Bit-Decomposition Dual-Witness via `proofoven-solver`
    // -----------------------------------------------------------------------
    let mut tier3_lrat_unique = false;

    if !is_inconsistent {
        match verify_boolean_gadget_uniqueness(public_params, private_params, &equations, prime) {
            BooleanGadgetResult::DualWitnessFound {
                public_inputs,
                w1,
                w2,
            } => {
                if !reported_underdetermined {
                    let pub_prefix = if public_inputs.is_empty() {
                        String::new()
                    } else {
                        format!(" at public=({})", format_u64_assignment(&public_inputs))
                    };
                    findings.push(ZkFinding {
                        code: "E_ZK_UNDERDETERMINED_SYSTEM".to_string(),
                        severity: "error".to_string(),
                        target: target.to_string(),
                        witness_var: private_params.join(", "),
                        message: format!(
                            "Boolean/bit gadget `{target}` is under-constrained: `proofoven-solver` QF_BV \
                             synthesized distinct satisfying boolean witnesses w1 != w2 for identical public inputs."
                        ),
                        counterexample: Some(format!(
                            "Verified SAT/QF_BV boolean dual witnesses{pub_prefix}: \
                             w1 = ({}) != w2 = ({}); both satisfy all {num_constraints} constraint(s) mod {prime}.",
                            format_u64_assignment(&w1),
                            format_u64_assignment(&w2),
                        )),
                        repair_hint: "Add deterministic bit/boolean constraints so each public input maps to a unique witness assignment."
                            .to_string(),
                    });
                    reported_underdetermined = true;
                }
            }
            BooleanGadgetResult::UniqueLratCertified {
                lrat_steps,
                verified,
            } => {
                tier3_lrat_unique = verified;
                if verified {
                    certificates.push(ZkUniquenessCertificate {
                        target: target.to_string(),
                        prime: prime.to_string(),
                        lrat_steps,
                        lrat_verified: true,
                    });
                }
            }
            BooleanGadgetResult::NotApplicable => {}
        }
    }

    // -----------------------------------------------------------------------
    // Opaque / Nonlinear DOF Check (for circuits with opaque hashes like Poseidon2)
    // -----------------------------------------------------------------------
    let non_range_eq_count = equations
        .iter()
        .filter(|e| !is_pure_range_constraint(e))
        .count();
    if !is_inconsistent
        && !reported_underdetermined
        && !tier1_linear_unique
        && !tier3_lrat_unique
        && !has_tier2_finding
        && num_private > 0
        && non_range_eq_count < num_private
    {
        let dof = num_private - non_range_eq_count;
        let ce = verified_dual_witness_cache
            .as_ref()
            .map(|(pub_env, w1, w2)| {
                let pub_prefix = if pub_env.is_empty() {
                    String::new()
                } else {
                    format!(" at public=({})", format_assignment(pub_env, prime))
                };
                format!(
                    "Verified F_{prime} dual witnesses{pub_prefix} (dof = {dof}): \
                     w1 = ({}) != w2 = ({}); both satisfy all {num_constraints} constraint(s) mod {prime}.",
                    format_assignment(w1, prime),
                    format_assignment(w2, prime),
                )
            });
        findings.push(ZkFinding {
            code: "E_ZK_UNDERDETERMINED_SYSTEM".to_string(),
            severity: "error".to_string(),
            target: target.to_string(),
            witness_var: private_params.join(", "),
            message: format!(
                "Circuit `{target}` is under-determined: {non_range_eq_count} independent constraint equation(s) \
                 for {num_private} private witness variable(s) (dof = {dof} degree(s) of freedom), \
                 creating concrete witness malleability risk."
            ),
            counterexample: ce,
            repair_hint: format!(
                "Add at least {dof} independent constraint equation(s) in `require:` so all {num_private} private witnesses are uniquely determined."
            ),
        });
    }

    // -----------------------------------------------------------------------
    // Check 3: Missing range / non-negativity check on balance/amount witnesses (W_ZK_MISSING_RANGE_CHECK)
    // -----------------------------------------------------------------------
    let mut candidate_amount_vars: BTreeSet<String> = BTreeSet::new();
    for w in private_params {
        if is_amount_like(w) {
            candidate_amount_vars.insert(w.clone());
        }
    }
    // Also detect field accesses on private witnesses like `note.value` or `tx.amount`.
    for v in &expanded_arith {
        if let Some((base, field)) = v.split_once('.') {
            if priv_set.contains(base) && is_amount_like(field) {
                candidate_amount_vars.insert(v.clone());
            }
        }
    }

    let p_minus_1: BigInt = prime - BigInt::one();
    for v in candidate_amount_vars {
        let used_in_arith = expanded_arith.contains(&v);
        let has_range = expanded_range_checked.contains(&v);
        if used_in_arith && !has_range {
            findings.push(ZkFinding {
                code: "W_ZK_MISSING_RANGE_CHECK".to_string(),
                severity: "warning".to_string(),
                target: target.to_string(),
                witness_var: v.clone(),
                message: format!(
                    "Private balance/amount witness `{v}` in `{target}` is used in field arithmetic \
                     without a `<` / `<=` / `range_check` / `in_range` bound (field wrap-around / inflation risk)."
                ),
                counterexample: Some(format!(
                    "Field wrap-around witness over F_{prime}: `{v} = {p_minus_1}` (≡ -1 mod {prime}) \
                     is not rejected by any range/non-negativity bound and can inflate output balances."
                )),
                repair_hint: format!(
                    "Add a non-negativity and upper-bound range check such as `0 <= {v}` and `{v} < 2^64` (or `range_check({v}, 64)`)."
                ),
            });
        }
    }

    // -----------------------------------------------------------------------
    // Check 4: Missing public-input binding (W_ZK_UNBOUND_PUBLIC)
    // -----------------------------------------------------------------------
    for p in public_params {
        if !constrained_vars.contains(p) {
            let ce = if let Some((base_pub, base_w1, _)) = &verified_dual_witness_cache {
                let mut pub_a = base_pub.clone();
                let mut pub_b = base_pub.clone();
                pub_a.insert(p.clone(), BigInt::zero());
                pub_b.insert(p.clone(), BigInt::one());
                let mut env_a = pub_a.clone();
                let mut env_b = pub_b.clone();
                for (k, v) in base_w1 {
                    env_a.insert(k.clone(), v.clone());
                    env_b.insert(k.clone(), v.clone());
                }
                let ok_a = equations
                    .iter()
                    .all(|eq| eval_fp_constraint(eq, &env_a, prime) != Some(false));
                let ok_b = equations
                    .iter()
                    .all(|eq| eval_fp_constraint(eq, &env_b, prime) != Some(false));
                if ok_a && ok_b {
                    Some(format!(
                        "Verified unbound public input over F_{prime}: changing `{p}` from `0` to `1` \
                         with identical witness ({}) preserves all {num_constraints} constraint(s).",
                        format_assignment(base_w1, prime)
                    ))
                } else {
                    None
                }
            } else {
                None
            };
            findings.push(ZkFinding {
                code: "W_ZK_UNBOUND_PUBLIC".to_string(),
                severity: "warning".to_string(),
                target: target.to_string(),
                witness_var: p.clone(),
                message: format!(
                    "Public input `{p}` in `{target}` is not referenced in any `require`/`verify`/`assert` constraint; \
                     an attacker can alter `{p}` (e.g., front-run recipient/nullifier/root) without breaking proof verification."
                ),
                counterexample: ce,
                repair_hint: format!(
                    "Constrain public parameter `{p}` inside `require:` (e.g., bind `{p}` into a hash, commitment, or equality constraint)."
                ),
            });
        }
    }
}

fn synthesize_quadratic_dual_witness(
    w: &str,
    rhs_expr: &Expr,
    public_params: &[String],
    private_params: &[String],
    linear_forms: &[LinearForm],
    equations: &[Expr],
    prime: &BigInt,
) -> Option<(
    BTreeMap<String, BigInt>,
    BTreeMap<String, BigInt>,
    BTreeMap<String, BigInt>,
    BigInt,
)> {
    let pub_set: BTreeSet<&str> = public_params.iter().map(|s| s.as_str()).collect();
    let mut pub_env: BTreeMap<String, BigInt> = public_params
        .iter()
        .map(|p| (p.clone(), BigInt::one()))
        .collect();

    let mut w1_val = BigInt::from(2u32);
    let mut w2_val = fp_neg(&w1_val, prime);
    let mut sq_val = fp_mul(&w1_val, &w1_val, prime); // 4 mod p
    let mut extra_fixed_priv: BTreeMap<String, BigInt> = BTreeMap::new();

    if let Some(rhs_lf) = parse_linear_fp_expr(rhs_expr, prime) {
        if rhs_lf.is_constant() {
            // rhs is a constant `c`; compute exact sqrt mod p via Tonelli-Shanks
            let root = fp_sqrt(&rhs_lf.constant, prime)?;
            let neg_root = fp_neg(&root, prime);
            if root == neg_root {
                return None;
            }
            w1_val = root;
            w2_val = neg_root;
            sq_val = fp_norm(&rhs_lf.constant, prime);
        } else if rhs_lf.coeffs.keys().all(|k| pub_set.contains(k.as_str())) {
            // Solve `rhs_lf - 4 == 0 (mod p)` for public input(s)
            let shifted = rhs_lf.sub(&LinearForm::constant(sq_val.clone(), prime), prime);
            let solved_pub = solve_single_linear_form_zero(&shifted, prime)?;
            for (k, v) in solved_pub {
                pub_env.insert(k, v);
            }
        } else {
            // Solve `rhs_lf - 4 == 0 (mod p)` over other vars
            let shifted = rhs_lf.sub(&LinearForm::constant(sq_val.clone(), prime), prime);
            let solved = solve_single_linear_form_zero(&shifted, prime)?;
            for (k, v) in solved {
                if pub_set.contains(k.as_str()) {
                    pub_env.insert(k, v);
                } else if k != w {
                    extra_fixed_priv.insert(k, v);
                }
            }
        }
    } else {
        // General RHS expression: evaluate at default public/other-priv point and take sqrt mod p
        let mut trial_env = pub_env.clone();
        for p in private_params {
            if p != w {
                trial_env.insert(p.clone(), BigInt::one());
            }
        }
        let val = eval_fp_expr(rhs_expr, &trial_env, prime)?;
        let root = fp_sqrt(&val, prime)?;
        let neg_root = fp_neg(&root, prime);
        if root == neg_root {
            return None;
        }
        w1_val = root;
        w2_val = neg_root;
        sq_val = val;
    }

    if w1_val == w2_val || fp_mul(&w1_val, &w1_val, prime) != fp_mul(&w2_val, &w2_val, prime) {
        return None;
    }

    let mut fixed1 = extra_fixed_priv.clone();
    fixed1.insert(w.to_string(), w1_val);
    let w1 = fill_other_private_witnesses(private_params, linear_forms, &pub_env, &fixed1, prime);

    let mut fixed2 = extra_fixed_priv;
    fixed2.insert(w.to_string(), w2_val);
    let w2 = fill_other_private_witnesses(private_params, linear_forms, &pub_env, &fixed2, prime);

    if verify_dual_witnesses(equations, private_params, &pub_env, &w1, &w2, prime) {
        Some((pub_env, w1, w2, sq_val))
    } else {
        None
    }
}

fn unwrap_constraint_call(expr: &Expr) -> &Expr {
    if let Expr::Call { callee, args, .. } = expr {
        let cname = callee_name(&callee.node).to_ascii_lowercase();
        if matches!(cname.as_str(), "assert" | "require" | "verify") {
            if let Some(first) = args.first() {
                return &first.value.node;
            }
        }
    }
    expr
}

fn is_pure_range_constraint(expr: &Expr) -> bool {
    match expr {
        Expr::Binary { op, .. } => {
            matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::In)
        }
        Expr::Call { callee, .. } => {
            let cname = callee_name(&callee.node).to_ascii_lowercase();
            cname.contains("range")
                || cname.contains("nonneg")
                || cname.contains("non_neg")
                || cname.contains("check_bound")
        }
        _ => false,
    }
}

fn collect_circuit_info<'a>(
    stmts: &'a [Spanned<Stmt>],
    local_deps: &mut BTreeMap<String, BTreeSet<String>>,
    local_exprs: &mut BTreeMap<String, Expr>,
    constraint_exprs: &mut Vec<&'a Expr>,
    arith_vars: &mut BTreeSet<String>,
    range_checked_vars: &mut BTreeSet<String>,
) {
    for stmt in stmts {
        match &stmt.node {
            Stmt::Assign { pattern, value, .. } => {
                let mut rhs_refs = BTreeSet::new();
                collect_expr_refs(&value.node, &mut rhs_refs);
                collect_arith_and_range(&value.node, arith_vars, range_checked_vars);
                if let Pattern::Ident(name) = pattern {
                    local_exprs.insert(name.clone(), value.node.clone());
                }
                let mut lhs_names = Vec::new();
                collect_pattern_names(pattern, &mut lhs_names);
                for name in lhs_names {
                    local_deps
                        .entry(name)
                        .or_default()
                        .extend(rhs_refs.iter().cloned());
                }
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                constraint_exprs.push(&cond.node);
                collect_arith_and_range(&cond.node, arith_vars, range_checked_vars);
            }
            Stmt::Expr(e) => {
                if is_constraint_expr(&e.node) {
                    constraint_exprs.push(&e.node);
                }
                collect_arith_and_range(&e.node, arith_vars, range_checked_vars);
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_arith_and_range(&cond.node, arith_vars, range_checked_vars);
                collect_circuit_info(
                    then_branch,
                    local_deps,
                    local_exprs,
                    constraint_exprs,
                    arith_vars,
                    range_checked_vars,
                );
                if let Some(eb) = else_branch {
                    collect_circuit_info(
                        eb,
                        local_deps,
                        local_exprs,
                        constraint_exprs,
                        arith_vars,
                        range_checked_vars,
                    );
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                collect_circuit_info(
                    body,
                    local_deps,
                    local_exprs,
                    constraint_exprs,
                    arith_vars,
                    range_checked_vars,
                );
            }
            Stmt::Match { arms, .. } => {
                for (_, arm_body) in arms {
                    collect_circuit_info(
                        arm_body,
                        local_deps,
                        local_exprs,
                        constraint_exprs,
                        arith_vars,
                        range_checked_vars,
                    );
                }
            }
            _ => {}
        }
    }
}

fn is_constraint_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Binary { op, .. } => matches!(
            op,
            BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::In
                | BinOp::And
                | BinOp::Or
                | BinOp::Implies
                | BinOp::Iff
        ),
        Expr::Call { .. } => true,
        Expr::Unary {
            op: UnaryOp::Not, ..
        } => true,
        _ => false,
    }
}

fn split_conjuncts<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Binary {
        op: BinOp::And,
        lhs,
        rhs,
    } = expr
    {
        split_conjuncts(&lhs.node, out);
        split_conjuncts(&rhs.node, out);
    } else {
        out.push(expr);
    }
}

fn collect_arith_and_range(
    expr: &Expr,
    arith_vars: &mut BTreeSet<String>,
    range_checked_vars: &mut BTreeSet<String>,
) {
    match expr {
        Expr::Binary { op, lhs, rhs } => {
            if matches!(
                op,
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod
            ) {
                collect_expr_refs(&lhs.node, arith_vars);
                collect_expr_refs(&rhs.node, arith_vars);
            }
            if matches!(
                op,
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::In
            ) {
                collect_expr_refs(&lhs.node, range_checked_vars);
                collect_expr_refs(&rhs.node, range_checked_vars);
            }
            collect_arith_and_range(&lhs.node, arith_vars, range_checked_vars);
            collect_arith_and_range(&rhs.node, arith_vars, range_checked_vars);
        }
        Expr::Unary { expr: inner, .. } => {
            collect_arith_and_range(&inner.node, arith_vars, range_checked_vars);
        }
        Expr::Call { callee, args, .. } => {
            let cname = callee_name(&callee.node).to_ascii_lowercase();
            let is_range_fn = cname.contains("range")
                || cname.contains("in_range")
                || cname.contains("nonneg")
                || cname.contains("non_neg")
                || cname.contains("bit_decomp")
                || cname.contains("to_bits")
                || cname.contains("check_bound");
            for arg in args {
                if is_range_fn {
                    collect_expr_refs(&arg.value.node, range_checked_vars);
                }
                collect_arith_and_range(&arg.value.node, arith_vars, range_checked_vars);
            }
        }
        Expr::Tuple(es) | Expr::List(es) | Expr::Set(es) => {
            for e in es {
                collect_arith_and_range(&e.node, arith_vars, range_checked_vars);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_arith_and_range(&cond.node, arith_vars, range_checked_vars);
            collect_arith_and_range(&then_expr.node, arith_vars, range_checked_vars);
            collect_arith_and_range(&else_expr.node, arith_vars, range_checked_vars);
        }
        _ => {}
    }
}

fn is_amount_like(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    if matches!(
        lower.as_str(),
        "amount" | "value" | "balance" | "fee" | "delta"
    ) {
        return true;
    }
    lower.split(['_', '.']).any(|tok| {
        matches!(
            tok,
            "amount" | "value" | "balance" | "fee" | "delta"
        )
    })
}

fn expand_dependencies(
    direct: &BTreeMap<String, BTreeSet<String>>,
) -> BTreeMap<String, BTreeSet<String>> {
    let mut expanded = direct.clone();
    for _ in 0..8 {
        let mut changed = false;
        let keys: Vec<String> = expanded.keys().cloned().collect();
        for k in keys {
            let current = expanded.get(&k).cloned().unwrap_or_default();
            let mut next = current.clone();
            for dep in &current {
                if let Some(sub) = expanded.get(dep) {
                    next.extend(sub.iter().cloned());
                }
            }
            if next.len() != current.len() {
                expanded.insert(k, next);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    expanded
}

// ---------------------------------------------------------------------------
// Concurrent ROS Detector (Wagner / Benhamouda et al. parallel-session attack)
// ---------------------------------------------------------------------------

/// Detector for concurrent ROS attacks on interactive 3-move linear identification
/// and blind-signature protocols (e.g., Schnorr / Okamoto-Schnorr).
#[derive(Debug, Default, Clone)]
pub struct ConcurrentRosDetector;

impl ConcurrentRosDetector {
    pub fn new() -> Self {
        Self
    }

    /// Analyze all `TopDecl::Protocol` declarations in `source` and `ir` for concurrent ROS risk.
    pub fn analyze(&self, source: &SourceFile, ir: &TypedIr) -> Vec<RosFinding> {
        let mut findings = Vec::new();
        let items = if source.items.is_empty() {
            &ir.ast.items
        } else {
            &source.items
        };
        let decls = collect_top_decls(items);

        for decl in decls {
            if let TopDecl::Protocol {
                attrs,
                name,
                params,
                requires,
                threat,
                body,
                ..
            } = &decl.node
            {
                if let Some(finding) =
                    analyze_protocol_for_ros(name, attrs, params, requires, threat.as_deref(), body)
                {
                    findings.push(finding);
                }
            }
        }

        findings
    }
}

fn analyze_protocol_for_ros(
    name: &str,
    attrs: &[Attr],
    params: &[Param],
    requires: &[Spanned<Expr>],
    threat: Option<&str>,
    body: &[Spanned<ProtoStmt>],
) -> Option<RosFinding> {
    let mut all_stmts = Vec::new();
    let mut send_arrows = Vec::new();
    let mut state_entries = Vec::new();
    let mut parties = BTreeSet::new();

    collect_proto_details(
        body,
        &mut all_stmts,
        &mut send_arrows,
        &mut state_entries,
        &mut parties,
    );

    // Step 1: Identify Schnorr-like 3-move linear structure:
    //   - Nonce sampling: `r <-$ Z_q`
    //   - Commitment: `A = g^r` (or `r * G`)
    //   - Linear response: `z = r + c * sk` (or `r - c * sk`, `c * sk + r`)
    let mut sampled_nonces: BTreeSet<String> = BTreeSet::new();
    let mut committed_nonces: BTreeSet<String> = BTreeSet::new();
    let mut has_linear_response = false;
    let mut has_session_domain_binding = false;
    let mut has_interactive_exchange = !send_arrows.is_empty();

    // Check attributes for explicit MuSig2 / session-bound / domain-bound annotations.
    if attrs.iter().any(|a| {
        matches!(
            a.name.to_ascii_lowercase().as_str(),
            "musig2" | "domain_bound" | "session_bound" | "fiat_shamir"
        )
    }) {
        has_session_domain_binding = true;
    }

    for stmt in &all_stmts {
        match &stmt.node {
            Stmt::Sample { pattern, .. } => {
                let mut names = Vec::new();
                collect_pattern_names(pattern, &mut names);
                for n in names {
                    sampled_nonces.insert(n);
                }
            }
            Stmt::Send { .. } | Stmt::Recv { .. } => {
                has_interactive_exchange = true;
            }
            _ => {}
        }
    }

    for stmt in &all_stmts {
        if let Stmt::Assign { value, .. } = &stmt.node {
            // Check for commitment `g^r` or `r * G`
            if let Some(nonce) = extract_commitment_nonce(&value.node, &sampled_nonces) {
                committed_nonces.insert(nonce);
            }
            // Check for linear response `r + c * sk` or `c * sk + r` or `r - c * sk`
            if is_linear_schnorr_response(&value.node, &sampled_nonces, &committed_nonces) {
                has_linear_response = true;
            }
            // Check for per-session domain-separated hash / Fiat-Shamir / MuSig2 transcript binding
            if expr_has_session_domain_binding(&value.node) {
                has_session_domain_binding = true;
            }
        }
        if let Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } = &stmt.node {
            if expr_has_session_domain_binding(&cond.node) {
                has_session_domain_binding = true;
            }
        }
    }

    for (_, _, msg) in &send_arrows {
        if expr_has_session_domain_binding(&msg.node) {
            has_session_domain_binding = true;
        }
    }

    let is_three_move_linear =
        !committed_nonces.is_empty() && has_linear_response && has_interactive_exchange;
    if !is_three_move_linear {
        return None;
    }

    // Step 2: If protected by per-session domain-separated hash / transcript binding, clean.
    if has_session_domain_binding {
        return None;
    }

    // Step 3: Determine concurrency posture.
    let mut explicit_max_concurrency: Option<i128> = None;
    let mut explicit_concurrent_flag = false;
    let mut explicit_single_session = false;

    for attr in attrs {
        let aname = attr.name.to_ascii_lowercase();
        match aname.as_str() {
            "max_concurrency" | "concurrency" | "parallel_sessions" => {
                if let Some(arg) = attr.args.first() {
                    if let Expr::Int(v) = arg.value.node {
                        explicit_max_concurrency = Some(v);
                    }
                } else {
                    explicit_concurrent_flag = true;
                }
            }
            "concurrent" | "ros_exposed" => {
                explicit_concurrent_flag = true;
            }
            "sequential" | "single_session" => {
                explicit_single_session = true;
            }
            _ => {}
        }
    }

    for p in params {
        if p.name.eq_ignore_ascii_case("max_concurrency") {
            if let Some(def) = &p.default {
                if let Expr::Int(v) = def.node {
                    explicit_max_concurrency = Some(v);
                }
            }
        }
    }

    for (k, v) in &state_entries {
        if k.eq_ignore_ascii_case("max_concurrency") {
            if let Expr::Int(n) = v.node {
                explicit_max_concurrency = Some(n);
            }
        }
    }

    for req in requires {
        if let Some(n) = extract_max_concurrency_from_expr(&req.node) {
            explicit_max_concurrency = Some(n);
        }
    }

    let threat_lower = threat.unwrap_or("").to_ascii_lowercase();
    let threat_mentions_ros_or_concurrent = threat_lower.contains("concurrent")
        || threat_lower.contains("ros")
        || threat_lower.contains("parallel")
        || threat_lower.contains("multi_session")
        || threat_lower.contains("multi-session");
    let threat_mentions_sequential = (threat_lower.contains("sequential")
        || threat_lower.contains("single_session")
        || threat_lower.contains("single-session"))
        && !threat_mentions_ros_or_concurrent;

    if explicit_single_session || threat_mentions_sequential || explicit_max_concurrency == Some(1) {
        return None;
    }

    let concurrency_evidence = if let Some(mc) = explicit_max_concurrency {
        if mc > 1 {
            format!("max_concurrency = {mc} (> 1)")
        } else {
            return None;
        }
    } else if explicit_concurrent_flag {
        "concurrent sessions enabled via protocol attribute".to_string()
    } else if threat_mentions_ros_or_concurrent {
        format!(
            "threat model `{}` permits concurrent/ROS sessions",
            threat.unwrap_or("")
        )
    } else if parties.len() >= 2 || send_arrows.len() >= 2 {
        "interactive 3-move linear protocol without single-session guard or per-session transcript binding".to_string()
    } else {
        return None;
    };

    Some(RosFinding {
        code: "E_PROTO_CONCURRENT_ROS".to_string(),
        severity: "error".to_string(),
        target: name.to_string(),
        message: format!(
            "Protocol `{name}` is vulnerable to the Wagner / Benhamouda et al. concurrent ROS \
             (Random inhomogeneities in a Overdetermined Solvable system of linear equations) attack: \
             an adversary opening ell >= log2(q) parallel sessions against a 3-move linear Schnorr-like \
             response (`z = r + c * sk`) can forge a valid signature/transcript in polynomial time ({concurrency_evidence})."
        ),
        concurrency_evidence,
        repair_hint: "Bind each session with a per-session domain-separated hash / Fiat-Shamir transcript \
             (`c = H(\"domain\", sid, pk, A, msg)`), enforce deterministic nonce derivation, or adopt \
             two-round MuSig2-style nonlinear commitment binding (`R = R1 * R2^b`, `b = H(sid, R1, R2, msg)`)."
            .to_string(),
    })
}

fn extract_commitment_nonce(expr: &Expr, sampled_nonces: &BTreeSet<String>) -> Option<String> {
    match expr {
        Expr::Binary {
            op: BinOp::Pow,
            rhs,
            ..
        } => {
            if let Expr::Ident(r) = &rhs.node {
                if sampled_nonces.contains(r) || is_nonce_like(r) {
                    return Some(r.clone());
                }
            }
            None
        }
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => {
            if let Expr::Ident(r) = &lhs.node {
                if sampled_nonces.contains(r) {
                    return Some(r.clone());
                }
            }
            if let Expr::Ident(r) = &rhs.node {
                if sampled_nonces.contains(r) {
                    return Some(r.clone());
                }
            }
            None
        }
        _ => None,
    }
}

fn is_linear_schnorr_response(
    expr: &Expr,
    sampled_nonces: &BTreeSet<String>,
    committed_nonces: &BTreeSet<String>,
) -> bool {
    let Expr::Binary { op, lhs, rhs } = expr else {
        return false;
    };
    if !matches!(op, BinOp::Add | BinOp::Sub) {
        return false;
    }
    let has_nonce_and_mul = |a: &Expr, b: &Expr| -> bool {
        let a_is_nonce = matches!(a, Expr::Ident(n) if sampled_nonces.contains(n) || committed_nonces.contains(n) || is_nonce_like(n));
        let b_is_mul = matches!(b, Expr::Binary { op: BinOp::Mul, .. });
        a_is_nonce && b_is_mul
    };
    has_nonce_and_mul(&lhs.node, &rhs.node) || has_nonce_and_mul(&rhs.node, &lhs.node)
}

fn is_nonce_like(name: &str) -> bool {
    let l = name.to_ascii_lowercase();
    matches!(l.as_str(), "r" | "k" | "nonce" | "rand")
        || l.starts_with("r_")
        || l.starts_with("k_")
        || l.contains("nonce")
}

fn expr_has_session_domain_binding(expr: &Expr) -> bool {
    match expr {
        Expr::Call { callee, args, .. } => {
            let cname = callee_name(&callee.node).to_ascii_lowercase();
            let is_hash = cname == "h"
                || cname.contains("hash")
                || cname.contains("sha")
                || cname.contains("blake")
                || cname.contains("poseidon")
                || cname.contains("ro")
                || cname.contains("transcript")
                || cname.contains("musig");
            if is_hash {
                let mut arg_refs = BTreeSet::new();
                let mut has_domain_str = false;
                for arg in args {
                    if matches!(arg.value.node, Expr::Str(_)) {
                        has_domain_str = true;
                    }
                    collect_expr_refs(&arg.value.node, &mut arg_refs);
                }
                let has_session_var = arg_refs.iter().any(|v| {
                    let l = v.to_ascii_lowercase();
                    l == "sid"
                        || l.contains("session")
                        || l.contains("domain")
                        || l.contains("transcript")
                        || l == "ctx"
                        || l == "tag"
                        || l == "nonce_set"
                });
                if has_session_var || (has_domain_str && args.len() >= 3) {
                    return true;
                }
            }
            args.iter()
                .any(|a| expr_has_session_domain_binding(&a.value.node))
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_has_session_domain_binding(&lhs.node)
                || expr_has_session_domain_binding(&rhs.node)
        }
        Expr::Unary { expr: inner, .. } => expr_has_session_domain_binding(&inner.node),
        Expr::Tuple(es) | Expr::List(es) | Expr::Set(es) => {
            es.iter().any(|e| expr_has_session_domain_binding(&e.node))
        }
        _ => false,
    }
}

fn extract_max_concurrency_from_expr(expr: &Expr) -> Option<i128> {
    if let Expr::Binary { op, lhs, rhs } = expr {
        if matches!(op, BinOp::Eq | BinOp::Le | BinOp::Lt | BinOp::Ge | BinOp::Gt) {
            if let (Expr::Ident(id), Expr::Int(n)) = (&lhs.node, &rhs.node) {
                if id.eq_ignore_ascii_case("max_concurrency") {
                    return Some(*n);
                }
            }
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Shared AST traversal utilities
// ---------------------------------------------------------------------------

pub(crate) fn collect_top_decls(decls: &[Spanned<TopDecl>]) -> Vec<&Spanned<TopDecl>> {
    let mut out = Vec::new();
    for d in decls {
        out.push(d);
        match &d.node {
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                out.extend(collect_top_decls(body));
            }
            TopDecl::Assumption { games, .. } => {
                out.extend(collect_top_decls(games));
            }
            _ => {}
        }
    }
    out
}

fn collect_proto_stmts_as_stmts(body: &[Spanned<ProtoStmt>], out: &mut Vec<Spanned<Stmt>>) {
    for ps in body {
        match &ps.node {
            ProtoStmt::Stmt(s) => out.push(Spanned::new(s.clone(), ps.span)),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                out.extend(body.iter().cloned());
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                collect_proto_stmts_as_stmts(body, out);
            }
            ProtoStmt::State(_) | ProtoStmt::SendArrow { .. } => {}
        }
    }
}

fn collect_proto_details<'a>(
    body: &'a [Spanned<ProtoStmt>],
    stmts: &mut Vec<Spanned<Stmt>>,
    send_arrows: &mut Vec<(&'a str, &'a str, &'a Spanned<Expr>)>,
    state_entries: &mut Vec<(&'a str, &'a Spanned<Expr>)>,
    parties: &mut BTreeSet<&'a str>,
) {
    for ps in body {
        match &ps.node {
            ProtoStmt::State(entries) => {
                for (k, v) in entries {
                    state_entries.push((k.as_str(), v));
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                collect_proto_details(body, stmts, send_arrows, state_entries, parties);
            }
            ProtoStmt::PartyBlock { party, body } => {
                parties.insert(party.as_str());
                stmts.extend(body.iter().cloned());
            }
            ProtoStmt::SendArrow { from, to, msg } => {
                parties.insert(from.as_str());
                parties.insert(to.as_str());
                send_arrows.push((from.as_str(), to.as_str(), msg));
            }
            ProtoStmt::OnHandler { body, .. } => {
                stmts.extend(body.iter().cloned());
            }
            ProtoStmt::Stmt(s) => {
                stmts.push(Spanned::new(s.clone(), ps.span));
            }
        }
    }
}

pub(crate) fn collect_pattern_names(pat: &Pattern, out: &mut Vec<String>) {
    match pat {
        Pattern::Ident(s) => out.push(s.clone()),
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                collect_pattern_names(p, out);
            }
        }
        Pattern::Index { base, .. } | Pattern::Field { base, .. } => out.push(base.clone()),
        Pattern::Wildcard | Pattern::Literal(_) => {}
    }
}

pub(crate) fn collect_expr_refs(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Field { base, field } => {
            if let Expr::Ident(b) = &base.node {
                out.insert(b.clone());
                out.insert(format!("{b}.{field}"));
            } else {
                collect_expr_refs(&base.node, out);
            }
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner) => {
            collect_expr_refs(&inner.node, out);
        }
        Expr::Binary { lhs, rhs, .. } | Expr::Range { start: lhs, end: rhs, .. } => {
            collect_expr_refs(&lhs.node, out);
            collect_expr_refs(&rhs.node, out);
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            collect_expr_refs(&callee.node, out);
            for (_, u) in using {
                collect_expr_refs(&u.node, out);
            }
            for a in args {
                collect_expr_refs(&a.value.node, out);
            }
        }
        Expr::Index { base, index } => {
            collect_expr_refs(&base.node, out);
            collect_expr_refs(&index.node, out);
        }
        Expr::Slice { base, start, end } => {
            collect_expr_refs(&base.node, out);
            if let Some(s) = start {
                collect_expr_refs(&s.node, out);
            }
            if let Some(e) = end {
                collect_expr_refs(&e.node, out);
            }
        }
        Expr::Tuple(es) | Expr::List(es) | Expr::Set(es) => {
            for e in es {
                collect_expr_refs(&e.node, out);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                collect_expr_refs(&k.node, out);
                collect_expr_refs(&v.node, out);
            }
        }
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => {
            collect_expr_refs(&elem.node, out);
            collect_expr_refs(&iter.node, out);
            if let Some(f) = filter {
                collect_expr_refs(&f.node, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_expr_refs(&cond.node, out);
            collect_expr_refs(&then_expr.node, out);
            collect_expr_refs(&else_expr.node, out);
        }
        Expr::Realizes { proto, func } => {
            collect_expr_refs(&proto.node, out);
            collect_expr_refs(&func.node, out);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            collect_expr_refs(&construction.node, out);
            collect_expr_refs(&ideal.node, out);
            if let Some(sim) = simulator {
                collect_expr_refs(&sim.node, out);
            }
        }
        Expr::Lambda { body, .. } => match body {
            LambdaBody::Expr(e) => collect_expr_refs(&e.node, out),
            LambdaBody::Block(_) => {}
        },
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_) => {}
    }
}

pub(crate) fn callee_name(expr: &Expr) -> String {
    match expr {
        Expr::Ident(s) => s.clone(),
        Expr::Field { base, field } => format!("{}.{}", callee_name(&base.node), field),
        _ => String::new(),
    }
}

fn canonical_expr_key(expr: &Expr) -> String {
    match expr {
        Expr::Int(v) => format!("I({v})"),
        Expr::BigInt(s) => format!("BI({s})"),
        Expr::Float(f) => format!("F({f})"),
        Expr::Bool(b) => format!("B({b})"),
        Expr::Str(s) => format!("S({s})"),
        Expr::Bits { raw, .. } => format!("Bits({raw})"),
        Expr::HexBytes(b) => format!("Hex({b:?})"),
        Expr::Ident(s) => format!("Id({s})"),
        Expr::Unary { op, expr } => format!("U({op:?},{})", canonical_expr_key(&expr.node)),
        Expr::Binary { op, lhs, rhs } => format!(
            "Bin({op:?},{},{})",
            canonical_expr_key(&lhs.node),
            canonical_expr_key(&rhs.node)
        ),
        Expr::Call { callee, args, .. } => {
            let a: Vec<String> = args
                .iter()
                .map(|x| canonical_expr_key(&x.value.node))
                .collect();
            format!("Call({},{})", canonical_expr_key(&callee.node), a.join(","))
        }
        Expr::Field { base, field } => format!("Fld({},{field})", canonical_expr_key(&base.node)),
        Expr::Index { base, index } => format!(
            "Idx({},{})",
            canonical_expr_key(&base.node),
            canonical_expr_key(&index.node)
        ),
        Expr::Tuple(es) => {
            let parts: Vec<String> = es.iter().map(|e| canonical_expr_key(&e.node)).collect();
            format!("Tup({})", parts.join(","))
        }
        Expr::List(es) => {
            let parts: Vec<String> = es.iter().map(|e| canonical_expr_key(&e.node)).collect();
            format!("Lst({})", parts.join(","))
        }
        Expr::Set(es) => {
            let parts: Vec<String> = es.iter().map(|e| canonical_expr_key(&e.node)).collect();
            format!("Set({})", parts.join(","))
        }
        other => format!("{other:?}"),
    }
}
