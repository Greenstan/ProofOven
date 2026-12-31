//! Independent pure-Rust mirror of `lean/ProofOven/Kernel/CryptoExpr.lean`:
//! deep-embedded `CryptoExpr` AST, resource-limit validator, capture-avoiding
//! substitution `subst_expr`, verified pattern matcher `match_pat`, exact 152-rule
//! canonical table, subexpression path navigation `apply_rule_at`, and trace replayer.

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::OnceLock;

/// Symbolic or numeric constants in `CryptoExpr`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", content = "value", rename_all = "snake_case", deny_unknown_fields)]
pub enum CryptoConst {
    Zero,
    One,
    Id,
    Bot,
    AllOnes,
    Nat(u64),
    Sym(String),
}

/// Unary cryptographic, algebraic, MBA, oracle, frame, and game operators.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum CryptoUnOp {
    Neg,
    BvNeg,
    BvNot,
    GrpInv,
    Ntt,
    Intt,
    RoHash,
    SpongePad,
    MdChop,
    BlindHandle,
    ProjFst,
    ProjSnd,
}

/// Binary cryptographic, algebraic, MBA, oracle, frame, and game operators.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum CryptoBinOp {
    // Bitwise / MBA
    Xor,
    BvAnd,
    BvOr,
    BvAdd,
    BvSub,
    BvShl,
    BvShr,
    Rotl,
    Rotr,
    // Modular arithmetic
    ModAdd,
    ModSub,
    ModMul,
    // Group / Pairing / Homomorphic / Crypto
    Gmul,
    Gexp,
    Pairing,
    CtMul,
    Dec,
    TdpEval,
    TdpInv,
    PedersenCom,
    GlInnerProd,
    // Oracle / Frame / Package / Paradigm ops
    RoQuery,
    RoDomainSplit,
    PkgSeq,
    PkgPar,
    FrameSep,
    PresampleCommit,
    PresampleReprogram,
    RejectUnroll,
    HcoeffSplit,
    IndiffSim,
    AgmLinRep,
    AgmPairCheck,
    KzgOpen,
}

/// Deep-embedded cryptographic expression AST mirroring `ProofOven.Kernel.CryptoExpr`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "node", content = "data", rename_all = "snake_case", deny_unknown_fields)]
pub enum CryptoExpr {
    Var(String),
    Const(CryptoConst),
    UnOp(CryptoUnOp, Box<CryptoExpr>),
    BinOp(CryptoBinOp, Box<CryptoExpr>, Box<CryptoExpr>),
    LetBind(String, Box<CryptoExpr>, Box<CryptoExpr>),
    Sample(String, String, Box<CryptoExpr>),
    App(String, Vec<CryptoExpr>),
}

/// Typed subexpression path addressing a node inside a `CryptoExpr`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "step", content = "next", rename_all = "snake_case", deny_unknown_fields)]
pub enum ExprPath {
    Here,
    UnArg(Box<ExprPath>),
    BinL(Box<ExprPath>),
    BinR(Box<ExprPath>),
    LetVal(Box<ExprPath>),
    LetBody(Box<ExprPath>),
    SampleDist(Box<ExprPath>),
    SampleBody(Box<ExprPath>),
    AppArg(usize, Box<ExprPath>),
}

impl ExprPath {
    pub fn un_arg(next: ExprPath) -> Self {
        ExprPath::UnArg(Box::new(next))
    }
    pub fn bin_l(next: ExprPath) -> Self {
        ExprPath::BinL(Box::new(next))
    }
    pub fn bin_r(next: ExprPath) -> Self {
        ExprPath::BinR(Box::new(next))
    }
    pub fn let_val(next: ExprPath) -> Self {
        ExprPath::LetVal(Box::new(next))
    }
    pub fn let_body(next: ExprPath) -> Self {
        ExprPath::LetBody(Box::new(next))
    }
    pub fn sample_dist(next: ExprPath) -> Self {
        ExprPath::SampleDist(Box::new(next))
    }
    pub fn sample_body(next: ExprPath) -> Self {
        ExprPath::SampleBody(Box::new(next))
    }
    pub fn app_arg(idx: usize, next: ExprPath) -> Self {
        ExprPath::AppArg(idx, Box::new(next))
    }

    /// Depth of this path (number of traversal steps).
    pub fn depth(&self) -> usize {
        let mut cur = self;
        let mut d = 0usize;
        loop {
            match cur {
                ExprPath::Here => return d,
                ExprPath::UnArg(n)
                | ExprPath::BinL(n)
                | ExprPath::BinR(n)
                | ExprPath::LetVal(n)
                | ExprPath::LetBody(n)
                | ExprPath::SampleDist(n)
                | ExprPath::SampleBody(n)
                | ExprPath::AppArg(_, n) => {
                    d += 1;
                    cur = n;
                }
            }
        }
    }

    /// Convert Lean-style numeric index path (`List Nat`) into a typed `ExprPath` guided by `expr`.
    pub fn from_indices(indices: &[usize], expr: &CryptoExpr) -> Option<Self> {
        let Some((&first, rest)) = indices.split_first() else {
            return Some(ExprPath::Here);
        };
        match (first, expr) {
            (0, CryptoExpr::UnOp(_, e)) => {
                Some(ExprPath::un_arg(Self::from_indices(rest, e)?))
            }
            (0, CryptoExpr::BinOp(_, l, _)) => {
                Some(ExprPath::bin_l(Self::from_indices(rest, l)?))
            }
            (1, CryptoExpr::BinOp(_, _, r)) => {
                Some(ExprPath::bin_r(Self::from_indices(rest, r)?))
            }
            (0, CryptoExpr::LetBind(_, val, _)) => {
                Some(ExprPath::let_val(Self::from_indices(rest, val)?))
            }
            (1, CryptoExpr::LetBind(_, _, body)) => {
                Some(ExprPath::let_body(Self::from_indices(rest, body)?))
            }
            (0, CryptoExpr::Sample(_, _, body)) => {
                Some(ExprPath::sample_body(Self::from_indices(rest, body)?))
            }
            (idx, CryptoExpr::App(_, args)) => {
                let arg = args.get(idx)?;
                Some(ExprPath::app_arg(idx, Self::from_indices(rest, arg)?))
            }
            _ => None,
        }
    }

    /// Convert this typed `ExprPath` into Lean-style numeric index path (`List Nat`).
    pub fn to_indices(&self) -> Option<Vec<usize>> {
        let mut out = Vec::new();
        let mut cur = self;
        loop {
            match cur {
                ExprPath::Here => return Some(out),
                ExprPath::UnArg(n) => {
                    out.push(0);
                    cur = n;
                }
                ExprPath::BinL(n) => {
                    out.push(0);
                    cur = n;
                }
                ExprPath::BinR(n) => {
                    out.push(1);
                    cur = n;
                }
                ExprPath::LetVal(n) => {
                    out.push(0);
                    cur = n;
                }
                ExprPath::LetBody(n) => {
                    out.push(1);
                    cur = n;
                }
                ExprPath::SampleDist(_) => return None,
                ExprPath::SampleBody(n) => {
                    out.push(0);
                    cur = n;
                }
                ExprPath::AppArg(idx, n) => {
                    out.push(*idx);
                    cur = n;
                }
            }
        }
    }
}

/// Direction in which a rewrite rule is applied.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum RewriteDir {
    Forward,
    Backward,
}

/// Deep-embedded AST rewrite rule `(rule_id, lhs <=> rhs)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RewriteRule {
    pub rule_id: &'static str,
    pub lhs: CryptoExpr,
    pub rhs: CryptoExpr,
}

/// A single verified deep-embedded AST rewrite step inside a zero-TCB proof trace.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CryptoExprStep {
    pub rule_id: String,
    pub dir: RewriteDir,
    pub path: ExprPath,
}

/// Error returned when an expression violates depth or node-count resource bounds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExprLimitError {
    DepthExceeded { depth: usize, max_depth: usize },
    NodesExceeded { nodes: usize, max_nodes: usize },
}

impl fmt::Display for ExprLimitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ExprLimitError::DepthExceeded { depth, max_depth } => {
                write!(f, "expression depth {depth} exceeds limit {max_depth}")
            }
            ExprLimitError::NodesExceeded { nodes, max_nodes } => {
                write!(f, "expression node count {nodes} exceeds limit {max_nodes}")
            }
        }
    }
}

impl std::error::Error for ExprLimitError {}

/// Error returned when replaying a `CryptoExpr` rewrite trace.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReplayError {
    LimitExceeded(ExprLimitError),
    UnknownRule { step_index: usize, rule_id: String },
    RuleApplicationFailed { step_index: usize, rule_id: String },
    FinalExprMismatch,
}

impl fmt::Display for ReplayError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ReplayError::LimitExceeded(e) => write!(f, "{e}"),
            ReplayError::UnknownRule {
                step_index,
                rule_id,
            } => write!(f, "step {step_index}: unknown rewrite rule `{rule_id}`"),
            ReplayError::RuleApplicationFailed {
                step_index,
                rule_id,
            } => write!(
                f,
                "step {step_index}: rule `{rule_id}` failed to apply at path or violated capture-avoidance"
            ),
            ReplayError::FinalExprMismatch => {
                write!(f, "replayed expression does not equal target rhs")
            }
        }
    }
}

impl std::error::Error for ReplayError {}

/// Iteratively validate expression depth and total AST node count without risking stack overflow.
pub fn validate_expr_limits(
    expr: &CryptoExpr,
    max_depth: usize,
    max_nodes: usize,
) -> Result<(usize, usize), ExprLimitError> {
    let mut stack: Vec<(&CryptoExpr, usize)> = vec![(expr, 1)];
    let mut seen_depth = 0usize;
    let mut nodes = 0usize;

    while let Some((cur, depth)) = stack.pop() {
        if depth > max_depth {
            return Err(ExprLimitError::DepthExceeded { depth, max_depth });
        }
        nodes += 1;
        if nodes > max_nodes {
            return Err(ExprLimitError::NodesExceeded { nodes, max_nodes });
        }
        if depth > seen_depth {
            seen_depth = depth;
        }
        match cur {
            CryptoExpr::Var(_) | CryptoExpr::Const(_) => {}
            CryptoExpr::UnOp(_, e) => stack.push((e, depth + 1)),
            CryptoExpr::BinOp(_, l, r) => {
                stack.push((r, depth + 1));
                stack.push((l, depth + 1));
            }
            CryptoExpr::LetBind(_, val, body) => {
                stack.push((body, depth + 1));
                stack.push((val, depth + 1));
            }
            CryptoExpr::Sample(_, _, body) => {
                stack.push((body, depth + 1));
            }
            CryptoExpr::App(_, args) => {
                for a in args.iter().rev() {
                    stack.push((a, depth + 1));
                }
            }
        }
    }

    Ok((seen_depth, nodes))
}

/// Check whether `var` occurs free in `expr` (respecting `LetBind` and `Sample` binders).
pub fn has_free_var(var: &str, expr: &CryptoExpr) -> bool {
    match expr {
        CryptoExpr::Var(y) => y == var,
        CryptoExpr::Const(_) => false,
        CryptoExpr::UnOp(_, e) => has_free_var(var, e),
        CryptoExpr::BinOp(_, l, r) => has_free_var(var, l) || has_free_var(var, r),
        CryptoExpr::LetBind(y, val, body) => {
            has_free_var(var, val) || (y != var && has_free_var(var, body))
        }
        CryptoExpr::Sample(y, _, body) => y != var && has_free_var(var, body),
        CryptoExpr::App(_, args) => args.iter().any(|a| has_free_var(var, a)),
    }
}

/// Collect all variable names (free or bound) appearing in `expr`.
fn collect_all_vars(expr: &CryptoExpr, out: &mut BTreeSet<String>) {
    match expr {
        CryptoExpr::Var(y) => {
            out.insert(y.clone());
        }
        CryptoExpr::Const(_) => {}
        CryptoExpr::UnOp(_, e) => collect_all_vars(e, out),
        CryptoExpr::BinOp(_, l, r) => {
            collect_all_vars(l, out);
            collect_all_vars(r, out);
        }
        CryptoExpr::LetBind(y, val, body) => {
            out.insert(y.clone());
            collect_all_vars(val, out);
            collect_all_vars(body, out);
        }
        CryptoExpr::Sample(y, _, body) => {
            out.insert(y.clone());
            collect_all_vars(body, out);
        }
        CryptoExpr::App(_, args) => {
            for a in args {
                collect_all_vars(a, out);
            }
        }
    }
}

/// Rename free occurrences of `old_name` to `new_name` in `expr`.
pub fn rename_free_var(old_name: &str, new_name: &str, expr: &CryptoExpr) -> CryptoExpr {
    match expr {
        CryptoExpr::Var(y) => {
            if y == old_name {
                CryptoExpr::Var(new_name.to_string())
            } else {
                expr.clone()
            }
        }
        CryptoExpr::Const(_) => expr.clone(),
        CryptoExpr::UnOp(op, e) => {
            CryptoExpr::UnOp(*op, Box::new(rename_free_var(old_name, new_name, e)))
        }
        CryptoExpr::BinOp(op, l, r) => CryptoExpr::BinOp(
            *op,
            Box::new(rename_free_var(old_name, new_name, l)),
            Box::new(rename_free_var(old_name, new_name, r)),
        ),
        CryptoExpr::LetBind(y, val, body) => {
            let val_r = rename_free_var(old_name, new_name, val);
            let body_r = if y == old_name {
                (**body).clone()
            } else {
                rename_free_var(old_name, new_name, body)
            };
            CryptoExpr::LetBind(y.clone(), Box::new(val_r), Box::new(body_r))
        }
        CryptoExpr::Sample(y, dist, body) => {
            let body_r = if y == old_name {
                (**body).clone()
            } else {
                rename_free_var(old_name, new_name, body)
            };
            CryptoExpr::Sample(y.clone(), dist.clone(), Box::new(body_r))
        }
        CryptoExpr::App(f, args) => CryptoExpr::App(
            f.clone(),
            args.iter()
                .map(|a| rename_free_var(old_name, new_name, a))
                .collect(),
        ),
    }
}

fn fresh_var(base: &str, avoid: &BTreeSet<String>) -> String {
    let mut idx = 0usize;
    loop {
        let candidate = format!("{base}_{idx}");
        if !avoid.contains(&candidate) {
            return candidate;
        }
        idx += 1;
    }
}

/// Capture-avoiding simultaneous substitution of `subst` into `expr`.
///
/// Whenever substituting into the body of a `LetBind(x, ...)` or `Sample(x, ...)` would
/// capture a free occurrence of `x` inside any substituted term, the binder `x` is
/// alpha-renamed to a guaranteed-fresh identifier before descending into the body.
pub fn subst_expr(subst: &BTreeMap<String, CryptoExpr>, expr: &CryptoExpr) -> CryptoExpr {
    match expr {
        CryptoExpr::Var(x) => subst.get(x).cloned().unwrap_or_else(|| expr.clone()),
        CryptoExpr::Const(_) => expr.clone(),
        CryptoExpr::UnOp(op, e) => CryptoExpr::UnOp(*op, Box::new(subst_expr(subst, e))),
        CryptoExpr::BinOp(op, l, r) => CryptoExpr::BinOp(
            *op,
            Box::new(subst_expr(subst, l)),
            Box::new(subst_expr(subst, r)),
        ),
        CryptoExpr::LetBind(x, val, body) => {
            let val_s = subst_expr(subst, val);
            let mut inner_subst: BTreeMap<String, CryptoExpr> = BTreeMap::new();
            let mut would_capture = false;
            for (k, v) in subst {
                if k != x && has_free_var(k, body) {
                    if has_free_var(x, v) {
                        would_capture = true;
                    }
                    inner_subst.insert(k.clone(), v.clone());
                }
            }
            if would_capture {
                let mut avoid = BTreeSet::new();
                avoid.insert(x.clone());
                collect_all_vars(body, &mut avoid);
                for v in inner_subst.values() {
                    collect_all_vars(v, &mut avoid);
                }
                let x_fresh = fresh_var(x, &avoid);
                let renamed_body = rename_free_var(x, &x_fresh, body);
                CryptoExpr::LetBind(
                    x_fresh,
                    Box::new(val_s),
                    Box::new(subst_expr(&inner_subst, &renamed_body)),
                )
            } else {
                CryptoExpr::LetBind(
                    x.clone(),
                    Box::new(val_s),
                    Box::new(subst_expr(&inner_subst, body)),
                )
            }
        }
        CryptoExpr::Sample(x, dist, body) => {
            let mut inner_subst: BTreeMap<String, CryptoExpr> = BTreeMap::new();
            let mut would_capture = false;
            for (k, v) in subst {
                if k != x && has_free_var(k, body) {
                    if has_free_var(x, v) {
                        would_capture = true;
                    }
                    inner_subst.insert(k.clone(), v.clone());
                }
            }
            if would_capture {
                let mut avoid = BTreeSet::new();
                avoid.insert(x.clone());
                collect_all_vars(body, &mut avoid);
                for v in inner_subst.values() {
                    collect_all_vars(v, &mut avoid);
                }
                let x_fresh = fresh_var(x, &avoid);
                let renamed_body = rename_free_var(x, &x_fresh, body);
                CryptoExpr::Sample(
                    x_fresh,
                    dist.clone(),
                    Box::new(subst_expr(&inner_subst, &renamed_body)),
                )
            } else {
                CryptoExpr::Sample(
                    x.clone(),
                    dist.clone(),
                    Box::new(subst_expr(&inner_subst, body)),
                )
            }
        }
        CryptoExpr::App(f, args) => CryptoExpr::App(
            f.clone(),
            args.iter().map(|a| subst_expr(subst, a)).collect(),
        ),
    }
}

/// Verified pattern matcher respecting pattern-bound variables (`LetBind` / `Sample` binders).
///
/// Bound variables in `pat` (e.g. `k` in `Sample("k", "BitVec", ...)`) must match `Var(k)`
/// literally; free pattern metavariables bind consistently in `subst`.
pub fn match_pat(
    pat: &CryptoExpr,
    target: &CryptoExpr,
    subst: &mut BTreeMap<String, CryptoExpr>,
) -> bool {
    let mut bound = BTreeSet::new();
    match_pat_rec(pat, target, subst, &mut bound)
}

fn match_pat_rec<'a>(
    pat: &'a CryptoExpr,
    target: &CryptoExpr,
    subst: &mut BTreeMap<String, CryptoExpr>,
    bound: &mut BTreeSet<&'a str>,
) -> bool {
    match (pat, target) {
        (CryptoExpr::Var(x), _) => {
            if bound.contains(x.as_str()) {
                return matches!(target, CryptoExpr::Var(y) if y == x);
            }
            match subst.get(x) {
                Some(existing) => existing == target,
                None => {
                    subst.insert(x.clone(), target.clone());
                    true
                }
            }
        }
        (CryptoExpr::Const(c1), CryptoExpr::Const(c2)) => c1 == c2,
        (CryptoExpr::UnOp(o1, p), CryptoExpr::UnOp(o2, t)) => {
            o1 == o2 && match_pat_rec(p, t, subst, bound)
        }
        (CryptoExpr::BinOp(o1, p1, p2), CryptoExpr::BinOp(o2, t1, t2)) => {
            o1 == o2
                && match_pat_rec(p1, t1, subst, bound)
                && match_pat_rec(p2, t2, subst, bound)
        }
        (CryptoExpr::LetBind(x1, r1, b1), CryptoExpr::LetBind(x2, r2, b2)) => {
            if x1 != x2 || !match_pat_rec(r1, r2, subst, bound) {
                return false;
            }
            let inserted = bound.insert(x1.as_str());
            let ok = match_pat_rec(b1, b2, subst, bound);
            if inserted {
                bound.remove(x1.as_str());
            }
            ok
        }
        (CryptoExpr::Sample(x1, d1, b1), CryptoExpr::Sample(x2, d2, b2)) => {
            if x1 != x2 || d1 != d2 {
                return false;
            }
            let inserted = bound.insert(x1.as_str());
            let ok = match_pat_rec(b1, b2, subst, bound);
            if inserted {
                bound.remove(x1.as_str());
            }
            ok
        }
        (CryptoExpr::App(f1, ps), CryptoExpr::App(f2, ts)) => {
            f1 == f2
                && ps.len() == ts.len()
                && ps
                    .iter()
                    .zip(ts.iter())
                    .all(|(p, t)| match_pat_rec(p, t, subst, bound))
        }
        _ => false,
    }
}

/// Extract the canonical key-pair provenance tag `<id>` from a variable name with exact
/// role prefix `<role>$kp$<id>` where `<id>` is non-empty ASCII alphanumeric/underscore
/// (matching Lean `CryptoExpr.extractCanonicalKeyPairId` 1-to-1, closing `RT3-2-1`).
pub fn extract_canonical_key_pair_id<'a>(role: &str, name: &'a str) -> Option<&'a str> {
    let rest = name.strip_prefix(role)?.strip_prefix("$kp$")?;
    if !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
        Some(rest)
    } else {
        None
    }
}

/// Returns `true` iff `expr` contains ZERO free variables (`Opus R2-5`, matching
/// Lean `CryptoExpr.isClosedExpr []` 1-to-1).
pub fn is_closed_expr(expr: &CryptoExpr) -> bool {
    fn rec<'a>(expr: &'a CryptoExpr, bound: &mut BTreeSet<&'a str>) -> bool {
        match expr {
            CryptoExpr::Var(x) => bound.contains(x.as_str()),
            CryptoExpr::Const(_) => true,
            CryptoExpr::UnOp(_, e) => rec(e, bound),
            CryptoExpr::BinOp(_, l, r) => rec(l, bound) && rec(r, bound),
            CryptoExpr::LetBind(x, r, b) => {
                if !rec(r, bound) {
                    return false;
                }
                let inserted = bound.insert(x.as_str());
                let ok = rec(b, bound);
                if inserted {
                    bound.remove(x.as_str());
                }
                ok
            }
            CryptoExpr::Sample(x, _, b) => {
                let inserted = bound.insert(x.as_str());
                let ok = rec(b, bound);
                if inserted {
                    bound.remove(x.as_str());
                }
                ok
            }
            CryptoExpr::App(_, args) => args.iter().all(|a| rec(a, bound)),
        }
    }
    rec(expr, &mut BTreeSet::new())
}

/// Pure concrete public constants permitted in `indep_reject_param(...)` (`EXT-GW5-79`).
/// Strictly rejects variables, opaque nullary applications, and symbolic/sentinel constants.
pub fn is_pure_public_const(expr: &CryptoExpr) -> bool {
    matches!(
        expr,
        CryptoExpr::Const(CryptoConst::Zero | CryptoConst::One | CryptoConst::Nat(_))
    )
}

/// Check whether `expr` contains any `.Sample` node (pure/deterministic expressions return `false`).
pub fn has_sample(expr: &CryptoExpr) -> bool {
    match expr {
        CryptoExpr::Var(_) | CryptoExpr::Const(_) => false,
        CryptoExpr::UnOp(_, e) => has_sample(e),
        CryptoExpr::BinOp(_, l, r) => has_sample(l) || has_sample(r),
        CryptoExpr::LetBind(_, r, b) => has_sample(r) || has_sample(b),
        CryptoExpr::Sample(_, _, _) => true,
        CryptoExpr::App(_, args) => args.iter().any(has_sample),
    }
}

/// Capture / freshness / purity / distinct-constant side-condition guard mirroring
/// `CryptoExpr.lean`'s `evalSideCond` (`R2-LEAN-01`, `R3-PRV-05`, `R3-PRV-11`, `KI-02`).
fn check_binder_freshness(
    rule_id: &str,
    subst: &BTreeMap<String, CryptoExpr>,
) -> bool {
    let resolve = |meta: &str| -> CryptoExpr {
        subst
            .get(meta)
            .cloned()
            .unwrap_or_else(|| CryptoExpr::Var(meta.to_string()))
    };
    let not_free = |binder: &str, metavar: &str| -> bool {
        !has_free_var(binder, &resolve(metavar))
    };
    let pure_meta = |metavar: &str| -> bool { !has_sample(&resolve(metavar)) };
    let distinct_const = |a: &str, b: &str| -> bool {
        match (resolve(a), resolve(b)) {
            (CryptoExpr::Const(CryptoConst::Sym(s1)), CryptoExpr::Const(CryptoConst::Sym(s2))) => {
                s1 != s2
            }
            (CryptoExpr::Const(CryptoConst::Zero), CryptoExpr::Const(CryptoConst::One))
            | (CryptoExpr::Const(CryptoConst::One), CryptoExpr::Const(CryptoConst::Zero)) => true,
            _ => false,
        }
    };
    let unit_const = |m: &str| -> bool {
        matches!(resolve(m), CryptoExpr::Const(CryptoConst::One))
    };
    let is_fresh_frame = |m: &str| -> bool {
        matches!(resolve(m), CryptoExpr::App(f, _) if f == "fresh_frame")
    };
    let is_unused_frame = |m: &str| -> bool {
        matches!(resolve(m), CryptoExpr::App(f, _) if f == "unused_frame")
    };
    let is_indep_reject_param = |m: &str| -> bool {
        match resolve(m) {
            CryptoExpr::App(f, args) if f == "indep_reject_param" && args.len() == 1 => {
                is_pure_public_const(&args[0])
            }
            _ => false,
        }
    };
    let distinct_var_meta = |a: &str, b: &str| -> bool {
        match (resolve(a), resolve(b)) {
            (CryptoExpr::Var(va), CryptoExpr::Var(vb)) => va != vb,
            _ => false,
        }
    };
    let var_meta_not_free_in = |var_meta: &str, target_meta: &str| -> bool {
        match resolve(var_meta) {
            CryptoExpr::Var(v) => !has_free_var(&v, &resolve(target_meta)),
            _ => false,
        }
    };
    let key_pair_meta = |pk_meta: &str, sk_meta: &str| -> bool {
        match (resolve(pk_meta), resolve(sk_meta)) {
            (CryptoExpr::Var(pk_name), CryptoExpr::Var(sk_name)) => {
                match (
                    extract_canonical_key_pair_id(pk_meta, &pk_name),
                    extract_canonical_key_pair_id(sk_meta, &sk_name),
                ) {
                    (Some(a), Some(b)) => a == b,
                    _ => false,
                }
            }
            _ => false,
        }
    };

    match rule_id {
        // Pure-metavariable algebraic / MBA / crypto rules — 1-to-1 match with `CryptoExpr.lean`
        // (`R2-LEAN-01`, `RT-W1-7`, `W1-P2-09`).
        "rw_xor_self"
        | "rw_sub_self"
        | "rw_gmul_inv_right"
        | "rw_mod_sub_self"
        | "rw_grp_mul_inv_self"
        | "rw_bv_and_absorb_or"
        | "rw_bv_or_absorb_and"
        | "rw_mod_add_neg_left"
        | "rw_mod_dist_left"
        | "rw_grp_mul_inv_left"
        | "rw_grp_exp_mul_dist" => pure_meta("a"),
        "rw_xor_cancel_right" | "rw_mod_sub_cancel" => pure_meta("b"),
        "rw_mod_dist_right" => pure_meta("c"),
        "rw_gexp_add" => pure_meta("g"),
        "rw_pairing_mul_left" => pure_meta("h"),
        "rw_bv_rotl_rotr_inv" | "rw_mba_rotl_rotr_cancel" | "rw_mba_rotr_rotl_cancel" => {
            pure_meta("k")
        }
        "rw_bv_and_mask_idemp" => pure_meta("m"),
        "rw_indiff_sim_lazy_perm" => pure_meta("P"),
        "rw_paillier_add_hom" | "rw_gm_xor_hom" | "rw_elgamal_mul_hom" => pure_meta("sk"),
        "rw_bv_and_idemp"
        | "rw_bv_or_idemp"
        | "rw_bv_sub_self"
        | "rw_mba_add_not_cancel" => pure_meta("x"),
        "rw_bv_xor_cancel_right" | "rw_bv_xor_cancel_left" => pure_meta("y"),
        "rw_mba_add_to_xor_and"
        | "rw_mba_xor_and_to_add"
        | "rw_mba_or_to_xor_and"
        | "rw_mba_xor_to_or_sub_and"
        | "rw_mba_sub_to_xor_andnot"
        | "rw_mba_and_or_sum"
        | "rw_mba_xor_double_and" => pure_meta("x") && pure_meta("y"),
        "rw_aead_enc_dec_roundtrip" => pure_meta("k") && pure_meta("n") && pure_meta("ad"),
        "rw_fo_derand_enc_equiv" => pure_meta("pk") && pure_meta("m"),
        // Key-pair provenance guarded rules (`DEEP-KRN-13`, `W1-P2-10`)
        "rw_tdp_eval_invert" | "rw_tdp_invert_eval" => key_pair_meta("pk", "td"),
        "rw_kem_encaps_decaps_roundtrip" => {
            key_pair_meta("pk", "sk") && pure_meta("pk") && pure_meta("r")
        }
        "rw_paillier_rerand_dec" | "rw_elgamal_rerand_dec" | "rw_gm_rerand_dec" => {
            key_pair_meta("pk", "sk") && pure_meta("pk") && pure_meta("c") && pure_meta("r")
        }
        // Binder-bearing distributional & game rules
        "rw_otp_mask_elim"
        | "rw_add_mask_elim"
        | "rw_xor_mask_left_elim"
        | "rw_add_mask_left_elim" => not_free("k", "m"),
        "rw_mul_mask_left_elim" => not_free("k", "m") && unit_const("m"),
        "rw_gexp_blind" => not_free("r", "g") && not_free("r", "x"),
        "rw_dead_sample_elim" | "rw_dead_sample_elim_zq" => not_free("k", "body"),
        "rw_sample_unused_elim" => not_free("x", "body"),
        "rw_kem_implicit_reject_uniform" => not_free("s", "ct") && pure_meta("ct"),
        "rw_hcoeff_cbc_iv_xor" => not_free("iv", "k") && not_free("iv", "m"),
        "rw_game_dead_assign_elim" => not_free("x", "b") && pure_meta("r"),
        "rw_game_alpha_rename" => not_free("x", "b") && not_free("y", "b"),
        // Distinct-constant & frame-state guarded rules
        "rw_aead_aad_mismatch_reject" => {
            distinct_const("ad1", "ad2") && pure_meta("k") && pure_meta("n") && pure_meta("m")
        }
        "rw_frame_disjoint_table_swap" => distinct_const("k1", "k2"),
        "rw_presample_reprogram_disjoint" => distinct_const("kv", "k"),
        "rw_presample_tape_advance" => pure_meta("k") && pure_meta("val"),
        "rw_frame_fresh_comm" => is_fresh_frame("s1") && is_fresh_frame("s2"),
        "rw_frame_indep_drop_unused" => is_unused_frame("s") && pure_meta("s"),
        "rw_itree_reject_uniform" => pure_meta("rs") && is_indep_reject_param("k"),
        "rw_agm_linear_rep_expand" => pure_meta("srs"),
        // KI-02 Part 3 / W1-P2-08: rw_effect_sample_swap
        "rw_effect_sample_swap" => {
            distinct_var_meta("x", "y")
                && var_meta_not_free_in("x", "e")
                && var_meta_not_free_in("y", "D")
        }
        _ => true,
    }
}

/// Collect all variable names bound by `LetBind` / `Sample` in a rule pattern.
fn collect_pattern_binders(pat: &CryptoExpr, out: &mut BTreeSet<String>) {
    match pat {
        CryptoExpr::Var(_) | CryptoExpr::Const(_) => {}
        CryptoExpr::UnOp(_, e) => collect_pattern_binders(e, out),
        CryptoExpr::BinOp(_, l, r) => {
            collect_pattern_binders(l, out);
            collect_pattern_binders(r, out);
        }
        CryptoExpr::LetBind(x, val, body) => {
            out.insert(x.clone());
            collect_pattern_binders(val, out);
            collect_pattern_binders(body, out);
        }
        CryptoExpr::Sample(x, _, body) => {
            out.insert(x.clone());
            collect_pattern_binders(body, out);
        }
        CryptoExpr::App(_, args) => {
            for a in args {
                collect_pattern_binders(a, out);
            }
        }
    }
}

/// Meta-level rule-schema instantiation (`R3-BRG-02`): preserves pattern-bound binders
/// (such as `x`, `y` in `rw_sample_commute`) instead of alpha-renaming them away from `body`,
/// while still avoiding accidental capture for any non-pattern binder.
fn subst_rule_expr(
    subst: &BTreeMap<String, CryptoExpr>,
    expr: &CryptoExpr,
    pat_binders: &BTreeSet<String>,
) -> CryptoExpr {
    match expr {
        CryptoExpr::Var(x) => subst.get(x).cloned().unwrap_or_else(|| expr.clone()),
        CryptoExpr::Const(_) => expr.clone(),
        CryptoExpr::UnOp(op, e) => {
            CryptoExpr::UnOp(*op, Box::new(subst_rule_expr(subst, e, pat_binders)))
        }
        CryptoExpr::BinOp(op, l, r) => CryptoExpr::BinOp(
            *op,
            Box::new(subst_rule_expr(subst, l, pat_binders)),
            Box::new(subst_rule_expr(subst, r, pat_binders)),
        ),
        CryptoExpr::LetBind(x, val, body) => {
            let val_s = subst_rule_expr(subst, val, pat_binders);
            let mut inner_subst: BTreeMap<String, CryptoExpr> = BTreeMap::new();
            let mut would_capture = false;
            for (k, v) in subst {
                if k != x && has_free_var(k, body) {
                    if !pat_binders.contains(x) && has_free_var(x, v) {
                        would_capture = true;
                    }
                    inner_subst.insert(k.clone(), v.clone());
                }
            }
            if would_capture {
                let mut avoid = BTreeSet::new();
                avoid.insert(x.clone());
                collect_all_vars(body, &mut avoid);
                for v in inner_subst.values() {
                    collect_all_vars(v, &mut avoid);
                }
                let x_fresh = fresh_var(x, &avoid);
                let renamed_body = rename_free_var(x, &x_fresh, body);
                CryptoExpr::LetBind(
                    x_fresh,
                    Box::new(val_s),
                    Box::new(subst_rule_expr(&inner_subst, &renamed_body, pat_binders)),
                )
            } else {
                CryptoExpr::LetBind(
                    x.clone(),
                    Box::new(val_s),
                    Box::new(subst_rule_expr(&inner_subst, body, pat_binders)),
                )
            }
        }
        CryptoExpr::Sample(x, dist, body) => {
            let mut inner_subst: BTreeMap<String, CryptoExpr> = BTreeMap::new();
            let mut would_capture = false;
            for (k, v) in subst {
                if k != x && has_free_var(k, body) {
                    if !pat_binders.contains(x) && has_free_var(x, v) {
                        would_capture = true;
                    }
                    inner_subst.insert(k.clone(), v.clone());
                }
            }
            if would_capture {
                let mut avoid = BTreeSet::new();
                avoid.insert(x.clone());
                collect_all_vars(body, &mut avoid);
                for v in inner_subst.values() {
                    collect_all_vars(v, &mut avoid);
                }
                let x_fresh = fresh_var(x, &avoid);
                let renamed_body = rename_free_var(x, &x_fresh, body);
                CryptoExpr::Sample(
                    x_fresh,
                    dist.clone(),
                    Box::new(subst_rule_expr(&inner_subst, &renamed_body, pat_binders)),
                )
            } else {
                CryptoExpr::Sample(
                    x.clone(),
                    dist.clone(),
                    Box::new(subst_rule_expr(&inner_subst, body, pat_binders)),
                )
            }
        }
        CryptoExpr::App(f, args) => CryptoExpr::App(
            f.clone(),
            args.iter()
                .map(|a| subst_rule_expr(subst, a, pat_binders))
                .collect(),
        ),
    }
}

/// General kernel-level metavariable closedness check (`G10`, `RT-2-4`):
/// verifies that EVERY free metavariable appearing in `repl` (excluding binders introduced by
/// `LetBind` / `Sample` inside `repl`) is present in `subst`. Prevents any erasing rule from
/// being applied backward to synthesize an arbitrary variable or capture caller bindings.
fn all_free_metas_bound<'a>(
    subst: &BTreeMap<String, CryptoExpr>,
    bound: &mut BTreeSet<&'a str>,
    expr: &'a CryptoExpr,
) -> bool {
    match expr {
        CryptoExpr::Var(x) => bound.contains(x.as_str()) || subst.contains_key(x),
        CryptoExpr::Const(_) => true,
        CryptoExpr::UnOp(_, e) => all_free_metas_bound(subst, bound, e),
        CryptoExpr::BinOp(_, l, r) => {
            all_free_metas_bound(subst, bound, l) && all_free_metas_bound(subst, bound, r)
        }
        CryptoExpr::LetBind(x, val, body) => {
            if !all_free_metas_bound(subst, bound, val) {
                return false;
            }
            let inserted = bound.insert(x.as_str());
            let ok = all_free_metas_bound(subst, bound, body);
            if inserted {
                bound.remove(x.as_str());
            }
            ok
        }
        CryptoExpr::Sample(x, _, body) => {
            let inserted = bound.insert(x.as_str());
            let ok = all_free_metas_bound(subst, bound, body);
            if inserted {
                bound.remove(x.as_str());
            }
            ok
        }
        CryptoExpr::App(_, args) => args
            .iter()
            .all(|a| all_free_metas_bound(subst, bound, a)),
    }
}

/// Apply `rule` in direction `dir` at the root of `target`.
pub fn apply_rule_root(
    rule: &RewriteRule,
    dir: RewriteDir,
    target: &CryptoExpr,
) -> Option<CryptoExpr> {
    let (pat, repl) = match dir {
        RewriteDir::Forward => (&rule.lhs, &rule.rhs),
        RewriteDir::Backward => (&rule.rhs, &rule.lhs),
    };
    let mut subst = BTreeMap::new();
    if !match_pat(pat, target, &mut subst) {
        return None;
    }
    let mut repl_bound = BTreeSet::new();
    if !all_free_metas_bound(&subst, &mut repl_bound, repl) {
        return None;
    }
    if !check_binder_freshness(rule.rule_id, &subst) {
        return None;
    }
    let mut pat_binders = BTreeSet::new();
    collect_pattern_binders(pat, &mut pat_binders);
    Some(subst_rule_expr(&subst, repl, &pat_binders))
}

/// Apply `rule` in direction `dir` at subexpression addressed by `path`.
pub fn apply_rule_at(
    rule: &RewriteRule,
    dir: RewriteDir,
    path: &ExprPath,
    target: &CryptoExpr,
) -> Option<CryptoExpr> {
    match (path, target) {
        (ExprPath::Here, _) => apply_rule_root(rule, dir, target),
        (ExprPath::UnArg(rest), CryptoExpr::UnOp(op, e)) => {
            let e_new = apply_rule_at(rule, dir, rest, e)?;
            Some(CryptoExpr::UnOp(*op, Box::new(e_new)))
        }
        (ExprPath::BinL(rest), CryptoExpr::BinOp(op, l, r)) => {
            let l_new = apply_rule_at(rule, dir, rest, l)?;
            Some(CryptoExpr::BinOp(*op, Box::new(l_new), r.clone()))
        }
        (ExprPath::BinR(rest), CryptoExpr::BinOp(op, l, r)) => {
            let r_new = apply_rule_at(rule, dir, rest, r)?;
            Some(CryptoExpr::BinOp(*op, l.clone(), Box::new(r_new)))
        }
        (ExprPath::LetVal(rest), CryptoExpr::LetBind(x, val, body)) => {
            let val_new = apply_rule_at(rule, dir, rest, val)?;
            Some(CryptoExpr::LetBind(
                x.clone(),
                Box::new(val_new),
                body.clone(),
            ))
        }
        (ExprPath::LetBody(rest), CryptoExpr::LetBind(x, val, body)) => {
            let body_new = apply_rule_at(rule, dir, rest, body)?;
            Some(CryptoExpr::LetBind(
                x.clone(),
                val.clone(),
                Box::new(body_new),
            ))
        }
        (ExprPath::SampleDist(_), CryptoExpr::Sample(_, _, _)) => None,
        (ExprPath::SampleBody(rest), CryptoExpr::Sample(x, dist, body)) => {
            let body_new = apply_rule_at(rule, dir, rest, body)?;
            Some(CryptoExpr::Sample(
                x.clone(),
                dist.clone(),
                Box::new(body_new),
            ))
        }
        (ExprPath::AppArg(idx, rest), CryptoExpr::App(fn_name, args)) => {
            let arg = args.get(*idx)?;
            let arg_new = apply_rule_at(rule, dir, rest, arg)?;
            let mut args_new = args.clone();
            args_new[*idx] = arg_new;
            Some(CryptoExpr::App(fn_name.clone(), args_new))
        }
        _ => None,
    }
}

/// Replay a sequence of `CryptoExprStep`s from `lhs` to `rhs`, enforcing AST resource limits
/// at every step to prevent exponential-blowup DoS.
pub fn replay_crypto_expr_steps(
    lhs: &CryptoExpr,
    rhs: &CryptoExpr,
    steps: &[CryptoExprStep],
    max_depth: usize,
    max_nodes: usize,
) -> Result<(), ReplayError> {
    validate_expr_limits(lhs, max_depth, max_nodes).map_err(ReplayError::LimitExceeded)?;
    validate_expr_limits(rhs, max_depth, max_nodes).map_err(ReplayError::LimitExceeded)?;

    let mut cur = lhs.clone();

    for (step_index, step) in steps.iter().enumerate() {
        if step.path.depth() > max_depth {
            return Err(ReplayError::LimitExceeded(ExprLimitError::DepthExceeded {
                depth: step.path.depth(),
                max_depth,
            }));
        }
        let rule = lookup_rule_ref(&step.rule_id).ok_or_else(|| ReplayError::UnknownRule {
            step_index,
            rule_id: step.rule_id.clone(),
        })?;
        let next = apply_rule_at(rule, step.dir, &step.path, &cur).ok_or_else(|| {
            ReplayError::RuleApplicationFailed {
                step_index,
                rule_id: step.rule_id.clone(),
            }
        })?;
        validate_expr_limits(&next, max_depth, max_nodes).map_err(ReplayError::LimitExceeded)?;
        cur = next;
    }

    if cur == *rhs {
        Ok(())
    } else {
        Err(ReplayError::FinalExprMismatch)
    }
}

fn v(s: &str) -> CryptoExpr {
    CryptoExpr::Var(s.to_string())
}
fn c0() -> CryptoExpr {
    CryptoExpr::Const(CryptoConst::Zero)
}
fn c1() -> CryptoExpr {
    CryptoExpr::Const(CryptoConst::One)
}
fn cid() -> CryptoExpr {
    CryptoExpr::Const(CryptoConst::Id)
}
fn call1() -> CryptoExpr {
    CryptoExpr::Const(CryptoConst::AllOnes)
}
fn cbot() -> CryptoExpr {
    CryptoExpr::Const(CryptoConst::Bot)
}
fn un(op: CryptoUnOp, e: CryptoExpr) -> CryptoExpr {
    CryptoExpr::UnOp(op, Box::new(e))
}
fn bin(op: CryptoBinOp, l: CryptoExpr, r: CryptoExpr) -> CryptoExpr {
    CryptoExpr::BinOp(op, Box::new(l), Box::new(r))
}
fn smp(x: &str, d: &str, b: CryptoExpr) -> CryptoExpr {
    CryptoExpr::Sample(x.to_string(), d.to_string(), Box::new(b))
}
fn letb(x: &str, r: CryptoExpr, b: CryptoExpr) -> CryptoExpr {
    CryptoExpr::LetBind(x.to_string(), Box::new(r), Box::new(b))
}
fn app(f: &str, args: Vec<CryptoExpr>) -> CryptoExpr {
    CryptoExpr::App(f.to_string(), args)
}
fn r(id: &'static str, lhs: CryptoExpr, rhs: CryptoExpr) -> RewriteRule {
    RewriteRule {
        rule_id: id,
        lhs,
        rhs,
    }
}

/// Exact 152-rule canonical rewrite table mirroring `lean/ProofOven/Kernel/CryptoExpr.lean` 1-to-1.
pub fn canonical_rule_table() -> Vec<RewriteRule> {
    use CryptoBinOp::*;
    use CryptoUnOp::*;
    vec![
        // Stratum 1: Algebraic / Bitwise / Group (20)
        r("rw_xor_comm", bin(Xor, v("a"), v("b")), bin(Xor, v("b"), v("a"))),
        r("rw_xor_assoc", bin(Xor, bin(Xor, v("a"), v("b")), v("c")), bin(Xor, v("a"), bin(Xor, v("b"), v("c")))),
        r("rw_xor_zero_right", bin(Xor, v("a"), c0()), v("a")),
        r("rw_xor_zero_left", bin(Xor, c0(), v("a")), v("a")),
        r("rw_xor_self", bin(Xor, v("a"), v("a")), c0()),
        r("rw_xor_cancel_right", bin(Xor, bin(Xor, v("a"), v("b")), v("b")), v("a")),
        r("rw_add_comm", bin(ModAdd, v("a"), v("b")), bin(ModAdd, v("b"), v("a"))),
        r("rw_add_assoc", bin(ModAdd, bin(ModAdd, v("a"), v("b")), v("c")), bin(ModAdd, v("a"), bin(ModAdd, v("b"), v("c")))),
        r("rw_add_zero_right", bin(ModAdd, v("a"), c0()), v("a")),
        r("rw_sub_self", bin(ModSub, v("a"), v("a")), c0()),
        r("rw_mul_comm", bin(ModMul, v("a"), v("b")), bin(ModMul, v("b"), v("a"))),
        r("rw_mul_assoc", bin(ModMul, bin(ModMul, v("a"), v("b")), v("c")), bin(ModMul, v("a"), bin(ModMul, v("b"), v("c")))),
        r("rw_mul_one_right", bin(ModMul, v("a"), c1()), v("a")),
        r("rw_gmul_comm", bin(Gmul, v("a"), v("b")), bin(Gmul, v("b"), v("a"))),
        r("rw_gmul_assoc", bin(Gmul, bin(Gmul, v("a"), v("b")), v("c")), bin(Gmul, v("a"), bin(Gmul, v("b"), v("c")))),
        r("rw_gmul_id_right", bin(Gmul, v("a"), cid()), v("a")),
        r("rw_gmul_inv_right", bin(Gmul, v("a"), un(GrpInv, v("a"))), cid()),
        r("rw_gexp_add", bin(Gmul, bin(Gexp, v("g"), v("a")), bin(Gexp, v("g"), v("b"))), bin(Gexp, v("g"), bin(ModAdd, v("a"), v("b")))),
        r("rw_gexp_mul", bin(Gexp, bin(Gexp, v("g"), v("a")), v("b")), bin(Gexp, v("g"), bin(ModMul, v("a"), v("b")))),
        r("rw_gexp_zero", bin(Gexp, v("g"), c0()), cid()),
        // Phase 4A: BitVec / XOR / Masking / ARX (8)
        r("rw_bv_and_idemp", bin(BvAnd, v("x"), v("x")), v("x")),
        r("rw_bv_or_idemp", bin(BvOr, v("x"), v("x")), v("x")),
        r("rw_bv_and_zero", bin(BvAnd, v("x"), c0()), c0()),
        r("rw_bv_or_zero", bin(BvOr, v("x"), c0()), v("x")),
        r("rw_bv_xor_cancel_right", bin(Xor, bin(Xor, v("x"), v("y")), v("y")), v("x")),
        r("rw_bv_xor_cancel_left", bin(Xor, v("y"), bin(Xor, v("y"), v("x"))), v("x")),
        r("rw_bv_rotl_rotr_inv", bin(Rotr, bin(Rotl, v("x"), v("k")), v("k")), v("x")),
        r("rw_bv_not_inv", un(BvNot, un(BvNot, v("x"))), v("x")),
        // Phase 4A: Modular Arithmetic, Group & Pairing (12)
        r("rw_mod_add_zero", bin(ModAdd, c0(), v("a")), v("a")),
        r("rw_mod_mul_one", bin(ModMul, c1(), v("a")), v("a")),
        r("rw_mod_mul_zero", bin(ModMul, v("a"), c0()), c0()),
        r("rw_mod_neg_inv", un(Neg, un(Neg, v("a"))), v("a")),
        r("rw_mod_sub_self", bin(ModSub, v("a"), v("a")), c0()),
        r("rw_mod_sub_cancel", bin(ModSub, bin(ModAdd, v("a"), v("b")), v("b")), v("a")),
        r("rw_grp_inv_inv", un(GrpInv, un(GrpInv, v("a"))), v("a")),
        r("rw_grp_mul_inv_self", bin(Gmul, un(GrpInv, v("a")), v("a")), cid()),
        r("rw_grp_exp_zero", bin(Gexp, v("g"), c0()), cid()),
        r("rw_grp_exp_one", bin(Gexp, v("g"), c1()), v("g")),
        r("rw_pairing_bilin_left", bin(Pairing, bin(Gexp, v("g1"), v("a")), v("g2")), bin(Gexp, bin(Pairing, v("g1"), v("g2")), v("a"))),
        r("rw_pairing_bilin_right", bin(Pairing, v("g1"), bin(Gexp, v("g2"), v("b"))), bin(Gexp, bin(Pairing, v("g1"), v("g2")), v("b"))),
        // Phase 4A: TDP, NTT & Homomorphic Algebra (7)
        r("rw_tdp_eval_invert", bin(TdpInv, v("td"), bin(TdpEval, v("pk"), v("x"))), v("x")),
        r("rw_tdp_invert_eval", bin(TdpEval, v("pk"), bin(TdpInv, v("td"), v("y"))), v("y")),
        r("rw_ntt_intt_inv", un(Intt, un(Ntt, v("x"))), v("x")),
        r("rw_intt_ntt_inv", un(Ntt, un(Intt, v("x"))), v("x")),
        r("rw_paillier_add_hom", app("paillier_dec", vec![v("sk"), app("paillier_ct_mul", vec![v("c1"), v("c2")])]), bin(ModAdd, app("paillier_dec", vec![v("sk"), v("c1")]), app("paillier_dec", vec![v("sk"), v("c2")]))),
        r("rw_gm_xor_hom", app("gm_dec", vec![v("sk"), app("gm_ct_mul", vec![v("c1"), v("c2")])]), bin(Xor, app("gm_dec", vec![v("sk"), v("c1")]), app("gm_dec", vec![v("sk"), v("c2")]))),
        r("rw_elgamal_mul_hom", app("elgamal_dec", vec![v("sk"), app("elgamal_ct_mul", vec![v("c1"), v("c2")])]), bin(Gmul, app("elgamal_dec", vec![v("sk"), v("c1")]), app("elgamal_dec", vec![v("sk"), v("c2")]))),
        // Phase 4B: BitVec / Masking / Shift / DeMorgan / ARX (16)
        r("rw_bv_and_comm", bin(BvAnd, v("a"), v("b")), bin(BvAnd, v("b"), v("a"))),
        r("rw_bv_or_comm", bin(BvOr, v("a"), v("b")), bin(BvOr, v("b"), v("a"))),
        r("rw_bv_and_assoc", bin(BvAnd, bin(BvAnd, v("a"), v("b")), v("c")), bin(BvAnd, v("a"), bin(BvAnd, v("b"), v("c")))),
        r("rw_bv_or_assoc", bin(BvOr, bin(BvOr, v("a"), v("b")), v("c")), bin(BvOr, v("a"), bin(BvOr, v("b"), v("c")))),
        r("rw_bv_and_absorb_or", bin(BvAnd, v("a"), bin(BvOr, v("a"), v("b"))), v("a")),
        r("rw_bv_or_absorb_and", bin(BvOr, v("a"), bin(BvAnd, v("a"), v("b"))), v("a")),
        r("rw_bv_demorgan_and", un(BvNot, bin(BvAnd, v("a"), v("b"))), bin(BvOr, un(BvNot, v("a")), un(BvNot, v("b")))),
        r("rw_bv_demorgan_or", un(BvNot, bin(BvOr, v("a"), v("b"))), bin(BvAnd, un(BvNot, v("a")), un(BvNot, v("b")))),
        r("rw_bv_xor_not_left", bin(Xor, un(BvNot, v("a")), v("b")), un(BvNot, bin(Xor, v("a"), v("b")))),
        r("rw_bv_xor_not_right", bin(Xor, v("a"), un(BvNot, v("b"))), un(BvNot, bin(Xor, v("a"), v("b")))),
        r("rw_bv_rotl_zero", bin(Rotl, v("x"), c0()), v("x")),
        r("rw_bv_rotr_zero", bin(Rotr, v("x"), c0()), v("x")),
        r("rw_bv_shl_zero", bin(BvShl, v("x"), c0()), v("x")),
        r("rw_bv_shr_zero", bin(BvShr, v("x"), c0()), v("x")),
        r("rw_bv_and_mask_idemp", bin(BvAnd, bin(BvAnd, v("x"), v("m")), v("m")), bin(BvAnd, v("x"), v("m"))),
        r("rw_bv_sub_self", bin(BvSub, v("x"), v("x")), c0()),
        // Phase 4B: Modular Ring / Field / Group / Pairing (18)
        r("rw_mod_add_zero_left", bin(ModAdd, c0(), v("a")), v("a")),
        r("rw_mod_mul_one_left", bin(ModMul, c1(), v("a")), v("a")),
        r("rw_mod_mul_zero_left", bin(ModMul, c0(), v("a")), c0()),
        r("rw_mod_sub_zero", bin(ModSub, v("a"), c0()), v("a")),
        r("rw_mod_neg_zero", un(Neg, c0()), c0()),
        r("rw_mod_add_neg_left", bin(ModAdd, un(Neg, v("a")), v("a")), c0()),
        r("rw_mod_dist_left", bin(ModMul, v("a"), bin(ModAdd, v("b"), v("c"))), bin(ModAdd, bin(ModMul, v("a"), v("b")), bin(ModMul, v("a"), v("c")))),
        r("rw_mod_dist_right", bin(ModMul, bin(ModAdd, v("a"), v("b")), v("c")), bin(ModAdd, bin(ModMul, v("a"), v("c")), bin(ModMul, v("b"), v("c")))),
        r("rw_grp_mul_id_left", bin(Gmul, cid(), v("a")), v("a")),
        r("rw_grp_inv_id", un(GrpInv, cid()), cid()),
        r("rw_grp_mul_inv_left", bin(Gmul, un(GrpInv, v("a")), v("a")), cid()),
        r("rw_grp_exp_mul_dist", bin(Gexp, bin(Gmul, v("g"), v("h")), v("a")), bin(Gmul, bin(Gexp, v("g"), v("a")), bin(Gexp, v("h"), v("a")))),
        r("rw_grp_exp_neg", bin(Gexp, v("g"), un(Neg, v("a"))), un(GrpInv, bin(Gexp, v("g"), v("a")))),
        r("rw_pairing_inv_left", bin(Pairing, un(GrpInv, v("g1")), v("g2")), un(GrpInv, bin(Pairing, v("g1"), v("g2")))),
        r("rw_pairing_inv_right", bin(Pairing, v("g1"), un(GrpInv, v("g2"))), un(GrpInv, bin(Pairing, v("g1"), v("g2")))),
        r("rw_pairing_id_left", bin(Pairing, cid(), v("g2")), cid()),
        r("rw_pairing_id_right", bin(Pairing, v("g1"), cid()), cid()),
        r("rw_pairing_mul_left", bin(Pairing, bin(Gmul, v("g1"), v("g2")), v("h")), bin(Gmul, bin(Pairing, v("g1"), v("h")), bin(Pairing, v("g2"), v("h")))),
        // Phase 4B: Commitments / NTT / LWE / Rerandomization / Goldreich-Levin (10)
        r("rw_commit_pedersen_hom", bin(Gmul, bin(PedersenCom, v("m1"), v("r1")), bin(PedersenCom, v("m2"), v("r2"))), bin(PedersenCom, bin(ModAdd, v("m1"), v("m2")), bin(ModAdd, v("r1"), v("r2")))),
        r("rw_commit_pedersen_zero", bin(PedersenCom, c0(), c0()), cid()),
        r("rw_ntt_add_hom", un(Ntt, bin(ModAdd, v("a"), v("b"))), bin(ModAdd, un(Ntt, v("a")), un(Ntt, v("b")))),
        r("rw_ntt_zero", un(Ntt, c0()), c0()),
        r("rw_intt_zero", un(Intt, c0()), c0()),
        r("rw_lwe_sample_add_zero", bin(ModAdd, bin(ModAdd, bin(ModMul, v("a"), v("s")), v("e")), c0()), bin(ModAdd, bin(ModMul, v("a"), v("s")), v("e"))),
        r("rw_paillier_rerand_dec", bin(Dec, v("sk"), app("paillier_rerand", vec![v("pk"), v("c"), v("r")])), bin(Dec, v("sk"), v("c"))),
        r("rw_elgamal_rerand_dec", bin(Dec, v("sk"), app("elgamal_rerand", vec![v("pk"), v("c"), v("r")])), bin(Dec, v("sk"), v("c"))),
        r("rw_gm_rerand_dec", bin(Dec, v("sk"), app("gm_rerand", vec![v("pk"), v("c"), v("r")])), bin(Dec, v("sk"), v("c"))),
        r("rw_gl_bit_zero", bin(GlInnerProd, v("x"), c0()), c0()),
        // Stratum 2: Guarded Distributional / IT Masking (10)
        r("rw_otp_mask_elim", smp("k", "BitVec", bin(Xor, v("k"), v("m"))), smp("k", "BitVec", v("k"))),
        r("rw_add_mask_elim", smp("k", "ZMod", bin(ModAdd, v("k"), v("m"))), smp("k", "ZMod", v("k"))),
        r("rw_gexp_blind", smp("r", "ZMod", bin(Gexp, v("g"), bin(ModAdd, v("r"), v("x")))), smp("r", "ZMod", bin(Gexp, v("g"), v("r")))),
        r("rw_dead_sample_elim", smp("k", "BitVec", v("body")), v("body")),
        r("rw_dead_sample_elim_zq", smp("k", "ZMod", v("body")), v("body")),
        r("rw_sample_commute", smp("x", "D1", smp("y", "D2", v("body"))), smp("y", "D2", smp("x", "D1", v("body")))),
        r("rw_sample_unused_elim", smp("x", "U", v("body")), v("body")),
        r("rw_xor_mask_left_elim", smp("k", "BitVec", bin(Xor, v("m"), v("k"))), smp("k", "BitVec", v("k"))),
        r("rw_add_mask_left_elim", smp("k", "ZMod", bin(ModAdd, v("m"), v("k"))), smp("k", "ZMod", v("k"))),
        r("rw_mul_mask_left_elim", smp("k", "ZMod", bin(ModMul, v("m"), v("k"))), smp("k", "ZMod", v("k"))),
        // Stratum 3: Guarded Oracle / ROM (5)
        r("rw_ro_lazy_eager", app("eager_ro", vec![v("T"), v("qs")]), app("lazy_ro", vec![v("T"), v("qs")])),
        r("rw_ro_presample", app("lazy_ro", vec![v("T"), v("qs")]), app("presample_ro", vec![v("T"), v("qs")])),
        r("rw_ro_domain_split", bin(RoDomainSplit, v("H"), v("tags")), app("indep_ro_pair", vec![v("H"), v("tags")])),
        r("rw_ro_consistent_repeat", app("ro_repeat", vec![v("T"), v("q"), v("rest")]), app("ro_cached", vec![v("T"), v("q"), v("rest")])),
        r("rw_ro_domain_sep_comm", app("split_oracle", vec![v("f"), v("t1"), v("t2")]), app("swap_pair", vec![app("split_oracle", vec![v("f"), v("t2"), v("t1")])])),
        // Stratum 4: SSP Package / AEAD / KEM / FO / QROM Composition (14)
        r("rw_ssp_comp_assoc", bin(PkgSeq, bin(PkgSeq, v("P"), v("Q")), v("R")), bin(PkgSeq, v("P"), bin(PkgSeq, v("Q"), v("R")))),
        r("rw_ssp_comp_id_left", bin(PkgSeq, cid(), v("P")), v("P")),
        r("rw_ssp_comp_id_right", bin(PkgSeq, v("P"), cid()), v("P")),
        r("rw_ssp_par_comm", bin(PkgPar, v("P"), v("Q")), bin(PkgPar, v("Q"), v("P"))),
        r("rw_aead_enc_dec_roundtrip", app("aead_dec", vec![v("k"), v("n"), v("ad"), app("aead_enc", vec![v("k"), v("n"), v("ad"), v("m")])]), v("m")),
        r("rw_kem_encaps_decaps_roundtrip", app("kem_decaps", vec![v("sk"), un(ProjFst, app("kem_encaps", vec![v("pk"), v("r")]))]), app("some", vec![un(ProjSnd, app("kem_encaps", vec![v("pk"), v("r")]))])),
        r("rw_pkg_seq_assoc", bin(PkgSeq, bin(PkgSeq, v("P"), v("Q")), v("R")), bin(PkgSeq, v("P"), bin(PkgSeq, v("Q"), v("R")))),
        r("rw_pkg_seq_id_left", bin(PkgSeq, cid(), v("P")), v("P")),
        r("rw_pkg_seq_id_right", bin(PkgSeq, v("P"), cid()), v("P")),
        r("rw_aead_aad_mismatch_reject", app("aead_dec", vec![v("k"), v("n"), v("ad2"), app("aead_enc", vec![v("k"), v("n"), v("ad1"), v("m")])]), cbot()),
        r("rw_kem_implicit_reject_uniform", smp("s", "BitVec", app("kem_reject", vec![v("s"), v("ct")])), smp("s", "BitVec", v("s"))),
        r("rw_fo_derand_enc_equiv", app("pke_enc", vec![v("pk"), v("m"), bin(RoQuery, v("tag"), v("m"))]), app("fo_derand_enc", vec![v("pk"), v("tag"), v("m")])),
        r("rw_prf_prg_stretch_equiv", app("prf_stretch", vec![v("k"), v("x")]), app("prg_stretch", vec![v("k"), v("x")])),
        r("rw_hybrid_step_id", app("hybrid_step", vec![v("P")]), v("P")),
        // Phase 6: MBA — Mixed Boolean-Arithmetic (12)
        r("rw_mba_add_to_xor_and", bin(BvAdd, v("x"), v("y")), bin(BvAdd, bin(Xor, v("x"), v("y")), bin(BvAdd, bin(BvAnd, v("x"), v("y")), bin(BvAnd, v("x"), v("y"))))),
        r("rw_mba_xor_and_to_add", bin(BvAdd, bin(Xor, v("x"), v("y")), bin(BvAdd, bin(BvAnd, v("x"), v("y")), bin(BvAnd, v("x"), v("y")))), bin(BvAdd, v("x"), v("y"))),
        r("rw_mba_or_to_xor_and", bin(BvOr, v("x"), v("y")), bin(BvAdd, bin(Xor, v("x"), v("y")), bin(BvAnd, v("x"), v("y")))),
        r("rw_mba_xor_to_or_sub_and", bin(Xor, v("x"), v("y")), bin(BvSub, bin(BvOr, v("x"), v("y")), bin(BvAnd, v("x"), v("y")))),
        r("rw_mba_sub_to_xor_andnot", bin(BvSub, v("x"), v("y")), bin(BvSub, bin(Xor, v("x"), v("y")), bin(BvAdd, bin(BvAnd, un(BvNot, v("x")), v("y")), bin(BvAnd, un(BvNot, v("x")), v("y"))))),
        r("rw_mba_neg_to_not_inc", un(BvNeg, v("x")), bin(BvAdd, un(BvNot, v("x")), c1())),
        r("rw_mba_not_to_neg_dec", un(BvNot, v("x")), bin(BvSub, un(BvNeg, v("x")), c1())),
        r("rw_mba_add_not_cancel", bin(BvAdd, v("x"), un(BvNot, v("x"))), call1()),
        r("rw_mba_and_or_sum", bin(BvAdd, bin(BvAnd, v("x"), v("y")), bin(BvOr, v("x"), v("y"))), bin(BvAdd, v("x"), v("y"))),
        r("rw_mba_xor_double_and", bin(Xor, v("x"), v("y")), bin(BvSub, bin(BvAdd, v("x"), v("y")), bin(BvAdd, bin(BvAnd, v("x"), v("y")), bin(BvAnd, v("x"), v("y"))))),
        r("rw_mba_rotl_rotr_cancel", bin(Rotr, bin(Rotl, v("x"), v("k")), v("k")), v("x")),
        r("rw_mba_rotr_rotl_cancel", bin(Rotl, bin(Rotr, v("x"), v("k")), v("k")), v("x")),
        // Phase 6: Relational Frames / Presampling / ITree / Game AST (10)
        r("rw_frame_fresh_comm", bin(FrameSep, v("s1"), v("s2")), bin(FrameSep, v("s2"), v("s1"))),
        r("rw_frame_disjoint_table_swap", app("tbl_upd", vec![app("tbl_upd", vec![v("t"), v("k1"), v("v1")]), v("k2"), v("v2")]), app("tbl_upd", vec![app("tbl_upd", vec![v("t"), v("k2"), v("v2")]), v("k1"), v("v1")])),
        r("rw_frame_indep_drop_unused", un(ProjFst, bin(FrameSep, v("m"), v("s"))), v("m")),
        r("rw_presample_ro_commit", bin(PresampleCommit, v("t"), v("k")), app("lazy_ro_draw", vec![v("t"), v("k")])),
        r("rw_presample_tape_advance", app("tape_advance", vec![app("tape_push", vec![v("k"), v("val"), v("t")])]), v("t")),
        r("rw_presample_reprogram_disjoint", app("tape_lookup", vec![bin(PresampleReprogram, v("t"), v("kv")), v("k")]), app("tape_lookup", vec![v("t"), v("k")])),
        r("rw_itree_reject_unroll", bin(RejectUnroll, v("rs"), v("k")), app("reject_step", vec![v("rs"), v("k")])),
        r("rw_itree_reject_uniform", app("reject_cond_dist", vec![v("rs"), v("k")]), app("uniform_accepted", vec![v("rs")])),
        r("rw_game_alpha_rename", letb("x", v("r"), v("b")), letb("y", v("r"), v("b"))),
        r("rw_game_dead_assign_elim", letb("x", v("r"), v("b")), v("b")),
        // Phase 6: H-Coeff / Indiff / AGM / GGM (10)
        r("rw_hcoeff_good_bad_split", bin(HcoeffSplit, v("E"), v("bad")), app("good_plus_bad", vec![v("E"), v("bad")])),
        r("rw_hcoeff_em_key_mask", bin(Xor, app("perm", vec![bin(Xor, v("x"), v("k1"))]), v("k2")), app("em_cipher", vec![v("k1"), v("k2"), v("x")])),
        r("rw_hcoeff_cbc_iv_xor", smp("iv", "BitVec", app("bc_enc", vec![v("k"), bin(Xor, v("m"), v("iv"))])), smp("iv", "BitVec", app("bc_enc", vec![v("k"), v("iv")]))),
        r("rw_indiff_sponge_absorb_pad", app("sponge_absorb", vec![v("s"), un(SpongePad, v("m"))]), app("sponge_ro_view", vec![v("s"), v("m")])),
        r("rw_indiff_md_chop_domain", un(MdChop, app("md_iter", vec![v("iv"), v("m")])), app("md_chop_ro", vec![v("iv"), v("m")])),
        r("rw_indiff_sim_lazy_perm", bin(IndiffSim, v("P"), app("pinv", vec![v("P"), v("y")])), v("y")),
        r(
            "rw_agm_linear_rep_expand",
            bin(AgmLinRep, v("srs"), v("coeffs")),
            bin(
                Gexp,
                app("srs_gen", vec![v("srs")]),
                app(
                    "eval_poly",
                    vec![v("coeffs"), app("srs_tau", vec![v("srs")])],
                ),
            ),
        ),
        r("rw_agm_pairing_poly_check", bin(AgmPairCheck, v("p1"), v("p2")), app("poly_zero_at_tau", vec![v("p1"), v("p2")])),
        r("rw_agm_kzg_eval_open", bin(KzgOpen, v("C"), v("pi")), app("kzg_verified", vec![v("C"), v("pi")])),
        r("rw_ggm_blind_handle_iso", un(BlindHandle, un(BlindHandle, v("h"))), v("h")),
        // KI-02 Part 3: Commutative Probability + State Monad (1)
        r(
            "rw_effect_sample_swap",
            app("effect_bind", vec![v("y"), v("e"), app("sample", vec![v("x"), v("D"), v("b")])]),
            app("sample", vec![v("x"), v("D"), app("effect_bind", vec![v("y"), v("e"), v("b")])]),
        ),
    ]
}

/// Cached 152-rule table + index map for O(log 152) zero-allocation lookups.
fn cached_rule_index() -> &'static (Vec<RewriteRule>, BTreeMap<&'static str, usize>) {
    static CACHE: OnceLock<(Vec<RewriteRule>, BTreeMap<&'static str, usize>)> = OnceLock::new();
    CACHE.get_or_init(|| {
        let table = canonical_rule_table();
        let index = table
            .iter()
            .enumerate()
            .map(|(i, r)| (r.rule_id, i))
            .collect();
        (table, index)
    })
}

/// Ordered list of the 152 canonical rewrite rule IDs matching `CryptoExpr.lean`.
pub fn canonical_rule_ids() -> Vec<&'static str> {
    cached_rule_index()
        .0
        .iter()
        .map(|r| r.rule_id)
        .collect()
}

/// Borrow a deep-embedded `RewriteRule` from the cached 152-rule canonical table.
pub fn lookup_rule_ref(rule_id: &str) -> Option<&'static RewriteRule> {
    let (table, index) = cached_rule_index();
    index.get(rule_id).map(|&idx| &table[idx])
}

/// Look up a deep-embedded `RewriteRule` by its identifier in `canonical_rule_table`.
pub fn lookup_rule(rule_id: &str) -> Option<RewriteRule> {
    lookup_rule_ref(rule_id).cloned()
}
