//! Spec 15 Slice 1 — Real `.oven -> CoreV3` Lowering, Automatic V3 Proof Step
//! Synthesis, and Live Lean 4 V3 Certification (`ProofOven.Kernel.CoreV3`).
//!
//! Zero hardcoding of ElGamal:
//! - Parses `std.notions.IND_CPA` (`STD_NOTION_IND_CPA_SRC`) and `std.assump.DDH`
//!   (`STD_ASSUMP_DDH_SRC`) directly with `proofoven_syntax::parse`.
//! - Faithfully lowers the user's declared `scheme` (`keygen`, `encrypt`) and
//!   `reduction` (`distinguish` or body) ASTs into `CoreProg`s.
//! - Synthesizes verified `CoreStepV3` sequences checked by `proofoven_certcheck::core_v3`.
//! - Certifies `ProofCertificateV3` live with Lean 4 (`lake env lean`) and audits
//!   `#print axioms security_theorem` against `["propext", "Quot.sound"]`.

use crate::runner;
use proofoven_certcheck::core_v3::{
    apply_step_v3, check_cert_v3, check_equiv_steps_v3, check_ideal_half_v3,
    compute_advantage_curve, compute_core_v3_blake3, emit_lean_v3_check_module, expr_free_vars,
    expr_has_var, infer_expr_type, prog_well_typed, AdvantageCurveReport, AlgRule,
    CertCheckResultV3, CoreExpr, CoreProg, CoreStepV3, CoreStmt, CoreType, CoreTypeEnv,
    ProofCertificateV3, CORE_V3_SCHEMA_VERSION,
};
use proofoven_ir::TypedIr;
use proofoven_prover::estimator::RefineProfile;
use proofoven_prover::{
    lookup_std_assumption, lookup_std_notion, SchemeNotionClaimInfo, TheoremProofReport,
    STD_ASSUMP_DDH_SRC, STD_NOTION_IND_CPA_SRC,
};
use proofoven_syntax::{
    parse, BinOp, CallArg, Expr, LambdaBody, Param, Pattern, Spanned, Stmt, TopDecl, TypeArg,
    TypeExpr, UnaryOp,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

pub use crate::certcheck_v3_slices234::{
    certify_any_v3_with_lean, certify_v3_hybrid_with_lean, certify_v3_mac_with_lean,
    certify_v3_sim_with_lean, synthesize_any_v3_for_theorem, synthesize_v3_hybrid_for_theorem,
    synthesize_v3_mac_for_theorem, synthesize_v3_sim_for_theorem, theorem_targets_v3, V3AnyCert,
    V3AnySynthesisOutcome,
};

/// Strict Lean 4 axiom whitelist for `ProofOven.Kernel.CoreV3` certificates.
pub const V3_ALLOWED_AXIOMS: &[&str] = &["propext", "Quot.sound"];

static TMP_FILE_COUNTER: AtomicU64 = AtomicU64::new(0);

// ============================================================================
// Public Outcome / Result Types
// ============================================================================

/// Result of lowering an `.oven` `claim: <Scheme> is IND_CPA` theorem to `CoreV3`
/// and automatically synthesizing + verifying its `ProofCertificateV3`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct V3SynthesisOutcome {
    pub certificate: Option<ProofCertificateV3>,
    pub check_result: Option<CertCheckResultV3>,
    pub core_blake3: Option<String>,
    pub failure_reason: Option<String>,
    pub advantage_curve: Option<AdvantageCurveReport>,
    pub proved_statement: Option<String>,
    pub trusted_base: Vec<String>,
}

/// Result of certifying a `ProofCertificateV3` live with the Lean 4 kernel
/// (`lake env lean` against `ProofOven.Kernel.CoreV3`).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LeanV3CertResult {
    pub accepted: bool,
    pub elapsed_ms: u128,
    pub axioms: Vec<String>,
    pub forbidden_axioms: Vec<String>,
    pub lean_source: String,
    pub stdout: String,
    pub stderr: String,
    pub error: Option<String>,
}

/// Lowered `.oven -> CoreV3` artifacts for a `claim: <Scheme> is IND_CPA` / `DDH` reduction.
#[derive(Debug, Clone)]
pub struct LoweredCoreV3Bundle {
    pub scheme_name: String,
    pub notion_name: String,
    pub assumption_name: String,
    pub assumption_base: String,
    pub reduction_name: String,
    pub group_name: String,
    pub adv_name: String,
    pub trusted_instance: Option<String>,
    pub cost_summary: String,
    pub real_game: CoreProg,
    pub ddh_real_composed: CoreProg,
    pub ddh_ideal_composed: CoreProg,
    pub decrypt_check_error: Option<String>,
}

// ============================================================================
// 1. AST Lookup & Faithful `.oven -> CoreV3` Lowering
// ============================================================================

#[derive(Clone, Copy)]
struct FnDeclRef<'a> {
    params: &'a [Param],
    body: &'a [Spanned<Stmt>],
}

#[derive(Default)]
struct ReductionCostCounters {
    choose_calls: usize,
    guess_calls: usize,
    group_muls: usize,
    group_pows: usize,
    group_invs: usize,
}

impl ReductionCostCounters {
    fn format_summary(&self, reduction_name: &str, adv_name: &str) -> String {
        let mut ops = Vec::new();
        if self.group_muls > 0 {
            ops.push(format!("+{} group mul", self.group_muls));
        }
        if self.group_pows > 0 {
            ops.push(format!("+{} group pow", self.group_pows));
        }
        if self.group_invs > 0 {
            ops.push(format!("+{} group inv", self.group_invs));
        }
        let ops_suffix = if ops.is_empty() {
            String::new()
        } else {
            format!(", {}", ops.join(", "))
        };
        if self.choose_calls == 1 && self.guess_calls == 1 {
            format!(
                "{reduction_name} calls {adv_name} once (1 choose + 1 guess{ops_suffix})"
            )
        } else {
            format!(
                "{reduction_name} calls {adv_name} ({} choose + {} guess{ops_suffix})",
                self.choose_calls, self.guess_calls
            )
        }
    }
}

fn flatten_non_module_decls<'a>(items: &'a [Spanned<TopDecl>], out: &mut Vec<&'a Spanned<TopDecl>>) {
    for item in items {
        if matches!(item.node, TopDecl::Module { .. }) {
            continue;
        }
        out.push(item);
        match &item.node {
            TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => flatten_non_module_decls(body, out),
            TopDecl::Assumption { games, .. } => flatten_non_module_decls(games, out),
            _ => {}
        }
    }
}

fn module_contains_theorem(items: &[Spanned<TopDecl>], theorem_name: &str) -> bool {
    items.iter().any(|item| match &item.node {
        TopDecl::Theorem { name, .. } => name == theorem_name,
        TopDecl::Module { body, .. } => module_contains_theorem(body, theorem_name),
        _ => false,
    })
}

/// R3-BRG-01 / AUD-PRV-6: Collect declarations strictly visible to `theorem_name`
/// (its enclosing module body first, followed by top-level non-module declarations).
/// Sibling modules are NEVER included, eliminating cross-module unqualified shadowing.
pub(crate) fn collect_theorem_scope_decls<'a>(
    items: &'a [Spanned<TopDecl>],
    theorem_name: &str,
) -> Vec<&'a Spanned<TopDecl>> {
    fn find_enclosing<'a>(
        items: &'a [Spanned<TopDecl>],
        theorem_name: &str,
    ) -> Option<&'a [Spanned<TopDecl>]> {
        for item in items {
            if let TopDecl::Module { body, .. } = &item.node {
                if let Some(inner) = find_enclosing(body, theorem_name) {
                    return Some(inner);
                }
                if module_contains_theorem(body, theorem_name) {
                    return Some(body.as_slice());
                }
            }
        }
        None
    }

    let mut out = Vec::new();
    if let Some(mod_body) = find_enclosing(items, theorem_name) {
        flatten_non_module_decls(mod_body, &mut out);
    }
    flatten_non_module_decls(items, &mut out);
    out
}

/// R5-PRV-03: Resolve `refine` statements for `theorem_name`, failing closed if BOTH
/// an external `refine <thm>:` and an inline `theorem ... refine:` block exist (or
/// if multiple external `refine` blocks target the same theorem).
pub(crate) fn find_refine_stmts_checked<'a>(
    decls: &[&'a Spanned<TopDecl>],
    theorem_name: &str,
) -> Result<Option<&'a [Spanned<Stmt>]>, String> {
    let mut external: Vec<&'a [Spanned<Stmt>]> = Vec::new();
    let mut inline: Option<&'a [Spanned<Stmt>]> = None;

    for d in decls {
        match &d.node {
            TopDecl::Refine { target, body } if target == theorem_name => {
                // Deduplicate identical pointer slices (when top-level + module overlap)
                let ptr = body.as_ptr();
                if !external.iter().any(|s| s.as_ptr() == ptr) {
                    external.push(body.as_slice());
                }
            }
            TopDecl::Theorem { name, refine, .. }
                if name == theorem_name && !refine.is_empty() =>
            {
                inline = Some(refine.as_slice());
            }
            _ => {}
        }
    }

    if external.len() > 1 {
        return Err(format!(
            "duplicate external `refine` blocks for theorem `{theorem_name}`"
        ));
    }
    if !external.is_empty() && inline.is_some() {
        return Err(format!(
            "conflicting external `refine {theorem_name}:` and inline `theorem {theorem_name} ... refine:` blocks (split-brain forbidden)"
        ));
    }
    Ok(external.into_iter().next().or(inline))
}

fn proof_items_contain_admit(items: &[Spanned<proofoven_syntax::ProofItem>]) -> bool {
    for item in items {
        match &item.node {
            proofoven_syntax::ProofItem::ByStrategy(strat) => {
                if strat.kind.eq_ignore_ascii_case("admit") {
                    return true;
                }
            }
            proofoven_syntax::ProofItem::HopChain { hops, .. } => {
                if hops
                    .iter()
                    .any(|hop| hop.strategy.kind.eq_ignore_ascii_case("admit"))
                {
                    return true;
                }
            }
            proofoven_syntax::ProofItem::Case { body, .. } => {
                if proof_items_contain_admit(body) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// AUD-CRT-1: Reject V3 semantic certification whenever the source is below L3 or the
/// theorem contains any open `by admit(...)`.
pub(crate) fn check_v3_theorem_l3_no_admit(
    ir: &TypedIr,
    decls: &[&Spanned<TopDecl>],
    thm_report: &TheoremProofReport,
) -> Result<(), String> {
    if ir.level != proofoven_syntax::Level::L3 {
        return Err(format!(
            "V3 semantic certification requires `level L3`, found `{:?}`",
            ir.level
        ));
    }
    for d in decls {
        if let TopDecl::Theorem { name, proof, .. } = &d.node {
            if name == &thm_report.theorem_name && proof_items_contain_admit(proof) {
                return Err(format!(
                    "theorem `{}` proof contains `by admit(...)` (forbidden at L3)",
                    thm_report.theorem_name
                ));
            }
        }
    }
    Ok(())
}

// ============================================================================
// G1: Span-Free Canonical AST Equality & Stdlib Assumption/Notion Shadowing Guard
// ============================================================================

pub(crate) fn normalize_assumption_name(raw: &str) -> String {
    raw.split('(')
        .next()
        .unwrap_or(raw)
        .trim()
        .replace('-', "_")
        .to_ascii_uppercase()
}

pub(crate) fn type_arg_eq_ignore_span(a: &TypeArg, b: &TypeArg) -> bool {
    match (a, b) {
        (TypeArg::Type(t1), TypeArg::Type(t2)) => type_expr_eq_ignore_span(t1, t2),
        (TypeArg::Expr(e1), TypeArg::Expr(e2)) => expr_eq_ignore_span(&e1.node, &e2.node),
        (
            TypeArg::Named {
                name: n1,
                value: v1,
            },
            TypeArg::Named {
                name: n2,
                value: v2,
            },
        ) => n1 == n2 && type_arg_eq_ignore_span(v1, v2),
        (TypeArg::Star, TypeArg::Star) => true,
        _ => false,
    }
}

pub(crate) fn type_expr_eq_ignore_span(a: &TypeExpr, b: &TypeExpr) -> bool {
    match (a, b) {
        (
            TypeExpr::Named { path: p1, args: a1 },
            TypeExpr::Named { path: p2, args: a2 },
        ) => {
            p1 == p2
                && a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2.iter())
                    .all(|(x, y)| type_arg_eq_ignore_span(x, y))
        }
        (TypeExpr::Bits(e1), TypeExpr::Bits(e2)) => match (e1, e2) {
            (Some(x), Some(y)) => expr_eq_ignore_span(&x.node, &y.node),
            (None, None) => true,
            _ => false,
        },
        (TypeExpr::Word(e1), TypeExpr::Word(e2)) => expr_eq_ignore_span(&e1.node, &e2.node),
        (
            TypeExpr::Array { elem: e1, len: l1 },
            TypeExpr::Array { elem: e2, len: l2 },
        ) => {
            type_expr_eq_ignore_span(e1, e2)
                && match (l1, l2) {
                    (Some(x), Some(y)) => expr_eq_ignore_span(&x.node, &y.node),
                    (None, None) => true,
                    _ => false,
                }
        }
        (TypeExpr::Tuple(t1), TypeExpr::Tuple(t2)) => {
            t1.len() == t2.len()
                && t1
                    .iter()
                    .zip(t2.iter())
                    .all(|(x, y)| type_expr_eq_ignore_span(x, y))
        }
        (
            TypeExpr::Fn {
                params: p1,
                ret: r1,
            },
            TypeExpr::Fn {
                params: p2,
                ret: r2,
            },
        ) => {
            p1.len() == p2.len()
                && p1
                    .iter()
                    .zip(p2.iter())
                    .all(|(x, y)| type_expr_eq_ignore_span(x, y))
                && type_expr_eq_ignore_span(r1, r2)
        }
        (
            TypeExpr::Circuit {
                input: i1,
                output: o1,
            },
            TypeExpr::Circuit {
                input: i2,
                output: o2,
            },
        ) => type_expr_eq_ignore_span(i1, i2) && type_expr_eq_ignore_span(o1, o2),
        (
            TypeExpr::Share {
                inner: i1,
                threshold: t1,
            },
            TypeExpr::Share {
                inner: i2,
                threshold: t2,
            },
        ) => type_expr_eq_ignore_span(i1, i2) && expr_eq_ignore_span(&t1.node, &t2.node),
        _ => false,
    }
}

pub(crate) fn param_eq_ignore_span(a: &Param, b: &Param) -> bool {
    a.name == b.name
        && a.is_secparam == b.is_secparam
        && a.is_const == b.is_const
        && match (&a.ty, &b.ty) {
            (Some(t1), Some(t2)) => type_expr_eq_ignore_span(t1, t2),
            (None, None) => true,
            _ => false,
        }
        && match (&a.default, &b.default) {
            (Some(d1), Some(d2)) => expr_eq_ignore_span(&d1.node, &d2.node),
            (None, None) => true,
            _ => false,
        }
}

pub(crate) fn pattern_eq_ignore_span(a: &Pattern, b: &Pattern) -> bool {
    match (a, b) {
        (Pattern::Ident(x), Pattern::Ident(y)) => x == y,
        (Pattern::Wildcard, Pattern::Wildcard) => true,
        (Pattern::Tuple(xs), Pattern::Tuple(ys)) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys.iter())
                    .all(|(x, y)| pattern_eq_ignore_span(x, y))
        }
        (
            Pattern::Index {
                base: b1,
                index: i1,
            },
            Pattern::Index {
                base: b2,
                index: i2,
            },
        ) => b1 == b2 && expr_eq_ignore_span(&i1.node, &i2.node),
        (
            Pattern::Field {
                base: b1,
                field: f1,
            },
            Pattern::Field {
                base: b2,
                field: f2,
            },
        ) => b1 == b2 && f1 == f2,
        (Pattern::Literal(e1), Pattern::Literal(e2)) => expr_eq_ignore_span(&e1.node, &e2.node),
        (
            Pattern::Constructor { name: n1, args: a1 },
            Pattern::Constructor { name: n2, args: a2 },
        ) => {
            n1 == n2
                && a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2.iter())
                    .all(|(x, y)| pattern_eq_ignore_span(x, y))
        }
        _ => false,
    }
}

pub(crate) fn call_arg_eq_ignore_span(a: &CallArg, b: &CallArg) -> bool {
    a.name == b.name && expr_eq_ignore_span(&a.value.node, &b.value.node)
}

pub(crate) fn lambda_body_eq_ignore_span(a: &LambdaBody, b: &LambdaBody) -> bool {
    match (a, b) {
        (LambdaBody::Expr(e1), LambdaBody::Expr(e2)) => expr_eq_ignore_span(&e1.node, &e2.node),
        (LambdaBody::Block(s1), LambdaBody::Block(s2)) => stmts_eq_ignore_span(s1, s2),
        _ => false,
    }
}

fn opt_spanned_expr_eq(a: &Option<Box<Spanned<Expr>>>, b: &Option<Box<Spanned<Expr>>>) -> bool {
    match (a, b) {
        (Some(x), Some(y)) => expr_eq_ignore_span(&x.node, &y.node),
        (None, None) => true,
        _ => false,
    }
}

pub(crate) fn expr_eq_ignore_span(a: &Expr, b: &Expr) -> bool {
    match (a, b) {
        (Expr::Int(x), Expr::Int(y)) => x == y,
        (Expr::BigInt(x), Expr::BigInt(y)) => x == y,
        (Expr::Float(x), Expr::Float(y)) => x.to_bits() == y.to_bits(),
        (Expr::Bool(x), Expr::Bool(y)) => x == y,
        (Expr::Str(x), Expr::Str(y)) => x == y,
        (
            Expr::Bits {
                raw: r1,
                width: w1,
            },
            Expr::Bits {
                raw: r2,
                width: w2,
            },
        ) => r1 == r2 && w1 == w2,
        (Expr::HexBytes(x), Expr::HexBytes(y)) => x == y,
        (Expr::Ident(x), Expr::Ident(y)) => x == y,
        (
            Expr::Unary { op: o1, expr: e1 },
            Expr::Unary { op: o2, expr: e2 },
        ) => o1 == o2 && expr_eq_ignore_span(&e1.node, &e2.node),
        (
            Expr::Binary {
                op: o1,
                lhs: l1,
                rhs: r1,
            },
            Expr::Binary {
                op: o2,
                lhs: l2,
                rhs: r2,
            },
        ) => {
            o1 == o2
                && expr_eq_ignore_span(&l1.node, &l2.node)
                && expr_eq_ignore_span(&r1.node, &r2.node)
        }
        (
            Expr::Call {
                callee: c1,
                using: u1,
                args: a1,
            },
            Expr::Call {
                callee: c2,
                using: u2,
                args: a2,
            },
        ) => {
            expr_eq_ignore_span(&c1.node, &c2.node)
                && u1.len() == u2.len()
                && u1
                    .iter()
                    .zip(u2.iter())
                    .all(|((k1, v1), (k2, v2))| k1 == k2 && expr_eq_ignore_span(&v1.node, &v2.node))
                && a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2.iter())
                    .all(|(x, y)| call_arg_eq_ignore_span(x, y))
        }
        (
            Expr::Field {
                base: b1,
                field: f1,
            },
            Expr::Field {
                base: b2,
                field: f2,
            },
        ) => f1 == f2 && expr_eq_ignore_span(&b1.node, &b2.node),
        (
            Expr::Index {
                base: b1,
                index: i1,
            },
            Expr::Index {
                base: b2,
                index: i2,
            },
        ) => expr_eq_ignore_span(&b1.node, &b2.node) && expr_eq_ignore_span(&i1.node, &i2.node),
        (
            Expr::Slice {
                base: b1,
                start: s1,
                end: e1,
            },
            Expr::Slice {
                base: b2,
                start: s2,
                end: e2,
            },
        ) => {
            expr_eq_ignore_span(&b1.node, &b2.node)
                && opt_spanned_expr_eq(s1, s2)
                && opt_spanned_expr_eq(e1, e2)
        }
        (
            Expr::Range {
                start: s1,
                end: e1,
                inclusive: i1,
            },
            Expr::Range {
                start: s2,
                end: e2,
                inclusive: i2,
            },
        ) => {
            i1 == i2
                && expr_eq_ignore_span(&s1.node, &s2.node)
                && expr_eq_ignore_span(&e1.node, &e2.node)
        }
        (Expr::Tuple(xs), Expr::Tuple(ys))
        | (Expr::List(xs), Expr::List(ys))
        | (Expr::Set(xs), Expr::Set(ys)) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys.iter())
                    .all(|(x, y)| expr_eq_ignore_span(&x.node, &y.node))
        }
        (Expr::Map(xs), Expr::Map(ys)) => {
            xs.len() == ys.len()
                && xs.iter().zip(ys.iter()).all(|((k1, v1), (k2, v2))| {
                    expr_eq_ignore_span(&k1.node, &k2.node)
                        && expr_eq_ignore_span(&v1.node, &v2.node)
                })
        }
        (
            Expr::ListComp {
                elem: e1,
                var: v1,
                iter: i1,
                filter: f1,
            },
            Expr::ListComp {
                elem: e2,
                var: v2,
                iter: i2,
                filter: f2,
            },
        )
        | (
            Expr::SetComp {
                elem: e1,
                var: v1,
                iter: i1,
                filter: f1,
            },
            Expr::SetComp {
                elem: e2,
                var: v2,
                iter: i2,
                filter: f2,
            },
        ) => {
            expr_eq_ignore_span(&e1.node, &e2.node)
                && pattern_eq_ignore_span(v1, v2)
                && expr_eq_ignore_span(&i1.node, &i2.node)
                && opt_spanned_expr_eq(f1, f2)
        }
        (
            Expr::Lambda {
                params: p1,
                body: b1,
            },
            Expr::Lambda {
                params: p2,
                body: b2,
            },
        ) => {
            p1.len() == p2.len()
                && p1
                    .iter()
                    .zip(p2.iter())
                    .all(|(x, y)| param_eq_ignore_span(x, y))
                && lambda_body_eq_ignore_span(b1, b2)
        }
        (Expr::InlineSample(e1), Expr::InlineSample(e2))
        | (Expr::Card(e1), Expr::Card(e2))
        | (Expr::Prob(e1), Expr::Prob(e2)) => expr_eq_ignore_span(&e1.node, &e2.node),
        (
            Expr::IfExpr {
                cond: c1,
                then_expr: t1,
                else_expr: e1,
            },
            Expr::IfExpr {
                cond: c2,
                then_expr: t2,
                else_expr: e2,
            },
        ) => {
            expr_eq_ignore_span(&c1.node, &c2.node)
                && expr_eq_ignore_span(&t1.node, &t2.node)
                && expr_eq_ignore_span(&e1.node, &e2.node)
        }
        (
            Expr::Realizes { proto: p1, func: f1 },
            Expr::Realizes { proto: p2, func: f2 },
        ) => expr_eq_ignore_span(&p1.node, &p2.node) && expr_eq_ignore_span(&f1.node, &f2.node),
        (
            Expr::Indiff {
                construction: c1,
                ideal: i1,
                simulator: s1,
            },
            Expr::Indiff {
                construction: c2,
                ideal: i2,
                simulator: s2,
            },
        ) => {
            expr_eq_ignore_span(&c1.node, &c2.node)
                && expr_eq_ignore_span(&i1.node, &i2.node)
                && opt_spanned_expr_eq(s1, s2)
        }
        _ => false,
    }
}

pub(crate) fn stmt_eq_ignore_span(a: &Stmt, b: &Stmt) -> bool {
    match (a, b) {
        (
            Stmt::Assign {
                pattern: p1,
                ty: t1,
                value: v1,
            },
            Stmt::Assign {
                pattern: p2,
                ty: t2,
                value: v2,
            },
        ) => {
            pattern_eq_ignore_span(p1, p2)
                && match (t1, t2) {
                    (Some(x), Some(y)) => type_expr_eq_ignore_span(x, y),
                    (None, None) => true,
                    _ => false,
                }
                && expr_eq_ignore_span(&v1.node, &v2.node)
        }
        (
            Stmt::Sample {
                pattern: p1,
                dist: d1,
            },
            Stmt::Sample {
                pattern: p2,
                dist: d2,
            },
        ) => pattern_eq_ignore_span(p1, p2) && expr_eq_ignore_span(&d1.node, &d2.node),
        (
            Stmt::Recv {
                pattern: p1,
                source: s1,
                from_recv: f1,
            },
            Stmt::Recv {
                pattern: p2,
                source: s2,
                from_recv: f2,
            },
        ) => f1 == f2 && pattern_eq_ignore_span(p1, p2) && expr_eq_ignore_span(&s1.node, &s2.node),
        (
            Stmt::Verify {
                cond: c1,
                abort_msg: m1,
            },
            Stmt::Verify {
                cond: c2,
                abort_msg: m2,
            },
        ) => m1 == m2 && expr_eq_ignore_span(&c1.node, &c2.node),
        (
            Stmt::Assert { cond: c1, msg: m1 },
            Stmt::Assert { cond: c2, msg: m2 },
        ) => m1 == m2 && expr_eq_ignore_span(&c1.node, &c2.node),
        (Stmt::Print(xs), Stmt::Print(ys)) | (Stmt::Log(xs), Stmt::Log(ys)) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys.iter())
                    .all(|(x, y)| expr_eq_ignore_span(&x.node, &y.node))
        }
        (Stmt::Output(e1), Stmt::Output(e2))
        | (Stmt::Yield(e1), Stmt::Yield(e2))
        | (Stmt::StepRound { round: e1 }, Stmt::StepRound { round: e2 })
        | (Stmt::Expr(e1), Stmt::Expr(e2)) => expr_eq_ignore_span(&e1.node, &e2.node),
        (
            Stmt::Deliver { party: p1, msg: m1 },
            Stmt::Deliver { party: p2, msg: m2 },
        ) => p1 == p2 && expr_eq_ignore_span(&m1.node, &m2.node),
        (Stmt::Leak(a1), Stmt::Leak(a2)) | (Stmt::Plot { args: a1 }, Stmt::Plot { args: a2 }) => {
            a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2.iter())
                    .all(|(x, y)| call_arg_eq_ignore_span(x, y))
        }
        (
            Stmt::Send { msg: m1, to: t1 },
            Stmt::Send { msg: m2, to: t2 },
        ) => t1 == t2 && expr_eq_ignore_span(&m1.node, &m2.node),
        (Stmt::Return(e1), Stmt::Return(e2)) | (Stmt::Break(e1), Stmt::Break(e2)) => {
            match (e1, e2) {
                (Some(x), Some(y)) => expr_eq_ignore_span(&x.node, &y.node),
                (None, None) => true,
                _ => false,
            }
        }
        (Stmt::Abort(m1), Stmt::Abort(m2)) => m1 == m2,
        (Stmt::Continue, Stmt::Continue) => true,
        (
            Stmt::For {
                var: v1,
                iter: i1,
                body: b1,
            },
            Stmt::For {
                var: v2,
                iter: i2,
                body: b2,
            },
        ) => {
            pattern_eq_ignore_span(v1, v2)
                && expr_eq_ignore_span(&i1.node, &i2.node)
                && stmts_eq_ignore_span(b1, b2)
        }
        (
            Stmt::While {
                cond: c1,
                expected_iters: e1,
                body: b1,
            },
            Stmt::While {
                cond: c2,
                expected_iters: e2,
                body: b2,
            },
        ) => {
            expr_eq_ignore_span(&c1.node, &c2.node)
                && match (e1, e2) {
                    (Some(x), Some(y)) => expr_eq_ignore_span(&x.node, &y.node),
                    (None, None) => true,
                    _ => false,
                }
                && stmts_eq_ignore_span(b1, b2)
        }
        (Stmt::Loop { body: b1 }, Stmt::Loop { body: b2 }) => stmts_eq_ignore_span(b1, b2),
        (
            Stmt::If {
                cond: c1,
                then_branch: t1,
                else_branch: e1,
            },
            Stmt::If {
                cond: c2,
                then_branch: t2,
                else_branch: e2,
            },
        ) => {
            expr_eq_ignore_span(&c1.node, &c2.node)
                && stmts_eq_ignore_span(t1, t2)
                && match (e1, e2) {
                    (Some(x), Some(y)) => stmts_eq_ignore_span(x, y),
                    (None, None) => true,
                    _ => false,
                }
        }
        (
            Stmt::Match {
                scrutinee: s1,
                arms: a1,
            },
            Stmt::Match {
                scrutinee: s2,
                arms: a2,
            },
        ) => {
            expr_eq_ignore_span(&s1.node, &s2.node)
                && a1.len() == a2.len()
                && a1.iter().zip(a2.iter()).all(|((p1, b1), (p2, b2))| {
                    pattern_eq_ignore_span(p1, p2) && stmts_eq_ignore_span(b1, b2)
                })
        }
        (
            Stmt::Time {
                expr: e1,
                iters: i1,
                device: d1,
            },
            Stmt::Time {
                expr: e2,
                iters: i2,
                device: d2,
            },
        ) => {
            expr_eq_ignore_span(&e1.node, &e2.node)
                && match (i1, i2) {
                    (Some(x), Some(y)) => expr_eq_ignore_span(&x.node, &y.node),
                    (None, None) => true,
                    _ => false,
                }
                && d1 == d2
        }
        (
            Stmt::BigO {
                target: t1,
                vary: v1,
            },
            Stmt::BigO {
                target: t2,
                vary: v2,
            },
        ) => {
            expr_eq_ignore_span(&t1.node, &t2.node)
                && v1.len() == v2.len()
                && v1
                    .iter()
                    .zip(v2.iter())
                    .all(|((k1, e1), (k2, e2))| k1 == k2 && expr_eq_ignore_span(&e1.node, &e2.node))
        }
        _ => false,
    }
}

pub(crate) fn stmts_eq_ignore_span(a: &[Spanned<Stmt>], b: &[Spanned<Stmt>]) -> bool {
    a.len() == b.len()
        && a.iter()
            .zip(b.iter())
            .all(|(x, y)| stmt_eq_ignore_span(&x.node, &y.node))
}

/// Extract `(real_body, ideal_body)` from an assumption's nested `games`, failing closed
/// on duplicate game names (case-insensitively, e.g. `Real` + `real` or two `Real` games — Opus R2-2).
pub(crate) fn extract_assumption_real_ideal<'a>(
    games: &'a [Spanned<TopDecl>],
) -> Result<(Option<&'a [Spanned<Stmt>]>, Option<&'a [Spanned<Stmt>]>), String> {
    let mut seen_names: BTreeSet<String> = BTreeSet::new();
    let mut real_body = None;
    let mut ideal_body = None;
    for g in games {
        if let TopDecl::Game { name, body, .. } = &g.node {
            let low = name.to_ascii_lowercase();
            if !seen_names.insert(low.clone()) {
                return Err(format!(
                    "assumption declares duplicate game `{name}` (case-insensitive collision)"
                ));
            }
            if low == "real" {
                real_body = Some(body.as_slice());
            } else if low == "ideal" {
                ideal_body = Some(body.as_slice());
            }
        }
    }
    Ok((real_body, ideal_body))
}

/// G1: Reject any local `assumption <Name>` that shadows a stdlib assumption (e.g. `DDH`, `PRF`,
/// `PRP`, `CDH`, etc.) unless its `Real` and `Ideal` games are span-free structurally equivalent
/// to the canonical stdlib definition.
pub(crate) fn check_no_invalid_stdlib_assumption_shadowing(
    decls: &[&Spanned<TopDecl>],
    referenced_assump: &str,
) -> Result<(), String> {
    let want_norm = normalize_assumption_name(referenced_assump);
    for d in decls {
        if let TopDecl::Assumption {
            name, body, games, ..
        } = &d.node
        {
            if normalize_assumption_name(name) != want_norm {
                continue;
            }
            let Some(std_spec) = lookup_std_assumption(&want_norm) else {
                // Non-stdlib assumption base shadowing a built-in slice primitive (e.g. `BlockCipher`):
                return Err(format!(
                    "local assumption `{name}` shadows built-in assumption `{referenced_assump}`"
                ));
            };
            let std_ast = parse(std_spec.source).map_err(|e| {
                format!("failed to parse std.assump.{}: {e:?}", std_spec.name)
            })?;
            let std_decl = std_ast.items.iter().find_map(|it| match &it.node {
                TopDecl::Assumption {
                    body: sb,
                    games: sg,
                    ..
                } => Some((sb.as_slice(), sg.as_slice())),
                _ => None,
            });
            let Some((std_body, std_games)) = std_decl else {
                return Err(format!(
                    "local assumption `{name}` shadows stdlib `{}`",
                    std_spec.name
                ));
            };
            if !stmts_eq_ignore_span(body, std_body) || games.len() != std_games.len() {
                return Err(format!(
                    "local assumption `{name}` shadows stdlib `{}` with non-canonical definition",
                    std_spec.name
                ));
            }
            let (loc_real, loc_ideal) = extract_assumption_real_ideal(games)?;
            let (std_real, std_ideal) = extract_assumption_real_ideal(std_games)?;
            let matches_canonical = match ((loc_real, std_real), (loc_ideal, std_ideal)) {
                ((Some(lr), Some(sr)), (Some(li), Some(si))) => {
                    stmts_eq_ignore_span(lr, sr) && stmts_eq_ignore_span(li, si)
                }
                ((None, None), (None, None)) => stmts_eq_ignore_span(body, std_body),
                _ => false,
            };
            if !matches_canonical {
                return Err(format!(
                    "local assumption `{name}` shadows stdlib `{}` with non-canonical Real/Ideal games",
                    std_spec.name
                ));
            }
        }
    }
    Ok(())
}

/// G1: Reject any local `game <Notion>` that shadows a stdlib security notion (e.g. `IND_CPA`,
/// `EUF_CMA`) with a non-canonical game body.
pub(crate) fn check_no_invalid_stdlib_notion_shadowing(
    decls: &[&Spanned<TopDecl>],
    referenced_notion: &str,
) -> Result<(), String> {
    let want_norm = normalize_assumption_name(referenced_notion);
    let Some(std_spec) = lookup_std_notion(&want_norm) else {
        return Ok(());
    };
    let std_ast = parse(std_spec.source)
        .map_err(|e| format!("failed to parse std.notions.{}: {e:?}", std_spec.name))?;
    let std_body = std_ast.items.iter().find_map(|it| match &it.node {
        TopDecl::Game { body, .. } => Some(body.as_slice()),
        _ => None,
    });
    for d in decls {
        if let TopDecl::Game { name, body, .. } = &d.node {
            if normalize_assumption_name(name) == want_norm {
                let matches = std_body.is_some_and(|sb| stmts_eq_ignore_span(body, sb));
                if !matches {
                    return Err(format!(
                        "local game `{name}` shadows stdlib notion `{}` with non-canonical definition",
                        std_spec.name
                    ));
                }
            }
        }
    }
    Ok(())
}

/// AUD-KRN-01: Extract `@roles(...)` key-value bindings (e.g. `@roles(msg="m", pk="pk")`)
/// from an attribute list.
pub(crate) fn extract_roles_map(attrs: &[proofoven_syntax::Attr]) -> BTreeMap<String, String> {
    let mut roles = BTreeMap::new();
    for attr in attrs {
        if attr.name == "roles" {
            for arg in &attr.args {
                if let Some(role_key) = &arg.name {
                    let val = match &arg.value.node {
                        Expr::Str(s) => Some(s.clone()),
                        Expr::Ident(s) => Some(s.clone()),
                        _ => None,
                    };
                    if let Some(v) = val {
                        roles.insert(role_key.clone(), v);
                    }
                }
            }
        }
    }
    roles
}

/// AUD-KRN-01: Order call arguments against formal parameter names (honoring named arguments
/// like `f(pt = k, key = m)` and rejecting duplicate or unknown named arguments).
pub(crate) fn bind_call_args_by_names<'a>(
    args: &'a [CallArg],
    param_names: &[&str],
) -> Result<Vec<&'a Spanned<Expr>>, String> {
    if args.len() != param_names.len() {
        return Err(format!(
            "arity mismatch: expected {} args, got {}",
            param_names.len(),
            args.len()
        ));
    }
    let has_named = args.iter().any(|a| a.name.is_some());
    if !has_named {
        return Ok(args.iter().map(|a| &a.value).collect());
    }
    let mut slots: Vec<Option<&'a Spanned<Expr>>> = vec![None; param_names.len()];
    let mut next_pos = 0usize;
    for arg in args {
        if let Some(name) = &arg.name {
            let Some(pos) = param_names.iter().position(|p| p == name) else {
                return Err(format!(
                    "unknown named argument `{name}` (expected one of [{}])",
                    param_names.join(", ")
                ));
            };
            if slots[pos].is_some() {
                return Err(format!("duplicate argument for parameter `{name}`"));
            }
            slots[pos] = Some(&arg.value);
        } else {
            while next_pos < slots.len() && slots[next_pos].is_some() {
                next_pos += 1;
            }
            if next_pos >= slots.len() {
                return Err("too many positional arguments".to_string());
            }
            slots[next_pos] = Some(&arg.value);
            next_pos += 1;
        }
    }
    slots
        .into_iter()
        .enumerate()
        .map(|(i, opt)| opt.ok_or_else(|| format!("missing argument for parameter `{}`", param_names[i])))
        .collect()
}

struct SchemeMethodsV3<'a> {
    keygen_name: String,
    encrypt_name: String,
    decrypt_name: String,
    keygen: FnDeclRef<'a>,
    encrypt: FnDeclRef<'a>,
    decrypt: FnDeclRef<'a>,
    encrypt_roles: BTreeMap<String, String>,
    decrypt_roles: BTreeMap<String, String>,
}

/// RT3-1-2: Resolve a scheme method's canonical role (`keygen` / `encrypt` / `decrypt`)
/// matching Stage 1 `proofoven_ir::schemes::canonical_method_role`, PKE aliases
/// (`dec`, `decipher`, `open`, `enc`, `encipher`, `gen`), and explicit `@roles(...)` overrides.
fn resolve_pke_method_role(
    method_name: &str,
    scheme_roles: &BTreeMap<String, String>,
    method_roles: &BTreeMap<String, String>,
) -> Option<&'static str> {
    // 1. Method-level explicit `@roles(role = "decrypt")` or `@roles(method = "decrypt")`
    for key in ["role", "method"] {
        if let Some(val) = method_roles.get(key) {
            if let Some(canon) = proofoven_ir::schemes::canonical_method_role(val.as_str()) {
                return Some(canon);
            }
            match val.as_str() {
                "decipher" | "open" => return Some("decrypt"),
                "encipher" => return Some("encrypt"),
                _ => {}
            }
        }
    }
    // 2. Scheme-level explicit `@roles(keygen = "...", encrypt = "...", decrypt = "...")`
    for role in ["keygen", "encrypt", "decrypt"] {
        if scheme_roles.get(role).map(String::as_str) == Some(method_name) {
            return Some(role);
        }
    }
    // 3. Canonical Stage 1 IR method role aliases (`keygen`/`gen`, `encrypt`/`enc`, `decrypt`/`dec`)
    if let Some(canon) = proofoven_ir::schemes::canonical_method_role(method_name) {
        return Some(canon);
    }
    // 4. Extended PKE aliases (`decipher`, `open`, `encipher`)
    match method_name {
        "decipher" | "open" => Some("decrypt"),
        "encipher" => Some("encrypt"),
        _ => None,
    }
}

fn find_scheme_methods<'a>(
    decls: &[&'a Spanned<TopDecl>],
    scheme_name: &str,
) -> Result<SchemeMethodsV3<'a>, String> {
    let scheme_decl = decls.iter().find_map(|d| match &d.node {
        TopDecl::Scheme {
            attrs, name, body, ..
        } if name == scheme_name => Some((attrs.as_slice(), body.as_slice())),
        _ => None,
    });
    let Some((scheme_attrs, body)) = scheme_decl else {
        return Err(format!("scheme `{scheme_name}` not found in module AST"));
    };

    let scheme_roles = extract_roles_map(scheme_attrs);
    let mut encrypt_roles = scheme_roles.clone();
    let mut decrypt_roles = scheme_roles.clone();
    let mut keygen_name = String::new();
    let mut encrypt_name = String::new();
    let mut decrypt_name = String::new();
    let mut keygen = None;
    let mut encrypt = None;
    let mut decrypt = None;
    for item in body {
        if let TopDecl::Fn {
            attrs,
            name,
            params,
            body,
            ..
        } = &item.node
        {
            let method_roles = extract_roles_map(attrs);
            let fn_ref = FnDeclRef {
                params: params.as_slice(),
                body: body.as_slice(),
            };
            match resolve_pke_method_role(name.as_str(), &scheme_roles, &method_roles) {
                Some("keygen") => {
                    if keygen.is_some() {
                        return Err(format!(
                            "scheme `{scheme_name}` defines duplicate `keygen` method (`{name}`)"
                        ));
                    }
                    keygen_name = name.clone();
                    keygen = Some(fn_ref);
                }
                Some("encrypt") => {
                    if encrypt.is_some() {
                        return Err(format!(
                            "scheme `{scheme_name}` defines duplicate `encrypt` method (`{name}`)"
                        ));
                    }
                    for (k, v) in &method_roles {
                        encrypt_roles.insert(k.clone(), v.clone());
                    }
                    encrypt_name = name.clone();
                    encrypt = Some(fn_ref);
                }
                Some("decrypt") => {
                    if decrypt.is_some() {
                        return Err(format!(
                            "scheme `{scheme_name}` defines duplicate `decrypt` method (`{name}`)"
                        ));
                    }
                    for (k, v) in &method_roles {
                        decrypt_roles.insert(k.clone(), v.clone());
                    }
                    decrypt_name = name.clone();
                    decrypt = Some(fn_ref);
                }
                _ => {}
            }
        }
    }

    let kg = keygen.ok_or_else(|| format!("scheme `{scheme_name}` missing `keygen` method"))?;
    let enc = encrypt.ok_or_else(|| format!("scheme `{scheme_name}` missing `encrypt` method"))?;
    let dec = decrypt.ok_or_else(|| {
        format!(
            "scheme `{scheme_name}` missing `decrypt` method (mandatory for PKE CoreV3 certification)"
        )
    })?;
    Ok(SchemeMethodsV3 {
        keygen_name,
        encrypt_name,
        decrypt_name,
        keygen: kg,
        encrypt: enc,
        decrypt: dec,
        encrypt_roles,
        decrypt_roles,
    })
}

fn find_reduction_distinguish<'a>(
    decls: &[&'a Spanned<TopDecl>],
    reduction_name: &str,
) -> Result<(String, Option<String>, FnDeclRef<'a>), String> {
    let red = decls.iter().find_map(|d| match &d.node {
        TopDecl::Reduction {
            name,
            params,
            assumption,
            body,
            methods,
            ..
        } if name == reduction_name => Some((
            params.as_slice(),
            assumption
                .as_ref()
                .map(|a| proofoven_prover::bound_algebra::format_expr_compact(&a.node)),
            body.as_slice(),
            methods.as_slice(),
        )),
        _ => None,
    });
    let Some((red_params, red_assumption, red_body, methods)) = red else {
        return Err(format!(
            "reduction `{reduction_name}` not found in module AST"
        ));
    };

    let adv_param = red_params
        .first()
        .map(|p| p.name.clone())
        .unwrap_or_else(|| "A".to_string());

    for item in methods {
        if let TopDecl::Fn {
            name, params, body, ..
        } = &item.node
        {
            if name == "distinguish" {
                return Ok((
                    adv_param,
                    red_assumption,
                    FnDeclRef {
                        params: params.as_slice(),
                        body: body.as_slice(),
                    },
                ));
            }
        }
    }

    if !red_body.is_empty() {
        return Ok((
            adv_param,
            red_assumption,
            FnDeclRef {
                params: red_params,
                body: red_body,
            },
        ));
    }

    Err(format!(
        "reduction `{reduction_name}` has neither a `distinguish` method nor a body"
    ))
}

fn parse_assumption_base_and_group(assumption_name: &str) -> (String, Option<String>) {
    let trimmed = assumption_name.trim();
    if let Some((base, rest)) = trimmed.split_once('(') {
        let group = rest
            .strip_suffix(')')
            .unwrap_or(rest)
            .split(',')
            .next()
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(ToOwned::to_owned);
        (base.trim().to_string(), group)
    } else {
        (trimmed.to_string(), None)
    }
}

fn is_supported_prime_order_algebra_bound(bound: &str) -> bool {
    let base = bound.split('(').next().unwrap_or(bound).trim();
    matches!(
        base,
        "PrimeOrderGroup" | "CyclicGroup" | "EllipticCurve" | "PrimeOrderCyclicGroup"
    )
}

fn find_algebra_and_trusted_instance(
    decls: &[&Spanned<TopDecl>],
    source: &str,
    theorem_name: &str,
    preferred_group: Option<&str>,
) -> Result<(String, Option<String>), String> {
    let mut group_name = preferred_group.map(ToOwned::to_owned);
    let mut algebra_bound = "PrimeOrderGroup".to_string();
    let mut found_algebra = false;

    for d in decls {
        if let TopDecl::Algebra { name, bounds, .. } = &d.node {
            let matches_pref = preferred_group.map_or(true, |g| g == name);
            if matches_pref {
                found_algebra = true;
                group_name = Some(name.clone());
                if let Some(first_bound) = bounds.first() {
                    // DEEP-KRN-08: Reject non-prime-order algebras like `Z_p_star` where DDH is broken.
                    if !is_supported_prime_order_algebra_bound(first_bound) {
                        return Err(format!(
                            "algebra `{name}` declares unsupported group bound `{first_bound}` for CoreV3 DDH (requires PrimeOrderGroup)"
                        ));
                    }
                    let base_bound = first_bound
                        .split('(')
                        .next()
                        .unwrap_or(first_bound)
                        .trim();
                    if !base_bound.is_empty() {
                        algebra_bound = base_bound.to_string();
                    }
                }
                break;
            }
        }
    }
    if let Some(pref) = preferred_group {
        if !found_algebra {
            return Err(format!(
                "algebra `{pref}` referenced by DDH({pref}) is not declared in theorem scope"
            ));
        }
    }
    let group_name = group_name.unwrap_or_else(|| "G".to_string());

    let refine_stmts = find_refine_stmts_checked(decls, theorem_name)?;

    let trusted_instance = match refine_stmts {
        Some(stmts) => {
            let profile = RefineProfile::from_refine_stmts(stmts, source);
            let group_key = proofoven_ir::assumptions::normalize_ident_key(&group_name);
            let raw_val = profile
                .explicit_algebraic_params
                .get(&group_key)
                .cloned()
                .or_else(|| profile.explicit_params.get(&group_name).cloned())
                .or_else(|| profile.group_param.clone());
            match raw_val {
                Some(raw) if !raw.trim().is_empty() => {
                    let cleaned = raw.trim();
                    let candidate = format!("{cleaned} satisfies {algebra_bound}");
                    // EXT-GW5-130: Delegate directly to certcheck's single-source-of-truth validator.
                    proofoven_certcheck::core_v3::validate_trusted_instance_v3(&candidate)
                        .map_err(|err| {
                            format!(
                                "invalid group parameter `{group_name} = {cleaned}` in refine block: {err}"
                            )
                        })?;
                    Some(candidate)
                }
                _ => None,
            }
        }
        None => None,
    };

    Ok((group_name, trusted_instance))
}

fn extract_claim_from_ast(
    decls: &[&Spanned<TopDecl>],
    theorem_name: &str,
) -> Option<SchemeNotionClaimInfo> {
    for d in decls {
        if let TopDecl::Theorem {
            name,
            headers,
            proof,
            ..
        } = &d.node
        {
            if name != theorem_name {
                continue;
            }
            let claim_expr = headers.claim.as_ref()?;
            let Expr::Binary {
                op: BinOp::IsNotion,
                lhs,
                rhs,
            } = &claim_expr.node
            else {
                return None;
            };
            let Expr::Ident(scheme_name) = &lhs.node else {
                return None;
            };
            let Expr::Ident(notion_name) = &rhs.node else {
                return None;
            };
            for item in proof {
                if let proofoven_syntax::ProofItem::ByStrategy(strat) = &item.node {
                    if strat.kind == "reduce" {
                        let assumption_name = strat
                            .args
                            .first()
                            .map(|e| proofoven_prover::bound_algebra::format_expr_compact(&e.node))
                            .unwrap_or_else(|| "DDH(G)".to_string());
                        let reduction_name = strat
                            .args
                            .get(1)
                            .map(|e| proofoven_prover::bound_algebra::format_expr_compact(&e.node))
                            .unwrap_or_default();
                        if !reduction_name.is_empty() {
                            let assumptions = headers
                                .assuming
                                .iter()
                                .map(|e| proofoven_prover::bound_algebra::format_expr_compact(&e.node))
                                .collect();
                            let claimed_bound = headers
                                .bound
                                .as_ref()
                                .map(|e| proofoven_prover::bound_algebra::format_expr_compact(&e.node))
                                .unwrap_or_default();
                            return Some(SchemeNotionClaimInfo {
                                scheme_name: scheme_name.clone(),
                                notion_name: notion_name.clone(),
                                assumption_name,
                                reduction_name,
                                assumptions,
                                has_bad_event_hop: false,
                                is_hybrid_kem_dem: false,
                                claimed_bound,
                            });
                        }
                    }
                }
            }
        }
    }
    None
}

/// Faithful AST -> `CoreV3` lowerer with lexical scoping, type tracking, adversary
/// state threading, and zero silent drops of unsupported operations.
struct CoreV3Lowerer {
    stmts: Vec<CoreStmt>,
    env_types: CoreTypeEnv,
    used_names: BTreeSet<String>,
    group_name: String,
    adv_state: CoreExpr,
    state_counter: usize,
    tmp_counter: usize,
    cost: ReductionCostCounters,
}

impl CoreV3Lowerer {
    fn new(group_name: String) -> Self {
        Self {
            stmts: Vec::new(),
            env_types: CoreTypeEnv::new(),
            used_names: BTreeSet::new(),
            group_name,
            adv_state: CoreExpr::AdvInit,
            state_counter: 0,
            tmp_counter: 0,
            cost: ReductionCostCounters::default(),
        }
    }

    fn alloc_name(&mut self, desired: &str) -> String {
        if !desired.is_empty() && !self.used_names.contains(desired) {
            self.used_names.insert(desired.to_string());
            return desired.to_string();
        }
        let base = if desired.is_empty() { "v" } else { desired };
        let mut idx = 1usize;
        loop {
            let cand = format!("{base}_{idx}");
            if !self.used_names.contains(&cand) {
                self.used_names.insert(cand.clone());
                return cand;
            }
            idx += 1;
        }
    }

    fn alloc_state(&mut self) -> String {
        loop {
            self.state_counter += 1;
            let cand = format!("st_{}", self.state_counter);
            if !self.used_names.contains(&cand) {
                self.used_names.insert(cand.clone());
                return cand;
            }
        }
    }

    fn alloc_tmp(&mut self, prefix: &str) -> String {
        loop {
            let cand = format!("__{prefix}_{}", self.tmp_counter);
            self.tmp_counter += 1;
            if !self.used_names.contains(&cand) {
                self.used_names.insert(cand.clone());
                return cand;
            }
        }
    }

    fn lower_expr(
        &mut self,
        expr: &Expr,
        scope: &BTreeMap<String, CoreExpr>,
        ddh_exp_mode: bool,
        count_ops: bool,
    ) -> CoreExpr {
        match expr {
            // AUD-V3-01: NEVER fall back to `CoreExpr::Var(name)` on an unbound identifier!
            // That previously let module-level `const sk = 7` be captured by `keygen`'s secret `sk`.
            Expr::Ident(name) => scope.get(name).cloned().unwrap_or_else(|| {
                CoreExpr::WrongOp {
                    tag: format!("unbound_ident:{name}"),
                    args: Vec::new(),
                }
            }),
            Expr::Bool(b) => CoreExpr::BoolLit(*b),
            Expr::Int(n) if *n >= 0 => CoreExpr::NatLit(*n as u64),
            Expr::Int(n) => CoreExpr::WrongOp {
                tag: format!("neg_int:{n}"),
                args: Vec::new(),
            },
            Expr::Field { base, field } => {
                if let Expr::Ident(obj) = &base.node {
                    if obj == &self.group_name && field == "g" {
                        return CoreExpr::GGen;
                    }
                }
                let lowered_base = self.lower_expr(&base.node, scope, ddh_exp_mode, count_ops);
                match field.as_str() {
                    "0" => CoreExpr::Fst(Box::new(lowered_base)),
                    "1" => CoreExpr::Snd(Box::new(lowered_base)),
                    _ => CoreExpr::WrongOp {
                        tag: format!("field:{field}"),
                        args: vec![lowered_base],
                    },
                }
            }
            Expr::Unary { op, expr: inner } => {
                let lowered = self.lower_expr(&inner.node, scope, ddh_exp_mode, count_ops);
                match op {
                    UnaryOp::Inv => {
                        if count_ops {
                            self.cost.group_invs += 1;
                        }
                        CoreExpr::GInv(Box::new(lowered))
                    }
                    other => CoreExpr::WrongOp {
                        tag: format!("unary:{other:?}"),
                        args: vec![lowered],
                    },
                }
            }
            Expr::Binary { op, lhs, rhs } => {
                let l = self.lower_expr(&lhs.node, scope, ddh_exp_mode, count_ops);
                let r = self.lower_expr(&rhs.node, scope, ddh_exp_mode, count_ops);
                match op {
                    BinOp::Pow => {
                        if ddh_exp_mode && matches!(l, CoreExpr::GGen) {
                            CoreExpr::GExp(Box::new(r))
                        } else {
                            if count_ops {
                                self.cost.group_pows += 1;
                            }
                            CoreExpr::GPow(Box::new(l), Box::new(r))
                        }
                    }
                    BinOp::Mul => {
                        let tl = infer_expr_type(&self.env_types, &l);
                        let tr = infer_expr_type(&self.env_types, &r);
                        if tl == Some(CoreType::Scalar) && tr == Some(CoreType::Scalar) {
                            CoreExpr::NatMul(Box::new(l), Box::new(r))
                        } else {
                            if count_ops {
                                self.cost.group_muls += 1;
                            }
                            CoreExpr::GMul(Box::new(l), Box::new(r))
                        }
                    }
                    BinOp::Add => CoreExpr::NatAdd(Box::new(l), Box::new(r)),
                    BinOp::Eq => {
                        let tl = infer_expr_type(&self.env_types, &l);
                        let tr = infer_expr_type(&self.env_types, &r);
                        if tl == Some(CoreType::Group) || tr == Some(CoreType::Group) {
                            CoreExpr::EqGroup(Box::new(l), Box::new(r))
                        } else {
                            CoreExpr::EqBool(Box::new(l), Box::new(r))
                        }
                    }
                    other => CoreExpr::WrongOp {
                        tag: format!("binop:{other:?}"),
                        args: vec![l, r],
                    },
                }
            }
            Expr::Tuple(elems) => {
                if elems.len() == 2 {
                    let a = self.lower_expr(&elems[0].node, scope, ddh_exp_mode, count_ops);
                    let b = self.lower_expr(&elems[1].node, scope, ddh_exp_mode, count_ops);
                    CoreExpr::Pair(Box::new(a), Box::new(b))
                } else {
                    let args = elems
                        .iter()
                        .map(|e| self.lower_expr(&e.node, scope, ddh_exp_mode, count_ops))
                        .collect();
                    CoreExpr::WrongOp {
                        tag: format!("tuple:{}", elems.len()),
                        args,
                    }
                }
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                let c = self.lower_expr(&cond.node, scope, ddh_exp_mode, count_ops);
                let t = self.lower_expr(&then_expr.node, scope, ddh_exp_mode, count_ops);
                let f = self.lower_expr(&else_expr.node, scope, ddh_exp_mode, count_ops);
                CoreExpr::Ite(Box::new(c), Box::new(t), Box::new(f))
            }
            _ => CoreExpr::WrongOp {
                tag: "unsupported_expr".to_string(),
                args: Vec::new(),
            },
        }
    }

    fn bind_pattern(
        &mut self,
        pattern: &Pattern,
        val_expr: CoreExpr,
        scope: &mut BTreeMap<String, CoreExpr>,
    ) -> Result<(), String> {
        match pattern {
            Pattern::Ident(raw) => {
                let var = self.alloc_name(raw);
                if let Some(ty) = infer_expr_type(&self.env_types, &val_expr) {
                    self.env_types.bind(var.clone(), ty);
                }
                self.stmts.push(CoreStmt::LetBind {
                    var: var.clone(),
                    expr: val_expr,
                });
                scope.insert(raw.clone(), CoreExpr::Var(var));
                Ok(())
            }
            Pattern::Tuple(pats) if pats.len() == 2 => {
                let holder = match &val_expr {
                    CoreExpr::Var(v) => CoreExpr::Var(v.clone()),
                    _ => {
                        let tmp = self.alloc_tmp("tuple");
                        if let Some(ty) = infer_expr_type(&self.env_types, &val_expr) {
                            self.env_types.bind(tmp.clone(), ty);
                        }
                        self.stmts.push(CoreStmt::LetBind {
                            var: tmp.clone(),
                            expr: val_expr,
                        });
                        CoreExpr::Var(tmp)
                    }
                };
                self.bind_pattern(&pats[0], CoreExpr::Fst(Box::new(holder.clone())), scope)?;
                self.bind_pattern(&pats[1], CoreExpr::Snd(Box::new(holder)), scope)?;
                Ok(())
            }
            Pattern::Wildcard => Ok(()),
            other => Err(format!("unsupported binding pattern in CoreV3: {other:?}")),
        }
    }

    fn lower_sample_dist(&self, dist: &Expr) -> Result<CoreType, String> {
        match dist {
            Expr::Ident(name) if name == "Bool" => Ok(CoreType::Bool),
            Expr::Ident(name) if name == "Scalar" || name == "Z_q" => Ok(CoreType::Scalar),
            Expr::Field { base, field } => {
                if let Expr::Ident(obj) = &base.node {
                    if (obj == &self.group_name || obj == "G") && field == "Scalar" {
                        return Ok(CoreType::Scalar);
                    }
                }
                Err(format!(
                    "unsupported sample distribution field `{field}` in CoreV3"
                ))
            }
            other => Err(format!(
                "unsupported sample distribution in CoreV3: {other:?}"
            )),
        }
    }

    fn lower_adv_choose(
        &mut self,
        pattern: &Pattern,
        args: &[CallArg],
        scope: &mut BTreeMap<String, CoreExpr>,
        ddh_exp_mode: bool,
        count_ops: bool,
    ) -> Result<(), String> {
        if args.len() != 1 {
            return Err(format!(
                "A.choose expects 1 argument, found {}",
                args.len()
            ));
        }
        let Pattern::Tuple(pats) = pattern else {
            return Err(format!(
                "A.choose result must bind a 2-tuple `(m0, m1)`, found {pattern:?}"
            ));
        };
        if pats.len() != 2 {
            return Err(format!(
                "A.choose result must bind 2 messages, found {}",
                pats.len()
            ));
        }
        let (Pattern::Ident(m0_raw), Pattern::Ident(m1_raw)) = (&pats[0], &pats[1]) else {
            return Err("A.choose binders must be identifiers".to_string());
        };
        let arg = self.lower_expr(&args[0].value.node, scope, ddh_exp_mode, count_ops);
        let m0 = self.alloc_name(m0_raw);
        let m1 = self.alloc_name(m1_raw);
        let st_out = self.alloc_state();
        let st_in = self.adv_state.clone();
        self.stmts.push(CoreStmt::AdvChoose {
            m0: m0.clone(),
            m1: m1.clone(),
            st_out: st_out.clone(),
            st_in,
            arg,
        });
        self.adv_state = CoreExpr::Var(st_out.clone());
        self.env_types.bind(m0.clone(), CoreType::Group);
        self.env_types.bind(m1.clone(), CoreType::Group);
        self.env_types.bind(st_out, CoreType::State);
        scope.insert(m0_raw.clone(), CoreExpr::Var(m0));
        scope.insert(m1_raw.clone(), CoreExpr::Var(m1));
        if count_ops {
            self.cost.choose_calls += 1;
        }
        Ok(())
    }

    fn lower_adv_guess(
        &mut self,
        pattern: &Pattern,
        args: &[CallArg],
        scope: &mut BTreeMap<String, CoreExpr>,
        ddh_exp_mode: bool,
        count_ops: bool,
    ) -> Result<(), String> {
        let Pattern::Ident(out_raw) = pattern else {
            return Err(format!(
                "A.guess result must bind an identifier, found {pattern:?}"
            ));
        };
        let (c1, c2) = if args.len() == 2 {
            let e1 = self.lower_expr(&args[0].value.node, scope, ddh_exp_mode, count_ops);
            let e2 = self.lower_expr(&args[1].value.node, scope, ddh_exp_mode, count_ops);
            (e1, e2)
        } else if args.len() == 1 {
            match &args[0].value.node {
                Expr::Tuple(elems) if elems.len() == 2 => {
                    let e1 = self.lower_expr(&elems[0].node, scope, ddh_exp_mode, count_ops);
                    let e2 = self.lower_expr(&elems[1].node, scope, ddh_exp_mode, count_ops);
                    (e1, e2)
                }
                other => {
                    let lowered = self.lower_expr(other, scope, ddh_exp_mode, count_ops);
                    match lowered {
                        CoreExpr::Pair(a, b) => (*a, *b),
                        non_pair => (
                            CoreExpr::Fst(Box::new(non_pair.clone())),
                            CoreExpr::Snd(Box::new(non_pair)),
                        ),
                    }
                }
            }
        } else {
            return Err(format!(
                "A.guess expects 1 ciphertext pair or 2 group elements, found {} args",
                args.len()
            ));
        };

        let out = self.alloc_name(out_raw);
        let st_out = self.alloc_state();
        let st_in = self.adv_state.clone();
        self.stmts.push(CoreStmt::AdvGuess {
            out: out.clone(),
            st_out: st_out.clone(),
            st_in,
            c1,
            c2,
        });
        self.adv_state = CoreExpr::Var(st_out.clone());
        self.env_types.bind(out.clone(), CoreType::Bool);
        self.env_types.bind(st_out, CoreType::State);
        scope.insert(out_raw.clone(), CoreExpr::Var(out));
        if count_ops {
            self.cost.guess_calls += 1;
        }
        Ok(())
    }

    fn inline_pure_fn(
        &mut self,
        fn_ref: FnDeclRef<'_>,
        arg_exprs: Vec<CoreExpr>,
        adv_param: Option<&str>,
        ddh_exp_mode: bool,
        count_ops: bool,
    ) -> Result<CoreExpr, String> {
        if fn_ref.params.len() != arg_exprs.len() {
            return Err(format!(
                "arity mismatch when inlining function: expected {} args, got {}",
                fn_ref.params.len(),
                arg_exprs.len()
            ));
        }
        let mut child_scope: BTreeMap<String, CoreExpr> = BTreeMap::new();
        for (param, arg) in fn_ref.params.iter().zip(arg_exprs) {
            child_scope.insert(param.name.clone(), arg);
        }

        let mut ret_val: Option<CoreExpr> = None;
        for sp in fn_ref.body {
            if ret_val.is_some() {
                return Err("unreachable statement after return in inlined function".to_string());
            }
            match &sp.node {
                Stmt::Sample { pattern, dist } => {
                    let Pattern::Ident(raw) = pattern else {
                        return Err(format!(
                            "sample pattern must be an identifier, found {pattern:?}"
                        ));
                    };
                    let ty = self.lower_sample_dist(&dist.node)?;
                    let var = self.alloc_name(raw);
                    match ty {
                        CoreType::Scalar => {
                            self.stmts.push(CoreStmt::SampleScalar { var: var.clone() });
                            self.env_types.bind(var.clone(), CoreType::Scalar);
                        }
                        CoreType::Bool => {
                            self.stmts.push(CoreStmt::SampleBool { var: var.clone() });
                            self.env_types.bind(var.clone(), CoreType::Bool);
                        }
                        _ => unreachable!(),
                    }
                    child_scope.insert(raw.clone(), CoreExpr::Var(var));
                }
                Stmt::Assign { pattern, value, .. } => {
                    let expr =
                        self.lower_expr(&value.node, &child_scope, ddh_exp_mode, count_ops);
                    self.bind_pattern(pattern, expr, &mut child_scope)?;
                }
                Stmt::Recv {
                    pattern, source, ..
                } => {
                    let Some(adv) = adv_param else {
                        return Err(format!(
                            "unexpected recv inside scheme method: {:?}",
                            source.node
                        ));
                    };
                    let Expr::Call { callee, args, .. } = &source.node else {
                        return Err(format!(
                            "unsupported recv source in reduction: {:?}",
                            source.node
                        ));
                    };
                    let Expr::Field { base, field } = &callee.node else {
                        return Err(format!(
                            "unsupported recv callee in reduction: {:?}",
                            callee.node
                        ));
                    };
                    let Expr::Ident(obj) = &base.node else {
                        return Err("unsupported recv receiver in reduction".to_string());
                    };
                    if obj != adv {
                        return Err(format!(
                            "unexpected oracle/object `{obj}.{field}` inside reduction (expected adversary `{adv}`)"
                        ));
                    }
                    match field.as_str() {
                        "choose" => {
                            self.lower_adv_choose(
                                pattern,
                                args,
                                &mut child_scope,
                                ddh_exp_mode,
                                count_ops,
                            )?;
                        }
                        "guess" => {
                            self.lower_adv_guess(
                                pattern,
                                args,
                                &mut child_scope,
                                ddh_exp_mode,
                                count_ops,
                            )?;
                        }
                        other => {
                            return Err(format!(
                                "unsupported adversary method `{adv}.{other}` in CoreV3"
                            ));
                        }
                    }
                }
                Stmt::Return(Some(expr)) => {
                    ret_val = Some(self.lower_expr(
                        &expr.node,
                        &child_scope,
                        ddh_exp_mode,
                        count_ops,
                    ));
                }
                Stmt::Return(None) => {
                    return Err("bare `return` without value in inlined function".to_string());
                }
                other => {
                    return Err(format!(
                        "unsupported statement inside inlined function: {other:?}"
                    ));
                }
            }
        }
        ret_val.ok_or_else(|| "inlined function did not end with a `return`".to_string())
    }
}

/// Bind `(pk, m)` arguments to `encrypt` strictly in positional order, failing closed
/// if explicit `@roles(...)` metadata contradicts positional parameter order (`Kimi:RT-1-37`).
fn order_encrypt_args_with_roles(
    encrypt: FnDeclRef<'_>,
    pk_expr: CoreExpr,
    msg_expr: CoreExpr,
    roles: &BTreeMap<String, String>,
) -> Result<Vec<CoreExpr>, String> {
    if encrypt.params.len() != 2 {
        return Err(format!(
            "encrypt expects 2 parameters (pk, m), found {}",
            encrypt.params.len()
        ));
    }
    let p0 = &encrypt.params[0].name;
    let p1 = &encrypt.params[1].name;
    if p0 == p1 {
        return Err(format!("encrypt has duplicate parameter name `{p0}`"));
    }
    let pk_role = roles
        .get("pk")
        .or_else(|| roles.get("key"))
        .or_else(|| roles.get("public_key"));
    let msg_role = roles
        .get("msg")
        .or_else(|| roles.get("m"))
        .or_else(|| roles.get("plaintext"));
    if let Some(r) = pk_role {
        if r != p0 {
            return Err(format!(
                "encrypt @roles(pk=\"{r}\") contradicts positional parameter 0 (`{p0}`)"
            ));
        }
    }
    if let Some(r) = msg_role {
        if r != p1 {
            return Err(format!(
                "encrypt @roles(msg=\"{r}\") contradicts positional parameter 1 (`{p1}`)"
            ));
        }
    }
    Ok(vec![pk_expr, msg_expr])
}

/// Bind `(sk, c)` arguments to `decrypt` strictly in positional order, failing closed
/// if explicit `@roles(...)` metadata contradicts positional parameter order (`Kimi:RT-1-37`).
fn order_decrypt_args_with_roles(
    decrypt: FnDeclRef<'_>,
    sk_expr: CoreExpr,
    ct_expr: CoreExpr,
    roles: &BTreeMap<String, String>,
) -> Result<Vec<CoreExpr>, String> {
    if decrypt.params.len() != 2 {
        return Err(format!(
            "decrypt expects 2 parameters (sk, c), found {}",
            decrypt.params.len()
        ));
    }
    let p0 = &decrypt.params[0].name;
    let p1 = &decrypt.params[1].name;
    if p0 == p1 {
        return Err(format!("decrypt has duplicate parameter name `{p0}`"));
    }
    let sk_role = roles
        .get("sk")
        .or_else(|| roles.get("key"))
        .or_else(|| roles.get("secret_key"));
    let ct_role = roles
        .get("ct")
        .or_else(|| roles.get("c"))
        .or_else(|| roles.get("ciphertext"));
    if let Some(r) = sk_role {
        if r != p0 {
            return Err(format!(
                "decrypt @roles(sk=\"{r}\") contradicts positional parameter 0 (`{p0}`)"
            ));
        }
    }
    if let Some(r) = ct_role {
        if r != p1 {
            return Err(format!(
                "decrypt @roles(ct=\"{r}\") contradicts positional parameter 1 (`{p1}`)"
            ));
        }
    }
    Ok(vec![sk_expr, ct_expr])
}

fn inline_lets_in_core_expr(expr: &CoreExpr, env: &BTreeMap<String, CoreExpr>) -> CoreExpr {
    match expr {
        CoreExpr::Var(v) => env.get(v).cloned().unwrap_or_else(|| expr.clone()),
        CoreExpr::BoolLit(_) | CoreExpr::NatLit(_) | CoreExpr::AdvInit | CoreExpr::GGen => {
            expr.clone()
        }
        CoreExpr::GExp(a) => CoreExpr::GExp(Box::new(inline_lets_in_core_expr(a, env))),
        CoreExpr::GInv(a) => CoreExpr::GInv(Box::new(inline_lets_in_core_expr(a, env))),
        CoreExpr::GMul(a, b) => CoreExpr::GMul(
            Box::new(inline_lets_in_core_expr(a, env)),
            Box::new(inline_lets_in_core_expr(b, env)),
        ),
        CoreExpr::GPow(a, b) => CoreExpr::GPow(
            Box::new(inline_lets_in_core_expr(a, env)),
            Box::new(inline_lets_in_core_expr(b, env)),
        ),
        CoreExpr::NatAdd(a, b) => CoreExpr::NatAdd(
            Box::new(inline_lets_in_core_expr(a, env)),
            Box::new(inline_lets_in_core_expr(b, env)),
        ),
        CoreExpr::NatMul(a, b) => CoreExpr::NatMul(
            Box::new(inline_lets_in_core_expr(a, env)),
            Box::new(inline_lets_in_core_expr(b, env)),
        ),
        CoreExpr::Pair(a, b) => CoreExpr::Pair(
            Box::new(inline_lets_in_core_expr(a, env)),
            Box::new(inline_lets_in_core_expr(b, env)),
        ),
        CoreExpr::Fst(a) => match inline_lets_in_core_expr(a, env) {
            CoreExpr::Pair(x, _) => *x,
            other => CoreExpr::Fst(Box::new(other)),
        },
        CoreExpr::Snd(a) => match inline_lets_in_core_expr(a, env) {
            CoreExpr::Pair(_, y) => *y,
            other => CoreExpr::Snd(Box::new(other)),
        },
        CoreExpr::Ite(c, t, f) => CoreExpr::Ite(
            Box::new(inline_lets_in_core_expr(c, env)),
            Box::new(inline_lets_in_core_expr(t, env)),
            Box::new(inline_lets_in_core_expr(f, env)),
        ),
        CoreExpr::EqBool(a, b) => CoreExpr::EqBool(
            Box::new(inline_lets_in_core_expr(a, env)),
            Box::new(inline_lets_in_core_expr(b, env)),
        ),
        CoreExpr::EqGroup(a, b) => CoreExpr::EqGroup(
            Box::new(inline_lets_in_core_expr(a, env)),
            Box::new(inline_lets_in_core_expr(b, env)),
        ),
        CoreExpr::WrongOp { tag, args } => CoreExpr::WrongOp {
            tag: tag.clone(),
            args: args.iter().map(|a| inline_lets_in_core_expr(a, env)).collect(),
        },
    }
}

fn canonical_scalar_key(expr: &CoreExpr) -> Result<String, String> {
    fn collect_mul_factors(e: &CoreExpr, out: &mut Vec<String>) -> Result<(), String> {
        match e {
            CoreExpr::NatMul(a, b) => {
                collect_mul_factors(a, out)?;
                collect_mul_factors(b, out)?;
                Ok(())
            }
            CoreExpr::Var(v) => {
                out.push(v.clone());
                Ok(())
            }
            CoreExpr::NatLit(n) => {
                out.push(format!("#{n}"));
                Ok(())
            }
            other => Err(format!("non-monomial scalar exponent in decrypt: {other:?}")),
        }
    }
    let mut factors = Vec::new();
    collect_mul_factors(expr, &mut factors)?;
    factors.sort();
    Ok(factors.join("*"))
}

fn collect_group_factors(
    expr: &CoreExpr,
    sign: i32,
    counts: &mut BTreeMap<String, i32>,
) -> Result<(), String> {
    match expr {
        CoreExpr::GMul(a, b) => {
            collect_group_factors(a, sign, counts)?;
            collect_group_factors(b, sign, counts)?;
            Ok(())
        }
        CoreExpr::GInv(a) => collect_group_factors(a, -sign, counts),
        CoreExpr::Var(v) => {
            *counts.entry(format!("var:{v}")).or_insert(0) += sign;
            Ok(())
        }
        CoreExpr::GGen => {
            *counts.entry("gexp:#1".to_string()).or_insert(0) += sign;
            Ok(())
        }
        CoreExpr::GExp(e) => {
            let k = canonical_scalar_key(e)?;
            *counts.entry(format!("gexp:{k}")).or_insert(0) += sign;
            Ok(())
        }
        CoreExpr::GPow(base, exp) => match base.as_ref() {
            CoreExpr::GGen => {
                let k = canonical_scalar_key(exp)?;
                *counts.entry(format!("gexp:{k}")).or_insert(0) += sign;
                Ok(())
            }
            CoreExpr::GExp(inner) => {
                let combined = CoreExpr::NatMul(inner.clone(), exp.clone());
                let k = canonical_scalar_key(&combined)?;
                *counts.entry(format!("gexp:{k}")).or_insert(0) += sign;
                Ok(())
            }
            CoreExpr::GPow(b2, e2) => {
                let flattened = CoreExpr::GPow(
                    b2.clone(),
                    Box::new(CoreExpr::NatMul(e2.clone(), exp.clone())),
                );
                collect_group_factors(&flattened, sign, counts)
            }
            other => Err(format!("unsupported GPow base in decrypt: {other:?}")),
        },
        other => Err(format!("unsupported group expression in decrypt: {other:?}")),
    }
}

/// AUD-KRN-05 / DEEP-KRN-08: Verify PKE `decrypt(sk, encrypt(pk, m)) == m` algebraically
/// so schemes with broken/keyless `decrypt` (e.g. `return c2`, `return sk`, or `const sk = 7`)
/// fail closed instead of baking `✓ BAKED`.
fn verify_pke_decrypt_correctness(
    group_name: &str,
    keygen: FnDeclRef<'_>,
    encrypt: FnDeclRef<'_>,
    decrypt: FnDeclRef<'_>,
    encrypt_roles: &BTreeMap<String, String>,
    decrypt_roles: &BTreeMap<String, String>,
) -> Result<(), String> {
    let mut lowerer = CoreV3Lowerer::new(group_name.to_string());
    let m_var = lowerer.alloc_name("__pke_test_msg");
    lowerer.env_types.bind(m_var.clone(), CoreType::Group);
    let m_expr = CoreExpr::Var(m_var.clone());

    let kg_ret = lowerer.inline_pure_fn(keygen, Vec::new(), None, false, false)?;
    let pk_expr = CoreExpr::Fst(Box::new(kg_ret.clone()));
    let sk_expr = CoreExpr::Snd(Box::new(kg_ret));
    let enc_args = order_encrypt_args_with_roles(encrypt, pk_expr, m_expr, encrypt_roles)?;
    let ct_expr = lowerer.inline_pure_fn(encrypt, enc_args, None, false, false)?;
    let dec_args = order_decrypt_args_with_roles(decrypt, sk_expr, ct_expr, decrypt_roles)?;
    let dec_ret = lowerer.inline_pure_fn(decrypt, dec_args, None, false, false)?;

    // Reject any WrongOp (including unbound identifiers like `const sk = 7`).
    // Bind `m_var` as a fresh group element in `check_prog` so `prog_well_typed`
    // sees its `CoreType::Group` declaration without touching `let_env`.
    let m_seed = format!("{m_var}_seed");
    let mut check_prog = vec![
        CoreStmt::SampleScalar { var: m_seed.clone() },
        CoreStmt::LetBind {
            var: m_var.clone(),
            expr: CoreExpr::GExp(Box::new(CoreExpr::Var(m_seed))),
        },
    ];
    check_prog.extend(lowerer.stmts.iter().cloned());
    check_prog.push(CoreStmt::ReturnBool {
        expr: CoreExpr::EqGroup(Box::new(dec_ret.clone()), Box::new(CoreExpr::Var(m_var.clone()))),
    });
    if let Err(err) = prog_well_typed(&check_prog) {
        return Err(format!("PKE decrypt failed CoreV3 type/scope check: {err}"));
    }

    let mut let_env = BTreeMap::new();
    for s in &lowerer.stmts {
        if let CoreStmt::LetBind { var, expr } = s {
            let resolved = inline_lets_in_core_expr(expr, &let_env);
            let_env.insert(var.clone(), resolved);
        }
    }
    let resolved_dec = inline_lets_in_core_expr(&dec_ret, &let_env);

    let mut counts: BTreeMap<String, i32> = BTreeMap::new();
    collect_group_factors(&resolved_dec, 1, &mut counts)
        .map_err(|e| format!("PKE decrypt correctness check failed: {e}"))?;
    counts.retain(|_, v| *v != 0);

    let expected_key = format!("var:{m_var}");
    if counts.len() != 1 || counts.get(&expected_key) != Some(&1) {
        return Err(format!(
            "PKE decrypt does not algebraically recover plaintext `m` (residual group factors: {counts:?})"
        ));
    }
    Ok(())
}

/// Lower `IND_CPA(S, A)` from `STD_NOTION_IND_CPA_SRC` with the user's `keygen` and `encrypt`.
fn lower_ind_cpa_real_game(
    group_name: &str,
    scheme_name: &str,
    methods: &SchemeMethodsV3<'_>,
) -> Result<CoreProg, String> {
    let notion_ast = parse(STD_NOTION_IND_CPA_SRC)
        .map_err(|e| format!("failed to parse std.notions.IND_CPA: {e:?}"))?;
    let game = notion_ast.items.iter().find_map(|it| match &it.node {
        TopDecl::Game {
            name, params, body, ..
        } if name == "IND_CPA" => Some((params.as_slice(), body.as_slice())),
        _ => None,
    });
    let Some((game_params, game_body)) = game else {
        return Err("std.notions.IND_CPA missing `game IND_CPA`".to_string());
    };
    let scheme_param = game_params
        .first()
        .map(|p| p.name.as_str())
        .unwrap_or("S");
    let adv_param = game_params.get(1).map(|p| p.name.as_str()).unwrap_or("A");

    let mut lowerer = CoreV3Lowerer::new(group_name.to_string());
    let mut scope: BTreeMap<String, CoreExpr> = BTreeMap::new();

    for sp in game_body {
        match &sp.node {
            Stmt::Sample { pattern, dist } => {
                let Pattern::Ident(raw) = pattern else {
                    return Err("IND_CPA sample pattern must be identifier".to_string());
                };
                let ty = lowerer.lower_sample_dist(&dist.node)?;
                let var = lowerer.alloc_name(raw);
                match ty {
                    CoreType::Scalar => {
                        lowerer.stmts.push(CoreStmt::SampleScalar { var: var.clone() });
                        lowerer.env_types.bind(var.clone(), CoreType::Scalar);
                    }
                    CoreType::Bool => {
                        lowerer.stmts.push(CoreStmt::SampleBool { var: var.clone() });
                        lowerer.env_types.bind(var.clone(), CoreType::Bool);
                    }
                    _ => unreachable!(),
                }
                scope.insert(raw.clone(), CoreExpr::Var(var));
            }
            Stmt::Assign { pattern, value, .. } => {
                let expr = lowerer.lower_expr(&value.node, &scope, false, false);
                lowerer.bind_pattern(pattern, expr, &mut scope)?;
            }
            Stmt::Recv {
                pattern, source, ..
            } => {
                let Expr::Call { callee, args, .. } = &source.node else {
                    return Err("IND_CPA recv source must be a method call".to_string());
                };
                let Expr::Field { base, field } = &callee.node else {
                    return Err("IND_CPA recv callee must be a method field".to_string());
                };
                let Expr::Ident(obj) = &base.node else {
                    return Err("IND_CPA recv receiver must be an identifier".to_string());
                };
                if obj == scheme_param {
                    let arg_exprs: Vec<CoreExpr> = args
                        .iter()
                        .map(|a| lowerer.lower_expr(&a.value.node, &scope, false, false))
                        .collect();
                    let (fn_ref, ordered_args) = match field.as_str() {
                        "keygen" => {
                            if methods.keygen_name != "keygen" {
                                return Err(format!(
                                    "IND_CPA calls literal `S.keygen()`, but scheme `{scheme_name}` declares `{}` (runtime namespace only registers declared method names)",
                                    methods.keygen_name
                                ));
                            }
                            (methods.keygen, arg_exprs)
                        }
                        "encrypt" => {
                            if methods.encrypt_name != "encrypt" {
                                return Err(format!(
                                    "IND_CPA calls literal `S.encrypt(...)`, but scheme `{scheme_name}` declares `{}` (runtime namespace only registers declared method names)",
                                    methods.encrypt_name
                                ));
                            }
                            if arg_exprs.len() != 2 {
                                return Err(format!(
                                    "IND_CPA encrypt expects 2 args, got {}",
                                    arg_exprs.len()
                                ));
                            }
                            let ordered = order_encrypt_args_with_roles(
                                methods.encrypt,
                                arg_exprs[0].clone(),
                                arg_exprs[1].clone(),
                                &methods.encrypt_roles,
                            )?;
                            (methods.encrypt, ordered)
                        }
                        other => {
                            return Err(format!(
                                "IND_CPA invoked unknown scheme method `{other}`"
                            ));
                        }
                    };
                    let ret = lowerer.inline_pure_fn(fn_ref, ordered_args, None, false, false)?;
                    lowerer.bind_pattern(pattern, ret, &mut scope)?;
                } else if obj == adv_param {
                    match field.as_str() {
                        "choose" => {
                            lowerer.lower_adv_choose(pattern, args, &mut scope, false, false)?;
                        }
                        "guess" => {
                            lowerer.lower_adv_guess(pattern, args, &mut scope, false, false)?;
                        }
                        other => {
                            return Err(format!(
                                "IND_CPA invoked unknown adversary method `{other}`"
                            ));
                        }
                    }
                } else {
                    return Err(format!(
                        "IND_CPA recv on unknown receiver `{obj}.{field}`"
                    ));
                }
            }
            Stmt::Return(Some(expr)) => {
                let ret = lowerer.lower_expr(&expr.node, &scope, false, false);
                lowerer.stmts.push(CoreStmt::ReturnBool { expr: ret });
            }
            other => {
                return Err(format!("unsupported IND_CPA statement: {other:?}"));
            }
        }
    }

    Ok(lowerer.stmts)
}

/// Lower `DDH.Real` or `DDH.Ideal` from `STD_ASSUMP_DDH_SRC` composed with user's `R.distinguish`.
fn lower_ddh_composed_game(
    ddh_game_name: &str,
    group_name: &str,
    red_adv_param: &str,
    distinguish: FnDeclRef<'_>,
) -> Result<(CoreProg, ReductionCostCounters), String> {
    let ddh_ast = parse(STD_ASSUMP_DDH_SRC)
        .map_err(|e| format!("failed to parse std.assump.DDH: {e:?}"))?;
    let games = ddh_ast.items.iter().find_map(|it| match &it.node {
        TopDecl::Assumption { name, games, .. } if name == "DDH" => Some(games.as_slice()),
        _ => None,
    });
    let Some(games) = games else {
        return Err("std.assump.DDH missing `assumption DDH`".to_string());
    };
    let game = games.iter().find_map(|g| match &g.node {
        TopDecl::Game {
            name, params, body, ..
        } if name == ddh_game_name => Some((params.as_slice(), body.as_slice())),
        _ => None,
    });
    let Some((game_params, game_body)) = game else {
        return Err(format!(
            "std.assump.DDH missing `game {ddh_game_name}`"
        ));
    };
    let b_param = game_params
        .first()
        .map(|p| p.name.as_str())
        .unwrap_or("B");

    let mut lowerer = CoreV3Lowerer::new(group_name.to_string());
    let mut scope: BTreeMap<String, CoreExpr> = BTreeMap::new();

    let mut idx = 0usize;
    while idx < game_body.len() {
        let sp = &game_body[idx];
        match &sp.node {
            Stmt::Sample { pattern, dist } => {
                let Pattern::Ident(raw) = pattern else {
                    return Err("DDH sample pattern must be identifier".to_string());
                };
                let ty = lowerer.lower_sample_dist(&dist.node)?;
                let var = lowerer.alloc_name(raw);
                match ty {
                    CoreType::Scalar => {
                        lowerer.stmts.push(CoreStmt::SampleScalar { var: var.clone() });
                        lowerer.env_types.bind(var.clone(), CoreType::Scalar);
                    }
                    CoreType::Bool => {
                        lowerer.stmts.push(CoreStmt::SampleBool { var: var.clone() });
                        lowerer.env_types.bind(var.clone(), CoreType::Bool);
                    }
                    _ => unreachable!(),
                }
                scope.insert(raw.clone(), CoreExpr::Var(var));
            }
            Stmt::Assign { pattern, value, .. } => {
                let expr = lowerer.lower_expr(&value.node, &scope, true, false);
                lowerer.bind_pattern(pattern, expr, &mut scope)?;
            }
            Stmt::Recv {
                pattern, source, ..
            } => {
                let Expr::Call { callee, args, .. } = &source.node else {
                    return Err("DDH recv source must be a method call".to_string());
                };
                let Expr::Field { base, field } = &callee.node else {
                    return Err("DDH recv callee must be a method field".to_string());
                };
                let Expr::Ident(obj) = &base.node else {
                    return Err("DDH recv receiver must be identifier".to_string());
                };
                if obj != b_param || field != "distinguish" {
                    return Err(format!(
                        "DDH expected `{b_param}.distinguish(...)`, found `{obj}.{field}(...)`"
                    ));
                }
                // Lower DDH challenge tuple `(G.g ^ a, G.g ^ b, G.g ^ (a*b) | G.g ^ c)` as `GExp(...)`.
                let challenge_args: Vec<CoreExpr> = args
                    .iter()
                    .map(|a| lowerer.lower_expr(&a.value.node, &scope, true, false))
                    .collect();
                let ret = lowerer.inline_pure_fn(
                    distinguish,
                    challenge_args,
                    Some(red_adv_param),
                    false,
                    true,
                )?;

                // Tail-return optimization: `out <- B.distinguish(...); return out`
                // directly returns `ret` without a spurious `LetBind("out", ret)`.
                let is_tail_return = matches!(
                    (pattern, game_body.get(idx + 1).map(|s| &s.node)),
                    (
                        Pattern::Ident(p_name),
                        Some(Stmt::Return(Some(Spanned { node: Expr::Ident(r_name), .. })))
                    ) if p_name == r_name && idx + 2 == game_body.len()
                );
                if is_tail_return {
                    lowerer.stmts.push(CoreStmt::ReturnBool { expr: ret });
                    break;
                }
                lowerer.bind_pattern(pattern, ret, &mut scope)?;
            }
            Stmt::Return(Some(expr)) => {
                let ret = lowerer.lower_expr(&expr.node, &scope, false, false);
                lowerer.stmts.push(CoreStmt::ReturnBool { expr: ret });
            }
            other => {
                return Err(format!("unsupported DDH statement: {other:?}"));
            }
        }
        idx += 1;
    }

    Ok((lowerer.stmts, lowerer.cost))
}

/// Faithfully lower a user's `.oven` `scheme` + `reduction` against parsed
/// `std.notions.IND_CPA` and `std.assump.DDH` into `CoreV3` programs.
pub fn lower_scheme_ind_cpa_ddh_to_core_v3(
    ir: &TypedIr,
    theorem_name: &str,
    scheme_name: &str,
    notion_name: &str,
    assumption_name: &str,
    reduction_name: &str,
) -> Result<LoweredCoreV3Bundle, String> {
    if notion_name != "IND_CPA" {
        return Err(format!(
            "CoreV3 Slice 1 lowering supports notion `IND_CPA`, found `{notion_name}`"
        ));
    }
    let (assumption_base, preferred_group) = parse_assumption_base_and_group(assumption_name);
    if assumption_base != "DDH" {
        return Err(format!(
            "CoreV3 Slice 1 lowering supports assumption `DDH`, found `{assumption_name}`"
        ));
    }

    let decls = collect_theorem_scope_decls(&ir.ast.items, theorem_name);

    // G1: Reject local vacuous/modified shadowing of stdlib `DDH` or `IND_CPA`.
    check_no_invalid_stdlib_assumption_shadowing(&decls, &assumption_base)?;
    check_no_invalid_stdlib_notion_shadowing(&decls, notion_name)?;

    // AUD-PRV-2: Check theorem's `assuming` header and reduction's `for <assump>` target match group!
    let thm_assumptions: Vec<String> = decls
        .iter()
        .find_map(|d| match &d.node {
            TopDecl::Theorem { name, headers, .. } if name == theorem_name => Some(
                headers
                    .assuming
                    .iter()
                    .map(|e| proofoven_prover::bound_algebra::format_expr_compact(&e.node))
                    .collect(),
            ),
            _ => None,
        })
        .unwrap_or_default();
    let thm_ddh_group: Option<String> = thm_assumptions.iter().find_map(|a| {
        let (b, g) = parse_assumption_base_and_group(a);
        if b == "DDH" { g } else { None }
    });
    let effective_pref_group = preferred_group.as_deref().or(thm_ddh_group.as_deref());

    let (group_name, trusted_instance) = find_algebra_and_trusted_instance(
        &decls,
        &ir.ast.source,
        theorem_name,
        effective_pref_group,
    )?;
    let scheme_methods = find_scheme_methods(&decls, scheme_name)?;
    let (red_adv_param, red_assump_opt, distinguish) =
        find_reduction_distinguish(&decls, reduction_name)?;

    if let Some(red_assump) = &red_assump_opt {
        let (red_base, red_group) = parse_assumption_base_and_group(red_assump);
        if red_base != "DDH" {
            return Err(format!(
                "reduction `{reduction_name}` targets `{red_assump}`, expected `DDH({group_name})`"
            ));
        }
        if let Some(rg) = red_group {
            if rg != group_name {
                return Err(format!(
                    "reduction `{reduction_name}` targets group `{rg}` (`{red_assump}`), which does not match theorem assumption group `{group_name}`"
                ));
            }
        }
    }

    // Kimi:RT-1-38: Fail closed if `decrypt` also uses an alias instead of literal `decrypt`
    // (or `keygen`/`encrypt` before even checking decrypt correctness).
    if scheme_methods.keygen_name != "keygen"
        || scheme_methods.encrypt_name != "encrypt"
        || scheme_methods.decrypt_name != "decrypt"
    {
        return Err(format!(
            "scheme `{scheme_name}` declares non-canonical method names (`{}`, `{}`, `{}`); CoreV3 Slice 1 requires literal `keygen`/`encrypt`/`decrypt` to match runtime namespace",
            scheme_methods.keygen_name, scheme_methods.encrypt_name, scheme_methods.decrypt_name
        ));
    }

    let decrypt_check_error = verify_pke_decrypt_correctness(
        &group_name,
        scheme_methods.keygen,
        scheme_methods.encrypt,
        scheme_methods.decrypt,
        &scheme_methods.encrypt_roles,
        &scheme_methods.decrypt_roles,
    )
    .err();

    let real_game = lower_ind_cpa_real_game(&group_name, scheme_name, &scheme_methods)?;
    let (ddh_real_composed, cost_counters) =
        lower_ddh_composed_game("Real", &group_name, &red_adv_param, distinguish)?;
    let (ddh_ideal_composed, _) =
        lower_ddh_composed_game("Ideal", &group_name, &red_adv_param, distinguish)?;

    let cost_summary = cost_counters.format_summary(reduction_name, &red_adv_param);

    Ok(LoweredCoreV3Bundle {
        scheme_name: scheme_name.to_string(),
        notion_name: notion_name.to_string(),
        assumption_name: assumption_name.to_string(),
        assumption_base,
        reduction_name: reduction_name.to_string(),
        group_name,
        adv_name: red_adv_param,
        trusted_instance,
        cost_summary,
        real_game,
        ddh_real_composed,
        ddh_ideal_composed,
        decrypt_check_error,
    })
}

// ============================================================================
// 2. Automatic Sound V3 Proof Step Synthesis
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StmtKind {
    SampleScalar,
    SampleBool,
    LetBind,
    AdvChoose,
    AdvGuess,
    ReturnBool,
}

fn stmt_kind(s: &CoreStmt) -> StmtKind {
    match s {
        CoreStmt::SampleScalar { .. } => StmtKind::SampleScalar,
        CoreStmt::SampleBool { .. } => StmtKind::SampleBool,
        CoreStmt::LetBind { .. } => StmtKind::LetBind,
        CoreStmt::AdvChoose { .. } => StmtKind::AdvChoose,
        CoreStmt::AdvGuess { .. } => StmtKind::AdvGuess,
        CoreStmt::ReturnBool { .. } => StmtKind::ReturnBool,
    }
}

fn collect_all_prog_names(prog: &[CoreStmt]) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    for s in prog {
        match s {
            CoreStmt::SampleScalar { var } | CoreStmt::SampleBool { var } => {
                names.insert(var.clone());
            }
            CoreStmt::LetBind { var, expr } => {
                names.insert(var.clone());
                names.extend(expr_free_vars(expr));
            }
            CoreStmt::AdvChoose {
                m0,
                m1,
                st_out,
                st_in,
                arg,
            } => {
                names.insert(m0.clone());
                names.insert(m1.clone());
                names.insert(st_out.clone());
                names.extend(expr_free_vars(st_in));
                names.extend(expr_free_vars(arg));
            }
            CoreStmt::AdvGuess {
                out,
                st_out,
                st_in,
                c1,
                c2,
            } => {
                names.insert(out.clone());
                names.insert(st_out.clone());
                names.extend(expr_free_vars(st_in));
                names.extend(expr_free_vars(c1));
                names.extend(expr_free_vars(c2));
            }
            CoreStmt::ReturnBool { expr } => {
                names.extend(expr_free_vars(expr));
            }
        }
    }
    names
}

fn fresh_alpha_name(used: &BTreeSet<String>, hint: &str) -> String {
    let mut idx = 0usize;
    loop {
        let cand = format!("__alpha_{hint}_{idx}");
        if !used.contains(&cand) {
            return cand;
        }
        idx += 1;
    }
}

fn push_step(
    cur: &mut CoreProg,
    steps: &mut Vec<CoreStepV3>,
    step: CoreStepV3,
) -> Result<(), String> {
    let next = apply_step_v3(cur, &step)?;
    *cur = next;
    steps.push(step);
    Ok(())
}

/// Eliminate all `LetBind` statements (preferring `DropDeadLet` for unused bindings,
/// then `InlineLet` from back to front) and normalize algebraic expressions.
fn normalize_lets_and_alg(cur: &mut CoreProg, steps: &mut Vec<CoreStepV3>) -> Result<(), String> {
    // 1. Eliminate LetBinds (back-to-front avoids quadratic expression blowup).
    let mut guard = 0usize;
    while let Some(idx) = cur
        .iter()
        .rposition(|s| matches!(s, CoreStmt::LetBind { .. }))
    {
        guard += 1;
        if guard > 512 {
            return Err("exceeded LetBind elimination iteration budget".to_string());
        }
        let drop_step = CoreStepV3::DropDeadLet { stmt_idx: idx };
        if let Ok(next) = apply_step_v3(cur, &drop_step) {
            *cur = next;
            steps.push(drop_step);
            continue;
        }
        push_step(cur, steps, CoreStepV3::InlineLet { stmt_idx: idx })?;
    }

    // 2. Normalize FstPair / SndPair / GenPowToExp / PowExp across all statements.
    let norm_rules = [
        AlgRule::FstPair,
        AlgRule::SndPair,
        AlgRule::GenPowToExp,
        AlgRule::PowExp,
    ];
    for idx in 0..cur.len() {
        let mut changed = true;
        let mut iter_guard = 0usize;
        while changed && iter_guard < 32 {
            changed = false;
            iter_guard += 1;
            for &rule in &norm_rules {
                let step = CoreStepV3::RewriteExprAt {
                    stmt_idx: idx,
                    rule,
                };
                if let Ok(next) = apply_step_v3(cur, &step) {
                    *cur = next;
                    steps.push(step);
                    changed = true;
                }
            }
        }
    }
    Ok(())
}

fn alpha_align_binders(
    cur: &mut CoreProg,
    target: &CoreProg,
    steps: &mut Vec<CoreStepV3>,
) -> Result<(), String> {
    let mut guard = 0usize;
    loop {
        guard += 1;
        if guard > 128 {
            return Err("alpha-renaming did not converge".to_string());
        }

        let mut mismatches: Vec<(usize, String, String)> = Vec::new();
        for i in 0..cur.len() {
            let pair = match (&cur[i], &target[i]) {
                (CoreStmt::SampleScalar { var: a }, CoreStmt::SampleScalar { var: b })
                | (CoreStmt::SampleBool { var: a }, CoreStmt::SampleBool { var: b })
                | (CoreStmt::LetBind { var: a, .. }, CoreStmt::LetBind { var: b, .. })
                    if a != b =>
                {
                    Some((i, a.clone(), b.clone()))
                }
                _ => None,
            };
            if let Some(m) = pair {
                mismatches.push(m);
            }
        }
        if mismatches.is_empty() {
            return Ok(());
        }

        let used = collect_all_prog_names(cur);
        // Prefer renaming any binder whose target name does not currently appear in `cur`.
        if let Some((idx, _, new_name)) = mismatches
            .iter()
            .find(|(_, _, new_name)| !used.contains(new_name))
            .cloned()
        {
            push_step(
                cur,
                steps,
                CoreStepV3::AlphaRename {
                    stmt_idx: idx,
                    new_name,
                },
            )?;
            continue;
        }

        // Cycle breaker: move the first mismatched binder to a fresh temporary name.
        let (idx, old_name, _) = &mismatches[0];
        let tmp = fresh_alpha_name(&used, old_name);
        push_step(
            cur,
            steps,
            CoreStepV3::AlphaRename {
                stmt_idx: *idx,
                new_name: tmp,
            },
        )?;
    }
}

fn try_commutativity_fixups(
    cur: &mut CoreProg,
    target: &CoreProg,
    steps: &mut Vec<CoreStepV3>,
) {
    let comm_rules = [AlgRule::GMulComm, AlgRule::NatMulComm, AlgRule::EqBoolComm];
    for idx in 0..cur.len() {
        if cur[idx] == target[idx] {
            continue;
        }
        for &rule in &comm_rules {
            let step = CoreStepV3::RewriteExprAt {
                stmt_idx: idx,
                rule,
            };
            if let Ok(next) = apply_step_v3(cur, &step) {
                if next[idx] == target[idx] {
                    *cur = next;
                    steps.push(step);
                    break;
                }
            }
        }
    }
}

/// Synthesize verified `real_steps: Vec<CoreStepV3>` proving `real_game ≡ ddh_real_composed`.
pub fn synthesize_real_steps(
    real_game: &CoreProg,
    ddh_real_composed: &CoreProg,
) -> Result<Vec<CoreStepV3>, String> {
    let mut base_cur = real_game.clone();
    let mut base_steps = Vec::new();
    normalize_lets_and_alg(&mut base_cur, &mut base_steps)?;

    if base_cur.len() != ddh_real_composed.len() {
        return Err(format!(
            "real_game ({} stmts after normalization) cannot match ddh_real_composed ({} stmts)",
            base_cur.len(),
            ddh_real_composed.len()
        ));
    }

    // Align statement kinds using SwapAdjacent (bubbling matching kinds into place).
    for i in 0..base_cur.len() {
        let want = stmt_kind(&ddh_real_composed[i]);
        if stmt_kind(&base_cur[i]) == want {
            continue;
        }
        let Some(j) = ((i + 1)..base_cur.len()).find(|&k| stmt_kind(&base_cur[k]) == want) else {
            return Err(format!(
                "cannot align statement kind at index {i}: expected {want:?}"
            ));
        };
        for k in (i..j).rev() {
            push_step(&mut base_cur, &mut base_steps, CoreStepV3::SwapAdjacent { stmt_idx: k })?;
        }
    }

    // Helper: try alpha-renaming + commutativity fixups from a candidate statement ordering.
    let finish = |mut cand: CoreProg, mut cand_steps: Vec<CoreStepV3>| -> Result<Vec<CoreStepV3>, String> {
        alpha_align_binders(&mut cand, ddh_real_composed, &mut cand_steps)?;
        try_commutativity_fixups(&mut cand, ddh_real_composed, &mut cand_steps);
        check_equiv_steps_v3(real_game, ddh_real_composed, &cand_steps)?;
        Ok(cand_steps)
    };

    if let Ok(ok_steps) = finish(base_cur.clone(), base_steps.clone()) {
        return Ok(ok_steps);
    }

    // If two adjacent independent same-kind samples (e.g., `SampleScalar sk; SampleScalar r`)
    // were paired in reverse order, try swapping each adjacent same-kind pair.
    for i in 0..base_cur.len().saturating_sub(1) {
        if stmt_kind(&base_cur[i]) == stmt_kind(&base_cur[i + 1])
            && matches!(
                base_cur[i],
                CoreStmt::SampleScalar { .. } | CoreStmt::SampleBool { .. }
            )
        {
            let mut alt_cur = base_cur.clone();
            let mut alt_steps = base_steps.clone();
            if push_step(&mut alt_cur, &mut alt_steps, CoreStepV3::SwapAdjacent { stmt_idx: i }).is_ok() {
                if let Ok(ok_steps) = finish(alt_cur, alt_steps) {
                    return Ok(ok_steps);
                }
            }
        }
    }

    Err(
        "could not synthesize a valid CoreV3 equivalence proof from real_game to ddh_real_composed"
            .to_string(),
    )
}

/// Search `expr` for `GMul(mask_expr, GExp(Var(c)))` (returns `(mask_expr, needs_comm = false)`)
/// or `GMul(GExp(Var(c)), mask_expr)` (returns `(mask_expr, needs_comm = true)`).
fn find_group_mask_in_expr(c: &str, expr: &CoreExpr) -> Option<(CoreExpr, bool)> {
    match expr {
        CoreExpr::GMul(lhs, rhs) => {
            if matches!(rhs.as_ref(), CoreExpr::GExp(inner) if matches!(inner.as_ref(), CoreExpr::Var(v) if v == c))
                && !expr_has_var(c, lhs)
            {
                return Some(((**lhs).clone(), false));
            }
            if matches!(lhs.as_ref(), CoreExpr::GExp(inner) if matches!(inner.as_ref(), CoreExpr::Var(v) if v == c))
                && !expr_has_var(c, rhs)
            {
                return Some(((**rhs).clone(), true));
            }
            find_group_mask_in_expr(c, lhs).or_else(|| find_group_mask_in_expr(c, rhs))
        }
        CoreExpr::GExp(a) | CoreExpr::GInv(a) | CoreExpr::Fst(a) | CoreExpr::Snd(a) => {
            find_group_mask_in_expr(c, a)
        }
        CoreExpr::GPow(a, b)
        | CoreExpr::NatAdd(a, b)
        | CoreExpr::NatMul(a, b)
        | CoreExpr::Pair(a, b)
        | CoreExpr::EqBool(a, b)
        | CoreExpr::EqGroup(a, b) => {
            find_group_mask_in_expr(c, a).or_else(|| find_group_mask_in_expr(c, b))
        }
        CoreExpr::Ite(cond, t, f) => find_group_mask_in_expr(c, cond)
            .or_else(|| find_group_mask_in_expr(c, t))
            .or_else(|| find_group_mask_in_expr(c, f)),
        _ => None,
    }
}

fn find_group_mask_in_stmt(c: &str, stmt: &CoreStmt) -> Option<(CoreExpr, bool)> {
    match stmt {
        CoreStmt::LetBind { expr, .. } | CoreStmt::ReturnBool { expr } => {
            find_group_mask_in_expr(c, expr)
        }
        CoreStmt::AdvChoose { st_in, arg, .. } => {
            find_group_mask_in_expr(c, st_in).or_else(|| find_group_mask_in_expr(c, arg))
        }
        CoreStmt::AdvGuess { st_in, c1, c2, .. } => find_group_mask_in_expr(c, st_in)
            .or_else(|| find_group_mask_in_expr(c, c1))
            .or_else(|| find_group_mask_in_expr(c, c2)),
        CoreStmt::SampleScalar { .. } | CoreStmt::SampleBool { .. } => None,
    }
}

fn stmt_binds_any(stmt: &CoreStmt, vars: &BTreeSet<String>) -> bool {
    match stmt {
        CoreStmt::SampleScalar { var }
        | CoreStmt::SampleBool { var }
        | CoreStmt::LetBind { var, .. } => vars.contains(var),
        CoreStmt::AdvChoose { m0, m1, st_out, .. } => {
            vars.contains(m0) || vars.contains(m1) || vars.contains(st_out)
        }
        CoreStmt::AdvGuess { out, st_out, .. } => vars.contains(out) || vars.contains(st_out),
        CoreStmt::ReturnBool { .. } => false,
    }
}

/// Synthesize verified `ideal_steps: Vec<CoreStepV3>` proving `Pr[ddh_ideal_composed] = 1/2`.
pub fn synthesize_ideal_steps(ddh_ideal_composed: &CoreProg) -> Result<Vec<CoreStepV3>, String> {
    let mut cur = ddh_ideal_composed.clone();
    let mut steps = Vec::new();
    normalize_lets_and_alg(&mut cur, &mut steps)?;

    if cur.len() < 2 {
        return Err("ddh_ideal_composed has fewer than 2 statements".to_string());
    }

    // Identify the challenge coin variable `b` from the final `ReturnBool(EqBool(out, b))`.
    let CoreStmt::ReturnBool {
        expr: CoreExpr::EqBool(lhs, rhs),
    } = cur.last().expect("len >= 2")
    else {
        return Err(
            "ddh_ideal_composed must return `EqBool(out, b)` for ideal coin-pairing".to_string(),
        );
    };
    let (CoreExpr::Var(v1), CoreExpr::Var(v2)) = (lhs.as_ref(), rhs.as_ref()) else {
        return Err("ddh_ideal_composed ReturnBool operands must be variables".to_string());
    };
    let coin_var = if cur
        .iter()
        .any(|s| matches!(s, CoreStmt::SampleBool { var } if var == v2))
    {
        v2.clone()
    } else if cur
        .iter()
        .any(|s| matches!(s, CoreStmt::SampleBool { var } if var == v1))
    {
        v1.clone()
    } else {
        return Err("neither operand of ReturnBool EqBool is a SampleBool coin".to_string());
    };

    // Apply UniformGroupMask on any sampled scalar `c` masking a `coin_var`-dependent group expr.
    let scalar_vars: Vec<String> = cur
        .iter()
        .filter_map(|s| match s {
            CoreStmt::SampleScalar { var } => Some(var.clone()),
            _ => None,
        })
        .collect();

    for c_var in scalar_vars {
        let Some(mut c_idx) = cur
            .iter()
            .position(|s| matches!(s, CoreStmt::SampleScalar { var } if var == &c_var))
        else {
            continue;
        };

        // Search tail statements after `c_idx` for a masked occurrence involving `coin_var`.
        let found = ((c_idx + 1)..cur.len()).find_map(|use_idx| {
            let (mask_expr, needs_comm) = find_group_mask_in_stmt(&c_var, &cur[use_idx])?;
            if expr_has_var(&coin_var, &mask_expr) {
                Some((use_idx, mask_expr, needs_comm))
            } else {
                None
            }
        });
        let Some((use_idx, mask_expr, needs_comm)) = found else {
            continue;
        };

        if needs_comm {
            push_step(
                &mut cur,
                &mut steps,
                CoreStepV3::RewriteExprAt {
                    stmt_idx: use_idx,
                    rule: AlgRule::GMulComm,
                },
            )?;
        }

        // Move `SampleScalar { var: c_var }` past all binders of `mask_expr`'s free variables,
        // placing it immediately after the latest dependency (and before `use_idx`).
        let mask_fvs = expr_free_vars(&mask_expr);
        let latest_dep = (0..use_idx)
            .rfind(|&i| stmt_binds_any(&cur[i], &mask_fvs))
            .unwrap_or(c_idx);

        while c_idx < latest_dep {
            push_step(
                &mut cur,
                &mut steps,
                CoreStepV3::SwapAdjacent { stmt_idx: c_idx },
            )?;
            c_idx += 1;
        }

        push_step(
            &mut cur,
            &mut steps,
            CoreStepV3::UniformGroupMask {
                stmt_idx: c_idx,
                mask_expr,
            },
        )?;
    }

    // Bubble `SampleBool { var: coin_var }` down to penultimate position (`cur.len() - 2`).
    let mut coin_idx = cur
        .iter()
        .position(|s| matches!(s, CoreStmt::SampleBool { var } if var == &coin_var))
        .ok_or_else(|| format!("SampleBool `{coin_var}` disappeared during ideal synthesis"))?;

    while coin_idx + 2 < cur.len() {
        push_step(
            &mut cur,
            &mut steps,
            CoreStepV3::SwapAdjacent { stmt_idx: coin_idx },
        )?;
        coin_idx += 1;
    }

    check_ideal_half_v3(ddh_ideal_composed, &steps)?;
    Ok(steps)
}

// ============================================================================
// 3. End-to-End V3 Theorem Synthesis Entry Point
// ============================================================================

/// Synthesize and Rust-verify a `ProofCertificateV3` for a `claim: <Scheme> is IND_CPA`
/// theorem proved via `by reduce DDH(G) using <Reduction>`.
///
/// On failure (e.g., broken scheme or flawed reduction), runs `compute_advantage_curve`
/// on `real_game` over `q ∈ {5, 11, 23}` to report concrete small-instance attack signals.
pub fn synthesize_v3_for_theorem(
    ir: &TypedIr,
    thm_report: &TheoremProofReport,
) -> V3SynthesisOutcome {
    let decls = collect_theorem_scope_decls(&ir.ast.items, &thm_report.theorem_name);

    if let Err(err) = check_v3_theorem_l3_no_admit(ir, &decls, thm_report) {
        return V3SynthesisOutcome {
            certificate: None,
            check_result: None,
            core_blake3: None,
            failure_reason: Some(err),
            advantage_curve: None,
            proved_statement: None,
            trusted_base: Vec::new(),
        };
    }

    let (claim, prover_linked) = match &thm_report.scheme_notion_claim {
        Some(c) => (c.clone(), true),
        None => match extract_claim_from_ast(&decls, &thm_report.theorem_name) {
            Some(c) => (c, false),
            None => {
                return V3SynthesisOutcome {
                    certificate: None,
                    check_result: None,
                    core_blake3: None,
                    failure_reason: Some(format!(
                        "theorem `{}` is not a linked `claim: <Scheme> is IND_CPA` reduction",
                        thm_report.theorem_name
                    )),
                    advantage_curve: None,
                    proved_statement: None,
                    trusted_base: Vec::new(),
                };
            }
        },
    };

    let bundle = match lower_scheme_ind_cpa_ddh_to_core_v3(
        ir,
        &thm_report.theorem_name,
        &claim.scheme_name,
        &claim.notion_name,
        &claim.assumption_name,
        &claim.reduction_name,
    ) {
        Ok(b) => b,
        Err(err) => {
            return V3SynthesisOutcome {
                certificate: None,
                check_result: None,
                core_blake3: None,
                failure_reason: Some(format!("CoreV3 lowering failed: {err}")),
                advantage_curve: None,
                proved_statement: None,
                trusted_base: Vec::new(),
            };
        }
    };

    let core_blake3 = compute_core_v3_blake3(
        &bundle.real_game,
        &bundle.ddh_real_composed,
        &bundle.ddh_ideal_composed,
    );

    let mut trusted_base = vec![
        "Lean 4 kernel (ProofOven.Kernel.CoreV3)".to_string(),
        format!(".oven -> CoreV3 lowering (blake3:{core_blake3})"),
    ];
    if let Some(inst) = &bundle.trusted_instance {
        trusted_base.push(format!("trusted instance: {inst}"));
    }

    let make_failure = |reason: String, check_result: Option<CertCheckResultV3>| {
        let curve = compute_advantage_curve(&bundle.real_game, &[5, 11, 23]);
        V3SynthesisOutcome {
            certificate: None,
            check_result,
            core_blake3: Some(core_blake3.clone()),
            failure_reason: Some(reason),
            advantage_curve: Some(curve),
            proved_statement: None,
            trusted_base: trusted_base.clone(),
        }
    };

    if !prover_linked {
        return make_failure(
            format!(
                "prover did not link theorem `{}` (verdict: {:?})",
                thm_report.theorem_name, thm_report.verdict
            ),
            None,
        );
    }

    if let Err(err) = prog_well_typed(&bundle.real_game) {
        return make_failure(format!("real_game ill-typed in CoreV3: {err}"), None);
    }
    if let Err(err) = prog_well_typed(&bundle.ddh_real_composed) {
        return make_failure(
            format!("ddh_real_composed ill-typed in CoreV3: {err}"),
            None,
        );
    }
    if let Err(err) = prog_well_typed(&bundle.ddh_ideal_composed) {
        return make_failure(
            format!("ddh_ideal_composed ill-typed in CoreV3: {err}"),
            None,
        );
    }

    let real_steps = match synthesize_real_steps(&bundle.real_game, &bundle.ddh_real_composed) {
        Ok(s) => s,
        Err(err) => {
            return make_failure(
                format!("real equivalence synthesis failed: {err}"),
                None,
            );
        }
    };

    let ideal_steps = match synthesize_ideal_steps(&bundle.ddh_ideal_composed) {
        Ok(s) => s,
        Err(err) => {
            return make_failure(format!("ideal half synthesis failed: {err}"), None);
        }
    };

    let mut cert = ProofCertificateV3 {
        schema_version: CORE_V3_SCHEMA_VERSION,
        theorem_name: thm_report.theorem_name.clone(),
        scheme_name: bundle.scheme_name.clone(),
        notion_name: bundle.notion_name.clone(),
        assumption_name: bundle.assumption_name.clone(),
        reduction_name: bundle.reduction_name.clone(),
        trusted_instance: bundle.trusted_instance.clone(),
        cost_summary: bundle.cost_summary.clone(),
        core_blake3: String::new(),
        real_game: bundle.real_game.clone(),
        ddh_real_composed: bundle.ddh_real_composed.clone(),
        ddh_ideal_composed: bundle.ddh_ideal_composed.clone(),
        real_steps,
        ideal_steps,
    };
    cert.seal_core_blake3();

    let check_result = check_cert_v3(&cert);
    if !check_result.accepted {
        let err_msg = check_result
            .error
            .clone()
            .unwrap_or_else(|| "check_cert_v3 rejected certificate".to_string());
        return make_failure(err_msg, Some(check_result));
    }

    // AUD-KRN-05: Reject broken PKE `decrypt` even when `encrypt`/reduction passed `CoreV3`.
    if let Some(dec_err) = bundle.decrypt_check_error {
        return make_failure(dec_err, None);
    }
    if thm_report.admit_count > 0 {
        return make_failure(
            format!(
                "theorem `{}` contains {} open admit(s) (forbidden at L3)",
                thm_report.theorem_name, thm_report.admit_count
            ),
            None,
        );
    }

    let proved_statement = format!(
        "∀{adv}. Adv_{notion}({scheme}, {adv}) ≤ Adv_{assump}({group}, {red}({adv})); {cost}",
        adv = bundle.adv_name,
        notion = bundle.notion_name,
        scheme = bundle.scheme_name,
        assump = bundle.assumption_base,
        group = bundle.group_name,
        red = bundle.reduction_name,
        cost = bundle.cost_summary,
    );

    let cert_blake3 = cert.core_blake3.clone();
    trusted_base[1] = format!(".oven -> CoreV3 lowering (blake3:{cert_blake3})");

    V3SynthesisOutcome {
        certificate: Some(cert),
        check_result: Some(check_result),
        core_blake3: Some(cert_blake3),
        failure_reason: None,
        advantage_curve: None,
        proved_statement: Some(proved_statement),
        trusted_base,
    }
}

// ============================================================================
// 4. Live Lean 4 V3 Certification (`certify_v3_with_lean`)
// ============================================================================

struct TempFileGuard(PathBuf);

impl Drop for TempFileGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// Auto-detect the ProofOven `lean/` workspace root directory.
pub fn find_lean_root() -> Result<PathBuf, String> {
    if let Some(env_root) = std::env::var_os("PROOFO_LEAN_ROOT") {
        let p = PathBuf::from(env_root);
        if runner::validate_lean_root(&p).is_ok() {
            return Ok(p);
        }
    }

    if let Ok(cwd) = std::env::current_dir() {
        let mut dir = Some(cwd.as_path());
        while let Some(cur) = dir {
            let direct = cur.join("lean");
            if runner::validate_lean_root(&direct).is_ok() {
                return Ok(direct);
            }
            if runner::validate_lean_root(cur).is_ok() {
                return Ok(cur.to_path_buf());
            }
            dir = cur.parent();
        }
    }

    let manifest_candidate = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../lean");
    if runner::validate_lean_root(&manifest_candidate).is_ok() {
        return Ok(manifest_candidate);
    }

    Err(
        "could not locate ProofOven `lean/` workspace with lakefile.toml".to_string(),
    )
}

fn make_unique_temp_lean_file(prefix: &str) -> PathBuf {
    let seq = TMP_FILE_COUNTER.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    std::env::temp_dir().join(format!("proofoven_{prefix}_{pid}_{nanos}_{seq}.lean"))
}

/// Execute `lake env lean <tmp.lean>` against `lean_root` and return `(exit_ok, stdout, stderr, elapsed_ms)`.
pub fn run_lake_env_lean_source(
    lean_source: &str,
    lean_root: Option<&Path>,
    tmp_prefix: &str,
) -> Result<(bool, String, String, u128), String> {
    let root = match lean_root {
        Some(p) => {
            runner::validate_lean_root(p)?;
            p.to_path_buf()
        }
        None => find_lean_root()?,
    };
    let lake_bin = runner::find_lake()?;
    let path_env = runner::path_with_lake_dir(&lake_bin);

    let tmp_path = make_unique_temp_lean_file(tmp_prefix);
    std::fs::write(&tmp_path, lean_source).map_err(|e| {
        format!(
            "failed to write temp Lean file {}: {e}",
            tmp_path.display()
        )
    })?;
    let _guard = TempFileGuard(tmp_path.clone());

    let start = Instant::now();
    let output = Command::new(&lake_bin)
        .arg("env")
        .arg("lean")
        .arg(&tmp_path)
        .current_dir(&root)
        .env("PATH", path_env)
        .output()
        .map_err(|e| format!("failed to run `lake env lean`: {e}"))?;
    let elapsed_ms = start.elapsed().as_millis();

    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    Ok((output.status.success(), stdout, stderr, elapsed_ms))
}

/// Certify a `ProofCertificateV3` live with Lean 4 (`ProofOven.Kernel.CoreV3`),
/// checking `cert_valid : checkReductionCertV3 cert = true := by decide`,
/// `security_theorem := checkReductionCertV3_sound cert cert_valid`, and verifying
/// that `#print axioms security_theorem` uses ONLY a subset of `["propext", "Quot.sound"]`.
pub fn certify_v3_with_lean(
    cert: &ProofCertificateV3,
    lean_root: Option<&Path>,
) -> LeanV3CertResult {
    let raw_lean_source = emit_lean_v3_check_module(cert);
    // Lean 4 requires an explicit type signature on `theorem` declarations.
    // Normalize `theorem security_theorem := checkReductionCertV3_sound cert cert_valid`
    // emitted by `emit_lean_v3_check_module` into the explicit universal theorem statement.
    let lean_source = raw_lean_source.replace(
        "theorem security_theorem := checkReductionCertV3_sound cert cert_valid",
        "theorem security_theorem (Γ : CycGroup) (A : CoreAdversary Γ) :\n\
         \x20   evalProg Γ A emptyEnv cert.realGame = evalProg Γ A emptyEnv cert.ddhRealComposed ∧\n\
         \x20   2 * evalProg Γ A emptyEnv cert.ddhIdealComposed = totalOutcomes Γ A cert.ddhIdealComposed :=\n\
         \x20 checkReductionCertV3_sound cert cert_valid Γ A",
    );
    let (exit_ok, stdout, stderr, elapsed_ms) =
        match run_lake_env_lean_source(&lean_source, lean_root, "v3_cert") {
            Ok(res) => res,
            Err(err) => {
                return LeanV3CertResult {
                    accepted: false,
                    elapsed_ms: 0,
                    axioms: Vec::new(),
                    forbidden_axioms: Vec::new(),
                    lean_source,
                    stdout: String::new(),
                    stderr: String::new(),
                    error: Some(err),
                };
            }
        };

    let combined = if stderr.is_empty() {
        stdout.clone()
    } else if stdout.is_empty() {
        stderr.clone()
    } else {
        format!("{stdout}\n{stderr}")
    };

    let (axioms, per_theorem) = runner::parse_printed_axioms(&combined);
    let forbidden_axioms: Vec<String> = axioms
        .iter()
        .filter(|ax| !V3_ALLOWED_AXIOMS.contains(&ax.as_str()))
        .cloned()
        .collect();
    let saw_security_theorem = per_theorem
        .iter()
        .any(|(name, _)| name == "security_theorem" || name.ends_with(".security_theorem"));

    let mut errors = Vec::new();
    if !exit_ok {
        errors.push(format!(
            "Lean 4 kernel rejected CoreV3 certificate (stderr: {}, stdout: {})",
            stderr.trim(),
            stdout.trim()
        ));
    }
    if !forbidden_axioms.is_empty() {
        errors.push(format!(
            "forbidden axioms detected in security_theorem: [{}]",
            forbidden_axioms.join(", ")
        ));
    }
    if exit_ok && !saw_security_theorem {
        errors.push("missing `#print axioms security_theorem` confirmation in Lean output".to_string());
    }

    let accepted = exit_ok && forbidden_axioms.is_empty() && saw_security_theorem;
    LeanV3CertResult {
        accepted,
        elapsed_ms,
        axioms,
        forbidden_axioms,
        lean_source,
        stdout,
        stderr,
        error: if errors.is_empty() {
            None
        } else {
            Some(errors.join("; "))
        },
    }
}

// ============================================================================
// 5. Lean CoreV3 Expression/Program Emitter Helper (for Differential Tests)
// ============================================================================

fn lean_quote(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Emit a Lean 4 `ProofOven.Kernel.CoreV3.CoreExpr` literal.
pub fn emit_lean_core_expr(e: &CoreExpr) -> String {
    match e {
        CoreExpr::Var(v) => format!("(.var {})", lean_quote(v)),
        CoreExpr::BoolLit(b) => format!("(.boolLit {})", if *b { "true" } else { "false" }),
        CoreExpr::NatLit(n) => format!("(.natLit {})", n),
        CoreExpr::AdvInit => ".advInit".to_string(),
        CoreExpr::GGen => ".gGen".to_string(),
        CoreExpr::GExp(a) => format!("(.gExp {})", emit_lean_core_expr(a)),
        CoreExpr::GMul(a, b) => {
            format!("(.gMul {} {})", emit_lean_core_expr(a), emit_lean_core_expr(b))
        }
        CoreExpr::GPow(a, b) => {
            format!("(.gPow {} {})", emit_lean_core_expr(a), emit_lean_core_expr(b))
        }
        CoreExpr::GInv(a) => format!("(.gInv {})", emit_lean_core_expr(a)),
        CoreExpr::NatAdd(a, b) => {
            format!(
                "(.natAdd {} {})",
                emit_lean_core_expr(a),
                emit_lean_core_expr(b)
            )
        }
        CoreExpr::NatMul(a, b) => {
            format!(
                "(.natMul {} {})",
                emit_lean_core_expr(a),
                emit_lean_core_expr(b)
            )
        }
        CoreExpr::Pair(a, b) => {
            format!("(.pair {} {})", emit_lean_core_expr(a), emit_lean_core_expr(b))
        }
        CoreExpr::Fst(a) => format!("(.fst {})", emit_lean_core_expr(a)),
        CoreExpr::Snd(a) => format!("(.snd {})", emit_lean_core_expr(a)),
        CoreExpr::Ite(c, t, f) => format!(
            "(.ite {} {} {})",
            emit_lean_core_expr(c),
            emit_lean_core_expr(t),
            emit_lean_core_expr(f)
        ),
        CoreExpr::EqBool(a, b) => {
            format!(
                "(.eqBool {} {})",
                emit_lean_core_expr(a),
                emit_lean_core_expr(b)
            )
        }
        CoreExpr::EqGroup(a, b) => {
            format!(
                "(.eqGroup {} {})",
                emit_lean_core_expr(a),
                emit_lean_core_expr(b)
            )
        }
        CoreExpr::WrongOp { tag, args } => {
            let emitted: Vec<String> = args.iter().map(emit_lean_core_expr).collect();
            format!("(.wrongOp {} [{}])", lean_quote(tag), emitted.join(", "))
        }
    }
}

/// Emit a Lean 4 `ProofOven.Kernel.CoreV3.CoreProg` list literal.
pub fn emit_lean_core_prog(prog: &[CoreStmt]) -> String {
    let items: Vec<String> = prog
        .iter()
        .map(|s| match s {
            CoreStmt::SampleScalar { var } => format!(".sampleScalar {}", lean_quote(var)),
            CoreStmt::SampleBool { var } => format!(".sampleBool {}", lean_quote(var)),
            CoreStmt::LetBind { var, expr } => {
                format!(".letBind {} {}", lean_quote(var), emit_lean_core_expr(expr))
            }
            CoreStmt::AdvChoose {
                m0,
                m1,
                st_out,
                st_in,
                arg,
            } => format!(
                ".advChoose {} {} {} {} {}",
                lean_quote(m0),
                lean_quote(m1),
                lean_quote(st_out),
                emit_lean_core_expr(st_in),
                emit_lean_core_expr(arg)
            ),
            CoreStmt::AdvGuess {
                out,
                st_out,
                st_in,
                c1,
                c2,
            } => format!(
                ".advGuess {} {} {} {} {}",
                lean_quote(out),
                lean_quote(st_out),
                emit_lean_core_expr(st_in),
                emit_lean_core_expr(c1),
                emit_lean_core_expr(c2)
            ),
            CoreStmt::ReturnBool { expr } => {
                format!(".returnBool {}", emit_lean_core_expr(expr))
            }
        })
        .collect();
    format!("[{}]", items.join(", "))
}
