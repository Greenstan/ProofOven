//! Static validation for protocol/functionality header clauses (Spec 14
//! PRO-03, PRO-20, PRO-26) and stub constraint tags (Spec 14 DCL-18).

use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::assumptions::{
    canonical_assumption_name, is_generic_metavariable_name, is_known_capability_name,
    is_numeric_assumption_arg, is_precondition_expr, is_resolved_assumption_base,
    lookup_curve_name, lookup_stdlib_primitive_name, parse_assumption_parts,
    parse_rsa_modulus_bits, split_assumption_base,
};
use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::format_expr;
use crate::primitives::{CapTag, ViewTrait};
use crate::resolve::ThreatLevel;

// `RandomOracle` is canonical (Step 8b, STD-28); `ROM` is the deprecated alias and still accepted.
const ALLOWED_ORACLE_MODELS: &[&str] = &["RandomOracle", "ROM", "QROM", "AGM", "GGM"];

struct ScopeIndex {
    declared_assumptions: BTreeSet<String>,
    imported_assumptions: BTreeSet<String>,
    imported_notions: BTreeSet<String>,
    declared_names: BTreeSet<String>,
    prefixes: BTreeSet<String>,
}

impl ScopeIndex {
    fn collect(decls: &[&Spanned<TopDecl>]) -> Self {
        let mut idx = Self {
            declared_assumptions: BTreeSet::new(),
            imported_assumptions: BTreeSet::new(),
            imported_notions: BTreeSet::new(),
            declared_names: BTreeSet::new(),
            prefixes: BTreeSet::new(),
        };
        for decl in decls {
            idx.collect_decl(&decl.node);
        }
        idx
    }

    fn collect_params(&mut self, params: &[Param]) {
        for p in params {
            self.declared_names.insert(p.name.clone());
        }
    }

    fn collect_decl(&mut self, decl: &TopDecl) {
        match decl {
            TopDecl::Assumption { name, params, .. } => {
                let base = name.split('(').next().unwrap_or(name).trim();
                self.declared_assumptions.insert(base.to_ascii_lowercase());
                self.declared_names.insert(base.to_string());
                self.prefixes.insert(base.to_string());
                self.collect_params(params);
            }
            TopDecl::Import(items) => {
                for imp in items {
                    let is_assump = imp.path.len() >= 2
                        && imp.path[0].eq_ignore_ascii_case("std")
                        && imp.path[1].eq_ignore_ascii_case("assump");
                    let is_notion = imp.path.len() >= 2
                        && imp.path[0].eq_ignore_ascii_case("std")
                        && imp.path[1].eq_ignore_ascii_case("notions");
                    if is_assump {
                        if let Some(alias) = &imp.alias {
                            self.imported_assumptions
                                .insert(alias.to_ascii_lowercase());
                        }
                        if let Some(last) = imp.path.last() {
                            if last != "*" {
                                self.imported_assumptions
                                    .insert(last.to_ascii_lowercase());
                            }
                        }
                        for g in &imp.group {
                            if g != "*" {
                                self.imported_assumptions.insert(g.to_ascii_lowercase());
                            }
                        }
                    }
                    if is_notion {
                        if let Some(alias) = &imp.alias {
                            self.imported_notions.insert(alias.to_ascii_lowercase());
                        }
                        if let Some(last) = imp.path.last() {
                            if last != "*" {
                                self.imported_notions
                                    .insert(last.to_ascii_lowercase());
                            }
                        }
                        for g in &imp.group {
                            if g != "*" {
                                self.imported_notions.insert(g.to_ascii_lowercase());
                            }
                        }
                    }
                    if let Some(alias) = &imp.alias {
                        self.declared_names.insert(alias.clone());
                    }
                    if let Some(last) = imp.path.last() {
                        if last != "*" {
                            self.declared_names.insert(last.clone());
                        }
                    }
                    for g in &imp.group {
                        if g != "*" {
                            self.declared_names.insert(g.clone());
                        }
                    }
                }
            }
            TopDecl::Module { name, params, .. }
            | TopDecl::Scheme { name, params, .. }
            | TopDecl::Algebra { name, params, .. }
            | TopDecl::Functionality { name, params, .. }
            | TopDecl::Protocol { name, params, .. }
            | TopDecl::Reduction { name, params, .. }
            | TopDecl::Stub { name, params, .. }
            | TopDecl::Oracle { name, params, .. } => {
                self.declared_names.insert(name.clone());
                self.prefixes.insert(name.clone());
                self.collect_params(params);
            }
            TopDecl::Fn { name, .. } => {
                self.declared_names.insert(name.clone());
                self.prefixes.insert(name.clone());
            }
            TopDecl::Game { name, params, .. } => {
                self.declared_names.insert(name.clone());
                self.collect_params(params);
            }
            TopDecl::Simulator { name, .. }
            | TopDecl::Const { name, .. }
            | TopDecl::TypeAlias { name, .. }
            | TopDecl::Struct { name, .. }
            | TopDecl::Enum { name, .. }
            | TopDecl::SBox { name, .. }
            | TopDecl::ZkTx { name, .. }
            | TopDecl::Scenario { name, .. }
            | TopDecl::Detector { name, .. }
            | TopDecl::AttackModel { name, .. }
            | TopDecl::SecParam { name, .. }
            | TopDecl::Sketch { name, .. }
            | TopDecl::Theorem { name, .. }
            | TopDecl::Lemma { name, .. } => {
                self.declared_names.insert(name.clone());
                self.prefixes.insert(name.clone());
            }
            _ => {}
        }
    }

    fn arg_resolves(&self, arg: &str) -> bool {
        let trimmed = arg.trim();
        if trimmed.is_empty()
            || is_numeric_assumption_arg(trimmed)
            || parse_rsa_modulus_bits(trimmed).is_some()
            || lookup_curve_name(trimmed).is_some()
            || lookup_stdlib_primitive_name(trimmed).is_some()
            || is_generic_metavariable_name(trimmed)
        {
            return true;
        }
        if self.declared_names.contains(trimmed) {
            return true;
        }
        let low = trimmed.to_ascii_lowercase();
        if self
            .declared_names
            .iter()
            .any(|n| n.to_ascii_lowercase() == low)
        {
            return true;
        }
        // Named generic arguments like `n = 256` / `threshold: 3`.
        if let Some((_, rhs)) = trimmed.split_once('=') {
            if is_numeric_assumption_arg(rhs) || is_generic_metavariable_name(rhs.trim()) {
                return true;
            }
        }
        false
    }

    fn is_resolved_assumption(&self, raw: &str) -> bool {
        if is_resolved_assumption_base(
            raw,
            &self.declared_assumptions,
            &self.imported_assumptions,
            &self.imported_notions,
            &self.prefixes,
        ) {
            return true;
        }
        // Capability form `<Scheme|Primitive|ZKP>.<Capability>`.
        let base = split_assumption_base(raw);
        if let Some((prefix, suffix)) = base.rsplit_once('.') {
            let prefix_ok = self.prefixes.contains(prefix)
                || lookup_stdlib_primitive_name(prefix).is_some()
                || prefix.eq_ignore_ascii_case("ZKP")
                || prefix.eq_ignore_ascii_case("SigmaBullets");
            if prefix_ok && is_known_capability_name(suffix) {
                return true;
            }
        }
        false
    }
}

fn compact_expr_text(expr: &Expr) -> String {
    canonical_assumption_name(&format_expr(expr))
}

/// Split compound assumption/requirement expressions (`|`, `and`, `or`, `not`, `implies`, `iff`).
fn assumption_atoms<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Binary { op: BinOp::BitOr | BinOp::Or | BinOp::And | BinOp::Implies | BinOp::Iff, lhs, rhs } => {
            assumption_atoms(&lhs.node, out);
            assumption_atoms(&rhs.node, out);
        }
        Expr::Unary { op: UnaryOp::Not, expr: inner } => assumption_atoms(&inner.node, out),
        other => out.push(other),
    }
}

fn check_assumption_like(
    decl_kind: &str,
    kind_label: &str,
    owner: &str,
    expr: &Expr,
    span: Span,
    idx: &ScopeIndex,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    if is_precondition_expr(expr) {
        return;
    }
    let raw = compact_expr_text(expr);
    if raw.is_empty() {
        return;
    }
    let (base, args) = parse_assumption_parts(&raw);
    if !idx.is_resolved_assumption(&base) {
        let message = format!(
            "{decl_kind} '{owner}' {} unknown {} '{raw}' (not declared in scope or registered in std.assump)",
            if kind_label == "assumes" { "assumes" } else { "requires" },
            if kind_label == "assumes" {
                "assumption"
            } else {
                "capability or assumption"
            }
        );
        let base_hint = split_assumption_base(&raw).split('(').next().unwrap_or(&raw);
        diags.push(
            DiagnosticEnvelope::error(
                "E_PROVER_UNKNOWN_ASSUMPTION",
                OvenVerdict::Underbaked,
                span,
                message,
            )
            .with_cause(BurnCause::CapabilityGap)
            .with_repair(format!(
                "Declare `assumption {}:` in scope, use a standard assumption from `std.assump.*`, or use a declared capability `<Scheme>.<Capability>`.",
                base_hint
            )),
        );
        return;
    }
    for arg in &args {
        if !idx.arg_resolves(arg) {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_UNKNOWN_ASSUMPTION_ARG",
                    OvenVerdict::Underbaked,
                    span,
                    format!(
                        "{decl_kind} '{owner}' {} `{base}({arg})` with unresolved assumption argument '{arg}' (not a stdlib primitive, declared algebra/scheme/function, curve, or generic metavariable)",
                        if kind_label == "assumes" { "assumes" } else { "requires" }
                    ),
                )
                .with_cause(BurnCause::CapabilityGap)
                .with_repair(format!(
                    "Name a catalogued stdlib primitive (e.g. `AES128`, `Curve.P256`), a declared algebra/scheme/function, or a generic parameter instead of `{arg}`."
                )),
            );
        }
    }
}

fn check_oracle_model(
    owner: &str,
    oname: &str,
    expr: &Expr,
    span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let model_err = match expr {
        Expr::Call { callee, args, .. } => {
            let model = match &callee.node { Expr::Ident(s) => s.as_str(), _ => "" };
            if !ALLOWED_ORACLE_MODELS.contains(&model) {
                Some(format!("unknown oracle model '{model}' for oracle '{oname}' in protocol '{owner}' (allowed: {})", ALLOWED_ORACLE_MODELS.join(", ")))
            } else if args.len() != 1 {
                Some(format!("oracle '{oname}' in protocol '{owner}' must pass exactly one model/tag argument (e.g. `{model}(\"tag\")`)"))
            } else if matches!(model, "RandomOracle" | "ROM" | "QROM")
                && !matches!(&args[0].value.node, Expr::Str(s) if !s.trim().is_empty())
            {
                Some(format!("oracle '{oname}' in protocol '{owner}' uses `{model}` with an empty or non-string tag; expected `{model}(\"...\")`"))
            } else {
                None
            }
        }
        _ => Some(format!("oracle '{oname}' in protocol '{owner}' must be declared as `oracles {oname}: RandomOracle(\"tag\")` (allowed models: {})", ALLOWED_ORACLE_MODELS.join(", "))),
    };
    if let Some(message) = model_err {
        diags.push(DiagnosticEnvelope::error("E_SYN_UNEXPECTED_TOKEN", OvenVerdict::Raw, span, message)
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!("Use a closed oracle model ({}), e.g. `oracles {oname}: RandomOracle(\"domain/tag\")`.", ALLOWED_ORACLE_MODELS.join(", "))));
    }
}

/// Returns `true` when `expr` is a declaration/path reference (`Foo`, `M.Foo`,
/// `Foo(args)`, or `M.Foo(args)`), rejecting literals and compound expressions.
pub fn is_valid_decl_ref_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(_) => true,
        Expr::Field { base, .. } => is_valid_decl_ref_path(&base.node),
        Expr::Call { callee, .. } => is_valid_decl_ref_path(&callee.node),
        _ => false,
    }
}

fn is_valid_decl_ref_path(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(_) => true,
        Expr::Field { base, .. } => is_valid_decl_ref_path(&base.node),
        _ => false,
    }
}

pub fn check_protocol_header_clauses(
    decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let idx = ScopeIndex::collect(decls);

    for decl in decls {
        match &decl.node {
            TopDecl::Protocol {
                name,
                parties,
                realizes,
                requires,
                assuming,
                oracles,
                channels,
                body,
                ..
            } => {
                // Kimi:RT-5-9: reject literal / non-path `realizes` targets at check time.
                if let Some(r) = realizes {
                    if !is_valid_decl_ref_expr(&r.node) {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_TYPE_MISMATCH",
                                OvenVerdict::Raw,
                                r.span,
                                format!(
                                    "protocol '{name}' `realizes` clause must name a functionality identifier or path, got `{}`",
                                    format_expr(&r.node)
                                ),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair(
                                "Write `realizes <FunctionalityName>` referencing a declared `functionality` in scope.",
                            ),
                        );
                    }
                }
                // PRO-19 / REM-03: `channels` protocol clauses are not implemented.
                for ch in channels {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_SYN_UNEXPECTED_TOKEN",
                            OvenVerdict::Raw,
                            ch.span,
                            format!(
                                "protocol '{name}' uses the unsupported `channels` clause (`{}`)",
                                ch.node.trim()
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(
                            "Remove `channels:`; message arrows `A -> B: expr` already record views and channels.",
                        ),
                    );
                }
                // PRO-03: reject duplicate party labels.
                let mut seen_parties = BTreeSet::new();
                for p in parties {
                    if !seen_parties.insert(p.as_str()) {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_DUPLICATE_DECL",
                                OvenVerdict::Raw,
                                decl.span,
                                format!("duplicate party '{p}' in protocol '{name}' `parties:` list"),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair(format!(
                                "List each party once in protocol '{name}' (remove the duplicate '{p}')."
                            )),
                        );
                    }
                }
                check_deliver_leak_proto(name, body, &BTreeSet::new(), false, diags);
                // PRO-03: validate `requires` capabilities/assumptions.
                for r in requires {
                    let mut atoms = Vec::new();
                    assumption_atoms(&r.node, &mut atoms);
                    for atom in atoms {
                        check_assumption_like("protocol", "requires", name, atom, r.span, &idx, diags);
                    }
                }
                // PRO-03: validate `assuming` assumptions (same code/message as prover for dedup).
                for a in assuming {
                    let mut atoms = Vec::new();
                    assumption_atoms(&a.node, &mut atoms);
                    for atom in atoms {
                        let raw = compact_expr_text(atom);
                        if !raw.is_empty() && !idx.is_resolved_assumption(&raw) {
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_PROVER_UNKNOWN_ASSUMPTION",
                                    OvenVerdict::Underbaked,
                                    a.span,
                                    format!(
                                        "protocol '{name}' assumes unknown assumption '{raw}' (not declared in scope or registered in std.assump)"
                                    ),
                                )
                                .with_cause(BurnCause::CapabilityGap)
                                .with_repair(format!(
                                    "Declare `assumption {}:` in scope or use a standard assumption from `std.assump.*`.",
                                    split_assumption_base(&raw)
                                )),
                            );
                        } else if !raw.is_empty() {
                            let (_, args) = parse_assumption_parts(&raw);
                            for arg in args {
                                if !idx.arg_resolves(&arg) {
                                    diags.push(
                                        DiagnosticEnvelope::error(
                                            "E_PROVER_UNKNOWN_ASSUMPTION_ARG",
                                            OvenVerdict::Underbaked,
                                            a.span,
                                            format!(
                                                "protocol '{name}' assumes `{raw}` with unresolved assumption argument '{arg}' (not a stdlib primitive, declared algebra/scheme/function, curve, or generic metavariable)"
                                            ),
                                        )
                                        .with_cause(BurnCause::CapabilityGap)
                                        .with_repair(format!(
                                            "Name a catalogued stdlib primitive (e.g. `AES128`, `Curve.P256`), a declared algebra/scheme/function, or a generic parameter instead of `{arg}`."
                                        )),
                                    );
                                }
                            }
                        }
                    }
                }
                // PRO-03: closed oracle-model enum + duplicate oracle names.
                let mut seen_oracles = BTreeSet::new();
                for (oname, oexpr) in oracles {
                    if !seen_oracles.insert(oname.as_str()) {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_DUPLICATE_DECL",
                                OvenVerdict::Raw,
                                oexpr.span,
                                format!("duplicate oracle declaration '{oname}' in protocol '{name}'"),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair(format!(
                                "Give each oracle in protocol '{name}' a distinct name."
                            )),
                        );
                    }
                    check_oracle_model(name, oname, &oexpr.node, oexpr.span, diags);
                }
            }
            TopDecl::Functionality { name, parties, leakage, body, .. } => {
                let declared_leaks: BTreeSet<&str> =
                    leakage.iter().map(|(n, _)| n.as_str()).collect();
                let proto_checked = check_deliver_leak_proto(
                    name,
                    body,
                    &declared_leaks,
                    true,
                    diags,
                );
                let _ = proto_checked;
                let mut seen_parties = BTreeSet::new();
                for p in parties {
                    if !seen_parties.insert(p.as_str()) {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_DUPLICATE_DECL",
                                OvenVerdict::Raw,
                                decl.span,
                                format!("duplicate party '{p}' in functionality '{name}' `parties:` list"),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair(format!(
                                "List each party once in functionality '{name}' (remove the duplicate '{p}')."
                            )),
                        );
                    }
                }
            }
            TopDecl::Reduction {
                name,
                assumption: Some(assump),
                ..
            } => {
                // Kimi:RT-5-8: reject literal `reduction for 123:` and validate assumption
                // names regardless of whether the reduction has a flat body or method body.
                if !is_valid_decl_ref_expr(&assump.node) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            assump.span,
                            format!(
                                "reduction '{name}' `for` clause must name an assumption identifier or path, got `{}`",
                                format_expr(&assump.node)
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(
                            "Write `reduction ... for <Assumption>:` referencing a declared `assumption` or `std.assump.*` entry.",
                        ),
                    );
                } else {
                    let mut atoms = Vec::new();
                    assumption_atoms(&assump.node, &mut atoms);
                    for atom in atoms {
                        check_assumption_like(
                            "reduction",
                            "assumes",
                            name,
                            atom,
                            assump.span,
                            &idx,
                            diags,
                        );
                    }
                }
            }
            TopDecl::Theorem { name, headers, .. } | TopDecl::Lemma { name, headers, .. } => {
                let decl_kind = if matches!(&decl.node, TopDecl::Lemma { .. }) {
                    "lemma"
                } else {
                    "theorem"
                };
                for r in &headers.requires {
                    let mut atoms = Vec::new();
                    assumption_atoms(&r.node, &mut atoms);
                    for atom in atoms {
                        check_assumption_like(decl_kind, "requires", name, atom, r.span, &idx, diags);
                    }
                }
            }
            _ => {}
        }
    }
    crate::schemes::check_theorem_claim_notions(decls, diags);
}

fn check_deliver_leak_proto(
    name: &str,
    body: &[Spanned<ProtoStmt>],
    declared_leaks: &BTreeSet<&str>,
    in_functionality: bool,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    fn walk_stmts(
        name: &str,
        stmts: &[Spanned<Stmt>],
        declared_leaks: &BTreeSet<&str>,
        in_functionality: bool,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        for st in stmts {
            match &st.node {
                Stmt::Deliver { party: _, .. } => {
                    if !in_functionality {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_TYPE_MISMATCH",
                                OvenVerdict::Raw,
                                st.span,
                                format!(
                                    "`deliver` is only allowed inside a `functionality` handler, not in protocol `{name}`"
                                ),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair(
                                "Move ideal-world `deliver(...)` calls into a `functionality ... on input(...):` handler; protocols communicate with `->` or `send`.",
                            ),
                        );
                    }
                }
                Stmt::Leak(args) => {
                    if !in_functionality {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_TYPE_MISMATCH",
                                OvenVerdict::Raw,
                                st.span,
                                format!(
                                    "`leak` is only allowed inside a `functionality` handler, not in protocol `{name}`"
                                ),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair(
                                "Move `leak(...)` into a `functionality ...` handler and declare its policy under `leakage:`.",
                            ),
                        );
                    } else if !declared_leaks.is_empty() {
                        for a in args {
                            match &a.name {
                                Some(field) => {
                                    if !declared_leaks.contains(field.as_str()) {
                                        diags.push(
                                            DiagnosticEnvelope::error(
                                                "E_TYPE_MISMATCH",
                                                OvenVerdict::Raw,
                                                a.value.span,
                                                format!(
                                                    "functionality `{name}` leaks undeclared field `{field}`; declared leakage fields: [{}]",
                                                    declared_leaks.iter().copied().collect::<Vec<_>>().join(", ")
                                                ),
                                            )
                                            .with_cause(BurnCause::SyntaxOrTypeError)
                                            .with_repair(
                                                "Declare the leaked field in the functionality `leakage:` header or remove it from `leak(...)`.",
                                            ),
                                        );
                                    }
                                }
                                None => {
                                    diags.push(
                                        DiagnosticEnvelope::error(
                                            "E_TYPE_MISMATCH",
                                            OvenVerdict::Raw,
                                            a.value.span,
                                            format!(
                                                "functionality `{name}` has a declared `leakage:` policy; `leak(...)` must use named fields"
                                            ),
                                        )
                                        .with_cause(BurnCause::SyntaxOrTypeError)
                                        .with_repair(
                                            "Use named leakage fields, e.g. `leak(size = |x|)`.",
                                        ),
                                    );
                                }
                            }
                        }
                    }
                }
                Stmt::For { body, .. }
                | Stmt::While { body, .. }
                | Stmt::Loop { body } => {
                    walk_stmts(name, body, declared_leaks, in_functionality, diags);
                }
                Stmt::If { then_branch, else_branch, .. } => {
                    walk_stmts(name, then_branch, declared_leaks, in_functionality, diags);
                    if let Some(eb) = else_branch {
                        walk_stmts(name, eb, declared_leaks, in_functionality, diags);
                    }
                }
                Stmt::Match { arms, .. } => {
                    for (_, b) in arms {
                        walk_stmts(name, b, declared_leaks, in_functionality, diags);
                    }
                }
                _ => {}
            }
        }
    }
    fn walk_proto(
        name: &str,
        body: &[Spanned<ProtoStmt>],
        declared_leaks: &BTreeSet<&str>,
        in_functionality: bool,
        in_handler: bool,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        for ps in body {
            match &ps.node {
                ProtoStmt::ManualRound { body, .. }
                | ProtoStmt::LoopRound { body, .. }
                | ProtoStmt::Phase { body, .. } => {
                    walk_proto(name, body, declared_leaks, in_functionality, in_handler, diags);
                }
                ProtoStmt::PartyBlock { body, .. } => {
                    walk_stmts(name, body, declared_leaks, in_functionality && in_handler, diags);
                }
                ProtoStmt::OnHandler { body, .. } => {
                    walk_stmts(name, body, declared_leaks, in_functionality, diags);
                }
                ProtoStmt::Stmt(st) => {
                    let wrapped = [Spanned::new(st.clone(), ps.span)];
                    walk_stmts(
                        name,
                        &wrapped,
                        declared_leaks,
                        in_functionality && in_handler,
                        diags,
                    );
                }
                _ => {}
            }
        }
    }
    // In functionalities, only handler bodies may deliver/leak; top-level body
    // statements (not wrapped in OnHandler) are rejected as protocol-like.
    walk_proto(name, body, declared_leaks, in_functionality, false, diags);
}

fn scenario_expr_head<'a>(expr: &'a Expr) -> Option<&'a str> {
    match expr {
        Expr::Ident(s) => Some(s.as_str()),
        Expr::Call { callee, .. } => match &callee.node {
            Expr::Ident(s) => Some(s.as_str()),
            Expr::Field { field, .. } => Some(field.as_str()),
            _ => None,
        },
        Expr::Field { field, .. } => Some(field.as_str()),
        _ => None,
    }
}

/// Validate scenario `parties:` role/corruption entries and attack references
/// (Spec 14 PRO-09).
pub fn check_scenario_clauses(
    decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut functionality_parties: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for decl in decls {
        if let TopDecl::Functionality { name, parties, .. } = &decl.node {
            functionality_parties.insert(name.clone(), parties.iter().cloned().collect());
        }
    }
    let mut protocol_parties: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for decl in decls {
        if let TopDecl::Protocol {
            name,
            parties,
            realizes,
            ..
        } = &decl.node
        {
            let mut set: BTreeSet<String> = parties.iter().cloned().collect();
            if let Some(r) = realizes {
                if let Some(fname) = scenario_expr_head(&r.node) {
                    if let Some(fp) = functionality_parties.get(fname) {
                        set.extend(fp.iter().cloned());
                    }
                }
            }
            protocol_parties.insert(name.clone(), set);
        }
    }
    for decl in decls {
        let TopDecl::Scenario {
            name,
            target,
            parties,
            attacks,
            ..
        } = &decl.node
        else {
            continue;
        };
        let target_name = scenario_expr_head(&target.node);
        let expected_parties: Option<&BTreeSet<String>> = target_name.and_then(|t| {
            protocol_parties
                .get(t)
                .or_else(|| functionality_parties.get(t))
        });
        let attack_names: BTreeSet<&str> = attacks.iter().map(|a| a.node.name.as_str()).collect();
        let mut seen_scenario_parties = BTreeSet::new();
        for entry in parties {
            let trimmed = entry.trim();
            if trimmed.is_empty() { continue; }
            let (party, role) = match trimmed.split_once(char::is_whitespace) {
                Some((p, r)) => (p.trim(), r.trim()),
                None => (trimmed, ""),
            };
            if !seen_scenario_parties.insert(party) {
                diags.push(DiagnosticEnvelope::error("E_DUPLICATE_DECL", OvenVerdict::Raw, decl.span, format!("duplicate party '{party}' in scenario '{name}' `parties:` list"))
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!("List party '{party}' only once in scenario '{name}'.")));
            }
            if let Some(exp) = expected_parties {
                if !exp.is_empty() && !exp.contains(party) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            decl.span,
                            format!(
                                "scenario '{name}' assigns role to unknown party '{party}'; target '{target_name:?}' parties are [{}]",
                                exp.iter().cloned().collect::<Vec<_>>().join(", ")
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(
                            "Use a party declared by the target protocol/functionality, or remove the unknown entry.",
                        ),
                    );
                }
            }
            if role.is_empty() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        decl.span,
                        format!("scenario '{name}' party '{party}' is missing a corruption role"),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(
                        "Specify `honest`, `semi-honest`, or `malicious(<attack_name>)`.",
                    ),
                );
                continue;
            }
            let role_lower = role.to_ascii_lowercase();
            if role_lower == "honest"
                || role_lower == "semi-honest"
                || role_lower == "semi_honest"
                || role_lower == "corrupt"
            {
                continue;
            }
            if role_lower.starts_with("malicious(") && role.ends_with(')') {
                let atk = role[role.find('(').map(|i| i + 1).unwrap_or(0)..role.len() - 1].trim();
                if atk.is_empty() || !attack_names.contains(atk) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            decl.span,
                            format!(
                                "scenario '{name}' party '{party}' references undefined attack '{atk}'"
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(format!(
                            "Declare `attack {atk}:` in scenario '{name}' or use `honest`/`semi-honest`."
                        )),
                    );
                }
                continue;
            }
            diags.push(
                DiagnosticEnvelope::error(
                    "E_TYPE_MISMATCH",
                    OvenVerdict::Raw,
                    decl.span,
                    format!(
                        "scenario '{name}' party '{party}' has unknown corruption role `{role}`"
                    ),
                )
                .with_cause(BurnCause::SyntaxOrTypeError)
                .with_repair("Use `honest`, `semi-honest`, or `malicious(<attack_name>)`."),
            );
        }
    }
}

/// Validate closed stub constraint tags (Spec 14 DCL-18).
pub fn check_stub_constraints(
    decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for decl in decls {
        let TopDecl::Stub {
            name, constraints, ..
        } = &decl.node
        else {
            continue;
        };
        let mut prop_tags = BTreeSet::new();
        for p in &constraints.properties {
            if let Some(tag) = CapTag::parse(&p.node) {
                prop_tags.insert(tag);
            } else {
                diags.push(DiagnosticEnvelope::error("E_SYN_UNEXPECTED_TOKEN", OvenVerdict::Raw, p.span, format!("unknown stub property tag '{}' on stub '{name}'", p.node))
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!("Use a registered capability tag (e.g. AEAD, IND_CCA2, CONSTANT_TIME, PQ_SAFE) instead of '{}'.", p.node)));
            }
        }
        for v in &constraints.view {
            if ViewTrait::parse(&v.node).is_none() {
                diags.push(DiagnosticEnvelope::error("E_SYN_UNEXPECTED_TOKEN", OvenVerdict::Raw, v.span, format!("unknown stub view trait '{}' on stub '{name}'", v.node))
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!("Use a registered view trait (e.g. stateless, stateful, public_nonce) instead of '{}'.", v.node)));
            }
        }
        for f in &constraints.forbid {
            if let Some(tag) = CapTag::parse(&f.node) {
                if prop_tags.contains(&tag) {
                    diags.push(DiagnosticEnvelope::error("E_TYPE_MISMATCH", OvenVerdict::Raw, f.span, format!("stub '{name}' both requires and forbids capability tag '{}'", f.node))
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(format!("Remove '{}' from either `properties:` or `forbid:` on stub '{name}'.", f.node)));
                }
            } else {
                diags.push(DiagnosticEnvelope::error("E_SYN_UNEXPECTED_TOKEN", OvenVerdict::Raw, f.span, format!("unknown stub forbidden tag '{}' on stub '{name}'", f.node))
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!("Use a registered capability tag (e.g. QUANTUM_BROKEN, DETERMINISTIC) instead of '{}'.", f.node)));
            }
        }
        if let Some(t) = &constraints.threat {
            if ThreatLevel::parse(&t.node).is_none() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_SYN_UNEXPECTED_TOKEN",
                        OvenVerdict::Raw,
                        t.span,
                        format!("unknown stub threat level '{}' on stub '{name}'", t.node),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!(
                        "Use one of `PPT`, `QPT`, or `Unbounded` instead of '{}'.",
                        t.node
                    )),
                );
            }
        }
    }
}
