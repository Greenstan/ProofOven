use std::collections::BTreeSet;

use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::{
    parse_threat_models,
    IdealizedModel,
    ProtoStmt,
    Span,
    Spanned,
    Stmt,
    TheoremHeaders,
    TopDecl,
};

use crate::bound_algebra::format_expr_compact;

use super::context::ProofContext;
use super::helpers_ast::{mentions_rom_or_fs, mentions_zkp, collect_expr_idents};
use super::helpers_decls::scoped_key;
use super::helpers_builtins::combine_verdict;
use super::helpers_params::is_quantum_threat_text;

impl<'a> ProofContext<'a> {
    pub(super) fn check_l3_loop_termination(
        &self,
        overall_verdict: &mut OvenVerdict,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        let src = &self.ir.ast.source;
        for decl in &self.all_decls {
            match &decl.node {
                TopDecl::Fn { name, body, .. } => {
                    let header_end = body
                        .first()
                        .map(|s| s.span.start)
                        .unwrap_or(decl.span.end)
                        .min(src.len());
                    let header_start = decl.span.start.min(header_end);
                    let header_slice = &src[header_start..header_end];
                    let has_decreases = header_slice.contains("decreases");
                    if !has_decreases {
                        self.scan_stmts_unbounded_loops(
                            body,
                            &format!("fn {name}"),
                            overall_verdict,
                            diags,
                        );
                    }
                }
                TopDecl::Game { name, body, .. } => {
                    self.scan_stmts_unbounded_loops(
                        body,
                        &format!("game {name}"),
                        overall_verdict,
                        diags,
                    );
                }
                TopDecl::Simulator { name, body, .. } => {
                    self.scan_stmts_unbounded_loops(
                        body,
                        &format!("simulator {name}"),
                        overall_verdict,
                        diags,
                    );
                }
                TopDecl::Protocol { name, body, .. } => {
                    self.scan_proto_unbounded_loops(
                        body,
                        &format!("protocol {name}"),
                        overall_verdict,
                        diags,
                    );
                }
                _ => {}
            }
        }
    }

    fn scan_proto_unbounded_loops(
        &self,
        stmts: &[Spanned<ProtoStmt>],
        owner: &str,
        overall_verdict: &mut OvenVerdict,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        for ps in stmts {
            match &ps.node {
                ProtoStmt::ManualRound { body, .. }
                | ProtoStmt::LoopRound { body, .. }
                | ProtoStmt::Phase { body, .. } => {
                    self.scan_proto_unbounded_loops(body, owner, overall_verdict, diags);
                }
                ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                    self.scan_stmts_unbounded_loops(body, owner, overall_verdict, diags);
                }
                ProtoStmt::Stmt(s) => {
                    self.scan_stmt_unbounded_loop(s, ps.span, owner, overall_verdict, diags);
                }
                _ => {}
            }
        }
    }

    fn scan_stmts_unbounded_loops(
        &self,
        stmts: &[Spanned<Stmt>],
        owner: &str,
        overall_verdict: &mut OvenVerdict,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        for s in stmts {
            self.scan_stmt_unbounded_loop(&s.node, s.span, owner, overall_verdict, diags);
        }
    }

    fn scan_stmt_unbounded_loop(
        &self,
        stmt: &Stmt,
        span: Span,
        owner: &str,
        overall_verdict: &mut OvenVerdict,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        match stmt {
            Stmt::While {
                expected_iters,
                body,
                ..
            } => {
                if expected_iters.is_none() {
                    *overall_verdict = combine_verdict(*overall_verdict, OvenVerdict::Burnt);
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_REJECT_NONTERM",
                            OvenVerdict::Burnt,
                            span,
                            format!(
                                "unbounded rejection/while loop in '{owner}' lacks termination proof (`@ expected_iters(...)` or `decreases`) at L3"
                            ),
                        )
                        .with_cause(BurnCause::CapabilityGap)
                        .with_repair("Annotate the rejection loop with `(@ expected_iters(k))` or add a `decreases` measure on the enclosing function."),
                    );
                }
                self.scan_stmts_unbounded_loops(body, owner, overall_verdict, diags);
            }
            Stmt::Loop { body } => {
                *overall_verdict = combine_verdict(*overall_verdict, OvenVerdict::Burnt);
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_REJECT_NONTERM",
                        OvenVerdict::Burnt,
                        span,
                        format!(
                            "unbounded `loop` in '{owner}' lacks termination proof (`@ expected_iters(...)` or `decreases`) at L3"
                        ),
                    )
                    .with_cause(BurnCause::CapabilityGap)
                    .with_repair("Replace `loop:` with a bounded `for` loop or a `while ... (@ expected_iters(k)):` rejection loop."),
                );
                self.scan_stmts_unbounded_loops(body, owner, overall_verdict, diags);
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                self.scan_stmts_unbounded_loops(then_branch, owner, overall_verdict, diags);
                if let Some(eb) = else_branch {
                    self.scan_stmts_unbounded_loops(eb, owner, overall_verdict, diags);
                }
            }
            Stmt::For { body, .. } => {
                self.scan_stmts_unbounded_loops(body, owner, overall_verdict, diags);
            }
            Stmt::Match { arms, .. } => {
                for (_, ab) in arms {
                    self.scan_stmts_unbounded_loops(ab, owner, overall_verdict, diags);
                }
            }
            _ => {}
        }
    }

    pub(super) fn collect_theorem_models(&self, headers: &TheoremHeaders) -> Vec<IdealizedModel> {
        let mut models = Vec::new();
        if let Some(t) = &headers.threat {
            models.extend(parse_threat_models(t));
        }
        if let Some(claim) = &headers.claim {
            let mut idents = BTreeSet::new();
            collect_expr_idents(&claim.node, &mut idents);
            for id in idents {
                if let Some(pt) = self.protocol_threats.get(&id) {
                    models.extend(parse_threat_models(pt));
                }
            }
        }
        models
    }

    pub(super) fn has_agm_or_ggm_in_scope(&self, headers: &TheoremHeaders) -> bool {
        self.collect_theorem_models(headers)
            .iter()
            .any(|m| matches!(m, IdealizedModel::Agm(_) | IdealizedModel::Ggm(_)))
    }

    pub(super) fn has_quantum_threat_in_scope(&self, headers: &TheoremHeaders) -> bool {
        if headers
            .threat
            .as_deref()
            .is_some_and(is_quantum_threat_text)
        {
            return true;
        }
        if let Some(claim) = &headers.claim {
            let mut idents = BTreeSet::new();
            collect_expr_idents(&claim.node, &mut idents);
            for id in idents {
                if let Some(pt) = self.protocol_threats.get(&id) {
                    if is_quantum_threat_text(pt) {
                        return true;
                    }
                }
            }
        }
        false
    }

    pub(super) fn infer_corrupted_parties_from_sim_name(&self, sim_name: &str) -> BTreeSet<String> {
        let mut corrupted = BTreeSet::new();
        if let Some(rest) = sim_name
            .strip_prefix("Sim_")
            .or_else(|| sim_name.strip_prefix("sim_"))
        {
            for p in &self.secrets.all_parties {
                if p.eq_ignore_ascii_case(rest) {
                    corrupted.insert(p.clone());
                }
            }
        }
        corrupted
    }

    pub(super) fn has_rom_or_fs_in_scope(&self, headers: &TheoremHeaders) -> bool {
        if self.has_file_rom_or_fs {
            return true;
        }
        if let Some(threat) = &headers.threat {
            if mentions_rom_or_fs(threat) {
                return true;
            }
        }
        for expr in headers.requires.iter().chain(headers.assuming.iter()) {
            if mentions_rom_or_fs(&format_expr_compact(&expr.node)) {
                return true;
            }
        }
        false
    }

    pub(super) fn has_zkp_in_scope(&self, headers: &TheoremHeaders) -> bool {
        if self.has_file_zkp {
            return true;
        }
        for expr in headers.requires.iter().chain(headers.assuming.iter()) {
            if mentions_zkp(&format_expr_compact(&expr.node)) {
                return true;
            }
        }
        false
    }

    pub(super) fn resolve_lemma_key(&self, current_scope: &str, raw_name: &str) -> Option<String> {
        let clean = raw_name.trim();
        if clean.is_empty() {
            return None;
        }
        if let Some((mod_path, tail)) = clean.rsplit_once('.') {
            let exact = scoped_key(mod_path, tail);
            if self.lemma_keys.contains(&exact) {
                return Some(exact);
            }
            if !current_scope.is_empty() {
                let rel = scoped_key(&format!("{current_scope}.{mod_path}"), tail);
                if self.lemma_keys.contains(&rel) {
                    return Some(rel);
                }
            }
        }
        let mut parts: Vec<&str> = if current_scope.is_empty() {
            Vec::new()
        } else {
            current_scope.split('.').collect()
        };
        loop {
            let key = scoped_key(&parts.join("."), clean);
            if self.lemma_keys.contains(&key) {
                return Some(key);
            }
            if parts.is_empty() {
                break;
            }
            parts.pop();
        }
        None
    }

}
