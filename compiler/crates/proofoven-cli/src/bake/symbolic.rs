use crate::render::{RenderConfig, render_diagnostics};
use proofoven_cryptanalysis::symbolic_msr::SymbolicProtocolReport;
use proofoven_engines::{CombinedVerificationResult, EngineSelection, EngineVerdictKind};
use proofoven_ir::{DiagnosticEnvelope, TypedIr};

#[derive(Debug, Clone, serde::Serialize)]
pub(super) struct SymbolicEnginePassOutput {
    pub(super) engine_requested: String,
    pub(super) shadow_enabled: bool,
    pub(super) results: Vec<CombinedVerificationResult>,
    pub(super) native_reports: Vec<SymbolicProtocolReport>,
    pub(super) shadow_reports: Vec<SymbolicProtocolReport>,
    pub(super) shadow_notes: Vec<String>,
    pub(super) disagreement_or_replay_failed: bool,
    pub(super) unavailable: bool,
    pub(super) model_illformed: bool,
}

pub(super) fn parse_engine_selection(raw: Option<&str>) -> Result<(EngineSelection, bool, String), String> {
    let Some(s) = raw else {
        return Ok((EngineSelection::Auto, false, "auto".to_string()));
    };
    let norm = s.trim().to_ascii_lowercase();
    match norm.as_str() {
        "auto" => Ok((EngineSelection::Auto, false, norm)),
        "tamarin" => Ok((EngineSelection::Tamarin, true, norm)),
        "proverif" => Ok((EngineSelection::ProVerif, true, norm)),
        "both" => Ok((EngineSelection::Both, true, norm)),
        "native" => Ok((EngineSelection::Native, true, norm)),
        _ => Err(format!(
            "invalid --engine value `{s}` (expected auto|tamarin|proverif|both|native)"
        )),
    }
}

pub(super) struct CollectedProtocolEntry {
    pub(super) name: String,
    pub(super) path: Vec<usize>,
    pub(super) is_top_level: bool,
    pub(super) has_security_header: bool,
}

pub(super) fn collect_protocol_entries_with_network(
    items: &[proofoven_syntax::Spanned<proofoven_syntax::TopDecl>],
    prefix: &mut Vec<usize>,
    out: &mut Vec<CollectedProtocolEntry>,
) {
    use proofoven_syntax::{ProtoStmt, Stmt, TopDecl};
    fn proto_has_send(body: &[proofoven_syntax::Spanned<ProtoStmt>]) -> bool {
        body.iter().any(|ps| match &ps.node {
            ProtoStmt::SendArrow { .. } => true,
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => proto_has_send(body),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                body.iter().any(|s| matches!(s.node, Stmt::Send { .. }))
            }
            ProtoStmt::Stmt(Stmt::Send { .. }) => true,
            _ => false,
        })
    }
    for (idx, item) in items.iter().enumerate() {
        prefix.push(idx);
        match &item.node {
            TopDecl::Protocol {
                name,
                realizes,
                requires,
                assuming,
                threat,
                body,
                ..
            } if proto_has_send(body) => {
                let has_security_header = threat.is_some()
                    || realizes.is_some()
                    || !assuming.is_empty()
                    || !requires.is_empty();
                out.push(CollectedProtocolEntry {
                    name: name.clone(),
                    path: prefix.clone(),
                    is_top_level: prefix.len() == 1,
                    has_security_header,
                });
            }
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                collect_protocol_entries_with_network(body, prefix, out);
            }
            _ => {}
        }
        prefix.pop();
    }
}

fn filter_protocols_for_entry(
    items: &[proofoven_syntax::Spanned<proofoven_syntax::TopDecl>],
    prefix: &mut Vec<usize>,
    entry: &CollectedProtocolEntry,
) -> Vec<proofoven_syntax::Spanned<proofoven_syntax::TopDecl>> {
    use proofoven_syntax::TopDecl;
    let mut kept = Vec::with_capacity(items.len());
    for (idx, item) in items.iter().enumerate() {
        prefix.push(idx);
        let is_target = prefix.as_slice() == entry.path.as_slice();
        match &item.node {
            TopDecl::Protocol { .. } => {
                // Keep the selected protocol in place inside its enclosing Module
                // (or Algebra/Scheme/Impl container) so container-local `fn`
                // declarations stay in scope for symbolic lowering; drop siblings.
                if is_target {
                    kept.push(item.clone());
                }
            }
            TopDecl::Module { .. }
            | TopDecl::Algebra { .. }
            | TopDecl::Scheme { .. }
            | TopDecl::Impl { .. } => {
                let mut cloned = item.clone();
                match &mut cloned.node {
                    TopDecl::Module { body, .. }
                    | TopDecl::Algebra { body, .. }
                    | TopDecl::Scheme { body, .. }
                    | TopDecl::Impl { body, .. } => {
                        *body = filter_protocols_for_entry(body, prefix, entry);
                    }
                    _ => {}
                }
                kept.push(cloned);
            }
            _ => kept.push(item.clone()),
        }
        prefix.pop();
    }
    kept
}

pub(super) fn extract_single_protocol_ast(
    ast: &proofoven_syntax::SourceFile,
    entry: &CollectedProtocolEntry,
) -> proofoven_syntax::SourceFile {
    let mut prefix = Vec::new();
    let filtered_items = filter_protocols_for_entry(&ast.items, &mut prefix, entry);
    let mut single_ast = ast.clone();
    single_ast.items = filtered_items;
    single_ast
}

pub(super) fn protocol_has_security_header(ir: &TypedIr, proto_name: &str) -> bool {
    ir.proto_items.iter().any(|p| {
        p.name == proto_name
            && (p.threat.is_some()
                || p.realizes.is_some()
                || !p.assuming.is_empty()
                || !p.requires.is_empty())
    })
}

pub(super) fn render_diagnostics_exit6_aware(
    filename: &str,
    source: &str,
    diags: &[DiagnosticEnvelope],
    cfg: &RenderConfig,
) -> Vec<String> {
    let mut lines = Vec::new();
    let mut others = Vec::new();
    for d in diags {
        match d.code.as_str() {
            "E_ENGINE_DISAGREEMENT" | "E_ENGINE_REPLAY_FAILED" => {
                let tag = if d.code == "E_ENGINE_REPLAY_FAILED" {
                    "REPLAY-FAILED"
                } else {
                    "ENGINE-DISAGREEMENT"
                };
                lines.push(format!(
                    "[{}] (error · {}) {}",
                    cfg.crimson(&d.code),
                    cfg.crimson(tag),
                    d.message
                ));
            }
            _ => others.push(d.clone()),
        }
    }
    if !others.is_empty() {
        lines.extend(render_diagnostics(filename, source, &others, cfg));
    }
    lines
}

pub(super) fn symbolic_exit6_label(sp: &SymbolicEnginePassOutput) -> &'static str {
    let has_disagreement = sp
        .results
        .iter()
        .any(|r| r.verdict == EngineVerdictKind::EngineDisagreement);
    let has_replay_failed = sp
        .results
        .iter()
        .any(|r| r.verdict == EngineVerdictKind::ReplayFailed);
    match (has_disagreement, has_replay_failed) {
        (true, true) => "ENGINE-DISAGREEMENT / REPLAY-FAILED",
        (false, true) => "REPLAY-FAILED",
        _ => "ENGINE-DISAGREEMENT",
    }
}

pub(super) fn protocol_covered_by_theorem(ast: &proofoven_syntax::SourceFile, proto_name: &str) -> bool {
    use proofoven_syntax::{Expr, TopDecl};
    fn claim_mentions(expr: &Expr, name: &str) -> bool {
        match expr {
            Expr::Ident(id) => id == name,
            Expr::Realizes { proto, .. } => claim_mentions(&proto.node, name),
            Expr::Binary { lhs, rhs, .. } => {
                claim_mentions(&lhs.node, name) || claim_mentions(&rhs.node, name)
            }
            Expr::Call { callee, args, .. } => {
                claim_mentions(&callee.node, name)
                    || args.iter().any(|a| claim_mentions(&a.value.node, name))
            }
            Expr::Field { base, .. } => claim_mentions(&base.node, name),
            _ => false,
        }
    }
    fn walk(items: &[proofoven_syntax::Spanned<TopDecl>], proto_name: &str) -> bool {
        items.iter().any(|it| match &it.node {
            TopDecl::Theorem { headers, .. } | TopDecl::Lemma { headers, .. } => headers
                .claim
                .as_ref()
                .is_some_and(|c| claim_mentions(&c.node, proto_name)),
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => walk(body, proto_name),
            _ => false,
        })
    }
    walk(&ast.items, proto_name)
}
