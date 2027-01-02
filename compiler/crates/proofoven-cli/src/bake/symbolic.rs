use crate::render::{RenderConfig, render_diagnostics};
use proofoven_cryptanalysis::symbolic_msr::SymbolicProtocolReport;
use proofoven_engines::{CombinedVerificationResult, EngineSelection, EngineVerdictKind};
use proofoven_ir::{DiagnosticEnvelope, TypedIr};

#[derive(Debug, Clone, serde::Serialize)]
pub(super) struct SymbolicEnginePassOutput {
    pub(super) engine_requested: String,
    pub(super) shadow_enabled: bool,
    pub(super) results: Vec<CombinedVerificationResult>,
    #[serde(skip)]
    pub(super) result_qualified_names: Vec<String>,
    #[serde(skip)]
    pub(super) result_has_security_header: Vec<bool>,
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
    pub(super) qualified_name: String,
    pub(super) path: Vec<usize>,
    pub(super) is_top_level: bool,
    pub(super) has_security_header: bool,
}

pub(super) fn collect_protocol_entries_with_network(
    items: &[proofoven_syntax::Spanned<proofoven_syntax::TopDecl>],
    prefix: &mut Vec<usize>,
    out: &mut Vec<CollectedProtocolEntry>,
) {
    collect_protocol_entries_with_network_scoped(items, "", prefix, out);
}

fn collect_protocol_entries_with_network_scoped(
    items: &[proofoven_syntax::Spanned<proofoven_syntax::TopDecl>],
    mod_prefix: &str,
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
                let qualified_name = if mod_prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{mod_prefix}.{name}")
                };
                out.push(CollectedProtocolEntry {
                    name: name.clone(),
                    qualified_name,
                    path: prefix.clone(),
                    is_top_level: prefix.len() == 1,
                    has_security_header,
                });
            }
            TopDecl::Module { name, body, .. } => {
                let next_prefix = if mod_prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{mod_prefix}.{name}")
                };
                collect_protocol_entries_with_network_scoped(body, &next_prefix, prefix, out);
            }
            TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                collect_protocol_entries_with_network_scoped(body, mod_prefix, prefix, out);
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

pub(super) fn proto_item_matches_name(ir: &TypedIr, item_name: &str, query_name: &str) -> bool {
    if item_name == query_name {
        return true;
    }
    if query_name.contains('.') {
        return false;
    }
    let short = super::source_bind_common::unqualified_decl_name(item_name);
    if short != query_name {
        return false;
    }
    ir.proto_items
        .iter()
        .filter(|p| super::source_bind_common::unqualified_decl_name(&p.name) == query_name)
        .count()
        == 1
}

pub(super) fn protocol_has_security_header(ir: &TypedIr, proto_name: &str) -> bool {
    ir.proto_items.iter().any(|p| {
        proto_item_matches_name(ir, &p.name, proto_name)
            && (p.threat.is_some()
                || p.realizes.is_some()
                || !p.assuming.is_empty()
                || !p.requires.is_empty())
    })
}

pub(super) fn symbolic_result_has_security_header(
    pass: &SymbolicEnginePassOutput,
    idx: usize,
    ir: &TypedIr,
    proto_name: &str,
) -> bool {
    pass.result_has_security_header
        .get(idx)
        .copied()
        .unwrap_or_else(|| protocol_has_security_header(ir, proto_name))
}

pub(super) fn symbolic_result_matches_proto(
    pass: &SymbolicEnginePassOutput,
    ir: &TypedIr,
    idx: usize,
    result_proto_name: &str,
    ir_proto_name: &str,
) -> bool {
    if let Some(qname) = pass.result_qualified_names.get(idx) {
        qname == ir_proto_name
    } else {
        proto_item_matches_name(ir, ir_proto_name, result_proto_name)
    }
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

fn expr_dotted_path(expr: &proofoven_syntax::Expr) -> Option<String> {
    use proofoven_syntax::Expr;
    match expr {
        Expr::Ident(id) => Some(id.clone()),
        Expr::Field { base, field } => {
            Some(format!("{}.{field}", expr_dotted_path(&base.node)?))
        }
        _ => None,
    }
}

/// Qualify an unqualified `CoreV3Sim` certificate's `protocol_name` using the
/// owning theorem's module prefix when that qualified protocol exists in `ir`.
pub(crate) fn qualify_sim_cert_protocol(
    ir: &TypedIr,
    theorem_name: &str,
    cert_proto: &str,
) -> String {
    if cert_proto.contains('.') {
        return cert_proto.to_string();
    }
    let mut prefix_opt = theorem_name.rsplit_once('.').map(|(p, _)| p);
    while let Some(prefix) = prefix_opt {
        let candidate = format!("{prefix}.{cert_proto}");
        if ir.proto_items.iter().any(|p| p.name == candidate) {
            return candidate;
        }
        prefix_opt = prefix.rsplit_once('.').map(|(p, _)| p);
    }
    cert_proto.to_string()
}

/// Match a `CoreV3Sim`-certified protocol name against an infoflow protocol name,
/// stripping module qualifiers ONLY when the unqualified short name is unique in `ir.proto_items`.
pub(crate) fn sim_cert_covers_protocol(
    ir: &TypedIr,
    sim_proto: &str,
    query_proto: &str,
) -> bool {
    let sim_short = super::source_bind_common::unqualified_decl_name(sim_proto);
    let query_short = super::source_bind_common::unqualified_decl_name(query_proto);
    if sim_proto == query_proto {
        if !sim_proto.contains('.') {
            let count = ir
                .proto_items
                .iter()
                .filter(|p| super::source_bind_common::unqualified_decl_name(&p.name) == sim_short)
                .count();
            return count <= 1;
        }
        return true;
    }
    if sim_short != query_short {
        return false;
    }
    ir.proto_items
        .iter()
        .filter(|p| super::source_bind_common::unqualified_decl_name(&p.name) == sim_short)
        .count()
        == 1
}

/// Extract the protocol identifier from an infoflow diagnostic formatted as `[protocol \`...\`,]`.
pub(crate) fn infoflow_diag_protocol(msg: &str) -> Option<&str> {
    msg.strip_prefix("[protocol `")
        .and_then(|rest| rest.split_once("`]"))
        .map(|(proto, _)| proto)
}

pub(super) fn protocol_covered_by_theorem(ast: &proofoven_syntax::SourceFile, proto_name: &str) -> bool {
    use proofoven_syntax::{Expr, TopDecl};
    let short_name = super::source_bind_common::unqualified_decl_name(proto_name);
    fn count_protos_with_short(
        items: &[proofoven_syntax::Spanned<TopDecl>],
        short: &str,
        count: &mut usize,
    ) {
        for it in items {
            match &it.node {
                TopDecl::Protocol { name, .. } if name == short => *count += 1,
                TopDecl::Module { body, .. }
                | TopDecl::Algebra { body, .. }
                | TopDecl::Scheme { body, .. }
                | TopDecl::Impl { body, .. } => count_protos_with_short(body, short, count),
                _ => {}
            }
        }
    }
    let mut short_count = 0usize;
    count_protos_with_short(&ast.items, short_name, &mut short_count);
    let short_is_unique = short_count <= 1;

    fn claim_mentions(
        expr: &Expr,
        target_qname: &str,
        short_name: &str,
        mod_prefix: &str,
        short_is_unique: bool,
    ) -> bool {
        if let Some(path) = expr_dotted_path(expr) {
            if path == target_qname {
                return true;
            }
            if !mod_prefix.is_empty() && format!("{mod_prefix}.{path}") == target_qname {
                return true;
            }
            if mod_prefix.is_empty() && !path.contains('.') && short_is_unique && path == short_name
            {
                return true;
            }
            return false;
        }
        match expr {
            Expr::Realizes { proto, .. } => {
                claim_mentions(&proto.node, target_qname, short_name, mod_prefix, short_is_unique)
            }
            Expr::Binary { lhs, rhs, .. } => {
                claim_mentions(&lhs.node, target_qname, short_name, mod_prefix, short_is_unique)
                    || claim_mentions(
                        &rhs.node,
                        target_qname,
                        short_name,
                        mod_prefix,
                        short_is_unique,
                    )
            }
            Expr::Call { callee, args, .. } => {
                claim_mentions(
                    &callee.node,
                    target_qname,
                    short_name,
                    mod_prefix,
                    short_is_unique,
                ) || args.iter().any(|a| {
                    claim_mentions(
                        &a.value.node,
                        target_qname,
                        short_name,
                        mod_prefix,
                        short_is_unique,
                    )
                })
            }
            Expr::Field { base, .. } => {
                claim_mentions(&base.node, target_qname, short_name, mod_prefix, short_is_unique)
            }
            _ => false,
        }
    }
    fn walk(
        items: &[proofoven_syntax::Spanned<TopDecl>],
        target_qname: &str,
        short_name: &str,
        mod_prefix: &str,
        short_is_unique: bool,
    ) -> bool {
        items.iter().any(|it| match &it.node {
            TopDecl::Theorem { headers, .. } | TopDecl::Lemma { headers, .. } => headers
                .claim
                .as_ref()
                .is_some_and(|c| {
                    claim_mentions(&c.node, target_qname, short_name, mod_prefix, short_is_unique)
                }),
            TopDecl::Module { name, body, .. } => {
                let next = if mod_prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{mod_prefix}.{name}")
                };
                walk(body, target_qname, short_name, &next, short_is_unique)
            }
            TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                walk(body, target_qname, short_name, mod_prefix, short_is_unique)
            }
            _ => false,
        })
    }
    walk(&ast.items, proto_name, short_name, "", short_is_unique)
}

#[cfg(test)]
mod rt_h4_tests {
    use super::{
        infoflow_diag_protocol, protocol_covered_by_theorem, qualify_sim_cert_protocol,
        sim_cert_covers_protocol,
    };
    use proofoven_ir::lower_and_check;
    use proofoven_syntax::parse;

    #[test]
    fn homonymous_protocols_do_not_cross_cover_in_symbolic_or_infoflow() {
        let src = r#"level L2
module M1:
  protocol P():
    parties: [Alice, Bob]
    round 1:
      Alice:
        x <-$ Bits(128)
      Alice -> Bob: x
  theorem cov_p
    claim: P realizes F_Ideal
  proof:
    by admit

module M2:
  protocol P():
    parties: [Alice, Bob]
    round 1:
      Alice:
        s <-$ Bits(128)
      Alice -> Bob: s
"#;
        let ast = parse(src).expect("parse homonymous protocols");
        let compiled = lower_and_check(ast.clone());
        let ir = &compiled.ir;

        // Symbolic coverage: M1.cov_p covers M1.P only, NOT M2.P.
        assert!(protocol_covered_by_theorem(&ast, "M1.P"));
        assert!(!protocol_covered_by_theorem(&ast, "M2.P"));

        // Infoflow qualification: unqualified cert proto from M1 theorem resolves to M1.P.
        let qualified = qualify_sim_cert_protocol(ir, "M1.cov_p", "P");
        assert_eq!(qualified, "M1.P");
        assert!(sim_cert_covers_protocol(ir, "M1.P", "M1.P"));
        assert!(!sim_cert_covers_protocol(ir, "M1.P", "M2.P"));
        assert!(!sim_cert_covers_protocol(ir, "M1.P", "P"));
        assert!(!sim_cert_covers_protocol(ir, "P", "P"));
        assert_eq!(
            infoflow_diag_protocol("[protocol `M2.P`] secret `s` flows to sink `send`"),
            Some("M2.P")
        );
    }

    #[test]
    fn unique_nested_protocol_allows_short_name_matching() {
        let src = r#"level L2
module Solo:
  protocol UniqueP():
    parties: [Alice, Bob]
    round 1:
      Alice:
        x <-$ Bits(128)
      Alice -> Bob: x
theorem top_cov
  claim: UniqueP realizes F_Ideal
proof:
  by admit
"#;
        let ast = parse(src).expect("parse unique nested protocol");
        let compiled = lower_and_check(ast.clone());
        let ir = &compiled.ir;
        assert!(protocol_covered_by_theorem(&ast, "Solo.UniqueP"));
        assert!(sim_cert_covers_protocol(ir, "UniqueP", "Solo.UniqueP"));
        assert!(sim_cert_covers_protocol(ir, "Solo.UniqueP", "UniqueP"));
    }

    #[test]
    fn top_level_unqualified_claim_does_not_cover_ambiguous_protocols() {
        let src = r#"level L2
module M1:
  protocol P():
    parties: [Alice, Bob]
    round 1:
      Alice:
        x <-$ Bits(128)
      Alice -> Bob: x
module M2:
  protocol P():
    parties: [Alice, Bob]
    round 1:
      Alice:
        x <-$ Bits(128)
      Alice -> Bob: x
theorem ambig
  claim: P realizes F_Ideal
proof:
  by admit
"#;
        let ast = parse(src).expect("parse ambiguous protocols");
        assert!(!protocol_covered_by_theorem(&ast, "M1.P"));
        assert!(!protocol_covered_by_theorem(&ast, "M2.P"));
    }
}
