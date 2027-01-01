use crate::common::{
    dedup_diagnostics, emit_io_error, find_lean_root, level_name, metric_label,
    parse_and_lower_file, parse_file_only, parse_level, short_digest, worst_diagnostic_verdict,
    LoadedFile,
};
use crate::estimate::render_complexity_section;
use crate::render::{
    reconcile_horizon_label, render_attack_report_card, render_card, render_diagnostics,
    render_horizon_section, RenderConfig,
};
use crate::sarif::{build_sarif, build_sarif_nonempty_on_failure};
use crate::tui_attack::{run_attack_tui, AttackTuiApp};
use num_bigint::BigInt;
use proofoven_cryptanalysis::plugin_registry::{
    DetectorRegistry, PluginAuditReport, PluginFinding,
};
use proofoven_cryptanalysis::symmetric_trails::{
    analyze_boomerang_bct, analyze_sbox, certify_aes_4round_active_sboxes,
    find_impossible_differential, render_active_sbox_heatmap, search_division_property,
    search_rotational_xor_arx, ActiveSBoxBoundCert, BoomerangBctReport, BoomerangCipher,
    DivisionCipher, DivisionPropertyReport, ImpossibleDiffCipher, ImpossibleDifferentialReport,
    RotationalXorReport, RxArxCipher, SBoxReport, AES_SBOX, PRESENT_SBOX,
};
use proofoven_cryptanalysis::trace_equiv::{
    verify_oven_trace_equiv, DistinguishKind, EquivBudget, EquivVerdict,
};
use proofoven_cryptanalysis::symbolic_msr::{
    analyze_ir_symbolic, MsrBudget, MsrVerdict, SymbolicProtocolReport,
};
use proofoven_engines::{
    lower_named_protocol, verify_symbolic_protocol, CombinedVerificationResult, EngineAvailability,
    EngineRegistry, EngineSelection, EngineVerdictKind, OverallEngineStatus, ParsedEngineReport,
    SymbolicFragment, VerifyOptions,
};
use proofoven_cryptanalysis::targeted::{
    audit_targets, select_key, AttackBudget, AuditPolicy, CheckStatus, ConcreteAuditReport,
    ConcreteTarget, KeyCandidate, SelectionPolicy,
};
use proofoven_cryptanalysis::targeted_keys::load_rsa_key_file;
use proofoven_cryptanalysis::targeted_oven::{
    extract_targets_from_oven, extract_targets_from_trace, load_target_document, TargetDocument,
    TraceMetaV2,
};
use proofoven_cryptanalysis::witness::{INCONCLUSIVE_VERDICT_LABEL, NO_ATTACK_VERDICT_LABEL};
use proofoven_cryptanalysis::{
    run_l1_falsifier_with_options, witness_refutes_claim, AccessModel,
    AnalysisReport, AttackGoal, AttackOptions, AttackWitness, EpistemicHorizonReceipt,
};
use proofoven_eval::EvalOptions;
use proofoven_lattice::{bsgs_mod_p, hastad_crt_root_check, wiener_continued_fraction_check};
use proofoven_ir::primitives::lookup_primitive_or_alias;
use proofoven_ir::schemes::SchemeKind;
use proofoven_ir::diag_registry::lookup_diagnostic;
use proofoven_ir::{
    lower_and_check, scan_legacy_primitives, BurnCause, DiagnosticEnvelope, OvenVerdict,
    PrimitiveInfo, PrimitiveKind, PrimitiveStatus, Severity, TypedIr,
};
use proofoven_certcheck::core_v3::{
    check_cert_v3_json, emit_lean_v3_check_module, ProofCertificateV3,
};
use proofoven_certcheck::core_v3_hybrid::{
    check_hybrid_cert_v3_json, emit_lean_v3_hybrid_module, ProofCertificateV3Hybrid,
};
use proofoven_certcheck::core_v3_mac::{
    check_mac_cert_v3_json, emit_lean_v3_mac_module, ProofCertificateV3Mac,
};
use proofoven_certcheck::core_v3_sim::{
    check_sim_cert_v3_json, emit_lean_v3_sim_module, ProofCertificateV3Sim,
};
use proofoven_certcheck::{
    check_certificate, check_certificate_json, check_certificate_v2,
    check_certificate_v2_json_with_limits, check_certificate_with_source_binding,
    compute_cert_blake3, compute_cert_v2_blake3, CertCheckResult, CheckLimits, HopEvidence,
    ProofCertificateV1, ProofCertificateV2, RejectReason, RigorLevel, VerifiedSourceBinding,
    ALLOWED_LEAN_AXIOMS, MAX_JSON_BYTES,
};
use proofoven_lean_bridge::certcheck_bridge::parse_rat_bound;
use proofoven_lean_bridge::emit::{derive_module_name, sanitize_module_name};
use proofoven_lean_bridge::runner::verify_lean_source;
use proofoven_lean_bridge::{
    certify_any_v3_with_lean, emit_certcheck_v1_with_errors, emit_certcheck_v2_with_errors,
    emit_lean_certificate, emit_lean_from_cert_v2, synthesize_any_v3_for_theorem,
    theorem_targets_v3, verify_cert_v2_differential, verify_with_certcheck_and_lean_bound,
    verify_with_lean, DifferentialCertReport, LeanCertResult, LeanV3CertResult, V3AnyCert,
    V3AnySynthesisOutcome, E_CERTCHECK_LEAN_DIVERGENCE,
};
use proofoven_prover::{
    check_infoflow, lookup_std_notion, prove_ir, synthesize_simulator, CegisResult, HopStatus,
    InfoFlowReport, ProverConfig, ProverReport, SecurityMetric, SecurityRegime, STD_NOTIONS_V1,
};
use proofoven_solver::{
    bitblast, solve_ac4_linear_first, solve_bv, verify_lrat, Ac4Result, BvConstraint, BvExpr,
    BvResult, FpPoly, SolverBudget,
};
use proofoven_syntax::{
    BinOp, Expr, GamePatch, LambdaBody, Level, Pattern, ProofItem, ProtoStmt, SourceFile, Span,
    Spanned, Stmt, TopDecl, UnaryOp,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::mpsc;
use std::time::{Duration, Instant};

pub struct BakeOptions<'a> {
    pub level: Option<&'a str>,
    pub seed: Option<&'a str>,
    pub strict: bool,
    pub target_bits: f64,
    pub target_bits_explicit: bool,
    pub property_trials: Option<usize>,
    pub metric: SecurityMetric,
    pub quantum: bool,
    pub export_lean: Option<&'a Path>,
    pub no_lean: bool,
    pub synthesize_sim: bool,
    pub auto_resolve: bool,
    pub suggest_primitives: bool,
    pub certify_rust: bool,
    pub certify_lean: bool,
    pub certify_both: bool,
    pub no_certify: bool,
    pub emit_cert: Option<&'a Path>,
    pub cert_v2: bool,
    pub engine: Option<&'a str>,
    pub shadow: bool,
}

#[derive(Debug, Clone, serde::Serialize)]
struct SymbolicEnginePassOutput {
    engine_requested: String,
    shadow_enabled: bool,
    results: Vec<CombinedVerificationResult>,
    native_reports: Vec<SymbolicProtocolReport>,
    shadow_reports: Vec<SymbolicProtocolReport>,
    shadow_notes: Vec<String>,
    disagreement_or_replay_failed: bool,
    unavailable: bool,
    model_illformed: bool,
}

fn parse_engine_selection(raw: Option<&str>) -> Result<(EngineSelection, bool, String), String> {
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

struct CollectedProtocolEntry {
    name: String,
    path: Vec<usize>,
    is_top_level: bool,
    has_security_header: bool,
}

fn collect_protocol_entries_with_network(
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

fn extract_single_protocol_ast(
    ast: &proofoven_syntax::SourceFile,
    entry: &CollectedProtocolEntry,
) -> proofoven_syntax::SourceFile {
    let mut prefix = Vec::new();
    let filtered_items = filter_protocols_for_entry(&ast.items, &mut prefix, entry);
    let mut single_ast = ast.clone();
    single_ast.items = filtered_items;
    single_ast
}

fn protocol_has_security_header(ir: &TypedIr, proto_name: &str) -> bool {
    ir.proto_items.iter().any(|p| {
        p.name == proto_name
            && (p.threat.is_some()
                || p.realizes.is_some()
                || !p.assuming.is_empty()
                || !p.requires.is_empty())
    })
}

fn render_diagnostics_exit6_aware(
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

fn symbolic_exit6_label(sp: &SymbolicEnginePassOutput) -> &'static str {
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

fn protocol_covered_by_theorem(ast: &proofoven_syntax::SourceFile, proto_name: &str) -> bool {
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

fn run_symbolic_engines_for_file(
    ast: &proofoven_syntax::SourceFile,
    ir: &TypedIr,
    selection: EngineSelection,
    explicit: bool,
    shadow: bool,
    engine_label: &str,
    claim_gated_auto: bool,
) -> Option<SymbolicEnginePassOutput> {
    let mut proto_entries = Vec::new();
    let mut path_prefix = Vec::new();
    collect_protocol_entries_with_network(&ast.items, &mut path_prefix, &mut proto_entries);

    // Kimi:RT-6-12: When the user explicitly requests Tamarin/ProVerif/Both,
    // probe availability upfront even when `proto_entries` is empty so missing
    // binaries fail closed with exit 3 (`E_ENGINE_UNAVAILABLE`) instead of
    // silently returning native `BRK-23` or `NoClaims` `ok:true`.
    if explicit
        && matches!(
            selection,
            EngineSelection::Tamarin | EngineSelection::ProVerif | EngineSelection::Both
        )
    {
        let reg = EngineRegistry::new();
        let required_ids: &[&str] = match selection {
            EngineSelection::Tamarin => &["tamarin"],
            EngineSelection::ProVerif => &["proverif"],
            EngineSelection::Both => &["tamarin", "proverif"],
            _ => &[],
        };
        let mut missing_notes = Vec::new();
        for id in required_ids {
            match reg.probe_tool(id) {
                EngineAvailability::Available { .. } | EngineAvailability::BuiltIn => {}
                EngineAvailability::Unavailable {
                    binary,
                    install_hint,
                } => {
                    missing_notes.push(format!(
                        "UNKNOWN(ENGINE-UNAVAILABLE({binary})): required engine `{id}` is unavailable: {install_hint}"
                    ));
                }
                EngineAvailability::VersionMismatch {
                    path,
                    detected_version,
                    required_version,
                    install_hint,
                } => {
                    missing_notes.push(format!(
                        "UNKNOWN(ENGINE-UNAVAILABLE({id})): found incompatible version `{detected_version}` at {} (required {required_version}): {install_hint}",
                        path.display()
                    ));
                }
            }
        }
        if !missing_notes.is_empty() {
            let target_name = proto_entries
                .first()
                .map(|e| e.name.clone())
                .unwrap_or_else(|| "<file>".to_string());
            return Some(SymbolicEnginePassOutput {
                engine_requested: engine_label.to_string(),
                shadow_enabled: shadow,
                results: vec![CombinedVerificationResult {
                    protocol_name: target_name,
                    verdict: EngineVerdictKind::EngineUnavailable,
                    fragment: SymbolicFragment::Unsupported(
                        "requested symbolic engine unavailable".to_string(),
                    ),
                    model_digest: String::new(),
                    tamarin_report: None,
                    proverif_report: None,
                    replay_verifications: Vec::new(),
                    notes: missing_notes,
                    bug_bundle_dir: None,
                    experimental_badge: false,
                }],
                native_reports: Vec::new(),
                shadow_reports: Vec::new(),
                shadow_notes: Vec::new(),
                disagreement_or_replay_failed: false,
                unavailable: true,
                model_illformed: false,
            });
        }
    }

    if proto_entries.is_empty() && !explicit && !shadow {
        return None;
    }

    if selection == EngineSelection::Native {
        let native_reports = analyze_ir_symbolic(ir, &MsrBudget::default());
        return Some(SymbolicEnginePassOutput {
            engine_requested: engine_label.to_string(),
            shadow_enabled: false,
            results: Vec::new(),
            native_reports,
            shadow_reports: Vec::new(),
            shadow_notes: vec![
                "EXPERIMENTAL: native bounded MSR engine (not Tamarin/ProVerif); budget cutoffs fail closed as BudgetExhausted.".to_string(),
            ],
            disagreement_or_replay_failed: false,
            unavailable: false,
            model_illformed: false,
        });
    }

    let mut results = Vec::new();
    let mut disagreement_or_replay_failed = false;
    let mut unavailable = false;
    let mut model_illformed = false;

    for entry in &proto_entries {
        let pname = &entry.name;
        if !explicit && protocol_covered_by_theorem(ast, pname) {
            continue;
        }
        if claim_gated_auto && !explicit {
            let has_security_header = entry.has_security_header
                || ir
                    .proto_items
                    .iter()
                    .find(|p| p.name == *pname)
                    .is_some_and(|p| {
                        p.threat.is_some()
                            || p.realizes.is_some()
                            || !p.assuming.is_empty()
                            || !p.requires.is_empty()
                    });
            if !has_security_header {
                continue;
            }
        }
        let owned_single_ast = if proto_entries.len() == 1 && entry.is_top_level {
            None
        } else {
            Some(extract_single_protocol_ast(ast, entry))
        };
        let target_ast = owned_single_ast.as_ref().unwrap_or(ast);
        let lowered = lower_named_protocol(target_ast, ir, pname);
        match lowered {
            Ok(model) => {
                if !explicit && matches!(model.fragment, SymbolicFragment::Unsupported(_)) {
                    continue;
                }
                if !explicit && model.obligations.is_empty() {
                    continue;
                }
                let mut opts = VerifyOptions::default();
                opts.selection = selection;
                opts.timeout = Duration::from_secs(30);
                let res = verify_symbolic_protocol(target_ast, ir, &opts);
                match res.verdict {
                    EngineVerdictKind::EngineDisagreement | EngineVerdictKind::ReplayFailed => {
                        disagreement_or_replay_failed = true;
                    }
                    EngineVerdictKind::EngineUnavailable => unavailable = true,
                    EngineVerdictKind::ModelIllformed => model_illformed = true,
                    _ => {}
                }
                results.push(res);
            }
            Err(err) => {
                if explicit {
                    model_illformed = true;
                    results.push(CombinedVerificationResult {
                        protocol_name: pname.clone(),
                        verdict: EngineVerdictKind::ModelIllformed,
                        fragment: SymbolicFragment::Unsupported(err.to_string()),
                        model_digest: String::new(),
                        tamarin_report: None,
                        proverif_report: None,
                        replay_verifications: Vec::new(),
                        notes: vec![format!("lowering failed: {err}")],
                        bug_bundle_dir: None,
                        experimental_badge: false,
                    });
                } else {
                    let has_security_header = entry.has_security_header
                        || protocol_has_security_header(ir, pname);
                    if has_security_header || !claim_gated_auto {
                        results.push(CombinedVerificationResult {
                            protocol_name: pname.clone(),
                            verdict: EngineVerdictKind::Unknown,
                            fragment: SymbolicFragment::Unsupported(err.to_string()),
                            model_digest: String::new(),
                            tamarin_report: None,
                            proverif_report: None,
                            replay_verifications: Vec::new(),
                            notes: vec![format!("symbolic lowering failed: {err}")],
                            bug_bundle_dir: None,
                            experimental_badge: false,
                        });
                    }
                }
            }
        }
    }

    if results.is_empty() && !explicit && !shadow {
        return None;
    }

    let mut shadow_reports = Vec::new();
    let mut shadow_notes = Vec::new();
    if shadow {
        shadow_reports = analyze_ir_symbolic(ir, &MsrBudget::default());
        for sr in &shadow_reports {
            let ref_verdict = results
                .iter()
                .find(|r| r.protocol_name == sr.protocol_name)
                .map(|r| &r.verdict);
            shadow_notes.push(format!(
                "SHADOW [EXPERIMENTAL] native-symbolic-msr on `{}`: {:?} (ref={:?})",
                sr.protocol_name, sr.overall_verdict, ref_verdict
            ));
        }
    }

    Some(SymbolicEnginePassOutput {
        engine_requested: engine_label.to_string(),
        shadow_enabled: shadow,
        results,
        native_reports: Vec::new(),
        shadow_reports,
        shadow_notes,
        disagreement_or_replay_failed,
        unavailable,
        model_illformed,
    })
}

fn symbolic_results_to_witnesses(
    pass: &SymbolicEnginePassOutput,
    ir: Option<&TypedIr>,
    sym_explicit: bool,
) -> (Vec<AttackWitness>, Vec<DiagnosticEnvelope>) {
    let mut witnesses = Vec::new();
    let mut diags = Vec::new();
    for res in &pass.results {
        match res.verdict {
            EngineVerdictKind::Burnt => {
                for rv in res
                    .replay_verifications
                    .iter()
                    .filter(|r| r.reexecuted_verified)
                {
                    let attack_id =
                        format!("SYM-{}-{}", rv.engine.to_ascii_uppercase(), rv.property);
                    let summary = format!(
                        "Symbolic attack verified by {} and independently replayed on `{}` (property `{}`){}.",
                        rv.engine,
                        res.protocol_name,
                        rv.property,
                        rv.derived_term
                            .as_deref()
                            .map(|t| format!(": derived `{t}`"))
                            .unwrap_or_default()
                    );
                    let diag = DiagnosticEnvelope::error(
                        "E_CA_ATTACK_VERIFIED",
                        OvenVerdict::Burnt,
                        Span::default(),
                        summary.clone(),
                    )
                    .with_cause(BurnCause::AttackWitness)
                    .with_repair("Inspect the symbolic attack trace and strengthen peer authentication, freshness, or nonce uniqueness.");
                    diags.push(diag.clone());
                    witnesses.push(AttackWitness {
                        attack_id,
                        attack_class: "SymbolicProtocolAttack".to_string(),
                        target_name: res.protocol_name.clone(),
                        summary,
                        reexecuted_verified: true,
                        trace_steps: rv.replay_steps.clone(),
                        recovered_secret: rv.derived_term.clone(),
                        observed_advantage: Some(1.0),
                        claimed_bound: Some(0.0),
                        goal: Some(if rv.derived_term.is_some() {
                            AttackGoal::MessageRecovery
                        } else {
                            AttackGoal::Forgery
                        }),
                        access_model: Some(AccessModel::ActiveProtocol),
                        queries: None,
                        data_bytes: None,
                        repair_recipe: vec![
                            "Ensure peer identity binding, freshness nonces/timestamps, and unique AEAD nonces.".to_string(),
                        ],
                        diagnostic: diag,
                    });
                }
            }
            EngineVerdictKind::EngineDisagreement => {
                let bundle = res
                    .bug_bundle_dir
                    .as_ref()
                    .map(|p| format!(" (bug bundle: {})", p.display()))
                    .unwrap_or_default();
                diags.push(DiagnosticEnvelope::error(
                    "E_ENGINE_DISAGREEMENT",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    format!(
                        "ENGINE-DISAGREEMENT on protocol `{}`: reference engines produced conflicting definite verdicts{bundle}",
                        res.protocol_name
                    ),
                ));
            }
            EngineVerdictKind::ReplayFailed => {
                let bundle = res
                    .bug_bundle_dir
                    .as_ref()
                    .map(|p| format!(" (bug bundle: {})", p.display()))
                    .unwrap_or_default();
                diags.push(DiagnosticEnvelope::error(
                    "E_ENGINE_REPLAY_FAILED",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    format!(
                        "REPLAY-FAILED on protocol `{}`: candidate symbolic attack failed independent Dolev-Yao replay{bundle}",
                        res.protocol_name
                    ),
                ));
            }
            EngineVerdictKind::EngineUnavailable => {
                let requires_external =
                    sym_explicit || !matches!(res.fragment, SymbolicFragment::Unsupported(_));
                if requires_external {
                    diags.push(DiagnosticEnvelope::error(
                        "E_ENGINE_UNAVAILABLE",
                        OvenVerdict::Underbaked,
                        Span::default(),
                        format!(
                            "ENGINE-UNAVAILABLE on protocol `{}`: {}",
                            res.protocol_name,
                            res.notes.join("; ")
                        ),
                    ));
                } else {
                    diags.push(DiagnosticEnvelope::warning(
                        "W_ATTACK_INCONCLUSIVE",
                        Span::default(),
                        format!(
                            "ENGINE-UNAVAILABLE on protocol `{}`: {}",
                            res.protocol_name,
                            res.notes.join("; ")
                        ),
                    ));
                }
            }
            EngineVerdictKind::ModelIllformed => {
                if sym_explicit {
                    diags.push(DiagnosticEnvelope::error(
                        "E_SYN_UNEXPECTED_TOKEN",
                        OvenVerdict::Raw,
                        Span::default(),
                        format!(
                            "MODEL-ILLFORMED in symbolic engine on protocol `{}`: {}",
                            res.protocol_name,
                            res.notes.join("; ")
                        ),
                    ));
                } else {
                    diags.push(DiagnosticEnvelope::warning(
                        "W_ATTACK_INCONCLUSIVE",
                        Span::default(),
                        format!(
                            "MODEL-ILLFORMED in symbolic engine on protocol `{}`: {}",
                            res.protocol_name,
                            res.notes.join("; ")
                        ),
                    ));
                }
            }
            EngineVerdictKind::Unknown => {
                let has_sec_hdr =
                    ir.is_some_and(|typed| protocol_has_security_header(typed, &res.protocol_name));
                let is_lowering_failure = res
                    .notes
                    .iter()
                    .any(|n| n.starts_with("symbolic lowering failed:"));
                if sym_explicit || has_sec_hdr || is_lowering_failure {
                    let mut reasons: Vec<String> = res.notes.clone();
                    if res.tamarin_report.as_ref().is_some_and(|t| t.timed_out) {
                        reasons.push("tamarin timed out".to_string());
                    }
                    if res.proverif_report.as_ref().is_some_and(|p| p.timed_out) {
                        reasons.push("proverif timed out".to_string());
                    }
                    let detail = if reasons.is_empty() {
                        "symbolic engine returned Unknown / analysis incomplete".to_string()
                    } else {
                        reasons.join("; ")
                    };
                    let mut d = DiagnosticEnvelope::warning(
                        "W_ATTACK_INCONCLUSIVE",
                        Span::default(),
                        format!(
                            "[{}] Symbolic engine returned UNKNOWN (INCONCLUSIVE) on protocol `{}`: {detail}",
                            res.protocol_name, res.protocol_name
                        ),
                    );
                    d.verdict_impact = OvenVerdict::Underbaked;
                    diags.push(d);
                }
            }
            EngineVerdictKind::Proved => {}
        }
    }

    // Opus:RT-6-7, DS:EXT-GW5-51, Kimi:RT-1-12: Fold every `native_reports` entry
    // produced under `--engine native` into concrete witnesses/diagnostics so
    // `AttackFound` exits 5 (BURNT), `BudgetExhausted` exits 2 (INCONCLUSIVE in
    // attack / Underbaked in bake), and `Verified` stays explicitly `[EXPERIMENTAL]`.
    fn push_native_attack(
        witnesses: &mut Vec<AttackWitness>,
        diags: &mut Vec<DiagnosticEnvelope>,
        nr: &SymbolicProtocolReport,
        steps: &[proofoven_cryptanalysis::symbolic_msr::MsrTraceStep],
        property_violated: &str,
        attacker_knowledge_witness: &Option<proofoven_cryptanalysis::symbolic_msr::Term>,
    ) {
        let attack_id = format!("SYM-NATIVE-MSR-{property_violated}");
        let derived_term = attacker_knowledge_witness.as_ref().map(ToString::to_string);
        let summary = format!(
            "[EXPERIMENTAL-NATIVE-MSR] Symbolic attack found by `{}` on `{}` (property `{}`){}.",
            nr.engine_id,
            nr.protocol_name,
            property_violated,
            derived_term
                .as_deref()
                .map(|t| format!(": derived `{t}`"))
                .unwrap_or_default()
        );
        let trace_steps: Vec<String> = steps
            .iter()
            .enumerate()
            .map(|(i, s)| {
                let acts = if s.actions.is_empty() {
                    String::new()
                } else {
                    format!(
                        " [{}]",
                        s.actions
                            .iter()
                            .map(ToString::to_string)
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                };
                format!("{}. {}{}", i + 1, s.rule_name, acts)
            })
            .collect();
        let diag = DiagnosticEnvelope::error(
            "E_CA_ATTACK_VERIFIED",
            OvenVerdict::Burnt,
            Span::default(),
            summary.clone(),
        )
        .with_cause(BurnCause::AttackWitness)
        .with_repair(
            "Inspect the [EXPERIMENTAL-NATIVE-MSR] attack trace and confirm with Tamarin/ProVerif (`--engine both`).",
        );
        diags.push(diag.clone());
        witnesses.push(AttackWitness {
            attack_id,
            attack_class: "SymbolicProtocolAttack".to_string(),
            target_name: nr.protocol_name.clone(),
            summary,
            // Native MSR traces are not independently replayed (unlike Tamarin/ProVerif replay_verifications).
            reexecuted_verified: false,
            trace_steps,
            recovered_secret: derived_term.clone(),
            observed_advantage: Some(1.0),
            claimed_bound: Some(0.0),
            goal: Some(if derived_term.is_some() {
                AttackGoal::MessageRecovery
            } else {
                AttackGoal::Forgery
            }),
            access_model: Some(AccessModel::ActiveProtocol),
            queries: None,
            data_bytes: None,
            repair_recipe: vec![
                "Inspect the [EXPERIMENTAL-NATIVE-MSR] attack trace and strengthen peer authentication, freshness, or secret protection.".to_string(),
            ],
            diagnostic: diag,
        });
    }

    for nr in &pass.native_reports {
        let mut has_prop_attack = false;
        let mut has_prop_budget_exhausted = false;
        let overall_is_budget_exhausted =
            matches!(&nr.overall_verdict, MsrVerdict::BudgetExhausted { .. });

        for (prop_name, verdict) in &nr.property_results {
            match verdict {
                MsrVerdict::AttackFound {
                    steps,
                    property_violated,
                    attacker_knowledge_witness,
                } => {
                    has_prop_attack = true;
                    push_native_attack(
                        &mut witnesses,
                        &mut diags,
                        nr,
                        steps,
                        property_violated,
                        attacker_knowledge_witness,
                    );
                }
                MsrVerdict::BudgetExhausted {
                    states_explored,
                    reason,
                } => {
                    has_prop_budget_exhausted = true;
                    if !overall_is_budget_exhausted {
                        let mut d = DiagnosticEnvelope::warning(
                            "W_ATTACK_INCONCLUSIVE",
                            Span::default(),
                            format!(
                                "[{}] [EXPERIMENTAL-NATIVE-MSR] Native bounded MSR engine returned BudgetExhausted (INCONCLUSIVE) on protocol `{}` property `{}` after {} state(s): {reason}",
                                nr.protocol_name, nr.protocol_name, prop_name, states_explored
                            ),
                        );
                        d.verdict_impact = OvenVerdict::Underbaked;
                        diags.push(d);
                    }
                }
                MsrVerdict::Verified { .. } => {}
            }
        }

        match &nr.overall_verdict {
            MsrVerdict::AttackFound {
                steps,
                property_violated,
                attacker_knowledge_witness,
            } => {
                if !has_prop_attack {
                    push_native_attack(
                        &mut witnesses,
                        &mut diags,
                        nr,
                        steps,
                        property_violated,
                        attacker_knowledge_witness,
                    );
                }
            }
            MsrVerdict::BudgetExhausted {
                states_explored,
                reason,
            } => {
                let mut d = DiagnosticEnvelope::warning(
                    "W_ATTACK_INCONCLUSIVE",
                    Span::default(),
                    format!(
                        "[{}] [EXPERIMENTAL-NATIVE-MSR] Native bounded MSR engine returned BudgetExhausted (INCONCLUSIVE) on protocol `{}` after {} state(s): {reason}",
                        nr.protocol_name, nr.protocol_name, states_explored
                    ),
                );
                d.verdict_impact = OvenVerdict::Underbaked;
                diags.push(d);
            }
            MsrVerdict::Verified {
                states_explored,
                max_depth_reached,
            } => {
                if !has_prop_attack && !has_prop_budget_exhausted {
                    let mut note = DiagnosticEnvelope::warning(
                        "N_NATIVE_MSR_EXPERIMENTAL_VERIFIED",
                        Span::default(),
                        format!(
                            "[{}] [EXPERIMENTAL] Native bounded MSR engine ({}, trust={}) found no violation for `{}` within {} state(s) and max_depth={}; this is NOT a Tamarin/ProVerif proof.",
                            nr.protocol_name,
                            nr.engine_id,
                            nr.trust_level,
                            nr.protocol_name,
                            states_explored,
                            max_depth_reached
                        ),
                    );
                    note.severity = Severity::Note;
                    diags.push(note);
                }
            }
        }
    }
    (witnesses, diags)
}

fn format_symbolic_engine_lines(
    pass: &SymbolicEnginePassOutput,
    cfg: &RenderConfig,
) -> Vec<String> {
    let fmt_rep = |r: &ParsedEngineReport| {
        format!(
            "{} ({})",
            r.engine,
            r.version.as_deref().unwrap_or("unknown")
        )
    };
    let mut lines = vec![cfg.bold("Symbolic Protocol Engines")];
    for res in &pass.results {
        let eng_parts: Vec<String> = if res.verdict == EngineVerdictKind::Proved {
            let mut provers = Vec::new();
            if let Some(t) = &res.tamarin_report
                && matches!(t.overall, OverallEngineStatus::Proved)
            {
                provers.push(fmt_rep(t));
            }
            if let Some(p) = &res.proverif_report
                && matches!(p.overall, OverallEngineStatus::Proved)
            {
                provers.push(fmt_rep(p));
            }
            provers
        } else {
            let mut ran = Vec::new();
            if let Some(t) = &res.tamarin_report {
                ran.push(fmt_rep(t));
            }
            if let Some(p) = &res.proverif_report {
                ran.push(fmt_rep(p));
            }
            ran
        };
        let eng_str = if eng_parts.is_empty() {
            if res.experimental_badge {
                "native [EXPERIMENTAL]".to_string()
            } else {
                "none".to_string()
            }
        } else {
            eng_parts.join(" + ")
        };
        let badge = match res.verdict {
            EngineVerdictKind::Proved => cfg.emerald("PROVED"),
            EngineVerdictKind::Burnt => cfg.crimson("BURNT (replayed)"),
            EngineVerdictKind::Unknown => cfg.amber("UNKNOWN"),
            EngineVerdictKind::ModelIllformed => cfg.crimson("MODEL-ILLFORMED"),
            EngineVerdictKind::EngineUnavailable => cfg.amber("ENGINE-UNAVAILABLE"),
            EngineVerdictKind::EngineDisagreement => cfg.crimson("ENGINE-DISAGREEMENT"),
            EngineVerdictKind::ReplayFailed => cfg.crimson("REPLAY-FAILED"),
        };
        let digest = if res.model_digest.len() >= 12 {
            &res.model_digest[..12]
        } else {
            &res.model_digest
        };
        lines.push(format!(
            "  [{badge}] `{}` via {eng_str}  digest={digest}",
            res.protocol_name
        ));
        if let Some(ref dir) = res.bug_bundle_dir {
            lines.push(format!("    bug bundle: {}", dir.display()));
        }
        let proverif_version_missing = res
            .proverif_report
            .as_ref()
            .is_some_and(|p| p.version.is_none());
        for n in &res.notes {
            let sanitized = if proverif_version_missing && n.contains("PROVED by proverif (2.05,") {
                n.replace("PROVED by proverif (2.05,", "PROVED by proverif (unknown,")
            } else {
                n.clone()
            };
            lines.push(format!("    note: {sanitized}"));
        }
    }
    for nr in &pass.native_reports {
        match &nr.overall_verdict {
            MsrVerdict::AttackFound {
                steps,
                property_violated,
                attacker_knowledge_witness,
            } => {
                let wit = attacker_knowledge_witness
                    .as_ref()
                    .map(|t| format!(", witness={t}"))
                    .unwrap_or_default();
                lines.push(format!(
                    "  [{}] `{}` ({}, trust={}): ATTACK on `{}` ({} step(s){wit})",
                    cfg.crimson("EXPERIMENTAL-NATIVE-MSR"),
                    nr.protocol_name,
                    nr.engine_id,
                    nr.trust_level,
                    property_violated,
                    steps.len()
                ));
            }
            MsrVerdict::BudgetExhausted {
                states_explored,
                reason,
            } => {
                lines.push(format!(
                    "  [{}] `{}` ({}, trust={}): INCONCLUSIVE / BudgetExhausted after {} state(s): {reason}",
                    cfg.amber("EXPERIMENTAL-NATIVE-MSR"),
                    nr.protocol_name,
                    nr.engine_id,
                    nr.trust_level,
                    states_explored
                ));
            }
            MsrVerdict::Verified {
                states_explored,
                max_depth_reached,
            } => {
                lines.push(format!(
                    "  [{}] `{}` ({}, trust={}): verified within bounded MSR model ({} state(s), max_depth={max_depth_reached}; NOT Tamarin/ProVerif)",
                    cfg.amber("EXPERIMENTAL"),
                    nr.protocol_name,
                    nr.engine_id,
                    nr.trust_level,
                    states_explored
                ));
            }
        }
    }
    for sn in &pass.shadow_notes {
        lines.push(format!("  {sn}"));
    }
    lines
}

fn format_horizon_lines(horizon: &EpistemicHorizonReceipt, cfg: &RenderConfig) -> Vec<String> {
    render_horizon_section(horizon, cfg)
}

fn render_burnt_card(
    title: &str,
    filename: &str,
    source: &str,
    report: &AnalysisReport,
    elapsed_ms: f64,
    cfg: &RenderConfig,
) -> String {
    // R2-UX-11: Never stamp `(warning · ✓ BAKED)` on diagnostics inside a Burnt/Underbaked card.
    let mut sanitized = report.clone();
    let cap = if sanitized.verdict == OvenVerdict::Baked {
        OvenVerdict::Burnt
    } else {
        sanitized.verdict
    };
    sanitized.diagnostics = sanitize_diags_for_display(&sanitized.diagnostics, cap);
    render_attack_report_card(title, filename, source, &sanitized, elapsed_ms, cfg)
}

fn verdict_priority(v: OvenVerdict) -> u8 {
    match v {
        OvenVerdict::Baked => 0,
        OvenVerdict::Proofed => 1,
        OvenVerdict::NoClaims => 2,
        OvenVerdict::ParBaked => 3,
        OvenVerdict::BurntWeak => 4,
        OvenVerdict::Underbaked => 5,
        OvenVerdict::Burnt => 6,
        OvenVerdict::Raw => 7,
    }
}

fn combine_verdict(a: OvenVerdict, b: OvenVerdict) -> OvenVerdict {
    if verdict_priority(b) > verdict_priority(a) {
        b
    } else {
        a
    }
}

/// Single invariant for `exit_code == 0` / `ok: true`: no `Severity::Error`
/// diagnostic may coexist with a passing verdict (`Baked`/`Proofed`/`NoClaims`/`ParBaked`).
fn fold_error_verdict(verdict: OvenVerdict, diags: &[DiagnosticEnvelope]) -> OvenVerdict {
    let mut out = verdict;
    for d in diags {
        if d.severity == Severity::Error {
            let impact = match d.verdict_impact {
                OvenVerdict::Baked
                | OvenVerdict::Proofed
                | OvenVerdict::NoClaims
                | OvenVerdict::ParBaked => OvenVerdict::Underbaked,
                other => other,
            };
            out = combine_verdict(out, impact);
        }
    }
    out
}

/// Remove raw `Severity::Error` diagnostics belonging to witnesses that were
/// demoted to unclaimed/out-of-scope warnings.
fn strip_witness_error_diags(diags: &mut Vec<DiagnosticEnvelope>, witnesses: &[AttackWitness]) {
    if witnesses.is_empty() {
        return;
    }
    diags.retain(|d| {
        if d.severity != Severity::Error {
            return true;
        }
        !witnesses.iter().any(|dw| {
            d.code == dw.diagnostic.code
                && d.message == dw.diagnostic.message
                && d.witness_artifact == dw.diagnostic.witness_artifact
        })
    });
}

pub(crate) fn emit_verify_cert_sarif(
    cert_path: &Path,
    code: &str,
    message: &str,
    accepted: bool,
    cfg: &RenderConfig,
) {
    let diags = if accepted {
        Vec::new()
    } else {
        vec![DiagnosticEnvelope::error(
            code,
            OvenVerdict::Burnt,
            Span::default(),
            message.to_string(),
        )]
    };
    cfg.print_json(&build_sarif(
        "verify-cert",
        &cert_path.display().to_string(),
        "",
        &diags,
    ));
}

/// Final certification gate for `oven bake`.
///
/// Earlier stages use `Baked` to mean "no obstruction found". A user-facing
/// `✓ BAKED` additionally requires:
///   1. an L3 run,
///   2. a verified V3 semantic certificate (`v3_semantic_certified == true`), and
///   3. a verified Lean 4 certificate (with clean `#print axioms`) or certified Rust checker
///      parity once V3 lands.
///
/// Until Spec 15 Slice 1 (V3 semantic Core certificates) lands, `v3_semantic_certified` is
/// `false` and `oven bake` MUST NOT award `OvenVerdict::Baked` for V1/V2 certificates —
/// clean L3 runs downgrade to `OvenVerdict::Proofed` (`◌ PROOFED`).
/// Non-`Baked` verdicts pass through unchanged.
fn certify_verdict(
    verdict: OvenVerdict,
    level: Level,
    lean: Option<&LeanCertResult>,
    rust_certified: bool,
    only_default_scheme_notions: bool,
    v3_semantic_certified: bool,
    no_certify: bool,
) -> (OvenVerdict, Option<String>) {
    if verdict != OvenVerdict::Baked {
        return (verdict, None);
    }
    if no_certify {
        return (
            OvenVerdict::Proofed,
            Some("Stage 4 certification skipped (--no-certify); result is uncertified".to_string()),
        );
    }
    if only_default_scheme_notions {
        return (
            OvenVerdict::Proofed,
            Some(
                "checked against default scheme notion(s); add an L3 theorem for certification"
                    .to_string(),
            ),
        );
    }
    let reason = if level != Level::L3 {
        format!(
            "{} run; certification requires L3 and a verified certificate",
            level_name(level)
        )
    } else if !v3_semantic_certified {
        if lean.is_some_and(|c| !c.verified || !c.axiom_audit_clean) {
            "Lean 4 certificate did not verify cleanly".to_string()
        } else {
            "structurally checked; Baked verdict is reserved for V3 semantic certificates (Spec 15 F1)"
                .to_string()
        }
    } else if rust_certified {
        return (OvenVerdict::Baked, None);
    } else {
        match lean {
            Some(c) if c.verified && c.axiom_audit_clean => return (OvenVerdict::Baked, None),
            Some(_) => "Lean 4 certificate did not verify cleanly".to_string(),
            None => "no Lean 4 certificate was verified in this run".to_string(),
        }
    };
    (OvenVerdict::Proofed, Some(reason))
}

/// Lower and statically check an `.oven` AST while applying Spec 15 F6 level enforcement:
/// `--level Lk` (or a kitchen profile level) applies the FULL rule set of `Lk` BEFORE
/// `typecheck::check_types`, `adequacy::check_adequacy`, `bigo`, and `prover` run.
/// A requested/kitchen level can raise but never lower a file's declared level.
pub(crate) fn lower_and_check_with_level(
    ast: SourceFile,
    requested_level: Option<Level>,
) -> proofoven_ir::CompileResult {
    let mut ir = proofoven_ir::lower::lower_ast(ast);
    if let Some(req) = requested_level
        && req > ir.level
    {
        ir.level = req;
    }

    let mut diagnostics = Vec::new();
    diagnostics.extend(proofoven_ir::typecheck::check_types(&ir));
    diagnostics.extend(proofoven_ir::adequacy::check_adequacy(&ir));
    let (estimates, bigo_diags) = proofoven_ir::bigo::analyze_bigo_with_diagnostics(&ir);
    ir.bigo_estimates = estimates;
    diagnostics.extend(bigo_diags);

    proofoven_ir::CompileResult { ir, diagnostics }
}

fn parse_and_lower_file_with_level(
    path: &Path,
    requested_level: Option<Level>,
    cfg: &RenderConfig,
) -> Result<LoadedFile, i32> {
    let start = Instant::now();
    let (display, source, ast) = parse_file_only(path, cfg)?;
    let compiled = lower_and_check_with_level(ast.clone(), requested_level);
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    Ok(LoadedFile {
        path: display,
        source,
        ast,
        ir: compiled.ir,
        diagnostics: compiled.diagnostics,
        elapsed_ms,
    })
}

/// Never render `(warning · ✓ BAKED)` (or a higher verdict badge than the actual bake verdict)
/// on diagnostic banners when the bake itself is not V3-certified `✓ BAKED`.
fn sanitize_diags_for_display(
    diags: &[DiagnosticEnvelope],
    effective_verdict: OvenVerdict,
) -> Vec<DiagnosticEnvelope> {
    let cap = if effective_verdict == OvenVerdict::Baked {
        OvenVerdict::Baked
    } else {
        effective_verdict
    };
    diags
        .iter()
        .cloned()
        .map(|mut d| {
            if d.verdict_impact == OvenVerdict::Baked && cap != OvenVerdict::Baked {
                d.verdict_impact = cap;
            }
            d
        })
        .collect()
}

/// Extract a theorem's linkage note if present (either directly on `TheoremProofReport.linkage_note`
/// or via a `W_PROVER_UNLINKED_GAMES` diagnostic).
fn theorem_linkage_note(
    thm: &proofoven_prover::TheoremProofReport,
    prover_diags: &[DiagnosticEnvelope],
    total_theorems: usize,
) -> Option<String> {
    if let Some(note) = thm
        .linkage_note
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        return Some(note.to_string());
    }
    if let Some(d) = thm
        .diagnostics
        .iter()
        .find(|d| d.code == "W_PROVER_UNLINKED_GAMES")
    {
        return Some(d.message.clone());
    }
    prover_diags
        .iter()
        .find(|d| {
            d.code == "W_PROVER_UNLINKED_GAMES"
                && (d.message.contains(&thm.theorem_name) || total_theorems == 1)
        })
        .map(|d| d.message.clone())
}

/// Label for an intermediate stage verdict shown inside the bake card. A stage
/// result of `Baked` is shown as `◌ PROOFED` unless the whole run certified.
fn stage_verdict_label(verdict: OvenVerdict, certified: bool) -> &'static str {
    if verdict == OvenVerdict::Baked && !certified {
        OvenVerdict::Proofed.label()
    } else {
        verdict.label()
    }
}

fn normalize_crypto_token(s: &str) -> String {
    s.chars()
        .filter(|c| c.is_ascii_alphanumeric())
        .map(|c| c.to_ascii_uppercase())
        .collect()
}

fn text_mentions_primitive(text: &str, prim_name: &str) -> bool {
    let target_norm = normalize_crypto_token(prim_name);
    if target_norm.is_empty() {
        return false;
    }
    text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '-')
        .filter(|tok| !tok.is_empty())
        .any(|tok| normalize_crypto_token(tok) == target_norm)
}

fn is_broken_hash_primitive(prim: &PrimitiveInfo) -> bool {
    let norm = normalize_crypto_token(prim.name);
    matches!(prim.kind, PrimitiveKind::Hash | PrimitiveKind::Checksum)
        || matches!(norm.as_str(), "MD5" | "SHA1" | "MD4" | "CRC32")
}

fn bake_expr_dotted_path(expr: &Expr) -> Option<Vec<String>> {
    match expr {
        Expr::Ident(s) => Some(vec![s.clone()]),
        Expr::Field { base, field } => {
            let mut p = bake_expr_dotted_path(&base.node)?;
            p.push(field.clone());
            Some(p)
        }
        _ => None,
    }
}

fn bake_callee_owner_method(callee: &Expr) -> Option<(Vec<String>, Option<String>)> {
    let path = bake_expr_dotted_path(callee)?;
    if path.is_empty() {
        return None;
    }
    if path.len() == 1 {
        Some((path, None))
    } else {
        let method = path.last().cloned();
        let mut owner = path;
        owner.pop();
        Some((owner, method))
    }
}

fn bake_find_scheme<'a>(
    ir: &'a TypedIr,
    owner_path: &[String],
) -> Option<&'a proofoven_ir::schemes::SchemeInfo> {
    let owner = owner_path.join(".");
    if let Some(s) = ir
        .schemes
        .iter()
        .find(|s| s.qualified_name == owner || s.name == owner)
    {
        return Some(s);
    }
    // Support calls from inside a module omitting the module prefix (unique suffix match).
    let suffix = format!(".{owner}");
    let mut matches = ir
        .schemes
        .iter()
        .filter(|s| s.qualified_name.ends_with(&suffix) || s.name == owner);
    let first = matches.next()?;
    if matches.next().is_some() {
        return None;
    }
    Some(first)
}

fn bake_scheme_call<'a>(
    callee: &Expr,
    ir: &'a TypedIr,
) -> Option<(&'a proofoven_ir::schemes::SchemeInfo, Option<String>)> {
    let (owner_path, method) = bake_callee_owner_method(callee)?;
    let scheme = bake_find_scheme(ir, &owner_path)?;
    Some((scheme, method))
}

fn bake_resolved_primitive_callee(
    callee: &Expr,
) -> Option<(&'static PrimitiveInfo, Option<String>)> {
    let (owner_path, method) = bake_callee_owner_method(callee)?;
    let owner = owner_path.join(".");
    let info = lookup_primitive_or_alias(&owner)?;
    Some((info, method))
}

fn callee_is_strong_aead(callee: &Expr, ir: &TypedIr) -> bool {
    if let Some((scheme, _)) = bake_scheme_call(callee, ir) {
        if scheme.is_aead {
            return true;
        }
    }
    bake_resolved_primitive_callee(callee)
        .is_some_and(|(info, _)| info.kind == PrimitiveKind::Aead)
}

/// Whether a resolved call is a MAC / signature / KDF / commitment / proof sink
/// whose input hash is security-critical.
fn callee_is_critical_hash_sink(callee: &Expr, ir: &TypedIr) -> bool {
    if let Some((scheme, _)) = bake_scheme_call(callee, ir) {
        if matches!(scheme.effective_kind, Some(SchemeKind::MAC | SchemeKind::Sig)) {
            return true;
        }
    }
    if let Some((info, _)) = bake_resolved_primitive_callee(callee) {
        if matches!(
            info.kind,
            PrimitiveKind::Mac
                | PrimitiveKind::Kdf
                | PrimitiveKind::Signature
                | PrimitiveKind::ThresholdSig
                | PrimitiveKind::AdaptorSig
                | PrimitiveKind::Zkp
        ) {
            return true;
        }
    }
    false
}

fn bake_call_arg_slot_names(
    callee: &Expr,
    args: &[proofoven_syntax::CallArg],
) -> Vec<Option<String>> {
    let spec_params = bake_callee_owner_method(callee).and_then(|(owner, method)| {
        let method = method?;
        let owner_join = owner.join(".");
        let full = format!("{owner_join}.{method}");
        proofoven_ir::stdlib_api::lookup_arg_order(&full)
            .or_else(|| {
                let leaf_owner = owner.last()?;
                proofoven_ir::stdlib_api::lookup_arg_order(&format!("{leaf_owner}.{method}"))
            })
            .map(|spec| spec.params)
    });
    args.iter()
        .enumerate()
        .map(|(i, a)| {
            if let Some(n) = &a.name {
                Some(n.clone())
            } else {
                spec_params.and_then(|p| p.get(i)).map(|s| (*s).to_string())
            }
        })
        .collect()
}

fn bake_aead_key_arg_indices(
    callee: &Expr,
    args: &[proofoven_syntax::CallArg],
    ir: &TypedIr,
) -> Vec<usize> {
    let names = bake_call_arg_slot_names(callee, args);
    let mut out = Vec::new();
    for (i, name) in names.iter().enumerate() {
        if name
            .as_deref()
            .is_some_and(|n| matches!(n, "key" | "k" | "sk"))
        {
            out.push(i);
        }
    }
    if out.is_empty() {
        // User AEAD scheme `@roles(key = ...)`: match the role parameter name.
        if let Some((scheme, _)) = bake_scheme_call(callee, ir) {
            if let Some(key_name) = scheme.roles.as_ref().and_then(|r| r.key.as_deref()) {
                for (i, name) in names.iter().enumerate() {
                    if name.as_deref() == Some(key_name)
                        || args
                            .get(i)
                            .and_then(|a| a.name.as_deref())
                            == Some(key_name)
                    {
                        out.push(i);
                    }
                }
            }
        }
    }
    if out.is_empty() && !args.is_empty() {
        // Step-8b canonical primitives are key-first.
        out.push(0);
    }
    out
}

fn expr_references_broken_primitive_bake(expr: &Expr, prim_name: &str) -> bool {
    match expr {
        Expr::Ident(name) => lookup_primitive_or_alias(name)
            .is_some_and(|info| info.name == prim_name),
        Expr::Field { base, .. } => {
            if let Some(path) = bake_expr_dotted_path(expr) {
                if let Some(info) = lookup_primitive_or_alias(&path.join(".")) {
                    if info.name == prim_name {
                        return true;
                    }
                }
            }
            expr_references_broken_primitive_bake(&base.node, prim_name)
        }
        Expr::Index { base, index } => {
            if let Some(base_path) = bake_expr_dotted_path(&base.node) {
                if base_path.first().map(String::as_str) == Some("std") {
                    if let Expr::Str(key) = &index.node {
                        if lookup_primitive_or_alias(key)
                            .is_some_and(|info| info.name == prim_name)
                        {
                            return true;
                        }
                    }
                }
            }
            expr_references_broken_primitive_bake(&base.node, prim_name)
                || expr_references_broken_primitive_bake(&index.node, prim_name)
        }
        Expr::Call { callee, using, args } => {
            expr_references_broken_primitive_bake(&callee.node, prim_name)
                || using
                    .iter()
                    .any(|(_, e)| expr_references_broken_primitive_bake(&e.node, prim_name))
                || args
                    .iter()
                    .any(|a| expr_references_broken_primitive_bake(&a.value.node, prim_name))
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => expr_references_broken_primitive_bake(&expr.node, prim_name),
        Expr::Binary { lhs, rhs, .. } => {
            expr_references_broken_primitive_bake(&lhs.node, prim_name)
                || expr_references_broken_primitive_bake(&rhs.node, prim_name)
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => xs
            .iter()
            .any(|x| expr_references_broken_primitive_bake(&x.node, prim_name)),
        Expr::Map(pairs) => pairs.iter().any(|(k, v)| {
            expr_references_broken_primitive_bake(&k.node, prim_name)
                || expr_references_broken_primitive_bake(&v.node, prim_name)
        }),
        Expr::Slice { base, start, end } => {
            expr_references_broken_primitive_bake(&base.node, prim_name)
                || start
                    .as_ref()
                    .is_some_and(|s| expr_references_broken_primitive_bake(&s.node, prim_name))
                || end
                    .as_ref()
                    .is_some_and(|e| expr_references_broken_primitive_bake(&e.node, prim_name))
        }
        Expr::Range { start, end, .. } => {
            expr_references_broken_primitive_bake(&start.node, prim_name)
                || expr_references_broken_primitive_bake(&end.node, prim_name)
        }
        Expr::ListComp { elem, iter, filter, .. }
        | Expr::SetComp { elem, iter, filter, .. } => {
            expr_references_broken_primitive_bake(&elem.node, prim_name)
                || expr_references_broken_primitive_bake(&iter.node, prim_name)
                || filter
                    .as_ref()
                    .is_some_and(|f| expr_references_broken_primitive_bake(&f.node, prim_name))
        }
        Expr::Lambda { body: LambdaBody::Expr(e), .. } => {
            expr_references_broken_primitive_bake(&e.node, prim_name)
        }
        Expr::Lambda { body: LambdaBody::Block(stmts), .. } => stmts.iter().any(|s| {
            stmt_references_broken_primitive_bake(&s.node, prim_name)
        }),
        Expr::IfExpr { cond, then_expr, else_expr } => {
            expr_references_broken_primitive_bake(&cond.node, prim_name)
                || expr_references_broken_primitive_bake(&then_expr.node, prim_name)
                || expr_references_broken_primitive_bake(&else_expr.node, prim_name)
        }
        _ => false,
    }
}

fn stmt_references_broken_primitive_bake(stmt: &Stmt, prim_name: &str) -> bool {
    match stmt {
        Stmt::Assign { value, .. } => {
            expr_references_broken_primitive_bake(&value.node, prim_name)
        }
        Stmt::Sample { dist, .. } => {
            expr_references_broken_primitive_bake(&dist.node, prim_name)
        }
        Stmt::Recv { source, .. } => {
            expr_references_broken_primitive_bake(&source.node, prim_name)
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            expr_references_broken_primitive_bake(&cond.node, prim_name)
        }
        Stmt::Print(xs) | Stmt::Log(xs) => xs
            .iter()
            .any(|e| expr_references_broken_primitive_bake(&e.node, prim_name)),
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
            expr_references_broken_primitive_bake(&e.node, prim_name)
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            expr_references_broken_primitive_bake(&msg.node, prim_name)
        }
        Stmt::Leak(args) | Stmt::Plot { args } => args
            .iter()
            .any(|a| expr_references_broken_primitive_bake(&a.value.node, prim_name)),
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            expr_references_broken_primitive_bake(&e.node, prim_name)
        }
        Stmt::For { iter, body, .. } => {
            expr_references_broken_primitive_bake(&iter.node, prim_name)
                || body
                    .iter()
                    .any(|s| stmt_references_broken_primitive_bake(&s.node, prim_name))
        }
        Stmt::While { cond, body, .. } => {
            expr_references_broken_primitive_bake(&cond.node, prim_name)
                || body
                    .iter()
                    .any(|s| stmt_references_broken_primitive_bake(&s.node, prim_name))
        }
        Stmt::Loop { body } => body
            .iter()
            .any(|s| stmt_references_broken_primitive_bake(&s.node, prim_name)),
        Stmt::If { cond, then_branch, else_branch } => {
            expr_references_broken_primitive_bake(&cond.node, prim_name)
                || then_branch
                    .iter()
                    .any(|s| stmt_references_broken_primitive_bake(&s.node, prim_name))
                || else_branch.as_ref().is_some_and(|eb| {
                    eb.iter()
                        .any(|s| stmt_references_broken_primitive_bake(&s.node, prim_name))
                })
        }
        Stmt::Match { scrutinee, arms } => {
            expr_references_broken_primitive_bake(&scrutinee.node, prim_name)
                || arms.iter().any(|(_, body)| {
                    body.iter()
                        .any(|s| stmt_references_broken_primitive_bake(&s.node, prim_name))
                })
        }
        _ => false,
    }
}

fn expr_uses_prim_or_vars_bake(
    expr: &Expr,
    prim_name: &str,
    hash_vars: &BTreeSet<String>,
) -> bool {
    if expr_references_broken_primitive_bake(expr, prim_name) {
        return true;
    }
    let mut ids = BTreeSet::new();
    collect_expr_idents_bake(expr, &mut ids);
    ids.iter().any(|id| hash_vars.contains(id))
}

fn expr_has_critical_hash_call_bake(
    expr: &Expr,
    prim_name: &str,
    hash_vars: &BTreeSet<String>,
    ir: &TypedIr,
) -> bool {
    match expr {
        Expr::Call {
            callee,
            using,
            args,
        } => {
            if callee_is_strong_aead(&callee.node, ir) {
                let key_indices = bake_aead_key_arg_indices(&callee.node, args, ir);
                for idx in key_indices {
                    if let Some(arg) = args.get(idx) {
                        if expr_uses_prim_or_vars_bake(&arg.value.node, prim_name, hash_vars) {
                            return true;
                        }
                    }
                }
            } else if callee_is_critical_hash_sink(&callee.node, ir) {
                if args
                    .iter()
                    .any(|a| expr_uses_prim_or_vars_bake(&a.value.node, prim_name, hash_vars))
                {
                    return true;
                }
            }
            if expr_has_critical_hash_call_bake(&callee.node, prim_name, hash_vars, ir) {
                return true;
            }
            for (_, e) in using {
                if expr_has_critical_hash_call_bake(&e.node, prim_name, hash_vars, ir) {
                    return true;
                }
            }
            for a in args {
                if expr_has_critical_hash_call_bake(&a.value.node, prim_name, hash_vars, ir) {
                    return true;
                }
            }
            false
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => {
            expr_has_critical_hash_call_bake(&expr.node, prim_name, hash_vars, ir)
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_has_critical_hash_call_bake(&lhs.node, prim_name, hash_vars, ir)
                || expr_has_critical_hash_call_bake(&rhs.node, prim_name, hash_vars, ir)
        }
        Expr::Index { base, index } => {
            expr_has_critical_hash_call_bake(&base.node, prim_name, hash_vars, ir)
                || expr_has_critical_hash_call_bake(&index.node, prim_name, hash_vars, ir)
        }
        Expr::Slice { base, start, end } => {
            expr_has_critical_hash_call_bake(&base.node, prim_name, hash_vars, ir)
                || start.as_ref().is_some_and(|s| {
                    expr_has_critical_hash_call_bake(&s.node, prim_name, hash_vars, ir)
                })
                || end.as_ref().is_some_and(|e| {
                    expr_has_critical_hash_call_bake(&e.node, prim_name, hash_vars, ir)
                })
        }
        Expr::Range { start, end, .. } => {
            expr_has_critical_hash_call_bake(&start.node, prim_name, hash_vars, ir)
                || expr_has_critical_hash_call_bake(&end.node, prim_name, hash_vars, ir)
        }
        Expr::Field { base, .. } => {
            expr_has_critical_hash_call_bake(&base.node, prim_name, hash_vars, ir)
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => xs
            .iter()
            .any(|x| expr_has_critical_hash_call_bake(&x.node, prim_name, hash_vars, ir)),
        Expr::Map(pairs) => pairs.iter().any(|(k, v)| {
            expr_has_critical_hash_call_bake(&k.node, prim_name, hash_vars, ir)
                || expr_has_critical_hash_call_bake(&v.node, prim_name, hash_vars, ir)
        }),
        Expr::ListComp { elem, iter, filter, .. }
        | Expr::SetComp { elem, iter, filter, .. } => {
            expr_has_critical_hash_call_bake(&elem.node, prim_name, hash_vars, ir)
                || expr_has_critical_hash_call_bake(&iter.node, prim_name, hash_vars, ir)
                || filter.as_ref().is_some_and(|f| {
                    expr_has_critical_hash_call_bake(&f.node, prim_name, hash_vars, ir)
                })
        }
        Expr::Lambda { body: LambdaBody::Expr(e), .. } => {
            expr_has_critical_hash_call_bake(&e.node, prim_name, hash_vars, ir)
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            expr_has_critical_hash_call_bake(&cond.node, prim_name, hash_vars, ir)
                || expr_has_critical_hash_call_bake(&then_expr.node, prim_name, hash_vars, ir)
                || expr_has_critical_hash_call_bake(&else_expr.node, prim_name, hash_vars, ir)
        }
        _ => false,
    }
}

fn expr_contains_strong_aead_call(expr: &Expr, ir: &TypedIr) -> bool {
    match expr {
        Expr::Call { callee, using, args } => {
            callee_is_strong_aead(&callee.node, ir)
                || expr_contains_strong_aead_call(&callee.node, ir)
                || using
                    .iter()
                    .any(|(_, e)| expr_contains_strong_aead_call(&e.node, ir))
                || args
                    .iter()
                    .any(|a| expr_contains_strong_aead_call(&a.value.node, ir))
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => expr_contains_strong_aead_call(&expr.node, ir),
        Expr::Binary { lhs, rhs, .. } => {
            expr_contains_strong_aead_call(&lhs.node, ir)
                || expr_contains_strong_aead_call(&rhs.node, ir)
        }
        Expr::Index { base, index } => {
            expr_contains_strong_aead_call(&base.node, ir)
                || expr_contains_strong_aead_call(&index.node, ir)
        }
        Expr::Field { base, .. } => expr_contains_strong_aead_call(&base.node, ir),
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => xs
            .iter()
            .any(|x| expr_contains_strong_aead_call(&x.node, ir)),
        Expr::IfExpr { cond, then_expr, else_expr } => {
            expr_contains_strong_aead_call(&cond.node, ir)
                || expr_contains_strong_aead_call(&then_expr.node, ir)
                || expr_contains_strong_aead_call(&else_expr.node, ir)
        }
        _ => false,
    }
}

fn collect_proto_stmts_bake<'a>(stmts: &'a [Spanned<ProtoStmt>], out: &mut Vec<&'a Stmt>) {
    for item in stmts {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_proto_stmts_bake(body, out),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for s in body {
                    out.push(&s.node);
                }
            }
            ProtoStmt::Stmt(s) => out.push(s),
            ProtoStmt::State(_) | ProtoStmt::SendArrow { .. } => {}
        }
    }
}

fn collect_pattern_names(pat: &Pattern, out: &mut Vec<String>) {
    match pat {
        Pattern::Ident(name) => out.push(name.clone()),
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                collect_pattern_names(p, out);
            }
        }
        Pattern::Index { base, .. } | Pattern::Field { base, .. } => out.push(base.clone()),
        Pattern::Wildcard | Pattern::Literal(_) => {}
    }
}

fn expr_qualified_chain(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(name) => Some(name.clone()),
        Expr::Field { base, field } => {
            Some(format!("{}.{field}", expr_qualified_chain(&base.node)?))
        }
        _ => None,
    }
}

fn collect_expr_idents_bake(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(name) => {
            out.insert(name.clone());
        }
        Expr::Field { base, .. } => {
            if let Some(qname) = expr_qualified_chain(expr) {
                out.insert(qname);
            }
            collect_expr_idents_bake(&base.node, out);
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            collect_expr_idents_bake(&callee.node, out);
            for (_, e) in using {
                collect_expr_idents_bake(&e.node, out);
            }
            for a in args {
                collect_expr_idents_bake(&a.value.node, out);
            }
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => collect_expr_idents_bake(&expr.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_idents_bake(&lhs.node, out);
            collect_expr_idents_bake(&rhs.node, out);
        }
        Expr::Index { base, index } => {
            collect_expr_idents_bake(&base.node, out);
            collect_expr_idents_bake(&index.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_expr_idents_bake(&x.node, out);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                collect_expr_idents_bake(&k.node, out);
                collect_expr_idents_bake(&v.node, out);
            }
        }
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => {
            collect_expr_idents_bake(&elem.node, out);
            collect_expr_idents_bake(&iter.node, out);
            if let Some(f) = filter {
                collect_expr_idents_bake(&f.node, out);
            }
        }
        Expr::Lambda {
            body: LambdaBody::Expr(e),
            ..
        } => collect_expr_idents_bake(&e.node, out),
        Expr::Lambda {
            body: LambdaBody::Block(stmts),
            ..
        } => {
            for s in stmts {
                collect_stmt_idents_bake(&s.node, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_expr_idents_bake(&cond.node, out);
            collect_expr_idents_bake(&then_expr.node, out);
            collect_expr_idents_bake(&else_expr.node, out);
        }
        Expr::Realizes { proto, func } => {
            collect_expr_idents_bake(&proto.node, out);
            collect_expr_idents_bake(&func.node, out);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            collect_expr_idents_bake(&construction.node, out);
            collect_expr_idents_bake(&ideal.node, out);
            if let Some(sim) = simulator {
                collect_expr_idents_bake(&sim.node, out);
            }
        }
        _ => {}
    }
}

fn collect_stmt_idents_bake(stmt: &Stmt, out: &mut BTreeSet<String>) {
    match stmt {
        Stmt::Assign { value, .. } => collect_expr_idents_bake(&value.node, out),
        Stmt::Sample { dist, .. } => collect_expr_idents_bake(&dist.node, out),
        Stmt::Recv { source, .. } => collect_expr_idents_bake(&source.node, out),
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            collect_expr_idents_bake(&cond.node, out);
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for x in xs {
                collect_expr_idents_bake(&x.node, out);
            }
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
            collect_expr_idents_bake(&e.node, out);
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            collect_expr_idents_bake(&msg.node, out);
        }
        Stmt::Leak(args) => {
            for a in args {
                collect_expr_idents_bake(&a.value.node, out);
            }
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            collect_expr_idents_bake(&e.node, out);
        }
        Stmt::For { iter, body, .. } => {
            collect_expr_idents_bake(&iter.node, out);
            for s in body {
                collect_stmt_idents_bake(&s.node, out);
            }
        }
        Stmt::While { cond, body, .. } => {
            collect_expr_idents_bake(&cond.node, out);
            for s in body {
                collect_stmt_idents_bake(&s.node, out);
            }
        }
        Stmt::Loop { body } => {
            for s in body {
                collect_stmt_idents_bake(&s.node, out);
            }
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_expr_idents_bake(&cond.node, out);
            for s in then_branch {
                collect_stmt_idents_bake(&s.node, out);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_stmt_idents_bake(&s.node, out);
                }
            }
        }
        Stmt::Match { scrutinee, arms } => {
            collect_expr_idents_bake(&scrutinee.node, out);
            for (_, body) in arms {
                for s in body {
                    collect_stmt_idents_bake(&s.node, out);
                }
            }
        }
        _ => {}
    }
}

fn find_protocol_body<'a>(
    items: &'a [Spanned<TopDecl>],
    target_name: &str,
) -> Option<&'a [Spanned<ProtoStmt>]> {
    for item in items {
        match &item.node {
            TopDecl::Protocol { name, body, .. } if name == target_name => {
                return Some(body.as_slice());
            }
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                if let Some(found) = find_protocol_body(body, target_name) {
                    return Some(found);
                }
            }
            _ => {}
        }
    }
    None
}

#[derive(Default)]
struct ProtoFlowFacts {
    var_defs: BTreeMap<String, Vec<Expr>>,
    sent_exprs: Vec<Spanned<Expr>>,
    guard_exprs: Vec<Expr>,
    all_exprs: Vec<Expr>,
    all_stmts: Vec<Stmt>,
}

impl ProtoFlowFacts {
    fn collect_proto(&mut self, stmts: &[Spanned<ProtoStmt>]) {
        for item in stmts {
            match &item.node {
                ProtoStmt::State(fields) => {
                    for (name, e) in fields {
                        self.var_defs.entry(name.clone()).or_default().push(e.node.clone());
                        self.all_exprs.push(e.node.clone());
                    }
                }
                ProtoStmt::ManualRound { body, .. }
                | ProtoStmt::LoopRound { body, .. }
                | ProtoStmt::Phase { body, .. } => self.collect_proto(body),
                ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                    for s in body {
                        self.collect_stmt(&s.node);
                    }
                }
                ProtoStmt::SendArrow { msg, .. } => {
                    self.sent_exprs.push(msg.clone());
                    self.all_exprs.push(msg.node.clone());
                }
                ProtoStmt::Stmt(s) => self.collect_stmt(s),
            }
        }
    }

    fn collect_stmt(&mut self, stmt: &Stmt) {
        self.all_stmts.push(stmt.clone());
        match stmt {
            Stmt::Assign { pattern, value, .. } => {
                let mut names = Vec::new();
                collect_pattern_names(pattern, &mut names);
                for name in names {
                    self.var_defs
                        .entry(name)
                        .or_default()
                        .push(value.node.clone());
                }
                self.all_exprs.push(value.node.clone());
            }
            Stmt::Sample { dist, .. } => self.all_exprs.push(dist.node.clone()),
            Stmt::Recv { source, .. } => self.all_exprs.push(source.node.clone()),
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                self.guard_exprs.push(cond.node.clone());
                self.all_exprs.push(cond.node.clone());
            }
            Stmt::Print(xs) | Stmt::Log(xs) => {
                for e in xs {
                    self.all_exprs.push(e.node.clone());
                }
            }
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
                self.sent_exprs.push(e.clone());
                self.all_exprs.push(e.node.clone());
            }
            Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
                self.sent_exprs.push(msg.clone());
                self.all_exprs.push(msg.node.clone());
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args {
                    self.all_exprs.push(a.value.node.clone());
                }
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                self.sent_exprs.push(e.clone());
                self.all_exprs.push(e.node.clone());
            }
            Stmt::For { iter, body, .. } => {
                self.all_exprs.push(iter.node.clone());
                for s in body {
                    self.collect_stmt(&s.node);
                }
            }
            Stmt::While { cond, body, .. } => {
                self.all_exprs.push(cond.node.clone());
                for s in body {
                    self.collect_stmt(&s.node);
                }
            }
            Stmt::Loop { body } => {
                for s in body {
                    self.collect_stmt(&s.node);
                }
            }
            Stmt::If { cond, then_branch, else_branch } => {
                self.all_exprs.push(cond.node.clone());
                for s in then_branch {
                    self.collect_stmt(&s.node);
                }
                if let Some(eb) = else_branch {
                    for s in eb {
                        self.collect_stmt(&s.node);
                    }
                }
            }
            Stmt::Match { scrutinee, arms } => {
                self.all_exprs.push(scrutinee.node.clone());
                for (_, body) in arms {
                    for s in body {
                        self.collect_stmt(&s.node);
                    }
                }
            }
            _ => {}
        }
    }

    fn sent_var_closure(&self) -> BTreeSet<String> {
        let mut sent_vars = BTreeSet::new();
        for e in &self.sent_exprs {
            collect_expr_idents_bake(&e.node, &mut sent_vars);
        }
        let mut changed = true;
        while changed {
            changed = false;
            let snapshot: Vec<String> = sent_vars.iter().cloned().collect();
            for v in snapshot {
                if let Some(defs) = self.var_defs.get(&v) {
                    for def in defs {
                        let mut ids = BTreeSet::new();
                        collect_expr_idents_bake(def, &mut ids);
                        for id in ids {
                            if sent_vars.insert(id) {
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
        sent_vars
    }
}

/// Property-dependent security-criticality check for broken hash primitives
/// (`MD5`, `SHA1`, `MD4`, `CRC32`).
///
/// A broken hash is security-critical if:
/// 1. It is listed in `assuming` (or `threat` ROM/QROM) on the protocol or any theorem, OR
/// 2. It (or a variable derived from it) is used inside a `verify`, `assert`, commitment,
///    signature, MAC, KDF, or AEAD-key expression, OR
/// 3. The protocol's sent data does NOT actually come from a connected authenticated
///    cipher (`AES_GCM`, `ChaCha20_Poly1305`, `Ascon`, or a resolved AEAD scheme).
/// Dead identifiers such as `K = AES_GCM` never count as connected authenticated encryption.
fn is_broken_hash_security_critical(
    ast: &SourceFile,
    ir: &TypedIr,
    target_proto: &str,
    prim_name: &str,
) -> bool {
    let assumed_on_proto = ir.proto_items.iter().any(|p| {
        p.name == target_proto
            && (p.assuming.iter().any(|a| text_mentions_primitive(a, prim_name))
                || p.threat
                    .as_deref()
                    .is_some_and(|t| text_mentions_primitive(t, prim_name)))
    });
    if assumed_on_proto {
        return true;
    }

    let assumed_on_theorem = ir.theorem_items.iter().any(|t| {
        t.assuming.iter().any(|a| text_mentions_primitive(a, prim_name))
            || t.threat
                .as_deref()
                .is_some_and(|th| text_mentions_primitive(th, prim_name))
    });
    if assumed_on_theorem {
        return true;
    }

    let Some(proto_body) = find_protocol_body(&ast.items, target_proto) else {
        return true;
    };

    let mut facts = ProtoFlowFacts::default();
    facts.collect_proto(proto_body);
    let sent_vars = facts.sent_var_closure();

    // Authenticated encryption must be an actual resolved call reachable from sent data.
    let mut connected_aead = facts
        .sent_exprs
        .iter()
        .any(|e| expr_contains_strong_aead_call(&e.node, ir));
    if !connected_aead {
        for v in &sent_vars {
            if let Some(defs) = facts.var_defs.get(v) {
                if defs
                    .iter()
                    .any(|d| expr_contains_strong_aead_call(d, ir))
                {
                    connected_aead = true;
                    break;
                }
            }
        }
    }
    if !connected_aead {
        return true;
    }

    // Compute variables carrying the broken hash (or values derived from it).
    let mut hash_vars: BTreeSet<String> = BTreeSet::new();
    let mut changed = true;
    while changed {
        changed = false;
        for (var, defs) in &facts.var_defs {
            if hash_vars.contains(var) {
                continue;
            }
            if defs.iter().any(|d| {
                expr_references_broken_primitive_bake(d, prim_name)
                    || expr_uses_prim_or_vars_bake(d, prim_name, &hash_vars)
            }) {
                hash_vars.insert(var.clone());
                changed = true;
            }
        }
    }

    // Verify/assert guards treat any broken-hash-tainted value as security-critical.
    for guard in &facts.guard_exprs {
        if expr_uses_prim_or_vars_bake(guard, prim_name, &hash_vars) {
            return true;
        }
    }
    for expr in &facts.all_exprs {
        if expr_has_critical_hash_call_bake(expr, prim_name, &hash_vars, ir) {
            return true;
        }
    }
    false
}

/// Names of user `fn` declarations transitively called from a statement slice.
fn collect_called_fn_names_stmt(stmt: &Stmt, out: &mut BTreeSet<String>) {
    match stmt {
        Stmt::Assign { value, .. } => collect_called_fn_names_expr(&value.node, out),
        Stmt::Sample { dist, .. } => collect_called_fn_names_expr(&dist.node, out),
        Stmt::Recv { source, .. } => collect_called_fn_names_expr(&source.node, out),
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            collect_called_fn_names_expr(&cond.node, out)
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for e in xs {
                collect_called_fn_names_expr(&e.node, out);
            }
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) | Stmt::StepRound { round: e } => {
            collect_called_fn_names_expr(&e.node, out)
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            collect_called_fn_names_expr(&msg.node, out)
        }
        Stmt::Leak(args) | Stmt::Plot { args } => {
            for a in args {
                collect_called_fn_names_expr(&a.value.node, out);
            }
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            collect_called_fn_names_expr(&e.node, out)
        }
        Stmt::For { iter, body, .. } => {
            collect_called_fn_names_expr(&iter.node, out);
            for s in body {
                collect_called_fn_names_stmt(&s.node, out);
            }
        }
        Stmt::While { cond, body, .. } => {
            collect_called_fn_names_expr(&cond.node, out);
            for s in body {
                collect_called_fn_names_stmt(&s.node, out);
            }
        }
        Stmt::Loop { body } => {
            for s in body {
                collect_called_fn_names_stmt(&s.node, out);
            }
        }
        Stmt::If { cond, then_branch, else_branch } => {
            collect_called_fn_names_expr(&cond.node, out);
            for s in then_branch {
                collect_called_fn_names_stmt(&s.node, out);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_called_fn_names_stmt(&s.node, out);
                }
            }
        }
        Stmt::Match { scrutinee, arms } => {
            collect_called_fn_names_expr(&scrutinee.node, out);
            for (_, body) in arms {
                for s in body {
                    collect_called_fn_names_stmt(&s.node, out);
                }
            }
        }
        _ => {}
    }
}

fn collect_called_fn_names_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Call { callee, using, args } => {
            if let Some(path) = bake_expr_dotted_path(&callee.node) {
                if let Some(last) = path.last() {
                    out.insert(last.clone());
                }
                out.insert(path.join("."));
            }
            collect_called_fn_names_expr(&callee.node, out);
            for (_, e) in using {
                collect_called_fn_names_expr(&e.node, out);
            }
            for a in args {
                collect_called_fn_names_expr(&a.value.node, out);
            }
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => collect_called_fn_names_expr(&expr.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_called_fn_names_expr(&lhs.node, out);
            collect_called_fn_names_expr(&rhs.node, out);
        }
        Expr::Field { base, .. } => collect_called_fn_names_expr(&base.node, out),
        Expr::Index { base, index } => {
            collect_called_fn_names_expr(&base.node, out);
            collect_called_fn_names_expr(&index.node, out);
        }
        Expr::Slice { base, start, end } => {
            collect_called_fn_names_expr(&base.node, out);
            if let Some(s) = start {
                collect_called_fn_names_expr(&s.node, out);
            }
            if let Some(e) = end {
                collect_called_fn_names_expr(&e.node, out);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_called_fn_names_expr(&x.node, out);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                collect_called_fn_names_expr(&k.node, out);
                collect_called_fn_names_expr(&v.node, out);
            }
        }
        Expr::ListComp { elem, iter, filter, .. }
        | Expr::SetComp { elem, iter, filter, .. } => {
            collect_called_fn_names_expr(&elem.node, out);
            collect_called_fn_names_expr(&iter.node, out);
            if let Some(f) = filter {
                collect_called_fn_names_expr(&f.node, out);
            }
        }
        Expr::Lambda { body: LambdaBody::Expr(e), .. } => {
            collect_called_fn_names_expr(&e.node, out)
        }
        Expr::Lambda { body: LambdaBody::Block(stmts), .. } => {
            for s in stmts {
                collect_called_fn_names_stmt(&s.node, out);
            }
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            collect_called_fn_names_expr(&cond.node, out);
            collect_called_fn_names_expr(&then_expr.node, out);
            collect_called_fn_names_expr(&else_expr.node, out);
        }
        _ => {}
    }
}

fn collect_fn_bodies<'a>(
    items: &'a [Spanned<TopDecl>],
    out: &mut BTreeMap<String, &'a [Spanned<Stmt>]>,
) {
    for item in items {
        match &item.node {
            TopDecl::Fn { name, body, .. } => {
                out.insert(name.clone(), body.as_slice());
            }
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Algebra { body, .. } => collect_fn_bodies(body, out),
            TopDecl::Impl { body, .. } => collect_fn_bodies(body, out),
            _ => {}
        }
    }
}

fn collect_proto_callees<'a>(stmts: &[Spanned<ProtoStmt>], out: &mut BTreeSet<String>) {
    for item in stmts {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_proto_callees(body, out),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for s in body {
                    collect_called_fn_names_stmt(&s.node, out);
                }
            }
            ProtoStmt::SendArrow { msg, .. } => collect_called_fn_names_expr(&msg.node, out),
            ProtoStmt::Stmt(s) => collect_called_fn_names_stmt(s, out),
            ProtoStmt::State(fields) => {
                for (_, e) in fields {
                    collect_called_fn_names_expr(&e.node, out);
                }
            }
        }
    }
}

/// Helper functions transitively reachable from a protocol body (SC-03).
fn reachable_helpers_for_protocol(ast: &SourceFile, proto_name: &str) -> BTreeSet<String> {
    let Some(proto_body) = find_protocol_body(&ast.items, proto_name) else {
        return BTreeSet::new();
    };
    let mut fn_bodies = BTreeMap::new();
    collect_fn_bodies(&ast.items, &mut fn_bodies);
    let mut seen = BTreeSet::new();
    let mut queue = BTreeSet::new();
    collect_proto_callees(proto_body, &mut queue);
    while let Some(name) = queue.pop_first() {
        let key = if fn_bodies.contains_key(&name) {
            name
        } else {
            let leaf = name.rsplit('.').next().unwrap_or(&name).to_string();
            if fn_bodies.contains_key(&leaf) {
                leaf
            } else {
                continue;
            }
        };
        if !seen.insert(key.clone()) {
            continue;
        }
        if let Some(body) = fn_bodies.get(&key) {
            for s in *body {
                collect_called_fn_names_stmt(&s.node, &mut queue);
            }
        }
    }
    seen
}

/// Guardrail: if a protocol targeted by `oven bake` imports `std.classical.*` or
/// `std.legacy.*`, or uses broken/legacy primitives (`MD5`, `SHA1`, `DES`, `RC4`,
/// `AES_ECB`, `TextbookRSA`, `TripleDES`, `AES_CBC_NoMAC`, etc.), audit them
/// honestly (`reexecuted_verified: false`, `AccessModel::StaticAudit`).
///
/// Broken hashes (`MD5`, `SHA1`, `MD4`, `CRC32`) burn (`E_BROKEN_PRIMITIVE`) when
/// used in a security-critical role (assumed, verified/committed/signed/MACed, or
/// without a stronger AEAD wrapping the data); in strictly non-critical contexts
/// (e.g., public AAD derivation under `AES_GCM`), emit `W_BROKEN_PRIMITIVE`
/// warning (escalated to `E_BROKEN_PRIMITIVE` under `--strict`).
pub(crate) fn inject_legacy_primitive_protocol_witnesses(
    ast: &proofoven_syntax::SourceFile,
    ir: &proofoven_ir::TypedIr,
    analysis: &mut AnalysisReport,
    strict: bool,
) {
    let findings = scan_legacy_primitives(ast);
    if findings.is_empty() {
        return;
    }
    let default_target = ir
        .proto_items
        .first()
        .map(|p| p.name.clone())
        .or_else(|| ir.schemes.first().map(|s| s.name.clone()))
        .unwrap_or_else(|| "<module>".to_string());
    let mut seen: BTreeSet<(&'static str, String)> = BTreeSet::new();
    // SC-03: map each reachable helper function to the protocol(s) that can call it.
    let mut helper_protocols: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for p in &ir.proto_items {
        for helper in reachable_helpers_for_protocol(ast, &p.name) {
            helper_protocols
                .entry(helper)
                .or_default()
                .push(p.name.clone());
        }
    }

    for f in findings {
        if f.allowed_by_attr && !strict {
            continue;
        }
        let helper_target = f
            .in_function
            .as_deref()
            .and_then(|fn_name| {
                helper_protocols
                    .get(fn_name)
                    .or_else(|| {
                        fn_name
                            .rsplit('.')
                            .next()
                            .and_then(|leaf| helper_protocols.get(leaf))
                    })
            })
            .and_then(|protos| protos.first().cloned());
        let has_protocols = !ir.proto_items.is_empty();
        // R5-VRD-01: Broken/legacy primitives in non-protocol files (schemes, functions,
        // modules, imports) MUST also trigger broken-primitive checks — never silently
        // bypassed when `ir.proto_items.is_empty()`.
        let applies = !has_protocols
            || f.in_protocol.is_some()
            || f.is_import
            || helper_target.is_some()
            || f.in_function.is_some();
        if !applies {
            continue;
        }
        let target = f
            .in_protocol
            .clone()
            .or(helper_target)
            .or_else(|| f.in_function.clone())
            .unwrap_or_else(|| default_target.clone());
        if !seen.insert((f.primitive.name, target.clone())) {
            continue;
        }

        // Property-dependent burning for broken hash functions (`MD5`, `SHA1`, `MD4`, `CRC32`).
        if f.primitive.status == PrimitiveStatus::Broken
            && is_broken_hash_primitive(f.primitive)
            && !is_broken_hash_security_critical(ast, ir, &target, f.primitive.name)
            && !strict
        {
            let warn_msg = format!(
                "Protocol `{target}` references broken hash `{}` ({}) only in a non-critical context (wrapped by an authenticated cipher and not assumed/verified). Recommended replacement: {}. Pass `--strict` to escalate to `E_BROKEN_PRIMITIVE`.",
                f.primitive.name, f.context, f.primitive.replacement
            );
            let warn = DiagnosticEnvelope::warning("W_BROKEN_PRIMITIVE", f.span, warn_msg)
                .with_repair(format!(
                    "Replace `{}` with {}.",
                    f.primitive.name, f.primitive.replacement
                ));
            analysis.diagnostics.push(warn);
            continue;
        }

        let (verdict_impact, diag_code, attack_class, cause) = match f.primitive.status {
            PrimitiveStatus::Broken => (
                OvenVerdict::Burnt,
                "E_BROKEN_PRIMITIVE",
                "BrokenPrimitive",
                BurnCause::AttackWitness,
            ),
            PrimitiveStatus::Legacy => (
                OvenVerdict::BurntWeak,
                "E_LEGACY_PRIMITIVE_WEAK",
                "WeakLegacyPrimitive",
                BurnCause::WeakBitSecurity,
            ),
            PrimitiveStatus::Recommended => continue,
        };

        let attack_id = format!(
            "LEG-{}",
            f.primitive
                .name
                .to_ascii_uppercase()
                .replace(['.', '_'], "-")
        );
        let target_kind = if ir.proto_items.iter().any(|p| p.name == target) {
            "Protocol"
        } else {
            "Target"
        };
        let summary = format!(
            "{target_kind} `{target}` uses {} primitive `{}` ({}): {}. Recommended replacement: {}.",
            if verdict_impact == OvenVerdict::Burnt {
                "broken"
            } else {
                "weak legacy"
            },
            f.primitive.name,
            f.context,
            f.primitive.broken_assumption,
            f.primitive.replacement
        );
        let repairs = vec![
            format!(
                "Replace `{}` with {}.",
                f.primitive.name, f.primitive.replacement
            ),
            format!(
                "Known attacks on `{}`: {}",
                f.primitive.name, f.primitive.known_attacks
            ),
        ];
        let mut diag = DiagnosticEnvelope::error(diag_code, verdict_impact, f.span, summary.clone())
            .with_cause(cause);
        for tip in &repairs {
            diag = diag.with_repair(tip.clone());
        }
        let witness = AttackWitness {
            attack_id,
            attack_class: attack_class.to_string(),
            target_name: target,
            summary,
            reexecuted_verified: false,
            trace_steps: vec![
                format!("Static catalog audit detected `{}` via {}", f.primitive.name, f.context),
                format!("Broken assumption: {}", f.primitive.broken_assumption),
                format!(
                    "Classical: {} | Quantum: {}",
                    f.primitive.classical_bits, f.primitive.quantum_bits
                ),
            ],
            recovered_secret: None,
            observed_advantage: Some(1.0),
            claimed_bound: None,
            goal: Some(AttackGoal::PolicyViolation),
            access_model: Some(AccessModel::StaticAudit),
            queries: None,
            data_bytes: None,
            repair_recipe: repairs,
            diagnostic: diag.clone(),
        };
        analysis.witnesses.push(witness);
        analysis.diagnostics.push(diag);
        analysis.verdict = combine_verdict(analysis.verdict, verdict_impact);
    }
}

/// Extracted security claim from an `.oven` specification for claim-gated `oven bake`.
#[derive(Debug, Clone)]
pub(crate) struct ExtractedClaim {
    pub kind: &'static str,
    pub name: String,
    pub claim_text: String,
    pub threat_text: String,
    pub numeric_bound: Option<f64>,
    /// Canonical notion name when this claim came from `claim: S is N`.
    pub notion: Option<String>,
    /// Optional transitive call-graph scope of function/identifier names referenced by
    /// this claim's declared game/protocol/scheme body. `None` means unscoped (applies
    /// to any cipher function in the specification).
    pub scoped_targets: Option<BTreeSet<String>>,
}

#[derive(Debug, Clone, Default)]
pub(crate) struct ClaimSet {
    pub claims: Vec<ExtractedClaim>,
    pub checked_default_notions: Vec<String>,
    pub has_non_scheme_claims: bool,
}

fn parse_concrete_numeric_bound(raw: &str) -> Option<f64> {
    // Recursive-descent arithmetic parser with standard precedence and associativity:
    //   expr    := term (('+' | '-') term)*      (left-assoc)
    //   term    := unary (('*' | '/') unary)*    (left-assoc)
    //   unary   := ('+' | '-') unary | power
    //   power   := primary ('^' unary)?          (right-assoc; allows `2^-128`)
    //   primary := '(' expr ')' | number
    struct Parser<'a> {
        bytes: &'a [u8],
        pos: usize,
    }
    impl<'a> Parser<'a> {
        fn peek(&self) -> Option<u8> {
            self.bytes.get(self.pos).copied()
        }
        fn parse_expr(&mut self) -> Option<f64> {
            let mut acc = self.parse_term()?;
            loop {
                match self.peek() {
                    Some(b'+') => {
                        self.pos += 1;
                        let rhs = self.parse_term()?;
                        acc += rhs;
                        if !acc.is_finite() {
                            return None;
                        }
                    }
                    Some(b'-') => {
                        self.pos += 1;
                        let rhs = self.parse_term()?;
                        acc -= rhs;
                        if !acc.is_finite() {
                            return None;
                        }
                    }
                    _ => break,
                }
            }
            Some(acc)
        }
        fn parse_term(&mut self) -> Option<f64> {
            let mut acc = self.parse_unary()?;
            loop {
                match self.peek() {
                    Some(b'*') => {
                        self.pos += 1;
                        let rhs = self.parse_unary()?;
                        acc *= rhs;
                        if !acc.is_finite() {
                            return None;
                        }
                    }
                    Some(b'/') => {
                        self.pos += 1;
                        let rhs = self.parse_unary()?;
                        if rhs == 0.0 || !rhs.is_finite() {
                            return None;
                        }
                        acc /= rhs;
                        if !acc.is_finite() {
                            return None;
                        }
                    }
                    _ => break,
                }
            }
            Some(acc)
        }
        fn parse_unary(&mut self) -> Option<f64> {
            match self.peek() {
                Some(b'+') => {
                    self.pos += 1;
                    self.parse_unary()
                }
                Some(b'-') => {
                    self.pos += 1;
                    let v = -self.parse_unary()?;
                    v.is_finite().then_some(v)
                }
                _ => self.parse_power(),
            }
        }
        fn parse_power(&mut self) -> Option<f64> {
            let base = self.parse_primary()?;
            if self.peek() == Some(b'^') {
                self.pos += 1;
                let exp = self.parse_unary()?;
                if !exp.is_finite() {
                    return None;
                }
                let v = base.powf(exp);
                v.is_finite().then_some(v)
            } else {
                Some(base)
            }
        }
        fn parse_primary(&mut self) -> Option<f64> {
            if self.peek() == Some(b'(') {
                self.pos += 1;
                let v = self.parse_expr()?;
                if self.peek() != Some(b')') {
                    return None;
                }
                self.pos += 1;
                Some(v)
            } else {
                self.parse_number()
            }
        }
        fn parse_number(&mut self) -> Option<f64> {
            let start = self.pos;
            let mut has_digits = false;
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                has_digits = true;
                self.pos += 1;
            }
            if self.peek() == Some(b'.') {
                self.pos += 1;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    has_digits = true;
                    self.pos += 1;
                }
            }
            if !has_digits {
                return None;
            }
            if matches!(self.peek(), Some(b'e' | b'E')) {
                self.pos += 1;
                if matches!(self.peek(), Some(b'+' | b'-')) {
                    self.pos += 1;
                }
                let exp_start = self.pos;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
                if self.pos == exp_start {
                    return None;
                }
            }
            let slice = std::str::from_utf8(&self.bytes[start..self.pos]).ok()?;
            let v = slice.parse::<f64>().ok()?;
            v.is_finite().then_some(v)
        }
    }
    let compact: String = raw.chars().filter(|c| !c.is_whitespace()).collect();
    if compact.is_empty() {
        return None;
    }
    let mut parser = Parser {
        bytes: compact.as_bytes(),
        pos: 0,
    };
    let val = parser.parse_expr()?;
    if parser.pos != parser.bytes.len() || !val.is_finite() || val < 0.0 {
        return None;
    }
    Some(if val == 0.0 { 0.0 } else { val })
}

fn expr_claim_name(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(s) => Some(s.clone()),
        Expr::Field { base, field } => {
            let base = expr_claim_name(&base.node)?;
            Some(format!("{base}.{field}"))
        }
        Expr::Call { callee, .. } => expr_claim_name(&callee.node),
        _ => None,
    }
}

fn canonical_notion_key(raw: &str) -> String {
    let trimmed = raw.trim();
    let stripped = trimmed.strip_prefix("std.notions.").unwrap_or(trimmed);
    let base = stripped.split('(').next().unwrap_or(stripped).trim();
    base.replace('-', "_").to_ascii_uppercase()
}

fn levenshtein_distance(a: &str, b: &str) -> usize {
    let a: Vec<char> = a.chars().collect();
    let b: Vec<char> = b.chars().collect();
    let mut prev: Vec<usize> = (0..=b.len()).collect();
    let mut cur = vec![0usize; b.len() + 1];
    for (i, ca) in a.iter().enumerate() {
        cur[0] = i + 1;
        for (j, cb) in b.iter().enumerate() {
            let cost = usize::from(ca != cb);
            cur[j + 1] = (prev[j + 1] + 1)
                .min(cur[j] + 1)
                .min(prev[j] + cost);
        }
        std::mem::swap(&mut prev, &mut cur);
    }
    prev[b.len()]
}

fn suggest_close_names(needle: &str, candidates: &[String]) -> Vec<String> {
    let needle_low = needle.to_ascii_lowercase();
    let max_dist = (needle_low.chars().count() / 3).clamp(2, 4);
    let mut scored: Vec<(usize, String)> = candidates
        .iter()
        .map(|c| {
            (
                levenshtein_distance(&needle_low, &c.to_ascii_lowercase()),
                c.clone(),
            )
        })
        .filter(|(dist, cand)| *dist <= max_dist && !cand.eq_ignore_ascii_case(needle))
        .collect();
    scored.sort_by(|(da, ca), (db, cb)| da.cmp(db).then_with(|| ca.cmp(cb)));
    scored.into_iter().take(3).map(|(_, c)| c).collect()
}

fn collect_games_in_ast(items: &[Spanned<TopDecl>], out: &mut BTreeSet<String>) {
    for item in items {
        match &item.node {
            TopDecl::Game { name, .. } => {
                out.insert(name.clone());
            }
            TopDecl::Assumption { games, .. } => collect_games_in_ast(games, out),
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => collect_games_in_ast(body, out),
            _ => {}
        }
    }
}

fn collect_scheme_names_in_ast_qualified(
    items: &[Spanned<TopDecl>],
    prefix: &[String],
    out: &mut BTreeSet<String>,
) {
    for item in items {
        match &item.node {
            TopDecl::Scheme { name, body, .. } => {
                out.insert(name.clone());
                if !prefix.is_empty() {
                    out.insert(format!("{}.{name}", prefix.join(".")));
                }
                let mut next = prefix.to_vec();
                next.push(name.clone());
                collect_scheme_names_in_ast_qualified(body, &next, out);
            }
            TopDecl::SchemeAlias { name, .. } => {
                out.insert(name.clone());
                if !prefix.is_empty() {
                    out.insert(format!("{}.{name}", prefix.join(".")));
                }
            }
            TopDecl::Module { name, body, .. } => {
                let mut next = prefix.to_vec();
                next.push(name.clone());
                collect_scheme_names_in_ast_qualified(body, &next, out);
            }
            TopDecl::Algebra { body, .. } | TopDecl::Impl { body, .. } => {
                collect_scheme_names_in_ast_qualified(body, prefix, out);
            }
            _ => {}
        }
    }
}

fn collect_scheme_names_in_ast(items: &[Spanned<TopDecl>], out: &mut BTreeSet<String>) {
    collect_scheme_names_in_ast_qualified(items, &[], out);
}

#[derive(Debug, Clone)]
struct NotionClaimLoc {
    theorem_ordinal: usize,
    qualified_theorem_name: String,
    module_path: Option<String>,
    scheme_name: String,
    notion_raw: String,
    scheme_span: Span,
    notion_span: Span,
}

fn collect_notion_claims_in_ast_inner(
    items: &[Spanned<TopDecl>],
    module_stack: &mut Vec<String>,
    next_thm_ordinal: &mut usize,
    out: &mut Vec<NotionClaimLoc>,
) {
    for item in items {
        match &item.node {
            TopDecl::Theorem {
                name, headers, ..
            }
            | TopDecl::Lemma {
                name, headers, ..
            } => {
                let ord = *next_thm_ordinal;
                *next_thm_ordinal += 1;
                if let Some(claim) = &headers.claim
                    && let Expr::Binary {
                        op: BinOp::IsNotion,
                        lhs,
                        rhs,
                    } = &claim.node
                {
                    let scheme_name = expr_claim_name(&lhs.node)
                        .unwrap_or_else(|| "<scheme>".into());
                    let notion_raw = expr_claim_name(&rhs.node)
                        .unwrap_or_else(|| "<notion>".into());
                    let module_path = (!module_stack.is_empty()).then(|| module_stack.join("."));
                    let qualified_theorem_name = match module_path {
                        Some(ref m) => format!("{m}.{name}"),
                        None => name.clone(),
                    };
                    out.push(NotionClaimLoc {
                        theorem_ordinal: ord,
                        qualified_theorem_name,
                        module_path,
                        scheme_name,
                        notion_raw,
                        scheme_span: lhs.span,
                        notion_span: rhs.span,
                    });
                }
            }
            TopDecl::Module { name, body, .. } => {
                module_stack.push(name.clone());
                collect_notion_claims_in_ast_inner(body, module_stack, next_thm_ordinal, out);
                module_stack.pop();
            }
            TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                collect_notion_claims_in_ast_inner(body, module_stack, next_thm_ordinal, out);
            }
            _ => {}
        }
    }
}

fn collect_notion_claims_in_ast(items: &[Spanned<TopDecl>], out: &mut Vec<NotionClaimLoc>) {
    let mut module_stack = Vec::new();
    let mut next_thm_ordinal = 0usize;
    collect_notion_claims_in_ast_inner(items, &mut module_stack, &mut next_thm_ordinal, out);
}

/// Strictly resolve every `claim: S is N` notion and scheme name against
/// `std.notions` / declared games and declared schemes.
pub(crate) fn validate_claim_notion_resolution(ast: &SourceFile, ir: &TypedIr) -> Vec<DiagnosticEnvelope> {
    let mut locs = Vec::new();
    collect_notion_claims_in_ast(&ast.items, &mut locs);
    if locs.is_empty() {
        return Vec::new();
    }
    let mut declared_games = BTreeSet::new();
    collect_games_in_ast(&ast.items, &mut declared_games);
    let mut scheme_names = BTreeSet::new();
    for s in &ir.schemes {
        scheme_names.insert(s.name.clone());
        scheme_names.insert(s.qualified_name.clone());
    }
    collect_scheme_names_in_ast(&ast.items, &mut scheme_names);

    let mut notion_candidates: Vec<String> =
        STD_NOTIONS_V1.iter().map(|n| n.name.to_string()).collect();
    notion_candidates.extend(declared_games.iter().cloned());
    let registered_list = STD_NOTIONS_V1
        .iter()
        .map(|n| n.name)
        .collect::<Vec<_>>()
        .join(", ");

    let mut diags = Vec::new();
    for loc in &locs {
        // DEEP-AUX-04 / AUD-VERD-01: When a claim uses a module-qualified identifier
        // (e.g. `B.Foo` or `SecureMod.Cipher`), require exact module qualification —
        // NEVER fall back to bare leaf matching against another module's `A.Foo`.
        let scheme_ok = if loc.scheme_name.contains('.') {
            scheme_names.contains(&loc.scheme_name)
        } else {
            let local_qual = loc
                .module_path
                .as_ref()
                .map(|m| format!("{m}.{}", loc.scheme_name));
            let scheme_leaf = loc.scheme_name.rsplit('.').next().unwrap_or(&loc.scheme_name);
            local_qual
                .as_deref()
                .is_some_and(|q| scheme_names.contains(q))
                || scheme_names.contains(&loc.scheme_name)
                || scheme_names
                    .iter()
                    .any(|n| n == scheme_leaf || n.rsplit('.').next() == Some(scheme_leaf))
        };
        if !scheme_ok {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_UNBOUND_GAME",
                    OvenVerdict::Underbaked,
                    loc.scheme_span,
                    format!(
                        "claim scheme '{}' in '{}' (`{} is {}`) does not resolve to any declared `scheme` in scope",
                        loc.scheme_name, loc.qualified_theorem_name, loc.scheme_name, loc.notion_raw
                    ),
                )
                .with_cause(BurnCause::CapabilityGap)
                .with_repair(format!(
                    "Declare `scheme {} is <Kind>:` in scope before stating `claim: {} is {}`.",
                    loc.scheme_name, loc.scheme_name, loc.notion_raw
                )),
            );
        }

        let raw = loc.notion_raw.trim();
        let stripped = raw.strip_prefix("std.notions.").unwrap_or(raw);
        let is_std = lookup_std_notion(raw).is_some();
        let is_declared_game = declared_games.iter().any(|g| {
            g == raw
                || g.eq_ignore_ascii_case(raw)
                || g == stripped
                || g.eq_ignore_ascii_case(stripped)
        });
        if !is_std && !is_declared_game {
            let suggestions = suggest_close_names(stripped, &notion_candidates);
            let mut msg = format!(
                "unknown security notion '{}' in claim `{} is {}` (not registered in std.notions and not a declared `game` notion in scope)",
                raw, loc.scheme_name, raw
            );
            if suggestions.is_empty() {
                msg.push_str(&format!("; registered std.notions are: {registered_list}"));
            } else {
                msg.push_str(&format!(
                    "; did you mean {}?",
                    suggestions
                        .iter()
                        .map(|s| format!("`{s}`"))
                        .collect::<Vec<_>>()
                        .join(" or ")
                ));
            }
            let mut diag = DiagnosticEnvelope::error(
                "E_PROVER_UNKNOWN_NOTION",
                OvenVerdict::Underbaked,
                loc.notion_span,
                msg,
            )
            .with_cause(BurnCause::CapabilityGap)
            .with_repair(format!(
                "Use a registered std.notions notion (e.g. IND_CPA, IND_CCA2, EUF_CMA, PRP, SPRP) or declare `game {raw}:` in scope."
            ));
            if let Some(first) = suggestions.first() {
                diag = diag.with_repair(format!("Did you mean `{first}`?"));
            }
            diags.push(diag);
        }
    }
    diags
}

fn collect_proof_item_games_and_refs(
    items: &[Spanned<ProofItem>],
    game_refs: &mut BTreeMap<String, BTreeSet<String>>,
    hop_targets: &mut BTreeSet<String>,
) {
    for item in items {
        match &item.node {
            ProofItem::Game {
                name,
                base,
                patches,
                body,
            } => {
                let entry = game_refs.entry(name.clone()).or_default();
                if let Some(b) = base {
                    collect_expr_idents_bake(&b.node, entry);
                }
                for p in patches {
                    match &p.node {
                        GamePatch::Replace {
                            target,
                            replacement,
                        } => {
                            collect_expr_idents_bake(&target.node, entry);
                            collect_expr_idents_bake(&replacement.node, entry);
                        }
                        GamePatch::OnHandler { args, guard, body, .. } => {
                            for a in args {
                                collect_expr_idents_bake(&a.node, entry);
                            }
                            if let Some(g) = guard {
                                collect_expr_idents_bake(&g.node, entry);
                            }
                            for s in body {
                                collect_stmt_idents_bake(&s.node, entry);
                            }
                        }
                        GamePatch::Stmt(s) => collect_stmt_idents_bake(s, entry),
                    }
                }
                for s in body {
                    collect_stmt_idents_bake(&s.node, entry);
                }
                hop_targets.insert(name.clone());
            }
            ProofItem::HopChain { start, hops } => {
                collect_expr_idents_bake(&start.node, hop_targets);
                for h in hops {
                    collect_expr_idents_bake(&h.target.node, hop_targets);
                }
            }
            ProofItem::Case { body, .. } => {
                collect_proof_item_games_and_refs(body, game_refs, hop_targets);
            }
            _ => {}
        }
    }
}

struct TheoremScopeEntry {
    name: String,
    qualified_name: String,
    module_path: Option<String>,
    claim_games: BTreeSet<String>,
}

struct AstScopeIndex {
    fn_refs: BTreeMap<String, BTreeSet<String>>,
    game_refs: BTreeMap<String, BTreeSet<String>>,
    scheme_refs: BTreeMap<String, BTreeSet<String>>,
    scheme_qualified_by_leaf: BTreeMap<String, Vec<String>>,
    theorem_modules: BTreeMap<String, String>,
    theorem_entries: Vec<TheoremScopeEntry>,
    proto_refs: BTreeMap<String, BTreeSet<String>>,
    zktx_refs: BTreeMap<String, BTreeSet<String>>,
    theorem_claim_games: BTreeMap<String, BTreeSet<String>>,
}

impl AstScopeIndex {
    fn build(items: &[Spanned<TopDecl>]) -> Self {
        let mut idx = Self {
            fn_refs: BTreeMap::new(),
            game_refs: BTreeMap::new(),
            scheme_refs: BTreeMap::new(),
            scheme_qualified_by_leaf: BTreeMap::new(),
            theorem_modules: BTreeMap::new(),
            theorem_entries: Vec::new(),
            proto_refs: BTreeMap::new(),
            zktx_refs: BTreeMap::new(),
            theorem_claim_games: BTreeMap::new(),
        };
        let mut module_stack = Vec::new();
        idx.visit(items, &mut module_stack);
        idx
    }

    fn visit(&mut self, items: &[Spanned<TopDecl>], module_stack: &mut Vec<String>) {
        for item in items {
            match &item.node {
                TopDecl::Module { name, body, .. } => {
                    module_stack.push(name.clone());
                    self.visit(body, module_stack);
                    module_stack.pop();
                }
                TopDecl::Algebra { body, .. } | TopDecl::Impl { body, .. } => {
                    self.visit(body, module_stack);
                }
                TopDecl::Scheme { name, body, .. } => {
                    let mut refs = BTreeSet::new();
                    collect_body_declared_fns_and_refs(body, &mut refs);
                    let qualified = if module_stack.is_empty() {
                        name.clone()
                    } else {
                        format!("{}.{name}", module_stack.join("."))
                    };
                    self.scheme_refs
                        .entry(qualified.clone())
                        .or_default()
                        .extend(refs.clone());
                    let qual_list = self
                        .scheme_qualified_by_leaf
                        .entry(name.clone())
                        .or_default();
                    if !qual_list.contains(&qualified) {
                        qual_list.push(qualified.clone());
                    }
                    if qualified == *name {
                        // Top-level (unqualified) scheme already stored under `name`.
                    } else if qual_list.len() == 1 {
                        self.scheme_refs
                            .entry(name.clone())
                            .or_default()
                            .extend(refs);
                    } else {
                        // Multiple modules define a scheme with the same bare leaf name
                        // (e.g. `LegacyMod.Cipher` and `SecureMod.Cipher`): do not merge
                        // their refs under the ambiguous bare leaf!
                        self.scheme_refs.remove(name);
                    }
                    self.visit(body, module_stack);
                }
                TopDecl::Assumption { games, .. } => self.visit(games, module_stack),
                TopDecl::Fn { name, body, .. } => {
                    let entry = self.fn_refs.entry(name.clone()).or_default();
                    for s in body {
                        collect_stmt_idents_bake(&s.node, entry);
                    }
                }
                TopDecl::Game {
                    name,
                    base,
                    patches,
                    body,
                    ..
                } => {
                    let entry = self.game_refs.entry(name.clone()).or_default();
                    if let Some(b) = base {
                        collect_expr_idents_bake(&b.node, entry);
                    }
                    for p in patches {
                        match &p.node {
                            GamePatch::Replace {
                                target,
                                replacement,
                            } => {
                                collect_expr_idents_bake(&target.node, entry);
                                collect_expr_idents_bake(&replacement.node, entry);
                            }
                            GamePatch::OnHandler {
                                args, guard, body, ..
                            } => {
                                for a in args {
                                    collect_expr_idents_bake(&a.node, entry);
                                }
                                if let Some(g) = guard {
                                    collect_expr_idents_bake(&g.node, entry);
                                }
                                for s in body {
                                    collect_stmt_idents_bake(&s.node, entry);
                                }
                            }
                            GamePatch::Stmt(s) => collect_stmt_idents_bake(s, entry),
                        }
                    }
                    for s in body {
                        collect_stmt_idents_bake(&s.node, entry);
                    }
                }
                TopDecl::Protocol { name, body, .. } => {
                    let mut stmts = Vec::new();
                    collect_proto_stmts_bake(body, &mut stmts);
                    let entry = self.proto_refs.entry(name.clone()).or_default();
                    for s in stmts {
                        collect_stmt_idents_bake(s, entry);
                    }
                }
                TopDecl::ZkTx { name, requires, .. } => {
                    let entry = self.zktx_refs.entry(name.clone()).or_default();
                    for s in requires {
                        collect_stmt_idents_bake(&s.node, entry);
                    }
                }
                TopDecl::Theorem {
                    name,
                    headers,
                    proof,
                    ..
                }
                | TopDecl::Lemma {
                    name,
                    headers,
                    proof,
                    ..
                } => {
                    let module_path = (!module_stack.is_empty()).then(|| module_stack.join("."));
                    let qualified_name = match module_path {
                        Some(ref m) => format!("{m}.{name}"),
                        None => name.clone(),
                    };
                    if let Some(ref m) = module_path {
                        self.theorem_modules
                            .insert(qualified_name.clone(), m.clone());
                    }
                    let mut endpoints = BTreeSet::new();
                    if let Some(claim) = &headers.claim {
                        collect_expr_idents_bake(&claim.node, &mut endpoints);
                    }
                    let mut local_games = BTreeMap::new();
                    collect_proof_item_games_and_refs(proof, &mut local_games, &mut endpoints);
                    for (gname, grefs) in local_games {
                        self.game_refs.entry(gname).or_default().extend(grefs);
                    }
                    self.theorem_claim_games
                        .entry(qualified_name.clone())
                        .or_default()
                        .extend(endpoints.clone());
                    self.theorem_entries.push(TheoremScopeEntry {
                        name: name.clone(),
                        qualified_name,
                        module_path,
                        claim_games: endpoints,
                    });
                }
                _ => {}
            }
        }
    }

    fn transitive_closure(&self, seeds: &BTreeSet<String>) -> BTreeSet<String> {
        let mut visited = seeds.clone();
        let mut frontier: Vec<String> = seeds.iter().cloned().collect();
        while let Some(cur) = frontier.pop() {
            if let Some(nexts) = self.fn_refs.get(&cur) {
                for n in nexts {
                    if visited.insert(n.clone()) {
                        frontier.push(n.clone());
                    }
                }
            }
            if let Some(nexts) = self.game_refs.get(&cur) {
                for n in nexts {
                    if visited.insert(n.clone()) {
                        frontier.push(n.clone());
                    }
                }
            }
        }
        visited
    }
}

fn collect_body_declared_fns_and_refs(body: &[Spanned<TopDecl>], out: &mut BTreeSet<String>) {
    for item in body {
        match &item.node {
            TopDecl::Fn { name, body, .. } => {
                out.insert(name.clone());
                for s in body {
                    collect_stmt_idents_bake(&s.node, out);
                }
            }
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => collect_body_declared_fns_and_refs(body, out),
            _ => {}
        }
    }
}

/// Extract all stated security claims from an `.oven` file (`theorem`/`lemma`
/// claims, `protocol` declarations with explicit security headers, and `zk_tx`
/// soundness contracts). `scheme S is <Kind>` alone does not imply a security claim.
pub(crate) fn extract_security_claims(ast: &SourceFile, ir: &TypedIr) -> ClaimSet {
    let scope_idx = AstScopeIndex::build(&ast.items);
    let mut notion_locs = Vec::new();
    collect_notion_claims_in_ast(&ast.items, &mut notion_locs);
    let mut used_thm_entries = vec![false; scope_idx.theorem_entries.len()];
    let mut set = ClaimSet::default();

    // 1. Explicit `theorem` / `lemma` items (paired ordinally so duplicate theorem names
    // across modules never overwrite each other's module path or claim endpoints).
    for (thm_idx, thm) in ir.theorem_items.iter().enumerate() {
        let matched_ord = scope_idx
            .theorem_entries
            .get(thm_idx)
            .filter(|e| !used_thm_entries[thm_idx] && e.name == thm.name)
            .map(|_| thm_idx)
            .or_else(|| {
                scope_idx
                    .theorem_entries
                    .iter()
                    .enumerate()
                    .position(|(i, e)| !used_thm_entries[i] && e.name == thm.name)
            });
        if let Some(ord) = matched_ord {
            used_thm_entries[ord] = true;
        }
        let scope_entry = matched_ord.and_then(|ord| scope_idx.theorem_entries.get(ord));
        let claim_text = thm
            .claim
            .clone()
            .unwrap_or_else(|| thm.name.clone());
        let threat_text = thm.threat.clone().unwrap_or_default();
        let numeric_bound = thm
            .bound
            .as_deref()
            .and_then(parse_concrete_numeric_bound);
        let notion_loc = matched_ord.and_then(|ord| {
            notion_locs.iter().find(|loc| loc.theorem_ordinal == ord)
        });
        let notion = notion_loc.map(|loc| {
            lookup_std_notion(&loc.notion_raw)
                .map(|spec| spec.name.to_string())
                .unwrap_or_else(|| loc.notion_raw.clone())
        });

        let scoped_targets = if let Some(loc) = notion_loc {
            if loc.scheme_name.contains('.') {
                // DEEP-AUX-04 / AUD-VERD-01: Module-qualified scheme claim (e.g.
                // `SecureMod.Cipher`) MUST scope strictly to that exact qualified scheme
                // and NEVER seed the bare leaf `Cipher`.
                let mut seeds = scope_idx
                    .scheme_refs
                    .get(&loc.scheme_name)
                    .cloned()
                    .unwrap_or_default();
                seeds.insert(loc.scheme_name.clone());
                Some(scope_idx.transitive_closure(&seeds))
            } else {
                let thm_mod = scope_entry
                    .and_then(|e| {
                        scope_idx
                            .theorem_modules
                            .get(&e.qualified_name)
                            .or(e.module_path.as_ref())
                    })
                    .or(loc.module_path.as_ref());
                let resolved_qual = thm_mod
                    .map(|m| format!("{m}.{}", loc.scheme_name))
                    .filter(|q| scope_idx.scheme_refs.contains_key(q));
                let target_key = resolved_qual
                    .as_deref()
                    .unwrap_or(loc.scheme_name.as_str());
                scope_idx.scheme_refs.get(target_key).and_then(|refs| {
                    if refs.is_empty() {
                        None
                    } else {
                        let mut seeds = refs.clone();
                        seeds.insert(target_key.to_string());
                        if resolved_qual.is_none() {
                            seeds.insert(loc.scheme_name.clone());
                        } else if scope_idx
                            .scheme_qualified_by_leaf
                            .get(&loc.scheme_name)
                            .is_some_and(|v| v.len() == 1)
                        {
                            seeds.insert(loc.scheme_name.clone());
                        }
                        Some(scope_idx.transitive_closure(&seeds))
                    }
                })
            }
        } else {
            scope_entry.map(|e| &e.claim_games).and_then(|eps| {
                let mut seeds = BTreeSet::new();
                let mut resolved_any = false;
                for ep in eps {
                    if let Some(grefs) = scope_idx.game_refs.get(ep) {
                        resolved_any = true;
                        seeds.insert(ep.clone());
                        seeds.extend(grefs.iter().cloned());
                    }
                    if let Some(prefs) = scope_idx.proto_refs.get(ep) {
                        resolved_any = true;
                        seeds.insert(ep.clone());
                        seeds.extend(prefs.iter().cloned());
                    }
                }
                if resolved_any {
                    Some(scope_idx.transitive_closure(&seeds))
                } else {
                    None
                }
            })
        };

        set.has_non_scheme_claims = true;
        set.claims.push(ExtractedClaim {
            kind: "theorem",
            name: thm.name.clone(),
            claim_text,
            threat_text,
            numeric_bound,
            notion,
            scoped_targets,
        });
    }

    // 2. `protocol` items with at least one explicit security header.
    // A bare `protocol P:` is an executable message-flow description, not a claim.
    for proto in &ir.proto_items {
        let has_security_header = proto.threat.is_some()
            || proto.realizes.is_some()
            || !proto.assuming.is_empty()
            || !proto.requires.is_empty();
        if !has_security_header {
            continue;
        }
        let mut claim_parts = Vec::new();
        if let Some(r) = &proto.realizes {
            claim_parts.push(format!("realizes {r}"));
        }
        if !proto.assuming.is_empty() {
            claim_parts.push(proto.assuming.join(" "));
        }
        if !proto.requires.is_empty() {
            claim_parts.push(proto.requires.join(" "));
        }
        let claim_text = if claim_parts.is_empty() {
            format!("protocol {}", proto.name)
        } else {
            claim_parts.join(" ")
        };
        let threat_text = proto.threat.clone().unwrap_or_default();
        let scoped_targets = scope_idx.proto_refs.get(&proto.name).map(|refs| {
            let mut seeds = refs.clone();
            seeds.insert(proto.name.clone());
            scope_idx.transitive_closure(&seeds)
        });

        set.has_non_scheme_claims = true;
        set.claims.push(ExtractedClaim {
            kind: "protocol",
            name: proto.name.clone(),
            claim_text,
            threat_text,
            numeric_bound: None,
            notion: None,
            scoped_targets,
        });
    }

    // 3. `zk_tx` items (implicit soundness claim)
    for z in &ir.zktx_items {
        let scoped_targets = scope_idx.zktx_refs.get(&z.name).map(|refs| {
            let mut seeds = refs.clone();
            seeds.insert(z.name.clone());
            scope_idx.transitive_closure(&seeds)
        });
        set.has_non_scheme_claims = true;
        set.claims.push(ExtractedClaim {
            kind: "zk_tx",
            name: z.name.clone(),
            claim_text: format!("zk_tx {} soundness", z.name),
            threat_text: "malicious prover (PPT)".to_string(),
            numeric_bound: None,
            notion: None,
            scoped_targets,
        });
    }

    set
}

fn is_protocol_reduction_or_legacy_witness(w: &AttackWitness) -> bool {
    w.attack_id.starts_with("PROTO-")
        || w.attack_id.starts_with("SYM-")
        || w.attack_id == "NONCE-REUSE"
        || w.attack_id.starts_with("RED-")
        || w.attack_id.starts_with("LEG-")
        || w.attack_id.starts_with("ZK-")
        || w.attack_id.starts_with("ROS-")
        || w.attack_id.starts_with("PLG-")
        || matches!(
            w.attack_class.as_str(),
            "ReductionCounterexample"
                | "SymbolicProtocolAttack"
                | "BrokenPrimitive"
                | "WeakLegacyPrimitive"
                | "Replay"
                | "NonceReuse"
                | "UserPluginFinding"
                | "ZkOverConstrainedUnsat"
                | "ZkUnderConstrained"
                | "ZkCircuitDefect"
        )
}

fn scope_matches_ident(targets: &BTreeSet<String>, ident: &str) -> bool {
    if targets.contains(ident) {
        return true;
    }
    let leaf = ident.rsplit('.').next().unwrap_or(ident);
    // DEEP-AUX-04 / AUD-VERD-01: When either the witness identifier OR the scoped target
    // set carries a module qualifier for `leaf` (e.g. `SecureMod.Cipher` vs
    // `LegacyMod.Cipher`), require exact module qualification and NEVER cross-match by leaf.
    let targets_have_qualified_for_leaf = targets
        .iter()
        .any(|t| t.contains('.') && t.rsplit('.').next() == Some(leaf));
    if ident.contains('.') {
        if targets_have_qualified_for_leaf {
            return false;
        }
        return targets.contains(leaf);
    }
    if targets_have_qualified_for_leaf {
        return false;
    }
    targets.contains(leaf)
}

/// Extract the qualified scheme owner from a scheme-dispatched witness summary
/// (e.g. `Target scheme: `AES_ECB`` or `(scheme `Mod.F3`, kind BlockCipher)`).
fn witness_scheme_owner(w: &AttackWitness) -> Option<String> {
    for marker in ["Target scheme: `", "scheme `"] {
        if let Some(i) = w.summary.find(marker) {
            let rest = &w.summary[i + marker.len()..];
            if let Some(j) = rest.find('`') {
                let name = rest[..j].trim();
                if !name.is_empty() {
                    return Some(name.to_string());
                }
            }
        }
    }
    None
}

fn claim_scopes_witness(claim: &ExtractedClaim, w: &AttackWitness) -> bool {
    let Some(ref targets) = claim.scoped_targets else {
        return true;
    };
    // A scheme-method witness must match the claim through its qualified scheme
    // owner, not merely through a shared bare method name such as `encrypt`
    // (e.g. an AES_ECB.encrypt witness must not leak into a CBC-MAC theorem that
    // happens to call AES128.encrypt).
    if let Some(owner) = witness_scheme_owner(w) {
        if scope_matches_ident(targets, &owner) {
            return true;
        }
        if w.attack_id == "BRK-21-CCA" {
            // Pairwise summary also names the scheme's two methods; still require
            // the scheme owner itself to be in scope above.
            return false;
        }
        return false;
    }
    if scope_matches_ident(targets, &w.target_name) {
        return true;
    }
    // For pairwise witnesses like `BRK-21-CCA`, summary names both enc and dec functions in backticks.
    if w.attack_id == "BRK-21-CCA" {
        let mut rest = w.summary.as_str();
        while let Some(i) = rest.find('`') {
            rest = &rest[i + 1..];
            if let Some(j) = rest.find('`') {
                let ident = &rest[..j];
                if scope_matches_ident(targets, ident) {
                    return true;
                }
                rest = &rest[j + 1..];
            } else {
                break;
            }
        }
    }
    false
}

pub(crate) fn format_unclaimed_witness_warning(
    w: &AttackWitness,
    file_path: &str,
) -> DiagnosticEnvelope {
    let goal_str = w
        .goal
        .map(|g| g.to_string())
        .unwrap_or_else(|| w.attack_class.clone());
    let access_str = w
        .access_model
        .map(|a| a.to_string())
        .unwrap_or_else(|| "Unspecified".to_string());
    let queries_str = w
        .queries
        .map(|q| q.to_string())
        .unwrap_or_else(|| "n/a".to_string());
    let adv_str = w
        .observed_advantage
        .map(|a| format!("{a:.4}"))
        .unwrap_or_else(|| "n/a".to_string());
    let msg = format!(
        "Unclaimed attack witness [{}] on `{}` (goal={goal_str}, access={access_str}, queries={queries_str}, observed_advantage={adv_str}): {}. Run 'oven attack {file_path}' to inspect full cryptanalysis witnesses, or declare a `theorem` security claim (for example `claim: S is IND_CPA`) or a `protocol` with security headers to bake against a notion.",
        w.attack_id, w.target_name, w.summary
    );
    let mut d =
        DiagnosticEnvelope::warning("W_UNCLAIMED_ATTACK_FOUND", w.diagnostic.primary_span, msg);
    d.witness_artifact = Some(w.attack_id.clone());
    d
}

/// Witness codes that refute an explicit scheme security notion `claim: S is N`.
///
/// This is an explicit, documented table so claim-gated `oven bake` never infers a
/// security notion from substrings or an `is <Kind>` declaration:
/// - `BRK-19` / `BRK-20` (key recovery from classical shift/Vigenere): refutes all
///   confidentiality notions, PRP/SPRP/PRF, and MAC/signature unforgeability.
/// - `BRK-21` / `BRK-ECB` (CPA distinguisher / ECB repeated block): refutes PRP and SPRP
///   as well as IND-CPA/IND-CCA confidentiality notions, PRF, and OW-CPA.
/// - `BRK-21-CCA` (3-query Luby-Rackoff chosen-ciphertext distinguisher): refutes
///   strong/CCA notions (SPRP, IND-CCA, IND-CCA2, KEM-IND-CCA) but NOT PRP.
/// Unknown witness codes fall back to the prose threat-model gate in
/// `proofoven_cryptanalysis::witness_refutes_claim`.
const KEY_RECOVERY_REFUTED_NOTIONS: &[&str] = &[
    "IND_EAV",
    "EAV",
    "OT_IND",
    "IND_OT",
    "IND_OT_CPA",
    "IND_CPA",
    "SYM_IND_CPA",
    "IND_CCA",
    "IND_CCA2",
    "OW_CPA",
    "KEM_IND_CPA",
    "KEM_IND_CCA",
    "PRF",
    "PRP",
    "SPRP",
    "EUF_CMA",
    "SUF_CMA",
    "INT_CTXT",
    "INT_PTXT",
    "AEAD",
    "AE",
];

const CPA_DISTINGUISHER_REFUTED_NOTIONS: &[&str] = &[
    "IND_CPA",
    "SYM_IND_CPA",
    "IND_CCA",
    "IND_CCA2",
    "KEM_IND_CPA",
    "KEM_IND_CCA",
    "PRF",
    "PRP",
    "SPRP",
];

const CCA_DISTINGUISHER_REFUTED_NOTIONS: &[&str] = &[
    "SPRP",
    "PRP_CCA",
    "PRP_CCA2",
    "SYM_IND_CCA",
    "IND_CCA",
    "IND_CCA2",
    "KEM_IND_CCA",
];

fn explicit_notion_witness_refutes(
    w: &AttackWitness,
    notion: &str,
    claimed_bound: Option<f64>,
) -> Option<bool> {
    let observed = w.observed_advantage?;
    if !observed.is_finite() || observed <= 0.0 {
        return Some(false);
    }
    if matches!(w.access_model, None | Some(AccessModel::StaticAudit)) {
        return Some(false);
    }
    if let Some(bound) = claimed_bound {
        if !bound.is_finite() || bound < 0.0 || observed <= bound + bound.abs() * 1e-9 {
            return Some(false);
        }
    }
    let key = canonical_notion_key(notion);
    let refuted = match w.attack_id.as_str() {
        "BRK-19" | "BRK-20" | "BRK-22" | "BRK-23" | "BRK-24" => KEY_RECOVERY_REFUTED_NOTIONS,
        "BRK-21" | "BRK-ECB" | "BRK-25" => CPA_DISTINGUISHER_REFUTED_NOTIONS,
        "BRK-21-CCA" => CCA_DISTINGUISHER_REFUTED_NOTIONS,
        _ => return None,
    };
    Some(refuted.iter().any(|n| *n == key))
}

fn claim_is_refuted_by_witness(claim: &ExtractedClaim, w: &AttackWitness) -> bool {
    if let Some(ref notion) = claim.notion
        && let Some(refuted) = explicit_notion_witness_refutes(w, notion, claim.numeric_bound)
    {
        if !refuted {
            return false;
        }
        // Explicit scheme claims still pass through the structured threat/access gate
        // (e.g. a CCA witness must not refute an IND-CCA claim under a passive threat).
        return witness_refutes_claim(w, &claim.claim_text, &claim.threat_text, claim.numeric_bound);
    }
    witness_refutes_claim(w, &claim.claim_text, &claim.threat_text, claim.numeric_bound)
}

/// Filter Stage 2 `analysis.witnesses` against the file's declared security claims.
///
/// - Protocol / reduction / legacy / ZK / ROS witnesses always apply when claims exist.
/// - Cipher execution witnesses (`BRK-19`, `BRK-20`, `BRK-21`, `BRK-21-CCA`, `BRK-ECB`, etc.)
///   burn ONLY if they lie within a claim's scope AND cryptographically refute that claim
///   under `witness_refutes_claim`.
/// - Witnesses outside the stated threat model (e.g., 3-round Feistel CCA distinguisher when
///   the theorem only claims CPA-PRP) are demoted to informational warning
///   `W_ATTACK_OUTSIDE_THREAT_MODEL`; witnesses on functions unrelated to any declared claim
///   are demoted to `W_UNCLAIMED_ATTACK_FOUND`.
pub(crate) fn gate_analysis_against_claims(
    claims: &ClaimSet,
    file_path: &str,
    analysis: &mut AnalysisReport,
) {
    let original_witnesses = std::mem::take(&mut analysis.witnesses);
    let mut kept_witnesses = Vec::new();
    let mut dropped_witnesses = Vec::new();
    let mut extra_warnings = Vec::new();

    for mut w in original_witnesses {
        if is_protocol_reduction_or_legacy_witness(&w) {
            kept_witnesses.push(w);
            continue;
        }

        let in_scope_claims: Vec<&ExtractedClaim> = claims
            .claims
            .iter()
            .filter(|c| claim_scopes_witness(c, &w))
            .collect();

        if in_scope_claims.is_empty() {
            extra_warnings.push(format_unclaimed_witness_warning(&w, file_path));
            dropped_witnesses.push(w);
            continue;
        }

        if let Some(matched) = in_scope_claims
            .iter()
            .find(|c| claim_is_refuted_by_witness(c, &w))
        {
            w.claimed_bound = matched.numeric_bound;
            kept_witnesses.push(w);
        } else {
            let goal_str = w
                .goal
                .map(|g| g.to_string())
                .unwrap_or_else(|| w.attack_class.clone());
            let access_str = w
                .access_model
                .map(|a| a.to_string())
                .unwrap_or_else(|| "Unspecified".to_string());
            let queries_str = w
                .queries
                .map(|q| q.to_string())
                .unwrap_or_else(|| "n/a".to_string());
            let claim_names: Vec<String> = in_scope_claims
                .iter()
                .map(|c| {
                    if c.threat_text.is_empty() {
                        format!("{} `{}`", c.kind, c.name)
                    } else {
                        format!("{} `{}` (threat: {})", c.kind, c.name, c.threat_text)
                    }
                })
                .collect();
            let msg = format!(
                "Attack witness [{}] on `{}` (goal={goal_str}, access={access_str}, queries={queries_str}) lies outside the stated threat model of [{}] and does not refute the declared claim(s): {}",
                w.attack_id,
                w.target_name,
                claim_names.join("; "),
                w.summary
            );
            let mut d = DiagnosticEnvelope::warning(
                "W_ATTACK_OUTSIDE_THREAT_MODEL",
                w.diagnostic.primary_span,
                msg,
            );
            d.witness_artifact = Some(w.attack_id.clone());
            extra_warnings.push(d);
            dropped_witnesses.push(w);
        }
    }

    strip_witness_error_diags(&mut analysis.diagnostics, &dropped_witnesses);
    analysis.diagnostics.extend(extra_warnings);
    analysis.witnesses = kept_witnesses;

    // Recompute analysis.verdict strictly from remaining burning witnesses & error diagnostics.
    let mut recomputed = if analysis.verdict == OvenVerdict::ParBaked {
        OvenVerdict::ParBaked
    } else {
        OvenVerdict::Baked
    };
    for w in &analysis.witnesses {
        recomputed = combine_verdict(recomputed, w.diagnostic.verdict_impact);
    }
    recomputed = fold_error_verdict(recomputed, &analysis.diagnostics);
    analysis.verdict = recomputed;
    let has_inconc = analysis
        .diagnostics
        .iter()
        .any(|d| d.code == "W_ATTACK_INCONCLUSIVE");
    let has_findings = !analysis.witnesses.is_empty()
        || analysis
            .diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error);
    reconcile_horizon_label(
        &mut analysis.horizon,
        analysis.verdict,
        has_inconc,
        has_findings,
    );
}

fn hop_status_label(status: HopStatus) -> &'static str {
    match status {
        HopStatus::Verified => "✓ verified",
        HopStatus::Admitted => "◐ admitted",
        HopStatus::Failed => "✗ failed",
        HopStatus::Inconclusive => "? inconclusive",
    }
}

#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct Stage4CertOptions<'a> {
    pub export_lean: Option<&'a Path>,
    pub emit_cert: Option<&'a Path>,
    pub lean_root_override: Option<&'a Path>,
    pub certify_rust: bool,
    pub certify_lean: bool,
    pub certify_both: bool,
    pub strict: bool,
    pub no_lean: bool,
    pub no_certify: bool,
    pub cert_v2: bool,
}

pub(crate) struct V3TheoremOutcome {
    pub theorem_index: usize,
    pub theorem_name: String,
    pub outcome: V3AnySynthesisOutcome,
}

pub(crate) struct Stage4CertOutcome {
    pub emitted_lean_path: Option<String>,
    pub emitted_cert_path: Option<String>,
    pub lean_cert: Option<LeanCertResult>,
    pub rust_cert_results: Vec<CertCheckResult>,
    pub differential_reports: Vec<DifferentialCertReport>,
    pub rust_certified: bool,
    pub v3_semantic_certified: bool,
    pub v3_outcomes: Vec<V3TheoremOutcome>,
    pub v3_lean_results: Vec<LeanV3CertResult>,
    pub v3_failed_indices: BTreeSet<usize>,
    pub certificates_verified: usize,
    pub certificates_failed: usize,
    pub cert_backend: &'static str,
    pub cert_schema_version: u32,
    pub cert_blake3: Option<String>,
    pub lean_stage_note: String,
    pub diagnostics: Vec<DiagnosticEnvelope>,
    pub verdict_impact: Option<OvenVerdict>,
}

fn format_v3_adversary_name(raw: &str) -> String {
    match raw {
        "mask_drop_distinguisher" => "MaskDropDistinguisher".to_string(),
        "ciphertext_match_distinguisher" => "CiphertextMatchDistinguisher".to_string(),
        "key_recovery_distinguisher" => "KeyRecoveryDistinguisher".to_string(),
        other => other.to_string(),
    }
}

fn format_v3_concrete_bits(est: Option<&proofoven_prover::ComplexityEstimate>, quantum: bool) -> String {
    let mode = if quantum { "quantum" } else { "classical" };
    match est {
        None => format!("unspecified ({mode})"),
        Some(e) if e.overall_provable_bits.is_infinite() => "∞ (IT)".to_string(),
        Some(e) => {
            let rounded = e.overall_provable_bits.round();
            if (e.overall_provable_bits - rounded).abs() < 1e-6 {
                format!("{} bits {mode}", rounded as i64)
            } else {
                format!("{:.1} bits {mode}", e.overall_provable_bits)
            }
        }
    }
}

fn compute_aggregate_cert_v3_blake3(certs: &[V3AnyCert]) -> Option<String> {
    match certs.len() {
        0 => None,
        1 => Some(certs[0].core_blake3().to_string()),
        _ => {
            let joined = certs
                .iter()
                .map(|c| c.core_blake3())
                .collect::<Vec<_>>()
                .join(",");
            Some(blake3::hash(joined.as_bytes()).to_hex().to_string())
        }
    }
}

fn emit_lean_v3_any_module(cert: &V3AnyCert) -> String {
    match cert {
        V3AnyCert::IndCpaDdh(c) => emit_lean_v3_check_module(c),
        V3AnyCert::EufCmaMac(c) => emit_lean_v3_mac_module(c),
        V3AnyCert::Simulation(c) => emit_lean_v3_sim_module(c),
        V3AnyCert::HybridKemDem(c) => emit_lean_v3_hybrid_module(c),
    }
}

fn v3_cert_assumptions(cert: &V3AnyCert) -> Vec<String> {
    match cert {
        V3AnyCert::IndCpaDdh(c) => vec![c.assumption_name.clone()],
        V3AnyCert::EufCmaMac(c) => vec![c.assumption_name.clone()],
        V3AnyCert::Simulation(_) => Vec::new(),
        V3AnyCert::HybridKemDem(c) => c.assumptions.clone(),
    }
}

fn v3_cert_theorem_name(cert: &V3AnyCert) -> &str {
    match cert {
        V3AnyCert::IndCpaDdh(c) => &c.theorem_name,
        V3AnyCert::EufCmaMac(c) => &c.theorem_name,
        V3AnyCert::Simulation(c) => &c.theorem_name,
        V3AnyCert::HybridKemDem(c) => &c.theorem_name,
    }
}

/// Combine multiple Lean 4 module sources into one cohesive file by hoisting
/// deduplicated `import ...` lines to the top while preserving every theorem.
fn combine_lean_modules(sources: &[String]) -> String {
    if sources.len() <= 1 {
        return sources.first().cloned().unwrap_or_default();
    }
    let mut imports: Vec<String> = Vec::new();
    let mut seen_imports: BTreeSet<String> = BTreeSet::new();
    let mut bodies: Vec<String> = Vec::with_capacity(sources.len());
    for src in sources {
        let mut body_lines = Vec::new();
        for line in src.lines() {
            let trimmed = line.trim();
            if trimmed.starts_with("import ") {
                if seen_imports.insert(trimmed.to_string()) {
                    imports.push(trimmed.to_string());
                }
            } else {
                body_lines.push(line);
            }
        }
        bodies.push(body_lines.join("\n"));
    }
    let mut out = String::new();
    for imp in &imports {
        out.push_str(imp);
        out.push('\n');
    }
    if !imports.is_empty() {
        out.push('\n');
    }
    out.push_str(&bodies.join("\n\n"));
    out.push('\n');
    out
}

/// S17-A-01: Never claim `Lean 4 kernel` in `Trusted base:` unless live Lean 4
/// was actually invoked and verified cleanly in this run.
fn honest_v3_trusted_base(raw: &[String], live_lean_verified: bool) -> Vec<String> {
    if live_lean_verified {
        return raw.to_vec();
    }
    const RUST_ONLY_LABEL: &str = "proofoven-certcheck (Rust mirror; Lean 4 kernel not invoked — pass --certify-lean or --certify-both for Lean 4 certification)";
    let mut out: Vec<String> = Vec::new();
    let mut inserted_rust_note = false;
    for entry in raw {
        let low = entry.to_ascii_lowercase();
        if low.contains("lean 4") || low.contains("proofoven.kernel") {
            if !inserted_rust_note {
                out.push(RUST_ONLY_LABEL.to_string());
                inserted_rust_note = true;
            }
        } else {
            out.push(entry.clone());
        }
    }
    if !inserted_rust_note {
        out.insert(0, RUST_ONLY_LABEL.to_string());
    }
    out
}

fn certify_prover_report_v3(
    ir: &TypedIr,
    prover_report: &proofoven_prover::ProverReport,
    eff_level: Level,
    stem: &str,
    opts: &Stage4CertOptions<'_>,
) -> Result<Stage4CertOutcome, (String, String)> {
    let mut emitted_lean_path: Option<String> = None;
    let mut emitted_cert_path: Option<String> = None;
    let mut lean_cert: Option<LeanCertResult> = None;
    let mut v3_outcomes: Vec<V3TheoremOutcome> = Vec::new();
    let mut v3_lean_results: Vec<LeanV3CertResult> = Vec::new();
    let mut v3_failed_indices: BTreeSet<usize> = BTreeSet::new();
    let mut v3_certs: Vec<V3AnyCert> = Vec::new();
    let mut rust_cert_results: Vec<CertCheckResult> = Vec::new();
    let mut mixed_v1_lean_sources: Vec<String> = Vec::new();
    let mut mixed_v1_certs: Vec<ProofCertificateV1> = Vec::new();
    let mut certificates_verified = 0usize;
    let mut certificates_failed = 0usize;
    let mut diagnostics: Vec<DiagnosticEnvelope> = Vec::new();
    let mut verdict_impact: Option<OvenVerdict> = None;

    let certify_both = opts.certify_both || (opts.certify_rust && opts.certify_lean);
    let want_lean = !opts.no_lean && (opts.certify_lean || certify_both || opts.strict);
    let skip_stage4 = opts.no_certify;

    let mut all_theorems_v3_certified = !prover_report.theorems.is_empty();
    let mut total_lean_ms = 0u128;
    let mut lean_axioms: BTreeSet<String> = BTreeSet::new();

    if eff_level == Level::L3 && prover_report.verdict == OvenVerdict::Baked && !skip_stage4 {
        let resolved_lean_root: Option<PathBuf> = if let Some(explicit) = opts.lean_root_override {
            Some(explicit.to_path_buf())
        } else {
            find_lean_root(None)
        };

        for (thm_idx, thm) in prover_report.theorems.iter().enumerate() {
            if !theorem_targets_v3(thm) {
                all_theorems_v3_certified = false;
                // W1-P2-28: Never swallow non-V3 theorems in a mixed L3 file; certify them
                // through V1 and fail closed if synthesis or checking fails.
                let single_report = ProverReport {
                    verdict: prover_report.verdict,
                    theorems: vec![thm.clone()],
                    diagnostics: Vec::new(),
                };
                let (v1_certs, v1_errs) = emit_certcheck_v1_with_errors(ir, &single_report, true);
                let mut non_v3_ok = v1_errs.is_empty() && !v1_certs.is_empty();
                let mut non_v3_rejected_code: Option<String> = None;
                let mut non_v3_rejected_burnt = false;
                let mut non_v3_err = v1_errs
                    .first()
                    .map(|(_, e)| e.clone())
                    .unwrap_or_else(|| "no certificate could be synthesized".to_string());
                if non_v3_ok {
                    match VerifiedSourceBinding::attest_verified_source(&ir.blake3_digest) {
                        Ok(source_binding) => {
                            let limits = CheckLimits::default();
                            for cert in &v1_certs {
                                let res = check_certificate_with_source_binding(
                                    cert,
                                    &limits,
                                    &source_binding,
                                );
                                let accepted = res.accepted;
                                let rej_code = res.diagnostic_code.clone();
                                let rej_reason = res.reject_reason.as_ref().map(|r| r.to_string());
                                rust_cert_results.push(res);
                                if !accepted {
                                    non_v3_ok = false;
                                    non_v3_rejected_burnt = true;
                                    non_v3_rejected_code = rej_code;
                                    non_v3_err = rej_reason
                                        .unwrap_or_else(|| "V1 certificate rejected".to_string());
                                    break;
                                }
                                if want_lean {
                                    if let Some(ref root) = resolved_lean_root {
                                        match verify_with_certcheck_and_lean_bound(
                                            cert,
                                            root,
                                            Some(&source_binding),
                                        ) {
                                            Ok(diff) if diff.agreed && diff.rust_ok => {
                                                total_lean_ms = total_lean_ms
                                                    .saturating_add(diff.lean_elapsed_ms as u128);
                                            }
                                            Ok(diff) => {
                                                non_v3_ok = false;
                                                non_v3_rejected_burnt = true;
                                                non_v3_rejected_code = Some(if !diff.agreed {
                                                    E_CERTCHECK_LEAN_DIVERGENCE.to_string()
                                                } else {
                                                    "E_CERT_REJECTED".to_string()
                                                });
                                                non_v3_err = format!(
                                                    "live Lean 4 rejected non-V3 certificate `{}` (rust_ok={}, lean_ok={}): {}",
                                                    cert.theorem_name,
                                                    diff.rust_ok,
                                                    diff.lean_ok,
                                                    diff.lean_stderr.trim()
                                                );
                                                break;
                                            }
                                            Err(err) => {
                                                non_v3_ok = false;
                                                non_v3_err = format!("Lean 4 bridge error: {err}");
                                                break;
                                            }
                                        }
                                    } else {
                                        non_v3_ok = false;
                                        non_v3_err =
                                            "Lean 4 workspace (`lean/`) not found for non-V3 theorem"
                                                .to_string();
                                        break;
                                    }
                                }
                            }
                        }
                        Err(err) => {
                            non_v3_ok = false;
                            non_v3_rejected_burnt = true;
                            non_v3_rejected_code = Some(E_CERT_SOURCE_MISMATCH.to_string());
                            non_v3_err = err;
                        }
                    }
                }
                if opts.export_lean.is_some() {
                    mixed_v1_lean_sources.push(emit_lean_certificate(ir, &single_report));
                }
                if non_v3_ok {
                    certificates_verified += 1;
                    mixed_v1_certs.extend(v1_certs.iter().cloned());
                } else {
                    certificates_failed += 1;
                    v3_failed_indices.insert(thm_idx);
                    let fail_code = non_v3_rejected_code
                        .as_deref()
                        .unwrap_or("E_CERT_REJECTED");
                    let fail_verdict = if non_v3_rejected_burnt {
                        OvenVerdict::Burnt
                    } else {
                        OvenVerdict::Underbaked
                    };
                    diagnostics.push(DiagnosticEnvelope::error(
                        fail_code,
                        fail_verdict,
                        Span::default(),
                        format!(
                            "Stage 4 certification failed for non-V3 theorem `{}`: {non_v3_err}",
                            thm.theorem_name
                        ),
                    ));
                    verdict_impact = Some(verdict_impact.map_or(fail_verdict, |v| {
                        combine_verdict(v, fail_verdict)
                    }));
                }
                continue;
            }
            let outcome = synthesize_any_v3_for_theorem(ir, thm);
            let rust_ok = outcome.rust_accepted && outcome.certificate.is_some();

            if !rust_ok {
                all_theorems_v3_certified = false;
                certificates_failed += 1;
                v3_failed_indices.insert(thm_idx);

                let reason = outcome
                    .failure_reason
                    .as_deref()
                    .unwrap_or("CoreV3 synthesis/verification failed");
                let mut msg = format!(
                    "V3 semantic certification failed for theorem `{}`: {reason}",
                    thm.theorem_name
                );
                if let Some(ref s1) = outcome.slice1_outcome {
                    if let Some(ref curve) = s1.advantage_curve
                        && curve.non_shrinking_attack
                        && !curve.points.is_empty()
                    {
                        let adv_label = format_v3_adversary_name(&curve.adversary);
                        let qs = curve
                            .points
                            .iter()
                            .map(|p| p.q.to_string())
                            .collect::<Vec<_>>()
                            .join(", ");
                        let advs = curve
                            .points
                            .iter()
                            .map(|p| format!("{:.3}", p.advantage))
                            .collect::<Vec<_>>()
                            .join(", ");
                        msg.push_str(&format!(
                            "; small-instance counterexample: distinguisher '{adv_label}' advantage across q=[{qs}]: {advs}"
                        ));
                    }
                } else if let Some(ref cex) = outcome.counterexample_summary {
                    let reason_lower = reason.to_ascii_lowercase();
                    let is_lowering_failure = reason_lower.contains("lowering failed")
                        || reason_lower.contains("type/scope check")
                        || reason_lower.contains("wrongop");
                    if !is_lowering_failure {
                        msg.push_str(&format!("; counterexample: {cex}"));
                    }
                }
                diagnostics.push(DiagnosticEnvelope::error(
                    "E_PROVER_REDUCTION_ENDPOINT_MISMATCH",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    msg,
                ));
                verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                    combine_verdict(v, OvenVerdict::Underbaked)
                }));
                v3_outcomes.push(V3TheoremOutcome {
                    theorem_index: thm_idx,
                    theorem_name: thm.theorem_name.clone(),
                    outcome,
                });
                continue;
            }

            let cert = outcome.certificate.as_ref().expect("checked rust_ok").clone();
            if want_lean {
                let lean_res = certify_any_v3_with_lean(&cert, resolved_lean_root.as_deref());
                total_lean_ms = total_lean_ms.saturating_add(lean_res.elapsed_ms);
                for ax in &lean_res.axioms {
                    lean_axioms.insert(ax.clone());
                }
                let lean_ok = lean_res.accepted && lean_res.forbidden_axioms.is_empty();
                if lean_ok {
                    certificates_verified += 1;
                    lean_cert = Some(LeanCertResult {
                        module_name: format!("ProofOven.Cert.V3.{}", thm.theorem_name),
                        lean_source: lean_res.lean_source.clone(),
                        verified: true,
                        axioms_used: lean_res.axioms.clone(),
                        axiom_audit_clean: true,
                        elapsed_ms: lean_res.elapsed_ms as u64,
                        stderr: lean_res.stderr.clone(),
                    });
                    v3_certs.push(cert);
                } else {
                    all_theorems_v3_certified = false;
                    certificates_failed += 1;
                    v3_failed_indices.insert(thm_idx);
                    let code = if !lean_res.forbidden_axioms.is_empty() {
                        "E_LEAN_AXIOM_AUDIT_FAIL"
                    } else if lean_res
                        .error
                        .as_deref()
                        .is_some_and(|e| {
                            e.contains("E_LEAN_ROOT_INVALID")
                                || e.to_ascii_lowercase().contains("lean_root")
                        })
                    {
                        "E_LEAN_ROOT_INVALID"
                    } else if lean_res.error.as_deref().is_some_and(|e| {
                        e.contains("E_LEAN_SPAWN_FAILED")
                            || e.contains("E_LEAN_TOOLCHAIN_MISSING")
                            || e.to_ascii_lowercase().contains("lake")
                    }) {
                        "E_LEAN_BRIDGE_ERROR"
                    } else {
                        "E_LEAN_KERNEL_REJECT"
                    };
                    let detail = lean_res
                        .error
                        .as_deref()
                        .unwrap_or("Lean 4 ProofOven.Kernel.CoreV3 rejected certificate");
                    diagnostics.push(DiagnosticEnvelope::error(
                        code,
                        OvenVerdict::Underbaked,
                        Span::default(),
                        format!(
                            "Live Lean 4 V3 certification failed for theorem `{}`: {detail}",
                            thm.theorem_name
                        ),
                    ));
                    verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                        combine_verdict(v, OvenVerdict::Underbaked)
                    }));
                    lean_cert = Some(LeanCertResult {
                        module_name: format!("ProofOven.Cert.V3.{}", thm.theorem_name),
                        lean_source: lean_res.lean_source.clone(),
                        verified: false,
                        axioms_used: lean_res.axioms.clone(),
                        axiom_audit_clean: lean_res.forbidden_axioms.is_empty(),
                        elapsed_ms: lean_res.elapsed_ms as u64,
                        stderr: lean_res.stderr.clone(),
                    });
                }
                v3_lean_results.push(lean_res);
            } else {
                certificates_verified += 1;
                v3_certs.push(cert);
            }
            v3_outcomes.push(V3TheoremOutcome {
                theorem_index: thm_idx,
                theorem_name: thm.theorem_name.clone(),
                outcome,
            });
        }
    } else {
        all_theorems_v3_certified = false;
    }

    let v3_semantic_certified = all_theorems_v3_certified
        && certificates_failed == 0
        && !prover_report.theorems.is_empty()
        && certificates_verified == prover_report.theorems.len();

    if let Some(cert_out) = opts.emit_cert
        && (!v3_certs.is_empty() || !mixed_v1_certs.is_empty())
    {
        if let Some(parent) = cert_out.parent()
            && !parent.as_os_str().is_empty()
            && let Err(e) = fs::create_dir_all(parent)
        {
            return Err((
                parent.display().to_string(),
                format!("failed to create --emit-cert directory: {e}"),
            ));
        }
        let json_payload = if !v3_certs.is_empty() && mixed_v1_certs.is_empty() {
            if v3_certs.len() == 1 {
                v3_certs[0].to_json_pretty()
            } else {
                serde_json::to_string_pretty(&v3_certs)
                    .map_err(|e| format!("failed to serialize ProofCertificateV3: {e}"))
            }
        } else if v3_certs.is_empty() {
            if mixed_v1_certs.len() == 1 {
                serde_json::to_string_pretty(&mixed_v1_certs[0])
                    .map_err(|e| format!("failed to serialize ProofCertificateV1: {e}"))
            } else {
                serde_json::to_string_pretty(&mixed_v1_certs)
                    .map_err(|e| format!("failed to serialize ProofCertificateV1: {e}"))
            }
        } else {
            // Preserve both V3 and V1 certificates in a single JSON bundle array.
            let mut bundle: Vec<serde_json::Value> =
                Vec::with_capacity(v3_certs.len() + mixed_v1_certs.len());
            for c in &v3_certs {
                bundle.push(serde_json::to_value(c).map_err(|e| {
                    (
                        "emit-cert".to_string(),
                        format!("failed to serialize ProofCertificateV3: {e}"),
                    )
                })?);
            }
            for c in &mixed_v1_certs {
                bundle.push(serde_json::to_value(c).map_err(|e| {
                    (
                        "emit-cert".to_string(),
                        format!("failed to serialize ProofCertificateV1: {e}"),
                    )
                })?);
            }
            serde_json::to_string_pretty(&bundle)
                .map_err(|e| format!("failed to serialize mixed V3+V1 certificate bundle: {e}"))
        };
        match json_payload {
            Ok(s) => {
                if let Err(e) = fs::write(cert_out, s) {
                    return Err((cert_out.display().to_string(), e.to_string()));
                }
                emitted_cert_path = Some(cert_out.display().to_string());
            }
            Err(e) => {
                return Err(("emit-cert".to_string(), e));
            }
        }
    }

    if let Some(dir) = opts.export_lean
        && (!v3_certs.is_empty() || !mixed_v1_lean_sources.is_empty())
    {
        if let Err(e) = fs::create_dir_all(dir) {
            return Err((
                dir.display().to_string(),
                format!("failed to create --export-lean directory: {e}"),
            ));
        }
        // R3-BRG-08 / AUD-CLI-1: Export ALL theorems in multi-theorem V3/mixed files
        // rather than only `v3_certs.first()`.
        let mut all_sources: Vec<String> = Vec::new();
        for cert in &v3_certs {
            let src = emit_lean_v3_any_module(cert);
            if v3_certs.len() + mixed_v1_lean_sources.len() > 1 {
                let thm_seg = proofoven_lean_bridge::emit::sanitize_module_name(
                    v3_cert_theorem_name(cert),
                );
                let per_thm_file = dir.join(format!("{stem}_{thm_seg}.v3.lean"));
                if let Err(e) = fs::write(&per_thm_file, &src) {
                    return Err((per_thm_file.display().to_string(), e.to_string()));
                }
            }
            all_sources.push(src);
        }
        all_sources.extend(mixed_v1_lean_sources.iter().cloned());
        let out_file = dir.join(format!("{stem}.v3.lean"));
        let lean_src = combine_lean_modules(&all_sources);
        if let Err(e) = fs::write(&out_file, lean_src) {
            return Err((out_file.display().to_string(), e.to_string()));
        }
        emitted_lean_path = Some(out_file.display().to_string());
    }

    let mut lean_stage_note = if skip_stage4 {
        "Skipped Stage 4 certification (--no-certify); result is uncertified".to_string()
    } else if eff_level != Level::L3 {
        format!(
            "ProofCertificateV3 requires L3 (current level {})",
            level_name(eff_level)
        )
    } else if prover_report.verdict != OvenVerdict::Baked {
        "Skipped ProofCertificateV3 check (Stage 3 did not reach BAKED)".to_string()
    } else if v3_semantic_certified {
        if want_lean {
            let ax_list: Vec<String> = lean_axioms.into_iter().collect();
            format!(
                "ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified {} cert(s) ({total_lean_ms} ms, axioms: [{}])",
                certificates_verified,
                ax_list.join(", ")
            )
        } else {
            format!(
                "ProofCertificateV3 (schema_version = 3, CoreV3 semantic kernel) Rust-Checked (proofoven-certcheck) — verified {} cert(s)",
                certificates_verified
            )
        }
    } else if certificates_failed > 0 {
        format!(
            "ProofCertificateV3 (CoreV3 semantic kernel) REJECTED {} theorem(s)",
            certificates_failed
        )
    } else {
        "Not all theorems in file have V3 semantic certificates (Spec 15 F1)".to_string()
    };

    if let Some(ref p) = emitted_lean_path {
        lean_stage_note.push_str(&format!(" → {p}"));
    }
    if let Some(ref p) = emitted_cert_path {
        lean_stage_note.push_str(&format!(" [cert-v3: {p}]"));
    }

    let cert_backend: &'static str = if v3_semantic_certified {
        if want_lean {
            if opts.certify_lean && !certify_both && !opts.strict {
                "Lean-Certified (Lean 4)"
            } else {
                "Dual-Certified (Rust + Lean 4)"
            }
        } else {
            "Rust-Checked (proofoven-certcheck)"
        }
    } else {
        "Uncertified"
    };

    let cert_blake3 = compute_aggregate_cert_v3_blake3(&v3_certs);

    Ok(Stage4CertOutcome {
        emitted_lean_path,
        emitted_cert_path,
        lean_cert,
        rust_cert_results,
        differential_reports: Vec::new(),
        rust_certified: v3_semantic_certified,
        v3_semantic_certified,
        v3_outcomes,
        v3_lean_results,
        v3_failed_indices,
        certificates_verified,
        certificates_failed,
        cert_backend,
        cert_schema_version: 3,
        cert_blake3,
        lean_stage_note,
        diagnostics,
        verdict_impact,
    })
}

fn compute_aggregate_cert_blake3(certs: &[ProofCertificateV1]) -> Option<String> {
    match certs.len() {
        0 => None,
        1 => Some(compute_cert_blake3(&certs[0])),
        _ => {
            let joined = certs
                .iter()
                .map(compute_cert_blake3)
                .collect::<Vec<_>>()
                .join(",");
            Some(blake3::hash(joined.as_bytes()).to_hex().to_string())
        }
    }
}

fn compute_aggregate_cert_v2_blake3(certs: &[ProofCertificateV2]) -> Option<String> {
    match certs.len() {
        0 => None,
        1 => Some(compute_cert_v2_blake3(&certs[0])),
        _ => {
            let joined = certs
                .iter()
                .map(compute_cert_v2_blake3)
                .collect::<Vec<_>>()
                .join(",");
            Some(blake3::hash(joined.as_bytes()).to_hex().to_string())
        }
    }
}

fn cert_covers_theorem(cert_name: &str, thm_name: &str) -> bool {
    cert_name == thm_name
        || cert_name
            .strip_prefix(thm_name)
            .is_some_and(|rest| rest.starts_with("__"))
}

fn certify_prover_report_v2(
    ir: &TypedIr,
    prover_report: &proofoven_prover::ProverReport,
    eff_level: Level,
    stem: &str,
    opts: &Stage4CertOptions<'_>,
) -> Result<Stage4CertOutcome, (String, String)> {
    let lean_root = find_lean_root(opts.lean_root_override);
    let mut emitted_lean_path: Option<String> = None;
    let mut emitted_cert_path: Option<String> = None;
    let mut lean_cert: Option<LeanCertResult> = None;
    let mut rust_cert_results: Vec<CertCheckResult> = Vec::new();
    let mut differential_reports: Vec<DifferentialCertReport> = Vec::new();
    let mut rust_certified = false;
    let mut certificates_verified = 0usize;
    let mut certificates_failed = 0usize;
    let mut diagnostics: Vec<DiagnosticEnvelope> = Vec::new();
    let mut verdict_impact: Option<OvenVerdict> = None;
    let mut lean_stage_note: String;

    let certify_both = opts.certify_both || (opts.certify_rust && opts.certify_lean);
    let certify_lean_only = opts.certify_lean && !certify_both;
    // `--no-lean` skips ONLY live Lean; pure-Rust proofoven-certcheck still runs unless `--no-certify`.
    let certify_rust_only = !opts.no_certify && !certify_both && !certify_lean_only;

    let (canonical_certs, synthesis_errors): (Vec<ProofCertificateV2>, Vec<(String, String)>) =
        if !opts.no_certify
            && (opts.emit_cert.is_some()
                || opts.export_lean.is_some()
                || certify_rust_only
                || certify_both
                || certify_lean_only)
        {
            emit_certcheck_v2_with_errors(ir, prover_report, eff_level == Level::L3)
        } else {
            (Vec::new(), Vec::new())
        };

    if !opts.no_certify
        && let Some(cert_out) = opts.emit_cert
        && !canonical_certs.is_empty()
    {
        if let Some(parent) = cert_out.parent()
            && !parent.as_os_str().is_empty()
            && let Err(e) = fs::create_dir_all(parent)
        {
            return Err((
                parent.display().to_string(),
                format!("failed to create --emit-cert directory: {e}"),
            ));
        }
        let json_payload = if canonical_certs.len() == 1 {
            serde_json::to_string_pretty(&canonical_certs[0])
        } else {
            serde_json::to_string_pretty(&canonical_certs)
        };
        match json_payload {
            Ok(s) => {
                if let Err(e) = fs::write(cert_out, s) {
                    return Err((cert_out.display().to_string(), e.to_string()));
                }
                emitted_cert_path = Some(cert_out.display().to_string());
            }
            Err(e) => {
                return Err((
                    "emit-cert".to_string(),
                    format!("failed to serialize ProofCertificateV2: {e}"),
                ));
            }
        }
    }

    let should_certify = !opts.no_certify
        && !prover_report.theorems.is_empty()
        && (eff_level >= Level::L2 || opts.export_lean.is_some());
    if should_certify {
        if let Some(dir) = opts.export_lean {
            if let Err(e) = fs::create_dir_all(dir) {
                return Err((
                    dir.display().to_string(),
                    format!("failed to create --export-lean directory: {e}"),
                ));
            }
            // R3-BRG-08 / AUD-CLI-1: Export ALL V2 certificates, not just `canonical_certs.first()`.
            let cert_source = if !canonical_certs.is_empty() {
                let mut all_sources = Vec::with_capacity(canonical_certs.len());
                for cert in &canonical_certs {
                    let src = emit_lean_from_cert_v2(cert);
                    if canonical_certs.len() > 1 {
                        let thm_seg = proofoven_lean_bridge::emit::sanitize_module_name(
                            &cert.theorem_name,
                        );
                        let per_thm_file = dir.join(format!("{stem}_{thm_seg}.v2.lean"));
                        if let Err(e) = fs::write(&per_thm_file, &src) {
                            return Err((per_thm_file.display().to_string(), e.to_string()));
                        }
                    }
                    all_sources.push(src);
                }
                combine_lean_modules(&all_sources)
            } else {
                emit_lean_certificate(ir, prover_report)
            };
            let out_file = dir.join(format!("{stem}.v2.lean"));
            if let Err(e) = fs::write(&out_file, &cert_source) {
                return Err((out_file.display().to_string(), e.to_string()));
            }
            emitted_lean_path = Some(out_file.display().to_string());
        }

        if eff_level == Level::L3
            && prover_report.verdict == OvenVerdict::Baked
            && certify_rust_only
        {
            let t0 = Instant::now();
            let mut all_ok = !canonical_certs.is_empty();
            for (idx, cert) in canonical_certs.iter().enumerate() {
                let res = check_certificate_v2(cert, &CheckLimits::default());
                if res.accepted {
                    certificates_verified += 1;
                } else {
                    all_ok = false;
                    certificates_failed += 1;
                    let code = res
                        .diagnostic_code
                        .as_deref()
                        .unwrap_or("E_CERT_REJECTED");
                    let detail = res
                        .reject_reason
                        .as_ref()
                        .map(|r| r.to_string())
                        .unwrap_or_else(|| "V2 certificate rejected".to_string());
                    diagnostics.push(DiagnosticEnvelope::error(
                        code,
                        OvenVerdict::Burnt,
                        Span::default(),
                        format!(
                            "pure-Rust proofoven-certcheck V2 rejected certificate #{idx} (`{}`): {detail}",
                            cert.theorem_name
                        ),
                    ));
                    verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Burnt, |v| {
                        combine_verdict(v, OvenVerdict::Burnt)
                    }));
                }
                rust_cert_results.push(res);
            }
            // W1-P2-28 & W1-P2-30: Never swallow uncertified theorems in multi-theorem files;
            // report V2 synthesis limitations as Underbaked (exit 3) with E_CERT_REJECTED
            // rather than falsely labeling a valid Stage-3 proof as Burnt.
            let mut reported_missing: BTreeSet<String> = BTreeSet::new();
            for (thm_name, err) in &synthesis_errors {
                all_ok = false;
                certificates_failed += 1;
                reported_missing.insert(thm_name.clone());
                diagnostics.push(DiagnosticEnvelope::error(
                    "E_CERT_REJECTED",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    format!(
                        "ProofCertificateV2 (--cert-v2) synthesis failed for theorem `{thm_name}`: {err}"
                    ),
                ));
                verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                    combine_verdict(v, OvenVerdict::Underbaked)
                }));
            }
            for thm in &prover_report.theorems {
                if !reported_missing.contains(&thm.theorem_name)
                    && !canonical_certs
                        .iter()
                        .any(|c| cert_covers_theorem(&c.theorem_name, &thm.theorem_name))
                {
                    all_ok = false;
                    certificates_failed += 1;
                    reported_missing.insert(thm.theorem_name.clone());
                    diagnostics.push(DiagnosticEnvelope::error(
                        "E_CERT_REJECTED",
                        OvenVerdict::Underbaked,
                        Span::default(),
                        format!(
                            "ProofCertificateV2 (--cert-v2) synthesis omitted declared L3 theorem `{}`",
                            thm.theorem_name
                        ),
                    ));
                    verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                        combine_verdict(v, OvenVerdict::Underbaked)
                    }));
                }
            }
            if canonical_certs.is_empty()
                && !prover_report.theorems.is_empty()
                && reported_missing.is_empty()
            {
                all_ok = false;
                certificates_failed = prover_report.theorems.len();
                diagnostics.push(DiagnosticEnvelope::error(
                    "E_CERT_REJECTED",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    "ProofCertificateV2 (--cert-v2) synthesis failed: zero V2 certificates could be produced for declared L3 theorem(s)".to_string(),
                ));
                verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                    combine_verdict(v, OvenVerdict::Underbaked)
                }));
            }
            let elapsed_us = t0.elapsed().as_micros();
            if all_ok {
                rust_certified = true;
                lean_stage_note = format!(
                    "ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel) Rust-Checked (proofoven-certcheck) — verified {} certificate(s) in {elapsed_us} µs (no Lean required)",
                    rust_cert_results.len()
                );
            } else {
                lean_stage_note = format!(
                    "ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel) Rust-Checked incomplete/rejected ({elapsed_us} µs)"
                );
            }
        } else if eff_level == Level::L3
            && prover_report.verdict == OvenVerdict::Baked
            && certify_both
        {
            if let Some(ref root) = lean_root {
                let mut all_agreed = true;
                let mut all_accepted = !canonical_certs.is_empty();
                let mut total_rust_us = 0u64;
                let mut total_lean_ms = 0u64;
                let mut bridge_err: Option<String> = None;

                for (idx, cert) in canonical_certs.iter().enumerate() {
                    match verify_cert_v2_differential(cert, root) {
                        Ok(diff) => {
                            total_rust_us = total_rust_us.saturating_add(diff.rust_elapsed_us);
                            total_lean_ms = total_lean_ms.saturating_add(diff.lean_elapsed_ms);
                            if !diff.agreed {
                                all_agreed = false;
                                all_accepted = false;
                                diagnostics.push(DiagnosticEnvelope::error(
                                    E_CERTCHECK_LEAN_DIVERGENCE,
                                    OvenVerdict::Burnt,
                                    Span::default(),
                                    format!(
                                        "{E_CERTCHECK_LEAN_DIVERGENCE}: V2 certificate #{idx} (`{}`) diverged between proofoven-certcheck (rust_ok={}) and live Lean 4 (lean_ok={}): {:?} | {}",
                                        cert.theorem_name,
                                        diff.rust_ok,
                                        diff.lean_ok,
                                        diff.rust_reasons,
                                        diff.lean_stderr.trim()
                                    ),
                                ));
                                verdict_impact =
                                    Some(verdict_impact.map_or(OvenVerdict::Burnt, |v| {
                                        combine_verdict(v, OvenVerdict::Burnt)
                                    }));
                            } else if !diff.rust_ok {
                                all_accepted = false;
                                diagnostics.push(DiagnosticEnvelope::error(
                                    "E_CERT_REJECTED",
                                    OvenVerdict::Burnt,
                                    Span::default(),
                                    format!(
                                        "Both proofoven-certcheck V2 and live Lean 4 rejected certificate #{idx} (`{}`): {:?}",
                                        cert.theorem_name, diff.rust_reasons
                                    ),
                                ));
                                verdict_impact =
                                    Some(verdict_impact.map_or(OvenVerdict::Burnt, |v| {
                                        combine_verdict(v, OvenVerdict::Burnt)
                                    }));
                            } else {
                                certificates_verified += 1;
                            }
                            differential_reports.push(diff);
                        }
                        Err(err) => {
                            all_accepted = false;
                            bridge_err = Some(err);
                            break;
                        }
                    }
                }
                if bridge_err.is_none() {
                    let mut reported_missing: BTreeSet<String> = BTreeSet::new();
                    for (thm_name, err) in &synthesis_errors {
                        all_accepted = false;
                        reported_missing.insert(thm_name.clone());
                        diagnostics.push(DiagnosticEnvelope::error(
                            "E_CERT_REJECTED",
                            OvenVerdict::Underbaked,
                            Span::default(),
                            format!(
                                "ProofCertificateV2 (--cert-v2) synthesis failed for theorem `{thm_name}`: {err}"
                            ),
                        ));
                        verdict_impact =
                            Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                                combine_verdict(v, OvenVerdict::Underbaked)
                            }));
                    }
                    for thm in &prover_report.theorems {
                        if !reported_missing.contains(&thm.theorem_name)
                            && !canonical_certs
                                .iter()
                                .any(|c| cert_covers_theorem(&c.theorem_name, &thm.theorem_name))
                        {
                            all_accepted = false;
                            reported_missing.insert(thm.theorem_name.clone());
                            diagnostics.push(DiagnosticEnvelope::error(
                                "E_CERT_REJECTED",
                                OvenVerdict::Underbaked,
                                Span::default(),
                                format!(
                                    "ProofCertificateV2 (--cert-v2) synthesis omitted declared L3 theorem `{}`",
                                    thm.theorem_name
                                ),
                            ));
                            verdict_impact =
                                Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                                    combine_verdict(v, OvenVerdict::Underbaked)
                                }));
                        }
                    }
                    if canonical_certs.is_empty()
                        && !prover_report.theorems.is_empty()
                        && reported_missing.is_empty()
                    {
                        all_accepted = false;
                        diagnostics.push(DiagnosticEnvelope::error(
                            "E_CERT_REJECTED",
                            OvenVerdict::Underbaked,
                            Span::default(),
                            "ProofCertificateV2 (--cert-v2) synthesis failed: zero V2 certificates could be produced for declared L3 theorem(s)".to_string(),
                        ));
                        verdict_impact =
                            Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                                combine_verdict(v, OvenVerdict::Underbaked)
                            }));
                    }
                }
                certificates_failed = canonical_certs
                    .len()
                    .max(prover_report.theorems.len())
                    .saturating_sub(certificates_verified);

                if let Some(err) = bridge_err {
                    diagnostics.push(DiagnosticEnvelope::error(
                        "E_LEAN_BRIDGE_ERROR",
                        OvenVerdict::Underbaked,
                        Span::default(),
                        format!(
                            "--cert-v2 --certify-both requires live Lean 4, which could not be run: {err}"
                        ),
                    ));
                    verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                        combine_verdict(v, OvenVerdict::Underbaked)
                    }));
                    lean_stage_note =
                        format!("--cert-v2 --certify-both failed: Lean 4 unavailable ({err})");
                } else if !all_agreed {
                    lean_stage_note = format!(
                        "{E_CERTCHECK_LEAN_DIVERGENCE}: ProofCertificateV2 Rust <-> Lean 4 disagreement detected!"
                    );
                } else if all_accepted {
                    rust_certified = true;
                    lean_stage_note = format!(
                        "ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel) Dual-Certified (Rust + Lean 4) — 1-to-1 parity verified {} cert(s) (proofoven-certcheck: {total_rust_us} µs, live Lean 4: {total_lean_ms} ms)",
                        differential_reports.len()
                    );
                } else {
                    lean_stage_note =
                        "ProofCertificateV2 (--cert-v2 --certify-both) incomplete or rejected"
                            .to_string();
                }
            } else {
                certificates_failed = canonical_certs.len().max(prover_report.theorems.len());
                diagnostics.push(DiagnosticEnvelope::error(
                    "E_LEAN_ROOT_INVALID",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    "--cert-v2 --certify-both requires the Lean 4 workspace (`lean/`), which was not found"
                        .to_string(),
                ));
                verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                    combine_verdict(v, OvenVerdict::Underbaked)
                }));
                lean_stage_note =
                    "--cert-v2 --certify-both failed: Lean 4 workspace (`lean/`) not found"
                        .to_string();
            }
        } else if eff_level == Level::L3
            && certify_lean_only
            && prover_report.verdict == OvenVerdict::Baked
        {
            if let Some(ref root) = lean_root {
                let mut total_ms = 0u64;
                let mut all_ok = !canonical_certs.is_empty();
                let mut bridge_err: Option<String> = None;
                let mut last_res: Option<LeanCertResult> = None;
                let mut all_axioms: std::collections::BTreeSet<String> =
                    std::collections::BTreeSet::new();

                for (idx, cert) in canonical_certs.iter().enumerate() {
                    let lean_src = emit_lean_from_cert_v2(cert);
                    let mod_name = format!(
                        "ProofOven.Cert.V2.{}",
                        proofoven_lean_bridge::emit::sanitize_module_name(&format!(
                            "{}_{}",
                            cert.protocol_name, cert.theorem_name
                        ))
                    );
                    match proofoven_lean_bridge::runner::verify_lean_source(
                        &mod_name, &lean_src, root,
                    ) {
                        Ok(res) => {
                            total_ms = total_ms.saturating_add(res.elapsed_ms);
                            for ax in &res.axioms_used {
                                all_axioms.insert(ax.clone());
                            }
                            if res.verified && res.axiom_audit_clean {
                                certificates_verified += 1;
                                last_res = Some(res);
                            } else {
                                all_ok = false;
                                certificates_failed += 1;
                                let code = if !res.axiom_audit_clean {
                                    "E_LEAN_AXIOM_AUDIT_FAIL"
                                } else {
                                    "E_LEAN_KERNEL_REJECT"
                                };
                                diagnostics.push(DiagnosticEnvelope::error(
                                    code,
                                    OvenVerdict::Burnt,
                                    Span::default(),
                                    format!(
                                        "Lean 4 V2 certificate #{idx} (`{}`) failed verification: {}",
                                        res.module_name,
                                        res.stderr.trim()
                                    ),
                                ));
                                verdict_impact =
                                    Some(verdict_impact.map_or(OvenVerdict::Burnt, |v| {
                                        combine_verdict(v, OvenVerdict::Burnt)
                                    }));
                                last_res = Some(res);
                                break;
                            }
                        }
                        Err(err) => {
                            all_ok = false;
                            bridge_err = Some(err);
                            break;
                        }
                    }
                }

                if bridge_err.is_none() {
                    let mut reported_missing: BTreeSet<String> = BTreeSet::new();
                    for (thm_name, err) in &synthesis_errors {
                        all_ok = false;
                        certificates_failed += 1;
                        reported_missing.insert(thm_name.clone());
                        diagnostics.push(DiagnosticEnvelope::error(
                            "E_CERT_REJECTED",
                            OvenVerdict::Underbaked,
                            Span::default(),
                            format!(
                                "ProofCertificateV2 (--cert-v2) synthesis failed for theorem `{thm_name}`: {err}"
                            ),
                        ));
                        verdict_impact =
                            Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                                combine_verdict(v, OvenVerdict::Underbaked)
                            }));
                    }
                    for thm in &prover_report.theorems {
                        if !reported_missing.contains(&thm.theorem_name)
                            && !canonical_certs
                                .iter()
                                .any(|c| cert_covers_theorem(&c.theorem_name, &thm.theorem_name))
                        {
                            all_ok = false;
                            certificates_failed += 1;
                            reported_missing.insert(thm.theorem_name.clone());
                            diagnostics.push(DiagnosticEnvelope::error(
                                "E_CERT_REJECTED",
                                OvenVerdict::Underbaked,
                                Span::default(),
                                format!(
                                    "ProofCertificateV2 (--cert-v2) synthesis omitted declared L3 theorem `{}`",
                                    thm.theorem_name
                                ),
                            ));
                            verdict_impact =
                                Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                                    combine_verdict(v, OvenVerdict::Underbaked)
                                }));
                        }
                    }
                    if canonical_certs.is_empty()
                        && !prover_report.theorems.is_empty()
                        && reported_missing.is_empty()
                    {
                        all_ok = false;
                        certificates_failed = prover_report.theorems.len();
                        diagnostics.push(DiagnosticEnvelope::error(
                            "E_CERT_REJECTED",
                            OvenVerdict::Underbaked,
                            Span::default(),
                            "ProofCertificateV2 (--cert-v2) synthesis failed: zero V2 certificates could be produced for declared L3 theorem(s)".to_string(),
                        ));
                        verdict_impact =
                            Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                                combine_verdict(v, OvenVerdict::Underbaked)
                            }));
                    }
                }

                if let Some(err) = bridge_err {
                    certificates_failed = canonical_certs.len().max(prover_report.theorems.len());
                    diagnostics.push(DiagnosticEnvelope::error(
                        "E_LEAN_BRIDGE_ERROR",
                        OvenVerdict::Underbaked,
                        Span::default(),
                        format!(
                            "Lean 4 kernel could not be run for ProofCertificateV2, so this bake is not certified: {err}"
                        ),
                    ));
                    verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                        combine_verdict(v, OvenVerdict::Underbaked)
                    }));
                    lean_stage_note = format!(
                        "Lean 4 kernel unavailable ({err}); ProofCertificateV2 not checked"
                    );
                } else if all_ok {
                    let axioms_joined: Vec<String> = all_axioms.into_iter().collect();
                    lean_stage_note = format!(
                        "ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel) Lean-Certified (Lean 4): Live Lean 4 kernel verified {} cert(s) ({total_ms} ms, axioms: [{}])",
                        certificates_verified,
                        axioms_joined.join(", ")
                    );
                    lean_cert = last_res;
                } else {
                    lean_stage_note =
                        "ProofCertificateV2 Live Lean 4 verification FAILED".to_string();
                    lean_cert = last_res;
                }
            } else {
                certificates_failed = canonical_certs.len().max(prover_report.theorems.len());
                diagnostics.push(DiagnosticEnvelope::error(
                    "E_LEAN_ROOT_INVALID",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    "--cert-v2 --certify-lean requires the Lean 4 workspace (`lean/`), which was not found".to_string(),
                ));
                verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                    combine_verdict(v, OvenVerdict::Underbaked)
                }));
                lean_stage_note =
                    "Lean 4 workspace (`lean/`) not found; ProofCertificateV2 emitted without live check"
                        .to_string();
            }
        } else if opts.no_lean {
            lean_stage_note = "Skipped live Lean 4 check (--no-lean); Rust certificate check unavailable".to_string();
        } else if eff_level == Level::L3 && prover_report.verdict != OvenVerdict::Baked {
            lean_stage_note =
                "Skipped ProofCertificateV2 check (Stage 3 did not reach BAKED)".to_string();
        } else {
            if canonical_certs.is_empty() && !prover_report.theorems.is_empty() {
                certificates_failed = prover_report.theorems.len();
                diagnostics.push(DiagnosticEnvelope::error(
                    "E_CERT_REJECTED",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    "ProofCertificateV2 (--cert-v2) synthesis failed: zero V2 certificates could be produced".to_string(),
                ));
                verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                    combine_verdict(v, OvenVerdict::Underbaked)
                }));
            }
            lean_stage_note = format!(
                "ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel) emitted (live kernel runs at L3; current level {})",
                level_name(eff_level)
            );
        }
    } else if opts.no_certify {
        lean_stage_note = "Skipped Stage 4 certification (--no-certify); result is uncertified".to_string();
    } else if opts.export_lean.is_some() {
        lean_stage_note = "No theorems in file to emit ProofCertificateV2".to_string();
    } else {
        lean_stage_note = "No ProofCertificateV2 required for this level/file".to_string();
    }

    if let Some(ref p) = emitted_lean_path {
        lean_stage_note.push_str(&format!(" → {p}"));
    }
    if let Some(ref p) = emitted_cert_path {
        lean_stage_note.push_str(&format!(" [cert-v2: {p}]"));
    }

    let cert_backend: &'static str = if prover_report.theorems.is_empty() {
        "None"
    } else if eff_level == Level::L3 && prover_report.verdict == OvenVerdict::Baked {
        if certify_both && rust_certified {
            "Dual-Certified (Rust + Lean 4)"
        } else if certify_rust_only && rust_certified {
            "Rust-Checked (proofoven-certcheck)"
        } else if lean_cert
            .as_ref()
            .is_some_and(|c| c.verified && c.axiom_audit_clean)
        {
            "Lean-Certified (Lean 4)"
        } else {
            "Uncertified"
        }
    } else {
        "Uncertified"
    };

    let cert_blake3 = compute_aggregate_cert_v2_blake3(&canonical_certs).or_else(|| {
        lean_cert
            .as_ref()
            .filter(|c| c.verified && c.axiom_audit_clean)
            .map(|c| blake3::hash(c.lean_source.as_bytes()).to_hex().to_string())
    });

    Ok(Stage4CertOutcome {
        emitted_lean_path,
        emitted_cert_path,
        lean_cert,
        rust_cert_results,
        differential_reports,
        rust_certified,
        v3_semantic_certified: false,
        v3_outcomes: Vec::new(),
        v3_lean_results: Vec::new(),
        v3_failed_indices: BTreeSet::new(),
        certificates_verified,
        certificates_failed,
        cert_backend,
        cert_schema_version: 2,
        cert_blake3,
        lean_stage_note,
        diagnostics,
        verdict_impact,
    })
}

/// Shared Stage 4 certificate emission + kernel verification helper used by BOTH
/// `oven bake` and `oven verify-artifact` to guarantee zero verification drift.
pub(crate) fn certify_prover_report(
    ir: &TypedIr,
    prover_report: &proofoven_prover::ProverReport,
    eff_level: Level,
    stem: &str,
    opts: &Stage4CertOptions<'_>,
) -> Result<Stage4CertOutcome, (String, String)> {
    if !opts.cert_v2 && prover_report.theorems.iter().any(theorem_targets_v3) {
        return certify_prover_report_v3(ir, prover_report, eff_level, stem, opts);
    }
    if opts.cert_v2 {
        return certify_prover_report_v2(ir, prover_report, eff_level, stem, opts);
    }
    let lean_root = find_lean_root(opts.lean_root_override);
    let mut emitted_lean_path: Option<String> = None;
    let mut emitted_cert_path: Option<String> = None;
    let mut lean_cert: Option<LeanCertResult> = None;
    let mut rust_cert_results: Vec<CertCheckResult> = Vec::new();
    let mut differential_reports: Vec<DifferentialCertReport> = Vec::new();
    let mut rust_certified = false;
    let mut certificates_verified = 0usize;
    let mut certificates_failed = 0usize;
    let mut diagnostics: Vec<DiagnosticEnvelope> = Vec::new();
    let mut verdict_impact: Option<OvenVerdict> = None;
    let mut lean_stage_note: String;

    let certify_both = opts.certify_both || (opts.certify_rust && opts.certify_lean);
    let certify_lean_only = opts.certify_lean && !certify_both;
    // `--no-lean` skips ONLY live Lean; pure-Rust proofoven-certcheck still runs unless `--no-certify`.
    let certify_rust_only = !opts.no_certify && !certify_both && !certify_lean_only;

    // Emit canonical `ProofCertificateV1` structs whenever requested by flags.
    let (canonical_certs, synthesis_errors): (Vec<ProofCertificateV1>, Vec<(String, String)>) =
        if !opts.no_certify && (opts.emit_cert.is_some() || certify_rust_only || certify_both) {
            emit_certcheck_v1_with_errors(ir, prover_report, eff_level == Level::L3)
        } else {
            (Vec::new(), Vec::new())
        };

    if !opts.no_certify
        && let Some(cert_out) = opts.emit_cert
        && !canonical_certs.is_empty()
    {
        if let Some(parent) = cert_out.parent()
            && !parent.as_os_str().is_empty()
            && let Err(e) = fs::create_dir_all(parent)
        {
            return Err((
                parent.display().to_string(),
                format!("failed to create --emit-cert directory: {e}"),
            ));
        }
        let json_payload = if canonical_certs.len() == 1 {
            serde_json::to_string_pretty(&canonical_certs[0])
        } else {
            serde_json::to_string_pretty(&canonical_certs)
        };
        match json_payload {
            Ok(s) => {
                if let Err(e) = fs::write(cert_out, s) {
                    return Err((cert_out.display().to_string(), e.to_string()));
                }
                emitted_cert_path = Some(cert_out.display().to_string());
            }
            Err(e) => {
                return Err((
                    "emit-cert".to_string(),
                    format!("failed to serialize certificate: {e}"),
                ));
            }
        }
    }

    let should_emit_lean = !opts.no_certify
        && !prover_report.theorems.is_empty()
        && (eff_level >= Level::L2 || opts.export_lean.is_some());
    if should_emit_lean {
        if opts.export_lean.is_some() {
            let cert_source = emit_lean_certificate(ir, prover_report);
            if let Some(dir) = opts.export_lean {
                if let Err(e) = fs::create_dir_all(dir) {
                    return Err((
                        dir.display().to_string(),
                        format!("failed to create --export-lean directory: {e}"),
                    ));
                }
                let out_file = dir.join(format!("{stem}.lean"));
                if let Err(e) = fs::write(&out_file, &cert_source) {
                    return Err((out_file.display().to_string(), e.to_string()));
                }
                emitted_lean_path = Some(out_file.display().to_string());
            }
        }

        if eff_level == Level::L3
            && prover_report.verdict == OvenVerdict::Baked
            && certify_rust_only
        {
            let t0 = Instant::now();
            let mut all_ok = !canonical_certs.is_empty();
            match VerifiedSourceBinding::attest_verified_source(&ir.blake3_digest) {
                Ok(source_binding) => {
                    let limits = CheckLimits::default();
                    for (idx, cert) in canonical_certs.iter().enumerate() {
                        let res = check_certificate_with_source_binding(
                            cert,
                            &limits,
                            &source_binding,
                        );
                        if res.accepted {
                            certificates_verified += 1;
                        } else {
                            all_ok = false;
                            certificates_failed += 1;
                            let code = res
                                .diagnostic_code
                                .as_deref()
                                .unwrap_or("E_CERT_REJECTED");
                            let detail = res
                                .reject_reason
                                .as_ref()
                                .map(|r| r.to_string())
                                .unwrap_or_else(|| "certificate rejected".to_string());
                            diagnostics.push(DiagnosticEnvelope::error(
                                code,
                                OvenVerdict::Burnt,
                                Span::default(),
                                format!(
                                    "pure-Rust proofoven-certcheck rejected certificate #{idx} (`{}`): {detail}",
                                    cert.theorem_name
                                ),
                            ));
                            verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Burnt, |v| {
                                combine_verdict(v, OvenVerdict::Burnt)
                            }));
                        }
                        rust_cert_results.push(res);
                    }
                }
                Err(err) => {
                    all_ok = false;
                    certificates_failed += canonical_certs.len().max(1);
                    diagnostics.push(DiagnosticEnvelope::error(
                        E_CERT_SOURCE_MISMATCH,
                        OvenVerdict::Burnt,
                        Span::default(),
                        format!(
                            "source binding attestation failed for in-memory V1 certificate(s): {err}"
                        ),
                    ));
                    verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Burnt, |v| {
                        combine_verdict(v, OvenVerdict::Burnt)
                    }));
                }
            }
            // W1-P2-28: Never swallow failed/omitted L3 theorem certifications in multi-theorem files.
            let mut reported_missing: BTreeSet<String> = BTreeSet::new();
            for (thm_name, err) in &synthesis_errors {
                all_ok = false;
                certificates_failed += 1;
                reported_missing.insert(thm_name.clone());
                diagnostics.push(DiagnosticEnvelope::error(
                    "E_CERT_REJECTED",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    format!(
                        "ProofCertificateV1 synthesis failed for theorem `{thm_name}`: {err}"
                    ),
                ));
                verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                    combine_verdict(v, OvenVerdict::Underbaked)
                }));
            }
            for thm in &prover_report.theorems {
                if !reported_missing.contains(&thm.theorem_name)
                    && !canonical_certs
                        .iter()
                        .any(|c| cert_covers_theorem(&c.theorem_name, &thm.theorem_name))
                {
                    all_ok = false;
                    certificates_failed += 1;
                    reported_missing.insert(thm.theorem_name.clone());
                    diagnostics.push(DiagnosticEnvelope::error(
                        "E_CERT_REJECTED",
                        OvenVerdict::Underbaked,
                        Span::default(),
                        format!(
                            "ProofCertificateV1 synthesis omitted declared L3 theorem `{}`",
                            thm.theorem_name
                        ),
                    ));
                    verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                        combine_verdict(v, OvenVerdict::Underbaked)
                    }));
                }
            }
            if canonical_certs.is_empty()
                && !prover_report.theorems.is_empty()
                && reported_missing.is_empty()
            {
                all_ok = false;
                certificates_failed = prover_report.theorems.len();
                diagnostics.push(DiagnosticEnvelope::error(
                    "E_CERT_REJECTED",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    "ProofCertificateV1 synthesis failed: zero certificates could be produced for declared L3 theorem(s)".to_string(),
                ));
                verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                    combine_verdict(v, OvenVerdict::Underbaked)
                }));
            }
            let elapsed_us = t0.elapsed().as_micros();
            if all_ok {
                rust_certified = true;
                lean_stage_note = format!(
                    "Rust-Checked (proofoven-certcheck) — verified {} certificate(s) in {elapsed_us} µs (no Lean required)",
                    rust_cert_results.len()
                );
            } else {
                lean_stage_note = format!(
                    "Rust-Checked (proofoven-certcheck) REJECTED certificate(s) ({elapsed_us} µs)"
                );
            }
        } else if eff_level == Level::L3
            && prover_report.verdict == OvenVerdict::Baked
            && certify_both
        {
            if let Some(ref root) = lean_root {
                let mut all_agreed = true;
                let mut all_accepted = !canonical_certs.is_empty();
                let mut total_rust_us = 0u64;
                let mut total_lean_ms = 0u64;
                let mut bridge_err: Option<String> = None;
                let v1_binding = VerifiedSourceBinding::attest_verified_source(&ir.blake3_digest).ok();

                for (idx, cert) in canonical_certs.iter().enumerate() {
                    match verify_with_certcheck_and_lean_bound(cert, root, v1_binding.as_ref()) {
                        Ok(diff) => {
                            total_rust_us = total_rust_us.saturating_add(diff.rust_elapsed_us);
                            total_lean_ms = total_lean_ms.saturating_add(diff.lean_elapsed_ms);
                            if !diff.agreed {
                                all_agreed = false;
                                all_accepted = false;
                                diagnostics.push(DiagnosticEnvelope::error(
                                    E_CERTCHECK_LEAN_DIVERGENCE,
                                    OvenVerdict::Burnt,
                                    Span::default(),
                                    format!(
                                        "{E_CERTCHECK_LEAN_DIVERGENCE}: certificate #{idx} (`{}`) diverged between proofoven-certcheck (rust_ok={}) and live Lean 4 (lean_ok={}): {:?} | {}",
                                        cert.theorem_name,
                                        diff.rust_ok,
                                        diff.lean_ok,
                                        diff.rust_reasons,
                                        diff.lean_stderr.trim()
                                    ),
                                ));
                                verdict_impact =
                                    Some(verdict_impact.map_or(OvenVerdict::Burnt, |v| {
                                        combine_verdict(v, OvenVerdict::Burnt)
                                    }));
                            } else if !diff.rust_ok {
                                all_accepted = false;
                                diagnostics.push(DiagnosticEnvelope::error(
                                    "E_CERT_REJECTED",
                                    OvenVerdict::Burnt,
                                    Span::default(),
                                    format!(
                                        "Both proofoven-certcheck and live Lean 4 rejected certificate #{idx} (`{}`): {:?}",
                                        cert.theorem_name, diff.rust_reasons
                                    ),
                                ));
                                verdict_impact =
                                    Some(verdict_impact.map_or(OvenVerdict::Burnt, |v| {
                                        combine_verdict(v, OvenVerdict::Burnt)
                                    }));
                            } else {
                                certificates_verified += 1;
                            }
                            differential_reports.push(diff);
                        }
                        Err(err) => {
                            all_accepted = false;
                            bridge_err = Some(err);
                            break;
                        }
                    }
                }
                if bridge_err.is_none() {
                    let mut reported_missing: BTreeSet<String> = BTreeSet::new();
                    for (thm_name, err) in &synthesis_errors {
                        all_accepted = false;
                        reported_missing.insert(thm_name.clone());
                        diagnostics.push(DiagnosticEnvelope::error(
                            "E_CERT_REJECTED",
                            OvenVerdict::Underbaked,
                            Span::default(),
                            format!(
                                "ProofCertificateV1 synthesis failed for theorem `{thm_name}`: {err}"
                            ),
                        ));
                        verdict_impact =
                            Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                                combine_verdict(v, OvenVerdict::Underbaked)
                            }));
                    }
                    for thm in &prover_report.theorems {
                        if !reported_missing.contains(&thm.theorem_name)
                            && !canonical_certs
                                .iter()
                                .any(|c| cert_covers_theorem(&c.theorem_name, &thm.theorem_name))
                        {
                            all_accepted = false;
                            reported_missing.insert(thm.theorem_name.clone());
                            diagnostics.push(DiagnosticEnvelope::error(
                                "E_CERT_REJECTED",
                                OvenVerdict::Underbaked,
                                Span::default(),
                                format!(
                                    "ProofCertificateV1 synthesis omitted declared L3 theorem `{}`",
                                    thm.theorem_name
                                ),
                            ));
                            verdict_impact =
                                Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                                    combine_verdict(v, OvenVerdict::Underbaked)
                                }));
                        }
                    }
                }
                certificates_failed = canonical_certs
                    .len()
                    .max(prover_report.theorems.len())
                    .saturating_sub(certificates_verified);

                if let Some(err) = bridge_err {
                    diagnostics.push(DiagnosticEnvelope::error(
                        "E_LEAN_BRIDGE_ERROR",
                        OvenVerdict::Underbaked,
                        Span::default(),
                        format!(
                            "--certify-both requires live Lean 4, which could not be run: {err}"
                        ),
                    ));
                    verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                        combine_verdict(v, OvenVerdict::Underbaked)
                    }));
                    lean_stage_note = format!("--certify-both failed: Lean 4 unavailable ({err})");
                } else if !all_agreed {
                    lean_stage_note = format!(
                        "{E_CERTCHECK_LEAN_DIVERGENCE}: Rust <-> Lean 4 disagreement detected!"
                    );
                } else if all_accepted {
                    rust_certified = true;
                    lean_stage_note = format!(
                        "Dual-Certified (Rust + Lean 4) — 1-to-1 parity verified {} cert(s) (proofoven-certcheck: {total_rust_us} µs, live Lean 4: {total_lean_ms} ms)",
                        differential_reports.len()
                    );
                } else {
                    lean_stage_note =
                        "ProofCertificateV1 (--certify-both) incomplete or rejected"
                            .to_string();
                }
            } else {
                certificates_failed = canonical_certs.len().max(prover_report.theorems.len());
                diagnostics.push(DiagnosticEnvelope::error(
                    "E_LEAN_ROOT_INVALID",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    "--certify-both requires the Lean 4 workspace (`lean/`), which was not found"
                        .to_string(),
                ));
                verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                    combine_verdict(v, OvenVerdict::Underbaked)
                }));
                lean_stage_note =
                    "--certify-both failed: Lean 4 workspace (`lean/`) not found".to_string();
            }
        } else if eff_level == Level::L3
            && certify_lean_only
            && prover_report.verdict == OvenVerdict::Baked
        {
            if let Some(ref root) = lean_root {
                match verify_with_lean(ir, prover_report, root) {
                    Ok(res) => {
                        if res.verified && res.axiom_audit_clean {
                            certificates_verified = prover_report.theorems.len();
                            lean_stage_note = format!(
                                "Lean-Certified (Lean 4): Live Lean 4 kernel verified `{}` ({}ms, axioms: [{}])",
                                res.module_name,
                                res.elapsed_ms,
                                res.axioms_used.join(", ")
                            );
                        } else {
                            certificates_failed = prover_report.theorems.len();
                            let code = if !res.axiom_audit_clean {
                                "E_LEAN_AXIOM_AUDIT_FAIL"
                            } else {
                                "E_LEAN_KERNEL_REJECT"
                            };
                            diagnostics.push(DiagnosticEnvelope::error(
                                code,
                                OvenVerdict::Burnt,
                                Span::default(),
                                format!(
                                    "Lean 4 certificate `{}` failed verification: {}",
                                    res.module_name,
                                    res.stderr.trim()
                                ),
                            ));
                            verdict_impact =
                                Some(verdict_impact.map_or(OvenVerdict::Burnt, |v| {
                                    combine_verdict(v, OvenVerdict::Burnt)
                                }));
                            lean_stage_note =
                                format!("Live Lean 4 verification FAILED ({code})");
                        }
                        lean_cert = Some(res);
                    }
                    // The bridge only returns `Err` when the Lean 4 runtime could not be
                    // run at all (toolchain missing, bad `lean/` root, spawn/IO failure).
                    // That says nothing about the protocol, so it must not burn it: the
                    // run is simply left uncertified (`◌ PROOFED`, exit 2 under
                    // `--strict`). Kernel rejections arrive as `Ok` and still burn above.
                    Err(err) => {
                        certificates_failed = prover_report.theorems.len();
                        diagnostics.push(DiagnosticEnvelope::warning(
                            "E_LEAN_BRIDGE_ERROR",
                            Span::default(),
                            format!(
                                "Lean 4 kernel could not be run, so this bake is not certified: {err} \
                                 (run `oven doctor` and `oven pantry install @pack/lean`)"
                            ),
                        ));
                        lean_stage_note = format!(
                            "Lean 4 kernel unavailable ({err}); certificate not checked"
                        );
                    }
                }
            } else {
                certificates_failed = canonical_certs.len().max(prover_report.theorems.len());
                lean_stage_note =
                    "Lean 4 workspace (`lean/`) not found; certificate emitted without live check"
                        .to_string();
            }
        } else if opts.no_lean {
            lean_stage_note = "Skipped live Lean 4 check (--no-lean); Rust certificate check unavailable".to_string();
        } else if eff_level == Level::L3 && prover_report.verdict != OvenVerdict::Baked {
            lean_stage_note =
                "Skipped live Lean 4 check (Stage 3 did not reach BAKED)".to_string();
        } else {
            lean_stage_note = format!(
                "Lean 4 ProofCertificateV1 emitted (live kernel runs at L3; current level {})",
                level_name(eff_level)
            );
        }
    } else if opts.no_certify {
        lean_stage_note = "Skipped Stage 4 certification (--no-certify); result is uncertified".to_string();
    } else if opts.export_lean.is_some() {
        lean_stage_note = "No theorems in file to emit Lean 4 certificate".to_string();
    } else {
        lean_stage_note = "No Lean 4 certificate required for this level/file".to_string();
    }

    if let Some(ref p) = emitted_lean_path {
        lean_stage_note.push_str(&format!(" → {p}"));
    }
    if let Some(ref p) = emitted_cert_path {
        lean_stage_note.push_str(&format!(" [cert: {p}]"));
    }

    let cert_backend: &'static str = if prover_report.theorems.is_empty() {
        "None"
    } else if eff_level == Level::L3 && prover_report.verdict == OvenVerdict::Baked {
        if certify_both && rust_certified {
            "Dual-Certified (Rust + Lean 4)"
        } else if certify_rust_only && rust_certified {
            "Rust-Checked (proofoven-certcheck)"
        } else if lean_cert
            .as_ref()
            .is_some_and(|c| c.verified && c.axiom_audit_clean)
        {
            "Lean-Certified (Lean 4)"
        } else {
            "Uncertified"
        }
    } else {
        "Uncertified"
    };

    let cert_blake3 = compute_aggregate_cert_blake3(&canonical_certs).or_else(|| {
        lean_cert
            .as_ref()
            .filter(|c| c.verified && c.axiom_audit_clean)
            .map(|c| blake3::hash(c.lean_source.as_bytes()).to_hex().to_string())
    });

    Ok(Stage4CertOutcome {
        emitted_lean_path,
        emitted_cert_path,
        lean_cert,
        rust_cert_results,
        differential_reports,
        rust_certified,
        v3_semantic_certified: false,
        v3_outcomes: Vec::new(),
        v3_lean_results: Vec::new(),
        v3_failed_indices: BTreeSet::new(),
        certificates_verified,
        certificates_failed,
        cert_backend,
        cert_schema_version: 1,
        cert_blake3,
        lean_stage_note,
        diagnostics,
        verdict_impact,
    })
}

/// Apply D2/ES-10 honesty rules to theorem complexity estimates after Stage 4
/// certification. Certified L3 theorems keep their estimates (and lose the
/// provisional Stage-3 `inconclusive hop` condition); rejected or uncertified
/// L3 theorems are marked conditional and never claim `∞ (IT)`.
pub(crate) fn apply_l3_cert_conditional_estimates(
    eff_level: Level,
    no_certify: bool,
    prover_report: &mut ProverReport,
    v3_outcomes: &[V3TheoremOutcome],
    v3_failed_indices: &BTreeSet<usize>,
) {
    if eff_level != Level::L3 {
        return;
    }
    let certified_indices: BTreeSet<usize> = v3_outcomes
        .iter()
        .filter(|o| {
            o.outcome.rust_accepted
                && o.outcome.certificate.is_some()
                && !v3_failed_indices.contains(&o.theorem_index)
        })
        .map(|o| o.theorem_index)
        .collect();
    for (thm_idx, thm) in prover_report.theorems.iter_mut().enumerate() {
        if certified_indices.contains(&thm_idx) {
            if let Some(est) = thm.complexity.as_mut() {
                est.conditional_on
                    .retain(|c| !c.starts_with("inconclusive hop "));
            }
            continue;
        }
        let label = if v3_failed_indices.contains(&thm_idx) {
            "V3 semantic certification rejected".to_string()
        } else if no_certify {
            "V3 semantic certification skipped (--no-certify)".to_string()
        } else {
            "V3 semantic certificate not verified".to_string()
        };
        if let Some(est) = thm.complexity.as_mut() {
            if !est.conditional_on.iter().any(|x| x == &label) {
                est.conditional_on.push(label);
            }
            if est.regime == SecurityRegime::PerfectIT {
                est.regime = SecurityRegime::StatisticalIT;
                est.overall_provable_bits = 0.0;
                est.tightness_gap_bits = 0.0;
                est.bottleneck = "Unestablished (uncertified V3 theorem)".to_string();
            }
        }
    }
}

fn attack_options_for_seed(seed: Option<&str>) -> Result<AttackOptions, String> {
    match seed {
        None => Ok(AttackOptions::os_entropy()),
        Some(raw) => {
            let trimmed = raw.trim();
            if trimmed.eq_ignore_ascii_case("os") || trimmed.eq_ignore_ascii_case("random") {
                Ok(AttackOptions::os_entropy())
            } else {
                Ok(AttackOptions::with_seed(crate::common::parse_seed(Some(trimmed))?))
            }
        }
    }
}

/// AUD-ROB-1: Resolve manifest `falsify_budget_secs`, `max_steps`, and explicit
/// `exec.property_trials` for `oven bake` from CLI `--manifest`/`--profile` flags
/// or a `ProofOven.kitchen` near `file`/cwd.
fn discover_bake_budgets(file: &Path) -> (u64, usize, Option<usize>) {
    let args: Vec<std::ffi::OsString> = std::env::args_os().collect();
    let mut manifest_arg: Option<PathBuf> = None;
    let mut profile_arg: Option<String> = None;
    let mut i = 1usize;
    while i < args.len() {
        let a = args[i].to_string_lossy();
        if a == "--manifest" && i + 1 < args.len() {
            manifest_arg = Some(PathBuf::from(&args[i + 1]));
            i += 2;
            continue;
        } else if let Some(v) = a.strip_prefix("--manifest=") {
            manifest_arg = Some(PathBuf::from(v));
        } else if a == "--profile" && i + 1 < args.len() {
            profile_arg = Some(args[i + 1].to_string_lossy().into_owned());
            i += 2;
            continue;
        } else if let Some(v) = a.strip_prefix("--profile=") {
            profile_arg = Some(v.to_string());
        }
        i += 1;
    }

    let extract_trials = |loaded: &crate::kitchen::LoadedKitchen| -> Option<usize> {
        let prof_trials = loaded
            .resolved
            .profile_name
            .as_deref()
            .and_then(|p| loaded.manifest.profile.get(p))
            .and_then(|p| p.property_trials);
        prof_trials.or(loaded.manifest.exec.property_trials)
    };

    if let Ok(Some(loaded)) =
        crate::kitchen::discover_kitchen(manifest_arg.as_deref(), profile_arg.as_deref())
    {
        return (
            loaded.resolved.falsify_budget_secs,
            loaded.resolved.max_steps,
            extract_trials(&loaded),
        );
    }

    // Also walk parent directories of `file` for a colocated `ProofOven.kitchen`.
    let mut cur = file.parent().map(Path::to_path_buf);
    while let Some(dir) = cur {
        let candidate = dir.join("ProofOven.kitchen");
        if candidate.is_file()
            && let Ok(Some(loaded)) =
                crate::kitchen::discover_kitchen(Some(&candidate), profile_arg.as_deref())
        {
            return (
                loaded.resolved.falsify_budget_secs,
                loaded.resolved.max_steps,
                extract_trials(&loaded),
            );
        }
        cur = dir.parent().map(Path::to_path_buf);
    }

    (15, 0, None)
}

/// AUD-ROB-1: Run Stage 2 L1 falsifier with a hard wall-clock timeout derived from
/// `ProofOven.kitchen`'s `falsify_budget_secs` so `oven bake` never hangs indefinitely.
fn run_l1_falsifier_with_budget(
    ir: &TypedIr,
    attack_opts: AttackOptions,
    budget_secs: u64,
) -> AnalysisReport {
    if budget_secs == 0 {
        return run_l1_falsifier_with_options(ir, attack_opts);
    }
    let ir_owned = ir.clone();
    let (tx, rx) = mpsc::channel();
    let _ = std::thread::Builder::new()
        .name("oven-l1-falsifier".to_string())
        .spawn(move || {
            let report = run_l1_falsifier_with_options(&ir_owned, attack_opts);
            let _ = tx.send(report);
        });
    match rx.recv_timeout(Duration::from_secs(budget_secs)) {
        Ok(report) => report,
        Err(_) => {
            let msg = format!(
                "Stage 2 L1 falsifier exceeded configured budget (`falsify_budget_secs = {budget_secs}s`); analysis aborted cleanly as INCONCLUSIVE."
            );
            let diag = DiagnosticEnvelope::warning("W_ATTACK_INCONCLUSIVE", Span::default(), msg)
                .with_repair(
                    "Increase `falsify_budget_secs` in `ProofOven.kitchen` or reduce the instance size / loop bound.",
                );
            AnalysisReport {
                verdict: OvenVerdict::Underbaked,
                witnesses: Vec::new(),
                diagnostics: vec![diag],
                horizon: EpistemicHorizonReceipt::for_l1_with_status(
                    false,
                    false,
                    true,
                    ir.proto_items.len(),
                    ir.theorem_items.len(),
                    ir.bitword_items.len() + ir.alglatq_items.len(),
                ),
            }
        }
    }
}

fn count_inline_tests(items: &[Spanned<TopDecl>]) -> usize {
    let mut n = 0usize;
    for item in items {
        match &item.node {
            TopDecl::Test { .. } | TopDecl::Property { .. } => n += 1,
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => n += count_inline_tests(body),
            _ => {}
        }
    }
    n
}

/// R5-VRD-03: Execute all declared inline `test` / `property` blocks during `oven bake`
/// under bounded step/trial limits, returning error diagnostics for any failing test.
fn run_inline_tests_for_bake(
    ast: &SourceFile,
    file: &Path,
    max_steps: usize,
    seed: Option<&str>,
    property_trials: Option<usize>,
    using_args: &[String],
) -> Vec<DiagnosticEnvelope> {
    let inline_count = count_inline_tests(&ast.items);
    if inline_count == 0 {
        return Vec::new();
    }
    let mut eval_opts = EvalOptions::default();
    if let Some(s) = seed {
        let trimmed = s.trim();
        if trimmed.eq_ignore_ascii_case("os") || trimmed.eq_ignore_ascii_case("random") {
            eval_opts = eval_opts.with_os_entropy();
        } else if let Ok(parsed) = crate::common::parse_seed(Some(trimmed)) {
            eval_opts.seed = parsed;
        }
    }
    if !using_args.is_empty()
        && let Ok(parsed_using) = crate::common::parse_using_overrides(using_args)
    {
        eval_opts.using_overrides = parsed_using;
    }
    eval_opts.base_dir = file
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .map(|p| p.display().to_string());
    eval_opts.max_steps = if max_steps > 0 { max_steps } else { 500_000 };
    eval_opts.default_property_trials = property_trials.or(Some(32));

    let mut diags = Vec::new();
    match proofoven_eval::runner::execute_tests(ast, eval_opts) {
        Ok(outcomes) => {
            for outcome in outcomes.into_iter().take(inline_count) {
                if outcome.passed {
                    continue;
                }
                if outcome.inconclusive {
                    let reason = outcome
                        .error
                        .unwrap_or_else(|| "test/property inconclusive (budget/trial limit)".to_string());
                    diags.push(
                        DiagnosticEnvelope::warning(
                            "W_ATTACK_INCONCLUSIVE",
                            Span::default(),
                            format!("Inline test/property `{}` was inconclusive: {reason}", outcome.name),
                        )
                        .with_repair("Adjust test/property budgets or run `oven test` to diagnose."),
                    );
                } else {
                    let detail = outcome
                        .error
                        .unwrap_or_else(|| "assertion failed".to_string());
                    let mut msg = format!(
                        "Inline test/property `{}` failed during `oven bake`: {detail}",
                        outcome.name
                    );
                    if let Some(ref ce) = outcome.shrunk_counterexample {
                        msg.push_str(&format!(" (counterexample: {ce})"));
                    }
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_POLICY_TEST_FAILED",
                            OvenVerdict::Raw,
                            Span::default(),
                            msg,
                        )
                        .with_cause(BurnCause::AttackWitness)
                        .with_repair(format!(
                            "Fix the failing inline test/property `{}` and verify with `oven test`.",
                            outcome.name
                        )),
                    );
                }
            }
        }
        Err(err) => {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_POLICY_TEST_FAILED",
                    OvenVerdict::Raw,
                    Span::default(),
                    format!("Inline test/property runner failed during `oven bake`: {err}"),
                )
                .with_repair("Run `oven test` to inspect the evaluator error."),
            );
        }
    }
    diags
}

/// Spec 13 Step 3 / Wave 4 Stage B: L1+ Scheme Auto-Correctness Falsifier runner.
/// Shared directly between `oven bake`, `verify-cert --source`, and `cook --to lean`
/// via `check_source_bake_gates` so scheme round-trip checks never drift.
fn run_scheme_roundtrip_checks_for_bake(
    ast: &SourceFile,
    ir: &TypedIr,
    file: &Path,
    display_path: &str,
    max_steps: usize,
    seed: Option<&str>,
    property_trials: Option<usize>,
    using_args: &[String],
) -> (Vec<DiagnosticEnvelope>, Vec<AttackWitness>, Option<String>) {
    let mut roundtrip_witnesses: Vec<AttackWitness> = Vec::new();
    let mut roundtrip_diags: Vec<DiagnosticEnvelope> = Vec::new();
    let mut property_seed_notice: Option<String> = None;
    if ir.level >= Level::L1 && !ir.schemes.is_empty() {
        let mut eval_opts = EvalOptions::default();
        let mut used_os_seed = false;
        if let Some(s) = seed {
            let trimmed = s.trim();
            if trimmed.eq_ignore_ascii_case("os") || trimmed.eq_ignore_ascii_case("random") {
                eval_opts = eval_opts.with_os_entropy();
                used_os_seed = true;
            } else if let Ok(parsed) = crate::common::parse_seed(Some(trimmed)) {
                eval_opts.seed = parsed;
            }
        }
        if !using_args.is_empty()
            && let Ok(parsed_using) = crate::common::parse_using_overrides(using_args)
        {
            eval_opts.using_overrides = parsed_using;
        }
        if max_steps > 0 {
            eval_opts.max_steps = max_steps;
        }
        if let Some(trials) = property_trials {
            eval_opts.default_property_trials = Some(trials);
        }
        property_seed_notice = Some(if used_os_seed {
            format!(
                "scheme property checks use OS entropy seed 0x{:016x} (--seed os)",
                eval_opts.seed
            )
        } else if seed.is_some() {
            format!(
                "scheme property checks use deterministic seed 0x{:016x} (--seed)",
                eval_opts.seed
            )
        } else {
            format!(
                "scheme property checks use deterministic seed 0x{:016x} (pass `--seed os` for real randomness)",
                eval_opts.seed
            )
        });
        eval_opts.base_dir = file
            .parent()
            .filter(|parent| !parent.as_os_str().is_empty())
            .map(|parent| parent.display().to_string());
        match proofoven_eval::runner::execute_scheme_auto_properties(ast, eval_opts) {
            Ok((auto_outcomes, untestable_notes)) => {
                if !crate::scheme_correct::is_embedded_self_hosted_stdlib(ir) {
                    for note in untestable_notes {
                        roundtrip_diags.push(DiagnosticEnvelope::warning(
                            "W_SCHEME_ROUNDTRIP_UNTESTABLE",
                            Span::default(),
                            note,
                        ));
                    }
                }
                for outcome in auto_outcomes {
                    if !outcome.passed {
                        let scheme_prefix = outcome
                            .name
                            .split(':')
                            .next()
                            .unwrap_or(&outcome.name)
                            .trim();
                        let span = ir
                            .schemes
                            .iter()
                            .find(|s| s.qualified_name == scheme_prefix || s.name == scheme_prefix)
                            .map(|s| s.span)
                            .unwrap_or_default();
                        let err_msg = outcome.error.clone().unwrap_or_else(|| {
                            format!(
                                "E_SCHEME_ROUNDTRIP_FAILED: scheme `{scheme_prefix}` failed auto-correctness check"
                            )
                        });
                        let mut trace_steps = vec![format!(
                            "Executed auto-generated scheme correctness property `{}` ({} trial(s))",
                            outcome.name, outcome.trials
                        )];
                        if let Some(ref ce) = outcome.shrunk_counterexample {
                            trace_steps.push(format!("Concrete counterexample: {ce}"));
                        }
                        let repairs = vec![format!(
                            "Fix the round-trip mismatch in `{scheme_prefix}` and re-run `oven test {display_path}`."
                        )];
                        let mut diag = DiagnosticEnvelope::error(
                            "E_SCHEME_ROUNDTRIP_FAILED",
                            OvenVerdict::Burnt,
                            span,
                            err_msg.clone(),
                        )
                        .with_cause(BurnCause::AttackWitness);
                        for tip in &repairs {
                            diag = diag.with_repair(tip.clone());
                        }
                        let witness = AttackWitness {
                            attack_id: "E_SCHEME_ROUNDTRIP_FAILED".to_string(),
                            attack_class: "SchemeCorrectnessFailure".to_string(),
                            target_name: scheme_prefix.to_string(),
                            summary: err_msg,
                            reexecuted_verified: true,
                            trace_steps,
                            recovered_secret: outcome.shrunk_counterexample.clone(),
                            observed_advantage: Some(1.0),
                            claimed_bound: Some(0.0),
                            goal: Some(AttackGoal::SoundnessBreak),
                            access_model: Some(AccessModel::ChosenPlaintext),
                            queries: Some(outcome.trials as u64),
                            data_bytes: None,
                            repair_recipe: repairs,
                            diagnostic: diag.clone(),
                        };
                        roundtrip_diags.push(diag);
                        roundtrip_witnesses.push(witness);
                    }
                }
            }
            Err(err) => {
                let msg = format!(
                    "E_SCHEME_ROUNDTRIP_FAILED: scheme auto-correctness evaluator error: {err}"
                );
                roundtrip_diags.push(DiagnosticEnvelope::error(
                    "E_SCHEME_ROUNDTRIP_FAILED",
                    OvenVerdict::Burnt,
                    proofoven_syntax::Span::default(),
                    msg,
                ));
            }
        }
    }
    (roundtrip_diags, roundtrip_witnesses, property_seed_notice)
}

/// Unified source-bake gate shared by `bake`, `verify-cert --source`, and `cook --to lean`.
/// Returns `(diagnostic_code, message)` pairs for every blocking source failure:
///   1. Stage-1 static error diagnostics (`Severity::Error`),
///   2. Scheme round-trip correctness checks (`E_SCHEME_ROUNDTRIP_FAILED`),
///   3. Inline `test` / `property` execution (`E_POLICY_TEST_FAILED`).
pub(crate) fn check_source_bake_gates(
    ast: &SourceFile,
    ir: &TypedIr,
    static_diagnostics: &[DiagnosticEnvelope],
    source_path: &Path,
    max_steps: usize,
    seed: Option<&str>,
) -> Vec<(String, String)> {
    let mut failures = Vec::new();
    for d in static_diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
    {
        failures.push((d.code.clone(), d.message.clone()));
    }
    let display_path = source_path.display().to_string();
    let (roundtrip_diags, _, _) = run_scheme_roundtrip_checks_for_bake(
        ast,
        ir,
        source_path,
        &display_path,
        max_steps,
        seed,
        None,
        &[],
    );
    for d in roundtrip_diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
    {
        failures.push((d.code.clone(), d.message.clone()));
    }
    let inline_test_diags = run_inline_tests_for_bake(ast, source_path, max_steps, seed, None, &[]);
    for d in inline_test_diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
    {
        failures.push((d.code.clone(), d.message.clone()));
    }
    failures
}

fn ast_has_user_plugins(items: &[Spanned<TopDecl>]) -> bool {
    for item in items {
        match &item.node {
            TopDecl::Detector { .. } | TopDecl::AttackModel { .. } => return true,
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                if ast_has_user_plugins(body) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn registered_plugin_diag_code(code: &str, is_error: bool) -> String {
    if lookup_diagnostic(code).is_some() {
        code.to_string()
    } else if is_error {
        "E_DET_USER_PLUGIN".to_string()
    } else {
        "W_HEURISTIC_FINDING".to_string()
    }
}

fn plugin_finding_to_diag(f: &PluginFinding) -> (DiagnosticEnvelope, bool) {
    let sev_low = f.severity.trim().to_ascii_lowercase();
    let is_error = matches!(sev_low.as_str(), "error" | "critical" | "burnt");
    let code = registered_plugin_diag_code(&f.code, is_error);
    let msg = format!("[plugin `{}` on `{}`] {}", f.strategy_id, f.target, f.message);
    let mut d = if is_error {
        DiagnosticEnvelope::error(code, OvenVerdict::Burnt, Span::default(), msg)
            .with_cause(BurnCause::AttackWitness)
    } else if matches!(sev_low.as_str(), "info" | "note") {
        let mut note = DiagnosticEnvelope::warning(code, Span::default(), msg);
        note.severity = Severity::Note;
        note
    } else {
        DiagnosticEnvelope::warning(code, Span::default(), msg)
    };
    if let Some(ref hint) = f.repair_hint
        && !hint.is_empty()
    {
        d = d.with_repair(hint.clone());
    }
    (d, is_error)
}

/// R3-BRG-09: Execute declared user `detector` / `attack_model` plugins inside `oven bake`
/// and fold `severity == "error"` findings into `analysis`.
fn run_user_plugins_for_bake(
    ast: &SourceFile,
    ir: &TypedIr,
    attack_opts: AttackOptions,
    analysis: &mut AnalysisReport,
) {
    if !ast_has_user_plugins(&ast.items) {
        return;
    }
    let mut registry = DetectorRegistry::new();
    let (loaded_count, _) = registry.load_oven_plugins_checked(ast);
    if loaded_count == 0 {
        return;
    }
    let report = registry.run_filtered_many_with_options(ast, ir, None, &[], Some(attack_opts));
    for f in &report.findings {
        let (diag, is_error) = plugin_finding_to_diag(f);
        if is_error {
            let witness = AttackWitness {
                attack_id: format!("PLG-{}", f.code),
                attack_class: "UserPluginFinding".to_string(),
                target_name: f.target.clone(),
                summary: format!("[{}] {}", f.strategy_id, f.message),
                reexecuted_verified: false,
                trace_steps: vec![format!(
                    "User plugin `{}` matched `{}` (severity={})",
                    f.strategy_id, f.target, f.severity
                )],
                recovered_secret: None,
                observed_advantage: Some(1.0),
                claimed_bound: None,
                goal: Some(AttackGoal::PolicyViolation),
                access_model: Some(AccessModel::StaticAudit),
                queries: None,
                data_bytes: None,
                repair_recipe: f
                    .repair_hint
                    .iter()
                    .filter(|h| !h.is_empty())
                    .cloned()
                    .collect(),
                diagnostic: diag.clone(),
            };
            analysis.witnesses.push(witness);
            analysis.verdict = combine_verdict(analysis.verdict, OvenVerdict::Burnt);
        }
        analysis.diagnostics.push(diag);
    }
}

/// DEEP-SLV-05: Execute AC4 linear-first F_p solver + `UnderConstrainedCircuitDetector`
/// on every `zk_tx` / `@circuit` declaration inside `oven bake`.
pub(crate) fn run_zk_bake_checks(
    ast: &SourceFile,
    ir: &TypedIr,
    attack_opts: AttackOptions,
    analysis: &mut AnalysisReport,
) -> Vec<Ac4CircuitReport> {
    let ac4_reports = run_ac4_zk_audit(ast);
    for rep in &ac4_reports {
        let span = ir
            .zktx_items
            .iter()
            .find(|z| z.name == rep.target)
            .map(|z| z.span)
            .unwrap_or_default();
        match rep.status.as_str() {
            "over_constrained_unsat" => {
                let diag = DiagnosticEnvelope::error(
                    "E_ZK_OVERCONSTRAINED_INCONSISTENT",
                    OvenVerdict::Burnt,
                    span,
                    format!("zk_tx `{}`: {}", rep.target, rep.detail),
                )
                .with_cause(BurnCause::AttackWitness)
                .with_repair(
                    "Fix the contradictory `require:` constraints so a valid witness exists.",
                );
                let witness = AttackWitness {
                    attack_id: "ZK-AC4-UNSAT".to_string(),
                    attack_class: "ZkOverConstrainedUnsat".to_string(),
                    target_name: rep.target.clone(),
                    summary: rep.detail.clone(),
                    reexecuted_verified: true,
                    trace_steps: vec![format!(
                        "AC4 over F_{} proved `require:` system unsatisfiable (rows {:?})",
                        rep.prime, rep.unsat_row_indices
                    )],
                    recovered_secret: None,
                    observed_advantage: Some(1.0),
                    claimed_bound: Some(0.0),
                    goal: Some(AttackGoal::SoundnessBreak),
                    access_model: Some(AccessModel::StaticAudit),
                    queries: None,
                    data_bytes: None,
                    repair_recipe: vec![
                        "Fix the contradictory `require:` constraints so a valid witness exists."
                            .to_string(),
                    ],
                    diagnostic: diag.clone(),
                };
                analysis.witnesses.push(witness);
                analysis.diagnostics.push(diag);
                analysis.verdict = combine_verdict(analysis.verdict, OvenVerdict::Burnt);
            }
            "under_constrained" => {
                let diag = DiagnosticEnvelope::error(
                    "E_ZK_UNCONSTRAINED_WITNESS",
                    OvenVerdict::Burnt,
                    span,
                    format!("zk_tx `{}`: {}", rep.target, rep.detail),
                )
                .with_cause(BurnCause::AttackWitness)
                .with_repair(format!(
                    "Constrain free private witness variable(s) [{}] in `require:`.",
                    rep.free_vars.join(", ")
                ));
                let witness = AttackWitness {
                    attack_id: "ZK-AC4-UNDERCONSTRAINED".to_string(),
                    attack_class: "ZkUnderConstrained".to_string(),
                    target_name: rep.target.clone(),
                    summary: rep.detail.clone(),
                    reexecuted_verified: true,
                    trace_steps: vec![format!(
                        "AC4 over F_{} found distinct witnesses w1 != w2 for free vars [{}]",
                        rep.prime,
                        rep.free_vars.join(", ")
                    )],
                    recovered_secret: None,
                    observed_advantage: Some(1.0),
                    claimed_bound: Some(0.0),
                    goal: Some(AttackGoal::SoundnessBreak),
                    access_model: Some(AccessModel::StaticAudit),
                    queries: None,
                    data_bytes: None,
                    repair_recipe: vec![format!(
                        "Constrain free private witness variable(s) [{}] in `require:`.",
                        rep.free_vars.join(", ")
                    )],
                    diagnostic: diag.clone(),
                };
                analysis.witnesses.push(witness);
                analysis.diagnostics.push(diag);
                analysis.verdict = combine_verdict(analysis.verdict, OvenVerdict::Burnt);
            }
            "invalid_prime" => {
                let diag = DiagnosticEnvelope::error(
                    "E_ZK_INVALID_MODULUS",
                    OvenVerdict::Raw,
                    span,
                    format!("zk_tx `{}`: {}", rep.target, rep.detail),
                )
                .with_repair("Declare a prime field modulus p >= 2 (e.g., 2, 65537, BN254, BLS12-381).");
                analysis.diagnostics.push(diag);
                analysis.verdict = combine_verdict(analysis.verdict, OvenVerdict::Raw);
            }
            "unknown" => {
                let diag = DiagnosticEnvelope::warning(
                    "W_ATTACK_INCONCLUSIVE",
                    span,
                    format!("zk_tx `{}`: {}", rep.target, rep.detail),
                );
                analysis.diagnostics.push(diag);
            }
            _ => {}
        }
    }

    if !ir.zktx_items.is_empty() || !ac4_reports.is_empty() {
        let registry = DetectorRegistry::with_builtins();
        let zk_plugin_report =
            registry.run_filtered_many_with_options(ast, ir, Some("zk"), &[], Some(attack_opts));
        for f in &zk_plugin_report.findings {
            let (diag, is_error) = plugin_finding_to_diag(f);
            if is_error {
                let witness = AttackWitness {
                    attack_id: format!("ZK-{}", f.code),
                    attack_class: "ZkCircuitDefect".to_string(),
                    target_name: f.target.clone(),
                    summary: format!("[{}] {}", f.strategy_id, f.message),
                    reexecuted_verified: false,
                    trace_steps: vec![format!(
                        "ZK detector `{}` flagged `{}`: {}",
                        f.strategy_id, f.target, f.message
                    )],
                    recovered_secret: None,
                    observed_advantage: Some(1.0),
                    claimed_bound: Some(0.0),
                    goal: Some(AttackGoal::SoundnessBreak),
                    access_model: Some(AccessModel::StaticAudit),
                    queries: None,
                    data_bytes: None,
                    repair_recipe: f
                        .repair_hint
                        .iter()
                        .filter(|h| !h.is_empty())
                        .cloned()
                        .collect(),
                    diagnostic: diag.clone(),
                };
                analysis.witnesses.push(witness);
                analysis.verdict = combine_verdict(analysis.verdict, OvenVerdict::Burnt);
            }
            analysis.diagnostics.push(diag);
        }
    }
    ac4_reports
}

/// Extract optional `[target_name]` prefix from a `W_ATTACK_INCONCLUSIVE` diagnostic
/// and test whether it falls inside at least one declared claim's scope.
fn attack_inconclusive_in_scope(claims: &ClaimSet, d: &DiagnosticEnvelope) -> bool {
    if d.code != "W_ATTACK_INCONCLUSIVE" {
        return false;
    }
    if claims.claims.is_empty() {
        return true;
    }
    let target = d
        .message
        .strip_prefix('[')
        .and_then(|rest| rest.split_once(']'))
        .map(|(t, _)| t.trim())
        .filter(|t| !t.is_empty());
    let Some(target) = target else {
        // Global timeout or unscoped inconclusive diagnostic always applies.
        return true;
    };
    claims.claims.iter().any(|c| {
        c.scoped_targets
            .as_ref()
            .is_none_or(|targets| scope_matches_ident(targets, target))
    })
}

/// R5-VRD-04: High-severity security warnings that MUST prevent `✓ BAKED` / `◌ PROOFED`
/// and exit non-zero under `--strict`.
fn is_strict_blocking_security_warning(d: &DiagnosticEnvelope) -> bool {
    matches!(
        d.code.as_str(),
        "W_BROKEN_PRIMITIVE"
            | "W_SMALL_KEYSPACE"
            | "E_INFOFLOW_SECRET_LEAK"
            | "W_SCHEME_ROUNDTRIP_UNTESTABLE"
            | "W_ATTACK_INCONCLUSIVE"
    )
}

fn has_untyped_scheme_param(items: &[Spanned<TopDecl>]) -> bool {
    items.iter().any(|item| match &item.node {
        TopDecl::Scheme { body, .. } => body.iter().any(|member| match &member.node {
            TopDecl::Fn { params, .. } => params.iter().any(|p| p.ty.is_none()),
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => has_untyped_scheme_param(body),
            _ => false,
        }),
        TopDecl::Module { body, .. }
        | TopDecl::Algebra { body, .. }
        | TopDecl::Impl { body, .. } => has_untyped_scheme_param(body),
        _ => false,
    })
}

fn theorem_passes_for_coverage(
    thm: &proofoven_prover::TheoremProofReport,
    is_v3_certified: bool,
) -> bool {
    let passes = matches!(thm.verdict, OvenVerdict::Baked | OvenVerdict::Proofed)
        || (is_v3_certified && thm.verdict == OvenVerdict::Underbaked);
    let has_blocking_inconc =
        !is_v3_certified && thm.hops.iter().any(|h| h.status == HopStatus::Inconclusive);
    passes && thm.admit_count == 0 && !has_blocking_inconc
}

fn claim_expr_mentions_ident(expr: &Expr, target: &str) -> bool {
    match expr {
        Expr::Ident(id) => id == target,
        Expr::Realizes { proto, .. } => claim_expr_mentions_ident(&proto.node, target),
        Expr::Binary { lhs, rhs, .. } => {
            claim_expr_mentions_ident(&lhs.node, target)
                || claim_expr_mentions_ident(&rhs.node, target)
        }
        Expr::Call { callee, args, .. } => {
            claim_expr_mentions_ident(&callee.node, target)
                || args
                    .iter()
                    .any(|a| claim_expr_mentions_ident(&a.value.node, target))
        }
        Expr::Field { base, field } => {
            field == target || claim_expr_mentions_ident(&base.node, target)
        }
        _ => false,
    }
}

fn collect_ast_theorems_for_coverage<'a>(
    items: &'a [Spanned<TopDecl>],
    out: &mut Vec<(&'a str, Option<&'a Spanned<Expr>>, &'a [Spanned<ProofItem>])>,
) {
    for it in items {
        match &it.node {
            TopDecl::Theorem {
                name,
                headers,
                proof,
                ..
            }
            | TopDecl::Lemma {
                name,
                headers,
                proof,
                ..
            } => {
                out.push((name.as_str(), headers.claim.as_ref(), proof.as_slice()));
            }
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => collect_ast_theorems_for_coverage(body, out),
            _ => {}
        }
    }
}

fn target_covered_by_proved_theorem(
    ast: &SourceFile,
    prover_report: &ProverReport,
    v3_certified_indices: &BTreeSet<usize>,
    target_name: &str,
) -> bool {
    let mut ast_thms = Vec::new();
    collect_ast_theorems_for_coverage(&ast.items, &mut ast_thms);
    let mut used_report = vec![false; prover_report.theorems.len()];
    for (ast_name, claim_opt, proof) in ast_thms {
        let Some(report_idx) = prover_report
            .theorems
            .iter()
            .enumerate()
            .position(|(ri, rt)| !used_report[ri] && rt.theorem_name == ast_name)
        else {
            continue;
        };
        used_report[report_idx] = true;
        let thm_report = &prover_report.theorems[report_idx];
        if !theorem_passes_for_coverage(thm_report, v3_certified_indices.contains(&report_idx)) {
            continue;
        }
        let in_claim = claim_opt.is_some_and(|c| claim_expr_mentions_ident(&c.node, target_name));
        let mut endpoints = BTreeSet::new();
        let mut local_games = BTreeMap::new();
        collect_proof_item_games_and_refs(proof, &mut local_games, &mut endpoints);
        let in_endpoints = endpoints.iter().any(|e| {
            e == target_name || e.rsplit('.').next() == Some(target_name)
        });
        if in_claim || in_endpoints {
            return true;
        }
    }
    false
}

pub(crate) fn collect_uncovered_security_target_diags(
    ast: &SourceFile,
    ir: &TypedIr,
    prover_report: &ProverReport,
    v3_certified_indices: &BTreeSet<usize>,
    symbolic_proved_protos: &BTreeSet<&str>,
    symbolic_unknown_protos: &BTreeSet<&str>,
) -> (Vec<DiagnosticEnvelope>, bool) {
    let mut diags = Vec::new();
    let mut any_underbaked = false;
    for proto in &ir.proto_items {
        let has_security_header = proto.threat.is_some()
            || proto.realizes.is_some()
            || !proto.assuming.is_empty()
            || !proto.requires.is_empty();
        if !has_security_header {
            continue;
        }
        if protocol_covered_by_proved_theorem(
            ast,
            ir,
            prover_report,
            v3_certified_indices,
            &proto.name,
        ) {
            continue;
        }
        if symbolic_proved_protos.contains(proto.name.as_str()) {
            continue;
        }
        if symbolic_unknown_protos.contains(proto.name.as_str()) {
            any_underbaked = true;
            continue;
        }
        diags.push(
            DiagnosticEnvelope::error(
                "E_PROVER_EMPTY_PROOF",
                OvenVerdict::Underbaked,
                proto.span,
                format!(
                    "Protocol `{}` declares security headers (`threat`/`assuming`/`realizes`/`requires`) but has no covering proved theorem; cannot award PROOFED.",
                    proto.name
                ),
            )
            .with_cause(BurnCause::CapabilityGap)
            .with_repair(format!(
                "Add a `theorem` proving the security property of protocol `{}`.",
                proto.name
            )),
        );
        any_underbaked = true;
    }
    for z in &ir.zktx_items {
        if zktx_covered_by_proved_theorem(
            ast,
            ir,
            prover_report,
            v3_certified_indices,
            &z.name,
        ) {
            continue;
        }
        diags.push(
            DiagnosticEnvelope::error(
                "E_PROVER_EMPTY_PROOF",
                OvenVerdict::Underbaked,
                z.span,
                format!(
                    "ZK contract `zk_tx {}` has no covering proved soundness theorem; cannot award PROOFED.",
                    z.name
                ),
            )
            .with_cause(BurnCause::CapabilityGap)
            .with_repair(format!(
                "Add a soundness `theorem` for `zk_tx {}` or run `oven attack --pillar zk`.",
                z.name
            )),
        );
        any_underbaked = true;
    }
    (diags, any_underbaked)
}

fn protocol_covered_by_proved_theorem(
    ast: &SourceFile,
    _ir: &TypedIr,
    prover_report: &ProverReport,
    v3_certified_indices: &BTreeSet<usize>,
    proto_name: &str,
) -> bool {
    target_covered_by_proved_theorem(ast, prover_report, v3_certified_indices, proto_name)
}

fn zktx_covered_by_proved_theorem(
    ast: &SourceFile,
    _ir: &TypedIr,
    prover_report: &ProverReport,
    v3_certified_indices: &BTreeSet<usize>,
    zktx_name: &str,
) -> bool {
    target_covered_by_proved_theorem(ast, prover_report, v3_certified_indices, zktx_name)
}

pub fn cmd_bake(file: &Path, opts: &BakeOptions<'_>, cfg: &RenderConfig) -> i32 {
    let start = Instant::now();
    if !crate::common::validate_target_bits("bake", opts.target_bits, cfg) {
        return 1;
    }
    let attack_opts = match attack_options_for_seed(opts.seed) {
        Ok(o) => o,
        Err(e) => {
            emit_io_error("bake", &e, cfg);
            return 1;
        }
    };
    let requested_level = match opts.level {
        Some(l) => match parse_level(l) {
            Ok(lv) => Some(lv),
            Err(e) => {
                emit_io_error("bake", &e, cfg);
                return 1;
            }
        },
        None => None,
    };

    // Stage 1: Pre-Heat (Parse + level-enforced lower_and_check + Adequacy Gate + Plugin Schema)
    let mut loaded = match parse_and_lower_file_with_level(file, requested_level, cfg) {
        Ok(l) => l,
        Err(code) => return code,
    };
    loaded
        .diagnostics
        .extend(DetectorRegistry::validate_oven_plugins(&loaded.ast));
    loaded
        .diagnostics
        .extend(validate_claim_notion_resolution(&loaded.ast, &loaded.ir));
    loaded.diagnostics = dedup_diagnostics(loaded.diagnostics);
    let ir = &loaded.ir;
    let eff_level = ir.level;
    let stem = file
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("module");

    // Pillar 6.6: `--auto-resolve` (with L3 strict pinning gate) & `--suggest-primitives`
    let auto_wiring = if opts.auto_resolve {
        let wiring = crate::resolve::run_auto_resolve(
            &loaded.ast,
            eff_level,
            opts.strict,
            opts.quantum,
            false,
            &[],
        );
        if !wiring.diagnostics.is_empty() {
            let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
            let worst = worst_diagnostic_verdict(&wiring.diagnostics)
                .unwrap_or(OvenVerdict::Underbaked);
            let exit_code = worst.exit_code(opts.strict).max(1);
            if cfg.is_sarif() {
                cfg.print_json(&build_sarif(
                    "bake",
                    &loaded.path,
                    &loaded.source,
                    &wiring.diagnostics,
                ));
                return exit_code;
            }
            if cfg.is_json() {
                cfg.print_json(&serde_json::json!({
                    "ok": false,
                    "stage": "resolve",
                    "verdict": worst,
                    "exit_code": exit_code,
                    "file": loaded.path,
                    "level": level_name(eff_level),
                    "blake3_digest": ir.blake3_digest,
                    "elapsed_ms": elapsed_ms,
                    "auto_resolved": wiring.bindings,
                    "diagnostics": wiring.diagnostics,
                }));
                return exit_code;
            }
            let mut sections = vec![vec![
                format!("Target  {}", cfg.bold(&loaded.path)),
                format!(
                    "Level   {}  ·  BLAKE3: {}",
                    level_name(eff_level),
                    short_digest(&ir.blake3_digest)
                ),
                "Status  Pillar 6.6 `--auto-resolve` blocked.".to_string(),
            ]];
            let display_diags = sanitize_diags_for_display(&wiring.diagnostics, worst);
            sections.push(render_diagnostics(
                &loaded.path,
                &loaded.source,
                &display_diags,
                cfg,
            ));
            print!(
                "{}",
                render_card(
                    "ProofOven Bake — Auto-Resolve Gate",
                    &format!("{} [{:.0}ms]", cfg.verdict_badge(worst), elapsed_ms),
                    &sections,
                    cfg,
                    Some(cfg.verdict_border_rgb(worst))
                )
            );
            return exit_code;
        }
        if !cfg.is_json() && !cfg.is_sarif() && !cfg.quiet {
            for line in &wiring.banner_lines {
                eprintln!("{line}");
            }
        }
        Some(wiring)
    } else {
        None
    };

    let suggested_primitives = if opts.suggest_primitives {
        let res = crate::resolve::resolve_ast_full(
            &loaded.ast,
            false,
            opts.quantum,
            false,
            false,
            false,
        );
        Some(res.json.entries)
    } else {
        None
    };

    if opts.strict && matches!(eff_level, Level::L2 | Level::L3) {
        for d in &mut loaded.diagnostics {
            if d.code == "W_ADEQ_MISSING_PARTIES" {
                d.severity = Severity::Error;
                d.verdict_impact = OvenVerdict::Underbaked;
            }
        }
    }

    let allowed_key_reuse = loaded
        .diagnostics
        .iter()
        .any(|d| d.code == "W_TYPE_KEY_REUSE_ALLOWED");
    // R3-INV-01: Fold ALL Stage 1 `Severity::Error` diagnostics (including `Burnt` such as
    // `E_TYPE_NONCE_REUSE` and `BurntWeak`) via the worst-wins lattice so Stage 1 errors can
    // NEVER leak into `◌ PROOFED` / `✓ BAKED` (`rc=0`).
    let mut worst_loaded: Option<OvenVerdict> = None;
    for d in &loaded.diagnostics {
        if d.severity == Severity::Error {
            let impact = match d.verdict_impact {
                OvenVerdict::Baked
                | OvenVerdict::Proofed
                | OvenVerdict::NoClaims
                | OvenVerdict::ParBaked => OvenVerdict::Raw,
                other => other,
            };
            worst_loaded = Some(worst_loaded.map_or(impact, |cur| combine_verdict(cur, impact)));
        }
    }
    if worst_loaded.is_none() && allowed_key_reuse {
        worst_loaded = Some(OvenVerdict::Underbaked);
    }
    if let Some(worst) = worst_loaded
        && matches!(
            worst,
            OvenVerdict::Raw
                | OvenVerdict::Burnt
                | OvenVerdict::BurntWeak
                | OvenVerdict::Underbaked
        )
    {
        let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
        let exit_code = worst.exit_code(opts.strict);
        if cfg.is_sarif() {
            cfg.print_json(&build_sarif("bake", &loaded.path, &loaded.source, &loaded.diagnostics));
            return exit_code;
        }
        if cfg.is_json() {
            cfg.print_json(&serde_json::json!({
                "ok": false,
                "stage": "preheat",
                "verdict": worst,
                "exit_code": exit_code,
                "file": loaded.path,
                "level": level_name(eff_level),
                "blake3_digest": ir.blake3_digest,
                "elapsed_ms": elapsed_ms,
                "diagnostics": loaded.diagnostics,
            }));
            return exit_code;
        }
        let stage_msg = match worst {
            OvenVerdict::Raw => "Stage 1 (Pre-Heat) failed: syntax/type/static errors.",
            OvenVerdict::Burnt => {
                "Stage 1 (Pre-Heat) BURNT: static security error (e.g. nonce/one-time pad reuse)."
            }
            OvenVerdict::BurntWeak => {
                "Stage 1 (Pre-Heat) BURNT-WEAK: weak security parameter or legacy primitive error."
            }
            _ => "Stage 1 (Adequacy Gate) blocked: model inadequacy or missing assumptions.",
        };
        let mut sections = vec![vec![
            format!("Target  {}", cfg.bold(&loaded.path)),
            format!(
                "Level   {}  ·  BLAKE3: {}",
                level_name(eff_level),
                short_digest(&ir.blake3_digest)
            ),
            format!("Status  {stage_msg}"),
        ]];
        let display_diags = sanitize_diags_for_display(&loaded.diagnostics, worst);
        sections.push(render_diagnostics(
            &loaded.path,
            &loaded.source,
            &display_diags,
            cfg,
        ));
        print!(
            "{}",
            render_card(
                "ProofOven Bake",
                &format!("{} [{:.0}ms]", cfg.verdict_badge(worst), elapsed_ms),
                &sections,
                cfg,
                Some(cfg.verdict_border_rgb(worst))
            )
        );
        return exit_code;
    }

    // Fast Owl-style information-flow pre-pass + optional CEGIS simulator synthesis
    let infoflow_report: InfoFlowReport = check_infoflow(&loaded.ast, ir);
    let infoflow_diags: Vec<DiagnosticEnvelope> = infoflow_report
        .findings
        .iter()
        .map(|f| {
            let msg = format!(
                "[protocol `{}`] secret `{}` flows to sink `{}`: {} (hint: {})",
                f.protocol, f.variable, f.sink, f.message, f.repair_hint
            );
            if f.code == "E_INFOFLOW_SECRET_LEAK" {
                DiagnosticEnvelope::error(&f.code, OvenVerdict::Underbaked, f.span, msg)
                    .with_cause(BurnCause::SecretEscape)
                    .with_repair(f.repair_hint.clone())
            } else {
                DiagnosticEnvelope::warning(&f.code, f.span, msg)
            }
        })
        .collect();
    let synthesized_sims: Vec<CegisResult> = if opts.synthesize_sim {
        synthesize_simulator(&loaded.ast, ir, None)
    } else {
        Vec::new()
    };

    // AUD-ROB-1: Resolve manifest budgets (`falsify_budget_secs`, `max_steps`, `exec.property_trials`) for `oven bake`.
    let (falsify_budget_secs, manifest_max_steps, manifest_property_trials) =
        discover_bake_budgets(file);
    let eff_property_trials = opts.property_trials.or(manifest_property_trials);
    let auto_using: &[String] = auto_wiring
        .as_ref()
        .map_or(&[], |w| w.using_args.as_slice());

    // Stage 2: L1 Falsifier & Cryptanalysis (Claim-Gated) with manifest wall-clock budget
    let mut analysis = run_l1_falsifier_with_budget(ir, attack_opts, falsify_budget_secs);
    inject_legacy_primitive_protocol_witnesses(&loaded.ast, ir, &mut analysis, opts.strict);
    // Wave W5: Reference Symbolic Protocol Engines (`tamarin 1.12.0` + `proverif 2.05` + native replay).
    let (sym_sel, sym_explicit, sym_label) = match parse_engine_selection(opts.engine) {
        Ok(v) => v,
        Err(e) => {
            emit_io_error("bake", &e, cfg);
            return 1;
        }
    };
    let symbolic_pass = run_symbolic_engines_for_file(
        &loaded.ast,
        ir,
        sym_sel,
        sym_explicit,
        opts.shadow,
        &sym_label,
        true,
    );
    if let Some(ref sp) = symbolic_pass {
        let (sw, sd) = symbolic_results_to_witnesses(sp, Some(ir), sym_explicit);
        if !sw.is_empty() {
            analysis.verdict = combine_verdict(analysis.verdict, OvenVerdict::Burnt);
            analysis.witnesses.extend(sw);
        }
        for d in &sd {
            if d.severity == Severity::Error {
                analysis.verdict = combine_verdict(analysis.verdict, d.verdict_impact);
            }
        }
        analysis.diagnostics.extend(sd);
    }
    // R3-BRG-09: Execute declared user `detector` / `attack_model` plugins during `bake`.
    run_user_plugins_for_bake(&loaded.ast, ir, attack_opts, &mut analysis);
    // DEEP-SLV-05: Execute AC4 / ZK circuit detectors on every `zk_tx` / `@circuit` in `bake`.
    let _zk_ac4_reports = run_zk_bake_checks(&loaded.ast, ir, attack_opts, &mut analysis);

    // R5-VRD-03: Execute declared inline `test` / `property` blocks during `oven bake`.
    let inline_test_diags = run_inline_tests_for_bake(
        &loaded.ast,
        file,
        manifest_max_steps,
        opts.seed,
        eff_property_trials,
        auto_using,
    );
    let has_inline_test_failure = inline_test_diags
        .iter()
        .any(|d| d.severity == Severity::Error);
    if !inline_test_diags.is_empty() {
        for d in &inline_test_diags {
            if d.severity == Severity::Error {
                analysis.verdict = combine_verdict(analysis.verdict, d.verdict_impact);
            }
        }
        analysis.diagnostics.extend(inline_test_diags);
    }

    // Spec 13 Step 3 / Wave 4 Stage B: L1+ Scheme Auto-Correctness Falsifier Integration.
    // Runs randomized strict-equality round-trip checks on concrete testable schemes;
    // skips abstract proof-only schemes (e.g. `G.Elem` in `elgamal_ind_cpa_v3.oven`) cleanly.
    // RT-BAKE-02: Forward `--seed` (including `os`/`random`) into scheme auto-property checks
    // as well as inline tests, and report the actual resolved seed in `property_seed_notice`.
    let (roundtrip_diags, roundtrip_witnesses, property_seed_notice) =
        run_scheme_roundtrip_checks_for_bake(
            &loaded.ast,
            ir,
            file,
            &loaded.path,
            manifest_max_steps,
            opts.seed,
            eff_property_trials,
            auto_using,
        );

    let claims = extract_security_claims(&loaded.ast, ir);

    // Phase 11 Step 7 (Wave 7): L3 scheme correctness gate (`E_L3_ADMIT_FORBIDDEN`).
    let l3_correct = crate::scheme_correct::l3_bake_gate(
        ir,
        eff_level,
        opts.no_lean,
        opts.certify_lean,
        opts.certify_both,
        opts.strict,
        &mut analysis.diagnostics,
        &mut analysis.verdict,
    );

    // Case A — Zero security claims in file -> `OvenVerdict::NoClaims` (unless a scheme failed
    // concrete round-trip correctness, an inline test failed, an unconditional
    // broken-primitive/plugin/ZK error fired, or L1 falsification was INCONCLUSIVE).
    // Claim-gated cipher execution witnesses (`BRK-19`/`20`/`21`/`22`/`25`/`BRK-ECB`)
    // MUST stay in Case A as `W_UNCLAIMED_ATTACK_FOUND` when `claims.claims.is_empty()`!
    let has_stage2_hard_error = has_inline_test_failure
        || analysis.diagnostics.iter().any(|d| {
            d.severity == Severity::Error
                && (d.code == "E_BROKEN_PRIMITIVE"
                    || d.code == "E_LEGACY_PRIMITIVE_WEAK"
                    || d.code == "E_SCHEME_ROUNDTRIP_FAILED"
                    || matches!(
                        d.code.as_str(),
                        "E_ENGINE_DISAGREEMENT" | "E_ENGINE_REPLAY_FAILED"
                    )
                    || (d.code == "E_ENGINE_UNAVAILABLE" && sym_explicit)
                    || (sym_explicit
                        && sym_sel == EngineSelection::Native
                        && d.code == "E_CA_ATTACK_VERIFIED"
                        && d.message.contains("[EXPERIMENTAL-NATIVE-MSR]"))
                    || d.code
                        .strip_prefix("E_")
                        .is_some_and(|rest| rest.starts_with("ZK_") || rest.starts_with("POLICY_")))
        })
        || symbolic_pass
            .as_ref()
            .is_some_and(|sp| sp.model_illformed && sym_explicit)
        || analysis.witnesses.iter().any(|w| {
            w.diagnostic.severity == Severity::Error
                && (is_protocol_reduction_or_legacy_witness(w)
                    || (sym_explicit
                        && sym_sel == EngineSelection::Native
                        && w.attack_id.starts_with("SYM-NATIVE-MSR-")
                        && w.diagnostic.code == "E_CA_ATTACK_VERIFIED"))
        });
    let has_attack_inconclusive = analysis
        .diagnostics
        .iter()
        .any(|d| d.code == "W_ATTACK_INCONCLUSIVE");
    if claims.claims.is_empty()
        && roundtrip_witnesses.is_empty()
        && l3_correct.accepted()
        && !has_stage2_hard_error
    {
        let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
        let mut all_diags = loaded.diagnostics.clone();
        all_diags.extend(infoflow_diags.clone());
        all_diags.extend(roundtrip_diags.clone());
        let mut stage2_diags = analysis.diagnostics.clone();
        // Match Case B (`gate_analysis_against_claims`): unclaimed witnesses are demoted to
        // `W_UNCLAIMED_ATTACK_FOUND` warnings, so remove their raw `Severity::Error` entries.
        strip_witness_error_diags(&mut stage2_diags, &analysis.witnesses);
        all_diags.extend(stage2_diags);
        let has_infoflow_error = infoflow_diags
            .iter()
            .any(|d| d.severity == Severity::Error);
        let has_case_a_error = all_diags.iter().any(|d| d.severity == Severity::Error);
        let has_untestable_user_scheme = !crate::scheme_correct::is_embedded_self_hosted_stdlib(ir)
            && roundtrip_diags
                .iter()
                .any(|d| d.code == "W_SCHEME_ROUNDTRIP_UNTESTABLE")
            && has_untyped_scheme_param(&loaded.ast.items);
        if !has_attack_inconclusive
            && !has_infoflow_error
            && !has_case_a_error
            && !has_untestable_user_scheme
        {
            all_diags.push(
                DiagnosticEnvelope::warning(
                    "W_BAKE_NO_CLAIMS",
                    Span::default(),
                    "No security claims found to bake (no theorem/lemma claim, protocol with security headers, or zk_tx contract).",
                )
                .with_repair(
                    "Declare a `theorem` / `lemma` with a security claim (for example `claim: S is IND_CPA`), a `protocol` with security headers (`threat`, `realizes`, `assuming`, `requires`), or a `zk_tx` contract.",
                )
                .with_repair(format!(
                    "Run `oven attack {}` to inspect full cryptanalysis witnesses.",
                    loaded.path
                )),
            );
        }
        for w in &analysis.witnesses {
            all_diags.push(format_unclaimed_witness_warning(w, &loaded.path));
        }
        let all_diags = dedup_diagnostics(all_diags);

        // S17-A-07, RT-W14-22 & R5-VRD-04: `W_ATTACK_INCONCLUSIVE`, untestable user schemes
        // with untyped parameters, and any `Severity::Error` (including `E_INFOFLOW_SECRET_LEAK`)
        // must NEVER exit 0 with `○ NO CLAIMS`.
        let strict_warn_blocked = opts.strict
            && all_diags
                .iter()
                .any(is_strict_blocking_security_warning);
        let base_verdict = if has_attack_inconclusive
            || has_infoflow_error
            || has_untestable_user_scheme
            || strict_warn_blocked
        {
            OvenVerdict::Underbaked
        } else {
            OvenVerdict::NoClaims
        };
        let final_verdict = fold_error_verdict(base_verdict, &all_diags);
        let sym_exit_override = symbolic_pass.as_ref().and_then(|sp| {
            if sp.disagreement_or_replay_failed {
                Some(6)
            } else if sp.unavailable && sym_explicit {
                Some(3)
            } else if sp.model_illformed && sym_explicit {
                Some(1)
            } else {
                None
            }
        });
        let exit_code = sym_exit_override.unwrap_or_else(|| final_verdict.exit_code(opts.strict));
        let sym_exit6 = if exit_code == 6 {
            symbolic_pass.as_ref().map(symbolic_exit6_label)
        } else {
            None
        };
        reconcile_horizon_label(
            &mut analysis.horizon,
            final_verdict,
            has_attack_inconclusive,
            !analysis.witnesses.is_empty()
                || all_diags.iter().any(|d| d.severity == Severity::Error),
        );
        if let Some(lbl) = sym_exit6 {
            analysis.horizon.verdict_label = lbl.to_string();
        } else if exit_code == 3 && symbolic_pass.as_ref().is_some_and(|sp| sp.unavailable) {
            analysis.horizon.verdict_label = "ENGINE UNAVAILABLE".to_string();
        }

        let (nc_lean, nc_cert) = crate::scheme_correct::apply_correctness_artifacts(
            &l3_correct,
            true,
            stem,
            opts.emit_cert,
            opts.export_lean,
            None,
            None,
        );

        if cfg.is_sarif() {
            cfg.print_json(&build_sarif("bake", &loaded.path, &loaded.source, &all_diags));
            return exit_code;
        }
        let error_diags: Vec<_> = all_diags
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .cloned()
            .collect();
        let has_case_a_errors = !error_diags.is_empty();
        if cfg.is_json() {
            let json_verdict = match sym_exit6 {
                Some(lbl) => serde_json::Value::String(lbl.to_string()),
                None => serde_json::to_value(final_verdict).unwrap_or(serde_json::Value::Null),
            };
            cfg.print_json(&serde_json::json!({
                "ok": exit_code == 0,
                "stage": if sym_exit6.is_some() {
                    "symbolic_engines"
                } else if has_infoflow_error {
                    "infoflow"
                } else if has_attack_inconclusive {
                    "falsifier"
                } else {
                    "no_claims"
                },
                "verdict": json_verdict,
                "reason_class": if has_attack_inconclusive { serde_json::Value::String("INCONCLUSIVE".to_string()) } else { serde_json::Value::Null },
                "certification_backend": "Uncertified",
                "uncertified_reason": if has_infoflow_error {
                    "information-flow secret leak(s) detected"
                } else if has_attack_inconclusive {
                    "UNKNOWN (INCONCLUSIVE): Stage 2 attack probe hit a budget/step limit"
                } else if has_case_a_errors {
                    "blocking error diagnostic(s) detected"
                } else if has_untestable_user_scheme {
                    "user-defined scheme has untyped parameters and cannot be auto-tested for round-trip correctness"
                } else if strict_warn_blocked {
                    "high-severity security warning blocked under --strict"
                } else {
                    "no security claims (no theorem/lemma claim, protocol with security headers, or zk_tx contract) found to bake"
                },
                "exit_code": exit_code,
                "strict": opts.strict,
                "file": loaded.path,
                "level": level_name(eff_level),
                "blake3_digest": ir.blake3_digest,
                "proof_pure_digest": ir.proof_pure_digest,
                "open_admits": 0,
                "elapsed_ms": elapsed_ms,
                "checked_default_notions": claims.checked_default_notions,
                "unclaimed_witnesses": analysis.witnesses,
                "scheme_correctness": l3_correct.to_json(),
                "exported_lean": nc_lean,
                "emitted_cert": nc_cert,
                "diagnostics": all_diags,
                "infoflow": infoflow_report,
                "symbolic_engines": symbolic_pass,
                "horizon": analysis.horizon,
                "auto_resolved": auto_wiring.as_ref().map(|w| &w.bindings),
                "suggested_primitives": suggested_primitives,
                "property_seed_notice": property_seed_notice,
            }));
            return exit_code;
        }

        let header = vec![
            format!(
                "Target   {}  ·  Level: {}",
                cfg.bold(&loaded.path),
                level_name(eff_level)
            ),
            format!(
                "Digest   IR {}  ·  Proof-Pure {}",
                cfg.cyan(short_digest(&ir.blake3_digest)),
                cfg.dim(short_digest(&ir.proof_pure_digest))
            ),
            if has_infoflow_error {
                "Status   Blocked by information-flow secret leak(s).".to_string()
            } else if has_attack_inconclusive {
                "Status   UNKNOWN (INCONCLUSIVE): attack stage hit a budget/evaluator limit; cannot exit clean.".to_string()
            } else if has_case_a_errors {
                format!(
                    "Status   Blocked by {} error diagnostic(s).",
                    error_diags.len()
                )
            } else if has_untestable_user_scheme {
                "Status   User-defined scheme has untyped parameters (W_SCHEME_ROUNDTRIP_UNTESTABLE).".to_string()
            } else if strict_warn_blocked {
                "Status   Blocked under --strict due to high-severity security warning(s).".to_string()
            } else {
                format!(
                    "Status   No security claims found to bake ({} unclaimed cryptanalysis witness(es) noted as warnings).",
                    analysis.witnesses.len()
                )
            },
            if has_infoflow_error {
                "Hint     Fix the information-flow secret leak(s) below, or declare a `theorem` proving simulator security (`CoreV3Sim`).".to_string()
            } else {
                format!(
                    "Hint     Run `oven attack {}` for full cryptanalysis, or declare a `theorem` claim (for example `claim: S is IND_CPA`) or a protocol with security headers.",
                    loaded.path
                )
            },
        ];
        let mut sections = vec![header];
        if let Some(ref w) = auto_wiring
            && !w.banner_lines.is_empty()
        {
            let mut asec = vec![cfg.cyan("Auto-Resolved Stub Bindings (Pillar 6.6)")];
            for b in &w.banner_lines {
                asec.push(format!("  {b}"));
            }
            sections.push(asec);
        }
        if let Some(ref entries) = suggested_primitives
            && !entries.is_empty()
        {
            let mut ssec = vec![cfg.bold("Suggested Primitives (Pillar 6.6)")];
            for entry_lines in crate::resolve::format_resolve_sections(entries, cfg) {
                ssec.extend(entry_lines);
            }
            sections.push(ssec);
        }
        if !error_diags.is_empty() {
            let mut esec = vec![cfg.crimson("Diagnostics")];
            let display_errors = sanitize_diags_for_display(&error_diags, final_verdict);
            esec.extend(render_diagnostics_exit6_aware(
                &loaded.path,
                &loaded.source,
                &display_errors,
                cfg,
            ));
            sections.push(esec);
        }
        let warnings: Vec<_> = all_diags
            .iter()
            .filter(|d| d.severity == Severity::Warning)
            .cloned()
            .collect();
        if !warnings.is_empty() && !cfg.quiet {
            let mut wsec = vec![cfg.amber("Warnings")];
            let display_warnings = sanitize_diags_for_display(&warnings, final_verdict);
            wsec.extend(render_diagnostics(&loaded.path, &loaded.source, &display_warnings, cfg));
            sections.push(wsec);
        }
        if let Some(ref notice) = property_seed_notice {
            sections.push(vec![format!("Seed     {notice}")]);
        }
        if let Some(ref sp) = symbolic_pass {
            sections.push(format_symbolic_engine_lines(sp, cfg));
        }
        sections.push(format_horizon_lines(&analysis.horizon, cfg));
        let sym_exit6_title = sym_exit6.map(|lbl| format!("ProofOven Bake — {lbl}"));
        let card_title = if let Some(ref t) = sym_exit6_title {
            t.as_str()
        } else if has_infoflow_error {
            "ProofOven Bake — Information-Flow Leak"
        } else if has_attack_inconclusive {
            "ProofOven Bake — UNKNOWN (INCONCLUSIVE)"
        } else if has_case_a_errors {
            match final_verdict {
                OvenVerdict::Burnt => "ProofOven Bake — Burnt",
                OvenVerdict::Raw => "ProofOven Bake — Static Error",
                _ => "ProofOven Bake — Underbaked",
            }
        } else if has_untestable_user_scheme {
            "ProofOven Bake — Untestable Scheme"
        } else if strict_warn_blocked {
            "ProofOven Bake — Strict Security Gate"
        } else {
            "ProofOven Bake — No Security Claims"
        };
        let card_badge = if let Some(lbl) = sym_exit6 {
            format!("{lbl} [{:.0}ms]", elapsed_ms)
        } else if has_attack_inconclusive {
            format!("UNKNOWN (INCONCLUSIVE) [{:.0}ms]", elapsed_ms)
        } else {
            format!("{} [{:.0}ms]", cfg.verdict_badge(final_verdict), elapsed_ms)
        };
        print!(
            "{}",
            render_card(
                card_title,
                &card_badge,
                &sections,
                cfg,
                Some(cfg.verdict_border_rgb(final_verdict)),
            )
        );
        return exit_code;
    }

    // Case B — Claims exist: filter cipher execution witnesses against stated claims
    gate_analysis_against_claims(&claims, &loaded.path, &mut analysis);

    // Concrete scheme round-trip correctness failures unconditionally burn (never claim-gated).
    if !roundtrip_witnesses.is_empty() {
        analysis.witnesses.extend(roundtrip_witnesses);
        analysis.diagnostics.extend(roundtrip_diags.clone());
        analysis.verdict = combine_verdict(analysis.verdict, OvenVerdict::Burnt);
    }

    let has_burnt = analysis.verdict == OvenVerdict::Burnt
        || analysis
            .witnesses
            .iter()
            .any(|w| w.diagnostic.verdict_impact == OvenVerdict::Burnt);

    if has_burnt
        || has_inline_test_failure
        || analysis.verdict == OvenVerdict::Raw
        || analysis.verdict == OvenVerdict::BurntWeak
        || analysis.verdict == OvenVerdict::Underbaked
    {
        let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
        let final_verdict = if has_inline_test_failure || analysis.verdict == OvenVerdict::Raw {
            combine_verdict(
                OvenVerdict::Raw,
                if has_burnt {
                    OvenVerdict::Burnt
                } else {
                    analysis.verdict
                },
            )
        } else if has_burnt {
            OvenVerdict::Burnt
        } else {
            analysis.verdict
        };
        let final_verdict = fold_error_verdict(final_verdict, &analysis.diagnostics);
        let sym_exit_override = symbolic_pass.as_ref().and_then(|sp| {
            if sp.disagreement_or_replay_failed {
                Some(6)
            } else if sp.unavailable && sym_explicit {
                Some(3)
            } else if sp.model_illformed && sym_explicit {
                Some(1)
            } else {
                None
            }
        });
        let exit_code = sym_exit_override.unwrap_or_else(|| final_verdict.exit_code(opts.strict));
        let sym_exit6 = if exit_code == 6 {
            symbolic_pass.as_ref().map(symbolic_exit6_label)
        } else {
            None
        };
        reconcile_horizon_label(
            &mut analysis.horizon,
            final_verdict,
            analysis
                .diagnostics
                .iter()
                .any(|d| d.code == "W_ATTACK_INCONCLUSIVE"),
            !analysis.witnesses.is_empty()
                || has_inline_test_failure
                || analysis
                    .diagnostics
                    .iter()
                    .any(|d| d.severity == Severity::Error),
        );
        if let Some(lbl) = sym_exit6 {
            analysis.horizon.verdict_label = lbl.to_string();
        } else if exit_code == 3 && symbolic_pass.as_ref().is_some_and(|sp| sp.unavailable) {
            analysis.horizon.verdict_label = "ENGINE UNAVAILABLE".to_string();
        }
        if cfg.is_sarif() {
            let mut all_diags = loaded.diagnostics.clone();
            all_diags.extend(infoflow_diags.clone());
            all_diags.extend(analysis.diagnostics.clone());
            let all_diags = dedup_diagnostics(all_diags);
            cfg.print_json(&build_sarif("bake", &loaded.path, &loaded.source, &all_diags));
            return exit_code;
        }
        if cfg.is_json() {
            let mut all_diags = loaded.diagnostics.clone();
            all_diags.extend(infoflow_diags.clone());
            all_diags.extend(analysis.diagnostics.clone());
            let all_diags = dedup_diagnostics(all_diags);
            let json_verdict = match sym_exit6 {
                Some(lbl) => serde_json::Value::String(lbl.to_string()),
                None => serde_json::to_value(final_verdict).unwrap_or(serde_json::Value::Null),
            };
            cfg.print_json(&serde_json::json!({
                "ok": false,
                "stage": if sym_exit6.is_some() { "symbolic_engines" } else { "falsifier" },
                "verdict": json_verdict,
                "exit_code": exit_code,
                "file": loaded.path,
                "level": level_name(eff_level),
                "blake3_digest": ir.blake3_digest,
                "proof_pure_digest": ir.proof_pure_digest,
                "elapsed_ms": elapsed_ms,
                "checked_default_notions": claims.checked_default_notions,
                "scheme_correctness": l3_correct.to_json(),
                "diagnostics": all_diags,
                "infoflow": infoflow_report,
                "symbolic_engines": symbolic_pass,
                "synthesized_simulators": synthesized_sims,
                "report": analysis,
            }));
            return exit_code;
        }
        if !claims.checked_default_notions.is_empty() {
            let nsec: Vec<String> = claims
                .checked_default_notions
                .iter()
                .map(|n| format!("Claims  {n}"))
                .collect();
            print!(
                "{}",
                render_card(
                    "ProofOven Bake — Default Scheme Notions",
                    &format!("{} notion(s)", claims.checked_default_notions.len()),
                    &[nsec],
                    cfg,
                    Some((148, 163, 184)),
                )
            );
        }
        let mut display_analysis = analysis.clone();
        let mut merged_diags = loaded.diagnostics.clone();
        merged_diags.extend(infoflow_diags.clone());
        merged_diags.extend(analysis.diagnostics.clone());
        display_analysis.diagnostics = dedup_diagnostics(merged_diags);
        if let Some(lbl) = sym_exit6 {
            let mut sections = vec![vec![
                format!("Target   {}", cfg.bold(&loaded.path)),
                format!("Verdict  {}", cfg.crimson(lbl)),
                format!(
                    "Status   Reference symbolic engines did not confirm a verified attack or proof ({lbl})."
                ),
            ]];
            let errs: Vec<_> = display_analysis
                .diagnostics
                .iter()
                .filter(|d| d.severity == Severity::Error)
                .cloned()
                .collect();
            if !errs.is_empty() {
                let mut esec = vec![cfg.crimson("Diagnostics")];
                let display_errs = sanitize_diags_for_display(&errs, OvenVerdict::Underbaked);
                esec.extend(render_diagnostics_exit6_aware(&loaded.path, &loaded.source, &display_errs, cfg));
                sections.push(esec);
            }
            if let Some(ref sp) = symbolic_pass {
                sections.push(format_symbolic_engine_lines(sp, cfg));
            }
            sections.push(format_horizon_lines(&display_analysis.horizon, cfg));
            print!(
                "{}",
                render_card(
                    &format!("ProofOven Bake — {lbl}"),
                    &format!("{lbl} [{:.0}ms]", elapsed_ms),
                    &sections,
                    cfg,
                    Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
                )
            );
            if !display_analysis.witnesses.is_empty() {
                print!(
                    "{}",
                    render_burnt_card(
                        "ProofOven Bake — Additional Witness Forensics",
                        &loaded.path,
                        &loaded.source,
                        &display_analysis,
                        elapsed_ms,
                        cfg,
                    )
                );
            }
        } else if exit_code == 3 && symbolic_pass.as_ref().is_some_and(|sp| sp.unavailable) {
            let mut sections = vec![vec![
                format!("Target   {}", cfg.bold(&loaded.path)),
                format!("Verdict  {}", cfg.amber("ENGINE UNAVAILABLE")),
                "Status   Required symbolic protocol engine is unavailable (no silent fallback)."
                    .to_string(),
            ]];
            let errs: Vec<_> = display_analysis
                .diagnostics
                .iter()
                .filter(|d| d.severity == Severity::Error)
                .cloned()
                .collect();
            if !errs.is_empty() {
                let mut esec = vec![cfg.crimson("Diagnostics")];
                let display_errs = sanitize_diags_for_display(&errs, OvenVerdict::Underbaked);
                esec.extend(render_diagnostics_exit6_aware(
                    &loaded.path,
                    &loaded.source,
                    &display_errs,
                    cfg,
                ));
                sections.push(esec);
            }
            if let Some(ref sp) = symbolic_pass {
                sections.push(format_symbolic_engine_lines(sp, cfg));
            }
            sections.push(format_horizon_lines(&display_analysis.horizon, cfg));
            print!(
                "{}",
                render_card(
                    "ProofOven Bake — ENGINE UNAVAILABLE",
                    &format!("ENGINE UNAVAILABLE [{:.0}ms]", elapsed_ms),
                    &sections,
                    cfg,
                    Some((245, 194, 66)),
                )
            );
        } else {
            print!(
                "{}",
                render_burnt_card(
                    "ProofOven Bake — Burnt Forensics",
                    &loaded.path,
                    &loaded.source,
                    &display_analysis,
                    elapsed_ms,
                    cfg,
                )
            );
            if let Some(ref sp) = symbolic_pass {
                let ssec = format_symbolic_engine_lines(sp, cfg);
                let (sym_badge, sym_rgb) = if sp.disagreement_or_replay_failed {
                    (
                        symbolic_exit6_label(sp).to_string(),
                        cfg.verdict_border_rgb(OvenVerdict::Burnt),
                    )
                } else if sp.model_illformed {
                    (
                        "MODEL ILLFORMED".to_string(),
                        cfg.verdict_border_rgb(OvenVerdict::Raw),
                    )
                } else if sp.unavailable {
                    ("ENGINE UNAVAILABLE".to_string(), (245, 194, 66))
                } else if !sp.native_reports.is_empty() {
                    (
                        format!("{} native [EXPERIMENTAL]", sp.native_reports.len()),
                        (245, 194, 66),
                    )
                } else {
                    (
                        format!("{} result(s)", sp.results.len()),
                        (125, 211, 252),
                    )
                };
                print!(
                    "{}",
                    render_card(
                        "ProofOven Symbolic Protocol Engines",
                        &sym_badge,
                        &[ssec],
                        cfg,
                        Some(sym_rgb),
                    )
                );
            }
        }
        if !synthesized_sims.is_empty() {
            let ssec = format_synthesized_sim_lines(&synthesized_sims, cfg);
            print!(
                "{}",
                render_card(
                    "ProofOven CEGIS Simulator Synthesis",
                    &format!("{} simulator(s)", synthesized_sims.len()),
                    &[ssec],
                    cfg,
                    Some((125, 211, 252)),
                )
            );
        }
        return exit_code;
    }

    // Stage 3: Game-Hop Prover & Bound Algebra
    // Spec 15 F6: enforce full L3 rules whenever effective level (file or `--level L3`) is L3.
    let prover_cfg = ProverConfig {
        target_bits: opts.target_bits,
        target_bits_explicit: opts.target_bits_explicit,
        metric: opts.metric,
        quantum: opts.quantum,
        strict_l3: eff_level == Level::L3,
        cli_strict: opts.strict,
    };
    let mut prover_report = prove_ir(ir, &prover_cfg);
    let mut final_verdict = combine_verdict(
        if analysis.verdict == OvenVerdict::ParBaked {
            OvenVerdict::ParBaked
        } else {
            OvenVerdict::Baked
        },
        prover_report.verdict,
    );
    // RT-W14-04: Fold Stage 3 `Severity::Error` diagnostics into `final_verdict`.
    final_verdict = fold_error_verdict(final_verdict, &prover_report.diagnostics);
    let mut all_diags = loaded.diagnostics.clone();
    all_diags.extend(infoflow_diags.clone());
    all_diags.extend(roundtrip_diags.clone());
    all_diags.extend(analysis.diagnostics.clone());
    all_diags.extend(prover_report.diagnostics.clone());
    all_diags = dedup_diagnostics(all_diags);

    // S17-A-07 & Opus:RT-4-1: In-scope (or global) W_ATTACK_INCONCLUSIVE AND any symbolic
    // `Unknown` on an explicit engine run or protocol with security headers must never allow
    // `◌ PROOFED` / `PAR-BAKED` / `✓ BAKED` (`rc=0`), even when unrelated theorems exist.
    let has_in_scope_attack_inconclusive = analysis
        .diagnostics
        .iter()
        .any(|d| attack_inconclusive_in_scope(&claims, d));
    let has_symbolic_unknown_in_file = symbolic_pass.as_ref().is_some_and(|sp| {
        sp.results.iter().any(|r| {
            r.verdict == EngineVerdictKind::Unknown
                && (sym_explicit
                    || protocol_has_security_header(ir, &r.protocol_name)
                    || r.notes
                        .iter()
                        .any(|n| n.starts_with("symbolic lowering failed:")))
        })
    });
    let has_native_inconclusive = sym_sel == EngineSelection::Native
        && symbolic_pass.as_ref().is_some_and(|sp| {
            sp.native_reports.iter().any(|nr| {
                matches!(nr.overall_verdict, MsrVerdict::BudgetExhausted { .. })
                    || nr.property_results
                        .iter()
                        .any(|(_, v)| matches!(v, MsrVerdict::BudgetExhausted { .. }))
            })
        });
    if has_in_scope_attack_inconclusive
        || has_native_inconclusive
        || has_symbolic_unknown_in_file
    {
        final_verdict = combine_verdict(final_verdict, OvenVerdict::Underbaked);
    }

    // S17-A-06 / GW5 FAM-05 (Kimi:RT-1-25, Kimi:RT-1-41, Opus:RT-1-9): Whenever Stage 4 V3
    // semantic certification will NOT run (because `--no-certify`, `eff_level != L3`, or
    // `--cert-v2`), every theorem targeting V3 or carrying a `HopStatus::Inconclusive` hop
    // was NOT verified — downgrade theorem & overall verdict to `Underbaked` with
    // `E_PROVER_UNCHECKED_TACTIC`.
    let theorem_has_inconclusive_hop = |thm: &proofoven_prover::TheoremProofReport| -> bool {
        thm.hops.iter().any(|h| h.status == HopStatus::Inconclusive)
    };
    let theorem_defers_to_v3 = |thm: &proofoven_prover::TheoremProofReport| -> bool {
        theorem_targets_v3(thm) || theorem_has_inconclusive_hop(thm)
    };
    let v3_stage4_skipped = opts.no_certify || eff_level != Level::L3 || opts.cert_v2;
    if v3_stage4_skipped && prover_report.theorems.iter().any(theorem_defers_to_v3) {
        let skip_reason = if opts.no_certify {
            "skipped by `--no-certify`".to_string()
        } else if eff_level != Level::L3 {
            format!(
                "disabled below level L3 (current level {})",
                level_name(eff_level)
            )
        } else {
            "skipped by `--cert-v2`".to_string()
        };
        let skip_repair = if opts.no_certify {
            "Remove `--no-certify` (or pass `--certify-both`) so Stage 4 CoreV3 verifies the deferred hops."
        } else if eff_level != Level::L3 {
            "Raise the file to `level L3` (or pass `--level L3`) so Stage 4 CoreV3 verifies the deferred hops."
        } else {
            "Remove `--cert-v2` so Stage 4 CoreV3 verifies the deferred hops."
        };
        for thm in &mut prover_report.theorems {
            if theorem_defers_to_v3(thm) {
                if theorem_targets_v3(thm) {
                    for hop in &mut thm.hops {
                        if hop.status == HopStatus::Verified {
                            hop.status = HopStatus::Inconclusive;
                        }
                    }
                }
                thm.verdict = combine_verdict(thm.verdict, OvenVerdict::Underbaked);
                if let Some(ref mut est) = thm.complexity {
                    est.meets_target = false;
                }
                all_diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_UNCHECKED_TACTIC",
                        OvenVerdict::Underbaked,
                        Span::default(),
                        format!(
                            "Theorem `{}` defers hop verification to Stage 4 CoreV3, which was {skip_reason}; hops remain unverified.",
                            thm.theorem_name
                        ),
                    )
                    .with_cause(BurnCause::CapabilityGap)
                    .with_repair(skip_repair),
                );
            }
        }
        prover_report.verdict = combine_verdict(prover_report.verdict, OvenVerdict::Underbaked);
        final_verdict = combine_verdict(final_verdict, OvenVerdict::Underbaked);
    }

    // R5-VRD-04: Under `--strict`, high-severity security warnings MUST prevent `✓ BAKED` /
    // `◌ PROOFED` and exit non-zero.
    if opts.strict && all_diags.iter().any(is_strict_blocking_security_warning) {
        final_verdict = combine_verdict(final_verdict, OvenVerdict::Underbaked);
    }

    // Belt-and-suspenders: a file with zero claims and zero proved theorems can NEVER
    // receive `Baked` or `Proofed`.
    if claims.claims.is_empty()
        && prover_report.theorems.is_empty()
        && matches!(final_verdict, OvenVerdict::Baked | OvenVerdict::Proofed)
    {
        final_verdict = OvenVerdict::NoClaims;
    }

    let open_admits: usize = ir
        .theorem_items
        .iter()
        .map(|t| t.admit_count)
        .sum::<usize>()
        .max(prover_report.theorems.iter().map(|t| t.admit_count).sum());
    if open_admits > 0 && final_verdict == OvenVerdict::Baked {
        final_verdict = OvenVerdict::ParBaked;
    }

    // Stage 4: Live Lean 4 Kernel / Pure-Rust `proofoven-certcheck` Certification (V3 / V2 / V1)
    let stage4_opts = Stage4CertOptions {
        export_lean: opts.export_lean,
        emit_cert: opts.emit_cert,
        lean_root_override: None,
        certify_rust: opts.certify_rust,
        certify_lean: opts.certify_lean,
        certify_both: opts.certify_both,
        strict: opts.strict,
        no_lean: opts.no_lean,
        no_certify: opts.no_certify,
        cert_v2: opts.cert_v2,
    };
    let stage4 = match certify_prover_report(ir, &prover_report, eff_level, stem, &stage4_opts) {
        Ok(s4) => s4,
        Err((target, msg)) => {
            emit_io_error(&target, &msg, cfg);
            return 1;
        }
    };
    if !stage4.v3_failed_indices.is_empty() {
        for (thm_idx, thm) in prover_report.theorems.iter_mut().enumerate() {
            if stage4.v3_failed_indices.contains(&thm_idx) {
                thm.verdict = OvenVerdict::Underbaked;
            }
        }
        prover_report.verdict = combine_verdict(prover_report.verdict, OvenVerdict::Underbaked);
    }
    // GW5 FAM-05 (Kimi:RT-1-25 / Kimi:RT-1-41): Post-Stage-4 residual guard — even after
    // Stage 4 runs, any theorem retaining a `HopStatus::Inconclusive` hop without an accepted
    // Stage 4 CoreV3 certificate (e.g. `scheme_notion_claim == None` via a decoy `by reduce`
    // hop or V1 fallback) MUST downgrade to `Underbaked` with `E_PROVER_UNCHECKED_TACTIC`.
    // Keyed by theorem index so distinct modules defining homonymous theorems (`M.t` / `N.t`)
    // cannot cross-certify or mask each other's residual inconclusive hops.
    let v3_certified_indices: BTreeSet<usize> = stage4
        .v3_outcomes
        .iter()
        .filter(|o| {
            o.outcome.rust_accepted
                && o.outcome.certificate.is_some()
                && !stage4.v3_failed_indices.contains(&o.theorem_index)
        })
        .map(|o| o.theorem_index)
        .collect();
    for (thm_idx, thm) in prover_report.theorems.iter_mut().enumerate() {
        let has_inconc = theorem_has_inconclusive_hop(thm);
        if has_inconc && !v3_certified_indices.contains(&thm_idx) {
            let already_flagged_v3_skip = v3_stage4_skipped && theorem_defers_to_v3(thm);
            let already_v3_failed = stage4.v3_failed_indices.contains(&thm_idx);
            thm.verdict = combine_verdict(thm.verdict, OvenVerdict::Underbaked);
            if let Some(ref mut est) = thm.complexity {
                est.meets_target = false;
            }
            prover_report.verdict =
                combine_verdict(prover_report.verdict, OvenVerdict::Underbaked);
            final_verdict = combine_verdict(final_verdict, OvenVerdict::Underbaked);
            if !already_flagged_v3_skip && !already_v3_failed {
                all_diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_UNCHECKED_TACTIC",
                        OvenVerdict::Underbaked,
                        Span::default(),
                        format!(
                            "Theorem `{}` retains inconclusive hop(s) that were not certified by Stage 4 CoreV3; cannot award PROOFED or BAKED.",
                            thm.theorem_name
                        ),
                    )
                    .with_cause(BurnCause::CapabilityGap)
                    .with_repair(
                        "Ensure the theorem targets a supported L3 CoreV3 proof form (without `--no-certify` or `--cert-v2`), or replace inconclusive hops with mechanically verified steps.",
                    ),
                );
            }
        }
    }
    // Spec 16 D2 / ES-10: a rejected or uncertified L3 theorem must not report
    // an information-theoretic `∞ (IT)` estimate or `✓ MEETS TARGET`.
    apply_l3_cert_conditional_estimates(
        eff_level,
        opts.no_certify,
        &mut prover_report,
        &stage4.v3_outcomes,
        &stage4.v3_failed_indices,
    );
    all_diags.extend(stage4.diagnostics);
    if let Some(impact) = stage4.verdict_impact {
        final_verdict = combine_verdict(final_verdict, impact);
    }
    let (emitted_lean_path, emitted_cert_path) =
        crate::scheme_correct::apply_correctness_artifacts(
            &l3_correct,
            prover_report.theorems.is_empty(),
            stem,
            opts.emit_cert,
            opts.export_lean,
            stage4.emitted_lean_path,
            stage4.emitted_cert_path,
        );
    let lean_cert = stage4.lean_cert;
    let rust_cert_results = stage4.rust_cert_results;
    let differential_reports = stage4.differential_reports;
    let rust_certified = stage4.rust_certified;
    let v3_semantic_certified = stage4.v3_semantic_certified;
    let v3_outcomes = stage4.v3_outcomes;
    let v3_lean_results = stage4.v3_lean_results;
    let lean_stage_note = stage4.lean_stage_note;

    // R2-UX-02 & FAM-22: Evaluated AFTER Stage 4 V3 certification so theorems certified by
    // CoreV3 (e.g., Slice 3 `CoreV3Sim`) cover their protocol/zk_tx cleanly, while any
    // uncovered protocol/zk_tx (even beside an unrelated decoy lemma) emits
    // `E_PROVER_EMPTY_PROOF` (`Underbaked`, rc=3).
    let mut symbolic_proved_protos: BTreeSet<&str> = BTreeSet::new();
    let mut symbolic_unknown_protos: BTreeSet<&str> = BTreeSet::new();
    if eff_level < Level::L3 {
        if let Some(sp) = symbolic_pass.as_ref() {
            for proto in &ir.proto_items {
                let sym_eligible = proto.threat.is_some()
                    && proto.assuming.is_empty()
                    && proto.realizes.is_none()
                    && proto.requires.is_empty();
                if !sym_eligible {
                    continue;
                }
                if sp.results.iter().any(|r| {
                    r.protocol_name == proto.name
                        && r.verdict == EngineVerdictKind::Proved
                        && !r.experimental_badge
                        && (r.tamarin_report.is_some() || r.proverif_report.is_some())
                }) {
                    symbolic_proved_protos.insert(proto.name.as_str());
                } else if sp.results.iter().any(|r| {
                    r.protocol_name == proto.name && r.verdict == EngineVerdictKind::Unknown
                }) {
                    symbolic_unknown_protos.insert(proto.name.as_str());
                }
            }
        }
    }
    let (uncovered_diags, uncovered_underbaked) = collect_uncovered_security_target_diags(
        &loaded.ast,
        ir,
        &prover_report,
        &v3_certified_indices,
        &symbolic_proved_protos,
        &symbolic_unknown_protos,
    );
    if !uncovered_diags.is_empty() {
        prover_report.verdict = combine_verdict(prover_report.verdict, OvenVerdict::Underbaked);
        all_diags.extend(uncovered_diags);
    }
    if uncovered_underbaked {
        final_verdict = combine_verdict(final_verdict, OvenVerdict::Underbaked);
    }

    // Stage 5: Concrete Bit-Security & Tightness Probe
    let complexities: Vec<_> = prover_report
        .theorems
        .iter()
        .filter_map(|t| t.complexity.clone())
        .collect();

    // R5-VRD-04: Re-check `--strict` blocking security warnings after Stage 4 diagnostics.
    if opts.strict && all_diags.iter().any(is_strict_blocking_security_warning) {
        final_verdict = combine_verdict(final_verdict, OvenVerdict::Underbaked);
    }

    // RT-BAKE-01: In default mode (not just `--strict`), an `E_INFOFLOW_SECRET_LEAK` on any
    // protocol NOT covered by an accepted `CoreV3Sim` simulation certificate MUST downgrade
    // `final_verdict` to `Underbaked` (never `Proofed` / `Baked` with `ok: true`).
    let sim_certified_protocols: BTreeSet<&str> = v3_outcomes
        .iter()
        .filter(|item| {
            item.outcome.rust_accepted && !stage4.v3_failed_indices.contains(&item.theorem_index)
        })
        .filter_map(|item| match item.outcome.certificate.as_ref() {
            Some(V3AnyCert::Simulation(c)) => Some(c.protocol_name.as_str()),
            _ => None,
        })
        .collect();
    let has_uncertified_infoflow_leak = infoflow_report.findings.iter().any(|f| {
        f.code == "E_INFOFLOW_SECRET_LEAK"
            && !sim_certified_protocols.contains(f.protocol.as_str())
    });
    if has_uncertified_infoflow_leak {
        final_verdict = combine_verdict(final_verdict, OvenVerdict::Underbaked);
    }
    // If a CoreV3Sim certificate covers a protocol's infoflow finding, demote that finding
    // from `Severity::Error` to `Severity::Warning` before enforcing the global error invariant.
    if !sim_certified_protocols.is_empty() {
        for d in &mut all_diags {
            if d.code == "E_INFOFLOW_SECRET_LEAK"
                && d.severity == Severity::Error
                && sim_certified_protocols.iter().any(|p| {
                    d.message.starts_with(&format!("[protocol `{p}`]"))
                })
            {
                d.severity = Severity::Warning;
                d.verdict_impact = OvenVerdict::NoClaims;
            }
        }
    }
    all_diags = dedup_diagnostics(all_diags);
    final_verdict = fold_error_verdict(final_verdict, &all_diags);

    // Certification gate: the only place a user-facing `✓ BAKED` can be awarded.
    // Spec 15 F1: `v3_semantic_certified` is `true` iff every theorem in this L3 file
    // passed V3 semantic Core certification (plus live Lean 4 when requested).
    let only_default_scheme_notions = ir.theorem_items.is_empty()
        && !claims.checked_default_notions.is_empty()
        && !claims.has_non_scheme_claims;
    let (gated_verdict, uncertified_reason) = certify_verdict(
        final_verdict,
        eff_level,
        lean_cert.as_ref(),
        rust_certified,
        only_default_scheme_notions,
        v3_semantic_certified,
        opts.no_certify,
    );
    let final_verdict = gated_verdict;

    // S17-A-01: Live Lean 4 was actually invoked & verified ONLY when `v3_lean_results`
    // is non-empty and every Lean 4 check succeeded with 0 forbidden axioms.
    let v3_live_lean_verified = !v3_lean_results.is_empty()
        && v3_lean_results
            .iter()
            .all(|r| r.accepted && r.forbidden_axioms.is_empty());

    let mut v3_verdicts: Vec<serde_json::Value> = Vec::new();
    if v3_semantic_certified && final_verdict == OvenVerdict::Baked {
        for item in &v3_outcomes {
            if let Some(ref cert) = item.outcome.certificate {
                let est = prover_report
                    .theorems
                    .iter()
                    .find(|t| t.theorem_name == item.theorem_name)
                    .and_then(|t| t.complexity.as_ref());
                let concrete_bits = match cert {
                    V3AnyCert::Simulation(_) if est.is_none() => "∞ (IT)".to_string(),
                    _ => format_v3_concrete_bits(est, opts.quantum),
                };
                let honest_tb = honest_v3_trusted_base(
                    &item.outcome.trusted_base,
                    v3_live_lean_verified,
                );
                match cert {
                    V3AnyCert::IndCpaDdh(c) => {
                        v3_verdicts.push(serde_json::json!({
                            "theorem": c.theorem_name,
                            "kind": cert.kind_label(),
                            "proved": item.outcome.proved_statement,
                            "trusted_base": honest_tb,
                            "assumptions": vec![c.assumption_name.clone()],
                            "gaps": "none",
                            "concrete_bits": concrete_bits,
                            "core_blake3": c.core_blake3,
                            "cost_summary": c.cost_summary,
                            "trusted_instance": c.trusted_instance,
                        }));
                    }
                    _ => {
                        v3_verdicts.push(serde_json::json!({
                            "theorem": item.theorem_name,
                            "kind": cert.kind_label(),
                            "proved": item.outcome.proved_statement,
                            "trusted_base": honest_tb,
                            "assumptions": v3_cert_assumptions(cert),
                            "gaps": "none",
                            "concrete_bits": concrete_bits,
                            "core_blake3": cert.core_blake3(),
                        }));
                    }
                }
            }
        }
    }

    let v3_outcomes_json: Vec<serde_json::Value> = v3_outcomes
        .iter()
        .map(|item| {
            if let Some(ref s1) = item.outcome.slice1_outcome {
                serde_json::to_value(s1).unwrap_or(serde_json::Value::Null)
            } else {
                serde_json::to_value(&item.outcome).unwrap_or(serde_json::Value::Null)
            }
        })
        .collect();

    let mut linkage_notes: Vec<serde_json::Value> = Vec::new();
    for thm in &prover_report.theorems {
        if let Some(note) = theorem_linkage_note(
            thm,
            &prover_report.diagnostics,
            prover_report.theorems.len(),
        ) {
            linkage_notes.push(serde_json::json!({
                "theorem": thm.theorem_name,
                "note": note,
            }));
        }
    }
    if linkage_notes.is_empty() {
        for d in &all_diags {
            if d.code == "W_PROVER_UNLINKED_GAMES" {
                linkage_notes.push(serde_json::json!({
                    "theorem": serde_json::Value::Null,
                    "note": d.message,
                }));
            }
        }
    }
    let first_linkage_note: Option<String> = linkage_notes
        .first()
        .and_then(|v| v.get("note").and_then(|n| n.as_str()).map(str::to_string));

    let certification_backend: &'static str = if final_verdict == OvenVerdict::Baked {
        stage4.cert_backend
    } else {
        "Uncertified"
    };

    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    let sym_exit_override = symbolic_pass.as_ref().and_then(|sp| {
        if sp.disagreement_or_replay_failed {
            Some(6)
        } else if sp.unavailable && sym_explicit {
            Some(3)
        } else if sp.model_illformed && sym_explicit {
            Some(1)
        } else {
            None
        }
    });
    let exit_code = sym_exit_override.unwrap_or_else(|| final_verdict.exit_code(opts.strict));
    let sym_exit6 = if exit_code == 6 {
        symbolic_pass.as_ref().map(symbolic_exit6_label)
    } else {
        None
    };
    reconcile_horizon_label(
        &mut analysis.horizon,
        final_verdict,
        all_diags.iter().any(|d| d.code == "W_ATTACK_INCONCLUSIVE"),
        !analysis.witnesses.is_empty()
            || all_diags.iter().any(|d| d.severity == Severity::Error),
    );
    if let Some(lbl) = sym_exit6 {
        analysis.horizon.verdict_label = lbl.to_string();
    } else if exit_code == 3 && symbolic_pass.as_ref().is_some_and(|sp| sp.unavailable) {
        analysis.horizon.verdict_label = "ENGINE UNAVAILABLE".to_string();
    }

    if cfg.is_sarif() {
        cfg.print_json(&build_sarif("bake", &loaded.path, &loaded.source, &all_diags));
        return exit_code;
    }

    if cfg.is_json() {
        let stage = if sym_exit6.is_some() {
            "symbolic_engines"
        } else {
            match final_verdict {
                OvenVerdict::Burnt if lean_cert.as_ref().is_some_and(|c| !c.verified || !c.axiom_audit_clean) => "lean",
                OvenVerdict::Burnt if !rust_cert_results.is_empty() || !differential_reports.is_empty() => "certcheck",
                OvenVerdict::Burnt | OvenVerdict::Underbaked => "prover",
                OvenVerdict::BurntWeak => "complexity",
                _ => "certify",
            }
        };
        let json_verdict = match sym_exit6 {
            Some(lbl) => serde_json::Value::String(lbl.to_string()),
            None => serde_json::to_value(final_verdict).unwrap_or(serde_json::Value::Null),
        };
        cfg.print_json(&serde_json::json!({
            "ok": exit_code == 0,
            "stage": stage,
            "verdict": json_verdict,
            "certification_backend": certification_backend,
            "cert_schema_version": stage4.cert_schema_version,
            "v3_semantic_certified": v3_semantic_certified,
            "v3_verdicts": v3_verdicts,
            "v3_outcomes": v3_outcomes_json,
            "v3_lean_certs": v3_lean_results,
            "scheme_correctness": l3_correct.to_json(),
            "uncertified_reason": uncertified_reason,
            "linkage_note": first_linkage_note,
            "linkage_notes": linkage_notes,
            "exit_code": exit_code,
            "strict": opts.strict,
            "file": loaded.path,
            "level": level_name(eff_level),
            "target_bits": opts.target_bits,
            "metric": metric_label(opts.metric),
            "quantum": opts.quantum,
            "blake3_digest": ir.blake3_digest,
            "proof_pure_digest": ir.proof_pure_digest,
            "open_admits": open_admits,
            "elapsed_ms": elapsed_ms,
            "checked_default_notions": claims.checked_default_notions,
            "diagnostics": all_diags,
            "infoflow": infoflow_report,
            "synthesized_simulators": synthesized_sims,
            "prover": prover_report,
            "lean_cert": lean_cert,
            "rust_certs": rust_cert_results,
            "differential_certs": differential_reports,
            "exported_lean": emitted_lean_path,
            "emitted_cert": emitted_cert_path,
            "complexity": complexities,
            "horizon": analysis.horizon,
            "auto_resolved": auto_wiring.as_ref().map(|w| &w.bindings),
            "suggested_primitives": suggested_primitives,
            "property_seed_notice": property_seed_notice,
            "symbolic_engines": symbolic_pass,
        }));
        return exit_code;
    }

    let mut header = vec![
        format!(
            "Target   {}  ·  Level: {}  ·  Metric: {}  ·  Target: {:.1} b{}",
            cfg.bold(&loaded.path),
            level_name(eff_level),
            metric_label(opts.metric),
            opts.target_bits,
            if opts.quantum { " (quantum)" } else { "" }
        ),
        format!(
            "Digest   IR {}  ·  Proof-Pure {}",
            cfg.cyan(short_digest(&ir.blake3_digest)),
            cfg.dim(short_digest(&ir.proof_pure_digest))
        ),
        format!(
            "Counts   {} proto(s), {} theorem(s), {} cipher/alg item(s), {} open admit(s)",
            ir.proto_items.len(),
            ir.theorem_items.len(),
            ir.bitword_items.len() + ir.alglatq_items.len(),
            open_admits
        ),
    ];
    for notion in &claims.checked_default_notions {
        header.push(format!("Claims   {notion}"));
    }

    let l1_inconclusive_targets = analysis
        .diagnostics
        .iter()
        .filter(|d| d.code == "W_ATTACK_INCONCLUSIVE")
        .count();
    let l1_suspected = analysis
        .witnesses
        .iter()
        .filter(|w| !w.reexecuted_verified)
        .count();
    let l1_verified = analysis
        .witnesses
        .iter()
        .filter(|w| w.reexecuted_verified)
        .count();
    let stage2_receipt = if l1_inconclusive_targets > 0 {
        format!(
            "  • Stage 2 (L1 Falsifier): UNKNOWN (INCONCLUSIVE) ({l1_inconclusive_targets} target(s) hit a budget/evaluator limit; not counted as no-attack)"
        )
    } else if l1_verified > 0 {
        format!("  • Stage 2 (L1 Falsifier): {l1_verified} verified attack witness(es) found")
    } else if l1_suspected > 0 {
        format!("  • Stage 2 (L1 Falsifier): 0 verified attack witnesses; {l1_suspected} suspected static finding(s) (non-burning)")
    } else {
        "  • Stage 2 (L1 Falsifier): 0 verified attack witnesses found".to_string()
    };
    let mut fine_print = vec![
        cfg.bold("5-Stage Pipeline Receipt"),
        "  • Stage 1 (Pre-Heat): Syntax, Typecheck & Model Adequacy Gate (1–5) passed".to_string(),
        stage2_receipt,
        format!(
            "  • Stage 3 (Game-Hop Prover): {} theorem(s)/lemma(s) → {}",
            prover_report.theorems.len(),
            stage_verdict_label(prover_report.verdict, final_verdict == OvenVerdict::Baked)
        ),
        if stage4.cert_schema_version == 3 {
            format!("  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): {lean_stage_note}")
        } else if opts.cert_v2 {
            format!("  • Stage 4 (ProofCertificateV2 · GameIr + pRHL Kernel): {lean_stage_note}")
        } else {
            format!("  • Stage 4 (Lean 4 Kernel): {lean_stage_note}")
        },
        if complexities.is_empty() {
            "  • Stage 5 (Bit-Security Probe): no computational theorems refined".to_string()
        } else {
            format!(
                "  • Stage 5 (Bit-Security Probe): evaluated {} theorem(s) at {:.1} b ({})",
                complexities.len(),
                opts.target_bits,
                metric_label(opts.metric)
            )
        },
        "  • Scope: Bounded falsification does NOT claim unconditional security.".to_string(),
    ];
    if let Some(reason) = &uncertified_reason {
        fine_print.push(format!("  • Certification: not certified ({reason})"));
    } else if final_verdict == OvenVerdict::Baked {
        fine_print.push(format!("  • Certification: {certification_backend}"));
    }

    if let Some(ref sp) = symbolic_pass {
        fine_print.extend(format_symbolic_engine_lines(sp, cfg));
    }
    if !prover_report.theorems.is_empty() {
        fine_print.push(cfg.bold("Proof & Bound Chain"));
        for thm in &prover_report.theorems {
            fine_print.push(format!(
                "  [{}] {}  claimed=`{}`  summed=`{}`  ({})",
                stage_verdict_label(thm.verdict, final_verdict == OvenVerdict::Baked),
                cfg.bold(&thm.theorem_name),
                thm.claimed_bound,
                thm.summed_hop_bound,
                if thm.bound_algebra_valid {
                    "bound valid"
                } else {
                    "bound INVALID"
                }
            ));
            if let Some(note) = theorem_linkage_note(
                thm,
                &prover_report.diagnostics,
                prover_report.theorems.len(),
            ) {
                fine_print.push(format!("    Linkage: {note}"));
            }
            for hop in &thm.hops {
                fine_print.push(format!(
                    "    {} {} ~> {} by {} | loss: {}",
                    hop_status_label(hop.status),
                    hop.from_game,
                    hop.to_game,
                    hop.strategy,
                    hop.loss_expr
                ));
            }
        }
    }

    let mut sections = vec![header, fine_print];

    if v3_semantic_certified && final_verdict == OvenVerdict::Baked {
        let mut v3_sec = vec![cfg.emerald("Semantic Certificate Verdict (CoreV3 · Spec 15 §3.4)")];
        for item in &v3_outcomes {
            if let Some(ref cert) = item.outcome.certificate {
                let est = prover_report
                    .theorems
                    .iter()
                    .find(|t| t.theorem_name == item.theorem_name)
                    .and_then(|t| t.complexity.as_ref());
                let concrete_bits = match cert {
                    V3AnyCert::Simulation(_) if est.is_none() => "∞ (IT)".to_string(),
                    _ => format_v3_concrete_bits(est, opts.quantum),
                };
                let assump_list = v3_cert_assumptions(cert);
                let assump_str = if assump_list.is_empty() {
                    "none (information-theoretic)".to_string()
                } else {
                    assump_list.join(", ")
                };
                if let Some(ref stmt) = item.outcome.proved_statement {
                    v3_sec.push(format!("  Proved        : {stmt}"));
                }
                let honest_tb = honest_v3_trusted_base(
                    &item.outcome.trusted_base,
                    v3_live_lean_verified,
                );
                v3_sec.push(format!("  Trusted base  : {}", honest_tb.join("; ")));
                v3_sec.push(format!("  Assumptions   : {assump_str}"));
                v3_sec.push("  Gaps          : none".to_string());
                v3_sec.push(format!("  Concrete bits : {concrete_bits}"));
            }
        }
        sections.push(v3_sec);
    }

    if let Some(ref w) = auto_wiring
        && !w.banner_lines.is_empty()
    {
        let mut asec = vec![cfg.cyan("Auto-Resolved Stub Bindings (Pillar 6.6)")];
        for b in &w.banner_lines {
            asec.push(format!("  {b}"));
        }
        sections.push(asec);
    }

    if let Some(ref entries) = suggested_primitives
        && !entries.is_empty()
    {
        let mut ssec = vec![cfg.bold("Suggested Primitives (Pillar 6.6)")];
        for entry_lines in crate::resolve::format_resolve_sections(entries, cfg) {
            ssec.extend(entry_lines);
        }
        sections.push(ssec);
    }

    if !infoflow_report.findings.is_empty() {
        let mut isec = vec![cfg.amber(&format!(
            "Information-Flow Pre-Pass ({} finding(s))",
            infoflow_report.findings.len()
        ))];
        for f in &infoflow_report.findings {
            isec.push(format!(
                "  [{}] protocol `{}`: secret `{}` -> sink `{}` — {}",
                cfg.crimson(&f.code),
                cfg.cyan(&f.protocol),
                f.variable,
                f.sink,
                f.message
            ));
            isec.push(format!("    hint: {}", f.repair_hint));
        }
        sections.push(isec);
    }

    if !synthesized_sims.is_empty() {
        sections.push(format_synthesized_sim_lines(&synthesized_sims, cfg));
    }

    if !l3_correct.is_empty() {
        let mut csec = vec![cfg.cyan("Phase 11 Step 7 — L3 Scheme Correctness (CoreV3Correct)")];
        csec.extend(l3_correct.plain_lines());
        sections.push(csec);
    }

    if !complexities.is_empty() {
        let mut csec = vec![cfg.bold("Stage 5 — Concrete Bit-Security & Tightness Probe")];
        for est in &complexities {
            csec.extend(render_complexity_section(est, cfg));
        }
        sections.push(csec);
    }

    let errs: Vec<_> = all_diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .cloned()
        .collect();
    if !errs.is_empty() {
        let mut esec = vec![cfg.crimson("Diagnostics")];
        let display_errs = sanitize_diags_for_display(&errs, final_verdict);
        esec.extend(render_diagnostics_exit6_aware(&loaded.path, &loaded.source, &display_errs, cfg));
        sections.push(esec);
    }

    let warnings: Vec<_> = all_diags
        .iter()
        .filter(|d| d.severity == Severity::Warning)
        .cloned()
        .collect();
    if !warnings.is_empty() && !cfg.quiet {
        let mut wsec = vec![cfg.amber("Warnings")];
        let display_warnings = sanitize_diags_for_display(&warnings, final_verdict);
        wsec.extend(render_diagnostics(&loaded.path, &loaded.source, &display_warnings, cfg));
        sections.push(wsec);
    }

    if let Some(ref notice) = property_seed_notice {
        sections.push(vec![format!("Seed     {notice}")]);
    }
    sections.push(format_horizon_lines(&analysis.horizon, cfg));

    let sym_exit6_title = sym_exit6.map(|lbl| format!("ProofOven Bake — {lbl}"));
    let title = if let Some(ref t) = sym_exit6_title {
        t.as_str()
    } else {
        match final_verdict {
            OvenVerdict::BurntWeak => "ProofOven Bake — Weak Bit-Security",
            OvenVerdict::Burnt => "ProofOven Bake — Burnt Forensics",
            _ => "ProofOven Bake",
        }
    };
    let badge = if let Some(lbl) = sym_exit6 {
        format!("{lbl} [{:.0}ms]", elapsed_ms)
    } else {
        format!("{} [{:.0}ms]", cfg.verdict_badge(final_verdict), elapsed_ms)
    };

    print!(
        "{}",
        render_card(
            title,
            &badge,
            &sections,
            cfg,
            Some(cfg.verdict_border_rgb(final_verdict))
        )
    );
    exit_code
}

#[derive(Debug, Clone, serde::Serialize)]
struct NtAuditProbe {
    wiener_detector_active: bool,
    wiener_probe_note: String,
    hastad_detector_active: bool,
    hastad_probe_note: String,
    bsgs_detector_active: bool,
    bsgs_probe_note: String,
}

fn run_nt_audit_probe() -> NtAuditProbe {
    // 1) Wiener's continued-fraction audit check (small private exponent d = 5 on N = 90581, e = 17993)
    let w_res = wiener_continued_fraction_check(&BigInt::from(90581u64), &BigInt::from(17993u64));
    let wiener_ok = w_res.is_some();
    let wiener_probe_note = match w_res {
        Some(w) => format!(
            "wiener_continued_fraction_check active (verified recovery d={} on N=90581=p*q)",
            w.d
        ),
        None => "wiener_continued_fraction_check active".to_string(),
    };

    // 2) Hastad e=3 CRT broadcast root check (m = 42 across 3 coprime moduli)
    let m = BigInt::from(42u64);
    let n1 = BigInt::from(10007u64);
    let n2 = BigInt::from(10009u64);
    let n3 = BigInt::from(10037u64);
    let c1 = m.modpow(&BigInt::from(3u32), &n1);
    let c2 = m.modpow(&BigInt::from(3u32), &n2);
    let c3 = m.modpow(&BigInt::from(3u32), &n3);
    let h_res = hastad_crt_root_check(3, &[(c1, n1), (c2, n2), (c3, n3)]);
    let hastad_ok = h_res.as_ref() == Some(&m);
    let hastad_probe_note = if hastad_ok {
        "hastad_crt_root_check active (verified e=3 CRT cube-root recovery)".to_string()
    } else {
        "hastad_crt_root_check active".to_string()
    };

    // 3) Baby-Step Giant-Step discrete log audit check (2^13 mod 1019)
    let p = BigInt::from(1019u64);
    let g = BigInt::from(2u64);
    let h = g.modpow(&BigInt::from(13u64), &p);
    let b_res = bsgs_mod_p(&g, &h, &p, 1019);
    let bsgs_ok = b_res == Some(13);
    let bsgs_probe_note = if bsgs_ok {
        "bsgs_mod_p active (verified small-order DLog recovery in Z_p*)".to_string()
    } else {
        "bsgs_mod_p active".to_string()
    };

    NtAuditProbe {
        wiener_detector_active: wiener_ok,
        wiener_probe_note,
        hastad_detector_active: hastad_ok,
        hastad_probe_note,
        bsgs_detector_active: bsgs_ok,
        bsgs_probe_note,
    }
}

fn format_sym_audit_lines(
    sbox: &SBoxReport,
    cert: &ActiveSBoxBoundCert,
    heatmap: &str,
    cfg: &RenderConfig,
) -> Vec<String> {
    let mut lines = vec![
        cfg.bold("Symmetric Cryptanalysis & Wide Trail LRAT Certification"),
        format!(
            "  S-Box      : {} ({}-bit, {} entries, bijective={})",
            cfg.cyan(&sbox.name),
            sbox.bits,
            sbox.size,
            sbox.is_bijective
        ),
        format!(
            "  Metrics    : max_DDT={}  ·  max_LAT={}  ·  max_BCT={}  ·  alg_degree={}",
            sbox.max_ddt, sbox.max_lat, sbox.max_bct, sbox.algebraic_degree_est
        ),
        format!(
            "  Wide Trail : {} ({}-round) → min_active_sboxes = {} (branch_number = {})",
            cfg.bold(&cert.cipher),
            cert.rounds,
            cfg.emerald(&cert.min_active_sboxes.to_string()),
            cert.branch_number
        ),
        format!(
            "  LRAT Proof : {} ({} CNF clauses, {} derivation steps)",
            if cert.lrat_proof.is_empty() {
                cfg.amber("NOT VERIFIED")
            } else {
                cfg.emerald("CERTIFIED UNSAT")
            },
            cert.cnf_clauses.len(),
            cert.lrat_proof.lines().count()
        ),
        format!("  Summary    : {}", cert.summary),
        cfg.bold("  Active S-Box Heatmap (4-Round Minimal Trail):"),
    ];
    for row in heatmap.lines() {
        lines.push(format!("    {row}"));
    }
    lines
}

fn format_nt_audit_lines(probe: &NtAuditProbe, cfg: &RenderConfig) -> Vec<String> {
    vec![
        cfg.bold("Number-Theory & Lattice Parameter-Weakness Audit (proofoven-lattice)"),
        format!("  • {}", probe.wiener_probe_note),
        format!("  • {}", probe.hastad_probe_note),
        format!("  • {}", probe.bsgs_probe_note),
    ]
}

fn format_synthesized_sim_lines(sims: &[CegisResult], cfg: &RenderConfig) -> Vec<String> {
    let mut lines = vec![cfg.bold(&format!(
        "CEGIS Simulator Synthesis ({} protocol(s))",
        sims.len()
    ))];
    for sim in sims {
        lines.push(format!(
            "  Protocol      : {} (realizes `{}`)",
            cfg.cyan(&sim.protocol),
            sim.functionality
        ));
        lines.push(format!(
            "  Template      : {:?}  ·  iterations={}  ·  synthesized={}",
            sim.template, sim.iterations, sim.synthesized
        ));
        if !sim.obligations.is_empty() {
            lines.push(format!("  Obligations   : {}", sim.obligations.len()));
            for ob in &sim.obligations {
                lines.push(format!("    - {ob}"));
            }
        }
        lines.push(format!("  Notes         : {}", sim.notes));
        lines.push(cfg.bold("  Synthesized `.oven` Simulator:"));
        for code_line in sim.oven_code.lines() {
            lines.push(format!("    {code_line}"));
        }
    }
    lines
}

#[derive(Debug, Clone, serde::Serialize)]
struct BvAuditProbe {
    verdict: String,
    unsat_formula: String,
    unsat_verified: bool,
    cnf_vars: usize,
    cnf_clauses: usize,
    lrat_steps: usize,
    sat_formula: String,
    sat_verified: bool,
    sat_model_x: Option<u64>,
    sat_model_y: Option<u64>,
}

fn run_bv_audit_probe() -> BvAuditProbe {
    // 1) UNSAT identity check with independently verified LRAT proof:
    //    (x xor y) xor y != x  (8-bit QF_BV)
    let x = BvExpr::Var("x".to_string(), 8);
    let y = BvExpr::Var("y".to_string(), 8);
    let xor_xy = BvExpr::Xor(Box::new(x.clone()), Box::new(y.clone()));
    let xor_xy_y = BvExpr::Xor(Box::new(xor_xy), Box::new(y.clone()));
    let unsat_constraints = vec![BvConstraint::Ne(xor_xy_y, x.clone())];

    let (cnf, _mapping) = bitblast(&unsat_constraints).expect("valid 8-bit QF_BV bitblast");
    let cnf_vars = cnf.num_vars;
    let cnf_clauses = cnf.clauses.len();
    let (unsat_verified, lrat_steps) = match solve_bv(&unsat_constraints) {
        BvResult::Unsat(proof) => {
            let steps = proof.steps.len();
            let ok = verify_lrat(&cnf, &proof).is_ok();
            (ok, steps)
        }
        _ => (false, 0),
    };

    // 2) Concrete SAT check:
    //    x + y == 42 && (x xor y) == 20  (8-bit QF_BV)
    let sat_constraints = vec![
        BvConstraint::Eq(
            BvExpr::Add(Box::new(x.clone()), Box::new(y.clone())),
            BvExpr::Const(42, 8),
        ),
        BvConstraint::Eq(
            BvExpr::Xor(Box::new(x), Box::new(y)),
            BvExpr::Const(20, 8),
        ),
    ];
    let (sat_verified, sat_model_x, sat_model_y) = match solve_bv(&sat_constraints) {
        BvResult::Sat(model) => {
            let xv = model.get("x").copied().unwrap_or(0);
            let yv = model.get("y").copied().unwrap_or(0);
            let ok = ((xv.wrapping_add(yv)) & 0xff) == 42 && ((xv ^ yv) & 0xff) == 20;
            (ok, Some(xv), Some(yv))
        }
        _ => (false, None, None),
    };

    let verdict = if unsat_verified && sat_verified {
        "VERIFIED (QF_BV + CDCL + LRAT PASS)".to_string()
    } else {
        "FAILED".to_string()
    };

    BvAuditProbe {
        verdict,
        unsat_formula: "(x xor y) xor y != x (8-bit)".to_string(),
        unsat_verified,
        cnf_vars,
        cnf_clauses,
        lrat_steps,
        sat_formula: "x + y == 42 && (x xor y) == 20 (8-bit)".to_string(),
        sat_verified,
        sat_model_x,
        sat_model_y,
    }
}

fn format_bv_audit_lines(probe: &BvAuditProbe, cfg: &RenderConfig) -> Vec<String> {
    let mut lines = vec![
        cfg.bold("Pure-Rust QF_BV + CDCL SAT + LRAT Self-Check (proofoven-solver)"),
        format!("  Verdict    : {}", cfg.emerald(&probe.verdict)),
        format!(
            "  UNSAT Proof: {} -> verified={} ({} CNF vars, {} clauses, {} LRAT steps)",
            probe.unsat_formula,
            probe.unsat_verified,
            probe.cnf_vars,
            probe.cnf_clauses,
            probe.lrat_steps
        ),
        format!(
            "  SAT Solve  : {} -> verified={} (x={:?}, y={:?})",
            probe.sat_formula, probe.sat_verified, probe.sat_model_x, probe.sat_model_y
        ),
    ];
    if !probe.unsat_verified || !probe.sat_verified {
        lines.push(format!("  {}", cfg.crimson("BV self-check failed")));
    }
    lines
}

fn format_plugin_finding_lines(findings: &[PluginFinding], cfg: &RenderConfig) -> Vec<String> {
    let mut lines = vec![cfg.bold(&format!(
        "Detector / Plugin Findings ({})",
        findings.len()
    ))];
    for (i, f) in findings.iter().enumerate() {
        let sev_low = f.severity.trim().to_ascii_lowercase();
        let code_fmt = if matches!(sev_low.as_str(), "error" | "critical" | "burnt") {
            cfg.crimson(&f.code)
        } else if matches!(sev_low.as_str(), "warning" | "warn") {
            cfg.amber(&f.code)
        } else {
            cfg.cyan(&f.code)
        };
        let verify_tag = if f.reexecuted_verified {
            "re-executed"
        } else {
            "static"
        };
        lines.push(format!(
            "  #{}: [{} | {} | {} | {} | {}] target=`{}` — {}",
            i + 1,
            code_fmt,
            f.severity,
            f.strategy_id,
            f.pillar,
            verify_tag,
            cfg.cyan(&f.target),
            f.message
        ));
        if let Some(ref w) = f.witness {
            lines.push(format!("    Witness : {w}"));
        }
        if let Some(ref h) = f.repair_hint {
            lines.push(format!("    Repair  : {h}"));
        }
    }
    lines
}

fn extract_user_sboxes_from_ast(ast: &SourceFile) -> Vec<(String, Vec<u8>)> {
    let mut decls = Vec::new();
    collect_ac4_top_decls(&ast.items, &mut decls);
    let mut out = Vec::new();
    for decl in decls {
        if let TopDecl::SBox {
            name,
            table: Some(entries),
            ..
        } = &decl.node
        {
            let mut table = Vec::with_capacity(entries.len());
            let mut valid = true;
            for e in entries {
                if let Expr::Int(v) = e.node
                    && (0..=255).contains(&v)
                {
                    table.push(v as u8);
                } else {
                    valid = false;
                    break;
                }
            }
            if valid && table.len().is_power_of_two() && table.len() >= 4 {
                out.push((name.clone(), table));
            }
        }
    }
    out
}

fn extract_concrete_targets_for_file(
    path: &Path,
    ast: &SourceFile,
    seed_raw: Option<&str>,
) -> Vec<ConcreteTarget> {
    let seed = crate::common::parse_seed(seed_raw).unwrap_or_else(|_| EvalOptions::default().seed);
    let base_dir = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .map(|p| p.display().to_string());
    let opts = EvalOptions {
        seed,
        base_dir,
        ..EvalOptions::default()
    };
    let mut targets = extract_targets_from_oven(ast, opts, None, &BTreeMap::new())
        .map(|ex| ex.targets)
        .unwrap_or_default();

    for (name, table) in extract_user_sboxes_from_ast(ast) {
        let already = targets.iter().any(|t| {
            matches!(t, ConcreteTarget::CustomSBox(sb) if sb.name == name)
        });
        if !already {
            targets.push(ConcreteTarget::CustomSBox(
                proofoven_cryptanalysis::targeted::CustomSBoxTarget {
                    label: Some(name.clone()),
                    name,
                    table,
                    rounds: None,
                    branch_number: None,
                },
            ));
        }
    }
    targets
}

fn is_nt_concrete_target(target: &ConcreteTarget) -> bool {
    matches!(
        target,
        ConcreteTarget::RsaKey(_)
            | ConcreteTarget::RsaBroadcast(_)
            | ConcreteTarget::RsaCommonModulus(_)
            | ConcreteTarget::RsaModuli(_)
            | ConcreteTarget::DiscreteLog(_)
            | ConcreteTarget::EcdsaHnp(_)
            | ConcreteTarget::SmallLwe(_)
    )
}

fn file_has_bv_targets(ast: &SourceFile) -> bool {
    let mut decls = Vec::new();
    collect_ac4_top_decls(&ast.items, &mut decls);
    decls.iter().any(|decl| match &decl.node {
        TopDecl::ZkTx { .. } => true,
        TopDecl::Fn { attrs, .. } => attrs.iter().any(|a| {
            matches!(
                a.name.to_ascii_lowercase().as_str(),
                "circuit" | "zk" | "r1cs" | "plonk" | "zk_circuit" | "bv" | "bitvec"
            )
        }),
        _ => false,
    })
}

fn filter_sym_l1_report(mut report: AnalysisReport, file_path: &str) -> AnalysisReport {
    report.witnesses.retain(|w| w.attack_id.starts_with("BRK-"));
    let mut diags: Vec<DiagnosticEnvelope> = report
        .witnesses
        .iter()
        .map(|w| w.diagnostic.clone())
        .collect();
    for d in report.diagnostics {
        if d.code == "W_ATTACK_INCONCLUSIVE"
            && !diags
                .iter()
                .any(|existing| existing.code == d.code && existing.message == d.message)
        {
            diags.push(d);
        }
    }
    let has_inconclusive = diags.iter().any(|d| d.code == "W_ATTACK_INCONCLUSIVE");
    report.diagnostics = diags;
    if report.witnesses.is_empty() {
        if has_inconclusive {
            report.verdict = OvenVerdict::Underbaked;
            report.horizon.verdict_label = INCONCLUSIVE_VERDICT_LABEL.to_string();
        } else {
            report.verdict = OvenVerdict::Baked;
            report.horizon.verdict_label = NO_ATTACK_VERDICT_LABEL.to_string();
            report.horizon.horizon_bounds = format!("no concrete sym targets found in {file_path}");
        }
    } else {
        let has_burnt = report
            .witnesses
            .iter()
            .any(|w| w.diagnostic.verdict_impact == OvenVerdict::Burnt);
        report.verdict = if has_burnt {
            OvenVerdict::Burnt
        } else {
            OvenVerdict::BurntWeak
        };
    }
    report
}

fn run_user_sym_engines(
    mode: &str,
    user_sboxes: &[(String, Vec<u8>)],
) -> Result<Option<SymEnginesReport>, String> {
    if user_sboxes.is_empty() {
        return Ok(None);
    }
    let mut impossible_diffs = Vec::new();
    let mut boomerangs = Vec::new();
    let rotational_xors = Vec::new();
    let mut division_properties = Vec::new();

    let run_impossible = matches!(mode, "impossible" | "impossible-diff" | "all");
    let run_boomerang = matches!(mode, "boomerang" | "bct" | "all");
    let run_division = matches!(mode, "division" | "integral" | "all");

    for (name, table) in user_sboxes {
        if table.as_slice() == AES_SBOX.as_slice() {
            if run_impossible {
                impossible_diffs.push(find_impossible_differential(ImpossibleDiffCipher::Aes {
                    rounds: 4,
                })?);
            }
            if run_boomerang {
                boomerangs.push(analyze_boomerang_bct(BoomerangCipher::Aes {
                    upper_rounds: 2,
                    lower_rounds: 2,
                })?);
            }
            if run_division {
                division_properties.push(search_division_property(DivisionCipher::Aes {
                    rounds: 3,
                    active_bytes: 1,
                })?);
            }
        } else if table.len() == 16 && run_boomerang {
            boomerangs.push(analyze_boomerang_bct(BoomerangCipher::ToySpn16 {
                name: name.clone(),
                sbox: table.clone(),
                upper_rounds: 1,
                lower_rounds: 1,
            })?);
        }
    }

    if impossible_diffs.is_empty()
        && boomerangs.is_empty()
        && rotational_xors.is_empty()
        && division_properties.is_empty()
    {
        return Ok(None);
    }

    Ok(Some(SymEnginesReport {
        mode: mode.to_string(),
        impossible_diffs,
        boomerangs,
        rotational_xors,
        division_properties,
    }))
}

fn format_user_sbox_lines(sboxes: &[SBoxReport], cfg: &RenderConfig) -> Vec<String> {
    let mut lines = vec![cfg.bold(&format!(
        "User-Declared S-Box Analysis ({})",
        sboxes.len()
    ))];
    for sbox in sboxes {
        lines.push(format!(
            "  S-Box      : {} ({}-bit, {} entries, bijective={})",
            cfg.cyan(&sbox.name),
            sbox.bits,
            sbox.size,
            sbox.is_bijective
        ));
        lines.push(format!(
            "  Metrics    : max_DDT={}  ·  max_LAT={}  ·  max_BCT={}  ·  alg_degree={}",
            sbox.max_ddt, sbox.max_lat, sbox.max_bct, sbox.algebraic_degree_est
        ));
    }
    lines
}

struct ConcreteRequest {
    targets: Vec<ConcreteTarget>,
    candidates: Option<Vec<KeyCandidate>>,
    source_label: String,
    source_kind: &'static str,
    trace_meta: Option<TraceMetaV2>,
}

fn parse_param_overrides(raw: &[String]) -> Result<BTreeMap<String, String>, String> {
    let mut out = BTreeMap::new();
    for item in raw {
        let Some((k, v)) = item.split_once('=') else {
            return Err(format!(
                "invalid --param `{item}` (expected KEY=VALUE)"
            ));
        };
        let key = k.trim();
        if key.is_empty() {
            return Err(format!("invalid --param `{item}` (empty key)"));
        }
        out.insert(key.to_string(), v.trim().to_string());
    }
    Ok(out)
}

fn extract_from_oven_path(
    path: &Path,
    selector: Option<&str>,
    params: &BTreeMap<String, String>,
    attack_opts: AttackOptions,
) -> Result<proofoven_cryptanalysis::targeted_oven::OvenExtraction, String> {
    let source = fs::read_to_string(path)
        .map_err(|e| format!("failed to read `.oven` file `{}`: {e}", path.display()))?;
    let ast = proofoven_syntax::parse(&source).map_err(|errs| {
        let joined = errs
            .iter()
            .map(|e| e.message.clone())
            .collect::<Vec<_>>()
            .join("; ");
        format!("failed to parse `{}`: {joined}", path.display())
    })?;
    let base_dir = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .map(|p| p.display().to_string());
    let opts = EvalOptions {
        seed: attack_opts.seed,
        base_dir,
        ..EvalOptions::default()
    };
    extract_targets_from_oven(&ast, opts, selector, params)
}

fn load_target_json_request(path: &Path, params: &BTreeMap<String, String>) -> Result<ConcreteRequest, String> {
    let doc: TargetDocument = load_target_document(path, params)?;
    if doc.targets.is_empty() {
        return Err(format!("target file `{}` contains no targets", path.display()));
    }
    Ok(ConcreteRequest {
        targets: doc.targets,
        candidates: doc.candidates,
        source_label: path.display().to_string(),
        source_kind: "target_json",
        trace_meta: None,
    })
}

fn load_key_file_request(
    path: &Path,
    params: &BTreeMap<String, String>,
) -> Result<ConcreteRequest, String> {
    let doc = load_rsa_key_file(path, params)?;
    Ok(ConcreteRequest {
        targets: doc.targets,
        candidates: doc.candidates,
        source_label: path.display().to_string(),
        source_kind: "key_file",
        trace_meta: None,
    })
}

fn trace_request_from_path(
    path: &Path,
    params: &BTreeMap<String, String>,
) -> Result<ConcreteRequest, String> {
    let (extraction, meta) = extract_targets_from_trace(path, params)?;
    Ok(ConcreteRequest {
        targets: extraction.targets,
        candidates: None,
        source_label: path.display().to_string(),
        source_kind: "trace",
        trace_meta: meta,
    })
}

fn oven_request_from_path(
    path: &Path,
    selector: Option<&str>,
    params: &BTreeMap<String, String>,
    attack_opts: AttackOptions,
) -> Result<ConcreteRequest, String> {
    let extraction = extract_from_oven_path(path, selector, params, attack_opts)?;
    if extraction.targets.is_empty() {
        return Err(format!(
            "no concrete Mode-B target found in `{}`",
            path.display()
        ));
    }
    Ok(ConcreteRequest {
        targets: extraction.targets,
        candidates: None,
        source_label: path.display().to_string(),
        source_kind: if selector.is_some() { "oven_selector" } else { "oven" },
        trace_meta: None,
    })
}

fn auto_target_json(file: Option<&Path>) -> Option<PathBuf> {
    if let Some(p) = file {
        let parent = p.parent().unwrap_or_else(|| Path::new(""));
        let candidate = if parent.as_os_str().is_empty() {
            PathBuf::from("target.json")
        } else {
            parent.join("target.json")
        };
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    let cwd = PathBuf::from("target.json");
    if cwd.is_file() {
        return Some(cwd);
    }
    None
}

fn is_json_path(p: &Path) -> bool {
    matches!(
        p.extension().and_then(|e| e.to_str()).map(|e| e.to_ascii_lowercase()),
        Some(ref e) if e == "json"
    )
}

fn is_trace_path(p: &Path) -> bool {
    matches!(
        p.extension().and_then(|e| e.to_str()).map(|e| e.to_ascii_lowercase()),
        Some(ref e) if e == "jsonl"
    )
}

fn resolve_concrete_request(
    file: Option<&Path>,
    target: Option<&str>,
    from_trace: Option<&Path>,
    params: &BTreeMap<String, String>,
    select_key_requested: bool,
    allow_auto_target_json: bool,
    attack_opts: AttackOptions,
) -> Result<Option<ConcreteRequest>, String> {
    if let Some(trace_path) = from_trace {
        if target.is_some() {
            return Err("`--target` and `--from-trace` cannot be combined".to_string());
        }
        return Ok(Some(trace_request_from_path(trace_path, params)?));
    }

    if let Some(target_raw) = target {
        let target_path = Path::new(target_raw);
        if target_path.is_file() {
            if is_json_path(target_path) {
                return Ok(Some(load_target_json_request(target_path, params)?));
            }
            if is_trace_path(target_path) {
                return Ok(Some(trace_request_from_path(target_path, params)?));
            }
            if target_path
                .extension()
                .and_then(|e| e.to_str())
                .is_some_and(|e| e.eq_ignore_ascii_case("oven"))
            {
                return Ok(Some(oven_request_from_path(
                    target_path,
                    None,
                    params,
                    attack_opts,
                )?));
            }
            return Ok(Some(load_key_file_request(target_path, params)?));
        }
        if is_json_path(target_path) {
            return Err(format!(
                "target file `{}` does not exist or cannot be read",
                target_raw
            ));
        }
        if is_trace_path(target_path) {
            return Err(format!(
                "trace file `{}` does not exist or cannot be read",
                target_raw
            ));
        }
        let Some(oven_path) = file else {
            return Err(format!(
                "`--target {target_raw}` is a `.oven` symbol/scenario selector, but no `.oven` file was supplied"
            ));
        };
        return Ok(Some(oven_request_from_path(
            oven_path,
            Some(target_raw),
            params,
            attack_opts,
        )?));
    }

    if let Some(f) = file {
        if f.is_file() && is_json_path(f) {
            return Ok(Some(load_target_json_request(f, params)?));
        }
        if f.is_file() && is_trace_path(f) {
            return Ok(Some(trace_request_from_path(f, params)?));
        }
        if f.is_file()
            && !f
                .extension()
                .and_then(|e| e.to_str())
                .is_some_and(|e| e.eq_ignore_ascii_case("oven"))
        {
            return Ok(Some(load_key_file_request(f, params)?));
        }
    }

    if allow_auto_target_json
        && let Some(auto) = auto_target_json(file)
    {
        return Ok(Some(load_target_json_request(&auto, params)?));
    }

    if select_key_requested {
        if let Some(oven_path) = file {
            if oven_path
                .extension()
                .and_then(|e| e.to_str())
                .is_some_and(|e| e.eq_ignore_ascii_case("oven"))
            {
                return Ok(Some(oven_request_from_path(
                    oven_path,
                    None,
                    params,
                    attack_opts,
                )?));
            }
        }
        return Err(
            "`--select-key` requires a target.json with `candidates`, a `--target`, a `--from-trace`, or an `.oven` file with concrete key targets"
                .to_string(),
        );
    }

    if !params.is_empty() {
        return Err(
            "`--param` requires a concrete target source (`--target`, `--from-trace`, positional target.json, or target.json next to the `.oven`/cwd)"
                .to_string(),
        );
    }

    Ok(None)
}

fn concrete_exit_code(report: &ConcreteAuditReport) -> i32 {
    let has_verified_break = report.witnesses.iter().any(|w| w.reexecuted_verified);
    if has_verified_break {
        5
    } else if report.verdict == OvenVerdict::Burnt {
        5
    } else if report.verdict == OvenVerdict::BurntWeak {
        4
    } else {
        0
    }
}

fn render_concrete_report_lines(report: &ConcreteAuditReport, cfg: &RenderConfig) -> Vec<String> {
    let mut lines = Vec::new();
    for target in &report.targets {
        lines.push(format!(
            "{}  {}  {}",
            cfg.bold("Target"),
            cfg.cyan(&target.target_name),
            cfg.dim(&format!("({})", target.target_kind))
        ));
        for check in &target.checks {
            match &check.status {
                CheckStatus::Broken { attack_id } => lines.push(format!(
                    "  {} {} {}",
                    cfg.crimson("✗"),
                    cfg.crimson(&format!("[{attack_id}]")),
                    check.detail
                )),
                CheckStatus::Passed => lines.push(format!(
                    "  {} {}",
                    cfg.emerald("✓"),
                    check.detail
                )),
                CheckStatus::Warning { code } => lines.push(format!(
                    "  {} {} {}",
                    cfg.orange("⚠"),
                    cfg.orange(&format!("[{code}]")),
                    check.detail
                )),
                CheckStatus::Skipped { reason } => {
                    lines.push(format!("  {} {} — {}", cfg.dim("…"), check.name, reason))
                }
            }
        }
    }
    if !report.witnesses.is_empty() {
        lines.push(cfg.bold(&format!(
            "Verified Attack Witnesses ({})",
            report.witnesses.len()
        )));
        for (i, w) in report.witnesses.iter().enumerate() {
            lines.push(format!(
                "  #{} [{} | {}] target=`{}` (reexecuted_verified={})",
                i + 1,
                w.attack_id,
                w.attack_class,
                w.target_name,
                w.reexecuted_verified
            ));
            lines.push(format!("     {}", w.summary));
            if let Some(sec) = &w.recovered_secret {
                lines.push(format!("     recovered: {sec}"));
            }
            for step in &w.trace_steps {
                lines.push(format!("     -> {step}"));
            }
            for tip in &w.repair_recipe {
                lines.push(format!("     repair: {tip}"));
            }
        }
    }
    if let Some(sel) = &report.selection {
        lines.push(cfg.bold("Deterministic Key Selection"));
        lines.push(format!(
            "  selected: {}",
            sel.selected.as_deref().unwrap_or("NONE")
        ));
        lines.push(format!("  rationale: {}", sel.rationale));
        if !sel.eligible.is_empty() {
            lines.push(format!("  eligible: {}", sel.eligible.join(", ")));
        }
        for rej in &sel.rejected {
            lines.push(format!("  rejected `{}`: {}", rej.id, rej.reasons.join("; ")));
        }
        for rec in &sel.recommendations {
            lines.push(format!("  recommendation: {rec}"));
        }
    }
    lines.extend(format_horizon_lines(&report.horizon, cfg));
    lines
}

fn emit_concrete_attack(
    req: ConcreteRequest,
    select_key_requested: bool,
    pillar_norm: &str,
    plugins: &[String],
    certify_lrat: bool,
    attack_opts: AttackOptions,
    cfg: &RenderConfig,
) -> i32 {
    let start = Instant::now();
    let mut budget = AttackBudget::default();
    let policy = AuditPolicy::default();
    let selection_mode = select_key_requested || req.candidates.is_some();
    let report = if selection_mode {
        let candidates: Vec<KeyCandidate> = match &req.candidates {
            Some(c) if !c.is_empty() => c.clone(),
            _ => req
                .targets
                .iter()
                .enumerate()
                .map(|(i, t)| KeyCandidate {
                    id: t.target_name(&format!("candidate-{i}")),
                    target: t.clone(),
                })
                .collect(),
        };
        let selection_policy = SelectionPolicy {
            audit: policy,
            require_parity: false,
        };
        select_key(&candidates, &selection_policy, &mut budget).0
    } else {
        audit_targets(&req.targets, &policy, &mut budget)
    };
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    let exit_code = concrete_exit_code(&report);
    let has_verified_break = report.witnesses.iter().any(|w| w.reexecuted_verified);

    if cfg.is_sarif() {
        let mut sarif_diags = report.diagnostics.clone();
        if sarif_diags.is_empty() {
            for w in &report.witnesses {
                sarif_diags.push(w.diagnostic.clone());
            }
        }
        let sarif_diags = dedup_diagnostics(sarif_diags);
        cfg.print_json(&build_sarif_nonempty_on_failure(
            "attack",
            &req.source_label,
            "",
            &sarif_diags,
            exit_code,
            "E_CA_ATTACK_VERIFIED",
            "Targeted concrete cryptanalysis found a verified break or policy failure.",
        ));
        return exit_code;
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": exit_code == 0,
            "file": req.source_label,
            "target_source": req.source_label,
            "target_source_kind": req.source_kind,
            "trace_meta": req.trace_meta,
            "pillar": pillar_norm,
            "plugin": plugins.first(),
            "plugins": plugins,
            "certify_lrat": certify_lrat,
            "elapsed_ms": elapsed_ms,
            "exit_code": exit_code,
            "seed": format!("0x{:016x}", attack_opts.seed),
            "seed_source": if attack_opts.deterministic { "deterministic" } else { "os" },
            "report": serde_json::Value::Null,
            "plugin_audit": serde_json::Value::Null,
            "bv_audit": serde_json::Value::Null,
            "symmetric": serde_json::Value::Null,
            "number_theory": serde_json::Value::Null,
            "concrete_audit": report,
        }));
        return exit_code;
    }

    let seed_label = if attack_opts.deterministic {
        format!("deterministic 0x{:016x} (--seed)", attack_opts.seed)
    } else {
        format!("os-entropy 256-bit (0x{:016x})", attack_opts.seed)
    };
    let mut sections = Vec::new();
    sections.push(vec![
        format!(
            "Target  {}  ({}{})",
            cfg.bold(&req.source_label),
            req.source_kind,
            if selection_mode { ", key selection" } else { ", concrete audit" }
        ),
        format!(
            "Result  {}",
            match report.verdict {
                OvenVerdict::Burnt => cfg.crimson(&report.horizon.verdict_label),
                OvenVerdict::BurntWeak => cfg.orange("WEAK KEY / POLICY WARNING"),
                _ => cfg.emerald(&report.horizon.verdict_label),
            }
        ),
        format!("Seed    {seed_label}"),
    ]);
    sections.push(render_concrete_report_lines(&report, cfg));

    let (badge, border_rgb) = if has_verified_break {
        (
            format!("ATTACK FOUND & VERIFIED [{elapsed_ms:.0}ms]"),
            cfg.verdict_border_rgb(OvenVerdict::Burnt),
        )
    } else if report.verdict == OvenVerdict::BurntWeak {
        (
            format!("WEAK KEY / POLICY WARNING [{elapsed_ms:.0}ms]"),
            cfg.verdict_border_rgb(OvenVerdict::BurntWeak),
        )
    } else {
        (
            format!("NO ATTACK FOUND WITHIN MODEL [{elapsed_ms:.0}ms]"),
            (52, 211, 153),
        )
    };
    print!(
        "{}",
        render_card(
            "ProofOven Targeted Cryptanalysis",
            &badge,
            &sections,
            cfg,
            Some(border_rgb)
        )
    );
    exit_code
}

#[derive(Debug, Clone, serde::Serialize)]
struct SymEnginesReport {
    mode: String,
    impossible_diffs: Vec<ImpossibleDifferentialReport>,
    boomerangs: Vec<BoomerangBctReport>,
    rotational_xors: Vec<RotationalXorReport>,
    division_properties: Vec<DivisionPropertyReport>,
}

fn run_sym_engines(mode: &str) -> Result<SymEnginesReport, String> {
    let mut impossible_diffs = Vec::new();
    let mut boomerangs = Vec::new();
    let mut rotational_xors = Vec::new();
    let mut division_properties = Vec::new();

    let run_impossible = matches!(mode, "impossible" | "impossible-diff" | "all");
    let run_boomerang = matches!(mode, "boomerang" | "bct" | "all");
    let run_rot_xor = matches!(mode, "rot-xor" | "rx" | "all");
    let run_division = matches!(mode, "division" | "integral" | "all");

    if run_impossible {
        impossible_diffs.push(find_impossible_differential(ImpossibleDiffCipher::Aes {
            rounds: 4,
        })?);
        impossible_diffs.push(find_impossible_differential(ImpossibleDiffCipher::Feistel {
            rounds: 5,
            sbox: None,
        })?);
    }
    if run_boomerang {
        boomerangs.push(analyze_boomerang_bct(BoomerangCipher::Aes {
            upper_rounds: 2,
            lower_rounds: 2,
        })?);
        boomerangs.push(analyze_boomerang_bct(BoomerangCipher::ToySpn16 {
            name: "PRESENT-16".to_string(),
            sbox: PRESENT_SBOX.to_vec(),
            upper_rounds: 1,
            lower_rounds: 1,
        })?);
    }
    if run_rot_xor {
        rotational_xors.push(search_rotational_xor_arx(RxArxCipher::Speck32 {
            rounds: 3,
            rot: 1,
        })?);
        rotational_xors.push(search_rotational_xor_arx(RxArxCipher::ChaChaQuarterRound {
            rounds: 1,
            rot: 1,
        })?);
    }
    if run_division {
        division_properties.push(search_division_property(DivisionCipher::Aes {
            rounds: 3,
            active_bytes: 1,
        })?);
        division_properties.push(search_division_property(DivisionCipher::Present {
            rounds: 2,
            active_nibbles: 1,
        })?);
    }

    Ok(SymEnginesReport {
        mode: mode.to_string(),
        impossible_diffs,
        boomerangs,
        rotational_xors,
        division_properties,
    })
}

fn format_sym_engines_lines(rep: &SymEnginesReport, cfg: &RenderConfig) -> Vec<String> {
    let mut lines = vec![cfg.bold(&format!(
        "Pillar 6.4c Symmetric Cryptanalysis Engines (mode: {})",
        rep.mode
    ))];
    for imp in &rep.impossible_diffs {
        lines.push(format!(
            "  [Impossible-Diff] {} ({}r) -> found={} lrat_verified={} ({} steps) concrete={}/{}",
            cfg.cyan(&imp.cipher),
            imp.rounds,
            imp.impossible_found,
            imp.lrat_verified,
            imp.lrat_proof_steps,
            imp.concrete_hits,
            imp.concrete_trials
        ));
        lines.push(format!("    {}", imp.summary));
    }
    for boom in &rep.boomerangs {
        lines.push(format!(
            "  [Boomerang/BCT]   {} ({}+{}r) -> max_BCT={} weight={:.2} prob={:.3e} quartets={}/{} verified={}",
            cfg.cyan(&boom.cipher),
            boom.upper_rounds,
            boom.lower_rounds,
            boom.max_bct,
            boom.total_boomerang_weight,
            boom.predicted_boomerang_prob,
            boom.quartet_hits,
            boom.quartet_trials,
            boom.verified
        ));
        lines.push(format!("    {}", boom.summary));
    }
    for rx in &rep.rotational_xors {
        lines.push(format!(
            "  [Rotational-XOR]  {} ({}r, rot={}) -> pred={:.5} empirical={}/{} ({:.5}) verified={}",
            cfg.cyan(&rx.cipher),
            rx.rounds,
            rx.rotation,
            rx.predicted_rx_prob,
            rx.empirical_hits,
            rx.empirical_trials,
            rx.empirical_prob,
            rx.verified
        ));
        lines.push(format!("    {}", rx.summary));
    }
    for div in &rep.division_properties {
        lines.push(format!(
            "  [Division-Prop]   {} ({}r) -> integral_found={} balanced_count={} lrat_verified={} xor_sum_zero={} verified={}",
            cfg.cyan(&div.cipher),
            div.rounds,
            div.integral_distinguisher_found,
            div.balanced_outputs.len(),
            div.lrat_verified,
            div.concrete_xor_sum_zero,
            div.verified
        ));
        lines.push(format!("    {}", div.summary));
    }
    lines
}

#[derive(Debug, Clone, serde::Serialize)]
struct TraceEquivItemReport {
    protocol: String,
    status: String,
    verdict: EquivVerdict,
}

fn format_trace_equiv_lines(items: &[TraceEquivItemReport], cfg: &RenderConfig) -> Vec<String> {
    let mut lines = vec![cfg.bold(&format!(
        "Pillar 6.2 Observational / Trace Equivalence ({} protocol(s))",
        items.len()
    ))];
    for item in items {
        match &item.verdict {
            EquivVerdict::Equivalent {
                nodes_explored,
                max_depth_reached,
                states_pruned_por,
                static_checks,
            } => {
                lines.push(format!(
                    "  {} `{}` — EQUIVALENT (nodes={nodes_explored}, depth={max_depth_reached}, por_pruned={states_pruned_por}, static_checks={static_checks})",
                    cfg.emerald("✓"),
                    cfg.cyan(&item.protocol)
                ));
            }
            EquivVerdict::Distinguished(trace) => {
                lines.push(format!(
                    "  {} `{}` — DISTINGUISHED (reexecuted_verified={}, nodes={})",
                    cfg.crimson("✗"),
                    cfg.cyan(&item.protocol),
                    trace.reexecuted_verified,
                    trace.nodes_explored
                ));
                lines.push(format!("    Summary : {}", trace.summary));
                match &trace.kind {
                    DistinguishKind::StaticEquivalence(w) => {
                        lines.push(format!(
                            "    Test    : {} (L: {} | R: {})",
                            w.test, w.left_outcome, w.right_outcome
                        ));
                    }
                    DistinguishKind::BranchDivergence {
                        thread_id,
                        reason,
                        left_passed,
                        right_passed,
                    } => {
                        lines.push(format!(
                            "    Branch  : thread `{thread_id}` {reason} (L={left_passed}, R={right_passed})"
                        ));
                    }
                    DistinguishKind::InputPatternDivergence {
                        thread_id,
                        recipe,
                        left_matched,
                        right_matched,
                    } => {
                        lines.push(format!(
                            "    Input   : thread `{thread_id}` recipe `{recipe}` (L={left_matched}, R={right_matched})"
                        ));
                    }
                }
                for (i, step) in trace.steps.iter().enumerate() {
                    lines.push(format!(
                        "    Step #{}: [{} | {}] {}",
                        i + 1,
                        step.thread_id,
                        step.action_kind,
                        step.detail
                    ));
                }
            }
            EquivVerdict::Inconclusive {
                reason,
                nodes_explored,
            } => {
                lines.push(format!(
                    "  {} `{}` — INCONCLUSIVE (nodes={nodes_explored}): {reason}",
                    cfg.amber("?"),
                    cfg.cyan(&item.protocol)
                ));
            }
        }
    }
    lines
}

#[derive(Debug, Clone, serde::Serialize)]
pub(crate) struct Ac4CircuitReport {
    target: String,
    prime: String,
    constraint_count: usize,
    private_vars: Vec<String>,
    status: String,
    linear_eliminated_count: Option<usize>,
    nonlinear_core_size: Option<usize>,
    free_vars: Vec<String>,
    witness_1: Option<BTreeMap<String, String>>,
    witness_2: Option<BTreeMap<String, String>>,
    unsat_row_indices: Vec<usize>,
    detail: String,
}

fn eval_const_bigint_ac4(expr: &Expr) -> Option<BigInt> {
    match expr {
        Expr::Int(n) => Some(BigInt::from(*n)),
        Expr::BigInt(s) => {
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
        Expr::Unary {
            op: UnaryOp::Neg,
            expr,
        } => Some(-eval_const_bigint_ac4(&expr.node)?),
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_const_bigint_ac4(&lhs.node)?;
            let r = eval_const_bigint_ac4(&rhs.node)?;
            match op {
                BinOp::Add => Some(l + r),
                BinOp::Sub => Some(l - r),
                BinOp::Mul => Some(l * r),
                BinOp::Pow => {
                    let e = u32::try_from(r).ok()?;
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

fn unwrap_ac4_type_arg_expr(arg: &proofoven_syntax::TypeArg) -> Option<&Spanned<Expr>> {
    match arg {
        proofoven_syntax::TypeArg::Expr(e) => Some(e),
        proofoven_syntax::TypeArg::Named { value, .. } => unwrap_ac4_type_arg_expr(value),
        proofoven_syntax::TypeArg::Type(_) | proofoven_syntax::TypeArg::Star => None,
    }
}

fn validate_ac4_prime_expr(expr: &Expr, label: &str) -> Result<BigInt, String> {
    let Some(cand) = eval_const_bigint_ac4(expr) else {
        return Err(format!("{label} modulus could not be evaluated to an integer"));
    };
    if !proofoven_solver::is_prime_bigint(&cand) {
        return Err(format!(
            "{label} modulus {cand} is not a prime >= 2; refusing finite-field AC4 audit"
        ));
    }
    Ok(cand)
}

fn resolve_ac4_top_prime(decls: &[&Spanned<TopDecl>]) -> Option<Result<BigInt, String>> {
    let mut found: Option<(BigInt, String)> = None;
    for d in decls {
        if let TopDecl::Const { name, value, .. } = &d.node {
            let upper = name.to_ascii_uppercase();
            if matches!(
                upper.as_str(),
                "FIELD_PRIME" | "ZK_PRIME" | "PRIME_MODULUS" | "MODULUS_P"
            ) {
                let cand = match validate_ac4_prime_expr(&value.node, &format!("const `{name}`")) {
                    Ok(p) => p,
                    Err(e) => return Some(Err(e)),
                };
                if let Some((prev, prev_name)) = &found {
                    if *prev != cand {
                        return Some(Err(format!(
                            "conflicting top-level modulus declarations: const `{prev_name}` = {prev} vs const `{name}` = {cand}"
                        )));
                    }
                } else {
                    found = Some((cand, name.clone()));
                }
            }
        }
    }
    found.map(|(p, _)| Ok(p))
}

fn resolve_ac4_circuit_prime(
    attrs: &[proofoven_syntax::Attr],
    state: &[(String, Spanned<Expr>)],
    public_params: &[proofoven_syntax::Param],
    private_params: &[proofoven_syntax::Param],
    top_prime: Option<&Result<BigInt, String>>,
    default_prime: &BigInt,
) -> Result<BigInt, String> {
    let mut declared: Option<(BigInt, String)> = None;
    let mut record = |cand_res: Result<BigInt, String>, label: String| -> Result<(), String> {
        let cand = cand_res?;
        if let Some((prev, prev_label)) = &declared {
            if *prev != cand {
                return Err(format!(
                    "conflicting field modulus declarations: {prev_label} = {prev} vs {label} = {cand}"
                ));
            }
        } else {
            declared = Some((cand, label));
        }
        Ok(())
    };

    for attr in attrs {
        if matches!(
            attr.name.to_ascii_lowercase().as_str(),
            "prime" | "field" | "modulus" | "fp"
        ) {
            let label = format!("@{}", attr.name);
            if let Some(arg) = attr.args.first() {
                record(validate_ac4_prime_expr(&arg.value.node, &label), label)?;
            } else {
                return Err(format!("{label} attribute is missing modulus argument"));
            }
        }
    }
    for (k, v) in state {
        if matches!(
            k.to_ascii_lowercase().as_str(),
            "p" | "prime" | "modulus" | "field_prime"
        ) {
            let label = format!("state.{k}");
            record(validate_ac4_prime_expr(&v.node, &label), label)?;
        }
    }
    for param in public_params.iter().chain(private_params.iter()) {
        if let Some(proofoven_syntax::TypeExpr::Named { path, args }) = &param.ty {
            let is_field = path.iter().any(|s| {
                matches!(
                    s.to_ascii_lowercase().as_str(),
                    "field" | "fp" | "gf" | "zp"
                )
            });
            if is_field {
                for a in args {
                    if let Some(e) = unwrap_ac4_type_arg_expr(a) {
                        record(
                            validate_ac4_prime_expr(&e.node, "Field(...)"),
                            format!("Field({})", param.name),
                        )?;
                    }
                }
            }
        }
    }
    if let Some(Err(err)) = top_prime {
        return Err(err.clone());
    }
    if let Some((p, _)) = declared {
        return Ok(p);
    }
    match top_prime {
        Some(res) => res.clone(),
        None => Ok(default_prime.clone()),
    }
}

fn expr_to_fp_poly(
    expr: &Expr,
    prime: &BigInt,
    ssa_env: &BTreeMap<String, String>,
) -> Option<FpPoly> {
    match expr {
        Expr::Int(n) => Some(FpPoly::constant(BigInt::from(*n), prime.clone())),
        Expr::BigInt(s) => {
            let cleaned = s.replace('_', "");
            let val = if let Some(hex) = cleaned
                .strip_prefix("0x")
                .or_else(|| cleaned.strip_prefix("0X"))
            {
                BigInt::parse_bytes(hex.as_bytes(), 16)?
            } else {
                BigInt::parse_bytes(cleaned.as_bytes(), 10)?
            };
            Some(FpPoly::constant(val, prime.clone()))
        }
        Expr::Ident(name) => {
            let resolved = ssa_env.get(name).unwrap_or(name);
            Some(FpPoly::var(resolved.clone(), prime.clone()))
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            expr,
        } => Some(expr_to_fp_poly(&expr.node, prime, ssa_env)?.neg()),
        Expr::Binary { op, lhs, rhs } => {
            let l = expr_to_fp_poly(&lhs.node, prime, ssa_env)?;
            let r = expr_to_fp_poly(&rhs.node, prime, ssa_env)?;
            match op {
                BinOp::Add => Some(l.add(&r)),
                BinOp::Sub => Some(l.sub(&r)),
                BinOp::Mul => Some(l.mul(&r)),
                BinOp::Pow => {
                    let e = match &rhs.node {
                        Expr::Int(v) if *v >= 0 => u32::try_from(*v).ok()?,
                        Expr::BigInt(_) => u32::try_from(eval_const_bigint_ac4(&rhs.node)?).ok()?,
                        _ => return None,
                    };
                    if e <= 32 {
                        Some(l.pow(e))
                    } else if l.terms.len() <= 1 && e <= 64 {
                        Some(l.pow(e))
                    } else {
                        None
                    }
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn extract_constraint_expr_polys(
    cond: &Expr,
    prime: &BigInt,
    ssa_env: &BTreeMap<String, String>,
    polys: &mut Vec<FpPoly>,
) -> usize {
    match cond {
        Expr::Bool(true) => 0,
        Expr::Bool(false) => {
            polys.push(FpPoly::constant(BigInt::from(1u32), prime.clone()));
            0
        }
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => {
            extract_constraint_expr_polys(&lhs.node, prime, ssa_env, polys)
                + extract_constraint_expr_polys(&rhs.node, prime, ssa_env, polys)
        }
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => {
            if let (Some(lp), Some(rp)) = (
                expr_to_fp_poly(&lhs.node, prime, ssa_env),
                expr_to_fp_poly(&rhs.node, prime, ssa_env),
            ) {
                polys.push(lp.sub(&rp));
                0
            } else {
                1
            }
        }
        Expr::Call { callee, args, .. } => {
            let is_assert = matches!(&callee.node, Expr::Ident(n) if matches!(
                n.to_ascii_lowercase().as_str(),
                "assert" | "require" | "verify"
            ));
            if is_assert && args.len() == 1 {
                extract_constraint_expr_polys(&args[0].value.node, prime, ssa_env, polys)
            } else {
                1
            }
        }
        _ => 1,
    }
}

fn eval_const_bool_ac4(expr: &Expr, prime: &BigInt, ssa_env: &BTreeMap<String, String>) -> Option<bool> {
    match expr {
        Expr::Bool(b) => Some(*b),
        Expr::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => Some(!eval_const_bool_ac4(&inner.node, prime, ssa_env)?),
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => match (
            eval_const_bool_ac4(&lhs.node, prime, ssa_env),
            eval_const_bool_ac4(&rhs.node, prime, ssa_env),
        ) {
            (Some(false), _) | (_, Some(false)) => Some(false),
            (Some(true), Some(true)) => Some(true),
            _ => None,
        },
        Expr::Binary {
            op: BinOp::Or,
            lhs,
            rhs,
        } => match (
            eval_const_bool_ac4(&lhs.node, prime, ssa_env),
            eval_const_bool_ac4(&rhs.node, prime, ssa_env),
        ) {
            (Some(true), _) | (_, Some(true)) => Some(true),
            (Some(false), Some(false)) => Some(false),
            _ => None,
        },
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => {
            let lp = expr_to_fp_poly(&lhs.node, prime, ssa_env)?;
            let rp = expr_to_fp_poly(&rhs.node, prime, ssa_env)?;
            let diff = lp.sub(&rp);
            if diff.is_zero() {
                Some(true)
            } else if diff.is_nonzero_constant() {
                Some(false)
            } else {
                None
            }
        }
        Expr::Binary {
            op: BinOp::Ne,
            lhs,
            rhs,
        } => {
            let lp = expr_to_fp_poly(&lhs.node, prime, ssa_env)?;
            let rp = expr_to_fp_poly(&rhs.node, prime, ssa_env)?;
            let diff = lp.sub(&rp);
            if diff.is_zero() {
                Some(false)
            } else if diff.is_nonzero_constant() {
                Some(true)
            } else {
                None
            }
        }
        Expr::Binary { op, lhs, rhs }
            if matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) =>
        {
            let l = eval_const_bigint_ac4(&lhs.node)?;
            let r = eval_const_bigint_ac4(&rhs.node)?;
            Some(match op {
                BinOp::Lt => l < r,
                BinOp::Le => l <= r,
                BinOp::Gt => l > r,
                BinOp::Ge => l >= r,
                _ => unreachable!(),
            })
        }
        _ => None,
    }
}

/// Extract polynomial constraints from a circuit body using SSA versioning for local
/// reassignments so `t = x + 1; t = t + 1` and `acc = w1; acc = acc + w2` never collapse
/// or produce false self-contradictions (`DEEP-SLV-12`, `AUD-CA-03`, `R5-EST-01`).
fn extract_circuit_polys(
    stmts: &[Spanned<Stmt>],
    prime: &BigInt,
    polys: &mut Vec<FpPoly>,
    ssa_env: &mut BTreeMap<String, String>,
    ssa_counter: &mut BTreeMap<String, usize>,
    ssa_locals: &mut Vec<String>,
    reserved_names: &BTreeSet<String>,
) -> usize {
    let mut non_poly_stmts = 0usize;
    for stmt in stmts {
        match &stmt.node {
            Stmt::Assert { cond, .. } | Stmt::Verify { cond, .. } | Stmt::Expr(cond) => {
                non_poly_stmts +=
                    extract_constraint_expr_polys(&cond.node, prime, ssa_env, polys);
            }
            Stmt::Assign {
                pattern: Pattern::Ident(var),
                value,
                ..
            } => {
                if let Some(vp) = expr_to_fp_poly(&value.node, prime, ssa_env) {
                    let count = ssa_counter.entry(var.clone()).or_insert(0);
                    let lhs_ssa = if *count == 0 && !reserved_names.contains(var) {
                        *count = 1;
                        var.clone()
                    } else {
                        *count += 1;
                        let mut cand = format!("{var}__ssa{}", *count);
                        while reserved_names.contains(&cand) || ssa_locals.contains(&cand) {
                            *count += 1;
                            cand = format!("{var}__ssa{}", *count);
                        }
                        cand
                    };
                    ssa_env.insert(var.clone(), lhs_ssa.clone());
                    ssa_locals.push(lhs_ssa.clone());
                    polys.push(FpPoly::var(lhs_ssa, prime.clone()).sub(&vp));
                } else {
                    non_poly_stmts += 1;
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => match eval_const_bool_ac4(&cond.node, prime, ssa_env) {
                Some(true) => {
                    non_poly_stmts += extract_circuit_polys(
                        then_branch,
                        prime,
                        polys,
                        ssa_env,
                        ssa_counter,
                        ssa_locals,
                        reserved_names,
                    );
                }
                Some(false) => {
                    if let Some(eb) = else_branch {
                        non_poly_stmts += extract_circuit_polys(
                            eb,
                            prime,
                            polys,
                            ssa_env,
                            ssa_counter,
                            ssa_locals,
                            reserved_names,
                        );
                    }
                }
                None => {
                    non_poly_stmts += 1;
                }
            },
            Stmt::Return(None) => {}
            Stmt::Return(Some(expr)) => match &expr.node {
                Expr::Bool(true) => {}
                Expr::Bool(false) => {
                    polys.push(FpPoly::constant(BigInt::from(1u32), prime.clone()));
                }
                Expr::Binary {
                    op: BinOp::Eq | BinOp::And,
                    ..
                }
                | Expr::Call { .. } => {
                    non_poly_stmts +=
                        extract_constraint_expr_polys(&expr.node, prime, ssa_env, polys);
                }
                _ => {
                    non_poly_stmts += 1;
                }
            },
            _ => {
                non_poly_stmts += 1;
            }
        }
    }
    non_poly_stmts
}

fn ac4_type_mentions_vis(ty: &proofoven_syntax::TypeExpr, vis_words: &[&str]) -> bool {
    match ty {
        proofoven_syntax::TypeExpr::Named { path, .. } => path.iter().any(|seg| {
            let l = seg.to_ascii_lowercase();
            vis_words.iter().any(|w| l.contains(w))
        }),
        _ => false,
    }
}

fn collect_ac4_top_decls<'a>(items: &'a [Spanned<TopDecl>], out: &mut Vec<&'a Spanned<TopDecl>>) {
    for item in items {
        out.push(item);
        match &item.node {
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => collect_ac4_top_decls(body, out),
            _ => {}
        }
    }
}

fn run_ac4_zk_audit(ast: &SourceFile) -> Vec<Ac4CircuitReport> {
    let mut decls = Vec::new();
    collect_ac4_top_decls(&ast.items, &mut decls);
    let default_prime = BigInt::from(65_537u64);
    let top_prime = resolve_ac4_top_prime(&decls);
    let mut reports = Vec::new();

    for decl in decls {
        let (target, pub_names, priv_names, stmts, prime_res) = match &decl.node {
            TopDecl::ZkTx {
                attrs,
                name,
                public_params,
                private_params,
                state,
                requires,
                ..
            } => {
                let p_res = resolve_ac4_circuit_prime(
                    attrs,
                    state,
                    public_params,
                    private_params,
                    top_prime.as_ref(),
                    &default_prime,
                );
                (
                    name.clone(),
                    public_params.iter().map(|x| x.name.clone()).collect::<Vec<_>>(),
                    private_params.iter().map(|x| x.name.clone()).collect::<Vec<_>>(),
                    requires.as_slice(),
                    p_res,
                )
            }
            TopDecl::Fn {
                attrs,
                name,
                params,
                body,
                ..
            } if attrs.iter().any(|a| {
                matches!(
                    a.name.to_ascii_lowercase().as_str(),
                    "circuit" | "zk" | "r1cs" | "plonk" | "zk_circuit"
                )
            }) =>
            {
                let mut pubs = Vec::new();
                let mut privs = Vec::new();
                for param in params {
                    let l = param.name.to_ascii_lowercase();
                    let ty_pub = param
                        .ty
                        .as_ref()
                        .is_some_and(|t| ac4_type_mentions_vis(t, &["public"]));
                    let ty_priv = param
                        .ty
                        .as_ref()
                        .is_some_and(|t| ac4_type_mentions_vis(t, &["private", "witness", "secret"]));
                    if ty_pub {
                        pubs.push(param.name.clone());
                    } else if ty_priv {
                        privs.push(param.name.clone());
                    } else if l.starts_with("pub_") || l == "public_input" {
                        pubs.push(param.name.clone());
                    } else {
                        // Fail closed: unqualified @circuit fn parameters are private witnesses.
                        privs.push(param.name.clone());
                    }
                }
                let p_res = resolve_ac4_circuit_prime(
                    attrs,
                    &[],
                    params,
                    &[],
                    top_prime.as_ref(),
                    &default_prime,
                );
                (name.clone(), pubs, privs, body.as_slice(), p_res)
            }
            _ => continue,
        };

        let prime = match prime_res {
            Ok(p) => p,
            Err(err) => {
                reports.push(Ac4CircuitReport {
                    target,
                    prime: "invalid".to_string(),
                    constraint_count: 0,
                    private_vars: priv_names,
                    status: "invalid_prime".to_string(),
                    linear_eliminated_count: None,
                    nonlinear_core_size: None,
                    free_vars: Vec::new(),
                    witness_1: None,
                    witness_2: None,
                    unsat_row_indices: Vec::new(),
                    detail: err,
                });
                continue;
            }
        };

        let reserved: BTreeSet<String> = pub_names
            .iter()
            .chain(priv_names.iter())
            .cloned()
            .collect();
        let mut ssa_env = BTreeMap::new();
        let mut ssa_counter = BTreeMap::new();
        let mut ssa_locals = Vec::new();
        let mut polys = Vec::new();
        let non_poly_stmts = extract_circuit_polys(
            stmts,
            &prime,
            &mut polys,
            &mut ssa_env,
            &mut ssa_counter,
            &mut ssa_locals,
            &reserved,
        );
        if non_poly_stmts > 0 {
            reports.push(Ac4CircuitReport {
                target,
                prime: prime.to_string(),
                constraint_count: polys.len(),
                private_vars: priv_names,
                status: "skipped_non_poly".to_string(),
                linear_eliminated_count: None,
                nonlinear_core_size: None,
                free_vars: Vec::new(),
                witness_1: None,
                witness_2: None,
                unsat_row_indices: Vec::new(),
                detail: format!(
                    "AC4 skipped: {non_poly_stmts} non-polynomial constraint/statement(s) outside pure F_{prime} fragment"
                ),
            });
            continue;
        }
        if polys.is_empty() && priv_names.is_empty() {
            continue;
        }

        let mut all_priv_names = priv_names.clone();
        for lv in ssa_locals {
            if !all_priv_names.contains(&lv) && !pub_names.contains(&lv) {
                all_priv_names.push(lv);
            }
        }

        let mut public_assign = BTreeMap::new();
        for (idx, pname) in pub_names.iter().enumerate() {
            let v = BigInt::from((idx as u64) + 3) % &prime;
            public_assign.insert(pname.clone(), v);
        }

        let ac4_res = solve_ac4_linear_first(
            &polys,
            &public_assign,
            &all_priv_names,
            &prime,
            SolverBudget::default(),
        );

        let rec = match ac4_res {
            Ac4Result::UniquelyDetermined {
                solved_vars,
                linear_eliminated_count,
                nonlinear_core_size,
            } => Ac4CircuitReport {
                target,
                prime: prime.to_string(),
                constraint_count: polys.len(),
                private_vars: priv_names,
                status: "uniquely_determined".to_string(),
                linear_eliminated_count: Some(linear_eliminated_count),
                nonlinear_core_size: Some(nonlinear_core_size),
                free_vars: Vec::new(),
                witness_1: Some(
                    solved_vars
                        .into_iter()
                        .map(|(k, v)| (k, v.to_string()))
                        .collect(),
                ),
                witness_2: None,
                unsat_row_indices: Vec::new(),
                detail: format!(
                    "AC4 linear-first verified unique witness over F_{prime} (linear_eliminated={linear_eliminated_count}, nonlinear_core={nonlinear_core_size})"
                ),
            },
            Ac4Result::UnderConstrained {
                free_vars,
                witness_1,
                witness_2,
            } => Ac4CircuitReport {
                target,
                prime: prime.to_string(),
                constraint_count: polys.len(),
                private_vars: priv_names,
                status: "under_constrained".to_string(),
                linear_eliminated_count: None,
                nonlinear_core_size: None,
                free_vars: free_vars.clone(),
                witness_1: Some(
                    witness_1
                        .into_iter()
                        .map(|(k, v)| (k, v.to_string()))
                        .collect(),
                ),
                witness_2: Some(
                    witness_2
                        .into_iter()
                        .map(|(k, v)| (k, v.to_string()))
                        .collect(),
                ),
                unsat_row_indices: Vec::new(),
                detail: format!(
                    "AC4 linear-first certified UNDER-CONSTRAINED over F_{prime} (free_vars=[{}]) with concretely verified dual witnesses w1 != w2",
                    free_vars.join(", ")
                ),
            },
            Ac4Result::OverConstrainedUnsat {
                unsat_row_indices,
                proof_summary,
            } => Ac4CircuitReport {
                target,
                prime: prime.to_string(),
                constraint_count: polys.len(),
                private_vars: priv_names,
                status: "over_constrained_unsat".to_string(),
                linear_eliminated_count: None,
                nonlinear_core_size: None,
                free_vars: Vec::new(),
                witness_1: None,
                witness_2: None,
                unsat_row_indices,
                detail: format!("AC4 linear-first certified OVER-CONSTRAINED UNSAT: {proof_summary}"),
            },
            Ac4Result::Unknown {
                reason,
                linear_eliminated_count,
                nonlinear_core_size,
            } => Ac4CircuitReport {
                target,
                prime: prime.to_string(),
                constraint_count: polys.len(),
                private_vars: priv_names,
                status: "unknown".to_string(),
                linear_eliminated_count: Some(linear_eliminated_count),
                nonlinear_core_size: Some(nonlinear_core_size),
                free_vars: Vec::new(),
                witness_1: None,
                witness_2: None,
                unsat_row_indices: Vec::new(),
                detail: format!(
                    "AC4 linear-first reduced {linear_eliminated_count} linear var(s) (nonlinear_core={nonlinear_core_size}): {reason}"
                ),
            },
        };
        reports.push(rec);
    }
    reports
}

fn format_ac4_lines(reports: &[Ac4CircuitReport], cfg: &RenderConfig) -> Vec<String> {
    let mut lines = vec![cfg.bold(&format!(
        "Pillar 6.4b Linear-First AC4 F_p Verifier ({} circuit(s))",
        reports.len()
    ))];
    for rep in reports {
        let icon = match rep.status.as_str() {
            "uniquely_determined" => cfg.emerald("✓"),
            "under_constrained" | "over_constrained_unsat" | "invalid_prime" => cfg.crimson("✗"),
            _ => cfg.amber("?"),
        };
        lines.push(format!(
            "  {icon} `{}` (F_{}, {} constraint(s)) — {}",
            cfg.cyan(&rep.target),
            rep.prime,
            rep.constraint_count,
            rep.detail
        ));
        if let (Some(w1), Some(w2)) = (&rep.witness_1, &rep.witness_2) {
            lines.push(format!("    w1: {w1:?}"));
            lines.push(format!("    w2: {w2:?}"));
        }
    }
    lines
}

#[allow(clippy::too_many_arguments)]
pub fn cmd_attack(
    file: Option<&Path>,
    pillar: Option<&str>,
    sym_mode: Option<&str>,
    plugins: &[String],
    certify_lrat: bool,
    tui: bool,
    target: Option<&str>,
    from_trace: Option<&Path>,
    params_raw: &[String],
    select_key_requested: bool,
    seed: Option<&str>,
    engine: Option<&str>,
    shadow: bool,
    cfg: &RenderConfig,
) -> i32 {
    let (sym_sel, sym_explicit, sym_label) = match parse_engine_selection(engine) {
        Ok(v) => v,
        Err(e) => {
            emit_io_error("attack", &e, cfg);
            return 1;
        }
    };
    let start = Instant::now();
    let attack_opts = match attack_options_for_seed(seed) {
        Ok(o) => o,
        Err(e) => {
            emit_io_error("attack", &e, cfg);
            return 1;
        }
    };
    let attack_seed_label = if attack_opts.deterministic {
        format!("deterministic 0x{:016x} (--seed)", attack_opts.seed)
    } else {
        format!("os-entropy 256-bit (0x{:016x})", attack_opts.seed)
    };
    let pillar_norm = pillar.unwrap_or("all").trim().to_ascii_lowercase();
    if !matches!(
        pillar_norm.as_str(),
        "all"
            | "sym"
            | "symmetric"
            | "nt"
            | "number-theory"
            | "proto"
            | "protocol"
            | "equiv"
            | "equivalence"
            | "trace-equiv"
            | "reduction"
            | "zk"
            | "ros"
            | "bv"
            | "bitvector"
    ) {
        emit_io_error(
            &pillar_norm,
            "invalid --pillar value (expected all|sym|nt|proto|equiv|reduction|zk|ros|bv)",
            cfg,
        );
        return 1;
    }

    let sym_mode_norm = sym_mode.map(|m| m.trim().to_ascii_lowercase());
    if let Some(ref sm) = sym_mode_norm
        && !matches!(
            sm.as_str(),
            "impossible" | "impossible-diff" | "boomerang" | "bct" | "rot-xor" | "rx" | "division" | "integral" | "all"
        )
    {
        emit_io_error(
            sm,
            "invalid --sym-mode value (expected impossible|boomerang|rot-xor|division|all)",
            cfg,
        );
        return 1;
    }

    let param_overrides = match parse_param_overrides(params_raw) {
        Ok(p) => p,
        Err(msg) => {
            emit_io_error("--param", &msg, cfg);
            return 1;
        }
    };
    // DS:EXT-GW5-165: Never auto-discover a sibling or CWD `target.json` when explicit
    // `--pillar`, `--engine`, `--plugin`, or `--sym-mode` is provided (unless `--target`,
    // `--select-key`, `--param`, or `--from-trace` explicitly requests targeted concrete audit).
    let has_explicit_audit_flag = pillar.is_some()
        || engine.is_some()
        || !plugins.is_empty()
        || sym_mode.is_some();
    let explicit_concrete_req = target.is_some()
        || from_trace.is_some()
        || select_key_requested
        || !params_raw.is_empty();
    let allow_auto_target_json = explicit_concrete_req || !has_explicit_audit_flag;

    let concrete_req = match resolve_concrete_request(
        file,
        target,
        from_trace,
        &param_overrides,
        select_key_requested,
        allow_auto_target_json,
        attack_opts,
    ) {
        Ok(req) => req,
        Err(msg) => {
            emit_io_error(
                target
                    .or_else(|| from_trace.map(|p| p.to_str()).flatten())
                    .or_else(|| file.and_then(|p| p.to_str()))
                    .unwrap_or("target"),
                &msg,
                cfg,
            );
            return 1;
        }
    };
    if let Some(req) = concrete_req {
        return emit_concrete_attack(
            req,
            select_key_requested,
            &pillar_norm,
            plugins,
            certify_lrat,
            attack_opts,
            cfg,
        );
    }

    let run_sym = certify_lrat
        || sym_mode_norm.is_some()
        || (plugins.is_empty() && matches!(pillar_norm.as_str(), "sym" | "symmetric" | "all"));
    let run_nt = plugins.is_empty() && matches!(pillar_norm.as_str(), "nt" | "number-theory" | "all");
    let run_bv = matches!(pillar_norm.as_str(), "bv" | "bitvector");
    let run_equiv = matches!(pillar_norm.as_str(), "equiv" | "equivalence" | "trace-equiv");
    let run_l1_proto = plugins.is_empty()
        && matches!(pillar_norm.as_str(), "all" | "proto" | "protocol" | "reduction");
    let run_plugins = !plugins.is_empty() || matches!(pillar_norm.as_str(), "zk" | "ros" | "all");
    let run_ac4 = matches!(pillar_norm.as_str(), "zk" | "all");

    let loaded = match file {
        Some(path) => match parse_and_lower_file(path, cfg) {
            Ok(l) => Some(l),
            Err(code) => return code,
        },
        None => None,
    };

    // TOOL-02: Validate all `detector` and `attack_model` plugin schemas up front.
    if let Some(ref l) = loaded {
        let schema_diags = DetectorRegistry::validate_oven_plugins(&l.ast);
        if !schema_diags.is_empty() {
            let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
            let exit_code = OvenVerdict::Raw.exit_code(false);
            if cfg.is_sarif() {
                cfg.print_json(&build_sarif("attack", &l.path, &l.source, &schema_diags));
                return exit_code;
            }
            if cfg.is_json() {
                cfg.print_json(&serde_json::json!({
                    "ok": false,
                    "verdict": OvenVerdict::Raw,
                    "file": l.path,
                    "pillar": pillar_norm,
                    "plugin": plugins.first(),
                    "plugins": plugins,
                    "elapsed_ms": elapsed_ms,
                    "exit_code": exit_code,
                    "diagnostics": schema_diags,
                }));
                return exit_code;
            }
            let sections = vec![
                vec![
                    format!("Target  {}", cfg.bold(&l.path)),
                    "Status  Invalid `detector` / `attack_model` plugin schema (E_PLUGIN_INVALID_SCHEMA)."
                        .to_string(),
                ],
                render_diagnostics(&l.path, &l.source, &schema_diags, cfg),
            ];
            print!(
                "{}",
                render_card(
                    "ProofOven Attack — Invalid Plugin Schema",
                    &format!(
                        "{} [{:.0}ms]",
                        cfg.verdict_badge(OvenVerdict::Raw),
                        elapsed_ms
                    ),
                    &sections,
                    cfg,
                    Some(cfg.verdict_border_rgb(OvenVerdict::Raw)),
                )
            );
            return exit_code;
        }

        // DS:EXT-GW5-140 & AUD-CLI-2: Collect ALL Stage-1 `Severity::Error` diagnostics
        // (not just `verdict_impact == OvenVerdict::Raw`), compute worst failing verdict
        // (promoting non-failing impacts to `Raw`), emit plain/JSON/SARIF, and exit with
        // that verdict's exit code (`rc=1`/`3`/`4`/`5`). When an explicit symbolic engine
        // was requested alongside a non-`Raw` error (e.g. `--engine tamarin` on nonce reuse),
        // continue into the unified `AttackFinalOutcome` ladder so `ModelIllformed` still
        // takes precedence while preserving Stage-1 diagnostics across all formats.
        let stage1_errors: Vec<DiagnosticEnvelope> = dedup_diagnostics(l.diagnostics.clone())
            .into_iter()
            .filter(|d| d.severity == Severity::Error)
            .collect();
        if !stage1_errors.is_empty() {
            let mut worst = OvenVerdict::Raw;
            let mut first = true;
            for d in &stage1_errors {
                let impact = match d.verdict_impact {
                    OvenVerdict::Baked
                    | OvenVerdict::Proofed
                    | OvenVerdict::NoClaims
                    | OvenVerdict::ParBaked => OvenVerdict::Raw,
                    other => other,
                };
                worst = if first {
                    first = false;
                    impact
                } else {
                    combine_verdict(worst, impact)
                };
            }
            if worst == OvenVerdict::Raw || !sym_explicit {
                let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
                let exit_code = worst.exit_code(false);
                if cfg.is_sarif() {
                    cfg.print_json(&build_sarif("attack", &l.path, &l.source, &stage1_errors));
                    return exit_code;
                }
                if cfg.is_json() {
                    cfg.print_json(&serde_json::json!({
                        "ok": false,
                        "verdict": worst,
                        "file": l.path,
                        "pillar": pillar_norm,
                        "plugin": plugins.first(),
                        "plugins": plugins,
                        "elapsed_ms": elapsed_ms,
                        "exit_code": exit_code,
                        "seed": format!("0x{:016x}", attack_opts.seed),
                        "seed_source": if attack_opts.deterministic { "deterministic" } else { "os" },
                        "diagnostics": stage1_errors,
                        "stage1_diagnostics": stage1_errors,
                        "report": {
                            "verdict": worst,
                            "witnesses": [],
                            "diagnostics": stage1_errors,
                        },
                    }));
                    return exit_code;
                }
                let (card_title, status_msg) = match worst {
                    OvenVerdict::Burnt => (
                        "ProofOven Attack — Static Security Error",
                        "Stage 1 static security check BURNT; fix errors before running `oven attack`.",
                    ),
                    OvenVerdict::BurntWeak => (
                        "ProofOven Attack — Weak Security Parameter",
                        "Stage 1 static security check flagged weak parameters or legacy primitive error.",
                    ),
                    OvenVerdict::Underbaked => (
                        "ProofOven Attack — Model Adequacy Error",
                        "Stage 1 adequacy gate blocked; fix errors before running `oven attack`.",
                    ),
                    _ => (
                        "ProofOven Attack — Static Check Error",
                        "Stage 1 static/type check failed; fix errors before running `oven attack`.",
                    ),
                };
                let display_errs = sanitize_diags_for_display(&stage1_errors, worst);
                let sections = vec![
                    vec![
                        format!("Target  {}", cfg.bold(&l.path)),
                        format!("Status  {status_msg}"),
                    ],
                    render_diagnostics(&l.path, &l.source, &display_errs, cfg),
                ];
                print!(
                    "{}",
                    render_card(
                        card_title,
                        &format!("{} [{:.0}ms]", cfg.verdict_badge(worst), elapsed_ms),
                        &sections,
                        cfg,
                        Some(cfg.verdict_border_rgb(worst)),
                    )
                );
                return exit_code;
            }
        }
    }

    let equiv_results: Option<Vec<TraceEquivItemReport>> = if run_equiv {
        let Some(ref l) = loaded else {
            emit_io_error(
                "attack",
                "`--pillar equiv` requires a `.oven` protocol file",
                cfg,
            );
            return 1;
        };
        match verify_oven_trace_equiv(&l.ir, &EquivBudget::default()) {
            Ok(pairs) => Some(
                pairs
                    .into_iter()
                    .map(|(protocol, verdict)| {
                        let status = match &verdict {
                            EquivVerdict::Equivalent { .. } => "equivalent",
                            EquivVerdict::Distinguished(_) => "distinguished",
                            EquivVerdict::Inconclusive { .. } => "inconclusive",
                        }
                        .to_string();
                        TraceEquivItemReport {
                            protocol,
                            status,
                            verdict,
                        }
                    })
                    .collect(),
            ),
            Err(e) => {
                emit_io_error(&l.path, &e, cfg);
                return 1;
            }
        }
    } else {
        None
    };

    let ac4_reports: Vec<Ac4CircuitReport> = if run_ac4
        || (run_bv && loaded.as_ref().is_some_and(|l| file_has_bv_targets(&l.ast)))
    {
        loaded
            .as_ref()
            .map(|l| run_ac4_zk_audit(&l.ast))
            .unwrap_or_default()
    } else {
        Vec::new()
    };

    // TOOL-03: Extract real targets from `<file.oven>` instead of auditing hardcoded toy probes.
    let mut horizon_notes: Vec<String> = Vec::new();
    let user_sboxes: Vec<(String, Vec<u8>)> = loaded
        .as_ref()
        .map(|l| extract_user_sboxes_from_ast(&l.ast))
        .unwrap_or_default();
    let user_sbox_reports: Vec<SBoxReport> = if loaded.is_some() && run_sym {
        user_sboxes
            .iter()
            .map(|(name, table)| analyze_sbox(name, table))
            .collect()
    } else {
        Vec::new()
    };

    let extracted_file_targets: Vec<ConcreteTarget> = if let (Some(path), Some(l)) = (file, &loaded)
        && (run_nt || run_sym)
    {
        extract_concrete_targets_for_file(path, &l.ast, seed)
    } else {
        Vec::new()
    };

    let mut file_audit_targets: Vec<ConcreteTarget> = Vec::new();
    if let Some(ref l) = loaded {
        if run_nt {
            let nt_only: Vec<ConcreteTarget> = extracted_file_targets
                .iter()
                .filter(|t| is_nt_concrete_target(t))
                .cloned()
                .collect();
            if nt_only.is_empty() && matches!(pillar_norm.as_str(), "nt" | "number-theory") {
                horizon_notes.push(format!("no concrete nt targets found in {}", l.path));
            }
            file_audit_targets.extend(nt_only);
        }
        if run_sym {
            let sbox_only: Vec<ConcreteTarget> = extracted_file_targets
                .iter()
                .filter(|t| matches!(t, ConcreteTarget::CustomSBox(_)))
                .cloned()
                .collect();
            file_audit_targets.extend(sbox_only);
        }
    }

    let mut file_concrete_audit: Option<ConcreteAuditReport> = if !file_audit_targets.is_empty() {
        let mut budget = AttackBudget::default();
        let policy = AuditPolicy::default();
        Some(audit_targets(&file_audit_targets, &policy, &mut budget))
    } else {
        None
    };

    let sym_engines_report: Option<SymEnginesReport> = if let Some(ref sm) = sym_mode_norm {
        if let Some(ref l) = loaded {
            match run_user_sym_engines(sm, &user_sboxes) {
                Ok(Some(rep)) => Some(rep),
                Ok(None) => {
                    horizon_notes.push(format!(
                        "no matching symmetric cipher/sbox targets for --sym-mode {sm} found in {}",
                        l.path
                    ));
                    None
                }
                Err(e) => {
                    emit_io_error(sm, &e, cfg);
                    return 1;
                }
            }
        } else {
            match run_sym_engines(sm) {
                Ok(rep) => Some(rep),
                Err(e) => {
                    emit_io_error(sm, &e, cfg);
                    return 1;
                }
            }
        }
    } else {
        None
    };

    // TOOL-03: Also run classical/Feistel/ECB evaluator probing on `--pillar sym` so
    // `caesar.oven --pillar sym` finds BRK-19 instead of returning `report: None`.
    let run_sym_l1 = loaded.is_some()
        && plugins.is_empty()
        && matches!(pillar_norm.as_str(), "sym" | "symmetric");
    let mut report = if run_l1_proto {
        loaded
            .as_ref()
            .map(|l| run_l1_falsifier_with_options(&l.ir, attack_opts))
    } else if run_sym_l1 {
        loaded
            .as_ref()
            .map(|l| {
                filter_sym_l1_report(
                    run_l1_falsifier_with_options(&l.ir, attack_opts),
                    &l.path,
                )
            })
    } else {
        None
    };

    // TOOL-06: reject unknown `--plugin` IDs instead of silently executing zero strategies.
    if !plugins.is_empty() {
        let mut registry = DetectorRegistry::with_builtins();
        if let Some(ref l) = loaded {
            let _ = registry.load_oven_plugins(&l.ast);
        }
        let known = registry.registered_ids();
        let unknown: Vec<&str> = plugins
            .iter()
            .filter(|p| !known.iter().any(|k| k.eq_ignore_ascii_case(p)))
            .map(String::as_str)
            .collect();
        if !unknown.is_empty() {
            emit_io_error(
                "--plugin",
                &format!(
                    "unknown plugin ID(s): {} (available: {})",
                    unknown.join(", "),
                    known.join(", ")
                ),
                cfg,
            );
            return 1;
        }
    }

    let mut plugin_report: Option<PluginAuditReport> = if run_plugins {
        loaded.as_ref().map(|l| {
            let mut registry = DetectorRegistry::with_builtins();
            let _ = registry.load_oven_plugins(&l.ast);
            let (pillar_filter, effective_plugins) = if !plugins.is_empty() {
                let pf = if pillar.is_none() {
                    None
                } else {
                    match pillar_norm.as_str() {
                        "zk" => Some("zk"),
                        "proto" | "protocol" => Some("protocol"),
                        "sym" | "symmetric" => Some("symmetric"),
                        "nt" | "number-theory" => Some("nt"),
                        "bv" | "bitvector" => Some("bv"),
                        "ros" => Some("ros"),
                        "reduction" => Some("reduction"),
                        _ => None,
                    }
                };
                (pf, plugins.to_vec())
            } else {
                match pillar_norm.as_str() {
                    "zk" => (Some("zk"), Vec::new()),
                    "ros" => (None, vec!["concurrent_ros".to_string()]),
                    "proto" | "protocol" => (Some("protocol"), Vec::new()),
                    _ => (None, Vec::new()),
                }
            };
            registry.run_filtered_many_with_options(
                &l.ast,
                &l.ir,
                pillar_filter,
                &effective_plugins,
                Some(attack_opts),
            )
        })
    } else {
        None
    };

    // TOOL-03: Only run standalone self-check BV probe when NO user file is provided.
    let bv_probe = if run_bv {
        if let Some(ref l) = loaded {
            if !file_has_bv_targets(&l.ast) {
                horizon_notes.push(format!("no concrete bv targets found in {}", l.path));
            }
            None
        } else {
            Some(run_bv_audit_probe())
        }
    } else {
        None
    };

    // TOOL-03 / DEEP-SLV-09: Never fabricate 4-round AES Wide Trail LRAT certification for user
    // files merely because an S-box table matches `AES_SBOX` (e.g. a 1-round toy cipher).
    let sym_result = if run_sym {
        if let Some(ref l) = loaded {
            if certify_lrat {
                if user_sboxes.is_empty() {
                    horizon_notes.push(format!(
                        "no sbox declarations found in {}; nothing to certify with --certify-lrat",
                        l.path
                    ));
                } else {
                    horizon_notes.push(format!(
                        "analyzed {} user-declared sbox(es) in {} (DDT/LAT/BCT/degree); 4-round AES Wide Trail LRAT requires a full ShiftRows+MixColumns SPN cipher specification and was not certified for this file",
                        user_sboxes.len(),
                        l.path
                    ));
                }
            }
            let has_sym_witness = report.as_ref().is_some_and(|r| !r.witnesses.is_empty());
            if matches!(pillar_norm.as_str(), "sym" | "symmetric")
                && !has_sym_witness
                && user_sboxes.is_empty()
            {
                horizon_notes.push(format!("no concrete sym targets found in {}", l.path));
            }
            None
        } else {
            let sbox = analyze_sbox("AES", &AES_SBOX);
            let cert = certify_aes_4round_active_sboxes();
            // Also verify render_active_sbox_heatmap directly on the 4x16 AES grid
            let mut grid = vec![vec![false; 16]; 4];
            for b in grid[0].iter_mut().take(4) {
                *b = true;
            }
            grid[1][0] = true;
            for b in grid[2].iter_mut().take(4) {
                *b = true;
            }
            for b in grid[3].iter_mut() {
                *b = true;
            }
            let heatmap = if cert.heatmap.is_empty() {
                render_active_sbox_heatmap(&grid)
            } else {
                cert.heatmap.clone()
            };
            Some((sbox, cert, heatmap))
        }
    } else {
        None
    };

    // TOOL-03: Never run hardcoded N=90581 / m=42 / p=1019 probe when auditing a user file.
    let nt_probe = if run_nt && loaded.is_none() {
        Some(run_nt_audit_probe())
    } else {
        None
    };

    // Wave W5: Reference Symbolic Protocol Engines (`tamarin 1.12.0` + `proverif 2.05`).
    let symbolic_pass = if let Some(ref l) = loaded
        && (run_l1_proto || sym_explicit || shadow)
    {
        run_symbolic_engines_for_file(
            &l.ast,
            &l.ir,
            sym_sel,
            sym_explicit,
            shadow,
            &sym_label,
            false,
        )
    } else {
        None
    };
    if let (Some(sp), Some(r)) = (&symbolic_pass, &mut report) {
        let (sw, sd) = symbolic_results_to_witnesses(sp, loaded.as_ref().map(|l| &l.ir), sym_explicit);
        if !sw.is_empty() {
            r.verdict = combine_verdict(r.verdict, OvenVerdict::Burnt);
            r.witnesses.extend(sw);
        }
        r.diagnostics.extend(sd);
    }
    let sym_has_disagreement = symbolic_pass
        .as_ref()
        .is_some_and(|sp| sp.disagreement_or_replay_failed);
    let sym_has_burnt = symbolic_pass.as_ref().is_some_and(|sp| {
        sp.results.iter().any(|r| r.verdict == EngineVerdictKind::Burnt)
            || sp.native_reports.iter().any(|nr| {
                matches!(nr.overall_verdict, MsrVerdict::AttackFound { .. })
                    || nr.property_results
                        .iter()
                        .any(|(_, v)| matches!(v, MsrVerdict::AttackFound { .. }))
            })
    });
    let sym_has_unavailable = symbolic_pass.as_ref().is_some_and(|sp| sp.unavailable);
    let sym_has_illformed = symbolic_pass
        .as_ref()
        .is_some_and(|sp| sp.model_illformed && sym_explicit);
    let sym_has_lowering_failed = symbolic_pass.as_ref().is_some_and(|sp| {
        sp.results.iter().any(|r| {
            r.verdict == EngineVerdictKind::Unknown
                && r.notes
                    .iter()
                    .any(|n| n.starts_with("symbolic lowering failed:"))
        })
    });
    let sym_has_unknown = symbolic_pass.as_ref().is_some_and(|sp| {
        sp.results.iter().any(|r| {
            r.verdict == EngineVerdictKind::Unknown
                && (sym_explicit
                    || r.notes
                        .iter()
                        .any(|n| n.starts_with("symbolic lowering failed:"))
                    || loaded
                        .as_ref()
                        .is_some_and(|l| protocol_has_security_header(&l.ir, &r.protocol_name)))
        }) || sp.native_reports.iter().any(|nr| {
            matches!(nr.overall_verdict, MsrVerdict::BudgetExhausted { .. })
                || nr.property_results
                    .iter()
                    .any(|(_, v)| matches!(v, MsrVerdict::BudgetExhausted { .. }))
        })
    });
    let sym_has_proved = symbolic_pass
        .as_ref()
        .is_some_and(|sp| sp.results.iter().any(|r| r.verdict == EngineVerdictKind::Proved));

    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    let has_l1_burnt = report.as_ref().is_some_and(|r| {
        r.verdict == OvenVerdict::Burnt
            || r.witnesses
                .iter()
                .any(|w| w.reexecuted_verified && w.diagnostic.verdict_impact == OvenVerdict::Burnt)
            || r.diagnostics
                .iter()
                .any(|d| d.severity == Severity::Error && d.verdict_impact == OvenVerdict::Burnt)
    });
    let has_l1_inconclusive = report.as_ref().is_some_and(|r| {
        r.diagnostics.iter().any(|d| d.code == "W_ATTACK_INCONCLUSIVE")
    });
    let has_l1_warnings = report.as_ref().is_some_and(|r| {
        r.witnesses.iter().any(|w| !w.reexecuted_verified)
            || r.diagnostics.iter().any(|d| {
                d.severity == Severity::Warning
                    || d.code == "W_HEURISTIC_FINDING"
                    || d.code == "W_ATTACK_INCONCLUSIVE"
            })
    });
    // TOOL-02: Only plugin findings with severity `error` (or critical/burnt) cause exit 5;
    // `warning` / `info` findings are reported without failing with exit 5.
    // Model-illformed `E_ZK_INVALID_MODULUS` maps to exit 1 (matching `cmd_bake`).
    let has_plugin_errors = plugin_report.as_ref().is_some_and(|pr| {
        pr.findings.iter().any(|f| {
            f.code != "E_ZK_INVALID_MODULUS"
                && matches!(
                    f.severity.trim().to_ascii_lowercase().as_str(),
                    "error" | "critical" | "burnt"
                )
        })
    });
    let has_plugin_warnings = plugin_report.as_ref().is_some_and(|pr| {
        pr.findings.iter().any(|f| {
            matches!(
                f.severity.trim().to_ascii_lowercase().as_str(),
                "warning" | "warn" | "info"
            )
        })
    });
    let has_equiv_distinguished = equiv_results
        .as_ref()
        .is_some_and(|evs| evs.iter().any(|e| e.status == "distinguished"));
    let has_equiv_inconclusive = equiv_results.as_ref().is_some_and(|evs| {
        evs.iter()
            .any(|e| matches!(e.verdict, EquivVerdict::Inconclusive { .. }))
    });
    let has_ac4_findings = ac4_reports
        .iter()
        .any(|r| r.status == "under_constrained" || r.status == "over_constrained_unsat");
    let has_ac4_invalid_prime = ac4_reports.iter().any(|r| r.status == "invalid_prime")
        || plugin_report.as_ref().is_some_and(|pr| {
            pr.findings.iter().any(|f| f.code == "E_ZK_INVALID_MODULUS")
        });
    let has_ac4_unknown = ac4_reports.iter().any(|r| r.status == "unknown");
    let bv_failed = bv_probe
        .as_ref()
        .is_some_and(|b| !b.unsat_verified || !b.sat_verified);
    let concrete_exit = file_concrete_audit
        .as_ref()
        .map(concrete_exit_code)
        .unwrap_or(0);
    let has_concrete_burnt = concrete_exit == 5;
    let has_concrete_weak = concrete_exit == 4;
    let stage1_error_diags: Vec<DiagnosticEnvelope> = loaded
        .as_ref()
        .map(|l| {
            dedup_diagnostics(
                l.diagnostics
                    .iter()
                    .filter(|d| d.severity == Severity::Error)
                    .cloned()
                    .collect(),
            )
        })
        .unwrap_or_default();
    let stage1_worst_impact: Option<OvenVerdict> = stage1_error_diags.iter().fold(None, |acc, d| {
        let impact = match d.verdict_impact {
            OvenVerdict::Baked
            | OvenVerdict::Proofed
            | OvenVerdict::NoClaims
            | OvenVerdict::ParBaked => OvenVerdict::Raw,
            other => other,
        };
        Some(acc.map_or(impact, |cur| combine_verdict(cur, impact)))
    });
    let has_stage1_burnt = stage1_worst_impact == Some(OvenVerdict::Burnt);

    // Opus:RT-6-10: Single unified `AttackFinalOutcome` driving exit code, plain card
    // title/badge/Result line/diagnostics, JSON `ok`/`verdict`/`diagnostics`, and SARIF.
    struct AttackFinalOutcome {
        verdict: OvenVerdict,
        exit_code: i32,
        ok: bool,
        json_verdict: serde_json::Value,
        card_title: &'static str,
        badge: String,
        border_rgb: (u8, u8, u8),
        result_label: String,
        horizon_override: Option<String>,
        has_findings: bool,
        has_inconclusive: bool,
        diagnostics: Vec<DiagnosticEnvelope>,
    }

    let mut merged_diags: Vec<DiagnosticEnvelope> = stage1_error_diags.clone();
    if let Some(ref r) = report {
        merged_diags.extend(r.diagnostics.clone());
        if r.diagnostics.is_empty() {
            for w in &r.witnesses {
                merged_diags.push(w.diagnostic.clone());
            }
        }
    }
    if let Some(ref pr) = plugin_report {
        for f in &pr.findings {
            let (d, _) = plugin_finding_to_diag(f);
            merged_diags.push(d);
        }
    }
    for rep in &ac4_reports {
        match rep.status.as_str() {
            "over_constrained_unsat" => merged_diags.push(
                DiagnosticEnvelope::error(
                    "E_ZK_OVERCONSTRAINED_INCONSISTENT",
                    OvenVerdict::Burnt,
                    Span::default(),
                    format!("AC4 `{}`: {}", rep.target, rep.detail),
                )
                .with_cause(BurnCause::AttackWitness),
            ),
            "under_constrained" => merged_diags.push(
                DiagnosticEnvelope::error(
                    "E_ZK_UNCONSTRAINED_WITNESS",
                    OvenVerdict::Burnt,
                    Span::default(),
                    format!("AC4 `{}`: {}", rep.target, rep.detail),
                )
                .with_cause(BurnCause::AttackWitness),
            ),
            "invalid_prime" => merged_diags.push(DiagnosticEnvelope::error(
                "E_ZK_INVALID_MODULUS",
                OvenVerdict::Raw,
                Span::default(),
                format!("AC4 `{}`: {}", rep.target, rep.detail),
            )),
            "unknown" => merged_diags.push(DiagnosticEnvelope::warning(
                "W_ATTACK_INCONCLUSIVE",
                Span::default(),
                format!("AC4 `{}`: {}", rep.target, rep.detail),
            )),
            _ => {}
        }
    }
    if let Some(ref evs) = equiv_results {
        for item in evs {
            match &item.verdict {
                EquivVerdict::Distinguished(trace) => merged_diags.push(
                    DiagnosticEnvelope::error(
                        "E_CA_ATTACK_VERIFIED",
                        OvenVerdict::Burnt,
                        Span::default(),
                        format!(
                            "Trace equivalence distinguished for protocol `{}`: {}",
                            item.protocol, trace.summary
                        ),
                    )
                    .with_cause(BurnCause::AttackWitness),
                ),
                EquivVerdict::Inconclusive { reason, .. } => {
                    merged_diags.push(DiagnosticEnvelope::warning(
                        "W_ATTACK_INCONCLUSIVE",
                        Span::default(),
                        format!(
                            "Trace equivalence inconclusive for protocol `{}`: {reason}",
                            item.protocol
                        ),
                    ));
                }
                EquivVerdict::Equivalent { .. } => {}
            }
        }
    }
    if let Some(ref ca) = file_concrete_audit {
        merged_diags.extend(ca.diagnostics.clone());
        if ca.diagnostics.is_empty() {
            for w in &ca.witnesses {
                merged_diags.push(w.diagnostic.clone());
            }
        }
    }
    if bv_failed {
        merged_diags.push(DiagnosticEnvelope::error(
            "E_CA_ATTACK_VERIFIED",
            OvenVerdict::Burnt,
            Span::default(),
            "Bit-vector audit probe failed verification.".to_string(),
        ));
    }
    if let Some(ref sp) = symbolic_pass {
        let (_, sd) =
            symbolic_results_to_witnesses(sp, loaded.as_ref().map(|l| &l.ir), sym_explicit);
        merged_diags.extend(sd);
    }
    let merged_diags = dedup_diagnostics(merged_diags);

    let sym_exit6 = if sym_has_disagreement {
        symbolic_pass.as_ref().map(symbolic_exit6_label)
    } else {
        None
    };

    let outcome_exit_code = if sym_has_disagreement {
        6
    } else if sym_explicit && sym_has_unavailable {
        3
    } else if has_l1_burnt
        || sym_has_burnt
        || has_plugin_errors
        || has_equiv_distinguished
        || has_ac4_findings
        || bv_failed
        || has_concrete_burnt
    {
        OvenVerdict::Burnt.exit_code(false)
    } else if has_ac4_invalid_prime || sym_has_illformed {
        1
    } else if let Some(s1_verdict) = stage1_worst_impact {
        s1_verdict.exit_code(false)
    } else if sym_has_unavailable || sym_has_lowering_failed {
        3
    } else if has_concrete_weak {
        OvenVerdict::BurntWeak.exit_code(false)
    } else if has_ac4_unknown
        || has_l1_inconclusive
        || has_equiv_inconclusive
        || sym_has_unknown
    {
        2
    } else {
        0
    };

    let outcome_verdict = match outcome_exit_code {
        5 => OvenVerdict::Burnt,
        4 => OvenVerdict::BurntWeak,
        1 => OvenVerdict::Raw,
        2 | 3 => OvenVerdict::Underbaked,
        _ => OvenVerdict::Baked,
    };
    let outcome_has_findings = has_l1_burnt
        || sym_has_burnt
        || sym_has_disagreement
        || sym_has_illformed
        || stage1_worst_impact.is_some()
        || has_plugin_errors
        || has_equiv_distinguished
        || has_ac4_findings
        || bv_failed
        || has_concrete_burnt
        || has_concrete_weak
        || has_ac4_invalid_prime;
    let outcome_has_inconclusive = has_l1_inconclusive
        || has_ac4_unknown
        || sym_has_unavailable
        || sym_has_lowering_failed
        || has_equiv_inconclusive
        || sym_has_unknown;
    let outcome_horizon_override = if let Some(lbl) = sym_exit6 {
        Some(lbl.to_string())
    } else if outcome_exit_code == 1 && (sym_has_illformed || has_ac4_invalid_prime) {
        Some("MODEL ILLFORMED".to_string())
    } else if outcome_exit_code == 3 && sym_has_unavailable {
        Some("ENGINE UNAVAILABLE".to_string())
    } else if outcome_exit_code == 3 && sym_has_lowering_failed {
        Some(proofoven_cryptanalysis::witness::INCONCLUSIVE_VERDICT_LABEL.to_string())
    } else {
        None
    };
    let outcome_json_verdict = match sym_exit6 {
        Some(lbl) => serde_json::Value::String(lbl.to_string()),
        None if outcome_exit_code == 3 && sym_has_unavailable => {
            serde_json::Value::String("ENGINE-UNAVAILABLE".to_string())
        }
        None if outcome_exit_code == 0 => serde_json::Value::Null,
        None => serde_json::to_value(outcome_verdict).unwrap_or(serde_json::Value::Null),
    };
    let (outcome_badge_head, outcome_border) = if let Some(lbl) = sym_exit6 {
        (lbl.to_string(), cfg.verdict_border_rgb(OvenVerdict::Burnt))
    } else if sym_explicit && sym_has_unavailable {
        ("ENGINE UNAVAILABLE".to_string(), (245, 194, 66))
    } else if has_l1_burnt
        || sym_has_burnt
        || has_plugin_errors
        || has_equiv_distinguished
        || has_ac4_findings
        || bv_failed
        || has_concrete_burnt
    {
        (
            "FINDINGS DETECTED".to_string(),
            cfg.verdict_border_rgb(OvenVerdict::Burnt),
        )
    } else if has_ac4_invalid_prime || sym_has_illformed {
        ("MODEL ILLFORMED".to_string(), (239, 68, 68))
    } else if has_stage1_burnt {
        (
            "FINDINGS DETECTED".to_string(),
            cfg.verdict_border_rgb(OvenVerdict::Burnt),
        )
    } else if stage1_worst_impact == Some(OvenVerdict::Underbaked) {
        (
            "UNDERBAKED".to_string(),
            cfg.verdict_border_rgb(OvenVerdict::Underbaked),
        )
    } else if stage1_worst_impact == Some(OvenVerdict::BurntWeak) {
        (
            "WEAK KEY / POLICY WARNING".to_string(),
            cfg.verdict_border_rgb(OvenVerdict::BurntWeak),
        )
    } else if sym_has_unavailable {
        ("ENGINE UNAVAILABLE".to_string(), (245, 194, 66))
    } else if sym_has_lowering_failed
        || has_l1_inconclusive
        || has_ac4_unknown
        || has_equiv_inconclusive
        || sym_has_unknown
    {
        ("INCONCLUSIVE".to_string(), (245, 194, 66))
    } else if has_concrete_weak {
        (
            "WEAK KEY / POLICY WARNING".to_string(),
            cfg.verdict_border_rgb(OvenVerdict::BurntWeak),
        )
    } else if sym_has_proved && !has_l1_warnings && !has_plugin_warnings {
        ("SYMBOLIC PROVED".to_string(), (52, 211, 153))
    } else if has_plugin_warnings || has_l1_warnings {
        ("WARNINGS DETECTED".to_string(), (245, 194, 66))
    } else if equiv_results.is_some() {
        ("TRACE EQUIVALENT".to_string(), (52, 211, 153))
    } else if bv_probe.is_some() {
        ("QF_BV + LRAT VERIFIED".to_string(), (52, 211, 153))
    } else if certify_lrat
        && sym_result
            .as_ref()
            .is_some_and(|(_, cert, _)| !cert.lrat_proof.is_empty())
    {
        ("LRAT CERTIFIED".to_string(), (52, 211, 153))
    } else {
        ("NO WITNESS".to_string(), (52, 211, 153))
    };
    let outcome_result_label = if let Some(lbl) = sym_exit6 {
        cfg.crimson(lbl)
    } else if sym_explicit && sym_has_unavailable {
        cfg.amber("ENGINE UNAVAILABLE")
    } else if has_l1_burnt || sym_has_burnt {
        cfg.crimson(&proofoven_cryptanalysis::witness::ATTACK_FOUND_VERDICT_LABEL)
    } else if has_ac4_invalid_prime {
        cfg.crimson("INVALID FIELD MODULUS (MODEL-ILLFORMED)")
    } else if sym_has_illformed {
        cfg.crimson("MODEL ILLFORMED")
    } else if has_stage1_burnt || has_plugin_errors || has_equiv_distinguished || has_ac4_findings || bv_failed || has_concrete_burnt {
        cfg.crimson(crate::render::FINDINGS_DETECTED_VERDICT_LABEL)
    } else if sym_has_unavailable {
        cfg.amber("ENGINE UNAVAILABLE")
    } else if sym_has_lowering_failed
        || has_l1_inconclusive
        || has_ac4_unknown
        || has_equiv_inconclusive
        || sym_has_unknown
    {
        cfg.amber(&proofoven_cryptanalysis::witness::INCONCLUSIVE_VERDICT_LABEL)
    } else if has_concrete_weak || stage1_worst_impact == Some(OvenVerdict::BurntWeak) {
        cfg.orange("WEAK KEY / POLICY WARNING")
    } else if stage1_worst_impact == Some(OvenVerdict::Underbaked) {
        cfg.amber("UNDERBAKED")
    } else if has_plugin_warnings || has_l1_warnings {
        cfg.amber(&outcome_badge_head)
    } else {
        cfg.emerald(&outcome_badge_head)
    };
    let outcome = AttackFinalOutcome {
        verdict: outcome_verdict,
        exit_code: outcome_exit_code,
        ok: outcome_exit_code == 0,
        json_verdict: outcome_json_verdict,
        card_title: "ProofOven Attack",
        badge: format!("{outcome_badge_head} [{:.0}ms]", elapsed_ms),
        border_rgb: outcome_border,
        result_label: outcome_result_label,
        horizon_override: outcome_horizon_override,
        has_findings: outcome_has_findings,
        has_inconclusive: outcome_has_inconclusive,
        diagnostics: merged_diags,
    };

    let exit_code = outcome.exit_code;
    let attack_verdict = outcome.verdict;
    let attack_has_findings = outcome.has_findings;
    let attack_has_inconclusive = outcome.has_inconclusive;

    if !stage1_error_diags.is_empty()
        && let Some(ref mut r) = report
    {
        let mut merged = stage1_error_diags.clone();
        merged.extend(r.diagnostics.clone());
        r.diagnostics = dedup_diagnostics(merged);
    }
    if let Some(ref mut r) = report {
        if matches!(exit_code, 1..=5) {
            r.verdict = attack_verdict;
        }
        reconcile_horizon_label(
            &mut r.horizon,
            attack_verdict,
            attack_has_inconclusive,
            attack_has_findings,
        );
        if let Some(ref ov) = outcome.horizon_override {
            r.horizon.verdict_label = ov.clone();
        }
    }
    if let Some(ref mut pr) = plugin_report {
        reconcile_horizon_label(
            &mut pr.epistemic_horizon,
            attack_verdict,
            attack_has_inconclusive,
            attack_has_findings,
        );
        if let Some(ref ov) = outcome.horizon_override {
            pr.epistemic_horizon.verdict_label = ov.clone();
        }
    }
    let mut pillar_horizon: Option<EpistemicHorizonReceipt> =
        if report.is_none() && plugin_report.is_none() && !horizon_notes.is_empty() {
            Some(EpistemicHorizonReceipt {
                verdict_label: NO_ATTACK_VERDICT_LABEL.to_string(),
                searched_attacks: vec![format!("pillar `{pillar_norm}` target extraction")],
                horizon_bounds: horizon_notes.join("; "),
                unmodeled_classes: vec![
                    "Targets not declared in the input `.oven` file are not synthesized or probed."
                        .to_string(),
                ],
            })
        } else {
            None
        };
    if let Some(ref mut h) = pillar_horizon {
        reconcile_horizon_label(h, attack_verdict, attack_has_inconclusive, attack_has_findings);
        if let Some(ref ov) = outcome.horizon_override {
            h.verdict_label = ov.clone();
        }
    }
    if let Some(ref mut ca) = file_concrete_audit {
        reconcile_horizon_label(
            &mut ca.horizon,
            attack_verdict,
            attack_has_inconclusive,
            attack_has_findings,
        );
        if let Some(ref ov) = outcome.horizon_override {
            ca.horizon.verdict_label = ov.clone();
        }
    }

    if tui && !cfg.is_json() && !cfg.is_sarif() {
        let target_label = loaded
            .as_ref()
            .map(|l| l.path.as_str())
            .unwrap_or("<standalone-audit>");
        let sym_ref = sym_result.as_ref().map(|(sbox, cert, _)| (sbox, cert));
        let mut app = AttackTuiApp::from_attack_outputs(
            target_label,
            &pillar_norm,
            report.as_ref(),
            plugin_report.as_ref(),
            sym_ref,
        );
        match run_attack_tui(&mut app) {
            Ok(true) => return exit_code,
            Ok(false) => {
                if !cfg.quiet {
                    eprintln!(
                        "note: `--tui` requested without an interactive TTY; falling back to standard attack report."
                    );
                }
            }
            Err(e) => {
                emit_io_error(target_label, &format!("Attack TUI error: {e}"), cfg);
                return 1;
            }
        }
    }

    if cfg.is_sarif() {
        let (target_uri, target_src) = match &loaded {
            Some(l) => (l.path.as_str(), l.source.as_str()),
            None => ("<pillar-audit>", ""),
        };
        cfg.print_json(&build_sarif_nonempty_on_failure(
            "attack",
            target_uri,
            target_src,
            &outcome.diagnostics,
            outcome.exit_code,
            "E_CA_ATTACK_VERIFIED",
            "ProofOven attack detected a finding.",
        ));
        return outcome.exit_code;
    }

    if cfg.is_json() {
        let mut report_json = report
            .as_ref()
            .and_then(|r| serde_json::to_value(r).ok())
            .unwrap_or(serde_json::Value::Null);
        if let Some(obj) = report_json.as_object_mut()
            && (sym_exit6.is_some() || matches!(outcome.exit_code, 1..=5))
        {
            obj.insert("verdict".to_string(), outcome.json_verdict.clone());
        }
        cfg.print_json(&serde_json::json!({
            "ok": outcome.ok,
            "verdict": outcome.json_verdict,
            "file": loaded.as_ref().map(|l| l.path.as_str()),
            "pillar": pillar_norm,
            "sym_mode": sym_mode_norm,
            "plugin": plugins.first(),
            "plugins": plugins,
            "certify_lrat": certify_lrat,
            "elapsed_ms": elapsed_ms,
            "exit_code": outcome.exit_code,
            "seed": format!("0x{:016x}", attack_opts.seed),
            "seed_source": if attack_opts.deterministic { "deterministic" } else { "os" },
            "diagnostics": outcome.diagnostics,
            "stage1_diagnostics": stage1_error_diags,
            "report": report_json,
            "plugin_audit": plugin_report,
            "ac4_audit": if ac4_reports.is_empty() { serde_json::Value::Null } else { serde_json::to_value(&ac4_reports).unwrap_or(serde_json::Value::Null) },
            "trace_equiv": equiv_results,
            "bv_audit": bv_probe,
            "symmetric": sym_result.as_ref().map(|(sbox, cert, heatmap)| serde_json::json!({
                "sbox": sbox,
                "lrat_cert": cert,
                "heatmap": heatmap,
            })),
            "user_sboxes": if user_sbox_reports.is_empty() { serde_json::Value::Null } else { serde_json::to_value(&user_sbox_reports).unwrap_or(serde_json::Value::Null) },
            "sym_engines": sym_engines_report,
            "number_theory": nt_probe,
            "concrete_audit": file_concrete_audit,
            "symbolic_engines": symbolic_pass,
            "horizon_notes": horizon_notes,
            "horizon": pillar_horizon,
        }));
        return outcome.exit_code;
    }

    let has_non_l1_plugin_findings = plugin_report.as_ref().is_some_and(|pr| {
        pr.findings
            .iter()
            .any(|f| f.strategy_id != "protocol_falsifier")
    });

    if has_l1_burnt
        && !sym_has_disagreement
        && !(sym_explicit && sym_has_unavailable)
        && !sym_has_illformed
        && !has_ac4_invalid_prime
        && !has_non_l1_plugin_findings
        && !certify_lrat
        && file_concrete_audit.is_none()
        && let (Some(l), Some(r)) = (&loaded, &report)
    {
        print!(
            "{}",
            render_burnt_card(
                "ProofOven Attack",
                &l.path,
                &l.source,
                r,
                elapsed_ms,
                cfg,
            )
        );
        return exit_code;
    }

    let mut sections = Vec::new();
    if let Some(ref l) = loaded {
        sections.push(vec![
            format!(
                "Target  {}  (pillar: {}{})",
                cfg.bold(&l.path),
                pillar_norm,
                if plugins.is_empty() {
                    String::new()
                } else {
                    format!(", plugin: {}", plugins.join(", "))
                }
            ),
            format!("Digest  {}", cfg.cyan(short_digest(&l.ir.blake3_digest))),
            format!("Result  {}", outcome.result_label),
            format!("Seed    {attack_seed_label}"),
        ]);
    } else {
        sections.push(vec![
            format!("Mode    Standalone Cryptanalysis Audit (pillar: {pillar_norm})"),
            format!(
                "LRAT    {}",
                if certify_lrat { "enabled" } else { "default" }
            ),
        ]);
    }

    if let Some(ref pr) = plugin_report {
        if !pr.findings.is_empty() {
            sections.push(format_plugin_finding_lines(&pr.findings, cfg));
        }
    }
    if !ac4_reports.is_empty() {
        sections.push(format_ac4_lines(&ac4_reports, cfg));
    }
    if let Some(ref evs) = equiv_results {
        sections.push(format_trace_equiv_lines(evs, cfg));
    }
    if let Some(ref bv) = bv_probe {
        sections.push(format_bv_audit_lines(bv, cfg));
    }
    if let Some((ref sbox, ref cert, ref heatmap)) = sym_result {
        sections.push(format_sym_audit_lines(sbox, cert, heatmap, cfg));
    } else if !user_sbox_reports.is_empty() {
        sections.push(format_user_sbox_lines(&user_sbox_reports, cfg));
    }
    if let Some(ref sym_eng) = sym_engines_report {
        sections.push(format_sym_engines_lines(sym_eng, cfg));
    }
    if let Some(ref probe) = nt_probe {
        sections.push(format_nt_audit_lines(probe, cfg));
    }
    if let Some(ref ca) = file_concrete_audit {
        sections.push(render_concrete_report_lines(ca, cfg));
    }
    if let Some(ref sp) = symbolic_pass {
        sections.push(format_symbolic_engine_lines(sp, cfg));
    }
    if let Some(ref l) = loaded {
        let errs: Vec<DiagnosticEnvelope> = outcome
            .diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .cloned()
            .collect();
        if !errs.is_empty() {
            let mut esec = vec![cfg.crimson("Diagnostics")];
            let display_errs = sanitize_diags_for_display(&errs, outcome.verdict);
            esec.extend(render_diagnostics_exit6_aware(&l.path, &l.source, &display_errs, cfg));
            sections.push(esec);
        }
        if !cfg.quiet {
            let inconc_warns: Vec<DiagnosticEnvelope> = outcome
                .diagnostics
                .iter()
                .filter(|d| d.severity == Severity::Warning && d.code == "W_ATTACK_INCONCLUSIVE")
                .cloned()
                .collect();
            if !inconc_warns.is_empty() {
                let mut wsec = vec![cfg.amber("Warnings")];
                let display_warns = sanitize_diags_for_display(&inconc_warns, outcome.verdict);
                wsec.extend(render_diagnostics(&l.path, &l.source, &display_warns, cfg));
                sections.push(wsec);
            }
        }
    }
    if !horizon_notes.is_empty() {
        let mut nsec = vec![cfg.bold("Horizon Notes")];
        for n in &horizon_notes {
            nsec.push(format!("  • {n}"));
        }
        sections.push(nsec);
    }
    let prefer_l1_horizon = report.as_ref().is_some_and(|r| {
        has_l1_inconclusive
            || has_l1_warnings
            || r.witnesses.iter().any(|w| w.reexecuted_verified)
    });
    if prefer_l1_horizon && let Some(ref r) = report {
        sections.push(format_horizon_lines(&r.horizon, cfg));
    } else if let Some(ref pr) = plugin_report {
        sections.push(format_horizon_lines(&pr.epistemic_horizon, cfg));
    } else if let Some(ref r) = report {
        sections.push(format_horizon_lines(&r.horizon, cfg));
    } else if let Some(ref h) = pillar_horizon {
        sections.push(format_horizon_lines(h, cfg));
    }

    print!(
        "{}",
        render_card(
            outcome.card_title,
            &outcome.badge,
            &sections,
            cfg,
            Some(outcome.border_rgb)
        )
    );
    outcome.exit_code
}

/// Diagnostic code emitted when `oven verify-cert --source <file.oven>` detects a
/// pre-checker header binding mismatch between a `ProofCertificateV1` and the `.oven` source.
pub const E_CERT_SOURCE_MISMATCH: &str = "E_CERT_SOURCE_MISMATCH";

fn flatten_source_decls<'a>(
    items: &'a [Spanned<TopDecl>],
    out: &mut Vec<&'a Spanned<TopDecl>>,
) {
    for item in items {
        out.push(item);
        match &item.node {
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => flatten_source_decls(body, out),
            _ => {}
        }
    }
}

/// Collect `(theorem_name, optional_claim_endpoints)` in exact DFS declaration order from the AST,
/// preserving distinct ordinal entries when multiple modules declare theorems with the same name (`Opus R2-8`).
fn source_theorem_ast_decls(ir: &TypedIr) -> Vec<(String, Option<(String, String, bool)>)> {
    let mut all = Vec::new();
    flatten_source_decls(&ir.ast.items, &mut all);
    let mut out = Vec::new();
    for d in all {
        match &d.node {
            TopDecl::Theorem { name, headers, .. } | TopDecl::Lemma { name, headers, .. } => {
                let endpoints = headers.claim.as_ref().and_then(|claim| {
                    if let Expr::Binary {
                        op:
                            BinOp::Indist
                            | BinOp::IndistComp
                            | BinOp::IndistStat
                            | BinOp::IndistPerf,
                        lhs,
                        rhs,
                    } = &claim.node
                    {
                        Some((
                            proofoven_prover::bound_algebra::format_expr_compact(&lhs.node),
                            proofoven_prover::bound_algebra::format_expr_compact(&rhs.node),
                            proofoven_prover::game_lower::expr_eq_ignore_span(&lhs.node, &rhs.node),
                        ))
                    } else {
                        None
                    }
                });
                out.push((name.clone(), endpoints));
            }
            _ => {}
        }
    }
    out
}

#[derive(Debug, Clone)]
struct ExpectedCertSlot {
    thm_idx: usize,
    report_thm_idx: Option<usize>,
    ast_thm_idx: Option<usize>,
    base_theorem_name: String,
    cert_name: String,
    case_suffix: Option<String>,
}

/// Build the exact ordinal `(thm_idx, case)` certificate slots for `--source` (`Opus R2-7` & `R2-8`),
/// pairing each `ir.theorem_items[thm_idx]` 1-to-1 with its own `prover_report.theorems[report_thm_idx]`
/// and `ast_theorems[ast_thm_idx]` by occurrence order rather than first-match `.find(|t| t.name == ...)`.
fn expected_per_case_cert_slots(
    ir: &TypedIr,
    prover_report: &ProverReport,
    ast_theorems: &[(String, Option<(String, String, bool)>)],
) -> Vec<ExpectedCertSlot> {
    let mut used_report = vec![false; prover_report.theorems.len()];
    let mut used_ast = vec![false; ast_theorems.len()];
    let mut slots = Vec::new();

    for (thm_idx, thm_item) in ir.theorem_items.iter().enumerate() {
        let report_thm_idx = prover_report
            .theorems
            .iter()
            .enumerate()
            .find(|(ri, rt)| !used_report[*ri] && rt.theorem_name == thm_item.name)
            .map(|(ri, _)| {
                used_report[ri] = true;
                ri
            });
        let ast_thm_idx = ast_theorems
            .iter()
            .enumerate()
            .find(|(ai, (aname, _))| !used_ast[*ai] && *aname == thm_item.name)
            .map(|(ai, _)| {
                used_ast[ai] = true;
                ai
            });

        let mut case_names: Vec<&str> = Vec::new();
        if let Some(ri) = report_thm_idx {
            for h in &prover_report.theorems[ri].hops {
                if !case_names.contains(&h.case_name.as_str()) {
                    case_names.push(h.case_name.as_str());
                }
            }
        }
        if case_names.len() > 1 {
            for case_name in case_names {
                let sanitized = proofoven_lean_bridge::emit::sanitize_ident(case_name);
                slots.push(ExpectedCertSlot {
                    thm_idx,
                    report_thm_idx,
                    ast_thm_idx,
                    base_theorem_name: thm_item.name.clone(),
                    cert_name: format!("{}__{}", thm_item.name, sanitized),
                    case_suffix: Some(sanitized),
                });
            }
        } else {
            slots.push(ExpectedCertSlot {
                thm_idx,
                report_thm_idx,
                ast_thm_idx,
                base_theorem_name: thm_item.name.clone(),
                cert_name: thm_item.name.clone(),
                case_suffix: None,
            });
        }
    }
    slots
}

/// Match a bundle certificate to an unmatched `ExpectedCertSlot`, preferring an exact
/// `(cert_name, claim_start, claim_end)` match so reordered bundles, `T`+`case` vs `T__case`
/// collisions (`Opus R2-7`), and same-named theorems across modules (`Opus R2-8`) each bind
/// to their exact slot without hijacking another theorem.
fn match_expected_cert_slot(
    cert_theorem_name: &str,
    cert_claim_start: &str,
    cert_claim_end: &str,
    expected_slots: &[ExpectedCertSlot],
    matched_slots: &[bool],
    ast_theorems: &[(String, Option<(String, String, bool)>)],
) -> Option<usize> {
    // 1. Prefer exact `(cert_name, claim_start, claim_end)` match among unmatched slots.
    if let Some((slot_idx, _)) = expected_slots.iter().enumerate().find(|(si, slot)| {
        !matched_slots[*si]
            && slot.cert_name == cert_theorem_name
            && slot
                .ast_thm_idx
                .and_then(|ai| ast_theorems.get(ai))
                .and_then(|(_, ep)| ep.as_ref())
                .is_some_and(|(lhs, rhs, _)| lhs == cert_claim_start && rhs == cert_claim_end)
    }) {
        return Some(slot_idx);
    }
    // 2. Fallback to exact `cert_name` among unmatched slots (so tampered endpoints are checked
    //    against that slot's own source theorem and rejected with an explicit mismatch).
    expected_slots
        .iter()
        .enumerate()
        .find(|(si, slot)| !matched_slots[*si] && slot.cert_name == cert_theorem_name)
        .map(|(si, _)| si)
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct SourceHopBinding {
    from: String,
    to: String,
    loss: proofoven_certcheck::RatBound,
}

fn canonical_bound(mut b: proofoven_certcheck::RatBound) -> proofoven_certcheck::RatBound {
    b.canonicalize();
    b
}

/// Extract the mechanically verified source proof hop chain for a specific ordinal
/// `ExpectedCertSlot` from a fresh prover run over `--source` (`Opus R2-7` & `R2-8`).
fn source_theorem_hops_for_slot(
    report: &ProverReport,
    slot: &ExpectedCertSlot,
) -> Result<Vec<SourceHopBinding>, String> {
    let thm = slot
        .report_thm_idx
        .and_then(|ri| report.theorems.get(ri))
        .ok_or_else(|| {
            format!(
                "theorem `{}` (slot #{}) not found in prover report",
                slot.base_theorem_name, slot.thm_idx
            )
        })?;
    let selected: Vec<&proofoven_prover::HopVerification> = match &slot.case_suffix {
        None => thm.hops.iter().collect(),
        Some(suffix) => thm
            .hops
            .iter()
            .filter(|h| proofoven_lean_bridge::emit::sanitize_ident(&h.case_name) == *suffix)
            .collect(),
    };
    if slot.case_suffix.is_some() && selected.is_empty() && !thm.hops.is_empty() {
        return Err(format!(
            "source proof case `{}` not found for theorem `{}`",
            slot.cert_name, slot.base_theorem_name
        ));
    }
    let mut out = Vec::with_capacity(selected.len());
    for (i, h) in selected.iter().enumerate() {
        if h.status != HopStatus::Verified {
            return Err(format!(
                "source theorem `{}` hop[{i}] ({} ~> {}) is not mechanically verified (status {:?})",
                slot.base_theorem_name, h.from_game, h.to_game, h.status
            ));
        }
        out.push(SourceHopBinding {
            from: h.from_game.clone(),
            to: h.to_game.clone(),
            loss: canonical_bound(parse_rat_bound(&h.loss_expr)),
        });
    }
    Ok(out)
}

#[allow(clippy::too_many_arguments)]
fn bind_claim_endpoints_and_hops(
    cert_idx: usize,
    cert_theorem_name: &str,
    slot: &ExpectedCertSlot,
    source_path: &Path,
    ast_theorems: &[(String, Option<(String, String, bool)>)],
    prover_report: &ProverReport,
    cert_claim_start: &str,
    cert_claim_end: &str,
    cert_hops: &[SourceHopBinding],
    source_games: &BTreeMap<String, proofoven_certcheck::GameIr>,
) -> Vec<String> {
    let mut mismatches = Vec::new();
    let src_claim = slot
        .ast_thm_idx
        .and_then(|ai| ast_theorems.get(ai))
        .and_then(|(_, ep)| ep.clone());
    let src_hops = match source_theorem_hops_for_slot(prover_report, slot) {
        Ok(h) => h,
        Err(e) => {
            mismatches.push(format!(
                "cert[{cert_idx}] (`{cert_theorem_name}`): source `{}` proof binding failed: {e}",
                source_path.display()
            ));
            return mismatches;
        }
    };

    // 1) Claim endpoints must equal the source theorem's claimed endpoints (or, for
    //    non-indistinguishability claims, the endpoints of its source proof chain).
    if let Some((lhs, rhs, identical)) = &src_claim {
        if cert_claim_start != lhs || cert_claim_end != rhs {
            mismatches.push(format!(
                "cert[{cert_idx}] (`{cert_theorem_name}`): claim endpoints mismatch (cert={} ~> {}, source={} ~> {})",
                cert_claim_start, cert_claim_end, lhs, rhs
            ));
        }
        if src_hops.is_empty() && !identical && cert_hops.is_empty() {
            mismatches.push(format!(
                "cert[{cert_idx}] (`{cert_theorem_name}`): empty hop chain cannot discharge non-identical source endpoints {} ~> {}",
                lhs, rhs
            ));
        }
    } else if !src_hops.is_empty() {
        let first_from = &src_hops[0].from;
        let last_to = &src_hops[src_hops.len() - 1].to;
        if cert_claim_start != first_from || cert_claim_end != last_to {
            mismatches.push(format!(
                "cert[{cert_idx}] (`{cert_theorem_name}`): claim endpoints mismatch (cert={} ~> {}, source proof={} ~> {})",
                cert_claim_start, cert_claim_end, first_from, last_to
            ));
        }
    } else {
        mismatches.push(format!(
            "cert[{cert_idx}] (`{cert_theorem_name}`): source theorem has no resolvable claim endpoints or proof hops in `{}`",
            source_path.display()
        ));
    }

    // 2) Certificate hop chain must match the source proof's hop chain exactly
    //    (length, endpoint games, and canonical losses).
    if cert_hops.len() != src_hops.len() {
        mismatches.push(format!(
            "cert[{cert_idx}] (`{cert_theorem_name}`): hop chain length mismatch (cert={}, source={})",
            cert_hops.len(),
            src_hops.len()
        ));
    } else {
        for (i, (ch, sh)) in cert_hops.iter().zip(src_hops.iter()).enumerate() {
            if ch.from != sh.from || ch.to != sh.to {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{cert_theorem_name}`): hop[{i}] endpoints mismatch (cert={} ~> {}, source={} ~> {})",
                    ch.from, ch.to, sh.from, sh.to
                ));
            }
            if ch.loss != sh.loss {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{cert_theorem_name}`): hop[{i}] loss mismatch (cert={:?}, source={:?})",
                    ch.loss, sh.loss
                ));
            }
        }
    }

    // 3) Claim endpoints and every hop endpoint must name concrete source games.
    let source_game_names: BTreeSet<&str> =
        source_games.keys().map(String::as_str).collect();
    let mut endpoint_names: Vec<&str> = vec![cert_claim_start, cert_claim_end];
    for h in cert_hops {
        endpoint_names.push(&h.from);
        endpoint_names.push(&h.to);
    }
    let mut seen = BTreeSet::new();
    for name in endpoint_names {
        if !seen.insert(name) {
            continue;
        }
        if !source_game_names.contains(name) {
            mismatches.push(format!(
                "cert[{cert_idx}] (`{cert_theorem_name}`): endpoint game `{name}` is not a concrete game defined in source `{}`",
                source_path.display()
            ));
        }
    }
    mismatches
}

/// G7: Structurally bind V1 hop `evidence` endpoints against the canonical re-synthesized
/// certificate from `--source` (forbids substituting `0 == 0` / `x == x`, swapping real↔ideal
/// traces, or changing reduction assumptions/factors while allowing any valid kernel-checked
/// rewrite `steps` connecting the exact canonical endpoints).
fn bind_hop_evidence_v1(
    cert_idx: usize,
    theorem_name: &str,
    hop_idx: usize,
    ce: &HopEvidence,
    re: &HopEvidence,
    mismatches: &mut Vec<String>,
) {
    match (ce, re) {
        (
            HopEvidence::CryptoExprEquiv {
                lhs: c_lhs,
                rhs: c_rhs,
                ..
            },
            HopEvidence::CryptoExprEquiv {
                lhs: r_lhs,
                rhs: r_rhs,
                ..
            },
        ) => {
            if c_lhs != r_lhs || c_rhs != r_rhs {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: CryptoExprEquiv endpoints mismatch against recompiled source (forged lhs/rhs)"
                ));
            }
        }
        (HopEvidence::Reduction(cr), HopEvidence::Reduction(rr)) => {
            if cr.assumption_name != rr.assumption_name {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: Reduction assumption_name mismatch (cert=`{}`, source=`{}`)",
                    cr.assumption_name, rr.assumption_name
                ));
            }
            // RT-GW1-9: Bind `Reduction.adversary_name` so forged/altered adversary names fail closed!
            if cr.adversary_name != rr.adversary_name {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: Reduction adversary_name mismatch (cert=`{}`, source=`{}`)",
                    cr.adversary_name, rr.adversary_name
                ));
            }
            if cr.advantage_factor != rr.advantage_factor {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: Reduction advantage_factor mismatch (cert={:?}, source={:?})",
                    cr.advantage_factor, rr.advantage_factor
                ));
            }
            if canonical_bound(cr.reduction_loss_term.clone())
                != canonical_bound(rr.reduction_loss_term.clone())
            {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: Reduction reduction_loss_term mismatch"
                ));
            }
            match (&cr.real_endpoint_trace, &rr.real_endpoint_trace) {
                (Some(ct), Some(rt)) => {
                    if ct.lhs != rt.lhs || ct.rhs != rt.rhs {
                        mismatches.push(format!(
                            "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: Reduction real_endpoint_trace endpoints mismatch against recompiled source"
                        ));
                    }
                }
                (None, None) => {}
                _ => {
                    mismatches.push(format!(
                        "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: Reduction real_endpoint_trace presence mismatch against recompiled source"
                    ));
                }
            }
            match (&cr.ideal_endpoint_trace, &rr.ideal_endpoint_trace) {
                (Some(ct), Some(rt)) => {
                    if ct.lhs != rt.lhs || ct.rhs != rt.rhs {
                        mismatches.push(format!(
                            "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: Reduction ideal_endpoint_trace endpoints mismatch against recompiled source"
                        ));
                    }
                }
                (None, None) => {}
                _ => {
                    mismatches.push(format!(
                        "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: Reduction ideal_endpoint_trace presence mismatch against recompiled source"
                    ));
                }
            }
        }
        (
            HopEvidence::HybridLift {
                count_expr: cc,
                inner: ci,
            },
            HopEvidence::HybridLift {
                count_expr: rc,
                inner: ri,
            },
        ) => {
            if cc != rc {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: HybridLift count_expr mismatch (cert=`{cc}`, source=`{rc}`)"
                ));
            }
            bind_hop_evidence_v1(cert_idx, theorem_name, hop_idx, ci, ri, mismatches);
        }
        (HopEvidence::CaseSplit { branches: cb }, HopEvidence::CaseSplit { branches: rb }) => {
            if cb.len() != rb.len() {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: CaseSplit branch count mismatch (cert={}, source={})",
                    cb.len(),
                    rb.len()
                ));
            } else {
                for (c_br, r_br) in cb.iter().zip(rb.iter()) {
                    bind_hop_evidence_v1(cert_idx, theorem_name, hop_idx, c_br, r_br, mismatches);
                }
            }
        }
        (HopEvidence::BadEvent(c), HopEvidence::BadEvent(r)) => {
            if c != r {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: BadEvent evidence mismatch against recompiled source"
                ));
            }
        }
        (HopEvidence::Statistical(c), HopEvidence::Statistical(r)) => {
            if c != r {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: Statistical evidence mismatch against recompiled source"
                ));
            }
        }
        (HopEvidence::QromO2h(c), HopEvidence::QromO2h(r)) => {
            if c != r {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: QromO2h evidence mismatch against recompiled source"
                ));
            }
        }
        (HopEvidence::HCoeff(c), HopEvidence::HCoeff(r)) => {
            if c != r {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: HCoeff evidence mismatch against recompiled source"
                ));
            }
        }
        (HopEvidence::Indiff(c), HopEvidence::Indiff(r)) => {
            if c != r {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: Indiff evidence mismatch against recompiled source"
                ));
            }
        }
        (HopEvidence::Agm(c), HopEvidence::Agm(r)) => {
            if c != r {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: Agm evidence mismatch against recompiled source"
                ));
            }
        }
        (HopEvidence::LeanWitness(c), HopEvidence::LeanWitness(r)) => {
            if c.theorem_name != r.theorem_name {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: LeanWitness theorem_name mismatch (cert=`{}`, source=`{}`)",
                    c.theorem_name, r.theorem_name
                ));
            }
            if c.axioms.is_empty()
                || c.axioms
                    .iter()
                    .any(|ax| !ALLOWED_LEAN_AXIOMS.contains(&ax.as_str()))
            {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: LeanWitness has empty or non-standard axioms ({:?})",
                    c.axioms
                ));
            }
        }
        (HopEvidence::LratUnsat { cnf: cc, .. }, HopEvidence::LratUnsat { cnf: rc, .. }) => {
            if cc != rc {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: LratUnsat CNF mismatch against recompiled source"
                ));
            }
        }
        (
            HopEvidence::LegacyRewriteEquiv {
                lhs: cl, rhs: cr, ..
            },
            HopEvidence::LegacyRewriteEquiv {
                lhs: rl, rhs: rr, ..
            },
        ) => {
            if cl != rl || cr != rr {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: LegacyRewriteEquiv endpoints mismatch against recompiled source"
                ));
            }
        }
        _ => {
            mismatches.push(format!(
                "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: evidence variant mismatch against recompiled source"
            ));
        }
    }
}

/// Canonical V1/V2 `protocol_name`, matching `emit_certcheck_v1` and `emit_certcheck_v2` exactly.
fn expected_v1_v2_protocol_name(ir: &TypedIr, prover_report: &ProverReport) -> String {
    ir.proto_items
        .first()
        .map(|p| p.name.clone())
        .unwrap_or_else(|| {
            derive_module_name(ir, prover_report)
                .rsplit('.')
                .next()
                .unwrap_or("ProofOvenModule")
                .to_string()
        })
}

/// Validate a certificate's declared `axioms` metadata: non-empty, only allowed Lean kernel
/// axioms, and no duplicates (Opus:RT-2-2).
fn check_cert_axioms_metadata(
    idx: usize,
    theorem_name: &str,
    axioms: &[String],
    mismatches: &mut Vec<String>,
) {
    if axioms.is_empty() {
        mismatches.push(format!(
            "cert[{idx}] (`{theorem_name}`): `axioms` list is empty (tampered/missing Lean axiom audit)"
        ));
        return;
    }
    let mut seen = BTreeSet::new();
    for ax in axioms {
        if !ALLOWED_LEAN_AXIOMS.contains(&ax.as_str()) {
            mismatches.push(format!(
                "cert[{idx}] (`{theorem_name}`): forbidden/non-standard axiom `{ax}` in `axioms`"
            ));
        } else if !seen.insert(ax.as_str()) {
            mismatches.push(format!(
                "cert[{idx}] (`{theorem_name}`): duplicate axiom `{ax}` in `axioms`"
            ));
        }
    }
}

/// Verify that every axiom actually printed by Lean `#print axioms` is allowed and declared
/// in the certificate's `axioms` list (Opus:RT-2-2).
fn check_v1_v2_lean_axioms_consistency(
    idx: usize,
    theorem_name: &str,
    cert_axioms: &[String],
    lean_res: &LeanCertResult,
    mismatches: &mut Vec<String>,
) {
    for ax in &lean_res.axioms_used {
        if !ALLOWED_LEAN_AXIOMS.contains(&ax.as_str()) {
            mismatches.push(format!(
                "cert[{idx}] (`{theorem_name}`): live Lean `#print axioms` reported forbidden axiom `{ax}`"
            ));
        } else if !cert_axioms.iter().any(|c| c == ax) {
            mismatches.push(format!(
                "cert[{idx}] (`{theorem_name}`): certificate `axioms` {cert_axioms:?} omits `{ax}` reported by live Lean `#print axioms` ({:?})",
                lean_res.axioms_used
            ));
        }
    }
}

fn check_cert_source_binding(
    certs: &[ProofCertificateV1],
    compiled: &proofoven_ir::CompileResult,
    source_path: &Path,
) -> Vec<String> {
    let ir = &compiled.ir;
    let mut mismatches = Vec::new();
    // W1-P2-29 + Kimi:RT-2-4: Run unified source-bake gates (Stage-1 static errors,
    // scheme round-trip auto-correctness, inline `test`/`property` execution).
    for (code, message) in
        check_source_bake_gates(&compiled.ir.ast, ir, &compiled.diagnostics, source_path, 0, None)
    {
        mismatches.push(format!(
            "source `{}` failed bake gate [{code}]: {message}",
            source_path.display()
        ));
    }
    let require_l3 =
        ir.level == Level::L3 || certs.iter().any(|c| c.rigor_level == RigorLevel::L3);
    let prover_report = prove_ir(
        ir,
        &ProverConfig {
            strict_l3: require_l3,
            ..ProverConfig::default()
        },
    );
    let expected_protocol_name = expected_v1_v2_protocol_name(ir, &prover_report);
    for d in prover_report
        .diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
    {
        mismatches.push(format!(
            "source `{}` failed prover check [{}]: {}",
            source_path.display(),
            d.code,
            d.message
        ));
    }
    for thm in &prover_report.theorems {
        if thm.admit_count > 0 {
            mismatches.push(format!(
                "source `{}` theorem `{}` contains {} open admit(s)",
                source_path.display(),
                thm.theorem_name,
                thm.admit_count
            ));
        }
    }
    // G7 / RT2-2-4 / Opus R2-7 & R2-8: Build exact ordinal `(thm_idx, case)` slots AND
    // re-synthesize canonical V1 certificate(s) from `--source` to enforce an exact 1-to-1
    // bijection without prefix-collision hijacking or duplicate-module shadowing!
    let ast_theorems = source_theorem_ast_decls(ir);
    let expected_slots = expected_per_case_cert_slots(ir, &prover_report, &ast_theorems);
    let mut matched_slots = vec![false; expected_slots.len()];

    let (recompiled_v1, recompiled_v1_errs) =
        emit_certcheck_v1_with_errors(ir, &prover_report, require_l3);
    for (thm_name, err) in &recompiled_v1_errs {
        mismatches.push(format!(
            "source `{}` theorem `{thm_name}` failed canonical V1 re-synthesis: {err}",
            source_path.display()
        ));
    }

    let mut matched_recompiled = vec![false; recompiled_v1.len()];
    let source_games = proofoven_lean_bridge::certcheck_v2_bridge::source_game_ir_map(ir);
    for (idx, cert) in certs.iter().enumerate() {
        // 1) Cryptographic TypedIR BLAKE3 digest binding
        if cert.typed_ir_blake3 != ir.blake3_digest {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): typed_ir_blake3 mismatch (cert={}, source={})",
                cert.theorem_name, cert.typed_ir_blake3, ir.blake3_digest
            ));
        }

        // 1b) Opus:RT-2-2: Bind `protocol_name` to canonical source module/protocol name
        if cert.protocol_name != expected_protocol_name {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): protocol_name mismatch (cert=`{}`, source=`{}`)",
                cert.theorem_name, cert.protocol_name, expected_protocol_name
            ));
        }

        // 2) Rigor level binding (exact L3 bidirectionality: source L3 cannot be downgraded
        //    AND an L3 certificate cannot be bound to a lower-level L0/L1/L2 source, RT3-W1-03).
        if ir.level == Level::L3 && cert.rigor_level != RigorLevel::L3 {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): rigor_level mismatch (cert={:?}, source=L3)",
                cert.theorem_name, cert.rigor_level
            ));
        } else if cert.rigor_level == RigorLevel::L3 && ir.level != Level::L3 {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): rigor_level mismatch (cert=L3, source={:?}; L3 certificates require a `level L3` source)",
                cert.theorem_name, ir.level
            ));
        }

        // 3) Exact ordinal `(thm_idx, case)` slot binding (Opus R2-7 & R2-8: prevents `T` + `case`
        //    vs `T__case` collision AND duplicate-name multi-module theorem shadowing!).
        let Some(slot_idx) = match_expected_cert_slot(
            &cert.theorem_name,
            &cert.claim_start,
            &cert.claim_end,
            &expected_slots,
            &matched_slots,
            &ast_theorems,
        ) else {
            if expected_slots.iter().any(|s| s.cert_name == cert.theorem_name) {
                mismatches.push(format!(
                    "cert[{idx}] (`{}`): duplicate V1 certificate for theorem/case already matched in source `{}`",
                    cert.theorem_name,
                    source_path.display()
                ));
            } else {
                let available: Vec<&str> =
                    expected_slots.iter().map(|s| s.cert_name.as_str()).collect();
                mismatches.push(format!(
                    "cert[{idx}]: theorem `{}` not declared in source `{}` (expected: [{}])",
                    cert.theorem_name,
                    source_path.display(),
                    available.join(", ")
                ));
            }
            continue;
        };
        matched_slots[slot_idx] = true;
        let slot = &expected_slots[slot_idx];
        let thm = &ir.theorem_items[slot.thm_idx];

        // 4) Declared assumptions binding (reject added/weakened or omitted assumptions)
        let src_assumptions: std::collections::BTreeSet<String> = thm
            .assuming
            .iter()
            .map(|a| a.trim())
            .filter(|a| !a.is_empty())
            .map(ToOwned::to_owned)
            .collect();
        let cert_assumptions: std::collections::BTreeSet<String> = cert
            .declared_assumptions
            .iter()
            .map(|a| a.trim())
            .filter(|a| !a.is_empty())
            .map(ToOwned::to_owned)
            .collect();
        if cert_assumptions != src_assumptions {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): declared_assumptions mismatch (cert={:?}, source={:?})",
                cert.theorem_name, cert_assumptions, src_assumptions
            ));
        }

        // 5) Claimed security bound binding (reject looser/weaker or altered bounds)
        let mut src_bound = parse_rat_bound(thm.bound.as_deref().unwrap_or("0"));
        src_bound.canonicalize();
        let mut cert_bound = cert.claimed_bound.clone();
        cert_bound.canonicalize();
        if cert_bound != src_bound {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): claimed_bound mismatch (cert={:?}, source={:?} from `{}`)",
                cert.theorem_name,
                cert_bound,
                src_bound,
                thm.bound.as_deref().unwrap_or("0")
            ));
        }

        // 6) Claim endpoints, endpoint games, and hop chain bound to this exact source theorem/slot
        let cert_hops: Vec<SourceHopBinding> = cert
            .hops
            .iter()
            .map(|h| SourceHopBinding {
                from: h.from_game.clone(),
                to: h.to_game.clone(),
                loss: canonical_bound(h.loss.clone()),
            })
            .collect();
        mismatches.extend(bind_claim_endpoints_and_hops(
            idx,
            &cert.theorem_name,
            slot,
            source_path,
            &ast_theorems,
            &prover_report,
            &cert.claim_start,
            &cert.claim_end,
            &cert_hops,
            &source_games,
        ));

        // 7) G7 + Opus:RT-2-2: Enforce non-empty, duplicate-free standard axioms list.
        check_cert_axioms_metadata(idx, &cert.theorem_name, &cert.axioms, &mut mismatches);

        // 8) G7 / RT2-2-4 / Opus R2-7 & R2-8: Exact 1-to-1 bijection against recompiled per-case
        //    V1 certificates, binding EVERY hop's `from_game`, `to_game`, `loss`, AND `evidence`!
        let rc_pos = recompiled_v1
            .iter()
            .enumerate()
            .find(|(rc_idx, r)| {
                !matched_recompiled[*rc_idx]
                    && r.theorem_name == cert.theorem_name
                    && r.claim_start == cert.claim_start
                    && r.claim_end == cert.claim_end
            })
            .or_else(|| {
                recompiled_v1
                    .iter()
                    .enumerate()
                    .find(|(rc_idx, r)| {
                        !matched_recompiled[*rc_idx] && r.theorem_name == cert.theorem_name
                    })
            })
            .map(|(rc_idx, _)| rc_idx);
        let Some(rc_idx) = rc_pos else {
            if recompiled_v1
                .iter()
                .any(|r| r.theorem_name == cert.theorem_name)
            {
                mismatches.push(format!(
                    "cert[{idx}] (`{}`): duplicate V1 certificate for theorem/case already matched in source `{}`",
                    cert.theorem_name,
                    source_path.display()
                ));
            } else {
                mismatches.push(format!(
                    "cert[{idx}] (`{}`): no canonical re-synthesized V1 certificate found in source `{}`",
                    cert.theorem_name,
                    source_path.display()
                ));
            }
            continue;
        };
        matched_recompiled[rc_idx] = true;
        let rc = &recompiled_v1[rc_idx];
        if cert.claim_start != rc.claim_start || cert.claim_end != rc.claim_end {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): claim endpoints mismatch against recompiled V1 cert (cert={} ~> {}, source={} ~> {})",
                cert.theorem_name, cert.claim_start, cert.claim_end, rc.claim_start, rc.claim_end
            ));
        }
        if cert.hops.len() != rc.hops.len() {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): hop count mismatch against recompiled V1 cert (cert={}, source={})",
                cert.theorem_name,
                cert.hops.len(),
                rc.hops.len()
            ));
        } else {
            for (hop_idx, (ch, rh)) in cert.hops.iter().zip(rc.hops.iter()).enumerate() {
                if ch.from_game != rh.from_game || ch.to_game != rh.to_game {
                    mismatches.push(format!(
                        "cert[{idx}] (`{}`) hop[{hop_idx}]: endpoints mismatch against recompiled V1 cert (cert={}->{}, source={}->{})",
                        cert.theorem_name, ch.from_game, ch.to_game, rh.from_game, rh.to_game
                    ));
                }
                if canonical_bound(ch.loss.clone()) != canonical_bound(rh.loss.clone()) {
                    mismatches.push(format!(
                        "cert[{idx}] (`{}`) hop[{hop_idx}]: loss mismatch against recompiled V1 cert",
                        cert.theorem_name
                    ));
                }
                bind_hop_evidence_v1(
                    idx,
                    &cert.theorem_name,
                    hop_idx,
                    &ch.evidence,
                    &rh.evidence,
                    &mut mismatches,
                );
            }
        }
    }

    // RT2-2-4 / Opus R2-7 & R2-8: Every expected `(thm_idx, case)` slot and every re-synthesized
    // V1 certificate MUST be covered (no partial omission!).
    for (slot_idx, slot) in expected_slots.iter().enumerate() {
        if !matched_slots[slot_idx] {
            mismatches.push(format!(
                "source `{}` declares theorem/case `{}` (from `{}`) which is omitted from V1 certificate bundle",
                source_path.display(),
                slot.cert_name,
                slot.base_theorem_name
            ));
        }
    }
    for (rc_idx, rc) in recompiled_v1.iter().enumerate() {
        if !matched_recompiled[rc_idx] {
            mismatches.push(format!(
                "source `{}` requires V1 certificate `{}` which is omitted from certificate bundle",
                source_path.display(),
                rc.theorem_name
            ));
        }
    }
    mismatches
}

fn check_cert_v2_source_binding(
    certs: &[ProofCertificateV2],
    compiled: &proofoven_ir::CompileResult,
    source_path: &Path,
) -> Vec<String> {
    let ir = &compiled.ir;
    let mut mismatches = Vec::new();
    // W1-P2-29 + Kimi:RT-2-4: Run unified source-bake gates (Stage-1 static errors,
    // scheme round-trip auto-correctness, inline `test`/`property` execution).
    for (code, message) in
        check_source_bake_gates(&compiled.ir.ast, ir, &compiled.diagnostics, source_path, 0, None)
    {
        mismatches.push(format!(
            "source `{}` failed bake gate [{code}]: {message}",
            source_path.display()
        ));
    }
    let require_l3 =
        ir.level == Level::L3 || certs.iter().any(|c| c.rigor_level == RigorLevel::L3);
    let prover_report = prove_ir(
        ir,
        &ProverConfig {
            strict_l3: require_l3,
            ..ProverConfig::default()
        },
    );
    let expected_protocol_name = expected_v1_v2_protocol_name(ir, &prover_report);
    for d in prover_report
        .diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
    {
        mismatches.push(format!(
            "source `{}` failed prover check [{}]: {}",
            source_path.display(),
            d.code,
            d.message
        ));
    }
    for thm in &prover_report.theorems {
        if thm.admit_count > 0 {
            mismatches.push(format!(
                "source `{}` theorem `{}` contains {} open admit(s)",
                source_path.display(),
                thm.theorem_name,
                thm.admit_count
            ));
        }
    }
    // RT2-2-4 / Opus R2-7 & R2-8: Compute the exact ordinal `(thm_idx, case)` slots and enforce
    // an exact 1-to-1 bijection with `certs` (rejecting omitted cases, duplicates, `T`+`case` vs
    // `T__case` collisions, and duplicate-name multi-module theorem shadowing!).
    let ast_theorems = source_theorem_ast_decls(ir);
    let expected_slots = expected_per_case_cert_slots(ir, &prover_report, &ast_theorems);
    let mut matched_slots = vec![false; expected_slots.len()];

    let source_games = proofoven_lean_bridge::certcheck_v2_bridge::source_game_ir_map(ir);
    for (idx, cert) in certs.iter().enumerate() {
        // 1) Cryptographic TypedIR BLAKE3 digest binding
        if cert.typed_ir_blake3 != ir.blake3_digest {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): typed_ir_blake3 mismatch (cert={}, source={})",
                cert.theorem_name, cert.typed_ir_blake3, ir.blake3_digest
            ));
        }

        // 1b) Opus:RT-2-2: Bind `protocol_name` to canonical source module/protocol name
        if cert.protocol_name != expected_protocol_name {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): protocol_name mismatch (cert=`{}`, source=`{}`)",
                cert.theorem_name, cert.protocol_name, expected_protocol_name
            ));
        }

        // 2) Rigor level binding (exact L3 bidirectionality: source L3 cannot be downgraded
        //    AND an L3 certificate cannot be bound to a lower-level L0/L1/L2 source, RT3-W1-03).
        if ir.level == Level::L3 && cert.rigor_level != RigorLevel::L3 {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): rigor_level mismatch (cert={:?}, source=L3)",
                cert.theorem_name, cert.rigor_level
            ));
        } else if cert.rigor_level == RigorLevel::L3 && ir.level != Level::L3 {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): rigor_level mismatch (cert=L3, source={:?}; L3 certificates require a `level L3` source)",
                cert.theorem_name, ir.level
            ));
        }

        // 3) Exact ordinal `(thm_idx, case)` slot binding (single-case `thm` or multi-case `thm__case`)
        let Some(slot_idx) = match_expected_cert_slot(
            &cert.theorem_name,
            &cert.claim_start,
            &cert.claim_end,
            &expected_slots,
            &matched_slots,
            &ast_theorems,
        ) else {
            if expected_slots.iter().any(|s| s.cert_name == cert.theorem_name) {
                mismatches.push(format!(
                    "cert[{idx}] (`{}`): duplicate V2 certificate for theorem/case already matched in source `{}`",
                    cert.theorem_name,
                    source_path.display()
                ));
            } else {
                let expected_names: Vec<&str> =
                    expected_slots.iter().map(|s| s.cert_name.as_str()).collect();
                mismatches.push(format!(
                    "cert[{idx}] (`{}`): does not match any expected per-case theorem in source `{}` (expected: [{}])",
                    cert.theorem_name,
                    source_path.display(),
                    expected_names.join(", ")
                ));
            }
            continue;
        };
        matched_slots[slot_idx] = true;
        let slot = &expected_slots[slot_idx];
        let thm = &ir.theorem_items[slot.thm_idx];

        // 4) Declared assumptions binding
        let src_assumptions: BTreeSet<String> = thm
            .assuming
            .iter()
            .map(|a| a.trim())
            .filter(|a| !a.is_empty())
            .map(ToOwned::to_owned)
            .collect();
        let cert_assumptions: BTreeSet<String> = cert
            .declared_assumptions
            .iter()
            .map(|a| a.trim())
            .filter(|a| !a.is_empty())
            .map(ToOwned::to_owned)
            .collect();
        if cert_assumptions != src_assumptions {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): declared_assumptions mismatch (cert={:?}, source={:?})",
                cert.theorem_name, cert_assumptions, src_assumptions
            ));
        }

        // 5) Claimed bound binding
        let mut src_bound = parse_rat_bound(thm.bound.as_deref().unwrap_or("0"));
        src_bound.canonicalize();
        let cert_bound = canonical_bound(cert.claimed_bound.clone());
        if cert_bound != src_bound {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): claimed_bound mismatch (cert={:?}, source={:?} from `{}`)",
                cert.theorem_name,
                cert_bound,
                src_bound,
                thm.bound.as_deref().unwrap_or("0")
            ));
        }

        // 6) Carried GameIr table must match concrete source AST games exactly
        for (game_name, game_ir) in &cert.games {
            match source_games.get(game_name) {
                Some(src_game) if src_game == game_ir => {}
                Some(_) => mismatches.push(format!(
                    "cert[{idx}] (`{}`): endpoint game `{game_name}` AST differs from source `{}`",
                    cert.theorem_name,
                    source_path.display()
                )),
                None => mismatches.push(format!(
                    "cert[{idx}] (`{}`): endpoint game `{game_name}` is not a concrete game defined in source `{}`",
                    cert.theorem_name,
                    source_path.display()
                )),
            }
        }

        // 7) Claim endpoints and hop chain bound to this exact source theorem/slot
        let cert_hops: Vec<SourceHopBinding> = cert
            .hops
            .iter()
            .map(|h| SourceHopBinding {
                from: h.from_game.clone(),
                to: h.to_game.clone(),
                loss: canonical_bound(h.loss.clone()),
            })
            .collect();
        mismatches.extend(bind_claim_endpoints_and_hops(
            idx,
            &cert.theorem_name,
            slot,
            source_path,
            &ast_theorems,
            &prover_report,
            &cert.claim_start,
            &cert.claim_end,
            &cert_hops,
            &source_games,
        ));

        // 8) Opus:RT-2-2: Enforce non-empty, duplicate-free standard axioms list (matching V1)
        check_cert_axioms_metadata(idx, &cert.theorem_name, &cert.axioms, &mut mismatches);
    }

    // RT2-2-4 / Opus R2-7 & R2-8: Every expected `(thm_idx, case)` V2 slot MUST be present!
    for (slot_idx, slot) in expected_slots.iter().enumerate() {
        if !matched_slots[slot_idx] {
            mismatches.push(format!(
                "source `{}` requires V2 certificate `{}` (from `{}`) which is omitted from certificate bundle",
                source_path.display(),
                slot.cert_name,
                slot.base_theorem_name
            ));
        }
    }
    mismatches
}

/// Detect whether raw JSON contains a duplicate key in any JSON object (for V2 arrays,
/// complementing `check_certificate_v2_json_with_limits`'s prescanner on single objects).
fn find_duplicate_json_key(raw: &str) -> Option<String> {
    let bytes = raw.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;

    fn skip_ws(bytes: &[u8], i: &mut usize) {
        while *i < bytes.len() && matches!(bytes[*i], b' ' | b'\t' | b'\r' | b'\n') {
            *i += 1;
        }
    }

    fn read_string(bytes: &[u8], i: &mut usize) -> Option<String> {
        if *i >= bytes.len() || bytes[*i] != b'"' {
            return None;
        }
        let start = *i;
        *i += 1;
        while *i < bytes.len() {
            match bytes[*i] {
                b'\\' => {
                    *i += 2;
                }
                b'"' => {
                    *i += 1;
                    return serde_json::from_slice::<String>(&bytes[start..*i]).ok();
                }
                _ => {
                    *i += 1;
                }
            }
        }
        None
    }

    enum Container {
        Obj(std::collections::BTreeSet<String>, bool), // (keys, expect_key)
        Arr,
    }

    let mut stack: Vec<Container> = Vec::new();
    while i < len {
        skip_ws(bytes, &mut i);
        if i >= len {
            break;
        }
        match bytes[i] {
            b'{' => {
                i += 1;
                stack.push(Container::Obj(std::collections::BTreeSet::new(), true));
            }
            b'[' => {
                i += 1;
                stack.push(Container::Arr);
            }
            b'}' | b']' => {
                i += 1;
                stack.pop();
            }
            b',' => {
                i += 1;
                if let Some(Container::Obj(_, expect_key)) = stack.last_mut() {
                    *expect_key = true;
                }
            }
            b':' => {
                i += 1;
                if let Some(Container::Obj(_, expect_key)) = stack.last_mut() {
                    *expect_key = false;
                }
            }
            b'"' => {
                let s = read_string(bytes, &mut i)?;
                if let Some(Container::Obj(keys, expect_key)) = stack.last_mut()
                    && *expect_key
                {
                    if !keys.insert(s.clone()) {
                        return Some(s);
                    }
                    *expect_key = false;
                }
            }
            _ => {
                i += 1;
            }
        }
    }
    None
}

fn detect_schema_version_v3(raw: &str) -> Option<bool> {
    let val: serde_json::Value = serde_json::from_str(raw).ok()?;
    match &val {
        serde_json::Value::Object(map) => {
            if map.get("schema_version").and_then(|v| v.as_u64()) == Some(3) {
                Some(false) // single V3 object
            } else {
                None
            }
        }
        serde_json::Value::Array(items) if !items.is_empty() => {
            if items
                .first()
                .and_then(|v| v.as_object())
                .and_then(|m| m.get("schema_version"))
                .and_then(|v| v.as_u64())
                == Some(3)
            {
                Some(true) // array of V3 objects
            } else {
                None
            }
        }
        _ => None,
    }
}

fn check_cert_v3_source_binding(
    certs: &[V3AnyCert],
    src_path: &Path,
) -> Result<(String, Vec<String>), String> {
    let src_text = fs::read_to_string(src_path)
        .map_err(|e| format!("failed to read `--source` file: {e}"))?;
    let ast = proofoven_syntax::parse(&src_text).map_err(|errs| {
        let joined = errs
            .iter()
            .map(|e| e.message.clone())
            .collect::<Vec<_>>()
            .join("; ");
        format!("failed to parse `--source` file: {joined}")
    })?;
    let compiled = lower_and_check(ast);
    let ir = &compiled.ir;
    let ir_digest = ir.blake3_digest.clone();
    let mut mismatches: Vec<String> = Vec::new();

    // Kimi:RT-2-4: Run unified source-bake gates (Stage-1 static errors, scheme round-trip
    // auto-correctness, inline `test`/`property` execution) so `--source` rejects mutated
    // files that `bake` burns (`rc=5`) or rejects (`rc=1`).
    for (code, message) in
        check_source_bake_gates(&compiled.ir.ast, ir, &compiled.diagnostics, src_path, 0, None)
    {
        mismatches.push(format!(
            "source `{}` failed bake gate [{code}]: {message}",
            src_path.display()
        ));
    }

    let prover_cfg = ProverConfig {
        strict_l3: ir.level == Level::L3,
        ..ProverConfig::default()
    };
    let prover_report = prove_ir(ir, &prover_cfg);
    for d in prover_report
        .diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
    {
        mismatches.push(format!(
            "source `{}` failed prover check [{}]: {}",
            src_path.display(),
            d.code,
            d.message
        ));
    }

    // W1-P2-29: Reject if ANY theorem in `--source` contains open `admit`s (even at L0-L2).
    for thm in &prover_report.theorems {
        if thm.admit_count > 0 {
            mismatches.push(format!(
                "source `{}` theorem `{}` contains {} open admit(s)",
                src_path.display(),
                thm.theorem_name,
                thm.admit_count
            ));
        }
    }

    // G3: Re-synthesize EVERY declared theorem in `--source` (NEVER skip theorems on the same
    // `scheme_name`, and NEVER let a single `HybridKemDem` cert cover multiple theorems!).
    let mut recompiled: Vec<(String, Option<String>, V3AnySynthesisOutcome)> = Vec::new();
    for thm in &prover_report.theorems {
        let scheme_name = thm
            .scheme_notion_claim
            .as_ref()
            .map(|c| c.scheme_name.clone());
        let synth = synthesize_any_v3_for_theorem(ir, thm);
        if !synth.rust_accepted || synth.certificate.is_none() {
            let detail = synth
                .failure_reason
                .as_deref()
                .unwrap_or("recompiled source theorem failed V3 verification");
            mismatches.push(format!(
                "source `{}` theorem `{}` failed V3 re-synthesis ({detail})",
                src_path.display(),
                thm.theorem_name
            ));
        }
        recompiled.push((thm.theorem_name.clone(), scheme_name, synth));
    }
    for thm_item in &ir.theorem_items {
        if !prover_report
            .theorems
            .iter()
            .any(|t| t.theorem_name == thm_item.name)
        {
            mismatches.push(format!(
                "source `{}` declares theorem `{}` which was not proved/re-synthesized",
                src_path.display(),
                thm_item.name
            ));
        }
    }

    // G3 / W1-P2-29: Enforce strict 1-to-1 coverage between EVERY theorem in `--source` and
    // distinct certificates in `certs` (so a single `HybridKemDem` cert cannot cover a 2nd
    // theorem like `hybrid_pke_false_ind_cca2` on the same `scheme_name`!).
    let mut cert_to_recompiled: Vec<Option<usize>> = vec![None; certs.len()];
    let mut used_certs: Vec<bool> = vec![false; certs.len()];

    for (r_idx, (thm_name, _scheme_name, synth)) in recompiled.iter().enumerate() {
        // First prefer exact kind + name + digest match on an unused cert.
        let exact_ci = certs.iter().enumerate().position(|(ci, cert)| {
            !used_certs[ci]
                && synth.certificate.as_ref().is_some_and(|rc| {
                    rc.kind_label() == cert.kind_label()
                        && rc.theorem_name() == cert.theorem_name()
                        && rc.core_blake3() == cert.core_blake3()
                })
        });
        // Fallback: match by theorem name on an unused cert so tampered digest/metadata
        // still produces precise mismatch diagnostics.
        let fallback_ci = exact_ci.or_else(|| {
            certs.iter().enumerate().position(|(ci, cert)| {
                !used_certs[ci] && cert_covers_theorem(cert.theorem_name(), thm_name)
            })
        });

        if let Some(ci) = fallback_ci {
            used_certs[ci] = true;
            cert_to_recompiled[ci] = Some(r_idx);
        } else {
            mismatches.push(format!(
                "source `{}` declares theorem `{thm_name}` which is not covered by a distinct certificate in `certs`",
                src_path.display()
            ));
        }
    }

    for (idx, cert) in certs.iter().enumerate() {
        let matched = cert_to_recompiled[idx].map(|r_idx| &recompiled[r_idx]);

        let Some((_thm_name, _scheme_name, synth)) = matched else {
            mismatches.push(format!(
                "cert[{idx}]: theorem/scheme `{}` (kind={}) not found in source `{}`",
                cert.theorem_name(),
                cert.kind_label(),
                src_path.display()
            ));
            continue;
        };

        if !synth.rust_accepted {
            let detail = synth
                .failure_reason
                .as_deref()
                .unwrap_or("recompiled source failed V3 semantic check");
            mismatches.push(format!(
                "cert[{idx}] (`{}`): recompiled source failed V3 verification ({detail})",
                cert.theorem_name()
            ));
        }

        let recompiled_digest = synth
            .certificate
            .as_ref()
            .map(|c| c.core_blake3())
            .or(synth.core_blake3.as_deref());
        match recompiled_digest {
            Some(recompiled_hex) if recompiled_hex == cert.core_blake3() => {}
            Some(recompiled_hex) => {
                mismatches.push(format!(
                    "cert[{idx}] (`{}`): core_blake3 mismatch (cert={}, recompiled={})",
                    cert.theorem_name(),
                    cert.core_blake3(),
                    recompiled_hex
                ));
            }
            None => {
                let detail = synth
                    .failure_reason
                    .as_deref()
                    .unwrap_or("failed to re-lower source theorem to CoreV3");
                mismatches.push(format!(
                    "cert[{idx}] (`{}`): source could not be lowered to CoreV3 ({detail})",
                    cert.theorem_name()
                ));
            }
        }

        if let Some(ref rc) = synth.certificate {
            if rc.kind_label() != cert.kind_label() || rc.theorem_name() != cert.theorem_name() {
                mismatches.push(format!(
                    "cert[{idx}] (`{}`): kind/name mismatch against recompiled source (cert={}/{}, recompiled={}/{})",
                    cert.theorem_name(),
                    cert.kind_label(),
                    cert.theorem_name(),
                    rc.kind_label(),
                    rc.theorem_name()
                ));
            }
            // RT-W1-1: Verify ALL certificate metadata fields match the freshly recompiled source cert
            // (prevents forging scheme_name, notion_name e.g. IND_CCA2, assumption_name, reduction_name,
            // trusted_instance, or cost_summary on a valid CoreV3 digest).
            match (cert, rc) {
                (V3AnyCert::IndCpaDdh(c), V3AnyCert::IndCpaDdh(r)) => {
                    for (field, cv, rv) in [
                        ("scheme_name", c.scheme_name.as_str(), r.scheme_name.as_str()),
                        ("notion_name", c.notion_name.as_str(), r.notion_name.as_str()),
                        ("assumption_name", c.assumption_name.as_str(), r.assumption_name.as_str()),
                        ("reduction_name", c.reduction_name.as_str(), r.reduction_name.as_str()),
                        ("cost_summary", c.cost_summary.as_str(), r.cost_summary.as_str()),
                    ] {
                        if cv != rv {
                            mismatches.push(format!(
                                "cert[{idx}] (`{}`): metadata field `{field}` mismatch (cert=`{cv}`, recompiled=`{rv}`)",
                                cert.theorem_name()
                            ));
                        }
                    }
                    if c.trusted_instance != r.trusted_instance {
                        mismatches.push(format!(
                            "cert[{idx}] (`{}`): metadata field `trusted_instance` mismatch (cert={:?}, recompiled={:?})",
                            cert.theorem_name(),
                            c.trusted_instance,
                            r.trusted_instance
                        ));
                    }
                }
                (V3AnyCert::EufCmaMac(c), V3AnyCert::EufCmaMac(r)) => {
                    for (field, cv, rv) in [
                        ("scheme_name", c.scheme_name.as_str(), r.scheme_name.as_str()),
                        ("notion_name", c.notion_name.as_str(), r.notion_name.as_str()),
                        ("assumption_name", c.assumption_name.as_str(), r.assumption_name.as_str()),
                        ("reduction_name", c.reduction_name.as_str(), r.reduction_name.as_str()),
                        ("claimed_guess_num", c.claimed_guess_num.as_str(), r.claimed_guess_num.as_str()),
                        ("claimed_guess_den", c.claimed_guess_den.as_str(), r.claimed_guess_den.as_str()),
                    ] {
                        if cv != rv {
                            mismatches.push(format!(
                                "cert[{idx}] (`{}`): metadata field `{field}` mismatch (cert=`{cv}`, recompiled=`{rv}`)",
                                cert.theorem_name()
                            ));
                        }
                    }
                }
                (V3AnyCert::Simulation(c), V3AnyCert::Simulation(r)) => {
                    for (field, cv, rv) in [
                        ("protocol_name", c.protocol_name.as_str(), r.protocol_name.as_str()),
                        ("functionality_name", c.functionality_name.as_str(), r.functionality_name.as_str()),
                    ] {
                        if cv != rv {
                            mismatches.push(format!(
                                "cert[{idx}] (`{}`): metadata field `{field}` mismatch (cert=`{cv}`, recompiled=`{rv}`)",
                                cert.theorem_name()
                            ));
                        }
                    }
                    if c.declared_leakage != r.declared_leakage
                        || c.modulus != r.modulus
                        || c.total_parties != r.total_parties
                        || c.threshold != r.threshold
                    {
                        mismatches.push(format!(
                            "cert[{idx}] (`{}`): simulation parameters mismatch against recompiled source",
                            cert.theorem_name()
                        ));
                    }
                }
                (V3AnyCert::HybridKemDem(c), V3AnyCert::HybridKemDem(r)) => {
                    for (field, cv, rv) in [
                        ("theorem_name", c.theorem_name.as_str(), r.theorem_name.as_str()),
                        ("scheme_name", c.scheme_name.as_str(), r.scheme_name.as_str()),
                        ("notion_name", c.notion_name.as_str(), r.notion_name.as_str()),
                        ("kem_param", c.kem_param.as_str(), r.kem_param.as_str()),
                        ("dem_param", c.dem_param.as_str(), r.dem_param.as_str()),
                    ] {
                        if cv != rv {
                            mismatches.push(format!(
                                "cert[{idx}] (`{}`): metadata field `{field}` mismatch (cert=`{cv}`, recompiled=`{rv}`)",
                                cert.theorem_name()
                            ));
                        }
                    }
                    if c.assumptions != r.assumptions
                        || c.claimed_kem_coeff != r.claimed_kem_coeff
                        || c.claimed_dem_coeff != r.claimed_dem_coeff
                    {
                        mismatches.push(format!(
                            "cert[{idx}] (`{}`): hybrid KEM-DEM parameters mismatch against recompiled source",
                            cert.theorem_name()
                        ));
                    }
                }
                _ => {}
            }
        }
    }

    Ok((ir_digest, mismatches))
}

struct ParsedV3CertEntry {
    cert: V3AnyCert,
    rust_ok: bool,
    rust_error: Option<String>,
}

fn is_json_parse_or_prescan_error(err: &str) -> bool {
    err.starts_with("strict JSON prescan rejected payload:") || err.starts_with("malformed ")
}

/// Parse a V3 certificate JSON payload strictly (`MAX_JSON_BYTES`, duplicate keys,
/// `deny_unknown_fields`) while preserving semantic Rust rejection status so `--both`
/// can still execute Lean independently for bidirectional parity (Opus:RT-4-7).
fn parse_v3_any_cert_with_rust_result(raw: &str) -> Result<ParsedV3CertEntry, String> {
    if raw.len() > MAX_JSON_BYTES {
        return Err(format!(
            "strict JSON prescan rejected payload: size {} exceeds MAX_JSON_BYTES ({MAX_JSON_BYTES})",
            raw.len()
        ));
    }
    if let Some(dup_key) = find_duplicate_json_key(raw) {
        return Err(format!("duplicate JSON object key `{dup_key}`"));
    }
    let val: serde_json::Value =
        serde_json::from_str(raw).map_err(|e| format!("malformed V3 certificate JSON: {e}"))?;
    let kind = val.get("kind").and_then(|v| v.as_str());

    match kind {
        Some("euf_cma") => {
            let check = check_mac_cert_v3_json(raw);
            if !check.accepted
                && check
                    .error
                    .as_deref()
                    .is_some_and(is_json_parse_or_prescan_error)
            {
                return Err(check
                    .error
                    .unwrap_or_else(|| "ProofCertificateV3Mac rejected".to_string()));
            }
            let cert: ProofCertificateV3Mac = serde_json::from_str(raw)
                .map_err(|e| format!("malformed ProofCertificateV3Mac JSON: {e}"))?;
            Ok(ParsedV3CertEntry {
                cert: V3AnyCert::EufCmaMac(cert),
                rust_ok: check.accepted,
                rust_error: check.error,
            })
        }
        Some("simulation") => {
            let check = check_sim_cert_v3_json(raw);
            if !check.accepted
                && check
                    .error
                    .as_deref()
                    .is_some_and(is_json_parse_or_prescan_error)
            {
                return Err(check
                    .error
                    .unwrap_or_else(|| "ProofCertificateV3Sim rejected".to_string()));
            }
            let cert: ProofCertificateV3Sim = serde_json::from_str(raw)
                .map_err(|e| format!("malformed ProofCertificateV3Sim JSON: {e}"))?;
            Ok(ParsedV3CertEntry {
                cert: V3AnyCert::Simulation(cert),
                rust_ok: check.accepted,
                rust_error: check.error,
            })
        }
        Some("hybrid_kem_dem") => {
            let check = check_hybrid_cert_v3_json(raw);
            if !check.accepted
                && check
                    .error
                    .as_deref()
                    .is_some_and(is_json_parse_or_prescan_error)
            {
                return Err(check
                    .error
                    .unwrap_or_else(|| "ProofCertificateV3Hybrid rejected".to_string()));
            }
            let cert: ProofCertificateV3Hybrid = serde_json::from_str(raw)
                .map_err(|e| format!("malformed ProofCertificateV3Hybrid JSON: {e}"))?;
            Ok(ParsedV3CertEntry {
                cert: V3AnyCert::HybridKemDem(cert),
                rust_ok: check.accepted,
                rust_error: check.error,
            })
        }
        _ => {
            let check = check_cert_v3_json(raw);
            if !check.accepted
                && check
                    .error
                    .as_deref()
                    .is_some_and(is_json_parse_or_prescan_error)
            {
                return Err(check
                    .error
                    .unwrap_or_else(|| "ProofCertificateV3 rejected".to_string()));
            }
            let cert: ProofCertificateV3 = serde_json::from_str(raw)
                .map_err(|e| format!("malformed ProofCertificateV3 JSON: {e}"))?;
            Ok(ParsedV3CertEntry {
                cert: V3AnyCert::IndCpaDdh(cert),
                rust_ok: check.accepted,
                rust_error: check.error,
            })
        }
    }
}

fn emit_v3_parse_or_rust_reject(
    cert_path: &Path,
    err_msg: &str,
    elapsed_us: u64,
    both_flag: bool,
    as_json: bool,
    cfg: &RenderConfig,
) -> i32 {
    if cfg.is_sarif() {
        let code = if err_msg.starts_with("duplicate JSON object key") {
            "E_CERT_DUPLICATE_JSON_KEY"
        } else {
            "E_CERT_MALFORMED_JSON"
        };
        emit_verify_cert_sarif(cert_path, code, err_msg, false, cfg);
    } else if as_json {
        let payload = serde_json::json!({
            "ok": false,
            "accepted": false,
            "schema_version": 3,
            "both": both_flag,
            "rust_elapsed_us": elapsed_us,
            "error": err_msg,
        });
        println!(
            "{}",
            serde_json::to_string_pretty(&payload).unwrap_or_default()
        );
    } else {
        let sections = vec![vec![
            format!("File     {}", cfg.bold(&cert_path.display().to_string())),
            "Schema   ProofCertificateV3 (schema_version = 3, CoreV3 semantic kernel)".to_string(),
            format!("Verdict  {} ({elapsed_us} µs)", cfg.crimson("✗ REJECTED")),
            format!("Reason   {err_msg}"),
        ]];
        print!(
            "{}",
            render_card(
                "ProofOven Verify-Cert (ProofCertificateV3)",
                "✗ REJECTED",
                &sections,
                cfg,
                Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
            )
        );
    }
    3
}

fn cmd_verify_cert_v3(
    cert_path: &Path,
    raw: &str,
    is_array: bool,
    source_path: Option<&Path>,
    lean_root_override: Option<&Path>,
    use_lean_or_both: bool,
    both_flag: bool,
    as_json: bool,
    cfg: &RenderConfig,
) -> i32 {
    // 1) Strict JSON parsing & Rust CoreV3 verification across all Spec 15 Slices 1-4
    let t0 = Instant::now();
    if raw.len() > MAX_JSON_BYTES {
        let err_msg = format!(
            "strict JSON prescan rejected payload: size {} exceeds MAX_JSON_BYTES ({MAX_JSON_BYTES})",
            raw.len()
        );
        return emit_v3_parse_or_rust_reject(
            cert_path,
            &err_msg,
            t0.elapsed().as_micros() as u64,
            both_flag,
            as_json,
            cfg,
        );
    }
    if let Some(dup_key) = find_duplicate_json_key(raw) {
        let err_msg = format!("duplicate JSON object key `{dup_key}`");
        return emit_v3_parse_or_rust_reject(
            cert_path,
            &err_msg,
            t0.elapsed().as_micros() as u64,
            both_flag,
            as_json,
            cfg,
        );
    }

    let entries: Vec<ParsedV3CertEntry> = if !is_array {
        match parse_v3_any_cert_with_rust_result(raw) {
            Ok(entry) => vec![entry],
            Err(err_msg) => {
                return emit_v3_parse_or_rust_reject(
                    cert_path,
                    &err_msg,
                    t0.elapsed().as_micros() as u64,
                    both_flag,
                    as_json,
                    cfg,
                );
            }
        }
    } else {
        let items = match serde_json::from_str::<Vec<serde_json::Value>>(raw) {
            Ok(l) if !l.is_empty() => l,
            Ok(_) => {
                emit_io_error(
                    &cert_path.display().to_string(),
                    "empty ProofCertificateV3 array",
                    cfg,
                );
                return 3;
            }
            Err(err) => {
                emit_io_error(&cert_path.display().to_string(), &err.to_string(), cfg);
                return 3;
            }
        };
        let mut parsed = Vec::with_capacity(items.len());
        for (idx, item) in items.iter().enumerate() {
            let item_raw = match serde_json::to_string(item) {
                Ok(s) => s,
                Err(e) => {
                    emit_io_error(&cert_path.display().to_string(), &e.to_string(), cfg);
                    return 3;
                }
            };
            match parse_v3_any_cert_with_rust_result(&item_raw) {
                Ok(entry) => parsed.push(entry),
                Err(err_msg) => {
                    let msg = format!("cert[{idx}]: {err_msg}");
                    return emit_v3_parse_or_rust_reject(
                        cert_path,
                        &msg,
                        t0.elapsed().as_micros() as u64,
                        both_flag,
                        as_json,
                        cfg,
                    );
                }
            }
        }
        parsed
    };
    let rust_elapsed_us = t0.elapsed().as_micros() as u64;

    // In pure-Rust mode (`--rust` / default), reject immediately on any Rust rejection.
    // Under `--lean` / `--both` (`use_lean_or_both`), DO NOT return early so Lean still
    // executes independently and bidirectional parity (`E_CERTCHECK_LEAN_DIVERGENCE`) holds.
    if !use_lean_or_both {
        for (idx, entry) in entries.iter().enumerate() {
            if !entry.rust_ok {
                let raw_err = entry
                    .rust_error
                    .as_deref()
                    .unwrap_or("ProofCertificateV3 rejected");
                let msg = if is_array {
                    format!("cert[{idx}]: {raw_err}")
                } else {
                    raw_err.to_string()
                };
                return emit_v3_parse_or_rust_reject(
                    cert_path,
                    &msg,
                    rust_elapsed_us,
                    both_flag,
                    as_json,
                    cfg,
                );
            }
        }
    }

    let certs: Vec<V3AnyCert> = entries.iter().map(|e| e.cert.clone()).collect();
    let rust_results: Vec<serde_json::Value> = entries
        .iter()
        .map(|e| {
            let mut obj = serde_json::json!({
                "accepted": e.rust_ok,
                "kind": e.cert.kind_label(),
                "theorem_name": e.cert.theorem_name(),
                "core_blake3": e.cert.core_blake3(),
            });
            if let Some(ref err) = e.rust_error {
                obj["error"] = serde_json::json!(err);
            }
            obj
        })
        .collect();
    let first_core = certs[0].core_blake3().to_string();
    let first_kind = certs[0].kind_label();

    // 2) Optional Source Recompilation & CoreV3 Digest Binding (`--source <file.oven>`)
    let mut source_typed_ir_blake3: Option<String> = None;
    if let Some(src_path) = source_path {
        match check_cert_v3_source_binding(&certs, src_path) {
            Ok((ir_digest, mismatches)) => {
                source_typed_ir_blake3 = Some(ir_digest.clone());
                if !mismatches.is_empty() {
                    if cfg.is_sarif() {
                        emit_verify_cert_sarif(
                            cert_path,
                            E_CERT_SOURCE_MISMATCH,
                            &mismatches.join("; "),
                            false,
                            cfg,
                        );
                    } else if as_json {
                        let payload = serde_json::json!({
                            "ok": false,
                            "accepted": false,
                            "schema_version": 3,
                            "kind": first_kind,
                            "both": both_flag,
                            "source_bound": true,
                            "source_matched": false,
                            "source_path": src_path.display().to_string(),
                            "source_typed_ir_blake3": ir_digest,
                            "core_blake3": first_core,
                            "cert_blake3": first_core,
                            "diagnostic_code": E_CERT_SOURCE_MISMATCH,
                            "source_mismatch_reasons": mismatches,
                        });
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&payload).unwrap_or_default()
                        );
                    } else {
                        let mut lines = vec![
                            format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                            format!(
                                "Schema   ProofCertificateV3 (schema_version = 3, kind = {first_kind})"
                            ),
                            format!("Source   {}", cfg.bold(&src_path.display().to_string())),
                            format!(
                                "Digest   core {}  ·  source IR {}",
                                cfg.cyan(&first_core),
                                cfg.cyan(short_digest(&ir_digest))
                            ),
                            format!(
                                "Verdict  {} ({E_CERT_SOURCE_MISMATCH})",
                                cfg.crimson("✗ REJECTED")
                            ),
                        ];
                        for reason in &mismatches {
                            lines.push(format!("  mismatch: {reason}"));
                        }
                        print!(
                            "{}",
                            render_card(
                                "ProofOven Verify-Cert (V3) — Source Binding Rejected",
                                E_CERT_SOURCE_MISMATCH,
                                &[lines],
                                cfg,
                                Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
                            )
                        );
                    }
                    return 3;
                }
            }
            Err(err) => {
                if cfg.is_sarif() {
                    emit_verify_cert_sarif(cert_path, E_CERT_SOURCE_MISMATCH, &err, false, cfg);
                } else if as_json {
                    let payload = serde_json::json!({
                        "ok": false,
                        "accepted": false,
                        "schema_version": 3,
                        "kind": first_kind,
                        "both": both_flag,
                        "source_bound": true,
                        "source_matched": false,
                        "source_path": src_path.display().to_string(),
                        "core_blake3": first_core,
                        "diagnostic_code": E_CERT_SOURCE_MISMATCH,
                        "source_mismatch_reasons": vec![err],
                    });
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&payload).unwrap_or_default()
                    );
                } else {
                    emit_io_error(&src_path.display().to_string(), &err, cfg);
                }
                return 3;
            }
        }
    }

    // 3) Live Lean 4 V3 Certification (`--lean` / `--both`)
    if use_lean_or_both {
        let root = match find_lean_root(lean_root_override) {
            Some(r) => r,
            None => {
                emit_io_error(
                    "verify-cert",
                    "E_LEAN_ROOT_INVALID: `--lean` / `--both` requires a Lean 4 workspace (`lean/` or `--lean-root <dir>`)",
                    cfg,
                );
                return 3;
            }
        };

        let mut lean_results: Vec<LeanV3CertResult> = Vec::with_capacity(certs.len());
        for cert in &certs {
            lean_results.push(certify_any_v3_with_lean(cert, Some(&root)));
        }
        let rust_ok = entries.iter().all(|e| e.rust_ok);
        let lean_ok = lean_results
            .iter()
            .all(|r| r.accepted && r.forbidden_axioms.is_empty());
        let all_agreed = entries.iter().zip(lean_results.iter()).all(|(e, lr)| {
            let l_ok = lr.accepted && lr.forbidden_axioms.is_empty();
            e.rust_ok == l_ok
        });
        let all_accepted = rust_ok && lean_ok;
        let total_lean_ms: u128 = lean_results.iter().map(|r| r.elapsed_ms).sum();
        let all_axioms: Vec<String> = lean_results
            .iter()
            .flat_map(|r| r.axioms.iter().cloned())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let forbidden_axioms: Vec<String> = lean_results
            .iter()
            .flat_map(|r| r.forbidden_axioms.iter().cloned())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let exit_code = if !all_agreed {
            4
        } else if all_accepted {
            0
        } else {
            3
        };

        if cfg.is_sarif() {
            let code = if !all_agreed {
                E_CERTCHECK_LEAN_DIVERGENCE
            } else if !forbidden_axioms.is_empty() {
                "E_LEAN_AXIOM_AUDIT_FAIL"
            } else {
                "E_CERT_REJECTED"
            };
            let msg = if !all_agreed {
                format!("{E_CERTCHECK_LEAN_DIVERGENCE}: ProofCertificateV3 Rust/Lean disagreement")
            } else {
                entries
                    .iter()
                    .filter_map(|e| e.rust_error.clone())
                    .chain(lean_results.iter().filter_map(|r| r.error.clone()))
                    .collect::<Vec<_>>()
                    .join("; ")
            };
            emit_verify_cert_sarif(cert_path, code, &msg, all_accepted && all_agreed, cfg);
        } else if as_json {
            let payload = serde_json::json!({
                "ok": all_accepted && all_agreed,
                "accepted": all_accepted && all_agreed,
                "schema_version": 3,
                "kind": first_kind,
                "both": both_flag,
                "source_bound": source_path.is_some(),
                "source_matched": source_path.is_some(),
                "source_path": source_path.map(|p| p.display().to_string()),
                "source_typed_ir_blake3": source_typed_ir_blake3,
                "core_blake3": first_core,
                "cert_blake3": first_core,
                "rust_ok": rust_ok,
                "lean_ok": lean_ok,
                "agreed": all_agreed,
                "parity_status": if all_agreed { "PARITY_OK" } else { E_CERTCHECK_LEAN_DIVERGENCE },
                "diagnostic_code": if !all_agreed { Some(E_CERTCHECK_LEAN_DIVERGENCE) } else { None },
                "axioms": all_axioms,
                "forbidden_axioms": forbidden_axioms,
                "rust_elapsed_us": rust_elapsed_us,
                "lean_elapsed_ms": total_lean_ms,
                "results": rust_results,
                "lean_results": lean_results,
            });
            println!(
                "{}",
                serde_json::to_string_pretty(&payload).unwrap_or_default()
            );
        } else {
            let status_label = if !all_agreed {
                cfg.crimson(E_CERTCHECK_LEAN_DIVERGENCE)
            } else if all_accepted {
                cfg.emerald("✓ ACCEPTED (ProofCertificateV3 · Dual-Certified: Rust + Lean 4 CoreV3)")
            } else {
                cfg.crimson("✗ REJECTED (ProofCertificateV3 · Rust + Lean 4 CoreV3)")
            };
            let mut lines = vec![
                format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                format!(
                    "Schema   ProofCertificateV3 (schema_version = 3, kind = {first_kind}, ProofOven.Kernel.CoreV3)"
                ),
                format!("Digest   {}", cfg.cyan(&first_core)),
                format!("Verdict  {status_label}"),
                format!(
                    "Axioms   [{}] (forbidden: {})",
                    all_axioms.join(", "),
                    forbidden_axioms.len()
                ),
                format!(
                    "Latency  proofoven-certcheck V3: {rust_elapsed_us} µs  ·  live Lean 4: {total_lean_ms} ms"
                ),
            ];
            if let Some(sp) = source_path {
                lines.push(format!(
                    "Source   {} (✓ recompiled CoreV3 digest matched)",
                    cfg.bold(&sp.display().to_string())
                ));
            } else {
                lines.push(
                    "Source   (unbound — pass --source <file.oven> to bind claims to source)"
                        .to_string(),
                );
            }
            for (idx, (e, lr)) in entries.iter().zip(lean_results.iter()).enumerate() {
                let l_ok = lr.accepted && lr.forbidden_axioms.is_empty();
                lines.push(format!(
                    "  cert[{idx}] rust_ok={} lean_ok={} agreed={}",
                    e.rust_ok,
                    l_ok,
                    e.rust_ok == l_ok
                ));
                if let Some(ref err) = e.rust_error {
                    lines.push(format!("  cert[{idx}] Rust error: {err}"));
                }
                if let Some(ref err) = lr.error {
                    lines.push(format!("  cert[{idx}] Lean error: {err}"));
                }
            }
            let border = if all_accepted && all_agreed {
                (52, 211, 153)
            } else {
                cfg.verdict_border_rgb(OvenVerdict::Burnt)
            };
            print!(
                "{}",
                render_card(
                    "ProofOven Verify-Cert V3 (ProofOven.Kernel.CoreV3)",
                    if !all_agreed {
                        E_CERTCHECK_LEAN_DIVERGENCE
                    } else if all_accepted {
                        "✓ ACCEPTED"
                    } else {
                        "✗ REJECTED"
                    },
                    &[lines],
                    cfg,
                    Some(border),
                )
            );
        }
        return exit_code;
    }

    // 4) Pure-Rust CoreV3 Verification (`--rust` / default)
    if cfg.is_sarif() {
        emit_verify_cert_sarif(cert_path, "", "", true, cfg);
    } else if as_json {
        let payload = serde_json::json!({
            "ok": true,
            "accepted": true,
            "schema_version": 3,
            "kind": first_kind,
            "both": false,
            "source_bound": source_path.is_some(),
            "source_matched": source_path.is_some(),
            "source_path": source_path.map(|p| p.display().to_string()),
            "source_typed_ir_blake3": source_typed_ir_blake3,
            "core_blake3": first_core,
            "cert_blake3": first_core,
            "rust_elapsed_us": rust_elapsed_us,
            "results": rust_results,
        });
        println!(
            "{}",
            serde_json::to_string_pretty(&payload).unwrap_or_default()
        );
    } else {
        let mut lines = vec![
            format!("File     {}", cfg.bold(&cert_path.display().to_string())),
            format!("Schema   ProofCertificateV3 (schema_version = 3, kind = {first_kind})"),
            format!("Digest   {}", cfg.cyan(&first_core)),
            format!(
                "Verdict  {} ({rust_elapsed_us} µs, {} cert(s))",
                cfg.emerald("✓ ACCEPTED (ProofCertificateV3 · Rust-Checked)"),
                certs.len()
            ),
        ];
        if let Some(sp) = source_path {
            lines.push(format!(
                "Source   {} (✓ recompiled CoreV3 digest matched)",
                cfg.bold(&sp.display().to_string())
            ));
        } else {
            lines.push(
                "Source   (unbound — pass --source <file.oven> to bind claims to source)"
                    .to_string(),
            );
        }
        for (idx, cert) in certs.iter().enumerate() {
            lines.push(format!(
                "  cert[{idx}] accepted (kind={}, name={})",
                cert.kind_label(),
                cert.theorem_name()
            ));
        }
        print!(
            "{}",
            render_card(
                "ProofOven Verify-Cert V3 (Rust-Checked: proofoven-certcheck)",
                "✓ ACCEPTED",
                &[lines],
                cfg,
                Some((52, 211, 153)),
            )
        );
    }
    0
}

fn detect_schema_version_v2(raw: &str) -> Option<bool> {
    let val: serde_json::Value = serde_json::from_str(raw).ok()?;
    match &val {
        serde_json::Value::Object(map) => {
            if map.get("schema_version").and_then(|v| v.as_u64()) == Some(2) {
                Some(false) // single V2 object
            } else {
                None
            }
        }
        serde_json::Value::Array(items) if !items.is_empty() => {
            if items
                .first()
                .and_then(|v| v.as_object())
                .and_then(|m| m.get("schema_version"))
                .and_then(|v| v.as_u64())
                == Some(2)
            {
                Some(true) // array of V2 objects
            } else {
                None
            }
        }
        _ => None,
    }
}

fn cmd_verify_cert_v2(
    cert_path: &Path,
    raw: &str,
    is_array: bool,
    source_path: Option<&Path>,
    lean_root_override: Option<&Path>,
    use_lean_or_both: bool,
    both_flag: bool,
    as_json: bool,
    cfg: &RenderConfig,
) -> i32 {
    let limits = CheckLimits::default();

    // 1) Strict JSON pre-scan & parsing (catches duplicate JSON keys, oversized/deep JSON, unknown fields)
    let (certs, prechecked_single): (Vec<ProofCertificateV2>, Option<(CertCheckResult, u64)>) =
        if !is_array {
            let t0 = Instant::now();
            let single_res = check_certificate_v2_json_with_limits(raw, &limits);
            let elapsed_us = t0.elapsed().as_micros() as u64;
            if matches!(
                single_res.reject_reason,
                Some(
                    RejectReason::DuplicateJsonKey { .. }
                        | RejectReason::MalformedJson { .. }
                        | RejectReason::ResourceLimitExceeded { .. }
                )
            ) {
                if cfg.is_sarif() {
                    let code = single_res
                        .diagnostic_code
                        .as_deref()
                        .unwrap_or("E_CERT_MALFORMED_JSON");
                    let msg = single_res
                        .reject_reason
                        .as_ref()
                        .map(|r| r.to_string())
                        .unwrap_or_else(|| "malformed V2 certificate JSON".to_string());
                    emit_verify_cert_sarif(cert_path, code, &msg, false, cfg);
                } else if as_json {
                    let payload = serde_json::json!({
                        "ok": false,
                        "accepted": false,
                        "schema_version": 2,
                        "both": both_flag,
                        "agreed": !use_lean_or_both,
                        "cert_blake3": single_res.cert_blake3,
                        "rust_elapsed_us": elapsed_us,
                        "hops_checked": single_res.hops_checked,
                        "lrat_proofs_checked": single_res.lrat_proofs_checked,
                        "diagnostic_code": single_res.diagnostic_code,
                        "reject_reason": single_res.reject_reason,
                    });
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&payload).unwrap_or_default()
                    );
                } else {
                    let msg = single_res
                        .reject_reason
                        .as_ref()
                        .map(|r| r.to_string())
                        .unwrap_or_else(|| "malformed V2 certificate JSON".to_string());
                    let sections = vec![vec![
                        format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                        "Schema   ProofCertificateV2 (schema_version = 2)".to_string(),
                        format!("Digest   {}", cfg.cyan(&single_res.cert_blake3)),
                        format!("Verdict  {} ({elapsed_us} µs)", cfg.crimson("✗ REJECTED")),
                        format!("Reason   {msg}"),
                    ]];
                    print!(
                        "{}",
                        render_card(
                            "ProofOven Verify-Cert (ProofCertificateV2)",
                            "✗ REJECTED",
                            &sections,
                            cfg,
                            Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
                        )
                    );
                }
                return 3;
            }
            match serde_json::from_str::<ProofCertificateV2>(raw) {
                Ok(c) => (vec![c], Some((single_res, elapsed_us))),
                Err(err) => {
                    if cfg.is_sarif() {
                        emit_verify_cert_sarif(
                            cert_path,
                            "E_CERT_MALFORMED_JSON",
                            &err.to_string(),
                            false,
                            cfg,
                        );
                    } else if as_json {
                        let payload = serde_json::json!({
                            "ok": false,
                            "accepted": false,
                            "schema_version": 2,
                            "both": both_flag,
                            "diagnostic_code": "E_CERT_MALFORMED_JSON",
                            "reject_reason": RejectReason::MalformedJson { detail: err.to_string() },
                        });
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&payload).unwrap_or_default()
                        );
                    } else {
                        emit_io_error(&cert_path.display().to_string(), &err.to_string(), cfg);
                    }
                    return 3;
                }
            }
        } else {
            if let Some(dup_key) = find_duplicate_json_key(raw) {
                let raw_hash = blake3::hash(raw.as_bytes()).to_hex().to_string();
                let reason = RejectReason::DuplicateJsonKey { key: dup_key };
                if cfg.is_sarif() {
                    emit_verify_cert_sarif(
                        cert_path,
                        reason.diagnostic_code(),
                        &reason.to_string(),
                        false,
                        cfg,
                    );
                } else if as_json {
                    let payload = serde_json::json!({
                        "ok": false,
                        "accepted": false,
                        "schema_version": 2,
                        "both": both_flag,
                        "cert_blake3": raw_hash,
                        "diagnostic_code": reason.diagnostic_code(),
                        "reject_reason": reason,
                    });
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&payload).unwrap_or_default()
                    );
                } else {
                    let sections = vec![vec![
                        format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                        "Schema   ProofCertificateV2 (schema_version = 2)".to_string(),
                        format!("Verdict  {}", cfg.crimson("✗ REJECTED")),
                        format!("Reason   {reason}"),
                    ]];
                    print!(
                        "{}",
                        render_card(
                            "ProofOven Verify-Cert (ProofCertificateV2)",
                            "✗ REJECTED",
                            &sections,
                            cfg,
                            Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
                        )
                    );
                }
                return 3;
            }
            match serde_json::from_str::<Vec<ProofCertificateV2>>(raw) {
                Ok(list) if !list.is_empty() => (list, None),
                Ok(_) => {
                    if cfg.is_sarif() {
                        emit_verify_cert_sarif(
                            cert_path,
                            "E_CERT_MALFORMED_JSON",
                            "empty V2 certificate array",
                            false,
                            cfg,
                        );
                    } else if as_json {
                        let payload = serde_json::json!({
                            "ok": false,
                            "accepted": false,
                            "schema_version": 2,
                            "both": both_flag,
                            "diagnostic_code": "E_CERT_MALFORMED_JSON",
                            "reject_reason": RejectReason::MalformedJson {
                                detail: "empty V2 certificate array".to_string(),
                            },
                        });
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&payload).unwrap_or_default()
                        );
                    } else {
                        emit_io_error(
                            &cert_path.display().to_string(),
                            "empty ProofCertificateV2 array",
                            cfg,
                        );
                    }
                    return 3;
                }
                Err(err) => {
                    if cfg.is_sarif() {
                        emit_verify_cert_sarif(
                            cert_path,
                            "E_CERT_MALFORMED_JSON",
                            &err.to_string(),
                            false,
                            cfg,
                        );
                    } else if as_json {
                        let payload = serde_json::json!({
                            "ok": false,
                            "accepted": false,
                            "schema_version": 2,
                            "both": both_flag,
                            "diagnostic_code": "E_CERT_MALFORMED_JSON",
                            "reject_reason": RejectReason::MalformedJson { detail: err.to_string() },
                        });
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&payload).unwrap_or_default()
                        );
                    } else {
                        emit_io_error(&cert_path.display().to_string(), &err.to_string(), cfg);
                    }
                    return 3;
                }
            }
        };

    // 2) Optional Pre-Checker Source Binding (`--source <file.oven>`)
    let mut source_typed_ir_blake3: Option<String> = None;
    if let Some(src_path) = source_path {
        let src_text = match fs::read_to_string(src_path) {
            Ok(s) => s,
            Err(e) => {
                emit_io_error(&src_path.display().to_string(), &e.to_string(), cfg);
                return 3;
            }
        };
        let ast = match proofoven_syntax::parse(&src_text) {
            Ok(a) => a,
            Err(errs) => {
                let joined = errs
                    .iter()
                    .map(|e| e.message.clone())
                    .collect::<Vec<_>>()
                    .join("; ");
                emit_io_error(
                    &src_path.display().to_string(),
                    &format!("failed to parse `--source` file: {joined}"),
                    cfg,
                );
                return 3;
            }
        };
        let compiled = lower_and_check(ast);
        let ir = &compiled.ir;
        source_typed_ir_blake3 = Some(ir.blake3_digest.clone());
        let mismatches = check_cert_v2_source_binding(&certs, &compiled, src_path);
        if !mismatches.is_empty() {
            let first_blake3 = compute_cert_v2_blake3(&certs[0]);
            if cfg.is_sarif() {
                emit_verify_cert_sarif(
                    cert_path,
                    E_CERT_SOURCE_MISMATCH,
                    &mismatches.join("; "),
                    false,
                    cfg,
                );
            } else if as_json {
                let payload = serde_json::json!({
                    "ok": false,
                    "accepted": false,
                    "schema_version": 2,
                    "both": both_flag,
                    "source_bound": true,
                    "source_matched": false,
                    "source_path": src_path.display().to_string(),
                    "source_typed_ir_blake3": ir.blake3_digest,
                    "cert_blake3": first_blake3,
                    "diagnostic_code": E_CERT_SOURCE_MISMATCH,
                    "source_mismatch_reasons": mismatches,
                });
                println!(
                    "{}",
                    serde_json::to_string_pretty(&payload).unwrap_or_default()
                );
            } else {
                let mut lines = vec![
                    format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                    "Schema   ProofCertificateV2 (schema_version = 2)".to_string(),
                    format!("Source   {}", cfg.bold(&src_path.display().to_string())),
                    format!(
                        "Digest   cert {}  ·  source IR {}",
                        cfg.cyan(&first_blake3),
                        cfg.cyan(short_digest(&ir.blake3_digest))
                    ),
                    format!(
                        "Verdict  {} ({E_CERT_SOURCE_MISMATCH})",
                        cfg.crimson("✗ REJECTED")
                    ),
                ];
                for reason in &mismatches {
                    lines.push(format!("  mismatch: {reason}"));
                }
                print!(
                    "{}",
                    render_card(
                        "ProofOven Verify-Cert (V2) — Source Binding Rejected",
                        E_CERT_SOURCE_MISMATCH,
                        &[lines],
                        cfg,
                        Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
                    )
                );
            }
            return 3;
        }
    }

    // 3) Live Lean 4 / Dual Differential Verification (`--lean` / `--both`)
    if use_lean_or_both {
        let root = match find_lean_root(lean_root_override) {
            Some(r) => r,
            None => {
                emit_io_error(
                    "verify-cert",
                    "E_LEAN_ROOT_INVALID: `--lean` / `--both` requires a Lean 4 workspace (`lean/` or `--lean-root <dir>`)",
                    cfg,
                );
                return 3;
            }
        };

        let mut reports: Vec<DifferentialCertReport> = Vec::with_capacity(certs.len());
        let mut rust_results: Vec<CertCheckResult> = Vec::with_capacity(certs.len());
        for cert in &certs {
            let r_res = check_certificate_v2(cert, &limits);
            match verify_cert_v2_differential(cert, &root) {
                Ok(diff) => {
                    rust_results.push(r_res);
                    reports.push(diff);
                }
                Err(err) => {
                    emit_io_error("verify-cert", &err, cfg);
                    return 3;
                }
            }
        }

        let all_agreed = reports.iter().all(|r| r.agreed);
        let all_accepted = reports.iter().all(|r| r.rust_ok && r.lean_ok);
        let total_rust_us: u64 = reports.iter().map(|r| r.rust_elapsed_us).sum();
        let total_lean_ms: u64 = reports.iter().map(|r| r.lean_elapsed_ms).sum();
        let first = &reports[0];
        let first_rust = &rust_results[0];

        // Opus:RT-2-2: Verify declared `cert.axioms` is valid and covers actual live Lean
        // `#print axioms` output unconditionally under `--lean` / `--both` (fail closed on errors).
        if all_agreed && all_accepted {
            let mut axiom_mismatches = Vec::new();
            for (idx, cert) in certs.iter().enumerate() {
                check_cert_axioms_metadata(
                    idx,
                    &cert.theorem_name,
                    &cert.axioms,
                    &mut axiom_mismatches,
                );
                let lean_src = emit_lean_from_cert_v2(cert);
                let mod_name = format!(
                    "ProofOven.Cert.V2.{}",
                    sanitize_module_name(&format!("{}_{}", cert.protocol_name, cert.theorem_name))
                );
                match verify_lean_source(&mod_name, &lean_src, &root) {
                    Ok(lean_res) if lean_res.verified && lean_res.axiom_audit_clean => {
                        check_v1_v2_lean_axioms_consistency(
                            idx,
                            &cert.theorem_name,
                            &cert.axioms,
                            &lean_res,
                            &mut axiom_mismatches,
                        );
                    }
                    Ok(lean_res) => {
                        axiom_mismatches.push(format!(
                            "cert[{idx}] (`{}`): live Lean axiom verification failed (verified={}, axiom_audit_clean={})",
                            cert.theorem_name, lean_res.verified, lean_res.axiom_audit_clean
                        ));
                    }
                    Err(err) => {
                        axiom_mismatches.push(format!(
                            "cert[{idx}] (`{}`): live Lean axiom verification error: {err}",
                            cert.theorem_name
                        ));
                    }
                }
            }
            if !axiom_mismatches.is_empty() {
                let src_label = source_path.map(|p| p.display().to_string());
                if cfg.is_sarif() {
                    emit_verify_cert_sarif(
                        cert_path,
                        E_CERT_SOURCE_MISMATCH,
                        &axiom_mismatches.join("; "),
                        false,
                        cfg,
                    );
                } else if as_json {
                    let payload = serde_json::json!({
                        "ok": false,
                        "accepted": false,
                        "schema_version": 2,
                        "both": both_flag,
                        "source_bound": source_path.is_some(),
                        "source_matched": false,
                        "source_path": src_label,
                        "source_typed_ir_blake3": source_typed_ir_blake3,
                        "cert_blake3": first.cert_blake3,
                        "diagnostic_code": E_CERT_SOURCE_MISMATCH,
                        "source_mismatch_reasons": axiom_mismatches,
                    });
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&payload).unwrap_or_default()
                    );
                } else {
                    let mut lines = vec![
                        format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                        "Schema   ProofCertificateV2 (schema_version = 2)".to_string(),
                        format!(
                            "Verdict  {} ({E_CERT_SOURCE_MISMATCH})",
                            cfg.crimson("✗ REJECTED")
                        ),
                    ];
                    if let Some(sp) = src_label.as_deref() {
                        lines.insert(2, format!("Source   {}", cfg.bold(sp)));
                    }
                    for reason in &axiom_mismatches {
                        lines.push(format!("  mismatch: {reason}"));
                    }
                    print!(
                        "{}",
                        render_card(
                            "ProofOven Verify-Cert (V2) — Axiom Binding Rejected",
                            E_CERT_SOURCE_MISMATCH,
                            &[lines],
                            cfg,
                            Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
                        )
                    );
                }
                return 3;
            }
        }

        let exit_code = if !all_agreed {
            4
        } else if all_accepted {
            0
        } else {
            3
        };

        if cfg.is_sarif() {
            let code = if !all_agreed {
                E_CERTCHECK_LEAN_DIVERGENCE
            } else {
                rust_results
                    .iter()
                    .find_map(|r| r.diagnostic_code.as_deref())
                    .unwrap_or("E_CERT_REJECTED")
            };
            let msg = if !all_agreed {
                format!("{E_CERTCHECK_LEAN_DIVERGENCE}: ProofCertificateV2 Rust/Lean disagreement")
            } else {
                first.rust_reasons.join("; ")
            };
            emit_verify_cert_sarif(cert_path, code, &msg, all_agreed && all_accepted, cfg);
        } else if as_json {
            let payload = serde_json::json!({
                "ok": all_agreed && all_accepted,
                "accepted": all_agreed && all_accepted,
                "schema_version": 2,
                "both": both_flag,
                "source_bound": source_path.is_some(),
                "source_matched": source_path.is_some(),
                "source_path": source_path.map(|p| p.display().to_string()),
                "source_typed_ir_blake3": source_typed_ir_blake3,
                "rust_ok": reports.iter().all(|r| r.rust_ok),
                "lean_ok": reports.iter().all(|r| r.lean_ok),
                "agreed": all_agreed,
                "parity_status": if all_agreed { "PARITY_OK" } else { E_CERTCHECK_LEAN_DIVERGENCE },
                "cert_blake3": first.cert_blake3,
                "rust_elapsed_us": total_rust_us,
                "lean_elapsed_ms": total_lean_ms,
                "diagnostic_code": if !all_agreed {
                    Some(E_CERTCHECK_LEAN_DIVERGENCE.to_string())
                } else {
                    rust_results.iter().find_map(|r| r.diagnostic_code.clone())
                },
                "reject_reason": first_rust.reject_reason,
                "differential": reports,
                "results": rust_results,
            });
            println!(
                "{}",
                serde_json::to_string_pretty(&payload).unwrap_or_default()
            );
        } else {
            let status_label = if !all_agreed {
                cfg.crimson(E_CERTCHECK_LEAN_DIVERGENCE)
            } else if all_accepted {
                cfg.emerald("✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)")
            } else {
                cfg.crimson("✗ REJECTED (ProofCertificateV2 · 1-to-1 PARITY)")
            };
            let mut lines = vec![
                format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                "Schema   ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel)"
                    .to_string(),
                format!("Digest   {}", cfg.cyan(&first.cert_blake3)),
                format!("Verdict  {status_label}"),
                format!(
                    "Latency  proofoven-certcheck V2: {total_rust_us} µs  ·  live Lean 4: {total_lean_ms} ms"
                ),
            ];
            if let (Some(sp), Some(sb)) = (source_path, source_typed_ir_blake3.as_deref()) {
                lines.push(format!(
                    "Source   {} (✓ bound to TypedIR {})",
                    cfg.bold(&sp.display().to_string()),
                    cfg.cyan(short_digest(sb))
                ));
            } else {
                lines.push(
                    "Source   (unbound — pass --source <file.oven> to bind claims to source)"
                        .to_string(),
                );
            }
            for (idx, diff) in reports.iter().enumerate() {
                lines.push(format!(
                    "  cert[{idx}] rust_ok={} lean_ok={} agreed={} blake3={}",
                    diff.rust_ok,
                    diff.lean_ok,
                    diff.agreed,
                    short_digest(&diff.cert_blake3)
                ));
                for r in &diff.rust_reasons {
                    lines.push(format!("    reason: {r}"));
                }
            }
            let border = if all_agreed && all_accepted {
                (52, 211, 153)
            } else {
                cfg.verdict_border_rgb(OvenVerdict::Burnt)
            };
            print!(
                "{}",
                render_card(
                    "ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4)",
                    if all_agreed && all_accepted {
                        "✓ PARITY ACCEPTED"
                    } else if !all_agreed {
                        E_CERTCHECK_LEAN_DIVERGENCE
                    } else {
                        "✗ PARITY REJECTED"
                    },
                    &[lines],
                    cfg,
                    Some(border),
                )
            );
        }
        return exit_code;
    }

    // 4) Pure-Rust `proofoven-certcheck` V2 Verification (`--rust` / default)
    let (results, total_us): (Vec<CertCheckResult>, u64) =
        if let Some((res, us)) = prechecked_single {
            (vec![res], us)
        } else {
            let mut results = Vec::with_capacity(certs.len());
            let mut total_us = 0u64;
            for cert in &certs {
                let t0 = Instant::now();
                let res = check_certificate_v2(cert, &limits);
                total_us = total_us.saturating_add(t0.elapsed().as_micros() as u64);
                results.push(res);
            }
            (results, total_us)
        };

    let all_accepted = results.iter().all(|r| r.accepted);
    let first = &results[0];

    if cfg.is_sarif() {
        let code = results
            .iter()
            .find_map(|r| r.diagnostic_code.as_deref())
            .unwrap_or("E_CERT_REJECTED");
        let msg = results
            .iter()
            .filter_map(|r| r.reject_reason.as_ref().map(|x| x.to_string()))
            .collect::<Vec<_>>()
            .join("; ");
        emit_verify_cert_sarif(cert_path, code, &msg, all_accepted, cfg);
    } else if as_json {
        let payload = serde_json::json!({
            "ok": all_accepted,
            "accepted": all_accepted,
            "schema_version": 2,
            "both": false,
            "source_bound": source_path.is_some(),
            "source_matched": source_path.is_some(),
            "source_path": source_path.map(|p| p.display().to_string()),
            "source_typed_ir_blake3": source_typed_ir_blake3,
            "cert_blake3": first.cert_blake3,
            "rust_elapsed_us": total_us,
            "hops_checked": results.iter().map(|r| r.hops_checked).sum::<usize>(),
            "lrat_proofs_checked": results.iter().map(|r| r.lrat_proofs_checked).sum::<usize>(),
            "diagnostic_code": results.iter().find_map(|r| r.diagnostic_code.clone()),
            "reject_reason": results.iter().find_map(|r| r.reject_reason.clone()),
            "results": results,
        });
        println!(
            "{}",
            serde_json::to_string_pretty(&payload).unwrap_or_default()
        );
    } else {
        let mut lines = vec![
            format!("File     {}", cfg.bold(&cert_path.display().to_string())),
            "Schema   ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel)".to_string(),
            format!("Digest   {}", cfg.cyan(&first.cert_blake3)),
            format!(
                "Verdict  {} ({total_us} µs, {} cert(s))",
                if all_accepted {
                    cfg.emerald("✓ ACCEPTED (ProofCertificateV2 · Rust-Checked)")
                } else {
                    cfg.crimson("✗ REJECTED")
                },
                results.len()
            ),
        ];
        if let (Some(sp), Some(sb)) = (source_path, source_typed_ir_blake3.as_deref()) {
            lines.push(format!(
                "Source   {} (✓ bound to TypedIR {})",
                cfg.bold(&sp.display().to_string()),
                cfg.cyan(short_digest(sb))
            ));
        } else {
            lines.push(
                "Source   (unbound — pass --source <file.oven> to bind claims to source)"
                    .to_string(),
            );
        }
        for (idx, res) in results.iter().enumerate() {
            if let Some(reason) = &res.reject_reason {
                lines.push(format!("  cert[{idx}] rejected: {reason}"));
            } else {
                lines.push(format!(
                    "  cert[{idx}] accepted ({} hop(s), {} LRAT proof(s))",
                    res.hops_checked, res.lrat_proofs_checked
                ));
            }
        }
        print!(
            "{}",
            render_card(
                "ProofOven Verify-Cert V2 (Rust-Checked: proofoven-certcheck)",
                if all_accepted {
                    "✓ ACCEPTED"
                } else {
                    "✗ REJECTED"
                },
                &[lines],
                cfg,
                Some(if all_accepted {
                    (52, 211, 153)
                } else {
                    cfg.verdict_border_rgb(OvenVerdict::Burnt)
                }),
            )
        );
    }

    if all_accepted { 0 } else { 3 }
}

fn v1_evidence_has_reduction(ev: &proofoven_certcheck::HopEvidence) -> bool {
    match ev {
        proofoven_certcheck::HopEvidence::Reduction(_) => true,
        proofoven_certcheck::HopEvidence::HybridLift { inner, .. } => {
            v1_evidence_has_reduction(inner)
        }
        proofoven_certcheck::HopEvidence::CaseSplit { branches } => {
            branches.iter().any(v1_evidence_has_reduction)
        }
        _ => false,
    }
}

fn cert_v1_requires_source_binding(cert: &proofoven_certcheck::ProofCertificateV1) -> bool {
    cert.hops
        .iter()
        .any(|h| v1_evidence_has_reduction(&h.evidence))
}

const V1_UNBOUND_REDUCTION_MSG: &str = "V1 certificate contains Reduction hop(s) whose endpoint traces are not bound to embedded games; pass --source <file.oven> (or emit a V2/V3 certificate) to bind claims to source";

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum MixedCertElemKind {
    V3Correct,
    V3,
    V2,
    V1,
}

fn classify_cert_element(val: &serde_json::Value) -> Option<MixedCertElemKind> {
    let map = val.as_object()?;
    match map.get("schema_version").and_then(|v| v.as_u64()) {
        Some(3) => {
            if map.get("kind").and_then(|v| v.as_str()) == Some("correctness") {
                Some(MixedCertElemKind::V3Correct)
            } else {
                Some(MixedCertElemKind::V3)
            }
        }
        Some(2) => Some(MixedCertElemKind::V2),
        Some(1) | None => Some(MixedCertElemKind::V1),
        Some(_) => None,
    }
}

/// Detect whether `raw` is a JSON array containing elements from at least two
/// distinct certificate schemas (e.g. `[V3, V1]` emitted by `oven bake --emit-cert`).
fn detect_mixed_cert_array(raw: &str) -> bool {
    let Ok(serde_json::Value::Array(items)) = serde_json::from_str::<serde_json::Value>(raw) else {
        return false;
    };
    if items.len() < 2 {
        return false;
    }
    let mut kinds = BTreeSet::new();
    for item in &items {
        let Some(k) = classify_cert_element(item) else {
            return false;
        };
        kinds.insert(k);
    }
    kinds.len() >= 2
}

fn check_mixed_v3_metadata(
    idx: usize,
    cert: &V3AnyCert,
    rc: &V3AnyCert,
    mismatches: &mut Vec<String>,
) {
    if rc.kind_label() != cert.kind_label() || rc.theorem_name() != cert.theorem_name() {
        mismatches.push(format!(
            "cert[{idx}] (`{}`): kind/name mismatch against recompiled source (cert={}/{}, recompiled={}/{})",
            cert.theorem_name(),
            cert.kind_label(),
            cert.theorem_name(),
            rc.kind_label(),
            rc.theorem_name()
        ));
    }
    match (cert, rc) {
        (V3AnyCert::IndCpaDdh(c), V3AnyCert::IndCpaDdh(r)) => {
            for (field, cv, rv) in [
                ("scheme_name", c.scheme_name.as_str(), r.scheme_name.as_str()),
                ("notion_name", c.notion_name.as_str(), r.notion_name.as_str()),
                ("assumption_name", c.assumption_name.as_str(), r.assumption_name.as_str()),
                ("reduction_name", c.reduction_name.as_str(), r.reduction_name.as_str()),
                ("cost_summary", c.cost_summary.as_str(), r.cost_summary.as_str()),
            ] {
                if cv != rv {
                    mismatches.push(format!(
                        "cert[{idx}] (`{}`): metadata field `{field}` mismatch (cert=`{cv}`, recompiled=`{rv}`)",
                        cert.theorem_name()
                    ));
                }
            }
            if c.trusted_instance != r.trusted_instance {
                mismatches.push(format!(
                    "cert[{idx}] (`{}`): metadata field `trusted_instance` mismatch (cert={:?}, recompiled={:?})",
                    cert.theorem_name(),
                    c.trusted_instance,
                    r.trusted_instance
                ));
            }
        }
        (V3AnyCert::EufCmaMac(c), V3AnyCert::EufCmaMac(r)) => {
            for (field, cv, rv) in [
                ("scheme_name", c.scheme_name.as_str(), r.scheme_name.as_str()),
                ("notion_name", c.notion_name.as_str(), r.notion_name.as_str()),
                ("assumption_name", c.assumption_name.as_str(), r.assumption_name.as_str()),
                ("reduction_name", c.reduction_name.as_str(), r.reduction_name.as_str()),
                ("claimed_guess_num", c.claimed_guess_num.as_str(), r.claimed_guess_num.as_str()),
                ("claimed_guess_den", c.claimed_guess_den.as_str(), r.claimed_guess_den.as_str()),
            ] {
                if cv != rv {
                    mismatches.push(format!(
                        "cert[{idx}] (`{}`): metadata field `{field}` mismatch (cert=`{cv}`, recompiled=`{rv}`)",
                        cert.theorem_name()
                    ));
                }
            }
        }
        (V3AnyCert::Simulation(c), V3AnyCert::Simulation(r)) => {
            for (field, cv, rv) in [
                ("protocol_name", c.protocol_name.as_str(), r.protocol_name.as_str()),
                ("functionality_name", c.functionality_name.as_str(), r.functionality_name.as_str()),
            ] {
                if cv != rv {
                    mismatches.push(format!(
                        "cert[{idx}] (`{}`): metadata field `{field}` mismatch (cert=`{cv}`, recompiled=`{rv}`)",
                        cert.theorem_name()
                    ));
                }
            }
            if c.declared_leakage != r.declared_leakage
                || c.modulus != r.modulus
                || c.total_parties != r.total_parties
                || c.threshold != r.threshold
            {
                mismatches.push(format!(
                    "cert[{idx}] (`{}`): simulation parameters mismatch against recompiled source",
                    cert.theorem_name()
                ));
            }
        }
        (V3AnyCert::HybridKemDem(c), V3AnyCert::HybridKemDem(r)) => {
            for (field, cv, rv) in [
                ("theorem_name", c.theorem_name.as_str(), r.theorem_name.as_str()),
                ("scheme_name", c.scheme_name.as_str(), r.scheme_name.as_str()),
                ("notion_name", c.notion_name.as_str(), r.notion_name.as_str()),
                ("kem_param", c.kem_param.as_str(), r.kem_param.as_str()),
                ("dem_param", c.dem_param.as_str(), r.dem_param.as_str()),
            ] {
                if cv != rv {
                    mismatches.push(format!(
                        "cert[{idx}] (`{}`): metadata field `{field}` mismatch (cert=`{cv}`, recompiled=`{rv}`)",
                        cert.theorem_name()
                    ));
                }
            }
            if c.assumptions != r.assumptions
                || c.claimed_kem_coeff != r.claimed_kem_coeff
                || c.claimed_dem_coeff != r.claimed_dem_coeff
            {
                mismatches.push(format!(
                    "cert[{idx}] (`{}`): hybrid KEM-DEM parameters mismatch against recompiled source",
                    cert.theorem_name()
                ));
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn cmd_verify_cert_mixed(
    cert_path: &Path,
    raw: &str,
    source_path: Option<&Path>,
    lean_root_override: Option<&Path>,
    use_lean_or_both: bool,
    eff_both: bool,
    as_json: bool,
    cfg: &RenderConfig,
) -> i32 {
    let t0 = Instant::now();
    let reject_early = |code: &str, msg: &str, rc: i32| -> i32 {
        if cfg.is_sarif() {
            emit_verify_cert_sarif(cert_path, code, msg, false, cfg);
        } else if as_json {
            let payload = serde_json::json!({
                "ok": false,
                "accepted": false,
                "schema_version": "mixed",
                "mixed_bundle": true,
                "both": eff_both,
                "diagnostic_code": code,
                "error": msg,
            });
            println!("{}", serde_json::to_string_pretty(&payload).unwrap_or_default());
        } else {
            let sections = vec![vec![
                format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                "Schema   Mixed ProofCertificate bundle".to_string(),
                format!("Verdict  {} ({code})", cfg.crimson("✗ REJECTED")),
                format!("Reason   {msg}"),
            ]];
            print!(
                "{}",
                render_card(
                    "ProofOven Verify-Cert (Mixed Bundle)",
                    "✗ REJECTED",
                    &sections,
                    cfg,
                    Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
                )
            );
        }
        rc
    };

    if raw.len() > MAX_JSON_BYTES {
        return reject_early(
            "E_CERT_MALFORMED_JSON",
            &format!(
                "strict JSON prescan rejected payload: size {} exceeds MAX_JSON_BYTES ({MAX_JSON_BYTES})",
                raw.len()
            ),
            3,
        );
    }
    if let Some(dup_key) = find_duplicate_json_key(raw) {
        return reject_early(
            "E_CERT_DUPLICATE_JSON_KEY",
            &format!("duplicate JSON object key `{dup_key}`"),
            3,
        );
    }
    let items: Vec<serde_json::Value> = match serde_json::from_str(raw) {
        Ok(list) => list,
        Err(e) => {
            return reject_early(
                "E_CERT_MALFORMED_JSON",
                &format!("malformed mixed certificate bundle JSON: {e}"),
                3,
            );
        }
    };

    enum MixedCertPayload {
        V3(V3AnyCert),
        V3Correct(proofoven_certcheck::core_v3_correct::ProofCertificateV3Correct),
        V2(ProofCertificateV2),
        V1(ProofCertificateV1),
    }
    struct MixedElem {
        idx: usize,
        schema_label: &'static str,
        name: String,
        digest: String,
        payload: MixedCertPayload,
        rust_ok: bool,
        rust_error: Option<String>,
        diag_code: Option<String>,
        unbound_v1_reduction: bool,
        lean_ok: Option<bool>,
        lean_error: Option<String>,
    }

    let limits = CheckLimits::default();
    let mut elems: Vec<MixedElem> = Vec::with_capacity(items.len());
    for (idx, item) in items.iter().enumerate() {
        let Some(kind) = classify_cert_element(item) else {
            return reject_early(
                "E_CERT_MALFORMED_JSON",
                &format!("cert[{idx}]: unrecognized certificate schema_version"),
                3,
            );
        };
        let item_raw = match serde_json::to_string(item) {
            Ok(s) => s,
            Err(e) => {
                return reject_early(
                    "E_CERT_MALFORMED_JSON",
                    &format!("cert[{idx}]: serialization error: {e}"),
                    3,
                );
            }
        };
        match kind {
            MixedCertElemKind::V3Correct => {
                match crate::scheme_correct::parse_correct_cert_for_mixed(&item_raw) {
                    Ok((cert, rust_ok, rust_error)) => elems.push(MixedElem {
                        idx,
                        schema_label: "v3_correct",
                        name: cert.theorem_name.clone(),
                        digest: cert.core_blake3.clone(),
                        payload: MixedCertPayload::V3Correct(cert),
                        rust_ok,
                        rust_error,
                        diag_code: if rust_ok {
                            None
                        } else {
                            Some("E_CERT_REJECTED".to_string())
                        },
                        unbound_v1_reduction: false,
                        lean_ok: None,
                        lean_error: None,
                    }),
                    Err(e) => {
                        return reject_early(
                            "E_CERT_MALFORMED_JSON",
                            &format!("cert[{idx}]: {e}"),
                            3,
                        );
                    }
                }
            }
            MixedCertElemKind::V3 => match parse_v3_any_cert_with_rust_result(&item_raw) {
                Ok(entry) => elems.push(MixedElem {
                    idx,
                    schema_label: "v3",
                    name: entry.cert.theorem_name().to_string(),
                    digest: entry.cert.core_blake3().to_string(),
                    payload: MixedCertPayload::V3(entry.cert),
                    rust_ok: entry.rust_ok,
                    rust_error: entry.rust_error,
                    diag_code: if entry.rust_ok {
                        None
                    } else {
                        Some("E_CERT_REJECTED".to_string())
                    },
                    unbound_v1_reduction: false,
                    lean_ok: None,
                    lean_error: None,
                }),
                Err(e) => {
                    return reject_early(
                        "E_CERT_MALFORMED_JSON",
                        &format!("cert[{idx}]: {e}"),
                        3,
                    );
                }
            },
            MixedCertElemKind::V2 => {
                let res = check_certificate_v2_json_with_limits(&item_raw, &limits);
                if matches!(
                    res.reject_reason,
                    Some(
                        RejectReason::DuplicateJsonKey { .. }
                            | RejectReason::MalformedJson { .. }
                            | RejectReason::ResourceLimitExceeded { .. }
                    )
                ) {
                    let code = res
                        .diagnostic_code
                        .as_deref()
                        .unwrap_or("E_CERT_MALFORMED_JSON");
                    let msg = res
                        .reject_reason
                        .as_ref()
                        .map(ToString::to_string)
                        .unwrap_or_else(|| "malformed V2 certificate JSON".to_string());
                    return reject_early(code, &format!("cert[{idx}]: {msg}"), 3);
                }
                let cert: ProofCertificateV2 = match serde_json::from_str(&item_raw) {
                    Ok(c) => c,
                    Err(e) => {
                        return reject_early(
                            "E_CERT_MALFORMED_JSON",
                            &format!("cert[{idx}]: malformed ProofCertificateV2 JSON: {e}"),
                            3,
                        );
                    }
                };
                let digest = compute_cert_v2_blake3(&cert);
                elems.push(MixedElem {
                    idx,
                    schema_label: "v2",
                    name: cert.theorem_name.clone(),
                    digest,
                    payload: MixedCertPayload::V2(cert),
                    rust_ok: res.accepted,
                    rust_error: res.reject_reason.as_ref().map(ToString::to_string),
                    diag_code: res.diagnostic_code,
                    unbound_v1_reduction: false,
                    lean_ok: None,
                    lean_error: None,
                });
            }
            MixedCertElemKind::V1 => {
                let cert: ProofCertificateV1 = match serde_json::from_str(&item_raw) {
                    Ok(c) => c,
                    Err(e) => {
                        return reject_early(
                            "E_CERT_MALFORMED_JSON",
                            &format!("cert[{idx}]: malformed ProofCertificateV1 JSON: {e}"),
                            1,
                        );
                    }
                };
                let res = check_certificate(&cert, &limits);
                let unbound_v1_reduction = matches!(
                    res.reject_reason,
                    Some(RejectReason::UnboundV1Reduction { .. })
                ) || (res.accepted
                    && source_path.is_none()
                    && cert_v1_requires_source_binding(&cert));
                elems.push(MixedElem {
                    idx,
                    schema_label: "v1",
                    name: cert.theorem_name.clone(),
                    digest: res.cert_blake3,
                    payload: MixedCertPayload::V1(cert),
                    rust_ok: res.accepted,
                    rust_error: res.reject_reason.as_ref().map(ToString::to_string),
                    diag_code: res.diagnostic_code,
                    unbound_v1_reduction,
                    lean_ok: None,
                    lean_error: None,
                });
            }
        }
    }
    let rust_elapsed_us = t0.elapsed().as_micros() as u64;

    // Optional `--source` binding across ALL elements of the mixed bundle.
    let mut source_typed_ir_blake3: Option<String> = None;
    let mut source_mismatches: Vec<String> = Vec::new();
    let mut mixed_source_binding: Option<VerifiedSourceBinding> = None;
    if let Some(src_path) = source_path {
        let src_text = match fs::read_to_string(src_path) {
            Ok(s) => s,
            Err(e) => {
                return reject_early(
                    E_CERT_SOURCE_MISMATCH,
                    &format!("failed to read `--source` file: {e}"),
                    3,
                );
            }
        };
        let ast = match proofoven_syntax::parse(&src_text) {
            Ok(a) => a,
            Err(errs) => {
                let joined = errs
                    .iter()
                    .map(|e| e.message.clone())
                    .collect::<Vec<_>>()
                    .join("; ");
                return reject_early(
                    E_CERT_SOURCE_MISMATCH,
                    &format!("failed to parse `--source` file: {joined}"),
                    3,
                );
            }
        };
        let compiled = lower_and_check(ast);
        let ir = &compiled.ir;
        source_typed_ir_blake3 = Some(ir.blake3_digest.clone());
        for (code, message) in check_source_bake_gates(
            &compiled.ir.ast,
            ir,
            &compiled.diagnostics,
            src_path,
            0,
            None,
        ) {
            source_mismatches.push(format!(
                "source `{}` failed bake gate [{code}]: {message}",
                src_path.display()
            ));
        }
        let require_l3 = ir.level == Level::L3
            || elems.iter().any(|e| match &e.payload {
                MixedCertPayload::V1(c) => c.rigor_level == RigorLevel::L3,
                MixedCertPayload::V2(c) => c.rigor_level == RigorLevel::L3,
                MixedCertPayload::V3(_) | MixedCertPayload::V3Correct(_) => true,
            });
        let prover_report = prove_ir(
            ir,
            &ProverConfig {
                strict_l3: require_l3,
                ..ProverConfig::default()
            },
        );
        for d in prover_report
            .diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Error)
        {
            source_mismatches.push(format!(
                "source `{}` failed prover check [{}]: {}",
                src_path.display(),
                d.code,
                d.message
            ));
        }
        for thm in &prover_report.theorems {
            if thm.admit_count > 0 {
                source_mismatches.push(format!(
                    "source `{}` theorem `{}` contains {} open admit(s)",
                    src_path.display(),
                    thm.theorem_name,
                    thm.admit_count
                ));
            }
        }

        // Check any correctness certs against recompiled schemes.
        let corr_certs: Vec<proofoven_certcheck::core_v3_correct::ProofCertificateV3Correct> =
            elems
                .iter()
                .filter_map(|e| match &e.payload {
                    MixedCertPayload::V3Correct(c) => Some(c.clone()),
                    _ => None,
                })
                .collect();
        if !corr_certs.is_empty() {
            source_mismatches.extend(
                crate::scheme_correct::check_correct_certs_source_binding_for_mixed(
                    &corr_certs,
                    ir,
                    src_path,
                ),
            );
        }

        // Build per-theorem recompiled lookup for V3 and V1/V2 theorems.
        let expected_protocol_name = expected_v1_v2_protocol_name(ir, &prover_report);
        let ast_theorems = source_theorem_ast_decls(ir);
        let expected_slots = expected_per_case_cert_slots(ir, &prover_report, &ast_theorems);
        let mut covered_theorems = BTreeSet::new();
        let has_v1 = elems
            .iter()
            .any(|e| matches!(e.payload, MixedCertPayload::V1(_)));
        let has_v2 = elems
            .iter()
            .any(|e| matches!(e.payload, MixedCertPayload::V2(_)));
        let (recompiled_v1, recompiled_v1_errs) =
            emit_certcheck_v1_with_errors(ir, &prover_report, require_l3);
        let (recompiled_v2, recompiled_v2_errs) =
            emit_certcheck_v2_with_errors(ir, &prover_report, require_l3);
        if has_v1 {
            for (thm_name, err) in &recompiled_v1_errs {
                source_mismatches.push(format!(
                    "source `{}` theorem `{thm_name}` failed canonical V1 re-synthesis: {err}",
                    src_path.display()
                ));
            }
        }
        if has_v2 {
            for (thm_name, err) in &recompiled_v2_errs {
                source_mismatches.push(format!(
                    "source `{}` theorem `{thm_name}` failed canonical V2 re-synthesis: {err}",
                    src_path.display()
                ));
            }
        }
        let mut used_v3_thms = vec![false; prover_report.theorems.len()];
        let mut used_v1_slots = vec![false; expected_slots.len()];
        let mut used_v2_slots = vec![false; expected_slots.len()];

        for elem in &elems {
            match &elem.payload {
                MixedCertPayload::V3(cert) => {
                    let match_idx = prover_report
                        .theorems
                        .iter()
                        .enumerate()
                        .position(|(ti, t)| {
                            !used_v3_thms[ti] && cert_covers_theorem(cert.theorem_name(), &t.theorem_name)
                        });
                    let Some(ti) = match_idx else {
                        source_mismatches.push(format!(
                            "cert[{}] (`{}`): V3 theorem not found in source `{}`",
                            elem.idx,
                            cert.theorem_name(),
                            src_path.display()
                        ));
                        continue;
                    };
                    used_v3_thms[ti] = true;
                    let thm = &prover_report.theorems[ti];
                    covered_theorems.insert(thm.theorem_name.clone());
                    let synth = synthesize_any_v3_for_theorem(ir, thm);
                    if !synth.rust_accepted {
                        let detail = synth
                            .failure_reason
                            .as_deref()
                            .unwrap_or("recompiled source failed V3 semantic check");
                        source_mismatches.push(format!(
                            "cert[{}] (`{}`): recompiled source failed V3 verification ({detail})",
                            elem.idx,
                            cert.theorem_name()
                        ));
                    }
                    let recompiled_digest = synth
                        .certificate
                        .as_ref()
                        .map(|c| c.core_blake3())
                        .or(synth.core_blake3.as_deref());
                    if recompiled_digest != Some(cert.core_blake3()) {
                        source_mismatches.push(format!(
                            "cert[{}] (`{}`): core_blake3 mismatch (cert={}, recompiled={})",
                            elem.idx,
                            cert.theorem_name(),
                            cert.core_blake3(),
                            recompiled_digest.unwrap_or("<none>")
                        ));
                    }
                    if let Some(ref rc) = synth.certificate {
                        check_mixed_v3_metadata(elem.idx, cert, rc, &mut source_mismatches);
                    }
                }
                MixedCertPayload::V1(cert) => {
                    check_cert_axioms_metadata(
                        elem.idx,
                        &cert.theorem_name,
                        &cert.axioms,
                        &mut source_mismatches,
                    );
                    if cert.typed_ir_blake3 != ir.blake3_digest {
                        source_mismatches.push(format!(
                            "cert[{}] (`{}`): typed_ir_blake3 mismatch (cert={}, source={})",
                            elem.idx, cert.theorem_name, cert.typed_ir_blake3, ir.blake3_digest
                        ));
                    }
                    if cert.protocol_name != expected_protocol_name {
                        source_mismatches.push(format!(
                            "cert[{}] (`{}`): protocol_name mismatch (cert=`{}`, source=`{}`)",
                            elem.idx, cert.theorem_name, cert.protocol_name, expected_protocol_name
                        ));
                    }
                    if ir.level == Level::L3 && cert.rigor_level != RigorLevel::L3 {
                        source_mismatches.push(format!(
                            "cert[{}] (`{}`): rigor_level mismatch (cert={:?}, source=L3)",
                            elem.idx, cert.theorem_name, cert.rigor_level
                        ));
                    } else if cert.rigor_level == RigorLevel::L3 && ir.level != Level::L3 {
                        source_mismatches.push(format!(
                            "cert[{}] (`{}`): rigor_level mismatch (cert=L3, source={:?}; L3 certificates require a `level L3` source)",
                            elem.idx, cert.theorem_name, ir.level
                        ));
                    }
                    let slot_idx = expected_slots.iter().enumerate().position(|(idx_pos, slot)| {
                        !used_v1_slots[idx_pos]
                            && (slot.cert_name == cert.theorem_name
                                || slot.base_theorem_name == cert.theorem_name)
                    });
                    let Some(si) = slot_idx else {
                        source_mismatches.push(format!(
                            "cert[{}] (`{}`): V1 theorem/case not found in source `{}`",
                            elem.idx,
                            cert.theorem_name,
                            src_path.display()
                        ));
                        continue;
                    };
                    used_v1_slots[si] = true;
                    let slot = &expected_slots[si];
                    covered_theorems.insert(slot.base_theorem_name.clone());
                    let thm = &ir.theorem_items[slot.thm_idx];
                    let src_assumptions: BTreeSet<String> = thm
                        .assuming
                        .iter()
                        .map(|a| a.trim())
                        .filter(|a| !a.is_empty())
                        .map(ToOwned::to_owned)
                        .collect();
                    let cert_assumptions: BTreeSet<String> = cert
                        .declared_assumptions
                        .iter()
                        .map(|a| a.trim())
                        .filter(|a| !a.is_empty())
                        .map(ToOwned::to_owned)
                        .collect();
                    if cert_assumptions != src_assumptions {
                        source_mismatches.push(format!(
                            "cert[{}] (`{}`): declared_assumptions mismatch (cert={:?}, source={:?})",
                            elem.idx, cert.theorem_name, cert_assumptions, src_assumptions
                        ));
                    }
                    let mut src_bound = parse_rat_bound(thm.bound.as_deref().unwrap_or("0"));
                    src_bound.canonicalize();
                    let mut cert_bound = cert.claimed_bound.clone();
                    cert_bound.canonicalize();
                    if cert_bound != src_bound {
                        source_mismatches.push(format!(
                            "cert[{}] (`{}`): claimed_bound mismatch (cert={:?}, source={:?})",
                            elem.idx, cert.theorem_name, cert_bound, src_bound
                        ));
                    }
                    if let Some(rc) = recompiled_v1
                        .iter()
                        .find(|r| r.theorem_name == cert.theorem_name)
                    {
                        if compute_cert_blake3(rc) != compute_cert_blake3(cert) {
                            source_mismatches.push(format!(
                                "cert[{}] (`{}`): V1 certificate digest mismatch against recompiled source",
                                elem.idx, cert.theorem_name
                            ));
                        }
                    } else {
                        source_mismatches.push(format!(
                            "cert[{}] (`{}`): canonical V1 re-synthesis did not produce a matching certificate for source `{}`",
                            elem.idx,
                            cert.theorem_name,
                            src_path.display()
                        ));
                    }
                }
                MixedCertPayload::V2(cert) => {
                    check_cert_axioms_metadata(
                        elem.idx,
                        &cert.theorem_name,
                        &cert.axioms,
                        &mut source_mismatches,
                    );
                    if cert.typed_ir_blake3 != ir.blake3_digest {
                        source_mismatches.push(format!(
                            "cert[{}] (`{}`): typed_ir_blake3 mismatch (cert={}, source={})",
                            elem.idx, cert.theorem_name, cert.typed_ir_blake3, ir.blake3_digest
                        ));
                    }
                    if cert.protocol_name != expected_protocol_name {
                        source_mismatches.push(format!(
                            "cert[{}] (`{}`): protocol_name mismatch (cert=`{}`, source=`{}`)",
                            elem.idx, cert.theorem_name, cert.protocol_name, expected_protocol_name
                        ));
                    }
                    if ir.level == Level::L3 && cert.rigor_level != RigorLevel::L3 {
                        source_mismatches.push(format!(
                            "cert[{}] (`{}`): rigor_level mismatch (cert={:?}, source=L3)",
                            elem.idx, cert.theorem_name, cert.rigor_level
                        ));
                    } else if cert.rigor_level == RigorLevel::L3 && ir.level != Level::L3 {
                        source_mismatches.push(format!(
                            "cert[{}] (`{}`): rigor_level mismatch (cert=L3, source={:?}; L3 certificates require a `level L3` source)",
                            elem.idx, cert.theorem_name, ir.level
                        ));
                    }
                    let slot_idx = expected_slots.iter().enumerate().position(|(idx_pos, slot)| {
                        !used_v2_slots[idx_pos]
                            && (slot.cert_name == cert.theorem_name
                                || slot.base_theorem_name == cert.theorem_name)
                    });
                    let Some(si) = slot_idx else {
                        source_mismatches.push(format!(
                            "cert[{}] (`{}`): V2 theorem/case not found in source `{}`",
                            elem.idx,
                            cert.theorem_name,
                            src_path.display()
                        ));
                        continue;
                    };
                    used_v2_slots[si] = true;
                    let slot = &expected_slots[si];
                    covered_theorems.insert(slot.base_theorem_name.clone());
                    let thm = &ir.theorem_items[slot.thm_idx];
                    let src_assumptions: BTreeSet<String> = thm
                        .assuming
                        .iter()
                        .map(|a| a.trim())
                        .filter(|a| !a.is_empty())
                        .map(ToOwned::to_owned)
                        .collect();
                    let cert_assumptions: BTreeSet<String> = cert
                        .declared_assumptions
                        .iter()
                        .map(|a| a.trim())
                        .filter(|a| !a.is_empty())
                        .map(ToOwned::to_owned)
                        .collect();
                    if cert_assumptions != src_assumptions {
                        source_mismatches.push(format!(
                            "cert[{}] (`{}`): declared_assumptions mismatch (cert={:?}, source={:?})",
                            elem.idx, cert.theorem_name, cert_assumptions, src_assumptions
                        ));
                    }
                    let mut src_bound = parse_rat_bound(thm.bound.as_deref().unwrap_or("0"));
                    src_bound.canonicalize();
                    let mut cert_bound = cert.claimed_bound.clone();
                    cert_bound.canonicalize();
                    if cert_bound != src_bound {
                        source_mismatches.push(format!(
                            "cert[{}] (`{}`): claimed_bound mismatch (cert={:?}, source={:?})",
                            elem.idx, cert.theorem_name, cert_bound, src_bound
                        ));
                    }
                    if let Some(rc) = recompiled_v2
                        .iter()
                        .find(|r| r.theorem_name == cert.theorem_name)
                    {
                        if compute_cert_v2_blake3(rc) != compute_cert_v2_blake3(cert) {
                            source_mismatches.push(format!(
                                "cert[{}] (`{}`): V2 certificate digest mismatch against recompiled source",
                                elem.idx, cert.theorem_name
                            ));
                        }
                    } else {
                        source_mismatches.push(format!(
                            "cert[{}] (`{}`): canonical V2 re-synthesis did not produce a matching certificate for source `{}`",
                            elem.idx,
                            cert.theorem_name,
                            src_path.display()
                        ));
                    }
                }
                MixedCertPayload::V3Correct(_) => {}
            }
        }
        for thm_item in &ir.theorem_items {
            if !covered_theorems.contains(&thm_item.name) {
                source_mismatches.push(format!(
                    "source `{}` declares theorem `{}` which is not covered by the mixed certificate bundle",
                    src_path.display(),
                    thm_item.name
                ));
            }
        }
        if source_mismatches.is_empty() {
            if let Some(ref sb) = source_typed_ir_blake3 {
                match VerifiedSourceBinding::attest_verified_source(sb) {
                    Ok(source_binding) => {
                        for elem in &mut elems {
                            if elem.unbound_v1_reduction
                                && let MixedCertPayload::V1(ref cert) = elem.payload
                            {
                                let res = check_certificate_with_source_binding(
                                    cert,
                                    &limits,
                                    &source_binding,
                                );
                                elem.rust_ok = res.accepted;
                                elem.rust_error =
                                    res.reject_reason.as_ref().map(ToString::to_string);
                                elem.diag_code = res.diagnostic_code;
                                elem.unbound_v1_reduction = false;
                            }
                        }
                        mixed_source_binding = Some(source_binding);
                    }
                    Err(err) => {
                        source_mismatches.push(format!(
                            "source `{}` failed VerifiedSourceBinding attestation: {err}",
                            src_path.display()
                        ));
                    }
                }
            }
        }
    }

    // Optional live Lean verification per element (even if Rust rejected, for parity).
    let mut total_lean_ms: u128 = 0;
    if use_lean_or_both {
        let root = match find_lean_root(lean_root_override) {
            Some(r) => r,
            None => {
                return reject_early(
                    "E_LEAN_ROOT_INVALID",
                    "E_LEAN_ROOT_INVALID: `--lean` / `--both` requires a Lean 4 workspace (`lean/` or `--lean-root <dir>`)",
                    3,
                );
            }
        };
        for elem in &mut elems {
            match &elem.payload {
                MixedCertPayload::V3(cert) => {
                    let lr = certify_any_v3_with_lean(cert, Some(&root));
                    total_lean_ms = total_lean_ms.saturating_add(lr.elapsed_ms);
                    let ok = lr.accepted && lr.forbidden_axioms.is_empty();
                    elem.lean_ok = Some(ok);
                    elem.lean_error = lr.error;
                }
                MixedCertPayload::V3Correct(cert) => {
                    let lr = proofoven_lean_bridge::certify_correct_v3_with_lean(cert, Some(&root));
                    total_lean_ms = total_lean_ms.saturating_add(lr.elapsed_ms);
                    let ok = lr.accepted && lr.forbidden_axioms.is_empty();
                    elem.lean_ok = Some(ok);
                    elem.lean_error = lr.error;
                }
                MixedCertPayload::V2(cert) => match verify_cert_v2_differential(cert, &root) {
                    Ok(diff) => {
                        total_lean_ms = total_lean_ms.saturating_add(diff.lean_elapsed_ms as u128);
                        elem.lean_ok = Some(diff.lean_ok);
                        if !diff.lean_ok {
                            elem.lean_error = Some(diff.lean_stderr.trim().to_string());
                        }
                    }
                    Err(e) => {
                        elem.lean_ok = Some(false);
                        elem.lean_error = Some(e);
                    }
                },
                MixedCertPayload::V1(cert) => {
                    match verify_with_certcheck_and_lean_bound(
                        cert,
                        &root,
                        mixed_source_binding.as_ref(),
                    ) {
                    Ok(diff) => {
                        total_lean_ms = total_lean_ms.saturating_add(diff.lean_elapsed_ms as u128);
                        elem.lean_ok = Some(diff.lean_ok);
                        if !diff.lean_ok {
                            elem.lean_error = Some(diff.lean_stderr.trim().to_string());
                        }
                    }
                    Err(e) => {
                        elem.lean_ok = Some(false);
                        elem.lean_error = Some(e);
                    }
                    }
                },
            }
        }
    }

    let source_ok = source_mismatches.is_empty();
    let all_agreed = if use_lean_or_both {
        elems
            .iter()
            .filter(|e| !(e.unbound_v1_reduction && (!source_ok || source_path.is_none())))
            .all(|e| e.lean_ok.is_some_and(|l_ok| l_ok == e.rust_ok))
    } else {
        true
    };
    let all_rust_ok = elems.iter().all(|e| e.rust_ok);
    let all_lean_ok = if use_lean_or_both {
        elems.iter().all(|e| e.lean_ok == Some(true))
    } else {
        true
    };
    let has_unbound_v1_reduction = elems.iter().any(|e| e.unbound_v1_reduction);
    if has_unbound_v1_reduction {
        for e in &mut elems {
            if e.unbound_v1_reduction {
                e.rust_error = Some(V1_UNBOUND_REDUCTION_MSG.to_string());
                e.diag_code = Some(E_CERT_SOURCE_MISMATCH.to_string());
            }
        }
    }
    let all_accepted =
        all_rust_ok && all_lean_ok && source_ok && all_agreed && !has_unbound_v1_reduction;
    let only_v1_failed = source_ok
        && all_agreed
        && !all_accepted
        && elems
            .iter()
            .filter(|e| {
                !e.rust_ok
                    || e.unbound_v1_reduction
                    || (use_lean_or_both && e.lean_ok != Some(true))
            })
            .all(|e| e.schema_label == "v1");
    let exit_code = if !all_agreed {
        4
    } else if all_accepted {
        0
    } else if only_v1_failed {
        1
    } else {
        3
    };
    let diag_code: Option<&str> = if !all_agreed {
        Some(E_CERTCHECK_LEAN_DIVERGENCE)
    } else if !source_ok || has_unbound_v1_reduction {
        Some(E_CERT_SOURCE_MISMATCH)
    } else if !all_accepted {
        elems
            .iter()
            .find_map(|e| e.diag_code.as_deref())
            .or(Some("E_CERT_REJECTED"))
    } else {
        None
    };

    if cfg.is_sarif() {
        let code = diag_code.unwrap_or("E_CERT_REJECTED");
        let msg = if !all_agreed {
            format!("{E_CERTCHECK_LEAN_DIVERGENCE}: mixed certificate bundle Rust/Lean disagreement")
        } else if !source_ok {
            source_mismatches.join("; ")
        } else if has_unbound_v1_reduction {
            V1_UNBOUND_REDUCTION_MSG.to_string()
        } else {
            elems
                .iter()
                .filter_map(|e| e.rust_error.clone().or_else(|| e.lean_error.clone()))
                .collect::<Vec<_>>()
                .join("; ")
        };
        emit_verify_cert_sarif(cert_path, code, &msg, all_accepted, cfg);
    } else if as_json {
        let results_json: Vec<serde_json::Value> = elems
            .iter()
            .map(|e| {
                serde_json::json!({
                    "index": e.idx,
                    "schema": e.schema_label,
                    "theorem_name": e.name,
                    "digest": e.digest,
                    "accepted": e.rust_ok
                        && !e.unbound_v1_reduction
                        && (!use_lean_or_both || e.lean_ok == Some(true)),
                    "rust_ok": e.rust_ok && !e.unbound_v1_reduction,
                    "rust_error": e.rust_error,
                    "lean_ok": e.lean_ok,
                    "lean_error": e.lean_error,
                    "agreed": e.lean_ok.map(|l| l == e.rust_ok).unwrap_or(true),
                    "diagnostic_code": e.diag_code,
                })
            })
            .collect();
        let payload = serde_json::json!({
            "ok": all_accepted,
            "accepted": all_accepted,
            "schema_version": "mixed",
            "mixed_bundle": true,
            "both": eff_both,
            "agreed": all_agreed,
            "rust_ok": all_rust_ok && !has_unbound_v1_reduction,
            "lean_ok": if use_lean_or_both { serde_json::Value::Bool(all_lean_ok) } else { serde_json::Value::Null },
            "source_bound": source_path.is_some(),
            "source_matched": source_path.is_some() && source_ok,
            "source_path": source_path.map(|p| p.display().to_string()),
            "source_typed_ir_blake3": source_typed_ir_blake3,
            "source_mismatch_reasons": source_mismatches,
            "diagnostic_code": diag_code,
            "rust_elapsed_us": rust_elapsed_us,
            "lean_elapsed_ms": total_lean_ms,
            "results": results_json,
        });
        println!("{}", serde_json::to_string_pretty(&payload).unwrap_or_default());
    } else {
        let verdict_label = if !all_agreed {
            cfg.crimson(E_CERTCHECK_LEAN_DIVERGENCE)
        } else if !source_ok || has_unbound_v1_reduction {
            cfg.crimson(&format!("✗ REJECTED ({E_CERT_SOURCE_MISMATCH})"))
        } else if all_accepted {
            cfg.emerald(&format!(
                "✓ ACCEPTED (Mixed Bundle · {} cert(s))",
                elems.len()
            ))
        } else {
            cfg.crimson("✗ REJECTED (Mixed Bundle)")
        };
        let mut lines = vec![
            format!("File     {}", cfg.bold(&cert_path.display().to_string())),
            format!("Schema   Mixed ProofCertificate bundle ({} element(s))", elems.len()),
            format!("Verdict  {verdict_label}"),
            format!("Latency  proofoven-certcheck: {rust_elapsed_us} µs"),
        ];
        for e in &elems {
            let status = if e.rust_ok && (!use_lean_or_both || e.lean_ok == Some(true)) {
                "✓"
            } else {
                "✗"
            };
            lines.push(format!(
                "  cert[{}] [{status}] schema={} name={} rust_ok={} lean_ok={:?}",
                e.idx, e.schema_label, e.name, e.rust_ok, e.lean_ok
            ));
            if let Some(ref err) = e.rust_error {
                lines.push(format!("    rust error: {err}"));
            }
            if let Some(ref err) = e.lean_error {
                lines.push(format!("    lean error: {err}"));
            }
        }
        for m in &source_mismatches {
            lines.push(format!("  mismatch: {m}"));
        }
        print!(
            "{}",
            render_card(
                "ProofOven Verify-Cert (Mixed Bundle)",
                if !all_agreed {
                    E_CERTCHECK_LEAN_DIVERGENCE
                } else if all_accepted {
                    "✓ ACCEPTED"
                } else {
                    "✗ REJECTED"
                },
                &[lines],
                cfg,
                Some(if all_accepted {
                    (52, 211, 153)
                } else {
                    cfg.verdict_border_rgb(OvenVerdict::Burnt)
                }),
            )
        );
    }
    exit_code
}

/// Standalone `oven verify-cert <cert.json> [--source <file.oven>] [--lean-root <dir>] [--rust|--lean|--both]`:
/// auto-detects `schema_version == 1` (`ProofCertificateV1`) or `schema_version == 2`
/// (`ProofCertificateV2`), verifies using pure-Rust `proofoven-certcheck`, optionally
/// enforces pre-checker header binding against `<file.oven>`, and optionally cross-checks
/// 1-to-1 against live `lake env lean`. JSON output is selected with global `--format json`.
pub fn cmd_verify_cert(
    cert_path: &Path,
    source_path: Option<&Path>,
    lean_root_override: Option<&Path>,
    rust_flag: bool,
    lean_flag: bool,
    both: bool,
    cfg: &RenderConfig,
) -> i32 {
    let as_json = cfg.is_json();
    // RT4-W1-05: Enforce `MAX_JSON_BYTES` (16 MiB) BEFORE reading/parsing any V1/V2/V3/V3Correct
    // single or array certificate payload, preventing oversized-payload pre-scan bypass.
    if let Ok(meta) = fs::metadata(cert_path) {
        if meta.len() as usize > proofoven_certcheck::MAX_JSON_BYTES {
            let msg = format!(
                "JSON payload size {} bytes exceeds maximum allowed limit {} bytes",
                meta.len(),
                proofoven_certcheck::MAX_JSON_BYTES
            );
            if cfg.is_sarif() {
                emit_verify_cert_sarif(cert_path, "E_CERT_MALFORMED_JSON", &msg, false, cfg);
            } else if as_json {
                let payload = serde_json::json!({
                    "ok": false,
                    "accepted": false,
                    "diagnostic_code": "E_CERT_MALFORMED_JSON",
                    "reject_reason": msg,
                });
                println!("{}", serde_json::to_string_pretty(&payload).unwrap_or_default());
            } else {
                eprintln!("[E_CERT_MALFORMED_JSON] {msg}");
            }
            return 1;
        }
    }
    let raw = match fs::read_to_string(cert_path) {
        Ok(s) => s,
        Err(e) => {
            emit_io_error(&cert_path.display().to_string(), &e.to_string(), cfg);
            return 1;
        }
    };

    let eff_both = both || (rust_flag && lean_flag);
    let use_lean_or_both = eff_both || lean_flag;

    // DS:EXT-GW5-143: Mixed-schema JSON arrays (e.g. `[V3, V1]` emitted by `bake --emit-cert`)
    // MUST dispatch per element and aggregate fail-closed across all schemas.
    if detect_mixed_cert_array(&raw) {
        return cmd_verify_cert_mixed(
            cert_path,
            &raw,
            source_path,
            lean_root_override,
            use_lean_or_both,
            eff_both,
            as_json,
            cfg,
        );
    }

    // Auto-detect Phase 11 Step 7 `ProofCertificateV3Correct` (`kind: "correctness"`)
    if let Some(is_array) = crate::scheme_correct::detect_correctness_cert(&raw) {
        return crate::scheme_correct::cmd_verify_correct_cert(
            cert_path,
            &raw,
            is_array,
            source_path,
            lean_root_override,
            use_lean_or_both,
            eff_both,
            as_json,
            cfg,
        );
    }

    // Auto-detect `schema_version == 3` (single V3 cert or JSON array of V3 certs)
    if let Some(is_array) = detect_schema_version_v3(&raw) {
        return cmd_verify_cert_v3(
            cert_path,
            &raw,
            is_array,
            source_path,
            lean_root_override,
            use_lean_or_both,
            eff_both,
            as_json,
            cfg,
        );
    }

    // Auto-detect `schema_version == 2` (single V2 cert or JSON array of V2 certs)
    if let Some(is_array) = detect_schema_version_v2(&raw) {
        return cmd_verify_cert_v2(
            cert_path,
            &raw,
            is_array,
            source_path,
            lean_root_override,
            use_lean_or_both,
            eff_both,
            as_json,
            cfg,
        );
    }

    // Accept either a single canonical `ProofCertificateV1` or a JSON array of certificates.
    let certs: Vec<ProofCertificateV1> = match serde_json::from_str::<ProofCertificateV1>(&raw) {
        Ok(single) => vec![single],
        Err(_) => match serde_json::from_str::<Vec<ProofCertificateV1>>(&raw) {
            Ok(list) if !list.is_empty() => list,
            _ => {
                // Delegate directly to `check_certificate_json` so malformed JSON yields
                // the canonical `E_CERT_MALFORMED_JSON` verdict & `cert_blake3`.
                let t0 = Instant::now();
                let res = check_certificate_json(&raw);
                let elapsed_us = t0.elapsed().as_micros() as u64;
                if cfg.is_sarif() {
                    let code = res
                        .diagnostic_code
                        .as_deref()
                        .unwrap_or("E_CERT_MALFORMED_JSON");
                    let msg = res
                        .reject_reason
                        .as_ref()
                        .map(|r| r.to_string())
                        .unwrap_or_else(|| "malformed certificate JSON".to_string());
                    emit_verify_cert_sarif(cert_path, code, &msg, false, cfg);
                } else if as_json {
                    let payload = serde_json::json!({
                        "ok": false,
                        "accepted": res.accepted,
                        "both": eff_both,
                        "agreed": !use_lean_or_both,
                        "cert_blake3": res.cert_blake3,
                        "rust_elapsed_us": elapsed_us,
                        "hops_checked": res.hops_checked,
                        "lrat_proofs_checked": res.lrat_proofs_checked,
                        "diagnostic_code": res.diagnostic_code,
                        "reject_reason": res.reject_reason,
                    });
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&payload).unwrap_or_default()
                    );
                } else {
                    let msg = res
                        .reject_reason
                        .as_ref()
                        .map(|r| r.to_string())
                        .unwrap_or_else(|| "malformed certificate JSON".to_string());
                    let sections = vec![vec![
                        format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                        format!("Digest   {}", cfg.cyan(&res.cert_blake3)),
                        format!("Verdict  {} ({elapsed_us} µs)", cfg.crimson("✗ REJECTED")),
                        format!("Reason   {msg}"),
                    ]];
                    print!(
                        "{}",
                        render_card(
                            "ProofOven Verify-Cert",
                            "✗ REJECTED",
                            &sections,
                            cfg,
                            Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
                        )
                    );
                }
                return 1;
            }
        },
    };

    // Optional Pre-Checker Boundary Lock (`--source <file.oven>`):
    // Independently parse & lower `<file.oven>` to `TypedIR` and enforce header binding
    // (`typed_ir_blake3`, theorem name, declared assumptions, and claimed bound).
    let mut source_typed_ir_blake3: Option<String> = None;
    let mut source_binding: Option<VerifiedSourceBinding> = None;
    if let Some(src_path) = source_path {
        let src_text = match fs::read_to_string(src_path) {
            Ok(s) => s,
            Err(e) => {
                emit_io_error(&src_path.display().to_string(), &e.to_string(), cfg);
                return 1;
            }
        };
        let ast = match proofoven_syntax::parse(&src_text) {
            Ok(a) => a,
            Err(errs) => {
                let joined = errs
                    .iter()
                    .map(|e| e.message.clone())
                    .collect::<Vec<_>>()
                    .join("; ");
                emit_io_error(
                    &src_path.display().to_string(),
                    &format!("failed to parse `--source` file: {joined}"),
                    cfg,
                );
                return 1;
            }
        };
        let compiled = lower_and_check(ast);
        let ir = &compiled.ir;
        source_typed_ir_blake3 = Some(ir.blake3_digest.clone());
        let mismatches = check_cert_source_binding(&certs, &compiled, src_path);
        if !mismatches.is_empty() {
            let first_blake3 = compute_cert_blake3(&certs[0]);
            if cfg.is_sarif() {
                emit_verify_cert_sarif(
                    cert_path,
                    E_CERT_SOURCE_MISMATCH,
                    &mismatches.join("; "),
                    false,
                    cfg,
                );
            } else if as_json {
                let payload = serde_json::json!({
                    "ok": false,
                    "accepted": false,
                    "both": eff_both,
                    "source_bound": true,
                    "source_matched": false,
                    "source_path": src_path.display().to_string(),
                    "source_typed_ir_blake3": ir.blake3_digest,
                    "cert_blake3": first_blake3,
                    "diagnostic_code": E_CERT_SOURCE_MISMATCH,
                    "source_mismatch_reasons": mismatches,
                });
                println!(
                    "{}",
                    serde_json::to_string_pretty(&payload).unwrap_or_default()
                );
            } else {
                let mut lines = vec![
                    format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                    format!("Source   {}", cfg.bold(&src_path.display().to_string())),
                    format!("Digest   cert {}  ·  source IR {}", cfg.cyan(&first_blake3), cfg.cyan(short_digest(&ir.blake3_digest))),
                    format!("Verdict  {} ({E_CERT_SOURCE_MISMATCH})", cfg.crimson("✗ REJECTED")),
                ];
                for reason in &mismatches {
                    lines.push(format!("  mismatch: {reason}"));
                }
                print!(
                    "{}",
                    render_card(
                        "ProofOven Verify-Cert — Source Binding Rejected",
                        E_CERT_SOURCE_MISMATCH,
                        &[lines],
                        cfg,
                        Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
                    )
                );
            }
            return 1;
        }
        source_binding = Some(
            match VerifiedSourceBinding::attest_verified_source(&ir.blake3_digest) {
                Ok(b) => b,
                Err(err) => {
                    emit_io_error("verify-cert", &err, cfg);
                    return 1;
                }
            },
        );
    }

    if use_lean_or_both {
        let root = match find_lean_root(lean_root_override) {
            Some(r) => r,
            None => {
                emit_io_error(
                    "verify-cert",
                    "E_LEAN_ROOT_INVALID: `--lean` / `--both` requires a Lean 4 workspace (`lean/` or `--lean-root <dir>`)",
                    cfg,
                );
                return 1;
            }
        };

        let mut reports: Vec<DifferentialCertReport> = Vec::with_capacity(certs.len());
        let mut rust_results: Vec<CertCheckResult> = Vec::with_capacity(certs.len());
        let v1_limits = CheckLimits::default();
        for cert in &certs {
            let r_res = match source_binding.as_ref() {
                Some(binding) => check_certificate_with_source_binding(cert, &v1_limits, binding),
                None => check_certificate(cert, &v1_limits),
            };
            match verify_with_certcheck_and_lean_bound(cert, &root, source_binding.as_ref()) {
                Ok(diff) => {
                    rust_results.push(r_res);
                    reports.push(diff);
                }
                Err(err) => {
                    emit_io_error("verify-cert", &err, cfg);
                    return 1;
                }
            }
        }

        let all_agreed = reports
            .iter()
            .zip(rust_results.iter())
            .all(|(r, rr)| r.agreed && r.rust_ok == rr.accepted);
        let all_accepted = reports
            .iter()
            .zip(rust_results.iter())
            .all(|(r, rr)| rr.accepted && r.lean_ok);
        let total_rust_us: u64 = reports.iter().map(|r| r.rust_elapsed_us).sum();
        let total_lean_ms: u64 = reports.iter().map(|r| r.lean_elapsed_ms).sum();
        let first = &reports[0];
        let first_rust = &rust_results[0];

        if all_agreed
            && all_accepted
            && source_path.is_none()
            && certs.iter().any(cert_v1_requires_source_binding)
        {
            if cfg.is_sarif() {
                emit_verify_cert_sarif(
                    cert_path,
                    E_CERT_SOURCE_MISMATCH,
                    V1_UNBOUND_REDUCTION_MSG,
                    false,
                    cfg,
                );
            } else if as_json {
                let payload = serde_json::json!({
                    "ok": false,
                    "accepted": false,
                    "both": eff_both,
                    "source_bound": false,
                    "source_matched": false,
                    "rust_ok": true,
                    "lean_ok": true,
                    "agreed": true,
                    "parity_status": "PARITY_OK",
                    "cert_blake3": first.cert_blake3,
                    "rust_elapsed_us": total_rust_us,
                    "lean_elapsed_ms": total_lean_ms,
                    "diagnostic_code": E_CERT_SOURCE_MISMATCH,
                    "reject_reason": V1_UNBOUND_REDUCTION_MSG,
                });
                println!(
                    "{}",
                    serde_json::to_string_pretty(&payload).unwrap_or_default()
                );
            } else {
                let lines = vec![
                    format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                    format!("Digest   {}", cfg.cyan(&first.cert_blake3)),
                    format!(
                        "Verdict  {} ({E_CERT_SOURCE_MISMATCH})",
                        cfg.crimson("✗ REJECTED")
                    ),
                    format!("Reason   {V1_UNBOUND_REDUCTION_MSG}"),
                ];
                print!(
                    "{}",
                    render_card(
                        "ProofOven Verify-Cert — Unbound V1 Reduction Rejected",
                        E_CERT_SOURCE_MISMATCH,
                        &[lines],
                        cfg,
                        Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
                    )
                );
            }
            return 1;
        }

        // Opus:RT-2-2: Verify declared `cert.axioms` is valid and covers actual live Lean
        // `#print axioms` output unconditionally under `--lean` / `--both` (fail closed on errors).
        if all_agreed && all_accepted {
            let mut axiom_mismatches = Vec::new();
            for (idx, cert) in certs.iter().enumerate() {
                check_cert_axioms_metadata(
                    idx,
                    &cert.theorem_name,
                    &cert.axioms,
                    &mut axiom_mismatches,
                );
                let lean_src = proofoven_lean_bridge::emit_lean_from_cert_v1(cert);
                let mod_name = format!(
                    "ProofOven.Cert.V1.{}",
                    sanitize_module_name(&format!("{}_{}", cert.protocol_name, cert.theorem_name))
                );
                match verify_lean_source(&mod_name, &lean_src, &root) {
                    Ok(lean_res) if lean_res.verified && lean_res.axiom_audit_clean => {
                        check_v1_v2_lean_axioms_consistency(
                            idx,
                            &cert.theorem_name,
                            &cert.axioms,
                            &lean_res,
                            &mut axiom_mismatches,
                        );
                    }
                    Ok(lean_res) => {
                        axiom_mismatches.push(format!(
                            "cert[{idx}] (`{}`): live Lean axiom verification failed (verified={}, axiom_audit_clean={})",
                            cert.theorem_name, lean_res.verified, lean_res.axiom_audit_clean
                        ));
                    }
                    Err(err) => {
                        axiom_mismatches.push(format!(
                            "cert[{idx}] (`{}`): live Lean axiom verification error: {err}",
                            cert.theorem_name
                        ));
                    }
                }
            }
            if !axiom_mismatches.is_empty() {
                let src_label = source_path.map(|p| p.display().to_string());
                if cfg.is_sarif() {
                    emit_verify_cert_sarif(
                        cert_path,
                        E_CERT_SOURCE_MISMATCH,
                        &axiom_mismatches.join("; "),
                        false,
                        cfg,
                    );
                } else if as_json {
                    let payload = serde_json::json!({
                        "ok": false,
                        "accepted": false,
                        "both": eff_both,
                        "source_bound": source_path.is_some(),
                        "source_matched": false,
                        "source_path": src_label,
                        "source_typed_ir_blake3": source_typed_ir_blake3,
                        "cert_blake3": first.cert_blake3,
                        "diagnostic_code": E_CERT_SOURCE_MISMATCH,
                        "source_mismatch_reasons": axiom_mismatches,
                    });
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&payload).unwrap_or_default()
                    );
                } else {
                    let mut lines = vec![
                        format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                        format!(
                            "Verdict  {} ({E_CERT_SOURCE_MISMATCH})",
                            cfg.crimson("✗ REJECTED")
                        ),
                    ];
                    if let Some(sp) = src_label.as_deref() {
                        lines.insert(1, format!("Source   {}", cfg.bold(sp)));
                    }
                    for reason in &axiom_mismatches {
                        lines.push(format!("  mismatch: {reason}"));
                    }
                    print!(
                        "{}",
                        render_card(
                            "ProofOven Verify-Cert — Axiom Binding Rejected",
                            E_CERT_SOURCE_MISMATCH,
                            &[lines],
                            cfg,
                            Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
                        )
                    );
                }
                return 1;
            }
        }

        let exit_code = if !all_agreed {
            4
        } else if all_accepted {
            0
        } else {
            1
        };

        if cfg.is_sarif() {
            let code = if !all_agreed {
                E_CERTCHECK_LEAN_DIVERGENCE
            } else {
                first_rust
                    .diagnostic_code
                    .as_deref()
                    .unwrap_or("E_CERT_REJECTED")
            };
            let msg = if !all_agreed {
                format!("{E_CERTCHECK_LEAN_DIVERGENCE}: Rust/Lean disagreement")
            } else {
                first.rust_reasons.join("; ")
            };
            emit_verify_cert_sarif(cert_path, code, &msg, all_agreed && all_accepted, cfg);
        } else if as_json {
            let payload = serde_json::json!({
                "ok": all_agreed && all_accepted,
                "accepted": all_accepted,
                "both": eff_both,
                "source_bound": source_path.is_some(),
                "source_matched": source_path.is_some(),
                "source_path": source_path.map(|p| p.display().to_string()),
                "source_typed_ir_blake3": source_typed_ir_blake3,
                "rust_ok": reports.iter().all(|r| r.rust_ok),
                "lean_ok": reports.iter().all(|r| r.lean_ok),
                "agreed": all_agreed,
                "parity_status": if all_agreed { "PARITY_OK" } else { E_CERTCHECK_LEAN_DIVERGENCE },
                "cert_blake3": first.cert_blake3,
                "rust_elapsed_us": total_rust_us,
                "lean_elapsed_ms": total_lean_ms,
                "diagnostic_code": if !all_agreed {
                    Some(E_CERTCHECK_LEAN_DIVERGENCE.to_string())
                } else {
                    first_rust.diagnostic_code.clone()
                },
                "reject_reason": first_rust.reject_reason,
                "differential": reports,
                "results": rust_results,
            });
            println!(
                "{}",
                serde_json::to_string_pretty(&payload).unwrap_or_default()
            );
        } else {
            let status_label = if !all_agreed {
                cfg.crimson(E_CERTCHECK_LEAN_DIVERGENCE)
            } else if all_accepted {
                cfg.emerald("✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)")
            } else {
                cfg.crimson("✗ REJECTED (1-to-1 PARITY)")
            };
            let mut lines = vec![
                format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                format!("Digest   {}", cfg.cyan(&first.cert_blake3)),
                format!("Verdict  {status_label}"),
                format!(
                    "Latency  proofoven-certcheck: {total_rust_us} µs  ·  live Lean 4: {total_lean_ms} ms"
                ),
            ];
            if let (Some(sp), Some(sb)) = (source_path, source_typed_ir_blake3.as_deref()) {
                lines.push(format!(
                    "Source   {} (✓ bound to TypedIR {})",
                    cfg.bold(&sp.display().to_string()),
                    cfg.cyan(short_digest(sb))
                ));
            } else {
                lines.push(
                    "Source   (unbound — pass --source <file.oven> to bind claims to source)"
                        .to_string(),
                );
            }
            for (idx, diff) in reports.iter().enumerate() {
                lines.push(format!(
                    "  cert[{idx}] rust_ok={} lean_ok={} agreed={} blake3={}",
                    diff.rust_ok,
                    diff.lean_ok,
                    diff.agreed,
                    short_digest(&diff.cert_blake3)
                ));
                for r in &diff.rust_reasons {
                    lines.push(format!("    reason: {r}"));
                }
            }
            let border = if all_agreed && all_accepted {
                (52, 211, 153)
            } else {
                cfg.verdict_border_rgb(OvenVerdict::Burnt)
            };
            print!(
                "{}",
                render_card(
                    "ProofOven Verify-Cert (Dual-Certified: Rust + Lean 4)",
                    if all_agreed && all_accepted {
                        "✓ PARITY ACCEPTED"
                    } else if !all_agreed {
                        E_CERTCHECK_LEAN_DIVERGENCE
                    } else {
                        "✗ PARITY REJECTED"
                    },
                    &[lines],
                    cfg,
                    Some(border),
                )
            );
        }
        return exit_code;
    }

    // Pure-Rust `proofoven-certcheck` verification (sub-millisecond, zero Lean required)
    let mut results: Vec<CertCheckResult> = Vec::with_capacity(certs.len());
    let mut latencies_us: Vec<u64> = Vec::with_capacity(certs.len());
    let v1_limits = CheckLimits::default();
    for cert in &certs {
        let t0 = Instant::now();
        let res = match source_binding.as_ref() {
            Some(binding) => check_certificate_with_source_binding(cert, &v1_limits, binding),
            None => check_certificate(cert, &v1_limits),
        };
        latencies_us.push(t0.elapsed().as_micros() as u64);
        results.push(res);
    }

    let all_accepted = results.iter().all(|r| r.accepted);
    let total_us: u64 = latencies_us.iter().sum();
    let first = &results[0];

    if all_accepted
        && source_path.is_none()
        && certs.iter().any(cert_v1_requires_source_binding)
    {
        if cfg.is_sarif() {
            emit_verify_cert_sarif(
                cert_path,
                E_CERT_SOURCE_MISMATCH,
                V1_UNBOUND_REDUCTION_MSG,
                false,
                cfg,
            );
        } else if as_json {
            let payload = serde_json::json!({
                "ok": false,
                "accepted": false,
                "both": false,
                "source_bound": false,
                "source_matched": false,
                "cert_blake3": first.cert_blake3,
                "rust_elapsed_us": total_us,
                "hops_checked": results.iter().map(|r| r.hops_checked).sum::<usize>(),
                "lrat_proofs_checked": results.iter().map(|r| r.lrat_proofs_checked).sum::<usize>(),
                "diagnostic_code": E_CERT_SOURCE_MISMATCH,
                "reject_reason": V1_UNBOUND_REDUCTION_MSG,
            });
            println!(
                "{}",
                serde_json::to_string_pretty(&payload).unwrap_or_default()
            );
        } else {
            let lines = vec![
                format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                format!("Digest   {}", cfg.cyan(&first.cert_blake3)),
                format!(
                    "Verdict  {} ({E_CERT_SOURCE_MISMATCH})",
                    cfg.crimson("✗ REJECTED")
                ),
                format!("Reason   {V1_UNBOUND_REDUCTION_MSG}"),
            ];
            print!(
                "{}",
                render_card(
                    "ProofOven Verify-Cert — Unbound V1 Reduction Rejected",
                    E_CERT_SOURCE_MISMATCH,
                    &[lines],
                    cfg,
                    Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
                )
            );
        }
        return 1;
    }

    if cfg.is_sarif() {
        let code = results
            .iter()
            .find_map(|r| r.diagnostic_code.as_deref())
            .unwrap_or("E_CERT_REJECTED");
        let msg = results
            .iter()
            .filter_map(|r| r.reject_reason.as_ref().map(|x| x.to_string()))
            .collect::<Vec<_>>()
            .join("; ");
        emit_verify_cert_sarif(cert_path, code, &msg, all_accepted, cfg);
    } else if as_json {
        let payload = serde_json::json!({
            "ok": all_accepted,
            "accepted": all_accepted,
            "both": false,
            "source_bound": source_path.is_some(),
            "source_matched": source_path.is_some(),
            "source_path": source_path.map(|p| p.display().to_string()),
            "source_typed_ir_blake3": source_typed_ir_blake3,
            "cert_blake3": first.cert_blake3,
            "rust_elapsed_us": total_us,
            "hops_checked": results.iter().map(|r| r.hops_checked).sum::<usize>(),
            "lrat_proofs_checked": results.iter().map(|r| r.lrat_proofs_checked).sum::<usize>(),
            "diagnostic_code": results.iter().find_map(|r| r.diagnostic_code.clone()),
            "reject_reason": results.iter().find_map(|r| r.reject_reason.clone()),
            "results": results,
        });
        println!(
            "{}",
            serde_json::to_string_pretty(&payload).unwrap_or_default()
        );
    } else {
        let mut lines = vec![
            format!("File     {}", cfg.bold(&cert_path.display().to_string())),
            format!("Digest   {}", cfg.cyan(&first.cert_blake3)),
            format!(
                "Verdict  {} ({total_us} µs, {} cert(s))",
                if all_accepted {
                    cfg.emerald("✓ ACCEPTED (Rust-Checked)")
                } else {
                    cfg.crimson("✗ REJECTED")
                },
                results.len()
            ),
        ];
        if let (Some(sp), Some(sb)) = (source_path, source_typed_ir_blake3.as_deref()) {
            lines.push(format!(
                "Source   {} (✓ bound to TypedIR {})",
                cfg.bold(&sp.display().to_string()),
                cfg.cyan(short_digest(sb))
            ));
        } else {
            lines.push(
                "Source   (unbound — pass --source <file.oven> to bind claims to source)"
                    .to_string(),
            );
        }
        for (idx, res) in results.iter().enumerate() {
            if let Some(reason) = &res.reject_reason {
                lines.push(format!("  cert[{idx}] rejected: {reason}"));
            } else {
                lines.push(format!(
                    "  cert[{idx}] accepted ({} hop(s), {} LRAT proof(s))",
                    res.hops_checked, res.lrat_proofs_checked
                ));
            }
        }
        print!(
            "{}",
            render_card(
                "ProofOven Verify-Cert (Rust-Checked: proofoven-certcheck)",
                if all_accepted {
                    "✓ ACCEPTED"
                } else {
                    "✗ REJECTED"
                },
                &[lines],
                cfg,
                Some(if all_accepted {
                    (52, 211, 153)
                } else {
                    cfg.verdict_border_rgb(OvenVerdict::Burnt)
                }),
            )
        );
    }

    if all_accepted { 0 } else { 1 }
}

#[cfg(test)]
mod ev05_bound_parser_tests {
    use super::parse_concrete_numeric_bound;

    #[test]
    fn parses_tiny_power_and_fraction_bounds_without_1e6_collapse() {
        assert!((parse_concrete_numeric_bound("2^-128").unwrap() - 2f64.powi(-128)).abs() < 1e-300);
        assert!((parse_concrete_numeric_bound("1 / 2^128").unwrap() - 2f64.powi(-128)).abs() < 1e-300);
        assert!((parse_concrete_numeric_bound("2 ^ (-128)").unwrap() - 2f64.powi(-128)).abs() < 1e-300);
        assert!((parse_concrete_numeric_bound("(1/4)").unwrap() - 0.25).abs() < 1e-12);
        assert!((parse_concrete_numeric_bound("1e-38").unwrap() - 1e-38).abs() < 1e-50);
        assert!((parse_concrete_numeric_bound("1/4 * 4").unwrap() - 1.0).abs() < 1e-12);
        assert!((parse_concrete_numeric_bound("1/2 + 1/2").unwrap() - 1.0).abs() < 1e-12);
        assert!((parse_concrete_numeric_bound("2 - 1").unwrap() - 1.0).abs() < 1e-12);
        assert!((parse_concrete_numeric_bound("1/8 * 2").unwrap() - 0.25).abs() < 1e-12);
        assert!((parse_concrete_numeric_bound("2^3^2").unwrap() - 512.0).abs() < 1e-12);
        assert!((parse_concrete_numeric_bound("(-2)^2").unwrap() - 4.0).abs() < 1e-12);
        assert!((parse_concrete_numeric_bound("0").unwrap() - 0.0).abs() < 1e-12);
        assert!(parse_concrete_numeric_bound("1 / 0").is_none());
        assert!(parse_concrete_numeric_bound("2 - 3").is_none());
        assert!(parse_concrete_numeric_bound("1 +").is_none());
        assert!(parse_concrete_numeric_bound("q_H^2 / 2^lambda").is_none());
    }
}

#[cfg(test)]
mod hw_w2_verdict_horizon_tests {
    use super::*;
    use crate::render::{reconcile_horizon_label, FINDINGS_DETECTED_VERDICT_LABEL};
    use proofoven_cryptanalysis::witness::ATTACK_FOUND_VERDICT_LABEL;

    #[test]
    fn fold_error_verdict_blocks_passing_verdicts() {
        let err = DiagnosticEnvelope::error(
            "E_PROVER_UNPROVED_LEMMA",
            OvenVerdict::ParBaked,
            Span::default(),
            "unproved lemma",
        );
        assert_eq!(
            fold_error_verdict(OvenVerdict::ParBaked, &[err.clone()]),
            OvenVerdict::Underbaked
        );
        assert_eq!(
            fold_error_verdict(OvenVerdict::NoClaims, &[err.clone()]),
            OvenVerdict::Underbaked
        );
        assert_eq!(
            fold_error_verdict(OvenVerdict::Baked, &[err]),
            OvenVerdict::Underbaked
        );
        let burnt_err = DiagnosticEnvelope::error(
            "E_ZK_UNCONSTRAINED_WITNESS",
            OvenVerdict::Burnt,
            Span::default(),
            "underconstrained",
        );
        assert_eq!(
            fold_error_verdict(OvenVerdict::Underbaked, &[burnt_err]),
            OvenVerdict::Burnt
        );
    }

    #[test]
    fn reconcile_horizon_never_reports_no_attack_on_findings_or_inconclusive() {
        let mut h = EpistemicHorizonReceipt {
            verdict_label: NO_ATTACK_VERDICT_LABEL.to_string(),
            searched_attacks: Vec::new(),
            horizon_bounds: String::new(),
            unmodeled_classes: Vec::new(),
        };
        reconcile_horizon_label(&mut h, OvenVerdict::Burnt, false, true);
        assert_eq!(h.verdict_label, FINDINGS_DETECTED_VERDICT_LABEL);

        let mut h2 = EpistemicHorizonReceipt {
            verdict_label: NO_ATTACK_VERDICT_LABEL.to_string(),
            searched_attacks: Vec::new(),
            horizon_bounds: String::new(),
            unmodeled_classes: Vec::new(),
        };
        reconcile_horizon_label(&mut h2, OvenVerdict::Underbaked, true, false);
        assert_eq!(h2.verdict_label, INCONCLUSIVE_VERDICT_LABEL);

        let mut h3 = EpistemicHorizonReceipt {
            verdict_label: ATTACK_FOUND_VERDICT_LABEL.to_string(),
            searched_attacks: Vec::new(),
            horizon_bounds: String::new(),
            unmodeled_classes: Vec::new(),
        };
        reconcile_horizon_label(&mut h3, OvenVerdict::Baked, false, false);
        assert_eq!(h3.verdict_label, NO_ATTACK_VERDICT_LABEL);

        let mut h4 = EpistemicHorizonReceipt {
            verdict_label: ATTACK_FOUND_VERDICT_LABEL.to_string(),
            searched_attacks: Vec::new(),
            horizon_bounds: String::new(),
            unmodeled_classes: Vec::new(),
        };
        reconcile_horizon_label(&mut h4, OvenVerdict::Burnt, false, true);
        assert_eq!(h4.verdict_label, ATTACK_FOUND_VERDICT_LABEL);
    }

    #[test]
    fn filter_sym_l1_report_preserves_inconclusive_diagnostics_and_label() {
        let rep = AnalysisReport {
            verdict: OvenVerdict::Baked,
            witnesses: Vec::new(),
            diagnostics: vec![DiagnosticEnvelope::warning(
                "W_ATTACK_INCONCLUSIVE",
                Span::default(),
                "evaluator limit hit",
            )],
            horizon: EpistemicHorizonReceipt {
                verdict_label: INCONCLUSIVE_VERDICT_LABEL.to_string(),
                searched_attacks: Vec::new(),
                horizon_bounds: String::new(),
                unmodeled_classes: Vec::new(),
            },
        };
        let filtered = filter_sym_l1_report(rep, "inconc.oven");
        assert_eq!(filtered.verdict, OvenVerdict::Underbaked);
        assert_eq!(filtered.horizon.verdict_label, INCONCLUSIVE_VERDICT_LABEL);
        assert!(
            filtered
                .diagnostics
                .iter()
                .any(|d| d.code == "W_ATTACK_INCONCLUSIVE")
        );
    }

    #[test]
    fn strip_witness_error_diags_removes_only_matching_errors() {
        let err_diag = DiagnosticEnvelope::error(
            "E_CA_ATTACK_VERIFIED",
            OvenVerdict::Burnt,
            Span::default(),
            "attack verified",
        );
        let other_err = DiagnosticEnvelope::error(
            "E_INFOFLOW_SECRET_LEAK",
            OvenVerdict::Underbaked,
            Span::default(),
            "secret leak",
        );
        let w = AttackWitness {
            attack_id: "BRK-19".to_string(),
            attack_class: "Caesar".to_string(),
            target_name: "enc".to_string(),
            summary: "broken".to_string(),
            reexecuted_verified: true,
            trace_steps: Vec::new(),
            recovered_secret: None,
            observed_advantage: Some(1.0),
            claimed_bound: None,
            goal: None,
            access_model: None,
            queries: None,
            data_bytes: None,
            repair_recipe: Vec::new(),
            diagnostic: err_diag.clone(),
        };
        let mut diags = vec![err_diag, other_err.clone()];
        strip_witness_error_diags(&mut diags, &[w]);
        assert_eq!(diags, vec![other_err]);
    }
}
