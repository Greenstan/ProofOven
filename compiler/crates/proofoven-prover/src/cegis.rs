use proofoven_ir::TypedIr;
use proofoven_syntax::{Expr, ProtoStmt, SourceFile, Spanned, Stmt, TopDecl};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

/// Simulator synthesis template selected by the CEGIS loop.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum SimTemplate {
    HonestTranscript,
    RewindingZk,
    ExtractorIdeal,
    LazyRomProgrammed,
}

/// Output of the deterministic template-based CEGIS simulator synthesizer.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CegisResult {
    pub synthesized: bool,
    pub protocol: String,
    pub functionality: String,
    pub template: SimTemplate,
    pub iterations: usize,
    pub oven_code: String,
    pub obligations: Vec<String>,
    pub notes: String,
}

/// Synthesize candidate simulators for protocols in `source` using a
/// deterministic CEGIS loop over `(HonestTranscript, RewindingZk,
/// LazyRomProgrammed, ExtractorIdeal)`.
///
/// If `proto_name` is `Some(name)`, only protocols matching `name` are synthesized.
pub fn synthesize_simulator(
    source: &SourceFile,
    ir: &TypedIr,
    proto_name: Option<&str>,
) -> Vec<CegisResult> {
    let mut protos = Vec::new();
    collect_protocols(&source.items, &mut protos);

    let mut results = Vec::new();
    for proto in protos {
        if let Some(filter) = proto_name {
            if proto.name != filter {
                continue;
            }
        }
        let features = extract_features(&proto, ir);
        results.push(run_cegis_loop(&features));
    }
    results
}

struct ProtoView<'a> {
    name: String,
    realizes: Option<&'a Spanned<Expr>>,
    requires: &'a [Spanned<Expr>],
    assuming: &'a [Spanned<Expr>],
    threat: Option<&'a str>,
    oracles: &'a [(String, Spanned<Expr>)],
    body: &'a [Spanned<ProtoStmt>],
}

fn collect_protocols<'a>(decls: &'a [Spanned<TopDecl>], out: &mut Vec<ProtoView<'a>>) {
    for item in decls {
        match &item.node {
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => collect_protocols(body, out),
            TopDecl::Protocol {
                name,
                realizes,
                requires,
                assuming,
                threat,
                oracles,
                body,
                ..
            } => {
                out.push(ProtoView {
                    name: name.clone(),
                    realizes: realizes.as_ref(),
                    requires,
                    assuming,
                    threat: threat.as_deref(),
                    oracles,
                    body,
                });
            }
            _ => {}
        }
    }
}

#[derive(Debug, Clone)]
struct ProtoFeatures {
    name: String,
    functionality: String,
    requires: Vec<String>,
    assuming: Vec<String>,
    oracles: Vec<String>,
    threat: String,
    parties: Vec<String>,
    is_malicious: bool,
    has_rom: bool,
    has_zkp_extract: bool,
    has_hvzk: bool,
    is_multi_round_loop: bool,
    loop_var: String,
    loop_bound: String,
    manual_rounds: usize,
    is_sigma_rewinding: bool,
}

fn extract_features(proto: &ProtoView<'_>, ir: &TypedIr) -> ProtoFeatures {
    let ir_proto = ir.proto_items.iter().find(|p| p.name == proto.name);

    let functionality = proto
        .realizes
        .map(|e| render_expr(&e.node))
        .or_else(|| ir_proto.and_then(|p| p.realizes.clone()))
        .unwrap_or_else(|| format!("F_{}", proto.name));

    let requires: Vec<String> = proto
        .requires
        .iter()
        .map(|e| render_expr(&e.node))
        .collect();
    let assuming: Vec<String> = proto
        .assuming
        .iter()
        .map(|e| render_expr(&e.node))
        .collect();
    let oracles: Vec<String> = proto
        .oracles
        .iter()
        .map(|(n, e)| format!("{n}: {}", render_expr(&e.node)))
        .collect();

    let threat = proto
        .threat
        .map(ToString::to_string)
        .or_else(|| ir_proto.and_then(|p| p.threat.clone()))
        .unwrap_or_else(|| "semi-honest".to_string());

    let mut stats = BodyStats::default();
    scan_proto_body(proto.body, &mut stats);

    let threat_lower = threat.to_ascii_lowercase();
    let is_malicious = threat_lower.contains("malicious") || threat_lower.contains("active");

    let has_rom = oracles.iter().any(|o| {
        let l = o.to_ascii_lowercase();
        l.contains("rom") || l.contains("randomoracle")
    });

    let has_zkp_extract = requires.iter().any(|r| {
        let l = r.to_ascii_lowercase();
        l.contains("knowledgesoundness") || l.contains("extract")
    }) || stats.calls_zkp_verify
        || stats.calls_zkp_prove;

    let has_hvzk = requires.iter().any(|r| {
        let l = r.to_ascii_lowercase();
        l.contains("hvzk") || l.contains("zeroknowledge") || l.contains("zk")
    });

    // Classic 3-round Sigma/identification structure (e.g. SchnorrID):
    // 3 manual rounds, verify check, no external ZKP sub-protocol.
    let is_sigma_rewinding = !has_zkp_extract
        && !stats.has_loop_round
        && stats.manual_rounds >= 3
        && stats.has_verify;

    ProtoFeatures {
        name: proto.name.clone(),
        functionality,
        requires,
        assuming,
        oracles,
        threat,
        parties: stats.parties.into_iter().collect(),
        is_malicious,
        has_rom,
        has_zkp_extract,
        has_hvzk,
        is_multi_round_loop: stats.has_loop_round,
        loop_var: stats.loop_var.unwrap_or_else(|| "r".to_string()),
        loop_bound: stats.loop_bound.unwrap_or_else(|| "delta".to_string()),
        manual_rounds: stats.manual_rounds,
        is_sigma_rewinding,
    }
}

#[derive(Default)]
struct BodyStats {
    parties: BTreeSet<String>,
    has_loop_round: bool,
    loop_var: Option<String>,
    loop_bound: Option<String>,
    manual_rounds: usize,
    has_verify: bool,
    calls_zkp_prove: bool,
    calls_zkp_verify: bool,
}

fn scan_proto_body(body: &[Spanned<ProtoStmt>], stats: &mut BodyStats) {
    for ps in body {
        match &ps.node {
            ProtoStmt::ManualRound { body, .. } => {
                stats.manual_rounds += 1;
                scan_proto_body(body, stats);
            }
            ProtoStmt::LoopRound { var, range, body } => {
                stats.has_loop_round = true;
                stats.loop_var = Some(var.clone());
                if let Expr::Range { end, .. } = &range.node {
                    stats.loop_bound = Some(render_expr(&end.node));
                }
                scan_proto_body(body, stats);
            }
            ProtoStmt::Phase { body, .. } => scan_proto_body(body, stats),
            ProtoStmt::PartyBlock { party, body } => {
                stats.parties.insert(party.clone());
                scan_stmts(body, stats);
            }
            ProtoStmt::SendArrow { from, to, .. } => {
                stats.parties.insert(from.clone());
                stats.parties.insert(to.clone());
            }
            ProtoStmt::OnHandler { body, .. } => scan_stmts(body, stats),
            ProtoStmt::Stmt(s) => scan_stmt(s, stats),
            ProtoStmt::State(_) => {}
        }
    }
}

fn scan_stmts(stmts: &[Spanned<Stmt>], stats: &mut BodyStats) {
    for s in stmts {
        scan_stmt(&s.node, stats);
    }
}

fn scan_stmt(stmt: &Stmt, stats: &mut BodyStats) {
    match stmt {
        Stmt::Verify { cond, .. } => {
            stats.has_verify = true;
            scan_expr(&cond.node, stats);
        }
        Stmt::Assign { value, .. } => scan_expr(&value.node, stats),
        Stmt::Sample { dist, .. } => scan_expr(&dist.node, stats),
        Stmt::Expr(e) | Stmt::Output(e) | Stmt::Yield(e) => scan_expr(&e.node, stats),
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            scan_stmts(body, stats);
        }
        Stmt::If {
            then_branch,
            else_branch,
            ..
        } => {
            scan_stmts(then_branch, stats);
            if let Some(eb) = else_branch {
                scan_stmts(eb, stats);
            }
        }
        _ => {}
    }
}

fn scan_expr(expr: &Expr, stats: &mut BodyStats) {
    match expr {
        Expr::Call { callee, args, .. } => {
            let name = render_expr(&callee.node).to_ascii_lowercase();
            if name.contains("zkp.prove") || name.ends_with(".prove") {
                stats.calls_zkp_prove = true;
            }
            if name.contains("zkp.verify") || name.ends_with(".verify") {
                stats.calls_zkp_verify = true;
            }
            for a in args {
                scan_expr(&a.value.node, stats);
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            scan_expr(&lhs.node, stats);
            scan_expr(&rhs.node, stats);
        }
        Expr::Unary { expr: inner, .. } => scan_expr(&inner.node, stats),
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                scan_expr(&x.node, stats);
            }
        }
        _ => {}
    }
}

/// Deterministic CEGIS loop over candidate simulator templates.
fn run_cegis_loop(f: &ProtoFeatures) -> CegisResult {
    let candidates = [
        SimTemplate::HonestTranscript,
        SimTemplate::RewindingZk,
        SimTemplate::LazyRomProgrammed,
        SimTemplate::ExtractorIdeal,
    ];

    let mut trace = Vec::new();

    for (idx, &template) in candidates.iter().enumerate() {
        let iter = idx + 1;
        let counterexamples = check_template_counterexamples(template, f);
        if counterexamples.is_empty() {
            let (oven_code, obligations) = instantiate_template(template, f);
            trace.push(format!("iter {iter}: {template:?} ACCEPTED (0 counterexamples)"));
            return CegisResult {
                synthesized: true,
                protocol: f.name.clone(),
                functionality: f.functionality.clone(),
                template,
                iterations: iter,
                oven_code,
                obligations,
                notes: trace.join("; "),
            };
        } else {
            trace.push(format!(
                "iter {iter}: {template:?} refuted by [{}]",
                counterexamples.join(", ")
            ));
        }
    }

    // Fallback to ExtractorIdeal (unreachable under normal predicates, kept total).
    let (oven_code, obligations) = instantiate_template(SimTemplate::ExtractorIdeal, f);
    CegisResult {
        synthesized: false,
        protocol: f.name.clone(),
        functionality: f.functionality.clone(),
        template: SimTemplate::ExtractorIdeal,
        iterations: candidates.len(),
        oven_code,
        obligations,
        notes: trace.join("; "),
    }
}

fn check_template_counterexamples(template: SimTemplate, f: &ProtoFeatures) -> Vec<String> {
    let mut cex = Vec::new();
    match template {
        SimTemplate::HonestTranscript => {
            if f.is_malicious {
                cex.push("malicious_corruption_requires_extraction_or_rewinding".to_string());
            }
            if f.has_rom {
                cex.push("rom_oracle_requires_lazy_programming".to_string());
            }
            if f.has_zkp_extract {
                cex.push("zkp_knowledge_soundness_requires_extractor".to_string());
            }
            if f.is_sigma_rewinding {
                cex.push("sigma_challenge_requires_hvzk_rewinding".to_string());
            }
        }
        SimTemplate::RewindingZk => {
            if !f.is_sigma_rewinding {
                cex.push("protocol_lacks_3round_sigma_structure".to_string());
            }
            if f.has_zkp_extract {
                cex.push("straight_line_zkp_extractor_required".to_string());
            }
            if f.is_multi_round_loop {
                cex.push("multi_round_reactive_rewinding_blowup".to_string());
            }
            if f.has_rom && !f.is_sigma_rewinding {
                cex.push("rom_oracle_requires_lazy_programming".to_string());
            }
        }
        SimTemplate::LazyRomProgrammed => {
            if f.has_zkp_extract {
                cex.push("malicious_zkp_requires_extractor_ideal".to_string());
            }
            if !f.has_rom {
                cex.push("no_rom_to_program".to_string());
            }
        }
        SimTemplate::ExtractorIdeal => {
            // Requires a ZKP extraction mechanism or HVZK/ideal sub-protocol; an arbitrary
            // malicious protocol without ZKP/HVZK/ROM cannot be blindly simulated (`R4-PRV-08`).
            if f.is_malicious && !f.has_zkp_extract && !f.has_hvzk {
                cex.push("malicious_protocol_lacks_zkp_extractor_or_hvzk".to_string());
            }
        }
    }
    cex
}

fn instantiate_template(template: SimTemplate, f: &ProtoFeatures) -> (String, Vec<String>) {
    let sim_name = format!("Sim_{}", f.name);
    let proto = &f.name;
    let func = &f.functionality;

    let mut obligations = Vec::new();
    for req in &f.requires {
        obligations.push(format!("requires:{req}"));
    }
    for assump in &f.assuming {
        obligations.push(format!("assuming:{assump}"));
    }

    let code = match template {
        SimTemplate::HonestTranscript => {
            obligations.push("TranscriptIndistinguishability(Real, Sim)".to_string());
            format!(
                "simulator {sim_name} for {proto} realizing {func}:\n  view = {func}.leakage()\n  output view\n"
            )
        }
        SimTemplate::RewindingZk => {
            obligations.push("SpecialSoundness(RewindingExtractor)".to_string());
            obligations.push("HVZK.TranscriptIndistinguishability".to_string());
            format!(
                "simulator {sim_name} for {proto} realizing {func}:\n  c <-$ Z_q\n  z <-$ Z_q\n  A = g^z * pk^(-c)\n  output (A, c, z)\n"
            )
        }
        SimTemplate::LazyRomProgrammed => {
            obligations.push("ROM.LazyProgrammingEquivalence".to_string());
            obligations.push("ROM.CollisionBadEvent".to_string());
            format!(
                "simulator {sim_name} for {proto} realizing {func}:\n  ro_tab = {{}}\n  resp <-$ Bits(256)\n  ideal_out = {func}.query(resp)\n  output (resp, ideal_out)\n"
            )
        }
        SimTemplate::ExtractorIdeal => {
            if f.has_rom {
                obligations.push("ROM.LazyProgrammingEquivalence".to_string());
            }
            obligations.push("ZKP.KnowledgeSoundness(ZKP.Extract)".to_string());
            obligations.push("HVZK.SimIndistinguishability".to_string());
            obligations.push(format!("IdealQueryConsistency({func})"));

            let mut lines = Vec::new();
            lines.push(format!("simulator {sim_name} for {proto} realizing {func}:"));
            if f.has_rom {
                lines.push("  ro_tab = {}".to_string());
            }
            if f.is_multi_round_loop {
                lines.push(format!("  for {} in 1..={}:", f.loop_var, f.loop_bound));
                lines.push("    X_hat = ZKP.Extract(pi_L)".to_string());
                lines.push(format!("    ideal_r = {func}.query({}, X_hat)", f.loop_var));
                lines.push(format!("    pi_sim = HVZK.Sim({}, ideal_r)", f.loop_var));
                lines.push(format!("    output ({}, ideal_r, pi_sim)", f.loop_var));
            } else {
                lines.push("  wit_hat = ZKP.Extract(pi)".to_string());
                lines.push(format!("  ideal_out = {func}.query(wit_hat)"));
                lines.push("  pi_sim = HVZK.Sim(ideal_out)".to_string());
                lines.push("  output (ideal_out, pi_sim)".to_string());
            }
            format!("{}\n", lines.join("\n"))
        }
    };

    // Keep fields deterministic and deduplicated.
    let mut seen = BTreeSet::new();
    let dedup_obligations: Vec<String> = obligations
        .into_iter()
        .filter(|o| seen.insert(o.clone()))
        .collect();

    let _ = (&f.oracles, &f.parties, &f.threat, f.has_hvzk, f.manual_rounds);
    (code, dedup_obligations)
}

fn render_expr(expr: &Expr) -> String {
    match expr {
        Expr::Ident(s) => s.clone(),
        Expr::Int(n) => n.to_string(),
        Expr::BigInt(s) => s.clone(),
        Expr::Str(s) => format!("\"{s}\""),
        Expr::Field { base, field } => format!("{}.{field}", render_expr(&base.node)),
        Expr::Call { callee, args, .. } => {
            let a: Vec<String> = args.iter().map(|x| render_expr(&x.value.node)).collect();
            format!("{}({})", render_expr(&callee.node), a.join(", "))
        }
        Expr::Binary { lhs, rhs, .. } => {
            format!("{} {}", render_expr(&lhs.node), render_expr(&rhs.node))
        }
        _ => "expr".to_string(),
    }
}
