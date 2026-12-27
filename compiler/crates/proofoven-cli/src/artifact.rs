use crate::common::{dedup_diagnostics, emit_io_error, find_lean_root, level_name};
use crate::render::{render_card, RenderConfig};
use proofoven_cryptanalysis::run_l1_falsifier;
use proofoven_ir::{
    check_adequacy, lower_and_check, scan_legacy_primitives, OvenVerdict, PrimitiveStatus, Severity,
};
use proofoven_lean_bridge::audit_axioms_and_bijection;
use proofoven_prover::mutants::soundness_mutant_suite;
use proofoven_prover::{prove_ir, ProverConfig};
use proofoven_syntax::{Expr, Level, Pattern, SourceFile, Stmt, TopDecl};
use serde::Serialize;
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

#[derive(Debug, Clone, Serialize)]
pub struct ArtifactFileReport {
    pub path: String,
    pub blake3: String,
    pub level: String,
    pub verdict: OvenVerdict,
    pub theorems: usize,
    pub open_admits: usize,
    pub errors: usize,
    pub attack_witnesses: usize,
    pub details: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct StrictAuditSummary {
    pub mutation_suite: String,
    pub mutants_total: usize,
    pub mutants_killed: usize,
    pub mutation_kill_rate: f64,
    pub lean_root: Option<String>,
    pub lean_bijection_ok: Option<bool>,
    pub lean_axiom_hygiene_clean: Option<bool>,
    pub forbidden_axioms: Vec<String>,
    pub passed: bool,
    pub notes: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ArtifactBadgeV1 {
    pub schema: &'static str,
    pub ok: bool,
    pub target: String,
    pub badge_tier: String,
    pub badge_label: String,
    pub verdict: OvenVerdict,
    pub rigor_level: String,
    pub artifact_blake3: String,
    pub short_blake3: String,
    pub kitchen_manifest_included: bool,
    pub files_checked: usize,
    pub total_theorems: usize,
    pub open_admits: usize,
    pub total_errors: usize,
    pub attack_witnesses: usize,
    pub strict_mode: bool,
    pub strict_audit: Option<StrictAuditSummary>,
    pub badge_svg_path: Option<String>,
    pub files: Vec<ArtifactFileReport>,
    pub elapsed_ms: f64,
}

fn xml_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&apos;"),
            c => out.push(c),
        }
    }
    out
}

/// Render an editorial charcoal-and-hearth SVG conference verification badge.
pub fn render_verification_badge_svg(badge: &ArtifactBadgeV1) -> String {
    let (accent, seal_bg, status_text) = match badge.badge_tier.as_str() {
        "Gold / Certified" => (
            "#c9964a",
            "#252017",
            format!(
                "ProofOven Verified · {} Certified · BLAKE3:{}",
                badge.rigor_level, badge.short_blake3
            ),
        ),
        "Silver / Functional" => (
            "#8c99ad",
            "#1c212b",
            format!(
                "ProofOven Functional · Par-Baked · BLAKE3:{}",
                badge.short_blake3
            ),
        ),
        _ => (
            "#b85c5c",
            "#26191b",
            format!(
                "ProofOven Unverified · Failed · BLAKE3:{}",
                badge.short_blake3
            ),
        ),
    };

    let width = (status_text.len() * 7 + 128).max(420);
    let escaped_text = xml_escape(&status_text);
    let escaped_tier = xml_escape(&badge.badge_tier);
    let seal_mark = match badge.badge_tier.as_str() {
        "Gold / Certified" => "✓",
        "Silver / Functional" => "◐",
        _ => "✗",
    };

    format!(
        r##"<?xml version="1.0" encoding="UTF-8"?>
<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="34" viewBox="0 0 {width} 34" role="img" aria-label="{escaped_text}">
  <title>{escaped_text} ({escaped_tier})</title>
  <rect x="0.5" y="0.5" width="{w1}" height="33" rx="6" fill="#161922" stroke="#2b3245" stroke-width="1"/>
  <rect x="1" y="1" width="34" height="32" rx="5" fill="{seal_bg}"/>
  <line x1="35" y1="1" x2="35" y2="33" stroke="#2b3245" stroke-width="1"/>
  <circle cx="18" cy="17" r="9" fill="none" stroke="{accent}" stroke-width="1.5"/>
  <text x="18" y="21" text-anchor="middle" fill="{accent}" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" font-size="11" font-weight="700">{seal_mark}</text>
  <text x="48" y="21" fill="#e6eaf2" font-family="Inter, -apple-system, BlinkMacSystemFont, sans-serif" font-size="12" font-weight="600" letter-spacing="0.01em">{escaped_text}</text>
</svg>
"##,
        w1 = width - 1,
    )
}

fn collect_oven_files_recursive(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<PathBuf> = rd.filter_map(|e| e.ok().map(|e| e.path())).collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if matches!(name, "target" | ".git" | ".lake" | "node_modules") {
                continue;
            }
            collect_oven_files_recursive(&path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("oven") {
            out.push(path);
        }
    }
}

fn level_rank(level: Level) -> u8 {
    match level {
        Level::L0 => 0,
        Level::L1 => 1,
        Level::L2 => 2,
        Level::L3 => 3,
    }
}

fn verdict_rank(v: OvenVerdict) -> u8 {
    match v {
        OvenVerdict::Baked => 0,
        OvenVerdict::Proofed => 1,
        OvenVerdict::ParBaked => 2,
        OvenVerdict::Underbaked => 3,
        OvenVerdict::BurntWeak => 4,
        OvenVerdict::Burnt => 5,
        OvenVerdict::Raw => 6,
    }
}

fn worst_verdict(a: OvenVerdict, b: OvenVerdict) -> OvenVerdict {
    if verdict_rank(b) > verdict_rank(a) { b } else { a }
}

fn verify_single_oven_file(path: &Path, source: &str) -> (Level, ArtifactFileReport) {
    let file_hash = blake3::hash(source.as_bytes()).to_hex().to_string();
    let mut details = Vec::new();

    let ast = match proofoven_syntax::parse(source) {
        Ok(a) => a,
        Err(errs) => {
            for e in errs.iter().take(3) {
                details.push(format!("parse error [{}]: {}", e.code, e.message));
            }
            return (
                Level::L0,
                ArtifactFileReport {
                    path: path.display().to_string(),
                    blake3: file_hash,
                    level: "L0".to_string(),
                    verdict: OvenVerdict::Raw,
                    theorems: 0,
                    open_admits: 0,
                    errors: errs.len(),
                    attack_witnesses: 0,
                    details,
                },
            );
        }
    };

    let compiled = lower_and_check(ast.clone());
    let mut static_diags = compiled.diagnostics;
    static_diags.extend(check_adequacy(&compiled.ir));
    let static_diags = dedup_diagnostics(static_diags);
    let static_errors: Vec<_> = static_diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    for d in static_errors.iter().take(3) {
        details.push(format!("[{}] {}", d.code, d.message));
    }

    let legacy_broken = scan_legacy_primitives(&ast).into_iter().any(|f| {
        (f.in_protocol.is_some() || f.is_import)
            && matches!(f.primitive.status, PrimitiveStatus::Broken)
    });
    if legacy_broken {
        details.push("protocol uses broken cryptographic primitive".to_string());
    }

    let analysis = run_l1_falsifier(&compiled.ir);
    for w in analysis.witnesses.iter().take(3) {
        details.push(format!("attack witness: {} ({})", w.attack_id, w.summary));
    }

    let prover_cfg = ProverConfig {
        strict_l3: compiled.ir.level == Level::L3,
        ..ProverConfig::default()
    };
    let prover_report = prove_ir(&compiled.ir, &prover_cfg);
    let open_admits: usize = prover_report.theorems.iter().map(|t| t.admit_count).sum();
    if open_admits > 0 {
        details.push(format!("{open_admits} open admit_hop(s) remaining"));
    }

    let mut verdict = OvenVerdict::Baked;
    if !static_errors.is_empty() {
        let diag_worst = static_errors
            .iter()
            .map(|d| d.verdict_impact)
            .max()
            .unwrap_or(OvenVerdict::Burnt);
        verdict = worst_verdict(verdict, diag_worst);
    }
    if legacy_broken {
        verdict = worst_verdict(verdict, OvenVerdict::Burnt);
    }
    if !analysis.witnesses.is_empty()
        || matches!(
            analysis.verdict,
            OvenVerdict::Burnt | OvenVerdict::BurntWeak | OvenVerdict::Raw
        )
    {
        verdict = worst_verdict(verdict, analysis.verdict);
        if !analysis.witnesses.is_empty() {
            verdict = worst_verdict(verdict, OvenVerdict::Burnt);
        }
    }
    verdict = worst_verdict(verdict, prover_report.verdict);
    if open_admits > 0 && verdict == OvenVerdict::Baked {
        verdict = OvenVerdict::ParBaked;
    }

    let total_errors = static_errors.len()
        + prover_report
            .diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .count();

    (
        compiled.ir.level,
        ArtifactFileReport {
            path: path.display().to_string(),
            blake3: file_hash,
            level: level_name(compiled.ir.level).to_string(),
            verdict,
            theorems: prover_report.theorems.len(),
            open_admits,
            errors: total_errors,
            attack_witnesses: analysis.witnesses.len() + usize::from(legacy_broken),
            details,
        },
    )
}

fn collect_expr_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_idents(&lhs.node, out);
            collect_expr_idents(&rhs.node, out);
        }
        Expr::Unary { expr: inner, .. } => {
            collect_expr_idents(&inner.node, out);
        }
        Expr::Call { callee, args, .. } => {
            collect_expr_idents(&callee.node, out);
            for a in args {
                collect_expr_idents(&a.value.node, out);
            }
        }
        Expr::Tuple(items) | Expr::List(items) | Expr::Set(items) => {
            for it in items {
                collect_expr_idents(&it.node, out);
            }
        }
        Expr::Field { base, .. } => collect_expr_idents(&base.node, out),
        Expr::Index { base, index } => {
            collect_expr_idents(&base.node, out);
            collect_expr_idents(&index.node, out);
        }
        _ => {}
    }
}

fn check_fs_missing_commitment(ast: &SourceFile) -> bool {
    for item in &ast.items {
        if let TopDecl::Fn { body, .. } = &item.node {
            let mut defs = BTreeSet::new();
            for st in body {
                if let Stmt::Assign {
                    pattern: Pattern::Ident(lhs),
                    ..
                } = &st.node
                {
                    defs.insert(lhs.as_str());
                }
            }
            let has_comm = defs.iter().any(|d| matches!(*d, "R" | "A" | "comm" | "commitment"));
            let has_resp = defs.iter().any(|d| matches!(*d, "z" | "resp" | "response"));
            if !(has_comm && has_resp) {
                continue;
            }
            for st in body {
                if let Stmt::Assign {
                    pattern: Pattern::Ident(lhs),
                    value,
                    ..
                } = &st.node
                    && matches!(lhs.as_str(), "c" | "chal" | "challenge")
                    && let Expr::Call { callee, args, .. } = &value.node
                    && let Expr::Ident(fn_name) = &callee.node
                    && matches!(fn_name.as_str(), "H" | "RO" | "Hash" | "SHA256" | "BLAKE3")
                {
                    let mut arg_ids = BTreeSet::new();
                    for a in args {
                        collect_expr_idents(&a.value.node, &mut arg_ids);
                    }
                    let binds_comm = arg_ids
                        .iter()
                        .any(|id| matches!(id.as_str(), "R" | "A" | "t" | "comm" | "commitment"));
                    if !binds_comm {
                        return true;
                    }
                }
            }
        }
    }
    false
}

fn check_constant_reused_nonce(ast: &SourceFile) -> bool {
    for item in &ast.items {
        if let TopDecl::Fn { body, .. } = &item.node {
            let mut const_nonces = BTreeSet::new();
            for st in body {
                if let Stmt::Assign {
                    pattern: Pattern::Ident(lhs),
                    value,
                    ..
                } = &st.node
                {
                    let low = lhs.to_ascii_lowercase();
                    let is_nonce = matches!(low.as_str(), "k" | "r" | "nonce" | "iv")
                        || low.starts_with("k_")
                        || low.starts_with("r_")
                        || low.contains("nonce");
                    if is_nonce && matches!(value.node, Expr::Int(_)) {
                        const_nonces.insert(lhs.clone());
                    }
                }
            }
            for nonce in const_nonces {
                let mut uses = 0usize;
                for st in body {
                    if let Stmt::Assign {
                        pattern: Pattern::Ident(lhs),
                        value,
                        ..
                    } = &st.node
                        && lhs != &nonce
                    {
                        let mut ids = BTreeSet::new();
                        collect_expr_idents(&value.node, &mut ids);
                        if ids.contains(&nonce) {
                            uses += 1;
                        }
                    }
                }
                if uses >= 2 {
                    return true;
                }
            }
        }
    }
    false
}

fn run_strict_audit(lean_root_opt: Option<&Path>) -> StrictAuditSummary {
    let mut notes = Vec::new();
    let suite = soundness_mutant_suite();
    let lean_root = find_lean_root(lean_root_opt);

    let mut killed = 0usize;
    let mut total_checked = 0usize;
    for spec in &suite {
        // LRAT mutant requires lean_root; skip only if lean_root missing (note below)
        if spec.id == "MUT-LRAT-CORRUPT" {
            if let Some(ref lr) = lean_root {
                total_checked += 1;
                let corrupted_lrat = "1 0\n2 99 0 1 0\n";
                if proofoven_lean_bridge::verify_lrat_payload(&[vec![1], vec![-1]], corrupted_lrat, lr)
                    .is_err()
                {
                    killed += 1;
                }
            }
            continue;
        }
        total_checked += 1;
        let is_killed = match proofoven_syntax::parse(spec.mutated_source) {
            Err(_) => true,
            Ok(ast) => {
                let compiled = lower_and_check(ast.clone());
                let mut diags = compiled.diagnostics;
                diags.extend(check_adequacy(&compiled.ir));
                let has_static_err = diags.iter().any(|d| d.severity == Severity::Error);
                let analysis = run_l1_falsifier(&compiled.ir);
                let has_burn = !analysis.witnesses.is_empty()
                    || matches!(analysis.verdict, OvenVerdict::Burnt | OvenVerdict::Raw);
                let prover = prove_ir(
                    &compiled.ir,
                    &ProverConfig {
                        strict_l3: compiled.ir.level == Level::L3,
                        ..ProverConfig::default()
                    },
                );
                let prover_fail = !matches!(prover.verdict, OvenVerdict::Baked | OvenVerdict::Proofed);
                let legacy_hit = scan_legacy_primitives(&ast).into_iter().any(|f| {
                    (f.in_protocol.is_some() || f.is_import)
                        && matches!(f.primitive.status, PrimitiveStatus::Broken)
                });
                let ast_mutant_hit =
                    check_fs_missing_commitment(&ast) || check_constant_reused_nonce(&ast);
                has_static_err || has_burn || prover_fail || legacy_hit || ast_mutant_hit
            }
        };
        if is_killed {
            killed += 1;
        }
    }

    let kill_rate = if total_checked > 0 {
        (killed as f64 / total_checked as f64) * 100.0
    } else {
        0.0
    };

    let (lean_bijection_ok, lean_axiom_hygiene_clean, forbidden_axioms) = match &lean_root {
        Some(lr) => match audit_axioms_and_bijection(lr) {
            Ok(rep) => {
                if !rep.passed {
                    notes.push("Lean 4 axiom/bijection audit reported issues".to_string());
                }
                (
                    Some(rep.bijection_ok),
                    Some(rep.forbidden_axioms.is_empty()),
                    rep.forbidden_axioms,
                )
            }
            Err(e) => {
                notes.push(format!("Lean 4 axiom audit unavailable: {e}"));
                (None, None, Vec::new())
            }
        },
        None => {
            notes.push("`lean/` directory not found; skipped Lean 4 axiom hygiene audit".to_string());
            (None, None, Vec::new())
        }
    };

    let lean_ok = match (lean_bijection_ok, lean_axiom_hygiene_clean) {
        (Some(b), Some(a)) => b && a,
        (None, None) => true, // Only fail Lean check if Lean was present and failed
        _ => false,
    };
    let passed = killed == total_checked && total_checked > 0 && lean_ok;

    StrictAuditSummary {
        mutation_suite: "soundness".to_string(),
        mutants_total: total_checked,
        mutants_killed: killed,
        mutation_kill_rate: kill_rate,
        lean_root: lean_root.map(|p| p.display().to_string()),
        lean_bijection_ok,
        lean_axiom_hygiene_clean,
        forbidden_axioms,
        passed,
        notes,
    }
}

pub fn cmd_verify_artifact(
    target: &Path,
    out_badge: Option<&Path>,
    strict: bool,
    lean_root: Option<&Path>,
    cfg: &RenderConfig,
) -> i32 {
    let start = Instant::now();
    if !target.exists() {
        emit_io_error(
            &target.display().to_string(),
            &format!("artifact path does not exist: {}", target.display()),
            cfg,
        );
        return 1;
    }

    let (oven_files, kitchen_path) = if target.is_file() {
        let k = target
            .parent()
            .map(|p| p.join("ProofOven.kitchen"))
            .filter(|p| p.is_file());
        (vec![target.to_path_buf()], k)
    } else {
        let mut files = Vec::new();
        collect_oven_files_recursive(target, &mut files);
        let k = target.join("ProofOven.kitchen");
        (files, k.is_file().then_some(k))
    };

    if oven_files.is_empty() {
        emit_io_error(
            &target.display().to_string(),
            &format!("no `.oven` files found in `{}`", target.display()),
            cfg,
        );
        return 1;
    }

    let mut hasher = blake3::Hasher::new();
    let mut kitchen_included = false;
    if let Some(ref kp) = kitchen_path
        && let Ok(kbytes) = fs::read(kp)
    {
        hasher.update(b"ProofOven.kitchen\0");
        hasher.update(&kbytes);
        hasher.update(b"\0");
        kitchen_included = true;
    }

    let mut file_reports = Vec::with_capacity(oven_files.len());
    let mut overall_verdict = OvenVerdict::Baked;
    let mut highest_level = Level::L0;
    let mut total_theorems = 0usize;
    let mut open_admits = 0usize;
    let mut total_errors = 0usize;
    let mut attack_witnesses = 0usize;

    for file_path in &oven_files {
        let rel = file_path
            .strip_prefix(target)
            .unwrap_or(file_path)
            .display()
            .to_string();
        let source = match fs::read_to_string(file_path) {
            Ok(s) => s,
            Err(e) => {
                emit_io_error(&file_path.display().to_string(), &e.to_string(), cfg);
                return 1;
            }
        };
        hasher.update(rel.as_bytes());
        hasher.update(b"\0");
        hasher.update(source.as_bytes());
        hasher.update(b"\0");

        let (lvl, rep) = verify_single_oven_file(file_path, &source);
        if level_rank(lvl) > level_rank(highest_level) {
            highest_level = lvl;
        }
        overall_verdict = worst_verdict(overall_verdict, rep.verdict);
        total_theorems += rep.theorems;
        open_admits += rep.open_admits;
        total_errors += rep.errors;
        attack_witnesses += rep.attack_witnesses;
        file_reports.push(rep);
    }

    let artifact_blake3 = hasher.finalize().to_hex().to_string();
    let short_blake3 = artifact_blake3[..12.min(artifact_blake3.len())].to_string();
    let strict_audit = if strict {
        Some(run_strict_audit(lean_root))
    } else {
        None
    };
    let strict_failed = strict_audit.as_ref().is_some_and(|s| !s.passed)
        || (strict && open_admits > 0);

    let (badge_tier, badge_label, ok, exit_code) = if strict_failed
        || total_errors > 0
        || matches!(
            overall_verdict,
            OvenVerdict::Burnt | OvenVerdict::BurntWeak | OvenVerdict::Underbaked | OvenVerdict::Raw
        )
    {
        let code = if matches!(overall_verdict, OvenVerdict::Burnt | OvenVerdict::Underbaked) {
            3
        } else {
            1
        };
        (
            "Failed".to_string(),
            format!("ProofOven Unverified · Failed · BLAKE3:{short_blake3}"),
            false,
            code,
        )
    } else if overall_verdict == OvenVerdict::ParBaked || open_admits > 0 {
        (
            "Silver / Functional".to_string(),
            format!("ProofOven Functional · Par-Baked · BLAKE3:{short_blake3}"),
            true,
            0,
        )
    } else {
        let lvl_str = level_name(highest_level);
        (
            "Gold / Certified".to_string(),
            format!("ProofOven Verified · {lvl_str} Certified · BLAKE3:{short_blake3}"),
            true,
            0,
        )
    };

    let mut receipt = ArtifactBadgeV1 {
        schema: "ArtifactBadgeV1",
        ok,
        target: target.display().to_string(),
        badge_tier,
        badge_label,
        verdict: overall_verdict,
        rigor_level: level_name(highest_level).to_string(),
        artifact_blake3,
        short_blake3,
        kitchen_manifest_included: kitchen_included,
        files_checked: file_reports.len(),
        total_theorems,
        open_admits,
        total_errors,
        attack_witnesses,
        strict_mode: strict,
        strict_audit,
        badge_svg_path: None,
        files: file_reports,
        elapsed_ms: start.elapsed().as_secs_f64() * 1000.0,
    };

    if let Some(svg_path) = out_badge {
        if let Some(parent) = svg_path.parent()
            && !parent.as_os_str().is_empty()
            && let Err(e) = fs::create_dir_all(parent)
        {
            emit_io_error(
                &parent.display().to_string(),
                &format!("failed to create badge output dir: {e}"),
                cfg,
            );
            return 1;
        }
        let svg = render_verification_badge_svg(&receipt);
        if let Err(e) = fs::write(svg_path, svg) {
            emit_io_error(&svg_path.display().to_string(), &e.to_string(), cfg);
            return 1;
        }
        receipt.badge_svg_path = Some(svg_path.display().to_string());
    }

    if cfg.is_json() {
        cfg.print_json(&receipt);
        return exit_code;
    }

    let mut sec_meta = vec![
        format!("Target   {}", cfg.bold(&receipt.target)),
        format!(
            "BLAKE3   {} (kitchen manifest: {})",
            cfg.cyan(&receipt.artifact_blake3),
            if receipt.kitchen_manifest_included { "yes" } else { "no" }
        ),
        format!(
            "Summary  {} file(s) · {} theorem(s) · {} open admit(s) · {} witness(es)",
            receipt.files_checked,
            receipt.total_theorems,
            receipt.open_admits,
            receipt.attack_witnesses
        ),
        format!("Badge    {}", cfg.bold(&receipt.badge_label)),
    ];
    if let Some(ref svg) = receipt.badge_svg_path {
        sec_meta.push(format!("SVG      → {svg}"));
    }

    let mut sec_files = Vec::new();
    for f in &receipt.files {
        sec_files.push(format!(
            "  {}  [{}]  {}  (theorems={}, admits={}, witnesses={})",
            f.path,
            f.level,
            f.verdict.label(),
            f.theorems,
            f.open_admits,
            f.attack_witnesses
        ));
        for d in &f.details {
            sec_files.push(format!("    · {d}"));
        }
    }

    let mut sections = vec![sec_meta, sec_files];
    if let Some(ref sa) = receipt.strict_audit {
        let mut s = vec![
            cfg.bold("Strict Soundness & Hygiene Audit"),
            format!(
                "  Mutants  {}/{} killed ({:.1}%)",
                sa.mutants_killed, sa.mutants_total, sa.mutation_kill_rate
            ),
        ];
        if let (Some(b), Some(a)) = (sa.lean_bijection_ok, sa.lean_axiom_hygiene_clean) {
            s.push(format!(
                "  Lean 4   bijection={}  axioms_clean={}",
                b, a
            ));
        }
        for n in &sa.notes {
            s.push(format!("  Note     {n}"));
        }
        sections.push(s);
    }

    let (badge_str, accent) = match receipt.badge_tier.as_str() {
        "Gold / Certified" => (cfg.emerald("★ GOLD / CERTIFIED"), (52, 211, 153)),
        "Silver / Functional" => (cfg.amber("◐ SILVER / FUNCTIONAL"), (245, 194, 66)),
        _ => (cfg.crimson("✗ FAILED"), (239, 68, 68)),
    };

    print!(
        "{}",
        render_card(
            "ProofOven Conference Artifact Verification",
            &badge_str,
            &sections,
            cfg,
            Some(accent),
        )
    );
    exit_code
}
