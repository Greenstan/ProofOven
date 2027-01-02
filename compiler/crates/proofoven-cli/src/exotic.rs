use crate::common::{apply_discovered_io_sandbox, dedup_diagnostics, emit_io_error};
use crate::render::{make_table, render_card, OutputFormat, RenderConfig};
use crate::sarif::build_sarif;
use comfy_table::{Cell, Color};
use proofoven_cryptanalysis::run_l1_falsifier;
use proofoven_eval::{roast_file, run_tests, EvalOptions};
use proofoven_ir::{
    check_adequacy, lower_and_check, scan_legacy_primitives, DiagnosticEnvelope, OvenVerdict,
    PrimitiveStatus, Severity,
};
use proofoven_latex::{check_drift, export_latex, LatexStyle};
use proofoven_prover::{estimate_ir, prove_ir, ProverConfig};
use proofoven_syntax::{Level, Span, TopDecl};
use serde::Serialize;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

#[derive(Debug, Clone, Copy)]
pub struct ExoticSpec {
    pub id: &'static str,
    pub num: u8,
    pub name: &'static str,
    pub domain: &'static str,
    pub target_score: u8,
    pub keywords: &'static [&'static str],
}

/// Canonical 24-protocol Exotic Completeness Matrix (EX-01..EX-24)
/// from `specs/08-verification-and-test-suite/benchmark-and-exotic-matrix.md`.
pub const EXOTIC_MATRIX: &[ExoticSpec] = &[
    ExoticSpec { id: "EX-01", num: 1, name: "RSW Time-Lock Puzzles (TLP)", domain: "Timed Crypto", target_score: 19, keywords: &["rsw", "timelock", "time_lock", "tlp"] },
    ExoticSpec { id: "EX-02", num: 2, name: "Wesolowski VDF", domain: "Verifiable Delay Functions", target_score: 17, keywords: &["wesolowski"] },
    ExoticSpec { id: "EX-03", num: 3, name: "Pietrzak VDF", domain: "Verifiable Delay Functions", target_score: 17, keywords: &["pietrzak"] },
    ExoticSpec { id: "EX-04", num: 4, name: "BB84 QKD (Finite-Key)", domain: "Quantum Key Distribution", target_score: 19, keywords: &["bb84"] },
    ExoticSpec { id: "EX-05", num: 5, name: "E91 Entanglement QKD", domain: "Quantum / Device-Independent", target_score: 16, keywords: &["e91", "chsh"] },
    ExoticSpec { id: "EX-06", num: 6, name: "Public-Key Quantum Money", domain: "Unclonable Quantum Crypto", target_score: 16, keywords: &["quantum_money", "wiesner", "banknote"] },
    ExoticSpec { id: "EX-07", num: 7, name: "Quantum Copy-Protection", domain: "Unclonable Quantum Crypto", target_score: 15, keywords: &["copy_protection", "copyprotect"] },
    ExoticSpec { id: "EX-08", num: 8, name: "Mahadev CVQC", domain: "Quantum Verification", target_score: 15, keywords: &["mahadev", "cvqc"] },
    ExoticSpec { id: "EX-09", num: 9, name: "Sahai-Waters iO -> PKE", domain: "Program Obfuscation", target_score: 17, keywords: &["sahai_waters", "obfuscation", "io_pke"] },
    ExoticSpec { id: "EX-10", num: 10, name: "Witness Encryption (WE)", domain: "Advanced Encryption", target_score: 15, keywords: &["witness_encryption", "we_np"] },
    ExoticSpec { id: "EX-11", num: 11, name: "IPFE & CP-ABE", domain: "Functional / Attribute Enc", target_score: 17, keywords: &["ipfe", "cp_abe", "cpabe"] },
    ExoticSpec { id: "EX-12", num: 12, name: "Path ORAM", domain: "Oblivious Data Structures", target_score: 18, keywords: &["path_oram", "oram"] },
    ExoticSpec { id: "EX-13", num: 13, name: "Garbled RAM", domain: "Garbled Computation", target_score: 16, keywords: &["garbled_ram", "gram"] },
    ExoticSpec { id: "EX-14", num: 14, name: "IT Multi-Server PIR (CGKS)", domain: "Information-Theoretic PIR", target_score: 19, keywords: &["cgks", "it_pir", "multi_server_pir"] },
    ExoticSpec { id: "EX-15", num: 15, name: "Single-Server RLWE-PIR", domain: "Lattice / FHE PIR", target_score: 18, keywords: &["rlwe_pir", "simplepir", "spiral"] },
    ExoticSpec { id: "EX-16", num: 16, name: "Deniable Encryption (CDNO)", domain: "Adaptive / Deniable Crypto", target_score: 16, keywords: &["deniable", "cdno"] },
    ExoticSpec { id: "EX-17", num: 17, name: "Signal Double Ratchet", domain: "Continuous Messaging", target_score: 18, keywords: &["double_ratchet", "ratchet", "signal"] },
    ExoticSpec { id: "EX-18", num: 18, name: "MLS TreeKEM", domain: "Dynamic Group Crypto", target_score: 17, keywords: &["treekem", "mls"] },
    ExoticSpec { id: "EX-19", num: 19, name: "FROST & MuSig2 Threshold", domain: "Threshold Signatures", target_score: 19, keywords: &["frost", "musig2"] },
    ExoticSpec { id: "EX-20", num: 20, name: "Wikstrom / Helios Mixnet", domain: "E-Voting / Mixnets", target_score: 17, keywords: &["mixnet", "wikstrom", "helios"] },
    ExoticSpec { id: "EX-21", num: 21, name: "Anamorphic Cryptography", domain: "Dictator-Model / Covert", target_score: 16, keywords: &["anamorphic", "subliminal"] },
    ExoticSpec { id: "EX-22", num: 22, name: "Hybrid FHE+MPC PPML+DP", domain: "Privacy-Preserving ML", target_score: 18, keywords: &["ppml", "sim_cdp", "dp_mpc"] },
    ExoticSpec { id: "EX-23", num: 23, name: "zkML & Nova Folding IVC", domain: "Recursive ZK / IVC", target_score: 18, keywords: &["nova", "zkml", "hypernova", "folding"] },
    ExoticSpec { id: "EX-24", num: 24, name: "ZKCP / Adaptor Signatures", domain: "Cross-Domain Fair Exchange", target_score: 17, keywords: &["zkcp", "adaptor"] },
];

#[derive(Debug, Clone, Serialize)]
pub struct AxisScores {
    /// Axis 1 (0-4): Expressiveness & Typechecking (`oven check` passes, 0 errors)
    pub expressiveness: u8,
    /// Axis 2 (0-4): Executable Correctness (`oven test` / `roast` passes)
    pub execution: u8,
    /// Axis 3 (0-4): Adequacy & Security Auditing (`oven attack` / lints + paired broken mutant caught)
    pub audit: u8,
    /// Axis 4 (0-4): Proof / Bound / Complexity Verification (`oven bake` / prover)
    pub proof: u8,
    /// Axis 5 (0-4): LaTeX / Artifact Portability (`oven cook --to latex` valid fragment)
    pub latex: u8,
}

impl AxisScores {
    pub fn total(&self) -> u8 {
        self.expressiveness + self.execution + self.audit + self.proof + self.latex
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct ExoticProtocolScore {
    pub id: String,
    pub name: String,
    pub domain: String,
    pub target_score: u8,
    pub present: bool,
    pub file: Option<String>,
    pub mutant_file: Option<String>,
    pub mutant_caught: Option<bool>,
    pub axes: AxisScores,
    pub total_score: u8,
    pub max_score: u8,
    pub passed: bool,
    pub status: String,
    pub notes: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ExoticScorecardReport {
    pub schema: &'static str,
    pub scan_dir: String,
    pub total_matrix_entries: usize,
    pub present_count: usize,
    pub passed_count: usize,
    pub overall_average_score: f64,
    pub present_average_score: f64,
    pub max_score: u8,
    pub elapsed_ms: f64,
    pub protocols: Vec<ExoticProtocolScore>,
}

fn collect_oven_files(dir: &Path, out: &mut Vec<PathBuf>) {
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
            collect_oven_files(&path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("oven") {
            out.push(path);
        }
    }
}

fn is_mutant_filename(path: &Path) -> bool {
    let lower = path.to_string_lossy().to_ascii_lowercase();
    let stem = path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("")
        .to_ascii_lowercase();
    stem.contains("broken")
        || stem.contains("mutant")
        || stem.contains("flaw")
        || stem.contains("insecure")
        || stem.contains("_bad")
        || lower.contains("/mutants/")
        || lower.contains("\\mutants\\")
}

fn extract_ex_number_from_str(s: &str) -> Option<u8> {
    let bytes = s.as_bytes();
    let mut i = 0;
    while i + 2 < bytes.len() {
        let c0 = bytes[i].to_ascii_lowercase();
        let c1 = bytes[i + 1].to_ascii_lowercase();
        if c0 == b'e' && c1 == b'x' {
            // Check left boundary (start or non-alphanumeric)
            let left_ok = i == 0 || !bytes[i - 1].is_ascii_alphanumeric();
            if left_ok {
                let mut j = i + 2;
                if j < bytes.len() && (bytes[j] == b'-' || bytes[j] == b'_') {
                    j += 1;
                }
                let start_digits = j;
                while j < bytes.len() && bytes[j].is_ascii_digit() {
                    j += 1;
                }
                if j > start_digits && j - start_digits <= 2 {
                    let right_ok = j == bytes.len() || !bytes[j].is_ascii_digit();
                    if right_ok
                        && let Ok(n) = s[start_digits..j].parse::<u8>()
                        && (1..=24).contains(&n)
                    {
                        return Some(n);
                    }
                }
            }
        }
        i += 1;
    }
    None
}

fn match_file_to_ex(path: &Path, source_head: &str) -> Option<u8> {
    // R4-UI-07: match strictly on file name (never parent directory path components).
    let file_name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
    if let Some(n) = extract_ex_number_from_str(file_name) {
        return Some(n);
    }
    if let Some(n) = extract_ex_number_from_str(source_head) {
        return Some(n);
    }
    let stem_lower = path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("")
        .to_ascii_lowercase();
    for spec in EXOTIC_MATRIX {
        if spec.keywords.iter().any(|kw| stem_lower.contains(kw)) {
            return Some(spec.num);
        }
    }
    None
}

fn is_mutant_caught(mutant_path: &Path) -> bool {
    let Ok(src) = fs::read_to_string(mutant_path) else {
        return false;
    };
    let ast = match proofoven_syntax::parse(&src) {
        Ok(a) => a,
        Err(_) => return true, // Rejected at parse (e.g., syntax/grammar rejection)
    };
    let compiled = lower_and_check(ast.clone());
    let mut diags = compiled.diagnostics;
    diags.extend(check_adequacy(&compiled.ir));
    let diags = dedup_diagnostics(diags);
    if diags.iter().any(|d| d.severity == Severity::Error) {
        return true;
    }
    let helper_spans = crate::exotic_reach::reachable_helper_spans_from_protocols(&ast);
    let legacy_broken = scan_legacy_primitives(&ast).into_iter().any(|f| {
        (f.in_protocol.is_some()
            || f.is_import
            || crate::exotic_reach::span_within_any(f.span, &helper_spans))
            && matches!(f.primitive.status, PrimitiveStatus::Broken)
    });
    if legacy_broken {
        return true;
    }
    let analysis = run_l1_falsifier(&compiled.ir);
    if !analysis.witnesses.is_empty()
        || matches!(
            analysis.verdict,
            OvenVerdict::Burnt | OvenVerdict::BurntWeak | OvenVerdict::Raw
        )
    {
        return true;
    }
    let prover_report = prove_ir(
        &compiled.ir,
        &ProverConfig {
            strict_l3: compiled.ir.level == Level::L3,
            ..ProverConfig::default()
        },
    );
    if matches!(
        prover_report.verdict,
        OvenVerdict::Burnt | OvenVerdict::BurntWeak | OvenVerdict::Raw
    ) {
        return true;
    }
    let mut eval_opts = EvalOptions::default();
    apply_discovered_io_sandbox(&mut eval_opts, Some(mutant_path));
    eval_opts.allow_io = false;
    if let Ok(tests) = run_tests(&ast, eval_opts)
        && tests.iter().any(|t| !t.passed)
    {
        return true;
    }
    false
}

/// Evaluate a single `.oven` file against the 5-Axis Rubric (0-4 each, total 0-20).
pub fn evaluate_protocol_file(
    id: &str,
    name: &str,
    domain: &str,
    target_score: u8,
    path: &Path,
    mutant_path: Option<&Path>,
) -> ExoticProtocolScore {
    let mut notes = Vec::new();
    let src = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            notes.push(format!("failed to read file: {e}"));
            return ExoticProtocolScore {
                id: id.to_string(),
                name: name.to_string(),
                domain: domain.to_string(),
                target_score,
                present: true,
                file: Some(path.display().to_string()),
                mutant_file: mutant_path.map(|p| p.display().to_string()),
                mutant_caught: None,
                axes: AxisScores {
                    expressiveness: 0,
                    execution: 0,
                    audit: 0,
                    proof: 0,
                    latex: 0,
                },
                total_score: 0,
                max_score: 20,
                passed: false,
                status: "read_error".to_string(),
                notes,
            };
        }
    };

    // Axis 1: Expressiveness & Typechecking (0-4)
    let ast = match proofoven_syntax::parse(&src) {
        Ok(a) => a,
        Err(errs) => {
            notes.push(format!("parse error: {}", errs[0].message));
            return ExoticProtocolScore {
                id: id.to_string(),
                name: name.to_string(),
                domain: domain.to_string(),
                target_score,
                present: true,
                file: Some(path.display().to_string()),
                mutant_file: mutant_path.map(|p| p.display().to_string()),
                mutant_caught: None,
                axes: AxisScores {
                    expressiveness: 0,
                    execution: 0,
                    audit: 0,
                    proof: 0,
                    latex: 0,
                },
                total_score: 0,
                max_score: 20,
                passed: false,
                status: "parse_error".to_string(),
                notes,
            };
        }
    };

    // R4-UI-02: reject 0-byte, empty, comment-only, or level-only files immediately.
    let has_substance = ast
        .items
        .iter()
        .any(|d| !matches!(d.node, TopDecl::Level(_)));
    if src.trim().is_empty() || !has_substance {
        notes.push("file is empty or contains no declarations".to_string());
        return ExoticProtocolScore {
            id: id.to_string(),
            name: name.to_string(),
            domain: domain.to_string(),
            target_score,
            present: true,
            file: Some(path.display().to_string()),
            mutant_file: mutant_path.map(|p| p.display().to_string()),
            mutant_caught: None,
            axes: AxisScores {
                expressiveness: 0,
                execution: 0,
                audit: 0,
                proof: 0,
                latex: 0,
            },
            total_score: 0,
            max_score: 20,
            passed: false,
            status: "empty".to_string(),
            notes,
        };
    }

    let compiled = lower_and_check(ast.clone());
    let check_errors = compiled
        .diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .count();
    let check_warnings = compiled
        .diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Warning)
        .count();
    let axis1 = if check_errors > 0 {
        notes.push(format!("check: {check_errors} type/IR error(s)"));
        1
    } else if check_warnings > 0 {
        3
    } else {
        4
    };

    // Axis 2: Executable Correctness (0-4)
    let mut eval_opts = EvalOptions::default();
    apply_discovered_io_sandbox(&mut eval_opts, Some(path));
    eval_opts.allow_io = false;
    let roast_res = roast_file(&ast, eval_opts.clone());
    let tests_res = run_tests(&ast, eval_opts);
    let axis2 = match (&roast_res, &tests_res) {
        (Ok(rep), Ok(tests)) => {
            let total_t = tests.len();
            let passed_t = tests.iter().filter(|t| t.passed).count();
            if total_t > 0 {
                if passed_t == total_t {
                    4
                } else if passed_t > 0 {
                    notes.push(format!("tests: {passed_t}/{total_t} passed"));
                    2
                } else {
                    notes.push(format!("tests: 0/{total_t} passed"));
                    1
                }
            } else if !rep.party_views.is_empty() || !rep.prints.is_empty() || !rep.trace.is_empty()
            {
                4
            } else {
                notes.push("no tests executed and no runtime output/party views produced".to_string());
                0
            }
        }
        (Ok(_), Err(e)) => {
            notes.push(format!("test runner error: {e}"));
            2
        }
        (Err(e), Ok(tests)) => {
            notes.push(format!("roast error: {e}"));
            if !tests.is_empty() && tests.iter().all(|t| t.passed) {
                2
            } else {
                0
            }
        }
        (Err(e), Err(_)) => {
            notes.push(format!("execution failed: {e}"));
            0
        }
    };

    // Axis 3: Adequacy & Security Auditing (0-4)
    let adeq_diags = dedup_diagnostics(check_adequacy(&compiled.ir));
    let adeq_errors = adeq_diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .count();
    let adeq_warnings = adeq_diags
        .iter()
        .filter(|d| d.severity == Severity::Warning)
        .count();
    let helper_spans = crate::exotic_reach::reachable_helper_spans_from_protocols(&ast);
    let broken_legacy: Vec<&'static str> = scan_legacy_primitives(&ast)
        .into_iter()
        .filter(|f| {
            (f.in_protocol.is_some()
                || f.is_import
                || crate::exotic_reach::span_within_any(f.span, &helper_spans))
                && matches!(f.primitive.status, PrimitiveStatus::Broken)
        })
        .map(|f| f.primitive.name)
        .collect();
    let has_broken_legacy = !broken_legacy.is_empty();
    let analysis = run_l1_falsifier(&compiled.ir);
    let burnt_honest = analysis
        .witnesses
        .iter()
        .any(|w| w.reexecuted_verified || w.diagnostic.verdict_impact == OvenVerdict::Burnt)
        || matches!(analysis.verdict, OvenVerdict::Burnt | OvenVerdict::Raw);
    let mutant_caught = mutant_path.map(is_mutant_caught);

    let axis3 = if has_broken_legacy || burnt_honest || adeq_errors > 0 {
        if has_broken_legacy {
            notes.push(format!(
                "broken legacy primitive(s): {}",
                broken_legacy.join(", ")
            ));
        }
        if adeq_errors > 0 {
            notes.push(format!("adequacy: {adeq_errors} error(s)"));
        }
        if burnt_honest {
            notes.push(format!("falsifier: {} witness(es)", analysis.witnesses.len()));
        }
        if has_broken_legacy || (adeq_errors > 0 && burnt_honest) {
            0
        } else {
            1
        }
    } else {
        match mutant_caught {
            Some(true) => 4,
            Some(false) => {
                notes.push("paired broken mutant was NOT caught".to_string());
                0
            }
            None => {
                notes.push("no paired broken mutant found (static adequacy only)".to_string());
                if adeq_warnings == 0 {
                    4
                } else {
                    3
                }
            }
        }
    };

    // Axis 4: Proof / Bound / Complexity Verification (0-4)
    let prover_cfg = ProverConfig {
        strict_l3: compiled.ir.level == Level::L3,
        ..ProverConfig::default()
    };
    let prover_report = prove_ir(&compiled.ir, &prover_cfg);
    let complexity_estimates = estimate_ir(&compiled.ir, &prover_cfg);
    let total_admits: usize = prover_report.theorems.iter().map(|t| t.admit_count).sum();
    let axis4 = match prover_report.verdict {
        OvenVerdict::Baked => {
            if !prover_report.theorems.is_empty() && total_admits == 0 {
                4
            } else if !complexity_estimates.is_empty() || !compiled.ir.proto_items.is_empty() {
                3
            } else {
                3
            }
        }
        OvenVerdict::Proofed => 3,
        OvenVerdict::NoClaims => {
            notes.push("prover: no security claims declared (NoClaims)".to_string());
            1
        }
        OvenVerdict::ParBaked => {
            notes.push(format!("prover: Par-Baked ({total_admits} open admit(s))"));
            2
        }
        OvenVerdict::BurntWeak => {
            notes.push("prover: sub-target bit security (BurntWeak)".to_string());
            2
        }
        OvenVerdict::Underbaked => {
            notes.push("prover: Underbaked".to_string());
            1
        }
        OvenVerdict::Burnt | OvenVerdict::Raw => {
            notes.push(format!("prover verdict: {:?}", prover_report.verdict));
            0
        }
    };

    // Axis 5: LaTeX / Artifact Portability (0-4)
    let axis5 = match export_latex(&compiled.ir, LatexStyle::Cryptocode, false) {
        Ok(bundle) => {
            let has_tex = !bundle.tex.trim().is_empty();
            let drift_ok = check_drift(&bundle.tex, &compiled.ir).is_ok();
            if has_tex && drift_ok {
                4
            } else if has_tex {
                notes.push("latex drift check warning".to_string());
                3
            } else {
                notes.push("empty latex export".to_string());
                1
            }
        }
        Err(e) => {
            notes.push(format!("latex export failed: {e}"));
            0
        }
    };

    let axes = AxisScores {
        expressiveness: axis1,
        execution: axis2,
        audit: axis3,
        proof: axis4,
        latex: axis5,
    };
    let total_score = axes.total();
    let prover_failed = matches!(prover_report.verdict, OvenVerdict::Burnt | OvenVerdict::Raw);
    let passed = check_errors == 0
        && !burnt_honest
        && !has_broken_legacy
        && adeq_errors == 0
        && !prover_failed
        && mutant_caught != Some(false)
        && total_score >= 15;
    let status = if passed {
        "PASS".to_string()
    } else if total_score >= 10 {
        "PARTIAL".to_string()
    } else {
        "FAIL".to_string()
    };

    ExoticProtocolScore {
        id: id.to_string(),
        name: name.to_string(),
        domain: domain.to_string(),
        target_score,
        present: true,
        file: Some(path.display().to_string()),
        mutant_file: mutant_path.map(|p| p.display().to_string()),
        mutant_caught,
        axes,
        total_score,
        max_score: 20,
        passed,
        status,
        notes,
    }
}

fn default_phase05_dir() -> PathBuf {
    let cwd_cand = PathBuf::from("tests/phase05");
    if cwd_cand.is_dir() {
        return cwd_cand;
    }
    let manifest_cand = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../tests/phase05");
    if manifest_cand.is_dir() {
        return manifest_cand.canonicalize().unwrap_or(manifest_cand);
    }
    cwd_cand
}

pub fn evaluate_exotic_directory(dir: &Path) -> ExoticScorecardReport {
    let start = Instant::now();
    let mut all_files = Vec::new();
    if dir.is_dir() {
        collect_oven_files(dir, &mut all_files);
    }

    let mut main_by_ex: BTreeMap<u8, PathBuf> = BTreeMap::new();
    let mut mutant_by_ex: BTreeMap<u8, PathBuf> = BTreeMap::new();
    let mut collisions: BTreeMap<u8, Vec<PathBuf>> = BTreeMap::new();
    let mut unmatched_files: Vec<PathBuf> = Vec::new();

    for path in all_files {
        let head = fs::read_to_string(&path)
            .ok()
            .map(|s| s.lines().take(6).collect::<Vec<_>>().join("\n"))
            .unwrap_or_default();
        if let Some(ex_num) = match_file_to_ex(&path, &head) {
            if is_mutant_filename(&path) {
                mutant_by_ex.entry(ex_num).or_insert(path);
            } else if main_by_ex.contains_key(&ex_num) {
                collisions.entry(ex_num).or_default().push(path);
            } else {
                main_by_ex.insert(ex_num, path);
            }
        } else if !is_mutant_filename(&path) {
            unmatched_files.push(path);
        }
    }

    let mut protocols = Vec::with_capacity(EXOTIC_MATRIX.len());
    for spec in EXOTIC_MATRIX {
        if let Some(file_path) = main_by_ex.get(&spec.num) {
            let mutant = mutant_by_ex.get(&spec.num).map(PathBuf::as_path);
            let mut score = evaluate_protocol_file(
                spec.id,
                spec.name,
                spec.domain,
                spec.target_score,
                file_path,
                mutant,
            );
            if let Some(dups) = collisions.get(&spec.num) {
                for dup in dups {
                    score.notes.push(format!(
                        "additional file also matched {}: {}",
                        spec.id,
                        dup.display()
                    ));
                }
            }
            protocols.push(score);
        } else {
            protocols.push(ExoticProtocolScore {
                id: spec.id.to_string(),
                name: spec.name.to_string(),
                domain: spec.domain.to_string(),
                target_score: spec.target_score,
                present: false,
                file: None,
                mutant_file: mutant_by_ex
                    .get(&spec.num)
                    .map(|p| p.display().to_string()),
                mutant_caught: None,
                axes: AxisScores {
                    expressiveness: 0,
                    execution: 0,
                    audit: 0,
                    proof: 0,
                    latex: 0,
                },
                total_score: 0,
                max_score: 20,
                passed: false,
                status: "MISSING".to_string(),
                notes: vec!["not found in scan directory".to_string()],
            });
        }
    }

    // Include unmatched `.oven` files as CUSTOM-nn entries when scanning a non-matrix directory
    // (never silently drop custom specs, and keep EX-01..EX-24 matrix directories strictly at 24).
    if main_by_ex.is_empty() && !unmatched_files.is_empty() {
        protocols.clear();
        for (idx, path) in unmatched_files.iter().enumerate() {
            let id = format!("CUSTOM-{:02}", idx + 1);
            let stem = path
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("spec")
                .to_string();
            protocols.push(evaluate_protocol_file(&id, &stem, "Custom", 15, path, None));
        }
    }

    let total_entries = protocols.len();
    let present_count = protocols.iter().filter(|p| p.present).count();
    let passed_count = protocols.iter().filter(|p| p.passed).count();
    let sum_all: u64 = protocols.iter().map(|p| p.total_score as u64).sum();
    let sum_present: u64 = protocols
        .iter()
        .filter(|p| p.present)
        .map(|p| p.total_score as u64)
        .sum();
    let overall_average_score = if total_entries > 0 {
        sum_all as f64 / total_entries as f64
    } else {
        0.0
    };
    let present_average_score = if present_count > 0 {
        sum_present as f64 / present_count as f64
    } else {
        0.0
    };

    ExoticScorecardReport {
        schema: "ExoticScorecardV1",
        scan_dir: dir.display().to_string(),
        total_matrix_entries: total_entries,
        present_count,
        passed_count,
        overall_average_score,
        present_average_score,
        max_score: 20,
        elapsed_ms: start.elapsed().as_secs_f64() * 1000.0,
        protocols,
    }
}

pub fn cmd_exotic_scorecard(dir_opt: Option<&Path>, cfg: &RenderConfig) -> i32 {
    let dir = match dir_opt {
        Some(explicit) => {
            if !explicit.is_dir() {
                emit_io_error(
                    &explicit.display().to_string(),
                    &format!("exotic-scorecard directory does not exist: {}", explicit.display()),
                    cfg,
                );
                return 1;
            }
            explicit.to_path_buf()
        }
        None => default_phase05_dir(),
    };

    let report = evaluate_exotic_directory(&dir);
    let all_present_passed = report.present_count > 0 && report.passed_count == report.present_count;
    let exit_code = if all_present_passed { 0 } else { 1 };

    if cfg.is_sarif() {
        let mut diags = Vec::new();
        if report.present_count == 0 {
            diags.push(DiagnosticEnvelope::error(
                "E_EXOTIC_EMPTY",
                OvenVerdict::Raw,
                Span::default(),
                format!("no `.oven` files found in `{}`", report.scan_dir),
            ));
        } else {
            for p in &report.protocols {
                if p.present && !p.passed {
                    diags.push(DiagnosticEnvelope::error(
                        "E_EXOTIC_FAILED",
                        OvenVerdict::Burnt,
                        Span::default(),
                        format!(
                            "{} ({}) failed rubric ({}/20, status: {})",
                            p.id, p.name, p.total_score, p.status
                        ),
                    ));
                }
            }
        }
        cfg.print_json(&build_sarif("exotic-scorecard", &report.scan_dir, "", &diags));
        return exit_code;
    }

    if cfg.is_json() {
        cfg.print_json(&report);
        return exit_code;
    }

    let mut table = make_table(
        &[
            "ID", "Protocol", "Check", "Exec", "Audit", "Proof", "LaTeX", "Score", "Status",
        ],
        cfg,
    );

    for row in &report.protocols {
        let score_str = format!("{:>2} / 20", row.total_score);
        let status_cell = if cfg.use_color {
            let color = match row.status.as_str() {
                "PASS" => Color::Rgb { r: 52, g: 211, b: 153 },
                "PARTIAL" => Color::Rgb { r: 245, g: 194, b: 66 },
                "MISSING" => Color::Rgb { r: 148, g: 163, b: 184 },
                _ => Color::Rgb { r: 239, g: 68, b: 68 },
            };
            Cell::new(&row.status).fg(color)
        } else {
            Cell::new(&row.status)
        };
        let dash = |v: u8| if row.present { format!("{v}/4") } else { "—".to_string() };
        table.add_row(vec![
            Cell::new(&row.id),
            Cell::new(&row.name),
            Cell::new(dash(row.axes.expressiveness)),
            Cell::new(dash(row.axes.execution)),
            Cell::new(dash(row.axes.audit)),
            Cell::new(dash(row.axes.proof)),
            Cell::new(dash(row.axes.latex)),
            Cell::new(score_str),
            status_cell,
        ]);
    }

    let badge = if report.passed_count == report.total_matrix_entries && report.total_matrix_entries > 0 {
        cfg.emerald("✓ ALL PASSED")
    } else if report.passed_count > 0 {
        cfg.amber(&format!("{}/{} PASSED", report.passed_count, report.total_matrix_entries))
    } else {
        cfg.dim(&format!("0/{} PRESENT", report.total_matrix_entries))
    };

    let header = vec![
        format!("Scan Dir  {}", cfg.bold(&report.scan_dir)),
        format!(
            "Summary   {}/{} passed  ·  {}/{} present  ·  overall avg {:.2} / 20  ·  present avg {:.2} / 20",
            report.passed_count,
            report.total_matrix_entries,
            report.present_count,
            report.total_matrix_entries,
            report.overall_average_score,
            report.present_average_score
        ),
        format!("Elapsed   {:.1}ms", report.elapsed_ms),
    ];

    let accent = if report.passed_count == report.total_matrix_entries && report.total_matrix_entries > 0 {
        (52, 211, 153)
    } else if report.passed_count > 0 {
        (245, 194, 66)
    } else {
        (120, 115, 108)
    };

    print!(
        "{}",
        render_card(
            "ProofOven Exotic Completeness Scorecard (EX-01..EX-24)",
            &badge,
            &[header],
            cfg,
            Some(accent),
        )
    );
    if cfg.format != OutputFormat::Json {
        println!("{table}");
    }
    exit_code
}
