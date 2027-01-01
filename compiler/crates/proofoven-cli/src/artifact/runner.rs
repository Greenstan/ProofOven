use super::badge::{
    format_badge_status_text, print_artifact_summary_card, render_verification_badge_svg,
    ArtifactBadgeV1, ArtifactFileReport, VerifyArtifactOptions,
};
use super::stage4::{resolve_cert_mode, ArtifactCertMode};
use super::strict_audit::run_strict_audit;
use super::verify_file::{level_rank, verify_single_oven_file};
use proofoven_pipeline::combine_verdict;
use crate::common::{emit_io_error, level_name, parse_level};
use crate::kitchen::KitchenManifest;
use crate::render::RenderConfig;
use proofoven_ir::audit_types::{StageAudit, StageRunStatus};
use proofoven_ir::{ClaimAuditRecord, OvenVerdict};
use proofoven_syntax::Level;
use rayon::prelude::*;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::time::Instant;

fn normalize_posix_path(path: &Path) -> String {
    path.components()
        .filter_map(|c| match c {
            Component::Normal(os) => Some(os.to_string_lossy().into_owned()),
            _ => None,
        })
        .collect::<Vec<_>>()
        .join("/")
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

fn build_badge_stage_audits(
    file_reports: &[ArtifactFileReport],
    artifact_blake3: &str,
    strict: bool,
) -> Vec<StageAudit> {
    let any_stage_ran = |stage: &str| {
        file_reports.iter().any(|f| {
            f.stage_audits
                .iter()
                .any(|a| a.stage == stage && a.status == StageRunStatus::Ran)
        })
    };
    vec![
        StageAudit {
            stage: "stage1_parse_lower_check".to_string(),
            status: StageRunStatus::Ran,
            digest: Some(artifact_blake3.to_string()),
            elapsed_ms: None,
        },
        StageAudit {
            stage: "stage1b_infoflow".to_string(),
            status: if any_stage_ran("stage1b_infoflow") {
                StageRunStatus::Ran
            } else {
                StageRunStatus::Skipped {
                    reason: "skipped due to parse errors".to_string(),
                }
            },
            digest: any_stage_ran("stage1b_infoflow").then(|| artifact_blake3.to_string()),
            elapsed_ms: None,
        },
        StageAudit {
            stage: "stage2_falsify_and_zk".to_string(),
            status: if any_stage_ran("stage2_falsify_and_zk") {
                StageRunStatus::Ran
            } else {
                StageRunStatus::Skipped {
                    reason: "skipped due to parse errors".to_string(),
                }
            },
            digest: any_stage_ran("stage2_falsify_and_zk").then(|| artifact_blake3.to_string()),
            elapsed_ms: None,
        },
        StageAudit {
            stage: "stage3_prove_and_coverage".to_string(),
            status: if any_stage_ran("stage3_prove_and_coverage") {
                StageRunStatus::Ran
            } else {
                StageRunStatus::Skipped {
                    reason: "skipped due to parse errors".to_string(),
                }
            },
            digest: any_stage_ran("stage3_prove_and_coverage")
                .then(|| artifact_blake3.to_string()),
            elapsed_ms: None,
        },
        StageAudit {
            stage: "stage4_certify".to_string(),
            status: if any_stage_ran("stage4_certify") {
                StageRunStatus::Ran
            } else {
                StageRunStatus::Skipped {
                    reason: "no eligible theorems to certify".to_string(),
                }
            },
            digest: any_stage_ran("stage4_certify").then(|| artifact_blake3.to_string()),
            elapsed_ms: None,
        },
        StageAudit {
            stage: "strict_audit".to_string(),
            status: if strict {
                StageRunStatus::Ran
            } else {
                StageRunStatus::Skipped {
                    reason: "strict mode not enabled".to_string(),
                }
            },
            digest: strict.then(|| artifact_blake3.to_string()),
            elapsed_ms: None,
        },
    ]
}

pub fn cmd_verify_artifact(
    target: &Path,
    opts: &VerifyArtifactOptions<'_>,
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

    let (oven_entries, kitchen_path, lock_path): (Vec<(String, PathBuf)>, Option<PathBuf>, Option<PathBuf>) =
        if target.is_file() {
            let parent = target
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or_else(|| Path::new("."));
            let k = parent.join("ProofOven.kitchen");
            let l = parent.join("proofoven.lock");
            let norm_name = target
                .file_name()
                .map(|n| n.to_string_lossy().into_owned())
                .unwrap_or_else(|| normalize_posix_path(target));
            (
                vec![(norm_name, target.to_path_buf())],
                k.is_file().then_some(k),
                l.is_file().then_some(l),
            )
        } else {
            let mut files = Vec::new();
            collect_oven_files_recursive(target, &mut files);
            let mut entries: Vec<(String, PathBuf)> = files
                .into_iter()
                .map(|p| {
                    let rel = p.strip_prefix(target).unwrap_or(&p);
                    (normalize_posix_path(rel), p)
                })
                .collect();
            entries.sort_by(|a, b| a.0.cmp(&b.0));
            let k = target.join("ProofOven.kitchen");
            let l = target.join("proofoven.lock");
            (
                entries,
                k.is_file().then_some(k),
                l.is_file().then_some(l),
            )
        };

    if oven_entries.is_empty() {
        emit_io_error(
            &target.display().to_string(),
            &format!("no `.oven` files found in `{}`", target.display()),
            cfg,
        );
        return 1;
    }

    // Read all files up front and compute deterministic, path-normalized BLAKE3 digest
    let mut hash_items: Vec<(String, Vec<u8>)> = Vec::new();
    let mut kitchen_included = false;
    let mut kitchen_min_level: Option<Level> = None;
    if let Some(ref kp) = kitchen_path {
        match fs::read(kp) {
            Ok(bytes) => {
                if let Ok(raw_toml) = std::str::from_utf8(&bytes)
                    && let Ok(manifest) = KitchenManifest::parse_toml(raw_toml)
                    && let Some(ref lvl_raw) = manifest.project.level
                    && let Ok(lvl) = parse_level(lvl_raw)
                {
                    kitchen_min_level = Some(lvl);
                }
                hash_items.push(("ProofOven.kitchen".to_string(), bytes));
                kitchen_included = true;
            }
            Err(e) => {
                emit_io_error(&kp.display().to_string(), &e.to_string(), cfg);
                return 1;
            }
        }
    }
    let mut lockfile_included = false;
    if let Some(ref lp) = lock_path {
        match fs::read(lp) {
            Ok(bytes) => {
                hash_items.push(("proofoven.lock".to_string(), bytes));
                lockfile_included = true;
            }
            Err(e) => {
                emit_io_error(&lp.display().to_string(), &e.to_string(), cfg);
                return 1;
            }
        }
    }

    let mut oven_sources: Vec<(String, PathBuf, String)> = Vec::with_capacity(oven_entries.len());
    for (rel_posix, file_path) in oven_entries {
        let source = match fs::read_to_string(&file_path) {
            Ok(s) => s,
            Err(e) => {
                emit_io_error(&file_path.display().to_string(), &e.to_string(), cfg);
                return 1;
            }
        };
        hash_items.push((rel_posix.clone(), source.as_bytes().to_vec()));
        oven_sources.push((rel_posix, file_path, source));
    }

    hash_items.sort_by(|a, b| a.0.cmp(&b.0));
    let mut hasher = blake3::Hasher::new();
    let mut hashed_files = Vec::with_capacity(hash_items.len());
    for (norm_name, bytes) in &hash_items {
        hasher.update(norm_name.as_bytes());
        hasher.update(b"\0");
        hasher.update(bytes);
        hasher.update(b"\0");
        hashed_files.push(norm_name.clone());
    }
    let artifact_blake3 = hasher.finalize().to_hex().to_string();
    let short_blake3 = artifact_blake3[..12.min(artifact_blake3.len())].to_string();

    let cert_mode = resolve_cert_mode(opts);

    let mut file_reports = Vec::with_capacity(oven_sources.len());
    let mut overall_verdict = OvenVerdict::Baked;
    let mut lowest_level = Level::L3;
    let mut total_theorems = 0usize;
    let mut open_admits = 0usize;
    let mut total_errors = 0usize;
    let mut attack_witnesses = 0usize;
    let mut tests_total = 0usize;
    let mut tests_passed = 0usize;
    let mut tests_failed = 0usize;
    let mut certificates_verified = 0usize;
    let mut certificates_failed = 0usize;

    let per_file_results: Vec<Result<(Level, ArtifactFileReport), (String, String)>> =
        if oven_sources.len() > 1 {
            oven_sources
                .par_iter()
                .map(|(rel_posix, file_path, source)| {
                    verify_single_oven_file(
                        file_path,
                        rel_posix,
                        source,
                        cert_mode,
                        kitchen_min_level,
                        opts,
                    )
                })
                .collect()
        } else {
            oven_sources
                .iter()
                .map(|(rel_posix, file_path, source)| {
                    verify_single_oven_file(
                        file_path,
                        rel_posix,
                        source,
                        cert_mode,
                        kitchen_min_level,
                        opts,
                    )
                })
                .collect()
        };

    // Collect in deterministic sorted order so the first Err matches sequential execution.
    let per_file_results = match per_file_results
        .into_iter()
        .collect::<Result<Vec<_>, _>>()
    {
        Ok(v) => v,
        Err((err_target, err_msg)) => {
            emit_io_error(&err_target, &err_msg, cfg);
            return 1;
        }
    };

    for (lvl, rep) in per_file_results {
        if level_rank(lvl) < level_rank(lowest_level) {
            lowest_level = lvl;
        }
        overall_verdict = combine_verdict(overall_verdict, rep.verdict);
        total_theorems += rep.theorems;
        open_admits += rep.open_admits;
        total_errors += rep.errors;
        attack_witnesses += rep.attack_witnesses;
        tests_total += rep.tests_total;
        tests_passed += rep.tests_passed;
        tests_failed += rep.tests_failed;
        certificates_verified += rep.certificates_verified;
        certificates_failed += rep.certificates_failed;
        file_reports.push(rep);
    }

    let (strict_audit, toolchain_audit) = if opts.strict {
        (
            Some(run_strict_audit(opts.lean_root, opts.no_lean)),
            Some(proofoven_engines::EngineRegistry::default().build_toolchain_audit()),
        )
    } else {
        (None, None)
    };
    let strict_failed = strict_audit.as_ref().is_some_and(|s| !s.passed)
        || (opts.strict && open_admits > 0);

    let all_files_l3 = lowest_level == Level::L3;
    let rigor_level = level_name(lowest_level).to_string();

    let is_failed = strict_failed
        || total_errors > 0
        || tests_failed > 0
        || attack_witnesses > 0
        || certificates_failed > 0
        || matches!(
            overall_verdict,
            OvenVerdict::Burnt | OvenVerdict::BurntWeak | OvenVerdict::Underbaked | OvenVerdict::Raw
        );

    let all_theorem_files_certified = file_reports.iter().all(|f| {
        f.theorems == 0 || (f.certificates_verified >= f.theorems && f.certificates_failed == 0)
    });

    // Spec 15 F1: `Gold / Certified` (`L3 Certified`) is strictly reserved for V3 semantic
    // certificates (every theorem file must pass V3 Core certification, plus live Lean 4
    // when `--certify-lean`/`--certify-both`/`--strict` is active).
    let v3_semantic_certified = !file_reports.is_empty()
        && file_reports
            .iter()
            .filter(|f| f.theorems > 0)
            .all(|f| f.v3_semantic_certified)
        && file_reports.iter().any(|f| f.v3_semantic_certified);
    let structurally_checked_l3 = !is_failed
        && open_admits == 0
        && matches!(overall_verdict, OvenVerdict::Baked | OvenVerdict::Proofed)
        && all_files_l3
        && total_theorems >= 1
        && certificates_verified >= total_theorems
        && certificates_failed == 0
        && all_theorem_files_certified;

    let is_gold = v3_semantic_certified
        && overall_verdict == OvenVerdict::Baked
        && structurally_checked_l3;

    let cert_backend = if total_theorems == 0 {
        "None".to_string()
    } else if is_gold {
        match cert_mode {
            ArtifactCertMode::Both => "Dual-Certified (Rust + Lean 4)".to_string(),
            ArtifactCertMode::LeanOnly => "Lean-Certified (Lean 4)".to_string(),
            ArtifactCertMode::RustOnly => "Rust-Checked (proofoven-certcheck)".to_string(),
        }
    } else if structurally_checked_l3 {
        "Structurally Checked (V3 Pending)".to_string()
    } else {
        "Uncertified".to_string()
    };

    let (badge_tier, ok, exit_code) = if is_failed {
        let code = if matches!(overall_verdict, OvenVerdict::Burnt | OvenVerdict::Underbaked) {
            3
        } else {
            1
        };
        ("Failed".to_string(), false, code)
    } else if is_gold {
        ("Gold / Certified".to_string(), true, 0)
    } else {
        ("Silver / Functional".to_string(), true, 0)
    };

    let badge_label = format_badge_status_text(
        &badge_tier,
        &rigor_level,
        &cert_backend,
        opts.no_lean,
        open_admits,
        overall_verdict,
        &short_blake3,
        structurally_checked_l3,
    );
    let badge_stage_audits = build_badge_stage_audits(&file_reports, &artifact_blake3, opts.strict);
    let badge_claim_provenance: Vec<ClaimAuditRecord> = file_reports
        .iter()
        .flat_map(|f| f.claim_provenance.iter().cloned())
        .collect();

    let mut receipt = ArtifactBadgeV1 {
        schema: "ArtifactBadgeV1",
        ok,
        target: target.display().to_string(),
        badge_tier,
        badge_label,
        verdict: overall_verdict,
        rigor_level,
        artifact_blake3,
        short_blake3,
        kitchen_manifest_included: kitchen_included,
        lockfile_included,
        hashed_files,
        files_checked: file_reports.len(),
        total_theorems,
        open_admits,
        total_errors,
        attack_witnesses,
        tests_total,
        tests_passed,
        tests_failed,
        cert_backend,
        v3_semantic_certified,
        certificates_verified,
        certificates_failed,
        strict_mode: opts.strict,
        no_lean: opts.no_lean,
        strict_audit,
        badge_svg_path: None,
        files: file_reports,
        elapsed_ms: start.elapsed().as_secs_f64() * 1000.0,
        stage_audits: badge_stage_audits,
        claim_provenance: badge_claim_provenance,
        toolchain_audit,
    };

    if let Some(svg_path) = opts.out_badge {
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

    print_artifact_summary_card(&receipt, cfg);
    exit_code
}
