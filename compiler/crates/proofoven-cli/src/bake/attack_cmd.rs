use crate::common::{emit_io_error, parse_and_lower_file};
use crate::render::RenderConfig;
use proofoven_cryptanalysis::run_l1_falsifier_with_options;
use proofoven_cryptanalysis::plugin_registry::{DetectorRegistry, PluginAuditReport};
use proofoven_cryptanalysis::symmetric_trails::{
    AES_SBOX,
    analyze_sbox,
    certify_aes_4round_active_sboxes,
    render_active_sbox_heatmap,
};
use proofoven_ir::OvenVerdict;
use proofoven_pipeline::combine_verdict;
use std::path::Path;
use std::time::Instant;
use super::attack_outcome::compute_attack_outcome;
use super::attack_render::{AttackEmitCtx, emit_attack_output};
use super::attack_targets::{AttackTargetsOutcome, collect_attack_targets};
use super::attack_validate::validate_attack_plugins_or_exit;
use super::bake_budgets::attack_options_for_seed;
use super::concrete_emit::emit_concrete_attack;
use super::concrete_req::{parse_param_overrides, resolve_concrete_request};
use super::probes::{file_has_bv_targets, run_bv_audit_probe, run_nt_audit_probe};
use super::sym_engines::filter_sym_l1_report;
use super::symbolic::parse_engine_selection;
use super::symbolic_run::run_symbolic_engines_for_file;
use super::symbolic_witness::symbolic_results_to_witnesses;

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

    if let Some(rc) = validate_attack_plugins_or_exit(
        &loaded,
        &pillar_norm,
        plugins,
        attack_opts,
        sym_explicit,
        start,
        cfg,
    ) {
        return rc;
    }
    let AttackTargetsOutcome {
        equiv_results,
        ac4_reports,
        mut horizon_notes,
        user_sboxes,
        user_sbox_reports,
        mut file_concrete_audit,
        sym_engines_report,
    } = match collect_attack_targets(
        file,
        &loaded,
        &pillar_norm,
        &sym_mode_norm,
        seed,
        run_equiv,
        run_ac4,
        run_bv,
        run_sym,
        run_nt,
        cfg,
    ) {
        Ok(v) => v,
        Err(rc) => return rc,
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
    let (outcome, elapsed_ms) = compute_attack_outcome(
        &loaded,
        &report,
        &plugin_report,
        &ac4_reports,
        &equiv_results,
        &bv_probe,
        &sym_result,
        &file_concrete_audit,
        &symbolic_pass,
        sym_explicit,
        certify_lrat,
        start,
        cfg,
    );
    emit_attack_output(AttackEmitCtx {
        loaded: &loaded,
        pillar_norm: &pillar_norm,
        sym_mode_norm: &sym_mode_norm,
        plugins,
        certify_lrat,
        tui,
        sym_explicit,
        attack_opts,
        attack_seed_label: &attack_seed_label,
        elapsed_ms,
        report: &mut report,
        plugin_report: &mut plugin_report,
        ac4_reports: &ac4_reports,
        equiv_results: &equiv_results,
        bv_probe: &bv_probe,
        sym_result: &sym_result,
        user_sbox_reports: &user_sbox_reports,
        sym_engines_report: &sym_engines_report,
        nt_probe: &nt_probe,
        file_concrete_audit: &mut file_concrete_audit,
        symbolic_pass: &symbolic_pass,
        horizon_notes: &horizon_notes,
        outcome,
        cfg,
    })
}
