use crate::cli_commands::{
    AttackArgs, BakeArgs, CookArgs, EstimateArgs, LatexArgs, VerifyArtifactArgs,
};
use crate::cli_dispatch::{resolve_file_or_err, DispatchCtx};
use crate::{artifact, bake, common, cook, estimate, kitchen};

pub(super) fn handle_bake(a: BakeArgs, ctx: &DispatchCtx<'_>) -> i32 {
    let path = match resolve_file_or_err(a.file.as_deref(), ctx.loaded_kitchen, ctx.cfg) {
        Ok(p) => p,
        Err(code) => return code,
    };
    let eff_level = a.level.as_deref().or_else(|| {
        if ctx.resolved.profile_name.is_some() {
            ctx.resolved.level.as_deref()
        } else {
            None
        }
    });
    let eff_metric_raw = a
        .metric
        .as_deref()
        .or(ctx.resolved.metric.as_deref())
        .unwrap_or("br-fixed");
    let eff_metric = match common::parse_metric(eff_metric_raw) {
        Ok(m) => m,
        Err(e) => {
            common::emit_io_error("bake", &e, ctx.cfg);
            return 1;
        }
    };
    let eff_target_bits = a.target_bits.unwrap_or(ctx.resolved.target_bits as f64);
    let manifest_property_trials = ctx.loaded_kitchen.and_then(|k| {
        let prof_trials = ctx
            .resolved
            .profile_name
            .as_deref()
            .and_then(|p| k.manifest.profile.get(p))
            .and_then(|p| p.property_trials);
        prof_trials.or(k.manifest.exec.property_trials)
    });
    let bake_opts = bake::BakeOptions {
        level: eff_level,
        seed: ctx.seed,
        strict: a.strict || ctx.resolved.strict,
        target_bits: eff_target_bits,
        target_bits_explicit: a.target_bits.is_some(),
        property_trials: manifest_property_trials,
        metric: eff_metric,
        quantum: a.quantum || ctx.resolved.quantum,
        export_lean: a.export_lean.as_deref(),
        no_lean: a.no_lean,
        no_certify: a.no_certify,
        synthesize_sim: a.synthesize_sim,
        auto_resolve: a.auto_resolve,
        suggest_primitives: a.suggest_primitives,
        certify_rust: a.certify_rust,
        certify_lean: a.certify_lean,
        certify_both: a.certify_both,
        emit_cert: a.emit_cert.as_deref(),
        cert_v2: a.cert_v2,
        engine: a.engine.as_deref(),
        shadow: a.shadow,
    };
    bake::cmd_bake(&path, &bake_opts, ctx.cfg)
}

pub(super) fn handle_estimate(a: EstimateArgs, ctx: &DispatchCtx<'_>) -> i32 {
    let eff_metric_raw = a
        .metric
        .as_deref()
        .or(ctx.resolved.metric.as_deref())
        .unwrap_or("br-fixed");
    let eff_metric = match common::parse_metric(eff_metric_raw) {
        Ok(m) => m,
        Err(e) => {
            common::emit_io_error("estimate", &e, ctx.cfg);
            return 1;
        }
    };
    let eff_target_bits = a.target_bits.unwrap_or(ctx.resolved.target_bits as f64);
    let eff_quantum = a.quantum || ctx.resolved.quantum;
    let plot_opts = estimate::EstimatePlotOptions {
        plot: a.plot,
        export_svg: a.export_svg.as_deref(),
        export_pgfplots: a.export_pgfplots.as_deref(),
    };
    if let Some(ref fam_name) = a.family {
        estimate::cmd_estimate_family(
            fam_name,
            eff_target_bits,
            eff_metric,
            eff_quantum,
            a.synthesize_params,
            &plot_opts,
            ctx.cfg,
        )
    } else if let Some(ref scheme_name) = a.scheme {
        estimate::cmd_estimate_scheme(
            scheme_name,
            eff_target_bits,
            eff_metric,
            eff_quantum,
            a.synthesize_params,
            &plot_opts,
            ctx.cfg,
        )
    } else {
        let path = match resolve_file_or_err(a.file.as_deref(), ctx.loaded_kitchen, ctx.cfg) {
            Ok(p) => p,
            Err(code) => return code,
        };
        estimate::cmd_estimate_explicit(
            &path,
            eff_target_bits,
            a.target_bits.is_some(),
            eff_metric,
            eff_quantum,
            a.synthesize_params,
            &plot_opts,
            ctx.cfg,
        )
    }
}

pub(super) fn handle_attack(a: AttackArgs, ctx: &DispatchCtx<'_>) -> i32 {
    let positional_is_concrete_file = a.file.as_deref().is_some_and(|p| {
        matches!(
            p.extension()
                .and_then(|e| e.to_str())
                .map(|e| e.to_ascii_lowercase()),
            Some(ref e) if e == "json" || e == "jsonl"
        )
    });
    let standalone_ok = a.certify_lrat
        || a.sym_mode.is_some()
        || a.target.is_some()
        || a.from_trace.is_some()
        || a.select_key
        || !a.plugin.is_empty()
        || positional_is_concrete_file
        || a.pillar.as_deref().is_some_and(|p| {
            matches!(
                p.trim().to_ascii_lowercase().as_str(),
                "sym" | "symmetric" | "nt" | "number-theory" | "bv" | "bitvector"
            )
        });
    let resolved_path = match kitchen::resolve_entry_file(a.file.as_deref(), ctx.loaded_kitchen) {
        Ok(p) => Some(p),
        Err(_) if standalone_ok && a.file.is_none() => None,
        Err(msg) => {
            common::emit_io_error("manifest", &msg, ctx.cfg);
            return 1;
        }
    };
    bake::cmd_attack(
        resolved_path.as_deref(),
        a.pillar.as_deref(),
        a.sym_mode.as_deref(),
        &a.plugin,
        a.certify_lrat,
        a.tui,
        a.target.as_deref(),
        a.from_trace.as_deref(),
        &a.params,
        a.select_key,
        ctx.seed,
        a.engine.as_deref(),
        a.shadow,
        ctx.cfg,
    )
}

pub(super) fn handle_cook(a: CookArgs, ctx: &DispatchCtx<'_>) -> i32 {
    if let Err(msg) = cook::validate_cook_options(
        &a.to,
        a.entry.is_some(),
        a.verify,
        a.certify,
        a.verify_aeneas,
        a.style.is_some(),
        a.bib,
        a.check,
        a.strict_camera_ready,
    ) {
        common::emit_io_error("cook", &msg, ctx.cfg);
        return 1;
    }
    let path = match resolve_file_or_err(a.file.as_deref(), ctx.loaded_kitchen, ctx.cfg) {
        Ok(p) => p,
        Err(code) => return code,
    };
    let eff_style = a
        .style
        .as_deref()
        .or(ctx.resolved.latex_style.as_deref())
        .unwrap_or("cryptocode");
    cook::cmd_cook(
        &path,
        &a.to,
        eff_style,
        a.bib || ctx.resolved.latex_bib,
        a.out.as_deref(),
        ctx.kitchen_latex_out,
        ctx.kitchen_bin_out,
        a.entry.as_deref(),
        a.verify,
        a.certify,
        a.verify_aeneas,
        a.check,
        a.strict_camera_ready || ctx.resolved.latex_strict_camera_ready,
        ctx.cfg,
    )
}

pub(super) fn handle_latex(a: LatexArgs, ctx: &DispatchCtx<'_>) -> i32 {
    let path = match resolve_file_or_err(a.file.as_deref(), ctx.loaded_kitchen, ctx.cfg) {
        Ok(p) => p,
        Err(code) => return code,
    };
    let eff_style = a
        .style
        .as_deref()
        .or(ctx.resolved.latex_style.as_deref())
        .unwrap_or("cryptocode");
    cook::cmd_cook(
        &path,
        "latex",
        eff_style,
        a.bib || ctx.resolved.latex_bib,
        a.out.as_deref(),
        ctx.kitchen_latex_out,
        ctx.kitchen_bin_out,
        None,
        false,
        false,
        false,
        a.check,
        a.strict_camera_ready || ctx.resolved.latex_strict_camera_ready,
        ctx.cfg,
    )
}

pub(super) fn handle_verify_artifact(a: VerifyArtifactArgs, ctx: &DispatchCtx<'_>) -> i32 {
    let verify_opts = artifact::VerifyArtifactOptions {
        out_badge: a.out_badge.as_deref(),
        strict: a.strict,
        lean_root: a.lean_root.as_deref(),
        certify_lean: a.certify_lean,
        certify_both: a.certify_both,
        no_lean: a.no_lean,
        emit_certs: a.emit_certs.as_deref(),
        cert_v2: a.cert_v2,
        seed: ctx.seed,
    };
    artifact::cmd_verify_artifact(&a.path, &verify_opts, ctx.cfg)
}
