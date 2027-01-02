use crate::cli_args::{Cli, Commands};
use crate::cli_dispatch_verify::{
    handle_attack, handle_bake, handle_cook, handle_estimate, handle_latex, handle_verify_artifact,
};
use crate::render::{ColorMode, OutputFormat, RenderConfig};
use crate::{
    audit, bake, bigo, cli_docs, common, compile, diff, doctor, exotic, kernel, kitchen, lsp,
    mutate, pantry, render, repl, resolve, roast, studio, workers,
};
use clap::{CommandFactory, Parser};
use std::path::{Path, PathBuf};

pub(super) struct DispatchCtx<'a> {
    pub(super) loaded_kitchen: Option<&'a kitchen::LoadedKitchen>,
    pub(super) resolved: &'a kitchen::ResolvedConfig,
    pub(super) seed: Option<&'a str>,
    pub(super) kitchen_latex_out: Option<&'a Path>,
    pub(super) kitchen_bin_out: Option<&'a Path>,
    pub(super) cfg: &'a RenderConfig,
}

pub(super) fn resolve_file_or_err(
    explicit: Option<&Path>,
    loaded_kitchen: Option<&kitchen::LoadedKitchen>,
    cfg: &RenderConfig,
) -> Result<PathBuf, i32> {
    match kitchen::resolve_entry_file(explicit, loaded_kitchen) {
        Ok(p) => Ok(p),
        Err(msg) => {
            common::emit_io_error("manifest", &msg, cfg);
            Err(1)
        }
    }
}

pub fn execute_cli<I, T>(args: I) -> i32
where
    I: IntoIterator<Item = T>,
    T: Into<std::ffi::OsString> + Clone,
{
    let raw_args: Vec<std::ffi::OsString> = args.into_iter().map(Into::into).collect();
    let show_root_banner = raw_args.len() == 1
        || (raw_args.len() == 2 && matches!(raw_args[1].to_str(), Some("-h" | "--help")));
    if show_root_banner {
        let banner_cfg = RenderConfig::new(OutputFormat::Rich, ColorMode::Auto, false, false);
        print!(
            "{}",
            render::render_logo_banner(
                &banner_cfg,
                "Executable specs, attacks & Lean 4 proofs",
                Some("Run `oven repl` or `oven roast <file.oven>` to start"),
            )
        );
    }
    let cli = Cli::parse_from(raw_args);
    common::set_vm_strict_override(cli.vm_strict);
    let cfg = RenderConfig::new(cli.format.into(), cli.color.into(), cli.quiet, cli.verbose);

    let skip_manifest = matches!(
        cli.command,
        Commands::Init { .. } | Commands::Completions { .. }
    ) && cli.manifest.is_none()
        && cli.profile.is_none();
    let loaded_kitchen = if skip_manifest {
        None
    } else {
        match kitchen::discover_kitchen(cli.manifest.as_deref(), cli.profile.as_deref()) {
            Ok(k) => k,
            Err(msg) => {
                common::emit_io_error("manifest", &msg, &cfg);
                return 1;
            }
        }
    };

    let default_resolved = kitchen::ResolvedConfig::default();
    let resolved = loaded_kitchen
        .as_ref()
        .map(|k| &k.resolved)
        .unwrap_or(&default_resolved);
    let manifest_dir = loaded_kitchen.as_ref().map(|k| k.dir.as_path());

    // Precedence: CLI flags > --profile > ProofOven.kitchen > built-in defaults
    let seed = cli.seed.as_deref().or(resolved.seed.as_deref());
    let device = cli
        .device
        .as_deref()
        .or(resolved.device.as_deref())
        .unwrap_or("auto");
    let kitchen_latex_out = resolved
        .latex_out_dir
        .as_deref()
        .map(|d| kitchen::resolve_dir_against_manifest(d, manifest_dir));
    let kitchen_bin_out = loaded_kitchen
        .as_ref()
        .and_then(|k| k.manifest.cook.bin.as_ref())
        .and_then(|b| b.out_dir.as_deref())
        .map(|d| kitchen::resolve_dir_against_manifest(d, manifest_dir));

    let ctx = DispatchCtx {
        loaded_kitchen: loaded_kitchen.as_ref(),
        resolved,
        seed,
        kitchen_latex_out: kitchen_latex_out.as_deref(),
        kitchen_bin_out: kitchen_bin_out.as_deref(),
        cfg: &cfg,
    };

    match cli.command {
        Commands::Init { name, template } => compile::cmd_init(&name, &template, &cfg),
        Commands::Pantry { command } => {
            pantry::cmd_pantry(&command, loaded_kitchen.as_ref(), &cfg)
        }
        Commands::Lock { out } => {
            kitchen::cmd_lock(loaded_kitchen.as_ref(), out.as_deref(), &cfg)
        }
        Commands::Compile { file, emit, out, show_derived } => {
            let path = match resolve_file_or_err(file.as_deref(), loaded_kitchen.as_ref(), &cfg) {
                Ok(p) => p,
                Err(code) => return code,
            };
            compile::cmd_compile(&path, emit.as_deref(), out.as_deref(), show_derived, &cfg)
        }
        Commands::Check {
            file,
            watch,
            watch_cycles,
        } => {
            let path = match resolve_file_or_err(file.as_deref(), loaded_kitchen.as_ref(), &cfg) {
                Ok(p) => p,
                Err(code) => return code,
            };
            if watch {
                compile::cmd_check_watch(&path, watch_cycles, &cfg)
            } else {
                compile::cmd_check(&path, &cfg)
            }
        }
        Commands::Fmt { files, check, write } => compile::cmd_fmt(&files, check, write, &cfg),
        Commands::Lint {
            file,
            deny_warnings,
        } => {
            let path = match resolve_file_or_err(file.as_deref(), loaded_kitchen.as_ref(), &cfg) {
                Ok(p) => p,
                Err(code) => return code,
            };
            compile::cmd_lint(&path, deny_warnings || resolved.deny_warnings, &cfg)
        }
        Commands::Roast(a) => {
            let path = match resolve_file_or_err(a.file.as_deref(), loaded_kitchen.as_ref(), &cfg) {
                Ok(p) => p,
                Err(code) => return code,
            };
            let ov = roast::EvalOverrides {
                scenario: a.scenario.as_deref(),
                inputs: &a.input_overrides,
                gen_override: a.gen_override.as_deref(),
                random_inputs: a.random_inputs,
                redact_secrets: a.redact_secrets,
                max_steps: a.max_steps,
                auto_resolve: a.auto_resolve,
                resolved,
                manifest_dir,
            };
            roast::cmd_roast(
                &path,
                &a.using_overrides,
                device,
                seed,
                a.save_trace.as_deref(),
                &ov,
                &cfg,
            )
        }
        Commands::Resolve {
            file,
            emit_using,
            write,
            allow_legacy,
            quantum,
        } => {
            let path = match resolve_file_or_err(file.as_deref(), loaded_kitchen.as_ref(), &cfg) {
                Ok(p) => p,
                Err(code) => return code,
            };
            resolve::cmd_resolve(
                &path,
                emit_using,
                write,
                allow_legacy,
                quantum || resolved.quantum,
                &cfg,
            )
        }
        Commands::Eval {
            args,
            using_overrides,
        } => roast::cmd_eval(&args, &using_overrides, seed, device, resolved, manifest_dir, &cfg),
        Commands::Repl { files } => {
            repl::cmd_repl(&files, seed, device, resolved, manifest_dir, &cfg)
        }
        Commands::Sweep {
            file,
            expr,
            scenario,
            runs,
            input_overrides,
            gen_override,
            random_inputs,
        } => {
            let path = match resolve_file_or_err(file.as_deref(), loaded_kitchen.as_ref(), &cfg) {
                Ok(p) => p,
                Err(code) => return code,
            };
            let ov = roast::EvalOverrides {
                scenario: scenario.as_deref(),
                inputs: &input_overrides,
                gen_override: gen_override.as_deref(),
                random_inputs,
                redact_secrets: false,
                max_steps: None,
                auto_resolve: false,
                resolved,
                manifest_dir,
            };
            roast::cmd_sweep(&path, expr.as_deref(), runs, seed, device, &ov, &cfg)
        }
        Commands::Diff { v1, v2 } => diff::cmd_diff(&v1, &v2, &cfg),
        Commands::Trace(a) => {
            let path = match resolve_file_or_err(a.file.as_deref(), loaded_kitchen.as_ref(), &cfg) {
                Ok(p) => p,
                Err(code) => return code,
            };
            roast::cmd_trace(
                &path,
                &a.using_overrides,
                device,
                seed,
                a.save_trace.as_deref(),
                a.tui,
                a.break_on.as_deref(),
                a.into_primitives,
                a.redact_secrets,
                resolved,
                manifest_dir,
                &cfg,
            )
        }
        Commands::Bake(a) => handle_bake(a, &ctx),
        Commands::VerifyCert(a) => bake::cmd_verify_cert(
            &a.cert,
            a.source.as_deref(),
            a.lean_root.as_deref(),
            a.rust,
            a.lean,
            a.both,
            &cfg,
        ),
        Commands::Estimate(a) => handle_estimate(a, &ctx),
        Commands::Attack(a) => handle_attack(a, &ctx),
        Commands::Mutate {
            suite,
            source,
            require_kill_rate,
            lean_root,
        } => {
            if let Some(src_path) = source {
                mutate::cmd_mutate_source(
                    &src_path,
                    require_kill_rate,
                    lean_root.as_deref(),
                    &cfg,
                )
            } else {
                mutate::cmd_mutate(&suite, require_kill_rate, lean_root.as_deref(), &cfg)
            }
        }
        Commands::AuditAxioms { lean_root } => {
            audit::cmd_audit_axioms(lean_root.as_deref(), &cfg)
        }
        Commands::Cook(a) => handle_cook(a, &ctx),
        Commands::Latex(a) => handle_latex(a, &ctx),
        Commands::Bigo { file, empirical } => {
            let path = match resolve_file_or_err(file.as_deref(), loaded_kitchen.as_ref(), &cfg) {
                Ok(p) => p,
                Err(code) => return code,
            };
            bigo::cmd_bigo(&path, empirical, device, seed, resolved, manifest_dir, &cfg)
        }
        Commands::Bench { file } => {
            let path = match resolve_file_or_err(file.as_deref(), loaded_kitchen.as_ref(), &cfg) {
                Ok(p) => p,
                Err(code) => return code,
            };
            roast::cmd_bench(&path, device, seed, resolved, manifest_dir, &cfg)
        }
        Commands::Test { files } => {
            let files = if files.is_empty() {
                match resolve_file_or_err(None, loaded_kitchen.as_ref(), &cfg) {
                    Ok(p) => vec![p],
                    Err(code) => return code,
                }
            } else {
                files
            };
            roast::cmd_test(&files, seed, device, resolved, manifest_dir, &cfg)
        }
        Commands::Doctor => doctor::cmd_doctor(&cfg),
        Commands::Workers { action } => workers::cmd_workers(&action, &cfg),
        Commands::Completions { shell } => {
            if cfg.is_sarif() {
                common::emit_io_error(
                    "completions",
                    "SARIF output is not supported for `oven completions`",
                    &cfg,
                );
                return 1;
            }
            let mut cmd = Cli::command();
            let mut buf = Vec::new();
            clap_complete::generate(shell, &mut cmd, "oven", &mut buf);
            if cfg.is_json() {
                cfg.print_json(&serde_json::json!({
                    "ok": true,
                    "shell": format!("{shell:?}").to_ascii_lowercase(),
                    "script": String::from_utf8_lossy(&buf),
                }));
                return 0;
            }
            use std::io::Write;
            match std::io::stdout().write_all(&buf) {
                Ok(()) => 0,
                Err(e) if e.kind() == std::io::ErrorKind::BrokenPipe => 0,
                Err(e) => {
                    common::emit_io_error(
                        "completions",
                        &format!("failed to write completions: {e}"),
                        &cfg,
                    );
                    1
                }
            }
        }
        Commands::Lsp { stdio } => lsp::cmd_lsp(stdio),
        Commands::Kernel(a) => kernel::cmd_kernel(
            a.notebook.as_deref(),
            a.out.as_deref(),
            a.install_jupyter,
            a.kernelspec_dir.as_deref(),
            a.stdio,
            seed,
            device,
            resolved,
            manifest_dir,
            &cfg,
        ),
        Commands::Studio { file, check, port } => {
            studio::cmd_studio(file.as_deref(), check, port, &cfg)
        }
        Commands::ExoticScorecard { dir } => {
            exotic::cmd_exotic_scorecard(dir.as_deref(), &cfg)
        }
        Commands::VerifyArtifact(a) => handle_verify_artifact(a, &ctx),
    }
}

/// Render the clap-generated CLI reference section embedded in `docs/cli/commands.md`.
pub fn cli_reference_markdown() -> String {
    cli_docs::render_cli_reference_markdown(&Cli::command())
}

pub fn run_cli() {
    let code = execute_cli(std::env::args_os());
    if code != 0 {
        std::process::exit(code);
    }
}
