use super::types::is_hard_static_error;
use crate::common::{
    apply_manifest_or_discovered_io_sandbox, build_eval_options, dedup_diagnostics, emit_io_error,
    parse_file_only,
};
use crate::kitchen::ResolvedConfig;
use crate::render::{render_diagnostics, RenderConfig};
use proofoven_eval::eval_expr;
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict};
use std::path::{Path, PathBuf};

pub fn cmd_eval(
    args: &[String],
    using: &[String],
    seed: Option<&str>,
    device: &str,
    resolved: &ResolvedConfig,
    manifest_dir: Option<&Path>,
    cfg: &RenderConfig,
) -> i32 {
    let (file_opt, expr_str) = match args {
        [expr] => (None, expr.as_str()),
        [file, expr] => (Some(PathBuf::from(file)), expr.as_str()),
        _ => {
            emit_io_error(
                "eval",
                "usage: oven eval [<file.oven>] <expr>",
                cfg,
            );
            return 1;
        }
    };

    let loaded_file = if let Some(ref path) = file_opt {
        match parse_file_only(path, cfg) {
            Ok((display, src, ast)) => Some((display, src, ast)),
            Err(code) => return code,
        }
    } else {
        None
    };

    let expr = match proofoven_syntax::parse_expr(expr_str) {
        Ok(e) => e,
        Err(errs) => {
            crate::common::emit_parse_errors("<eval>", expr_str, &errs, cfg);
            return 1;
        }
    };

    // AUD-CLI-2: Run Stage 1 static checks (including `E_SYN_AMBIGUOUS_XOR` and other
    // hard `OvenVerdict::Raw` errors) on the loaded file + evaluated expression so `eval`
    // fails closed consistently with `check`, `roast`, and `test`.
    {
        let mut check_items = loaded_file
            .as_ref()
            .map(|(_, _, ast)| ast.items.clone())
            .unwrap_or_default();
        check_items.push(proofoven_syntax::Spanned::new(
            proofoven_syntax::TopDecl::Stmt(proofoven_syntax::Stmt::Expr(expr.clone())),
            expr.span,
        ));
        let check_source = loaded_file
            .as_ref()
            .map(|(_, src, _)| src.clone())
            .unwrap_or_else(|| expr_str.to_string());
        let check_ast = proofoven_syntax::SourceFile {
            items: check_items,
            source: check_source.clone(),
        };
        let compiled = proofoven_ir::lower_and_check(check_ast);
        let static_errors: Vec<DiagnosticEnvelope> = dedup_diagnostics(compiled.diagnostics)
            .into_iter()
            .filter(is_hard_static_error)
            .collect();
        if !static_errors.is_empty() {
            let display = loaded_file
                .as_ref()
                .map(|(d, _, _)| d.as_str())
                .unwrap_or("<eval>");
            if cfg.is_sarif() {
                cfg.print_json(&crate::sarif::build_sarif(
                    "eval",
                    display,
                    &check_source,
                    &static_errors,
                ));
            } else if cfg.is_json() {
                cfg.print_json(&serde_json::json!({
                    "ok": false,
                    "verdict": OvenVerdict::Raw,
                    "exit_code": 1,
                    "file": file_opt.as_ref().map(|p| p.display().to_string()),
                    "expr": expr_str,
                    "diagnostics": static_errors,
                }));
            } else {
                let lines = render_diagnostics(display, &check_source, &static_errors, cfg);
                for line in lines {
                    eprintln!("{line}");
                }
            }
            return 1;
        }
    }

    let loaded_ast = loaded_file.map(|(_, _, ast)| ast);

    let mut opts = match build_eval_options(seed, device, using) {
        Ok(o) => o,
        Err(e) => {
            emit_io_error("<eval>", &e, cfg);
            return 1;
        }
    };
    apply_manifest_or_discovered_io_sandbox(&mut opts, file_opt.as_deref(), resolved, manifest_dir);

    let report = match eval_expr(loaded_ast.as_ref(), &expr, opts) {
        Ok(r) => r,
        Err(e) => {
            emit_io_error("<eval>", &e, cfg);
            return 1;
        }
    };

    if cfg.is_sarif() {
        let target = file_opt
            .as_ref()
            .map(|p| p.display().to_string())
            .unwrap_or_else(|| "<eval>".to_string());
        cfg.print_json(&crate::sarif::build_sarif("eval", &target, expr_str, &[]));
        return 0;
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "file": file_opt.as_ref().map(|p| p.display().to_string()),
            "expr": expr_str,
            "type": report.last_value.type_name(),
            "value": report.last_value.to_display_string(),
            "prints": report.prints,
            "logs": report.logs,
            "warnings": report.warnings,
            "op_count": report.op_count,
        }));
        return 0;
    }

    for p in &report.prints {
        println!("{p}");
    }
    if cfg.verbose {
        for l in &report.logs {
            eprintln!("{} {l}", cfg.dim("[log]"));
        }
        for w in &report.warnings {
            eprintln!("{} {w}", cfg.amber("warning:"));
        }
    }
    println!("{}", report.last_value.to_display_string());
    0
}
