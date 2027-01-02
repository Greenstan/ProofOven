use super::bin_template::generate_cooked_main_rs;
use crate::common::emit_io_error;
use crate::render::{render_card, RenderConfig};
use crate::rust_codegen::try_transpile_to_safe_rust;
use proofoven_syntax::{SourceFile, TopDecl};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

fn resolve_bin_output_path(
    stem: &str,
    out_opt: Option<&Path>,
    kitchen_bin_out_dir: Option<&Path>,
) -> PathBuf {
    let exe_name = if cfg!(windows) {
        format!("{stem}.exe")
    } else {
        stem.to_string()
    };
    if let Some(out) = out_opt {
        let as_str = out.to_string_lossy();
        if out.is_dir() || as_str.ends_with('/') || as_str.ends_with('\\') {
            out.join(exe_name)
        } else {
            out.to_path_buf()
        }
    } else if let Some(kdir) = kitchen_bin_out_dir {
        kdir.join(exe_name)
    } else {
        PathBuf::from(exe_name)
    }
}

pub(super) struct TempDirGuard(pub(super) PathBuf);

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub(super) fn compile_to_native_bin(
    source_path: &str,
    source_text: &str,
    ast: &SourceFile,
    stem: &str,
    entry: Option<&str>,
    out_opt: Option<&Path>,
    kitchen_bin_out_dir: Option<&Path>,
    cfg: &RenderConfig,
) -> i32 {
    let out_path = resolve_bin_output_path(stem, out_opt, kitchen_bin_out_dir);
    if let Some(parent) = out_path.parent()
        && !parent.as_os_str().is_empty()
        && let Err(e) = fs::create_dir_all(parent)
    {
        emit_io_error(
            &parent.display().to_string(),
            &format!("failed to create output directory: {e}"),
            cfg,
        );
        return 1;
    }

    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let build_dir = std::env::temp_dir().join(format!(
        "proofoven_cook_bin_{}_{}_{}",
        std::process::id(),
        nanos,
        stem.chars()
            .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
            .collect::<String>()
    ));
    let _guard = TempDirGuard(build_dir.clone());

    // Stage B fast path: pure typed top-level executable programs compile directly via
    // `rustc --edition=2021 -C opt-level=3` to a zero-dependency `#![forbid(unsafe_code)]`
    // standalone native binary. Function-only `.oven` files (no top-level statements, where
    // users invoke `./out --eval 'foo()'`) and files defining `fn main` (which would collide
    // with `rust_codegen`'s generated `fn main()`) fall through to the embedded-VM binary,
    // which provides the full `--eval`/`--input`/`--entry`/`--stdin`/`--format json` harness.
    let has_top_level_stmts = ast
        .items
        .iter()
        .any(|item| matches!(item.node, TopDecl::Stmt(_)));
    let has_user_fn_main = ast
        .items
        .iter()
        .any(|item| matches!(&item.node, TopDecl::Fn { name, .. } if name == "main"));
    if entry.is_none()
        && has_top_level_stmts
        && !has_user_fn_main
        && let Ok(rust_src) = try_transpile_to_safe_rust(ast, source_path)
    {
        if let Err(e) = fs::create_dir_all(&build_dir) {
            emit_io_error(
                &build_dir.display().to_string(),
                &format!("failed to create temporary build directory: {e}"),
                cfg,
            );
            return 1;
        }
        let rs_path = build_dir.join("main.rs");
        if let Err(e) = fs::write(&rs_path, &rust_src) {
            emit_io_error("cook", &format!("failed writing main.rs: {e}"), cfg);
            return 1;
        }
        let rustc_out = match Command::new("rustc")
            .args([
                "--edition=2021",
                "-C",
                "opt-level=3",
                "-C",
                "codegen-units=1",
                "-o",
            ])
            .arg(&out_path)
            .arg(&rs_path)
            .output()
        {
            Ok(o) => o,
            Err(e) => {
                emit_io_error("cook", &format!("failed to spawn rustc: {e}"), cfg);
                return 1;
            }
        };
        if !rustc_out.status.success() {
            let stderr = String::from_utf8_lossy(&rustc_out.stderr);
            emit_io_error(
                source_path,
                &format!("native rustc build failed:\n{stderr}"),
                cfg,
            );
            return 1;
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            if let Ok(meta) = fs::metadata(&out_path) {
                let mut perms = meta.permissions();
                perms.set_mode(0o755);
                let _ = fs::set_permissions(&out_path, perms);
            }
        }
        let size_bytes = fs::metadata(&out_path).map(|m| m.len()).unwrap_or(0);
        if cfg.is_json() {
            cfg.print_json(&serde_json::json!({
                "ok": true,
                "to": "bin",
                "backend": "native-rust",
                "file": source_path,
                "entry": entry,
                "output": out_path.display().to_string(),
                "size_bytes": size_bytes,
            }));
        } else {
            let sec = vec![
                format!("Source   {}", cfg.bold(source_path)),
                format!("Backend  {}", cfg.emerald("native-rust (#![forbid(unsafe_code)])")),
                format!("Entry    {}", "(standalone fn main; no --eval/--input harness)"),
                format!("Binary   {} ({size_bytes} bytes)", cfg.cyan(&out_path.display().to_string())),
            ];
            print!(
                "{}",
                render_card(
                    "ProofOven Cook (Native Binary)",
                    &cfg.emerald("✓ BUILT"),
                    &[sec],
                    cfg,
                    Some((52, 211, 153))
                )
            );
        }
        return 0;
    }

    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let crates_dir = match manifest_dir.parent() {
        Some(p) => p,
        None => {
            emit_io_error("cook", "could not determine compiler crates directory", cfg);
            return 1;
        }
    };
    let syntax_dir = crates_dir.join("proofoven-syntax");
    let eval_dir = crates_dir.join("proofoven-eval");

    let src_dir = build_dir.join("src");
    if let Err(e) = fs::create_dir_all(&src_dir) {
        emit_io_error(
            &src_dir.display().to_string(),
            &format!("failed to create temporary build directory: {e}"),
            cfg,
        );
        return 1;
    }

    let syntax_str = syntax_dir.display().to_string().replace('\\', "/");
    let eval_str = eval_dir.display().to_string().replace('\\', "/");
    let cargo_toml = format!(
        r#"[package]
name = "proofoven_cooked_bin"
version = "0.1.0"
edition = "2024"

[workspace]

[dependencies]
proofoven-syntax = {{ path = "{syntax_str}" }}
proofoven-eval = {{ path = "{eval_str}" }}
serde_json = "1.0"
"#
    );
    let main_rs = generate_cooked_main_rs(source_path, source_text, entry);

    if let Err(e) = fs::write(build_dir.join("Cargo.toml"), cargo_toml) {
        emit_io_error("cook", &format!("failed writing Cargo.toml: {e}"), cfg);
        return 1;
    }
    if let Err(e) = fs::write(src_dir.join("main.rs"), main_rs) {
        emit_io_error("cook", &format!("failed writing main.rs: {e}"), cfg);
        return 1;
    }

    // Use a separate cached target dir so invoking `oven cook --to bin` inside
    // `cargo test` never deadlocks on `compiler/target`.
    let shared_target_dir = std::env::temp_dir().join("proofoven_cook_bin_target");
    let run_cargo = |offline: bool| {
        let mut cmd = Command::new("cargo");
        cmd.current_dir(&build_dir)
            .env("CARGO_TARGET_DIR", &shared_target_dir)
            .arg("build");
        if offline {
            cmd.arg("--offline");
        }
        cmd.output()
    };

    let build_out = match run_cargo(true) {
        Ok(o) if o.status.success() => o,
        _ => match run_cargo(false) {
            Ok(o) => o,
            Err(e) => {
                emit_io_error("cook", &format!("failed to spawn cargo: {e}"), cfg);
                return 1;
            }
        },
    };

    if !build_out.status.success() {
        let stderr = String::from_utf8_lossy(&build_out.stderr);
        emit_io_error(
            source_path,
            &format!("native binary build failed:\n{stderr}"),
            cfg,
        );
        return 1;
    }

    let built_name = if cfg!(windows) {
        "proofoven_cooked_bin.exe"
    } else {
        "proofoven_cooked_bin"
    };
    let built_bin = shared_target_dir.join("debug").join(built_name);
    if let Err(e) = fs::copy(&built_bin, &out_path) {
        emit_io_error(
            &out_path.display().to_string(),
            &format!("failed copying compiled binary from `{}`: {e}", built_bin.display()),
            cfg,
        );
        return 1;
    }

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        if let Ok(meta) = fs::metadata(&out_path) {
            let mut perms = meta.permissions();
            perms.set_mode(0o755);
            let _ = fs::set_permissions(&out_path, perms);
        }
    }

    let size_bytes = fs::metadata(&out_path).map(|m| m.len()).unwrap_or(0);
    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "to": "bin",
            "backend": "embedded-vm",
            "file": source_path,
            "entry": entry,
            "output": out_path.display().to_string(),
            "size_bytes": size_bytes,
        }));
    } else {
        let sec = vec![
            format!("Source   {}", cfg.bold(source_path)),
            format!("Backend  embedded-vm"),
            format!("Entry    {}", entry.unwrap_or("(default roast / --eval)")),
            format!("Binary   {} ({size_bytes} bytes)", cfg.cyan(&out_path.display().to_string())),
        ];
        print!(
            "{}",
            render_card(
                "ProofOven Cook (Native Binary)",
                &cfg.emerald("✓ BUILT"),
                &[sec],
                cfg,
                Some((52, 211, 153))
            )
        );
    }
    0
}
