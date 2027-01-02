use super::cert::sanitize_lean_ident;
use super::native_bin::TempDirGuard;
use crate::common::find_lean_root;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

fn is_executable_file(path: &Path) -> bool {
    let Ok(meta) = fs::metadata(path) else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        return (meta.permissions().mode() & 0o111) != 0;
    }
    #[cfg(not(unix))]
    {
        true
    }
}

pub(super) fn verify_rust_pack_dirs() -> Vec<PathBuf> {
    let mut dirs = Vec::new();
    // 1. Explicit PROOFOVEN_PANTRY_DIR override
    if let Ok(custom) = std::env::var("PROOFOVEN_PANTRY_DIR")
        && !custom.trim().is_empty()
    {
        let base = PathBuf::from(custom).join("packs").join("verify-rust");
        dirs.push(base.join("bin"));
        dirs.push(base);
    }
    // 2. Verified project-local `.proofoven/pantry/packs/verify-rust` (CWD and ancestors)
    for local_dir in crate::pantry::verified_local_pack_dirs("verify-rust") {
        if !dirs.contains(&local_dir) {
            dirs.push(local_dir);
        }
    }
    // 3. User-level $HOME/.proofoven/pantry/packs/verify-rust
    if let Some(home) = std::env::var_os("HOME").or_else(|| std::env::var_os("USERPROFILE")) {
        let base = PathBuf::from(home)
            .join(".proofoven")
            .join("pantry")
            .join("packs")
            .join("verify-rust");
        dirs.push(base.join("bin"));
        dirs.push(base);
    }
    dirs
}

pub(super) fn find_tool_in_path_or_pack(tool: &str, pack_dirs: &[PathBuf]) -> Option<PathBuf> {
    let candidates: Vec<String> = if cfg!(windows) {
        vec![format!("{tool}.exe"), tool.to_string()]
    } else {
        vec![tool.to_string()]
    };
    for dir in pack_dirs {
        for name in &candidates {
            let p = dir.join(name);
            if is_executable_file(&p)
                && crate::pantry::verify_local_pack_binary(&p, "verify-rust")
            {
                return Some(p);
            }
        }
    }
    if let Some(path_var) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path_var) {
            for name in &candidates {
                let p = dir.join(name);
                if is_executable_file(&p) {
                    return Some(p);
                }
            }
        }
    }
    None
}

fn collect_lean_files(dir: &Path, out: &mut Vec<(PathBuf, u64)>) -> Result<(), String> {
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("failed reading directory `{}`: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("failed reading directory entry: {e}"))?;
        let path = entry.path();
        if path.is_dir() {
            collect_lean_files(&path, out)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some("lean") {
            let meta = fs::metadata(&path)
                .map_err(|e| format!("failed stating `{}`: {e}", path.display()))?;
            if meta.is_file() {
                out.push((path, meta.len()));
            }
        }
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(())
}

fn copy_dir_all(src: &Path, dst: &Path) -> Result<(), String> {
    fs::create_dir_all(dst)
        .map_err(|e| format!("failed creating output dir `{}`: {e}", dst.display()))?;
    for entry in fs::read_dir(src)
        .map_err(|e| format!("failed reading staging dir `{}`: {e}", src.display()))?
    {
        let entry = entry.map_err(|e| format!("failed reading staging entry: {e}"))?;
        let from = entry.path();
        let to = dst.join(entry.file_name());
        if from.is_dir() {
            copy_dir_all(&from, &to)?;
        } else {
            fs::copy(&from, &to).map_err(|e| {
                format!(
                    "failed copying `{}` to `{}`: {e}",
                    from.display(),
                    to.display()
                )
            })?;
        }
    }
    Ok(())
}

fn path_with_tool_dir(tool_bin: &Path) -> std::ffi::OsString {
    let mut entries = Vec::new();
    if let Some(parent) = tool_bin.parent() {
        entries.push(parent.to_path_buf());
    }
    if let Some(existing) = std::env::var_os("PATH") {
        entries.extend(std::env::split_paths(&existing));
    }
    std::env::join_paths(entries).unwrap_or_default()
}

fn verify_aeneas_lean_files(lean_files: &[PathBuf]) -> Result<(), String> {
    let lean_root_opt = find_lean_root(None);
    let lake_opt = proofoven_lean_bridge::runner::find_lake().ok();
    let lean_on_path = find_tool_in_path_or_pack("lean", &[]);

    let use_lake = lean_root_opt.is_some() && lake_opt.is_some();
    if !use_lake && lean_on_path.is_none() {
        return Err(
            "Aeneas Lean verification failed: Lean 4 toolchain (`lake` with `lean/` workspace or `lean` on PATH) is unavailable (fail closed)"
                .to_string(),
        );
    }

    for lean_file in lean_files {
        let output = if let (Some(lean_root), Some(lake_bin)) =
            (lean_root_opt.as_deref(), lake_opt.as_deref())
        {
            Command::new(lake_bin)
                .current_dir(lean_root)
                .env("PATH", path_with_tool_dir(lake_bin))
                .args(["env", "lean"])
                .arg(lean_file)
                .output()
                .map_err(|e| {
                    format!(
                        "failed to invoke `lake env lean` on `{}`: {e}",
                        lean_file.display()
                    )
                })?
        } else if let Some(lean_bin) = lean_on_path.as_deref() {
            Command::new(lean_bin)
                .arg(lean_file)
                .output()
                .map_err(|e| {
                    format!(
                        "failed to invoke `lean` on `{}`: {e}",
                        lean_file.display()
                    )
                })?
        } else {
            return Err(
                "Aeneas Lean verification failed: Lean 4 toolchain unavailable (fail closed)"
                    .to_string(),
            );
        };
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        if !output.status.success() {
            return Err(format!(
                "Lean 4 kernel check failed for Aeneas output `{}` (exit {:?}):\n{stderr}\n{stdout}",
                lean_file.display(),
                output.status.code()
            ));
        }
        if stdout.contains("declaration uses 'sorry'")
            || stderr.contains("declaration uses 'sorry'")
            || stdout.contains("sorryAx")
            || stderr.contains("sorryAx")
        {
            return Err(format!(
                "Lean 4 kernel check rejected Aeneas output `{}`: contains `sorry` / `sorryAx`",
                lean_file.display()
            ));
        }
    }
    Ok(())
}

pub(super) fn run_aeneas_pipeline(
    charon_bin: &Path,
    aeneas_bin: &Path,
    stem: &str,
    rust_src: &str,
    out_dir: Option<&Path>,
) -> Result<serde_json::Value, String> {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let crate_name = sanitize_lean_ident(stem).to_ascii_lowercase();
    let work_dir = std::env::temp_dir().join(format!(
        "proofoven_aeneas_{}_{}_{}",
        std::process::id(),
        nanos,
        crate_name
    ));
    let _guard = TempDirGuard(work_dir.clone());

    let src_dir = work_dir.join("src");
    fs::create_dir_all(&src_dir)
        .map_err(|e| format!("failed to create Aeneas temp workspace: {e}"))?;
    let cargo_toml = format!(
        "[package]\nname = \"{crate_name}\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[workspace]\n"
    );
    fs::write(work_dir.join("Cargo.toml"), cargo_toml)
        .map_err(|e| format!("failed writing temp Cargo.toml: {e}"))?;
    fs::write(src_dir.join("lib.rs"), rust_src)
        .map_err(|e| format!("failed writing temp src/lib.rs: {e}"))?;

    let llbc_path = work_dir.join(format!("{crate_name}.llbc"));
    let charon_out = Command::new(charon_bin)
        .current_dir(&work_dir)
        .args(["cargo", "--dest-file"])
        .arg(&llbc_path)
        .output()
        .map_err(|e| format!("failed to invoke `charon`: {e}"))?;
    if !charon_out.status.success() {
        let stderr = String::from_utf8_lossy(&charon_out.stderr);
        let stdout = String::from_utf8_lossy(&charon_out.stdout);
        return Err(format!(
            "Charon LLBC extraction failed (exit {:?}):\n{stderr}\n{stdout}",
            charon_out.status.code()
        ));
    }

    let llbc_len = fs::metadata(&llbc_path)
        .ok()
        .filter(|m| m.is_file())
        .map(|m| m.len())
        .unwrap_or(0);
    if llbc_len == 0 {
        return Err(format!(
            "Charon exited 0 but produced a missing or empty LLBC artifact at `{}`",
            llbc_path.display()
        ));
    }

    let lean_stage = work_dir.join("aeneas_lean_stage");
    fs::create_dir_all(&lean_stage)
        .map_err(|e| format!("failed creating Aeneas Lean staging dir: {e}"))?;

    let lean_dest = match out_dir {
        Some(p)
            if p.is_dir()
                || p.extension().and_then(|e| e.to_str()) != Some("rs") =>
        {
            p.join("aeneas_lean")
        }
        Some(p) => p
            .parent()
            .filter(|par| !par.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."))
            .join("aeneas_lean"),
        None => work_dir.join("aeneas_lean"),
    };

    let aeneas_out = Command::new(aeneas_bin)
        .args(["-backend", "lean", "-dest"])
        .arg(&lean_stage)
        .arg(&llbc_path)
        .output()
        .map_err(|e| format!("failed to invoke `aeneas`: {e}"))?;
    if !aeneas_out.status.success() {
        let stderr = String::from_utf8_lossy(&aeneas_out.stderr);
        let stdout = String::from_utf8_lossy(&aeneas_out.stdout);
        return Err(format!(
            "Aeneas Lean translation failed (exit {:?}):\n{stderr}\n{stdout}",
            aeneas_out.status.code()
        ));
    }

    let mut lean_entries = Vec::new();
    collect_lean_files(&lean_stage, &mut lean_entries)?;
    let non_empty_lean_files: Vec<PathBuf> = lean_entries
        .iter()
        .filter(|(_, len)| *len > 0)
        .map(|(p, _)| p.clone())
        .collect();
    if non_empty_lean_files.is_empty() {
        return Err(format!(
            "Aeneas exited 0 but produced no non-empty `.lean` files in `{}`",
            lean_dest.display()
        ));
    }

    let all_lean_paths: Vec<PathBuf> = lean_entries.iter().map(|(p, _)| p.clone()).collect();
    verify_aeneas_lean_files(&all_lean_paths)?;

    if out_dir.is_some() {
        copy_dir_all(&lean_stage, &lean_dest)?;
    }

    let checked_rel_paths: Vec<String> = all_lean_paths
        .iter()
        .map(|p| {
            p.strip_prefix(&lean_stage)
                .unwrap_or(p)
                .display()
                .to_string()
        })
        .collect();

    Ok(serde_json::json!({
        "status": "verified",
        "charon_bin": charon_bin.display().to_string(),
        "aeneas_bin": aeneas_bin.display().to_string(),
        "llbc_extracted": true,
        "llbc_bytes": llbc_len,
        "lean_files_checked": checked_rel_paths,
        "lean_verified": true,
        "aeneas_lean_dir": lean_dest.display().to_string(),
    }))
}

