#![cfg_attr(not(debug_assertions), windows_subsystem = "windows")]

use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::env;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn unique_temp_tag() -> String {
    let ts = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let pid = std::process::id();
    let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    format!("{pid}_{ts}_{seq}")
}

#[derive(Debug, Deserialize)]
struct OvenRunRequest {
    action: String,
    #[serde(default)]
    file_path: Option<String>,
    #[serde(default)]
    source: Option<String>,
    #[serde(default)]
    level: Option<String>,
    #[serde(default)]
    quantum: bool,
}

#[derive(Debug, Serialize)]
struct OvenErrorPayload {
    ok: bool,
    exit_code: i32,
    error: String,
    stderr: String,
}

/// Locate the local `oven` CLI binary.
/// Search order: `OVEN_BIN` env var -> repo release build -> repo debug build -> `oven` on PATH.
fn resolve_oven_bin() -> PathBuf {
    if let Ok(explicit) = env::var("OVEN_BIN") {
        let p = PathBuf::from(explicit);
        if p.exists() {
            return p;
        }
    }
    let candidates = [
        PathBuf::from("../../compiler/target/release/oven"),
        PathBuf::from("../compiler/target/release/oven"),
        PathBuf::from("compiler/target/release/oven"),
        PathBuf::from("../../compiler/target/debug/oven"),
        PathBuf::from("../compiler/target/debug/oven"),
    ];
    for candidate in candidates {
        if candidate.exists() {
            return candidate;
        }
    }
    PathBuf::from("oven")
}

/// Materialize an editor buffer into a temporary `.oven` file when `source` is provided,
/// or fall back to an existing file path on disk.
fn materialize_target_file(
    file_path: Option<&str>,
    source: Option<&str>,
) -> Result<(PathBuf, Option<PathBuf>), String> {
    if let Some(src) = source {
        let tmp = env::temp_dir().join(format!("proofoven_studio_{}.oven", unique_temp_tag()));
        let mut f = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp)
            .map_err(|e| format!("failed to create temp .oven file: {e}"))?;
        f.write_all(src.as_bytes())
            .map_err(|e| format!("failed to write temp .oven file: {e}"))?;
        return Ok((tmp.clone(), Some(tmp)));
    }
    let path = file_path
        .map(PathBuf::from)
        .ok_or_else(|| "either `file_path` or `source` must be provided".to_string())?;
    if !path.exists() {
        return Err(format!("target file does not exist: {}", path.display()));
    }
    Ok((path, None))
}

fn invoke_oven_json(args: &[String]) -> Result<Value, String> {
    let oven = resolve_oven_bin();
    let output = Command::new(&oven)
        .args(args)
        .output()
        .map_err(|e| format!("failed to spawn `{}`: {e}", oven.display()))?;

    let stdout = String::from_utf8_lossy(&output.stdout).trim().to_string();
    let stderr = String::from_utf8_lossy(&output.stderr).trim().to_string();

    if !stdout.is_empty() {
        if let Ok(parsed) = serde_json::from_str::<Value>(&stdout) {
            return Ok(parsed);
        }
    }

    if output.status.success() {
        Ok(json!({
            "ok": true,
            "stdout": stdout,
            "stderr": stderr,
        }))
    } else {
        let payload = OvenErrorPayload {
            ok: false,
            exit_code: output.status.code().unwrap_or(1),
            error: if stderr.is_empty() { stdout } else { stderr.clone() },
            stderr,
        };
        serde_json::to_value(payload).map_err(|e| e.to_string())
    }
}

fn cleanup_temp(tmp: Option<PathBuf>) {
    if let Some(path) = tmp {
        let _ = fs::remove_file(path);
    }
}

#[tauri::command]
fn oven_roast(file_path: Option<String>, source: Option<String>) -> Result<Value, String> {
    let (target, tmp) = materialize_target_file(file_path.as_deref(), source.as_deref())?;
    let args = vec![
        "roast".to_string(),
        target.to_string_lossy().into_owned(),
        "--format".to_string(),
        "json".to_string(),
    ];
    let res = invoke_oven_json(&args);
    cleanup_temp(tmp);
    res
}

#[tauri::command]
fn oven_bake(
    file_path: Option<String>,
    source: Option<String>,
    level: Option<String>,
    quantum: Option<bool>,
) -> Result<Value, String> {
    let (target, tmp) = materialize_target_file(file_path.as_deref(), source.as_deref())?;
    let mut args = vec![
        "bake".to_string(),
        target.to_string_lossy().into_owned(),
        "--format".to_string(),
        "json".to_string(),
    ];
    if let Some(lvl) = level {
        args.push("--level".to_string());
        args.push(lvl);
    }
    if quantum.unwrap_or(false) {
        args.push("--quantum".to_string());
    }
    let res = invoke_oven_json(&args);
    cleanup_temp(tmp);
    res
}

#[tauri::command]
fn oven_trace_primitives(
    file_path: Option<String>,
    source: Option<String>,
) -> Result<Value, String> {
    let (target, tmp) = materialize_target_file(file_path.as_deref(), source.as_deref())?;
    let args = vec![
        "trace".to_string(),
        target.to_string_lossy().into_owned(),
        "--into-primitives".to_string(),
        "--format".to_string(),
        "json".to_string(),
    ];
    let res = invoke_oven_json(&args);
    cleanup_temp(tmp);
    res
}

#[tauri::command]
fn oven_estimate(
    file_path: Option<String>,
    source: Option<String>,
    quantum: Option<bool>,
) -> Result<Value, String> {
    let (target, tmp) = materialize_target_file(file_path.as_deref(), source.as_deref())?;
    let mut args = vec![
        "estimate".to_string(),
        target.to_string_lossy().into_owned(),
        "--format".to_string(),
        "json".to_string(),
    ];
    if quantum.unwrap_or(false) {
        args.push("--quantum".to_string());
    }
    let res = invoke_oven_json(&args);
    cleanup_temp(tmp);
    res
}

#[tauri::command]
fn oven_cook_latex(file_path: Option<String>, source: Option<String>) -> Result<Value, String> {
    let (target, tmp) = materialize_target_file(file_path.as_deref(), source.as_deref())?;
    let out_dir = env::temp_dir().join(format!("proofoven_studio_latex_{}", unique_temp_tag()));
    let args = vec![
        "cook".to_string(),
        target.to_string_lossy().into_owned(),
        "--to".to_string(),
        "latex".to_string(),
        "--out".to_string(),
        out_dir.to_string_lossy().into_owned(),
        "--format".to_string(),
        "json".to_string(),
    ];
    let mut res = invoke_oven_json(&args);
    if let Ok(Value::Object(ref mut map)) = res {
        if let Some(written) = map.get("written").and_then(|v| v.as_array()) {
            for item in written {
                if let Some(p) = item.as_str() {
                    if p.ends_with(".tex") && Path::new(p).exists() {
                        if let Ok(tex) = fs::read_to_string(p) {
                            map.insert("latex_preview".to_string(), Value::String(tex));
                            break;
                        }
                    }
                }
            }
        }
    }
    let _ = fs::remove_dir_all(&out_dir);
    cleanup_temp(tmp);
    res
}

#[tauri::command]
fn oven_doctor() -> Result<Value, String> {
    let args = vec![
        "doctor".to_string(),
        "--format".to_string(),
        "json".to_string(),
    ];
    invoke_oven_json(&args)
}

#[tauri::command]
fn oven_run(request: OvenRunRequest) -> Result<Value, String> {
    match request.action.as_str() {
        "roast" => oven_roast(request.file_path, request.source),
        "bake" => oven_bake(
            request.file_path,
            request.source,
            request.level,
            Some(request.quantum),
        ),
        "trace" | "trace_primitives" => oven_trace_primitives(request.file_path, request.source),
        "estimate" => oven_estimate(request.file_path, request.source, Some(request.quantum)),
        "cook_latex" | "latex" => oven_cook_latex(request.file_path, request.source),
        "doctor" => oven_doctor(),
        other => Err(format!("unsupported oven_run action: {other}")),
    }
}

fn main() {
    tauri::Builder::default()
        .invoke_handler(tauri::generate_handler![
            oven_run,
            oven_roast,
            oven_bake,
            oven_trace_primitives,
            oven_estimate,
            oven_cook_latex,
            oven_doctor,
        ])
        .run(tauri::generate_context!())
        .expect("error while running ProofOven Studio");
}
