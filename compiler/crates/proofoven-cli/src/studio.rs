use crate::render::{render_card, RenderConfig};
use serde_json::json;
use std::path::{Path, PathBuf};
use std::process::Command;

fn probe_tool(cmd: &str, args: &[&str]) -> Option<String> {
    let mut candidates = vec![PathBuf::from(cmd)];
    if let Ok(home) = std::env::var("HOME") {
        let h = PathBuf::from(home);
        candidates.push(h.join(".bun/bin").join(cmd));
        candidates.push(h.join(".elan/bin").join(cmd));
        candidates.push(h.join(".local/bin").join(cmd));
        candidates.push(h.join(".cargo/bin").join(cmd));
    }
    for bin in candidates {
        if let Ok(out) = Command::new(&bin).args(args).output()
            && out.status.success()
        {
            let stdout = String::from_utf8_lossy(&out.stdout);
            let stderr = String::from_utf8_lossy(&out.stderr);
            let line = stdout
                .lines()
                .chain(stderr.lines())
                .find(|l| !l.trim().is_empty())
                .map(|l| l.trim().to_string());
            return line.or_else(|| Some("present".to_string()));
        }
    }
    None
}

fn find_studio_workspace() -> Option<(PathBuf, PathBuf)> {
    let check_root = |root: &Path| -> Option<(PathBuf, PathBuf)> {
        let studio_dir = root.join("studio");
        let tauri_conf = studio_dir.join("src-tauri/tauri.conf.json");
        if tauri_conf.is_file() {
            Some((studio_dir, tauri_conf))
        } else {
            None
        }
    };

    if let Ok(mut cur) = std::env::current_dir() {
        loop {
            if let Some(found) = check_root(&cur) {
                return Some(found);
            }
            if !cur.pop() {
                break;
            }
        }
    }

    let manifest_root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    if let Some(found) = check_root(&manifest_root) {
        return Some(found);
    }

    None
}

fn probe_oven_binary() -> Option<String> {
    if let Ok(exe) = std::env::current_exe() {
        return Some(exe.display().to_string());
    }
    probe_tool("oven", &["--version"])
}

fn probe_studio_binary() -> Option<String> {
    let mut candidates = vec![PathBuf::from("proofoven-studio")];
    if let Ok(home) = std::env::var("HOME") {
        let h = PathBuf::from(home);
        candidates.push(h.join(".local/bin/proofoven-studio"));
        candidates.push(h.join(".cargo/bin/proofoven-studio"));
    }
    for bin in candidates {
        if let Ok(out) = Command::new(&bin).arg("--version").output()
            && out.status.success()
        {
            return Some(bin.display().to_string());
        }
    }
    None
}

pub fn cmd_studio(file: Option<&Path>, check: bool, port: u16, cfg: &RenderConfig) -> i32 {
    let studio_ws = find_studio_workspace();
    let oven_bin = probe_oven_binary();
    let studio_bin = probe_studio_binary();
    let bun = probe_tool("bun", &["--version"]);
    let npm = probe_tool("npm", &["--version"]);
    let lean = probe_tool("lean", &["--version"]);

    let ready = studio_ws.is_some() && oven_bin.is_some() && (bun.is_some() || npm.is_some());
    let file_str = file.map(|p| p.display().to_string());

    if check {
        if cfg.is_json() {
            cfg.print_json(&json!({
                "ok": true,
                "mode": "check",
                "ready": ready,
                "port": port,
                "file": file_str,
                "checks": {
                    "studio_workspace": {
                        "found": studio_ws.is_some(),
                        "path": studio_ws.as_ref().map(|(d, _)| d.display().to_string()),
                        "tauri_conf": studio_ws.as_ref().map(|(_, c)| c.display().to_string()),
                    },
                    "oven_binary": {
                        "found": oven_bin.is_some(),
                        "path": oven_bin,
                    },
                    "studio_binary": {
                        "found": studio_bin.is_some(),
                        "path": studio_bin,
                    },
                    "bun": {
                        "found": bun.is_some(),
                        "version": bun,
                    },
                    "npm": {
                        "found": npm.is_some(),
                        "version": npm,
                    },
                    "lean": {
                        "found": lean.is_some(),
                        "version": lean,
                    },
                }
            }));
            return 0;
        }

        let mark = |ok: bool, label: &str| {
            if ok {
                format!("{} {label}", cfg.emerald("✓"))
            } else {
                format!("{} {label}", cfg.dim("○"))
            }
        };

        let s1 = vec![
            mark(
                studio_ws.is_some(),
                &format!(
                    "Tauri 2 Studio : {}",
                    studio_ws
                        .as_ref()
                        .map(|(_, c)| c.display().to_string())
                        .unwrap_or_else(|| "studio/src-tauri/tauri.conf.json not found".to_string())
                ),
            ),
            mark(
                oven_bin.is_some(),
                &format!(
                    "oven binary    : {}",
                    oven_bin.as_deref().unwrap_or("not found")
                ),
            ),
            mark(
                bun.is_some() || npm.is_some(),
                &format!(
                    "JS runtime     : bun={} | npm={}",
                    bun.as_deref().unwrap_or("missing"),
                    npm.as_deref().unwrap_or("missing")
                ),
            ),
            mark(
                lean.is_some(),
                &format!(
                    "Lean 4         : {}",
                    lean.as_deref().unwrap_or("missing (optional)")
                ),
            ),
        ];

        let badge = if ready {
            cfg.emerald("✓ READY")
        } else {
            cfg.amber("○ SETUP NEEDED")
        };
        let accent = if ready { (52, 211, 153) } else { (245, 194, 66) };

        print!(
            "{}",
            render_card(
                "ProofOven Studio Check",
                &badge,
                &[s1],
                cfg,
                Some(accent),
            )
        );
        return 0;
    }

    // Normal launch / guidance mode (safe on headless hosts)
    let launch_cmd = if let Some((ref dir, _)) = studio_ws {
        if bun.is_some() {
            format!(
                "cd {} && bun install && bun run tauri dev -- --port {port}",
                dir.display()
            )
        } else {
            format!(
                "cd {} && npm install && npm run tauri dev -- --port {port}",
                dir.display()
            )
        }
    } else {
        format!("cd studio && bun install && bun run tauri dev -- --port {port}")
    };

    if cfg.is_json() {
        cfg.print_json(&json!({
            "ok": true,
            "mode": "launch",
            "ready": ready,
            "port": port,
            "file": file_str,
            "studio_binary": studio_bin,
            "studio_workspace": studio_ws.as_ref().map(|(d, _)| d.display().to_string()),
            "launch_command": launch_cmd,
        }));
        return 0;
    }

    let mut s1 = vec![
        format!(
            "{}  {}",
            cfg.dim("Studio binary"),
            studio_bin
                .as_deref()
                .unwrap_or("not installed (build from studio/ workspace)")
        ),
        format!(
            "{}  {}",
            cfg.dim("Workspace    "),
            studio_ws
                .as_ref()
                .map(|(d, _)| d.display().to_string())
                .unwrap_or_else(|| "studio/ not found in current repository".to_string())
        ),
        format!("{}  http://localhost:{port}", cfg.dim("Dev port     ")),
    ];
    if let Some(f) = &file_str {
        s1.push(format!("{}  {f}", cfg.dim("Target file  ")));
    }

    let s2 = vec![
        format!("{}", cfg.gold("Launch / Build Guidance:")),
        format!("  1. {launch_cmd}"),
        "  2. Run `oven studio --check` to verify Tauri 2, bun/npm, oven, and Lean 4."
            .to_string(),
    ];

    print!(
        "{}",
        render_card(
            "ProofOven Studio",
            &cfg.cyan("DESKTOP WORKBENCH"),
            &[s1, s2],
            cfg,
            Some((125, 211, 252)),
        )
    );
    0
}
