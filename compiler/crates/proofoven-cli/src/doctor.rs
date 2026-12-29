use crate::render::{render_card, RenderConfig};
use std::path::Path;
use std::process::Command;

fn probe_tool(cmd: &str, args: &[&str]) -> Option<String> {
    let mut candidates = vec![std::path::PathBuf::from(cmd)];
    if let Ok(home) = std::env::var("HOME") {
        let h = std::path::PathBuf::from(home);
        candidates.push(h.join(".elan/bin").join(cmd));
        candidates.push(h.join(".local/bin").join(cmd));
        candidates.push(h.join(".cargo/bin").join(cmd));
    }
    for bin in candidates {
        if let Ok(out) = Command::new(&bin).args(args).output() {
            if out.status.success() {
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
    }
    None
}

fn find_in_cwd_or_ancestors(name: &str) -> Option<String> {
    let mut cur = std::env::current_dir().ok()?;
    loop {
        let candidate = cur.join(name);
        if candidate.exists() {
            return Some(candidate.display().to_string());
        }
        if !cur.pop() {
            return None;
        }
    }
}

pub fn cmd_doctor(cfg: &RenderConfig) -> i32 {
    let version = env!("CARGO_PKG_VERSION");
    let rustc = probe_tool("rustc", &["--version"]).unwrap_or_else(|| "not found".to_string());
    let cargo = probe_tool("cargo", &["--version"]).unwrap_or_else(|| "not found".to_string());
    let threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1);
    let proofoven_kitchen = find_in_cwd_or_ancestors("ProofOven.kitchen");
    let lean_dir = find_in_cwd_or_ancestors("lean")
        .or_else(|| Path::new("../lean").exists().then(|| "../lean".to_string()));
    let lean_bin = probe_tool("lean", &["--version"]);
    let z3 = probe_tool("z3", &["--version"]);
    let bitwuzla = probe_tool("bitwuzla", &["--version"]);
    let cvc5 = probe_tool("cvc5", &["--version"]);
    let tectonic = probe_tool("tectonic", &["--version"]);
    let pdflatex = probe_tool("pdflatex", &["--version"]);
    let nvidia_gpu = probe_tool("nvidia-smi", &["--query-gpu=name", "--format=csv,noheader"]);

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "version": version,
            "runtime": {
                "rustc": rustc,
                "cargo": cargo,
                "cpu_threads": threads,
                "os": std::env::consts::OS,
                "arch": std::env::consts::ARCH,
            },
            "project": {
                "proofoven_kitchen": proofoven_kitchen,
                "lean_dir": lean_dir,
            },
            "solvers": {
                "lean": lean_bin,
                "z3": z3,
                "bitwuzla": bitwuzla,
                "cvc5": cvc5,
            },
            "latex": {
                "tectonic": tectonic,
                "pdflatex": pdflatex,
            },
            "gpu": {
                "backend": if proofoven_eval::gpu_kernels::wgpu_feature_enabled() {
                    if nvidia_gpu.is_some() { "wgpu-gpu (feature enabled; CUDA device detected)" } else { "wgpu-gpu (feature enabled)" }
                } else {
                    "cpu-only release build (enable --features gpu-wgpu for wgpu compute shaders)"
                },
                "wgpu_feature": proofoven_eval::gpu_kernels::wgpu_feature_enabled(),
                "nvidia": nvidia_gpu,
            }
        }));
        return 0;
    }

    let check = |present: bool, label: &str| {
        if present {
            format!("{} {label}", cfg.emerald("✓"))
        } else {
            format!("{} {label}", cfg.dim("○"))
        }
    };

    let s1 = vec![
        format!(
            "{}  {} ({}/{})",
            cfg.dim("ProofOven CLI"),
            cfg.bold(&format!("v{version}")),
            std::env::consts::OS,
            std::env::consts::ARCH
        ),
        format!("{}          {rustc}", cfg.dim("rustc")),
        format!("{}          {cargo}", cfg.dim("cargo")),
        format!("{}    {}", cfg.dim("CPU threads"), cfg.cyan(&threads.to_string())),
    ];
    let s2 = vec![
        check(
            proofoven_kitchen.is_some(),
            &format!(
                "ProofOven.kitchen : {}",
                proofoven_kitchen.as_deref().unwrap_or("not found in CWD/ancestors")
            ),
        ),
        check(
            lean_dir.is_some(),
            &format!(
                "lean/ kernel   : {}",
                lean_dir.as_deref().unwrap_or("not found")
            ),
        ),
    ];
    let s3 = vec![
        check(
            lean_bin.is_some(),
            &format!("Lean 4         : {}", lean_bin.as_deref().unwrap_or("missing (optional in Phase 1)")),
        ),
        check(
            z3.is_some(),
            &format!("Z3             : {}", z3.as_deref().unwrap_or("missing (optional)")),
        ),
        check(
            bitwuzla.is_some(),
            &format!("Bitwuzla       : {}", bitwuzla.as_deref().unwrap_or("missing (optional)")),
        ),
        check(
            cvc5.is_some(),
            &format!("cvc5           : {}", cvc5.as_deref().unwrap_or("missing (optional)")),
        ),
        check(
            tectonic.is_some() || pdflatex.is_some(),
            &format!(
                "LaTeX          : {}",
                tectonic
                    .as_deref()
                    .or(pdflatex.as_deref())
                    .unwrap_or("missing (optional)")
            ),
        ),
        check(
            proofoven_eval::gpu_kernels::wgpu_feature_enabled(),
            &format!(
                "GPU            : wgpu feature {}; {} (CPU rayon fallback always available)",
                if proofoven_eval::gpu_kernels::wgpu_feature_enabled() { "enabled" } else { "disabled in this build" },
                nvidia_gpu.as_deref().unwrap_or("no CUDA device detected")
            ),
        ),
    ];

    print!(
        "{}",
        render_card(
            "ProofOven Doctor",
            &cfg.emerald("✓ OK"),
            &[s1, s2, s3],
            cfg,
            Some((52, 211, 153))
        )
    );
    0
}
