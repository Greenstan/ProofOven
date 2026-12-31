use crate::common::emit_io_error;
use crate::render::{make_table, render_card, RenderConfig};
use comfy_table::{Cell, Color};
use serde::Serialize;
use std::path::PathBuf;
use std::process::Command;

#[derive(Debug, Clone, Serialize)]
struct InProcessEngineStatus {
    name: &'static str,
    tier: &'static str,
    status: &'static str,
    capabilities: &'static str,
}

#[derive(Debug, Clone, Serialize)]
struct ExternalToolStatus {
    name: &'static str,
    available: bool,
    version: Option<String>,
    role: &'static str,
}

#[derive(Debug, Clone, Serialize)]
struct Tier2PackStatus {
    name: &'static str,
    available: bool,
    detected_binaries: Vec<String>,
    expected_binaries: Vec<&'static str>,
    description: &'static str,
}

fn probe_tool(cmd: &str, args: &[&str]) -> Option<String> {
    let mut candidates = vec![PathBuf::from(cmd)];
    if let Ok(home) = std::env::var("HOME") {
        let h = PathBuf::from(home);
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

fn which_exists(cmd: &str) -> bool {
    let mut candidates = vec![PathBuf::from(cmd)];
    if let Ok(home) = std::env::var("HOME") {
        let h = PathBuf::from(home);
        candidates.push(h.join(".elan/bin").join(cmd));
        candidates.push(h.join(".local/bin").join(cmd));
        candidates.push(h.join(".cargo/bin").join(cmd));
    }
    for bin in &candidates {
        if bin.is_absolute() && bin.exists() {
            return true;
        }
    }
    if let Ok(path_var) = std::env::var("PATH") {
        for dir in std::env::split_paths(&path_var) {
            if dir.join(cmd).exists() {
                return true;
            }
        }
    }
    false
}

pub fn cmd_workers(action: &str, cfg: &RenderConfig) -> i32 {
    let norm = action.trim().to_ascii_lowercase();
    if !matches!(norm.as_str(), "status" | "list") {
        emit_io_error(
            action,
            "unknown `oven workers` action (expected `status`)",
            cfg,
        );
        return 1;
    }

    let in_process = vec![
        InProcessEngineStatus {
            name: "proofoven-solver",
            tier: "tier1-in-process",
            status: "active",
            capabilities: "Pure-Rust CDCL SAT + independent LRAT verifier + QF_BV bit-blaster",
        },
        InProcessEngineStatus {
            name: "proofoven-estimators",
            tier: "tier1-in-process",
            status: "active",
            capabilities: "Classical & quantum Core-SVP / GNFS / Pollard-Rho / symmetric estimators",
        },
        InProcessEngineStatus {
            name: "proofoven-lattice",
            tier: "tier1-in-process",
            status: "active",
            capabilities: "Exact rational LLL/BKZ, Wiener CF, Hastad CRT, BSGS",
        },
        InProcessEngineStatus {
            name: "egg",
            tier: "tier1-in-process",
            status: "active",
            capabilities: "Equality saturation e-graph rewrite engine (proofoven-rewrite)",
        },
    ];

    let toolchains = vec![
        ("lean", &["--version"][..], "Live L3 ProofCertificateV1 kernel"),
        ("z3", &["--version"][..], "External SMT/QF_BV/QF_LIA solver"),
        ("tectonic", &["--version"][..], "Self-contained XeTeX PDF compiler"),
    ]
    .into_iter()
    .map(|(name, args, role)| {
        let version = probe_tool(name, args);
        ExternalToolStatus {
            name,
            available: version.is_some(),
            version,
            role,
        }
    })
    .collect::<Vec<_>>();

    let pack_specs: &[(&str, &[&str], &str)] = &[
        (
            "@pack/smt",
            &["z3", "cvc5", "bitwuzla"],
            "SMT solvers (Z3 / cvc5 / Bitwuzla)",
        ),
        (
            "@pack/verify-rust",
            &["aeneas", "charon", "verus", "kani"],
            "Rust formal verification bridge (Aeneas / Verus / Kani)",
        ),
        (
            "@pack/groebner",
            &["msolve", "sage"],
            "Gröbner basis & algebraic cryptanalysis (msolve / SageMath)",
        ),
        (
            "@pack/sieving",
            &["cado-nfs", "flint", "fplll"],
            "Lattice reduction & sieving (fplll / FLINT / CADO-NFS)",
        ),
        (
            "@pack/lean",
            &["lean", "lake", "elan"],
            "Lean 4 kernel & Lake toolchain",
        ),
    ];

    let tier2_packs: Vec<Tier2PackStatus> = pack_specs
        .iter()
        .map(|(name, bins, desc)| {
            let detected: Vec<String> = bins
                .iter()
                .filter(|b| which_exists(b))
                .map(|b| (*b).to_string())
                .collect();
            Tier2PackStatus {
                name,
                available: !detected.is_empty(),
                detected_binaries: detected,
                expected_binaries: bins.to_vec(),
                description: desc,
            }
        })
        .collect();

    let engine_registry = proofoven_engines::EngineRegistry::new();
    let registry_entries: Vec<serde_json::Value> = engine_registry
        .all()
        .iter()
        .map(|d| {
            let avail = engine_registry.probe_tool(d.id);
            serde_json::json!({
                "id": d.id,
                "version_pin": d.version_pin,
                "model": d.model,
                "fragment": d.fragment,
                "trust_level": d.trust_level,
                "license": d.license,
                "invocation_mode": d.invocation_mode,
                "role": d.role,
                "availability": avail,
            })
        })
        .collect();

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "action": "status",
            "in_process_engines": in_process,
            "external_toolchains": toolchains,
            "tier2_packs": tier2_packs,
            "engine_registry": registry_entries,
        }));
        return 0;
    }

    let mut t1_table = make_table(&["In-Process Engine", "Status", "Capabilities"], cfg);
    for e in &in_process {
        let st = if cfg.use_color {
            Cell::new("✓ active").fg(Color::Rgb {
                r: 52,
                g: 211,
                b: 153,
            })
        } else {
            Cell::new("active")
        };
        t1_table.add_row(vec![Cell::new(e.name), st, Cell::new(e.capabilities)]);
    }
    let mut s1 = vec![cfg.gold("In-Process Pure-Rust Engines (Tier 1)")];
    s1.extend(t1_table.to_string().lines().map(str::to_string));

    let mut ext_table = make_table(&["External Toolchain", "Status", "Version / Role"], cfg);
    for t in &toolchains {
        let st = if t.available {
            if cfg.use_color {
                Cell::new("✓ available").fg(Color::Rgb {
                    r: 52,
                    g: 211,
                    b: 153,
                })
            } else {
                Cell::new("available")
            }
        } else if cfg.use_color {
            Cell::new("missing").fg(Color::Rgb {
                r: 148,
                g: 163,
                b: 184,
            })
        } else {
            Cell::new("missing")
        };
        let detail = t
            .version
            .as_deref()
            .map(|v| format!("{v} ({})", t.role))
            .unwrap_or_else(|| format!("not on PATH ({})", t.role));
        ext_table.add_row(vec![Cell::new(t.name), st, Cell::new(detail)]);
    }
    let mut s2 = vec![cfg.gold("External Warm / CLI Toolchains")];
    s2.extend(ext_table.to_string().lines().map(str::to_string));

    let mut p_table = make_table(&["Tier 2 Pack", "Status", "Detected Binaries"], cfg);
    for p in &tier2_packs {
        let st = if p.available {
            if cfg.use_color {
                Cell::new("✓ available").fg(Color::Rgb {
                    r: 52,
                    g: 211,
                    b: 153,
                })
            } else {
                Cell::new("available")
            }
        } else if cfg.use_color {
            Cell::new("unavailable").fg(Color::Rgb {
                r: 148,
                g: 163,
                b: 184,
            })
        } else {
            Cell::new("unavailable")
        };
        let bins = if p.detected_binaries.is_empty() {
            format!("none (expects: {})", p.expected_binaries.join(", "))
        } else {
            p.detected_binaries.join(", ")
        };
        p_table.add_row(vec![Cell::new(p.name), st, Cell::new(bins)]);
    }
    let mut s3 = vec![cfg.gold("Tier 2 `@pack/*` Workers")];
    s3.extend(p_table.to_string().lines().map(str::to_string));

    let mut r_table = make_table(&["Engine ID", "Status", "Model / Trust / License"], cfg);
    for d in engine_registry.all() {
        let avail = engine_registry.probe_tool(d.id);
        let (status_str, status_color) = match &avail {
            proofoven_engines::EngineAvailability::Available {
                detected_version, ..
            } => (
                format!("available ({detected_version})"),
                Some(Color::Rgb {
                    r: 52,
                    g: 211,
                    b: 153,
                }),
            ),
            proofoven_engines::EngineAvailability::BuiltIn => (
                "built-in".to_string(),
                Some(Color::Rgb {
                    r: 52,
                    g: 211,
                    b: 153,
                }),
            ),
            proofoven_engines::EngineAvailability::VersionMismatch {
                detected_version,
                required_version,
                ..
            } => (
                format!("mismatch ({detected_version} vs {required_version})"),
                Some(Color::Rgb {
                    r: 251,
                    g: 191,
                    b: 36,
                }),
            ),
            proofoven_engines::EngineAvailability::Unavailable { .. } => (
                "unavailable".to_string(),
                Some(Color::Rgb {
                    r: 148,
                    g: 163,
                    b: 184,
                }),
            ),
        };
        let st = match (cfg.use_color, status_color) {
            (true, Some(c)) => Cell::new(status_str).fg(c),
            _ => Cell::new(status_str),
        };
        let meta = format!(
            "{:?} · {} · {} ({:?})",
            d.model,
            d.trust_level.label(),
            d.license,
            d.invocation_mode
        );
        r_table.add_row(vec![Cell::new(d.id), st, Cell::new(meta)]);
    }
    let mut s4 = vec![cfg.gold("Engine Registry (Unified)")];
    s4.extend(r_table.to_string().lines().map(str::to_string));

    print!(
        "{}",
        render_card(
            "ProofOven Workers Status",
            &cfg.emerald("WORKERS"),
            &[s1, s2, s3, s4],
            cfg,
            Some((125, 211, 252))
        )
    );
    0
}
