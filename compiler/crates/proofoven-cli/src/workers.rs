use crate::common::emit_io_error;
use crate::render::{make_table, render_card, RenderConfig};
use comfy_table::{Cell, Color};
use serde::Serialize;
use std::path::{Path, PathBuf};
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

fn is_executable_file(path: &Path) -> bool {
    let Ok(meta) = std::fs::metadata(path) else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        (meta.permissions().mode() & 0o111) != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}

fn push_pack_dirs(base: &Path, pack_short: Option<&str>, out: &mut Vec<PathBuf>) {
    let packs_root = base.join("packs");
    let shorts: Vec<&str> = match pack_short {
        Some(s) => vec![s],
        None => vec!["smt", "verify-rust", "groebner", "sieving", "lean"],
    };
    for short in shorts {
        let pd = packs_root.join(short);
        out.push(pd.join("bin"));
        out.push(pd);
    }
}

fn tool_candidate_paths(cmd: &str, pack_short: Option<&str>) -> Vec<PathBuf> {
    let mut dirs: Vec<PathBuf> = Vec::new();
    if let Ok(pantry_dir) = std::env::var("PROOFOVEN_PANTRY_DIR")
        && !pantry_dir.trim().is_empty()
    {
        push_pack_dirs(Path::new(pantry_dir.trim()), pack_short, &mut dirs);
    }
    if let Some(short) = pack_short {
        dirs.extend(crate::pantry::verified_local_pack_dirs(short));
    }
    if let Ok(home) = std::env::var("HOME") {
        let h = PathBuf::from(home);
        push_pack_dirs(&h.join(".proofoven/pantry"), pack_short, &mut dirs);
        dirs.push(h.join(".elan/bin"));
        dirs.push(h.join(".local/bin"));
        dirs.push(h.join(".cargo/bin"));
    }
    if let Ok(path_var) = std::env::var("PATH") {
        for dir in std::env::split_paths(&path_var) {
            dirs.push(dir);
        }
    }
    dirs.into_iter().map(|d| d.join(cmd)).collect()
}

fn probe_tool(cmd: &str, args: &[&str], pack_short: Option<&str>) -> Option<String> {
    for bin in tool_candidate_paths(cmd, pack_short) {
        if !is_executable_file(&bin) {
            continue;
        }
        if let Some(short) = pack_short
            && !crate::pantry::verify_local_pack_binary(&bin, short)
        {
            continue;
        }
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

fn which_exists(cmd: &str, pack_short: Option<&str>) -> bool {
    let direct = Path::new(cmd);
    if direct.is_absolute() {
        return is_executable_file(direct);
    }
    tool_candidate_paths(cmd, pack_short).iter().any(|cand| {
        is_executable_file(cand)
            && pack_short.is_none_or(|s| crate::pantry::verify_local_pack_binary(cand, s))
    })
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
        ("lean", &["--version"][..], Some("lean"), "Live L3 ProofCertificateV1/V2/V3 kernel"),
        ("z3", &["--version"][..], Some("smt"), "External SMT/QF_BV/QF_LIA solver"),
        ("tectonic", &["--version"][..], None, "Self-contained XeTeX PDF compiler"),
    ]
    .into_iter()
    .map(|(name, args, pack_short, role)| {
        let version = probe_tool(name, args, pack_short);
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
            let short = name.strip_prefix("@pack/");
            let detected: Vec<String> = bins
                .iter()
                .filter(|b| which_exists(b, short))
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
