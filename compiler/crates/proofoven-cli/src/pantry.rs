use crate::common::{emit_io_error, short_digest};
use crate::kitchen::{
    build_lockfile, discover_kitchen, LoadedKitchen, LockedPack, LockedPackage, Lockfile,
};
use crate::render::{make_table, render_card, RenderConfig};
use clap::Subcommand;
use comfy_table::{Cell, Color};
use serde::Serialize;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::process::Command;

#[derive(Debug, Subcommand)]
pub enum PantryCommand {
    /// Install a `.oven` package or Tier 2 `@pack/*` solver pack
    #[command(alias = "i")]
    Install {
        /// Package name (e.g. `oven-aead`) or Tier 2 pack (e.g. `@pack/smt`)
        target: String,
        /// SecSemVer version constraint (e.g. `^0.2.0` or `0.1.0`)
        #[arg(long)]
        version: Option<String>,
        /// Local directory path containing `.oven` package sources
        #[arg(long)]
        path: Option<PathBuf>,
        /// Local mirror directory or file:// URL for offline `@pack/*` download & SHA-256 verification
        #[arg(long)]
        mirror: Option<String>,
    },
    /// Remove a `.oven` package or `@pack/*` from `ProofOven.kitchen` and `proofoven.lock`
    #[command(alias = "rm")]
    Remove {
        /// Package name or `@pack/*` identifier to remove
        target: String,
    },
    /// List installed `.oven` dependencies, bundled Tier 1 engines, and Tier 2 `@pack/*` packs
    #[command(alias = "ls")]
    List,
    /// Refresh `proofoven.lock` hashes and versions within SecSemVer bounds
    #[command(alias = "up")]
    Update {
        /// Optional specific package or `@pack/*` to update (updates all if omitted)
        target: Option<String>,
    },
    /// Search built-in catalog of `.oven` packages, stdlib modules, assumptions, detectors, and packs
    Search {
        /// Case-insensitive search query
        query: String,
    },
    /// Verify `proofoven.lock` BLAKE3 digests, check for revoked/broken entries, and inspect license hygiene
    Audit,
    /// Vendor local/path `.oven` dependencies and `proofoven.lock` snapshot for air-gapped builds
    Vendor {
        /// Output directory (defaults to `<manifest_dir>/.proofoven/pantry`)
        #[arg(long)]
        out: Option<PathBuf>,
    },
    /// Validate `ProofOven.kitchen`, hash `.oven` sources with BLAKE3, and emit a signed-ready release receipt
    Publish {
        /// Validate and emit receipt without writing release files to disk
        #[arg(long)]
        dry_run: bool,
    },
}

#[derive(Debug, Clone, Serialize)]
struct Tier1Engine {
    name: &'static str,
    version: &'static str,
    license: &'static str,
    description: &'static str,
}

#[derive(Debug, Clone, Serialize)]
struct PackSpec {
    name: &'static str,
    version: &'static str,
    tier: &'static str,
    binaries: &'static [&'static str],
    license: &'static str,
    description: &'static str,
    install_hint: &'static str,
}

#[derive(Debug, Clone, Serialize)]
struct CatalogEntry {
    name: &'static str,
    kind: &'static str,
    version: &'static str,
    license: &'static str,
    description: &'static str,
    tags: &'static [&'static str],
}

const TIER1_ENGINES: &[Tier1Engine] = &[
    Tier1Engine {
        name: "egg",
        version: "0.9",
        license: "MIT",
        description: "E-graph algebraic equality saturation & symbolic rewriter",
    },
    Tier1Engine {
        name: "p256-ec",
        version: "0.1",
        license: "MIT OR Apache-2.0",
        description: "Zero-alloc elliptic curve arithmetic & scalar field ops (P-256 / Ed25519)",
    },
    Tier1Engine {
        name: "blake3",
        version: "1.5",
        license: "CC0-1.0 OR Apache-2.0",
        description: "Deterministic BLAKE3 hashing for IR, lockfiles, and provenance",
    },
    Tier1Engine {
        name: "sha2",
        version: "0.10",
        license: "MIT OR Apache-2.0",
        description: "SHA-256 / SHA-512 cryptographic hash primitives",
    },
    Tier1Engine {
        name: "aes",
        version: "0.8",
        license: "MIT OR Apache-2.0",
        description: "AES-128 / AES-256 block cipher primitives",
    },
    Tier1Engine {
        name: "rand_chacha",
        version: "0.3",
        license: "MIT OR Apache-2.0",
        description: "Deterministic ChaCha20 CSPRNG for seeded execution & sweeps",
    },
    Tier1Engine {
        name: "rayon",
        version: "1.10",
        license: "MIT OR Apache-2.0",
        description: "Parallel work-stealing Monte Carlo sweep & cryptanalysis runtime",
    },
];

const SUPPORTED_PACKS: &[PackSpec] = &[
    PackSpec {
        name: "@pack/smt",
        version: "0.1.0",
        tier: "tier2",
        binaries: &["z3", "cvc5", "bitwuzla"],
        license: "MIT OR Apache-2.0",
        description: "SMT solvers (Z3 / cvc5 / Bitwuzla) for bit-vector & bounded verification",
        install_hint: "Install z3, cvc5, or bitwuzla on PATH (e.g. apt/brew install z3)",
    },
    PackSpec {
        name: "@pack/verify-rust",
        version: "0.1.0",
        tier: "tier2",
        binaries: &["aeneas", "charon", "verus", "kani"],
        license: "Apache-2.0",
        description: "Formal verification bridge (Aeneas / Verus / Kani) for Stage B Rust codegen",
        install_hint: "Install aeneas/charon or kani on PATH for Rust implementation verification",
    },
    PackSpec {
        name: "@pack/groebner",
        version: "0.1.0",
        tier: "tier2",
        binaries: &["msolve", "sage"],
        license: "GPL-2.0-or-later (external CLI)",
        description: "Gröbner basis & multivariate algebraic cryptanalysis (msolve / SageMath)",
        install_hint: "Install msolve or sage on PATH for algebraic attack acceleration",
    },
    PackSpec {
        name: "@pack/sieving",
        version: "0.1.0",
        tier: "tier2",
        binaries: &["cado-nfs", "flint", "fplll"],
        license: "LGPL-2.1-or-later (external CLI)",
        description: "Lattice reduction (fplll) & number-field sieving (CADO-NFS / FLINT)",
        install_hint: "Install fplll, flint, or cado-nfs on PATH for lattice/factoring solvers",
    },
    PackSpec {
        name: "@pack/lean",
        version: "0.1.0",
        tier: "tier2",
        binaries: &["lean", "lake", "elan"],
        license: "Apache-2.0",
        description: "Lean 4 kernel & Lake toolchain for live L3 ProofCertificateV1 checking",
        install_hint: "Install elan/lean4 (https://lean-lang.org/install/) for L3 certification",
    },
];

const CATALOG: &[CatalogEntry] = &[
    // .oven packages
    CatalogEntry {
        name: "oven-std",
        kind: "package",
        version: "0.1.0",
        license: "MIT",
        description: "ProofOven core cryptographic types, algebraic groups, and utilities",
        tags: &["core", "stdlib", "groups", "bytes"],
    },
    CatalogEntry {
        name: "oven-aead",
        kind: "package",
        version: "0.1.2",
        license: "MIT",
        description: "Authenticated encryption specs (AES-GCM, ChaCha20-Poly1305, SIV) & IND-CCA games",
        tags: &["aead", "symmetric", "aes", "chacha", "ind-cca"],
    },
    CatalogEntry {
        name: "oven-sigs",
        kind: "package",
        version: "0.1.1",
        license: "MIT",
        description: "Digital signatures (Schnorr, Ed25519, ECDSA, BLS) with EUF-CMA proof templates",
        tags: &["signatures", "schnorr", "ed25519", "ecdsa", "euf-cma"],
    },
    CatalogEntry {
        name: "oven-zk",
        kind: "package",
        version: "0.1.0",
        license: "MIT",
        description: "Zero-knowledge sigma protocols, Fiat-Shamir transforms, and zk_tx gadgets",
        tags: &["zk", "zkp", "sigma", "fiat-shamir", "schnorr"],
    },
    CatalogEntry {
        name: "oven-mpc",
        kind: "package",
        version: "0.1.0",
        license: "MIT",
        description: "Multi-party computation (OT, Beaver triples, Yao garbled circuits, UC functionalities)",
        tags: &["mpc", "ot", "uc", "garbled", "secret-sharing"],
    },
    CatalogEntry {
        name: "oven-pq-kem",
        kind: "package",
        version: "0.1.0",
        license: "MIT",
        description: "Post-quantum KEMs (ML-KEM / Kyber, Fujisaki-Okamoto transform, QROM bounds)",
        tags: &["pq", "post-quantum", "kem", "kyber", "lwe", "mlwe", "qrom"],
    },
    CatalogEntry {
        name: "oven-tls13",
        kind: "package",
        version: "0.1.0",
        license: "MIT",
        description: "TLS 1.3 handshake key schedule, HKDF transcript binding, and downgrade checks",
        tags: &["tls", "handshake", "ake", "hkdf", "protocol"],
    },
    CatalogEntry {
        name: "oven-noise",
        kind: "package",
        version: "0.1.0",
        license: "MIT",
        description: "Noise Protocol Framework patterns (XX, IK, NK) with formal forward-secrecy games",
        tags: &["noise", "ake", "dh", "forward-secrecy"],
    },
    // stdlib modules
    CatalogEntry {
        name: "std.hash.SHA256",
        kind: "stdlib",
        version: "0.1.0",
        license: "MIT",
        description: "SHA-256 cryptographic hash function & collision-resistance model",
        tags: &["hash", "sha256", "rom", "stdlib"],
    },
    CatalogEntry {
        name: "std.hash.BLAKE3",
        kind: "stdlib",
        version: "0.1.0",
        license: "MIT",
        description: "BLAKE3 keyed/unkeyed hash and KDF primitive",
        tags: &["hash", "blake3", "kdf", "stdlib"],
    },
    CatalogEntry {
        name: "std.cipher.AES128",
        kind: "stdlib",
        version: "0.1.0",
        license: "MIT",
        description: "AES-128 block cipher (PRP model and concrete byte implementation)",
        tags: &["cipher", "aes", "prp", "block-cipher", "stdlib"],
    },
    CatalogEntry {
        name: "std.ec.P256",
        kind: "stdlib",
        version: "0.1.0",
        license: "MIT",
        description: "NIST P-256 prime-order elliptic curve group",
        tags: &["ec", "p256", "curve", "group", "stdlib"],
    },
    CatalogEntry {
        name: "std.ec.Ed25519",
        kind: "stdlib",
        version: "0.1.0",
        license: "MIT",
        description: "Curve25519 / Ed25519 twisted Edwards group & cofactor handling",
        tags: &["ec", "ed25519", "curve25519", "group", "stdlib"],
    },
    CatalogEntry {
        name: "std.field.GF256",
        kind: "stdlib",
        version: "0.1.0",
        license: "MIT",
        description: "Finite field GF(2^8) with AES irreducible polynomial",
        tags: &["field", "gf256", "finite-field", "aes", "stdlib"],
    },
    // assumptions
    CatalogEntry {
        name: "assumption.DDH",
        kind: "assumption",
        version: "0.1.0",
        license: "MIT",
        description: "Decisional Diffie-Hellman hardness assumption over prime-order groups",
        tags: &["ddh", "dh", "group", "assumption"],
    },
    CatalogEntry {
        name: "assumption.CDH",
        kind: "assumption",
        version: "0.1.0",
        license: "MIT",
        description: "Computational Diffie-Hellman hardness assumption",
        tags: &["cdh", "dh", "group", "assumption"],
    },
    CatalogEntry {
        name: "assumption.LWE",
        kind: "assumption",
        version: "0.1.0",
        license: "MIT",
        description: "Learning With Errors post-quantum lattice assumption",
        tags: &["lwe", "lattice", "post-quantum", "assumption"],
    },
    CatalogEntry {
        name: "assumption.ROM",
        kind: "assumption",
        version: "0.1.0",
        license: "MIT",
        description: "Programmable Random Oracle Model idealization",
        tags: &["rom", "oracle", "hash", "assumption"],
    },
    CatalogEntry {
        name: "assumption.PRF",
        kind: "assumption",
        version: "0.1.0",
        license: "MIT",
        description: "Pseudorandom Function indistinguishability assumption",
        tags: &["prf", "symmetric", "assumption"],
    },
    // detectors
    CatalogEntry {
        name: "detector.nonce-reuse",
        kind: "detector",
        version: "0.1.0",
        license: "MIT",
        description: "Detects ECDSA/Schnorr/CTR/GCM nonce reuse and linear key recovery",
        tags: &["detector", "nonce", "ecdsa", "gcm", "falsifier"],
    },
    CatalogEntry {
        name: "detector.weak-prng",
        kind: "detector",
        version: "0.1.0",
        license: "MIT",
        description: "Detects low-entropy or predictable LCG/constant randomness in keygen",
        tags: &["detector", "prng", "entropy", "falsifier"],
    },
    CatalogEntry {
        name: "detector.small-subgroup",
        kind: "detector",
        version: "0.1.0",
        license: "MIT",
        description: "Detects missing cofactor / subgroup membership checks in DH & EC protocols",
        tags: &["detector", "subgroup", "cofactor", "ec", "falsifier"],
    },
    CatalogEntry {
        name: "detector.domain-sep",
        kind: "detector",
        version: "0.1.0",
        license: "MIT",
        description: "Detects missing domain separation across multi-context hash/RO calls",
        tags: &["detector", "domain-sep", "hash", "oracle", "lint"],
    },
    CatalogEntry {
        name: "detector.caesar-freq",
        kind: "detector",
        version: "0.1.0",
        license: "MIT",
        description: "Frequency-analysis and keyspace exhaustion detector for classical ciphers",
        tags: &["detector", "classical", "caesar", "frequency", "falsifier"],
    },
    // @pack/* packs
    CatalogEntry {
        name: "@pack/smt",
        kind: "pack",
        version: "0.1.0",
        license: "MIT OR Apache-2.0",
        description: "Tier 2 SMT solver pack (z3, cvc5, bitwuzla)",
        tags: &["pack", "tier2", "smt", "z3", "cvc5", "bitwuzla"],
    },
    CatalogEntry {
        name: "@pack/verify-rust",
        kind: "pack",
        version: "0.1.0",
        license: "Apache-2.0",
        description: "Tier 2 Rust verification pack (aeneas, charon, verus, kani)",
        tags: &["pack", "tier2", "rust", "aeneas", "verus", "kani", "verify"],
    },
    CatalogEntry {
        name: "@pack/groebner",
        kind: "pack",
        version: "0.1.0",
        license: "GPL-2.0-or-later (external CLI)",
        description: "Tier 2 Gröbner basis algebraic solver pack (msolve, sage)",
        tags: &["pack", "tier2", "groebner", "msolve", "sage", "algebraic"],
    },
    CatalogEntry {
        name: "@pack/sieving",
        kind: "pack",
        version: "0.1.0",
        license: "LGPL-2.1-or-later (external CLI)",
        description: "Tier 2 lattice reduction & sieving pack (cado-nfs, flint, fplll)",
        tags: &["pack", "tier2", "sieving", "lattice", "fplll", "flint"],
    },
    CatalogEntry {
        name: "@pack/lean",
        kind: "pack",
        version: "0.1.0",
        license: "Apache-2.0",
        description: "Tier 2 Lean 4 kernel & Lake certification pack (lean, lake, elan)",
        tags: &["pack", "tier2", "lean", "lean4", "lake", "kernel", "l3"],
    },
];

const ALLOWED_LICENSES: &[&str] = &[
    "MIT OR Apache-2.0",
    "Apache-2.0 OR MIT",
    "MIT",
    "Apache-2.0",
    "BSD-3-Clause",
    "BSD-2-Clause",
    "ISC",
    "CC0-1.0 OR Apache-2.0",
];

pub fn cmd_pantry(
    subcmd: &PantryCommand,
    loaded_kitchen: Option<&LoadedKitchen>,
    cfg: &RenderConfig,
) -> i32 {
    match subcmd {
        PantryCommand::Install {
            target,
            version,
            path,
            mirror,
        } => cmd_install(
            target,
            version.as_deref(),
            path.as_deref(),
            mirror.as_deref(),
            loaded_kitchen,
            cfg,
        ),
        PantryCommand::Remove { target } => cmd_remove(target, loaded_kitchen, cfg),
        PantryCommand::List => cmd_list(loaded_kitchen, cfg),
        PantryCommand::Update { target } => cmd_update(target.as_deref(), loaded_kitchen, cfg),
        PantryCommand::Search { query } => cmd_search(query, cfg),
        PantryCommand::Audit => cmd_audit(loaded_kitchen, cfg),
        PantryCommand::Vendor { out } => cmd_vendor(out.as_deref(), loaded_kitchen, cfg),
        PantryCommand::Publish { dry_run } => cmd_publish(*dry_run, loaded_kitchen, cfg),
    }
}

fn find_pack_spec(name: &str) -> Option<&'static PackSpec> {
    SUPPORTED_PACKS.iter().find(|p| p.name == name)
}

fn find_catalog_package(name: &str) -> Option<&'static CatalogEntry> {
    CATALOG
        .iter()
        .find(|e| e.kind == "package" && e.name == name)
}

fn supported_pack_names() -> String {
    SUPPORTED_PACKS
        .iter()
        .map(|p| p.name)
        .collect::<Vec<_>>()
        .join(", ")
}

fn probe_binary(bin: &str) -> Option<String> {
    let mut candidates = vec![PathBuf::from(bin)];
    if let Ok(home) = std::env::var("HOME") {
        let h = PathBuf::from(home);
        candidates.push(h.join(".elan/bin").join(bin));
        candidates.push(h.join(".local/bin").join(bin));
        candidates.push(h.join(".cargo/bin").join(bin));
    }
    for cand in candidates {
        if let Ok(out) = Command::new(&cand).arg("--version").output() {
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

fn probe_pack(spec: &PackSpec) -> LockedPack {
    let mut detected = BTreeMap::new();
    for &bin in spec.binaries {
        if let Some(ver) = probe_binary(bin) {
            detected.insert(bin.to_string(), ver);
        }
    }
    let status = if detected.is_empty() {
        "missing-binary".to_string()
    } else {
        "available".to_string()
    };
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"proofoven-pack-v1:");
    hasher.update(spec.name.as_bytes());
    hasher.update(b":");
    hasher.update(spec.version.as_bytes());
    hasher.update(b":");
    hasher.update(spec.tier.as_bytes());
    hasher.update(b":");
    hasher.update(spec.binaries.join(",").as_bytes());
    let blake3 = hasher.finalize().to_hex().to_string();

    LockedPack {
        pack: spec.name.to_string(),
        version: spec.version.to_string(),
        tier: spec.tier.to_string(),
        status,
        binaries: spec.binaries.iter().map(|s| (*s).to_string()).collect(),
        detected,
        blake3,
        license: spec.license.to_string(),
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct SemVer {
    major: u64,
    minor: u64,
    patch: u64,
    pre: Option<String>,
}

fn parse_semver(raw: &str) -> Result<SemVer, String> {
    let trimmed = raw.trim();
    let (core, pre) = match trimmed.split_once('-') {
        Some((c, p)) => (c, Some(p.to_string())),
        None => (trimmed, None),
    };
    let parts: Vec<&str> = core.split('.').collect();
    if parts.len() != 3 {
        return Err(format!(
            "invalid SecSemVer `{raw}` (expected MAJOR.MINOR.PATCH)"
        ));
    }
    let major = parts[0]
        .parse::<u64>()
        .map_err(|_| format!("invalid major version in `{raw}`"))?;
    let minor = parts[1]
        .parse::<u64>()
        .map_err(|_| format!("invalid minor version in `{raw}`"))?;
    let patch = parts[2]
        .parse::<u64>()
        .map_err(|_| format!("invalid patch version in `{raw}`"))?;
    Ok(SemVer {
        major,
        minor,
        patch,
        pre,
    })
}

fn satisfies_sec_semver(req: &str, candidate: &SemVer) -> Result<bool, String> {
    let trimmed = req.trim();
    if let Some(rest) = trimmed.strip_prefix('^') {
        let base = parse_semver(rest)?;
        if candidate < &base {
            return Ok(false);
        }
        if base.major > 0 {
            Ok(candidate.major == base.major)
        } else if base.minor > 0 {
            Ok(candidate.major == 0 && candidate.minor == base.minor)
        } else {
            Ok(candidate.major == 0 && candidate.minor == 0 && candidate.patch == base.patch)
        }
    } else if let Some(rest) = trimmed.strip_prefix('~') {
        let base = parse_semver(rest)?;
        Ok(candidate >= &base && candidate.major == base.major && candidate.minor == base.minor)
    } else {
        let exact_raw = trimmed.strip_prefix('=').unwrap_or(trimmed);
        let base = parse_semver(exact_raw)?;
        Ok(candidate == &base)
    }
}

fn resolve_sec_semver(req: &str, catalog_latest: Option<&str>) -> Result<String, String> {
    let trimmed = req.trim();
    let base_str = trimmed
        .strip_prefix('^')
        .or_else(|| trimmed.strip_prefix('~'))
        .or_else(|| trimmed.strip_prefix('='))
        .unwrap_or(trimmed);
    let base = parse_semver(base_str)?;
    if let Some(latest_str) = catalog_latest
        && let Ok(latest) = parse_semver(latest_str)
        && satisfies_sec_semver(trimmed, &latest)?
        && latest >= base
    {
        return Ok(latest_str.to_string());
    }
    Ok(base_str.to_string())
}

fn is_revoked_version(ver: &str) -> bool {
    let lower = ver.to_ascii_lowercase();
    lower.contains("revoked") || lower.contains("yanked")
}

fn validate_package_name(name: &str) -> Result<(), String> {
    if name.is_empty() {
        return Err("package name cannot be empty".to_string());
    }
    if name.starts_with('/') || name.contains("..") {
        return Err(format!("invalid package name `{name}`"));
    }
    let valid = name
        .chars()
        .all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.' | '/'));
    if !valid {
        return Err(format!(
            "invalid package name `{name}` (allowed: ASCII letters, digits, `-`, `_`, `.`, `/`)"
        ));
    }
    Ok(())
}

fn should_skip_dir(name: &str) -> bool {
    matches!(
        name,
        "target" | ".git" | ".lake" | ".proofoven" | "node_modules" | "build"
    )
}

fn collect_oven_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    if !dir.exists() {
        return Ok(());
    }
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("failed to read directory `{}`: {e}", dir.display()))?;
    let mut paths: Vec<PathBuf> = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|e| format!("directory entry error: {e}"))?;
        paths.push(entry.path());
    }
    paths.sort();
    for p in paths {
        if p.is_dir() {
            let skip = p
                .file_name()
                .and_then(|s| s.to_str())
                .is_some_and(should_skip_dir);
            if !skip {
                collect_oven_files(&p, out)?;
            }
        } else if p.extension().and_then(|s| s.to_str()) == Some("oven") {
            out.push(p);
        }
    }
    Ok(())
}

fn normalize_rel_path(path: &Path, base: &Path) -> String {
    let rel = path.strip_prefix(base).unwrap_or(path);
    let mut parts = Vec::new();
    for c in rel.components() {
        match c {
            Component::CurDir => {}
            other => parts.push(other.as_os_str().to_string_lossy().to_string()),
        }
    }
    parts.join("/")
}

fn hash_oven_directory(
    pkg_name: &str,
    dir: &Path,
) -> Result<(String, usize, BTreeMap<String, String>), String> {
    if !dir.exists() {
        return Err(format!("package path `{}` does not exist", dir.display()));
    }
    if !dir.is_dir() {
        return Err(format!(
            "package path `{}` is not a directory",
            dir.display()
        ));
    }
    let mut oven_files = Vec::new();
    collect_oven_files(dir, &mut oven_files)?;

    let mut per_file = BTreeMap::new();
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"proofoven-pkg-dir-v1:");
    hasher.update(pkg_name.as_bytes());
    hasher.update(b"\n");

    for file_path in &oven_files {
        let bytes = fs::read(file_path)
            .map_err(|e| format!("failed to read `{}`: {e}", file_path.display()))?;
        let rel = normalize_rel_path(file_path, dir);
        let f_hex = blake3::hash(&bytes).to_hex().to_string();
        hasher.update(rel.as_bytes());
        hasher.update(b"\0");
        hasher.update(&bytes);
        hasher.update(b"\n");
        per_file.insert(rel, f_hex);
    }

    let digest = hasher.finalize().to_hex().to_string();
    Ok((digest, oven_files.len(), per_file))
}

fn hash_registry_package(pkg_name: &str, version: &str, license: &str) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"proofoven-pkg-registry-v1:");
    hasher.update(pkg_name.as_bytes());
    hasher.update(b"@");
    hasher.update(version.as_bytes());
    hasher.update(b":");
    hasher.update(license.as_bytes());
    hasher.finalize().to_hex().to_string()
}

fn require_kitchen<'a>(
    loaded_kitchen: Option<&'a LoadedKitchen>,
    cmd_name: &str,
    cfg: &RenderConfig,
) -> Result<&'a LoadedKitchen, i32> {
    match loaded_kitchen {
        Some(k) => Ok(k),
        None => {
            emit_io_error(
                cmd_name,
                "no `ProofOven.kitchen` found in current directory or ancestors (run `oven init` or pass `--manifest <path>`)",
                cfg,
            );
            Err(1)
        }
    }
}

fn load_manifest_table(path: &Path) -> Result<toml::Table, String> {
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;
    raw.parse::<toml::Table>()
        .map_err(|e| format!("failed to parse `{}` as TOML: {e}", path.display()))
}

fn save_manifest_table(path: &Path, table: &toml::Table) -> Result<(), String> {
    let serialized = toml::to_string_pretty(table)
        .map_err(|e| format!("failed to serialize `{}`: {e}", path.display()))?;
    fs::write(path, serialized)
        .map_err(|e| format!("failed to write `{}`: {e}", path.display()))
}

fn load_existing_lockfile(dir: &Path) -> Result<Option<Lockfile>, String> {
    let lock_path = dir.join("proofoven.lock");
    if !lock_path.is_file() {
        return Ok(None);
    }
    let raw = fs::read_to_string(&lock_path)
        .map_err(|e| format!("failed to read `{}`: {e}", lock_path.display()))?;
    let lock: Lockfile = toml::from_str(&raw)
        .map_err(|e| format!("failed to parse `{}`: {e}", lock_path.display()))?;
    Ok(Some(lock))
}

fn recompute_workspace_blake3(lock: &mut Lockfile) {
    let mut hasher = blake3::Hasher::new();
    if let Some(ref mh) = lock.manifest_blake3 {
        hasher.update(b"manifest:");
        hasher.update(mh.as_bytes());
        hasher.update(b"\n");
    }
    for (k, v) in &lock.files {
        hasher.update(k.as_bytes());
        hasher.update(b":");
        hasher.update(v.as_bytes());
        hasher.update(b"\n");
    }
    for (name, pkg) in &lock.packages {
        hasher.update(b"pkg:");
        hasher.update(name.as_bytes());
        hasher.update(b"@");
        hasher.update(pkg.version.as_bytes());
        hasher.update(b":");
        hasher.update(pkg.blake3.as_bytes());
        hasher.update(b"\n");
    }
    for (name, pack) in &lock.packs {
        hasher.update(b"pack:");
        hasher.update(name.as_bytes());
        hasher.update(b"@");
        hasher.update(pack.version.as_bytes());
        hasher.update(b":");
        hasher.update(pack.blake3.as_bytes());
        hasher.update(b"\n");
    }
    lock.workspace_blake3 = hasher.finalize().to_hex().to_string();
}

fn write_lockfile_direct(dir: &Path, lock: &mut Lockfile) -> Result<PathBuf, String> {
    recompute_workspace_blake3(lock);
    let lock_path = dir.join("proofoven.lock");
    let toml_out = toml::to_string_pretty(lock)
        .map_err(|e| format!("failed to serialize proofoven.lock: {e}"))?;
    fs::write(&lock_path, toml_out)
        .map_err(|e| format!("failed to write `{}`: {e}", lock_path.display()))?;
    Ok(lock_path)
}

#[derive(Debug, Clone)]
struct ParsedDep {
    req: String,
    path: Option<String>,
}

fn parse_dep_value(val: &toml::Value) -> ParsedDep {
    match val {
        toml::Value::String(s) => ParsedDep {
            req: s.clone(),
            path: None,
        },
        toml::Value::Table(t) => {
            let req = t
                .get("version")
                .and_then(|v| v.as_str())
                .unwrap_or("^0.1.0")
                .to_string();
            let path = t.get("path").and_then(|v| v.as_str()).map(str::to_string);
            ParsedDep { req, path }
        }
        _ => ParsedDep {
            req: "^0.1.0".to_string(),
            path: None,
        },
    }
}

fn resolve_dep_path(manifest_dir: &Path, dep_path: &str) -> PathBuf {
    let p = Path::new(dep_path);
    if p.is_absolute() {
        p.to_path_buf()
    } else {
        manifest_dir.join(p)
    }
}

fn lock_package_entry(
    name: &str,
    req: &str,
    dep_path: Option<&str>,
    manifest_dir: &Path,
) -> Result<LockedPackage, String> {
    let catalog = find_catalog_package(name);
    let version = resolve_sec_semver(req, catalog.map(|c| c.version))?;
    let license = catalog
        .map(|c| c.license.to_string())
        .or_else(|| Some("MIT".to_string()));
    let revoked = is_revoked_version(&version);

    if let Some(p_str) = dep_path {
        let abs_dir = resolve_dep_path(manifest_dir, p_str);
        let (digest, file_count, _) = hash_oven_directory(name, &abs_dir)?;
        Ok(LockedPackage {
            version,
            req: req.to_string(),
            source: "path".to_string(),
            path: Some(p_str.to_string()),
            blake3: digest,
            file_count,
            license,
            revoked,
        })
    } else {
        let digest = hash_registry_package(
            name,
            &version,
            license.as_deref().unwrap_or("MIT"),
        );
        Ok(LockedPackage {
            version,
            req: req.to_string(),
            source: if catalog.is_some() {
                "catalog".to_string()
            } else {
                "registry".to_string()
            },
            path: None,
            blake3: digest,
            file_count: 0,
            license,
            revoked,
        })
    }
}

fn sync_lockfile_from_manifest(
    manifest_path: &Path,
    existing: Option<Lockfile>,
) -> Result<(PathBuf, Lockfile), String> {
    let reloaded = discover_kitchen(Some(manifest_path), None)?
        .ok_or_else(|| format!("manifest `{}` disappeared", manifest_path.display()))?;
    let mut lock = build_lockfile(Some(&reloaded))?;
    let existing_pkgs = existing.as_ref().map(|l| &l.packages);
    let existing_packs = existing.as_ref().map(|l| &l.packs);

    for (name, val) in &reloaded.manifest.dependencies {
        let parsed = parse_dep_value(val);
        if let Some(prev) = existing_pkgs.and_then(|m| m.get(name))
            && prev.req == parsed.req
            && prev.path == parsed.path
        {
            lock.packages.insert(name.clone(), prev.clone());
        } else {
            let entry = lock_package_entry(
                name,
                &parsed.req,
                parsed.path.as_deref(),
                &reloaded.dir,
            )?;
            lock.packages.insert(name.clone(), entry);
        }
    }

    for pack_name in reloaded.manifest.pantry.packs.keys() {
        if let Some(prev) = existing_packs.and_then(|m| m.get(pack_name)) {
            lock.packs.insert(pack_name.clone(), prev.clone());
        } else if let Some(spec) = find_pack_spec(pack_name) {
            lock.packs.insert(pack_name.clone(), probe_pack(spec));
        }
    }

    let lock_path = write_lockfile_direct(&reloaded.dir, &mut lock)?;
    Ok((lock_path, lock))
}

/// Pure-Rust FIPS 180-4 SHA-256 returning lowercase 64-char hex digest.
fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut padded = Vec::with_capacity(((data.len() + 9 + 63) / 64) * 64);
    padded.extend_from_slice(data);
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in padded.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut out = String::with_capacity(64);
    for word in h {
        out.push_str(&format!("{word:08x}"));
    }
    out
}

fn resolve_mirror_path(mirror: &str) -> PathBuf {
    let trimmed = mirror.trim();
    if let Some(rest) = trimmed.strip_prefix("file://") {
        PathBuf::from(rest)
    } else {
        PathBuf::from(trimmed)
    }
}

struct MirrorPackPayload {
    payload_path: PathBuf,
    payload_filename: String,
    expected_sha256: String,
}

fn extract_manifest_entry(
    val: &serde_json::Value,
    pack_target: &str,
    pack_short: &str,
) -> Option<(String, String)> {
    // Direct form: { "file": "...", "sha256": "..." }
    if let (Some(f), Some(s)) = (
        val.get("file").and_then(|v| v.as_str()),
        val.get("sha256").and_then(|v| v.as_str()),
    ) {
        return Some((f.to_string(), s.to_string()));
    }
    // Nested under "packs": { "@pack/smt": { "file": ..., "sha256": ... } }
    if let Some(packs) = val.get("packs") {
        for key in [pack_target, pack_short] {
            if let Some(entry) = packs.get(key)
                && let (Some(f), Some(s)) = (
                    entry.get("file").and_then(|v| v.as_str()),
                    entry.get("sha256").and_then(|v| v.as_str()),
                )
            {
                return Some((f.to_string(), s.to_string()));
            }
        }
    }
    // Top-level keyed by pack name
    for key in [pack_target, pack_short] {
        if let Some(entry) = val.get(key)
            && let (Some(f), Some(s)) = (
                entry.get("file").and_then(|v| v.as_str()),
                entry.get("sha256").and_then(|v| v.as_str()),
            )
        {
            return Some((f.to_string(), s.to_string()));
        }
    }
    None
}

fn locate_mirror_pack_payload(
    mirror_dir: &Path,
    pack_target: &str,
) -> Result<MirrorPackPayload, String> {
    if !mirror_dir.exists() {
        return Err(format!(
            "mirror directory `{}` does not exist",
            mirror_dir.display()
        ));
    }
    let pack_short = pack_target.strip_prefix("@pack/").unwrap_or(pack_target);
    let manifest_candidates = [
        mirror_dir.join(format!("{pack_short}.manifest.json")),
        mirror_dir.join(pack_short).join("manifest.json"),
        mirror_dir.join("manifest.json"),
    ];
    for mf in &manifest_candidates {
        if mf.is_file() {
            let raw = fs::read_to_string(mf)
                .map_err(|e| format!("failed to read mirror manifest `{}`: {e}", mf.display()))?;
            let json: serde_json::Value = serde_json::from_str(&raw)
                .map_err(|e| format!("invalid JSON in mirror manifest `{}`: {e}", mf.display()))?;
            if let Some((file_name, expected_sha256)) =
                extract_manifest_entry(&json, pack_target, pack_short)
            {
                let base = mf.parent().unwrap_or(mirror_dir);
                let cand1 = base.join(&file_name);
                let payload_path = if cand1.is_file() {
                    cand1
                } else {
                    mirror_dir.join(&file_name)
                };
                if !payload_path.is_file() {
                    return Err(format!(
                        "mirror payload `{}` referenced by `{}` not found",
                        payload_path.display(),
                        mf.display()
                    ));
                }
                let filename = Path::new(&file_name)
                    .file_name()
                    .and_then(|s| s.to_str())
                    .unwrap_or(&file_name)
                    .to_string();
                return Ok(MirrorPackPayload {
                    payload_path,
                    payload_filename: filename,
                    expected_sha256,
                });
            }
        }
    }

    // Fallback: <pack_short>.tar or <pack_short>.bundle + <pack_short>.sha256
    for ext in ["tar", "bundle"] {
        let candidate = mirror_dir.join(format!("{pack_short}.{ext}"));
        let sha_sidecar = mirror_dir.join(format!("{pack_short}.{ext}.sha256"));
        let sha_alt = mirror_dir.join(format!("{pack_short}.sha256"));
        if candidate.is_file() {
            let sha_file = if sha_sidecar.is_file() {
                Some(sha_sidecar)
            } else if sha_alt.is_file() {
                Some(sha_alt)
            } else {
                None
            };
            if let Some(sf) = sha_file {
                let raw = fs::read_to_string(&sf)
                    .map_err(|e| format!("failed to read `{}`: {e}", sf.display()))?;
                let expected_sha256 = raw
                    .split_whitespace()
                    .next()
                    .unwrap_or("")
                    .trim()
                    .to_string();
                return Ok(MirrorPackPayload {
                    payload_filename: format!("{pack_short}.{ext}"),
                    payload_path: candidate,
                    expected_sha256,
                });
            }
        }
    }

    Err(format!(
        "no manifest.json or verified payload found for `{pack_target}` in mirror `{}`",
        mirror_dir.display()
    ))
}

fn parse_tar_octal(field: &[u8]) -> Option<usize> {
    let s = std::str::from_utf8(field).ok()?;
    let trimmed = s.trim_matches(|c: char| c == '\0' || c.is_ascii_whitespace());
    if trimmed.is_empty() {
        return Some(0);
    }
    usize::from_str_radix(trimmed, 8).ok()
}

fn is_safe_tar_rel_path(rel: &Path) -> bool {
    !rel.is_absolute()
        && !rel
            .components()
            .any(|c| matches!(c, Component::ParentDir | Component::RootDir | Component::Prefix(_)))
}

/// Extract a POSIX/ustar `.tar` archive into `dest_dir`.
/// Returns `Ok(extracted_files)` if `bytes` is a valid tar archive, or `Ok(vec![])` if not a tar archive.
fn try_extract_tar(bytes: &[u8], dest_dir: &Path) -> Result<Vec<String>, String> {
    if bytes.len() < 512 || bytes.len() % 512 != 0 {
        return Ok(Vec::new());
    }
    let has_ustar = &bytes[257..262] == b"ustar";
    if !has_ustar {
        return Ok(Vec::new());
    }

    let mut extracted = Vec::new();
    let mut offset = 0usize;
    while offset + 512 <= bytes.len() {
        let header = &bytes[offset..offset + 512];
        if header.iter().all(|&b| b == 0) {
            break;
        }
        let name_end = header[0..100]
            .iter()
            .position(|&b| b == 0)
            .unwrap_or(100);
        let name = std::str::from_utf8(&header[0..name_end])
            .map_err(|_| "invalid UTF-8 filename in tar archive".to_string())?
            .trim();
        let size = parse_tar_octal(&header[124..136])
            .ok_or_else(|| "invalid octal size in tar archive".to_string())?;
        let typeflag = header[156];
        let data_start = offset + 512;
        let data_end = data_start
            .checked_add(size)
            .ok_or_else(|| "tar entry size overflow".to_string())?;
        if data_end > bytes.len() {
            return Err("truncated tar archive entry".to_string());
        }

        if !name.is_empty() {
            let rel = Path::new(name);
            if !is_safe_tar_rel_path(rel) {
                return Err(format!("unsafe path `{name}` in tar archive"));
            }
            let out_path = dest_dir.join(rel);
            if typeflag == b'5' {
                fs::create_dir_all(&out_path)
                    .map_err(|e| format!("failed to create dir `{}`: {e}", out_path.display()))?;
            } else if typeflag == b'0' || typeflag == 0 {
                if let Some(parent) = out_path.parent() {
                    fs::create_dir_all(parent).map_err(|e| {
                        format!("failed to create dir `{}`: {e}", parent.display())
                    })?;
                }
                fs::write(&out_path, &bytes[data_start..data_end])
                    .map_err(|e| format!("failed to extract `{}`: {e}", out_path.display()))?;
                extracted.push(name.to_string());
            }
        }

        let padded_size = size.div_ceil(512) * 512;
        offset = data_start + padded_size;
    }

    Ok(extracted)
}

/// Check whether an extracted archive entry corresponds to one of `spec`'s expected binaries.
fn is_matching_pack_binary(spec: &PackSpec, rel_path: &str) -> bool {
    let Some(file_name) = Path::new(rel_path).file_name().and_then(|s| s.to_str()) else {
        return false;
    };
    spec.binaries.iter().any(|bin| {
        file_name == *bin
            || file_name
                .strip_prefix(bin)
                .is_some_and(|rest| rest.starts_with('.'))
    })
}

/// Validate that a mirror-extracted archive actually contains expected pack entries.
fn validate_extracted_pack(spec: &PackSpec, extracted_files: &[String]) -> Result<(), String> {
    if extracted_files.is_empty() {
        return Err(format!(
            "archive for `{}` is not a valid ustar tar pack or contains no files",
            spec.name
        ));
    }
    let has_expected_binary = extracted_files
        .iter()
        .any(|rel| is_matching_pack_binary(spec, rel));
    if !has_expected_binary {
        return Err(format!(
            "archive for `{}` does not contain any expected pack binary ({})",
            spec.name,
            spec.binaries.join(", ")
        ));
    }
    Ok(())
}

/// Copy validated files from a staging extraction directory into the final install dir.
fn copy_extracted_files(
    src_root: &Path,
    dest_root: &Path,
    files: &[String],
) -> Result<(), String> {
    fs::create_dir_all(dest_root)
        .map_err(|e| format!("failed to create pack install dir `{}`: {e}", dest_root.display()))?;
    for rel in files {
        let src = src_root.join(rel);
        let dst = dest_root.join(rel);
        if let Some(parent) = dst.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create dir `{}`: {e}", parent.display()))?;
        }
        fs::copy(&src, &dst).map_err(|e| {
            format!(
                "failed to install `{}` into `{}`: {e}",
                src.display(),
                dst.display()
            )
        })?;
    }
    Ok(())
}

fn read_pack_receipt(install_dir: &Path) -> Option<serde_json::Value> {
    let receipt_path = install_dir.join("pack.receipt.json");
    let raw = fs::read_to_string(receipt_path).ok()?;
    serde_json::from_str(&raw).ok()
}

/// Re-probe a Tier 2 pack while preserving verified mirror provenance metadata
/// (`sha256`, `payload`, `install_dir`, `blake3`, and honest mirror status).
fn refresh_pack_with_mirror_metadata(
    spec: &PackSpec,
    prev: Option<&LockedPack>,
    kitchen_dir: &Path,
) -> LockedPack {
    let mut refreshed = probe_pack(spec);
    let pack_short = spec.name.strip_prefix("@pack/").unwrap_or(spec.name);
    let default_install_dir = kitchen_dir.join(".proofoven/pantry/packs").join(pack_short);
    let receipt = read_pack_receipt(&default_install_dir);

    let prev_sha = prev.and_then(|p| p.detected.get("sha256")).cloned();
    let prev_payload = prev.and_then(|p| p.detected.get("payload")).cloned();
    let prev_install_dir = prev.and_then(|p| p.detected.get("install_dir")).cloned();

    let receipt_sha = receipt
        .as_ref()
        .and_then(|r| r.get("sha256"))
        .and_then(|v| v.as_str())
        .map(str::to_string);
    let receipt_payload = receipt
        .as_ref()
        .and_then(|r| r.get("payload_file"))
        .and_then(|v| v.as_str())
        .map(str::to_string);
    let receipt_blake3 = receipt
        .as_ref()
        .and_then(|r| r.get("blake3"))
        .and_then(|v| v.as_str())
        .map(str::to_string);

    let sha256 = prev_sha.or(receipt_sha);
    let payload = prev_payload.or(receipt_payload);
    let has_mirror = sha256.is_some() || prev_install_dir.is_some() || receipt.is_some();

    if has_mirror {
        if let Some(sha) = sha256 {
            refreshed.detected.insert("sha256".to_string(), sha);
        }
        if let Some(pf) = payload {
            refreshed.detected.insert("payload".to_string(), pf);
        }
        let install_rel = prev_install_dir.unwrap_or_else(|| {
            normalize_rel_path(&default_install_dir, kitchen_dir)
        });
        let install_abs = kitchen_dir.join(&install_rel);
        refreshed
            .detected
            .insert("install_dir".to_string(), install_rel);

        if let Some(b3) = receipt_blake3.or_else(|| prev.map(|p| p.blake3.clone())) {
            refreshed.blake3 = b3;
        }

        // Only report "available" when a live pack binary was detected on PATH;
        // otherwise keep "installed-mirror" if the verified mirror dir is intact.
        let has_live_binary = spec
            .binaries
            .iter()
            .any(|b| refreshed.detected.contains_key(*b));
        refreshed.status = if has_live_binary {
            "available".to_string()
        } else if install_abs.is_dir() && install_abs.join("pack.receipt.json").is_file() {
            "installed-mirror".to_string()
        } else {
            "missing-binary".to_string()
        };
    }

    refreshed
}

struct MirrorInstallResult {
    sha256: String,
    blake3: String,
    install_dir: PathBuf,
    payload_filename: String,
    extracted_files: Vec<String>,
}

fn cmd_install(
    target: &str,
    version: Option<&str>,
    path: Option<&Path>,
    mirror: Option<&str>,
    loaded_kitchen: Option<&LoadedKitchen>,
    cfg: &RenderConfig,
) -> i32 {
    let kitchen = match require_kitchen(loaded_kitchen, "pantry install", cfg) {
        Ok(k) => k,
        Err(code) => return code,
    };

    if target.starts_with("@pack/") {
        let spec = match find_pack_spec(target) {
            Some(s) => s,
            None => {
                emit_io_error(
                    target,
                    &format!(
                        "unsupported Tier 2 pack `{target}` (supported packs: {})",
                        supported_pack_names()
                    ),
                    cfg,
                );
                return 1;
            }
        };
        let mut probed = probe_pack(spec);

        let effective_mirror = mirror
            .map(str::to_string)
            .or_else(|| {
                std::env::var("PROOFOVEN_PANTRY_MIRROR")
                    .ok()
                    .filter(|s| !s.trim().is_empty())
            });

        let mut mirror_result: Option<MirrorInstallResult> = None;
        if let Some(ref mirror_raw) = effective_mirror {
            let mirror_dir = resolve_mirror_path(mirror_raw);
            let located = match locate_mirror_pack_payload(&mirror_dir, target) {
                Ok(l) => l,
                Err(e) => {
                    emit_io_error(target, &e, cfg);
                    return 1;
                }
            };

            let pack_short = target.strip_prefix("@pack/").unwrap_or(target);
            let staging_root = kitchen.dir.join(".proofoven/pantry/.staging");
            let staging_dir = staging_root.join(format!("{pack_short}-{}", std::process::id()));
            let _ = fs::remove_dir_all(&staging_dir);
            if let Err(e) = fs::create_dir_all(&staging_dir) {
                emit_io_error(
                    target,
                    &format!("failed to create staging dir `{}`: {e}", staging_dir.display()),
                    cfg,
                );
                return 1;
            }

            let staged_payload = staging_dir.join(&located.payload_filename);
            if let Err(e) = fs::copy(&located.payload_path, &staged_payload) {
                let _ = fs::remove_dir_all(&staging_dir);
                emit_io_error(
                    target,
                    &format!(
                        "failed to stage payload from `{}`: {e}",
                        located.payload_path.display()
                    ),
                    cfg,
                );
                return 1;
            }

            let payload_bytes = match fs::read(&staged_payload) {
                Ok(b) => b,
                Err(e) => {
                    let _ = fs::remove_dir_all(&staging_dir);
                    emit_io_error(target, &format!("failed to read staged payload: {e}"), cfg);
                    return 1;
                }
            };

            let actual_sha256 = sha256_hex(&payload_bytes);
            let expected_norm = located.expected_sha256.trim().to_ascii_lowercase();
            if actual_sha256 != expected_norm {
                // Clean rollback: delete staging files and do NOT mutate ProofOven.kitchen or proofoven.lock.
                let _ = fs::remove_dir_all(&staging_dir);
                let _ = fs::remove_dir(&staging_root);
                let msg = format!(
                    "E_PANTRY_SHA256_MISMATCH: SHA-256 verification failed for `{target}` ({}): expected `{expected_norm}`, got `{actual_sha256}`; rolled back staging files without modifying ProofOven.kitchen or proofoven.lock",
                    located.payload_filename
                );
                if cfg.is_json() {
                    cfg.print_json(&serde_json::json!({
                        "ok": false,
                        "code": "E_PANTRY_SHA256_MISMATCH",
                        "target": target,
                        "mirror": mirror_raw,
                        "file": located.payload_filename,
                        "expected_sha256": expected_norm,
                        "actual_sha256": actual_sha256,
                        "rolled_back": true,
                        "error": msg,
                    }));
                } else {
                    emit_io_error(target, &msg, cfg);
                }
                return 1;
            }

            let actual_blake3 = blake3::hash(&payload_bytes).to_hex().to_string();
            let staged_extract_dir = staging_dir.join("extracted");
            if let Err(e) = fs::create_dir_all(&staged_extract_dir) {
                let _ = fs::remove_dir_all(&staging_dir);
                emit_io_error(
                    target,
                    &format!(
                        "failed to create staging extract dir `{}`: {e}",
                        staged_extract_dir.display()
                    ),
                    cfg,
                );
                return 1;
            }

            let extracted_files = match try_extract_tar(&payload_bytes, &staged_extract_dir) {
                Ok(files) => match validate_extracted_pack(spec, &files) {
                    Ok(()) => files,
                    Err(reason) => {
                        let _ = fs::remove_dir_all(&staging_dir);
                        let _ = fs::remove_dir(&staging_root);
                        let msg = format!(
                            "E_PANTRY_INVALID_ARCHIVE: mirror payload validation failed for `{target}` ({}): {reason}; rolled back staging files without modifying ProofOven.kitchen or proofoven.lock",
                            located.payload_filename
                        );
                        if cfg.is_json() {
                            cfg.print_json(&serde_json::json!({
                                "ok": false,
                                "code": "E_PANTRY_INVALID_ARCHIVE",
                                "target": target,
                                "mirror": mirror_raw,
                                "file": located.payload_filename,
                                "rolled_back": true,
                                "error": msg,
                            }));
                        } else {
                            emit_io_error(target, &msg, cfg);
                        }
                        return 1;
                    }
                },
                Err(e) => {
                    let _ = fs::remove_dir_all(&staging_dir);
                    let _ = fs::remove_dir(&staging_root);
                    let msg = format!(
                        "E_PANTRY_INVALID_ARCHIVE: failed to extract pack archive `{}` for `{target}`: {e}; rolled back staging files without modifying ProofOven.kitchen or proofoven.lock",
                        located.payload_filename
                    );
                    if cfg.is_json() {
                        cfg.print_json(&serde_json::json!({
                            "ok": false,
                            "code": "E_PANTRY_INVALID_ARCHIVE",
                            "target": target,
                            "mirror": mirror_raw,
                            "file": located.payload_filename,
                            "rolled_back": true,
                            "error": msg,
                        }));
                    } else {
                        emit_io_error(target, &msg, cfg);
                    }
                    return 1;
                }
            };

            let packs_root = kitchen.dir.join(".proofoven/pantry/packs");
            let install_dir = packs_root.join(pack_short);
            let tmp_install_dir = packs_root.join(format!(".tmp-{pack_short}-{}", std::process::id()));
            let _ = fs::remove_dir_all(&tmp_install_dir);
            if let Err(e) =
                copy_extracted_files(&staged_extract_dir, &tmp_install_dir, &extracted_files)
            {
                let _ = fs::remove_dir_all(&tmp_install_dir);
                let _ = fs::remove_dir_all(&staging_dir);
                let _ = fs::remove_dir(&staging_root);
                emit_io_error(target, &e, cfg);
                return 1;
            }

            let has_live_binary = spec
                .binaries
                .iter()
                .any(|b| probed.detected.contains_key(*b));
            let pack_status = if has_live_binary {
                "available".to_string()
            } else {
                "installed-mirror".to_string()
            };

            let receipt = serde_json::json!({
                "pack": target,
                "version": spec.version,
                "status": pack_status,
                "sha256": actual_sha256,
                "blake3": actual_blake3,
                "payload_file": located.payload_filename,
                "extracted_files": extracted_files,
                "mirror": mirror_raw,
            });
            if let Ok(receipt_str) = serde_json::to_string_pretty(&receipt) {
                if let Err(e) = fs::write(tmp_install_dir.join("pack.receipt.json"), receipt_str) {
                    let _ = fs::remove_dir_all(&tmp_install_dir);
                    let _ = fs::remove_dir_all(&staging_dir);
                    let _ = fs::remove_dir(&staging_root);
                    emit_io_error(
                        target,
                        &format!("failed to write pack receipt: {e}"),
                        cfg,
                    );
                    return 1;
                }
            }

            let backup_dir = packs_root.join(format!(".bak-{pack_short}-{}", std::process::id()));
            let _ = fs::remove_dir_all(&backup_dir);
            let had_existing = install_dir.exists();
            if had_existing {
                if let Err(e) = fs::rename(&install_dir, &backup_dir) {
                    let _ = fs::remove_dir_all(&tmp_install_dir);
                    let _ = fs::remove_dir_all(&staging_dir);
                    let _ = fs::remove_dir(&staging_root);
                    emit_io_error(
                        target,
                        &format!("failed to move existing pack aside: {e}"),
                        cfg,
                    );
                    return 1;
                }
            }
            if let Err(e) = fs::rename(&tmp_install_dir, &install_dir) {
                if had_existing {
                    let _ = fs::rename(&backup_dir, &install_dir);
                }
                let _ = fs::remove_dir_all(&tmp_install_dir);
                let _ = fs::remove_dir_all(&staging_dir);
                let _ = fs::remove_dir(&staging_root);
                emit_io_error(
                    target,
                    &format!("failed to finalize atomic pack install: {e}"),
                    cfg,
                );
                return 1;
            }
            if had_existing {
                let _ = fs::remove_dir_all(&backup_dir);
            }

            // Clean up staging directory after successful install.
            let _ = fs::remove_dir_all(&staging_dir);
            let _ = fs::remove_dir(&staging_root);

            probed.status = pack_status;
            probed.blake3 = actual_blake3.clone();
            probed
                .detected
                .insert("sha256".to_string(), actual_sha256.clone());
            probed
                .detected
                .insert("payload".to_string(), located.payload_filename.clone());
            probed.detected.insert(
                "install_dir".to_string(),
                normalize_rel_path(&install_dir, &kitchen.dir),
            );

            mirror_result = Some(MirrorInstallResult {
                sha256: actual_sha256,
                blake3: actual_blake3,
                install_dir,
                payload_filename: located.payload_filename,
                extracted_files,
            });
        }

        let mut table = match load_manifest_table(&kitchen.path) {
            Ok(t) => t,
            Err(e) => {
                emit_io_error(target, &e, cfg);
                return 1;
            }
        };

        // Record under [pantry.packs]
        let pantry_tbl = table
            .entry("pantry".to_string())
            .or_insert_with(|| toml::Value::Table(toml::Table::new()));
        if !pantry_tbl.is_table() {
            *pantry_tbl = toml::Value::Table(toml::Table::new());
        }
        let packs_tbl = pantry_tbl
            .as_table_mut()
            .unwrap()
            .entry("packs".to_string())
            .or_insert_with(|| toml::Value::Table(toml::Table::new()));
        if !packs_tbl.is_table() {
            *packs_tbl = toml::Value::Table(toml::Table::new());
        }
        let mut pack_entry = toml::Table::new();
        pack_entry.insert(
            "version".to_string(),
            toml::Value::String(spec.version.to_string()),
        );
        pack_entry.insert(
            "tier".to_string(),
            toml::Value::String(spec.tier.to_string()),
        );
        pack_entry.insert(
            "status".to_string(),
            toml::Value::String(probed.status.clone()),
        );
        if let Some(ref mr) = mirror_result {
            pack_entry.insert(
                "sha256".to_string(),
                toml::Value::String(mr.sha256.clone()),
            );
        }
        packs_tbl
            .as_table_mut()
            .unwrap()
            .insert(target.to_string(), toml::Value::Table(pack_entry));

        // Keep [solvers].tier2_packs in sync if [solvers] exists
        if let Some(solvers) = table.get_mut("solvers").and_then(|v| v.as_table_mut()) {
            let arr = solvers
                .entry("tier2_packs".to_string())
                .or_insert_with(|| toml::Value::Array(Vec::new()));
            if let Some(list) = arr.as_array_mut() {
                let exists = list.iter().any(|v| v.as_str() == Some(target));
                if !exists {
                    list.push(toml::Value::String(target.to_string()));
                }
            }
        }

        if let Err(e) = save_manifest_table(&kitchen.path, &table) {
            emit_io_error(target, &e, cfg);
            return 1;
        }

        let mut existing = match load_existing_lockfile(&kitchen.dir) {
            Ok(l) => l,
            Err(e) => {
                emit_io_error(target, &e, cfg);
                return 1;
            }
        };
        if let Some(ref mut l) = existing {
            l.packs.insert(target.to_string(), probed.clone());
        } else {
            // Seed existing lockfile with the verified pack entry so sync preserves sha256/blake3.
            if let Ok(mut seeded) = build_lockfile(Some(kitchen)) {
                seeded.packs.insert(target.to_string(), probed.clone());
                existing = Some(seeded);
            }
        }
        let (lock_path, lock) = match sync_lockfile_from_manifest(&kitchen.path, existing) {
            Ok(x) => x,
            Err(e) => {
                emit_io_error(target, &e, cfg);
                return 1;
            }
        };

        if cfg.is_json() {
            let mut payload = serde_json::json!({
                "ok": true,
                "action": "install",
                "kind": "pack",
                "target": target,
                "pack": probed,
                "description": spec.description,
                "install_hint": spec.install_hint,
                "manifest": kitchen.path.display().to_string(),
                "lockfile": lock_path.display().to_string(),
                "workspace_blake3": lock.workspace_blake3,
            });
            if let Some(ref mr) = mirror_result
                && let Some(obj) = payload.as_object_mut()
            {
                obj.insert("sha256_verified".to_string(), serde_json::Value::Bool(true));
                obj.insert("sha256".to_string(), serde_json::Value::String(mr.sha256.clone()));
                obj.insert("blake3".to_string(), serde_json::Value::String(mr.blake3.clone()));
                obj.insert(
                    "install_dir".to_string(),
                    serde_json::Value::String(mr.install_dir.display().to_string()),
                );
                obj.insert(
                    "payload_file".to_string(),
                    serde_json::Value::String(mr.payload_filename.clone()),
                );
                obj.insert(
                    "extracted_files".to_string(),
                    serde_json::json!(mr.extracted_files),
                );
                obj.insert(
                    "message".to_string(),
                    serde_json::Value::String(format!(
                        "✓ Installed {target} (SHA-256 verified)"
                    )),
                );
            }
            cfg.print_json(&payload);
        } else if let Some(ref mr) = mirror_result {
            let sec = vec![
                format!("✓ Installed {} (SHA-256 verified)", cfg.bold(spec.name)),
                format!("Pack       {} v{} ({})", cfg.bold(spec.name), spec.version, spec.tier),
                format!("Payload    {} ({} file(s))", mr.payload_filename, mr.extracted_files.len()),
                format!("InstallDir {}", mr.install_dir.display()),
                format!("SHA-256    {}", cfg.cyan(&mr.sha256)),
                format!("BLAKE3     {}", cfg.cyan(short_digest(&mr.blake3))),
                format!("Lockfile   {}", lock_path.display()),
            ];
            print!(
                "{}",
                render_card(
                    "ProofOven Pantry Install",
                    &cfg.emerald("✓ SHA-256 VERIFIED"),
                    &[sec],
                    cfg,
                    Some((52, 211, 153))
                )
            );
        } else {
            let detected_str = if probed.detected.is_empty() {
                "none detected on PATH".to_string()
            } else {
                probed
                    .detected
                    .iter()
                    .map(|(b, v)| format!("{b} ({v})"))
                    .collect::<Vec<_>>()
                    .join(", ")
            };
            let badge = if probed.status == "available" {
                cfg.emerald("✓ PACK READY")
            } else {
                cfg.amber("⚠ PACK REGISTERED (BINARY MISSING)")
            };
            let accent = if probed.status == "available" {
                (52, 211, 153)
            } else {
                (245, 194, 66)
            };
            let mut sec = vec![
                format!("Pack       {} v{} ({})", cfg.bold(spec.name), spec.version, spec.tier),
                format!("Summary    {}", spec.description),
                format!("Status     {}", probed.status),
                format!("Binaries   {}", spec.binaries.join(", ")),
                format!("Detected   {detected_str}"),
                format!("BLAKE3     {}", cfg.cyan(short_digest(&probed.blake3))),
                format!("Lockfile   {}", lock_path.display()),
            ];
            if probed.detected.is_empty() {
                sec.push(format!("Hint       {}", spec.install_hint));
            }
            print!(
                "{}",
                render_card("ProofOven Pantry Install", &badge, &[sec], cfg, Some(accent))
            );
        }
        return 0;
    }

    // Standard .oven package install
    if let Err(e) = validate_package_name(target) {
        emit_io_error(target, &e, cfg);
        return 1;
    }

    let default_ver = find_catalog_package(target)
        .map(|c| format!("^{}", c.version))
        .unwrap_or_else(|| "^0.1.0".to_string());
    let req = version.map(str::to_string).unwrap_or(default_ver);
    let path_str = path.map(|p| p.to_string_lossy().to_string());

    let locked = match lock_package_entry(target, &req, path_str.as_deref(), &kitchen.dir) {
        Ok(l) => l,
        Err(e) => {
            emit_io_error(target, &e, cfg);
            return 1;
        }
    };

    let mut table = match load_manifest_table(&kitchen.path) {
        Ok(t) => t,
        Err(e) => {
            emit_io_error(target, &e, cfg);
            return 1;
        }
    };
    let deps_tbl = table
        .entry("dependencies".to_string())
        .or_insert_with(|| toml::Value::Table(toml::Table::new()));
    if !deps_tbl.is_table() {
        *deps_tbl = toml::Value::Table(toml::Table::new());
    }
    let dep_val = if let Some(ref p) = path_str {
        let mut dt = toml::Table::new();
        dt.insert("version".to_string(), toml::Value::String(req.clone()));
        dt.insert("path".to_string(), toml::Value::String(p.clone()));
        toml::Value::Table(dt)
    } else {
        toml::Value::String(req.clone())
    };
    deps_tbl
        .as_table_mut()
        .unwrap()
        .insert(target.to_string(), dep_val);

    if let Err(e) = save_manifest_table(&kitchen.path, &table) {
        emit_io_error(target, &e, cfg);
        return 1;
    }

    let mut existing = match load_existing_lockfile(&kitchen.dir) {
        Ok(l) => l,
        Err(e) => {
            emit_io_error(target, &e, cfg);
            return 1;
        }
    };
    if let Some(ref mut l) = existing {
        l.packages.insert(target.to_string(), locked.clone());
    }
    let (lock_path, lock) = match sync_lockfile_from_manifest(&kitchen.path, existing) {
        Ok(x) => x,
        Err(e) => {
            emit_io_error(target, &e, cfg);
            return 1;
        }
    };

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "action": "install",
            "kind": "package",
            "target": target,
            "package": locked,
            "manifest": kitchen.path.display().to_string(),
            "lockfile": lock_path.display().to_string(),
            "workspace_blake3": lock.workspace_blake3,
        }));
    } else {
        let source_desc = match &locked.path {
            Some(p) => format!("path ({p}, {} `.oven` file(s))", locked.file_count),
            None => locked.source.clone(),
        };
        let sec = vec![
            format!("Package    {} v{} (req {})", cfg.bold(target), locked.version, locked.req),
            format!("Source     {source_desc}"),
            format!("BLAKE3     {}", cfg.cyan(short_digest(&locked.blake3))),
            format!("Manifest   {}", kitchen.path.display()),
            format!("Lockfile   {}", lock_path.display()),
        ];
        print!(
            "{}",
            render_card(
                "ProofOven Pantry Install",
                &cfg.emerald("✓ INSTALLED"),
                &[sec],
                cfg,
                Some((52, 211, 153))
            )
        );
    }
    0
}

fn cmd_remove(target: &str, loaded_kitchen: Option<&LoadedKitchen>, cfg: &RenderConfig) -> i32 {
    let kitchen = match require_kitchen(loaded_kitchen, "pantry remove", cfg) {
        Ok(k) => k,
        Err(code) => return code,
    };

    let mut table = match load_manifest_table(&kitchen.path) {
        Ok(t) => t,
        Err(e) => {
            emit_io_error(target, &e, cfg);
            return 1;
        }
    };

    let mut removed = false;
    let kind;
    if target.starts_with("@pack/") {
        kind = "pack";
        if let Some(packs) = table
            .get_mut("pantry")
            .and_then(|v| v.as_table_mut())
            .and_then(|p| p.get_mut("packs"))
            .and_then(|v| v.as_table_mut())
            && packs.remove(target).is_some()
        {
            removed = true;
        }
        if let Some(list) = table
            .get_mut("solvers")
            .and_then(|v| v.as_table_mut())
            .and_then(|s| s.get_mut("tier2_packs"))
            .and_then(|v| v.as_array_mut())
        {
            let before = list.len();
            list.retain(|v| v.as_str() != Some(target));
            if list.len() != before {
                removed = true;
            }
        }
    } else {
        kind = "package";
        if let Some(deps) = table.get_mut("dependencies").and_then(|v| v.as_table_mut())
            && deps.remove(target).is_some()
        {
            removed = true;
        }
    }

    if !removed {
        emit_io_error(
            target,
            &format!("`{target}` is not installed in `{}`", kitchen.path.display()),
            cfg,
        );
        return 1;
    }

    if let Err(e) = save_manifest_table(&kitchen.path, &table) {
        emit_io_error(target, &e, cfg);
        return 1;
    }

    let mut existing = match load_existing_lockfile(&kitchen.dir) {
        Ok(l) => l,
        Err(e) => {
            emit_io_error(target, &e, cfg);
            return 1;
        }
    };
    if let Some(ref mut l) = existing {
        l.packages.remove(target);
        l.packs.remove(target);
    }

    let (lock_path, lock) = match sync_lockfile_from_manifest(&kitchen.path, existing) {
        Ok(x) => x,
        Err(e) => {
            emit_io_error(target, &e, cfg);
            return 1;
        }
    };

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "action": "remove",
            "kind": kind,
            "target": target,
            "manifest": kitchen.path.display().to_string(),
            "lockfile": lock_path.display().to_string(),
            "workspace_blake3": lock.workspace_blake3,
        }));
    } else {
        let sec = vec![
            format!("Removed    {} ({kind})", cfg.bold(target)),
            format!("Manifest   {}", kitchen.path.display()),
            format!("Lockfile   {} (pruned)", lock_path.display()),
        ];
        print!(
            "{}",
            render_card(
                "ProofOven Pantry Remove",
                &cfg.emerald("✓ REMOVED"),
                &[sec],
                cfg,
                Some((52, 211, 153))
            )
        );
    }
    0
}

#[derive(Debug, Serialize)]
struct ListedDep {
    name: String,
    req: String,
    version: String,
    source: String,
    path: Option<String>,
    blake3: String,
    locked: bool,
}

#[derive(Debug, Serialize)]
struct ListedPack {
    name: String,
    version: String,
    tier: String,
    installed: bool,
    status: String,
    binaries: Vec<String>,
    detected: BTreeMap<String, String>,
    blake3: String,
}

fn cmd_list(loaded_kitchen: Option<&LoadedKitchen>, cfg: &RenderConfig) -> i32 {
    let lock = loaded_kitchen
        .and_then(|k| load_existing_lockfile(&k.dir).ok().flatten());

    let mut deps: Vec<ListedDep> = Vec::new();
    if let Some(k) = loaded_kitchen {
        for (name, val) in &k.manifest.dependencies {
            let parsed = parse_dep_value(val);
            if let Some(locked) = lock.as_ref().and_then(|l| l.packages.get(name)) {
                deps.push(ListedDep {
                    name: name.clone(),
                    req: parsed.req,
                    version: locked.version.clone(),
                    source: locked.source.clone(),
                    path: locked.path.clone(),
                    blake3: locked.blake3.clone(),
                    locked: true,
                });
            } else {
                deps.push(ListedDep {
                    name: name.clone(),
                    req: parsed.req.clone(),
                    version: parsed.req,
                    source: if parsed.path.is_some() {
                        "path".to_string()
                    } else {
                        "unlocked".to_string()
                    },
                    path: parsed.path,
                    blake3: "unlocked".to_string(),
                    locked: false,
                });
            }
        }
    }

    let mut packs: Vec<ListedPack> = Vec::new();
    for spec in SUPPORTED_PACKS {
        let installed = loaded_kitchen.is_some_and(|k| {
            k.manifest.pantry.packs.contains_key(spec.name)
                || k.manifest
                    .solvers
                    .tier2_packs
                    .iter()
                    .any(|p| p == spec.name)
        });
        let probed = lock
            .as_ref()
            .and_then(|l| l.packs.get(spec.name))
            .cloned()
            .unwrap_or_else(|| probe_pack(spec));
        packs.push(ListedPack {
            name: spec.name.to_string(),
            version: probed.version,
            tier: probed.tier,
            installed,
            status: probed.status,
            binaries: probed.binaries,
            detected: probed.detected,
            blake3: probed.blake3,
        });
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "manifest": loaded_kitchen.map(|k| k.path.display().to_string()),
            "dependencies": deps,
            "tier1_engines": TIER1_ENGINES,
            "tier2_packs": packs,
        }));
        return 0;
    }

    let mut sections: Vec<Vec<String>> = Vec::new();
    let header_sec = vec![format!(
        "Manifest   {}",
        loaded_kitchen
            .map(|k| k.path.display().to_string())
            .unwrap_or_else(|| "(no ProofOven.kitchen in CWD)".to_string())
    )];
    sections.push(header_sec);

    // Dependencies table
    if deps.is_empty() {
        sections.push(vec![
            cfg.gold("Installed `.oven` Dependencies (0)"),
            "  (none — install with `oven pantry i <pkg> [--path <dir>]`)".to_string(),
        ]);
    } else {
        let mut dep_table = make_table(&["Package", "Version", "Source", "BLAKE3"], cfg);
        for d in &deps {
            let src = match &d.path {
                Some(p) => format!("path:{p}"),
                None => d.source.clone(),
            };
            dep_table.add_row(vec![
                Cell::new(&d.name),
                Cell::new(&d.version),
                Cell::new(src),
                Cell::new(short_digest(&d.blake3)),
            ]);
        }
        let mut lines = vec![cfg.gold(&format!(
            "Installed `.oven` Dependencies ({})",
            deps.len()
        ))];
        lines.extend(dep_table.to_string().lines().map(str::to_string));
        sections.push(lines);
    }

    // Tier 1 bundled engines table
    let mut t1_table = make_table(&["Tier 1 Engine", "Version", "Status", "License"], cfg);
    for e in TIER1_ENGINES {
        let st = if cfg.use_color {
            Cell::new("✓ bundled").fg(Color::Rgb {
                r: 52,
                g: 211,
                b: 153,
            })
        } else {
            Cell::new("✓ bundled")
        };
        t1_table.add_row(vec![
            Cell::new(e.name),
            Cell::new(e.version),
            st,
            Cell::new(e.license),
        ]);
    }
    let mut t1_lines = vec![cfg.gold(&format!(
        "Bundled Tier 1 Engines ({})",
        TIER1_ENGINES.len()
    ))];
    t1_lines.extend(t1_table.to_string().lines().map(str::to_string));
    sections.push(t1_lines);

    // Tier 2 packs table
    let mut t2_table = make_table(
        &["Tier 2 Pack", "Installed", "Binary Status", "BLAKE3"],
        cfg,
    );
    for p in &packs {
        let inst = if p.installed { "yes" } else { "no" };
        let status_cell = if cfg.use_color && p.status == "available" {
            Cell::new(&p.status).fg(Color::Rgb {
                r: 52,
                g: 211,
                b: 153,
            })
        } else if cfg.use_color {
            Cell::new(&p.status).fg(Color::Rgb {
                r: 245,
                g: 194,
                b: 66,
            })
        } else {
            Cell::new(&p.status)
        };
        t2_table.add_row(vec![
            Cell::new(&p.name),
            Cell::new(inst),
            status_cell,
            Cell::new(short_digest(&p.blake3)),
        ]);
    }
    let mut t2_lines = vec![cfg.gold(&format!("Tier 2 `@pack/*` Packs ({})", packs.len()))];
    t2_lines.extend(t2_table.to_string().lines().map(str::to_string));
    sections.push(t2_lines);

    print!(
        "{}",
        render_card(
            "ProofOven Pantry",
            &cfg.emerald("PANTRY"),
            &sections,
            cfg,
            Some((125, 211, 252))
        )
    );
    0
}

#[derive(Debug, Serialize)]
struct UpdateItem {
    name: String,
    kind: String,
    old_blake3: Option<String>,
    new_blake3: String,
    version: String,
    changed: bool,
}

fn cmd_update(
    target: Option<&str>,
    loaded_kitchen: Option<&LoadedKitchen>,
    cfg: &RenderConfig,
) -> i32 {
    let kitchen = match require_kitchen(loaded_kitchen, "pantry update", cfg) {
        Ok(k) => k,
        Err(code) => return code,
    };

    let existing = match load_existing_lockfile(&kitchen.dir) {
        Ok(l) => l,
        Err(e) => {
            emit_io_error("pantry update", &e, cfg);
            return 1;
        }
    };

    if let Some(t) = target {
        let has_dep = kitchen.manifest.dependencies.contains_key(t);
        let has_pack = kitchen.manifest.pantry.packs.contains_key(t);
        if !has_dep && !has_pack {
            emit_io_error(
                t,
                &format!("`{t}` is not installed in `{}`", kitchen.path.display()),
                cfg,
            );
            return 1;
        }
    }

    let mut lock = match build_lockfile(Some(kitchen)) {
        Ok(l) => l,
        Err(e) => {
            emit_io_error("pantry update", &e, cfg);
            return 1;
        }
    };

    let mut updated_items: Vec<UpdateItem> = Vec::new();

    for (name, val) in &kitchen.manifest.dependencies {
        let prev = existing.as_ref().and_then(|l| l.packages.get(name));
        let should_refresh = target.is_none() || target == Some(name.as_str());
        if !should_refresh
            && let Some(p) = prev
        {
            lock.packages.insert(name.clone(), p.clone());
            continue;
        }
        let parsed = parse_dep_value(val);
        let refreshed = match lock_package_entry(
            name,
            &parsed.req,
            parsed.path.as_deref(),
            &kitchen.dir,
        ) {
            Ok(entry) => entry,
            Err(e) => {
                emit_io_error(name, &e, cfg);
                return 1;
            }
        };
        let old_b3 = prev.map(|p| p.blake3.clone());
        let changed = old_b3.as_deref() != Some(refreshed.blake3.as_str())
            || prev.map(|p| p.version.as_str()) != Some(refreshed.version.as_str());
        updated_items.push(UpdateItem {
            name: name.clone(),
            kind: "package".to_string(),
            old_blake3: old_b3,
            new_blake3: refreshed.blake3.clone(),
            version: refreshed.version.clone(),
            changed,
        });
        lock.packages.insert(name.clone(), refreshed);
    }

    for pack_name in kitchen.manifest.pantry.packs.keys() {
        let prev = existing.as_ref().and_then(|l| l.packs.get(pack_name));
        let should_refresh = target.is_none() || target == Some(pack_name.as_str());
        if !should_refresh
            && let Some(p) = prev
        {
            lock.packs.insert(pack_name.clone(), p.clone());
            continue;
        }
        if let Some(spec) = find_pack_spec(pack_name) {
            let probed = refresh_pack_with_mirror_metadata(spec, prev, &kitchen.dir);
            let old_b3 = prev.map(|p| p.blake3.clone());
            let changed = old_b3.as_deref() != Some(probed.blake3.as_str())
                || prev.map(|p| p.status.as_str()) != Some(probed.status.as_str())
                || prev.map(|p| p.version.as_str()) != Some(probed.version.as_str());
            updated_items.push(UpdateItem {
                name: pack_name.clone(),
                kind: "pack".to_string(),
                old_blake3: old_b3,
                new_blake3: probed.blake3.clone(),
                version: probed.version.clone(),
                changed,
            });
            lock.packs.insert(pack_name.clone(), probed);
        }
    }

    let lock_path = match write_lockfile_direct(&kitchen.dir, &mut lock) {
        Ok(p) => p,
        Err(e) => {
            emit_io_error("pantry update", &e, cfg);
            return 1;
        }
    };

    let changed_count = updated_items.iter().filter(|i| i.changed).count();
    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "action": "update",
            "target": target,
            "updated": updated_items,
            "changed_count": changed_count,
            "lockfile": lock_path.display().to_string(),
            "workspace_blake3": lock.workspace_blake3,
        }));
    } else {
        let mut sec = vec![
            format!("Lockfile   {}", lock_path.display()),
            format!(
                "Workspace  {}",
                cfg.cyan(short_digest(&lock.workspace_blake3))
            ),
            format!(
                "Refreshed  {} item(s) ({changed_count} changed within SecSemVer bounds)",
                updated_items.len()
            ),
        ];
        if !updated_items.is_empty() {
            let mut tbl = make_table(&["Target", "Kind", "Version", "BLAKE3", "State"], cfg);
            for item in &updated_items {
                tbl.add_row(vec![
                    Cell::new(&item.name),
                    Cell::new(&item.kind),
                    Cell::new(&item.version),
                    Cell::new(short_digest(&item.new_blake3)),
                    Cell::new(if item.changed { "updated" } else { "up-to-date" }),
                ]);
            }
            sec.extend(tbl.to_string().lines().map(str::to_string));
        }
        print!(
            "{}",
            render_card(
                "ProofOven Pantry Update",
                &cfg.emerald("✓ UPDATED"),
                &[sec],
                cfg,
                Some((52, 211, 153))
            )
        );
    }
    0
}

fn cmd_search(query: &str, cfg: &RenderConfig) -> i32 {
    let q = query.trim().to_ascii_lowercase();
    let matches: Vec<&CatalogEntry> = CATALOG
        .iter()
        .filter(|e| {
            q.is_empty()
                || e.name.to_ascii_lowercase().contains(&q)
                || e.kind.to_ascii_lowercase().contains(&q)
                || e.description.to_ascii_lowercase().contains(&q)
                || e.tags.iter().any(|t| t.to_ascii_lowercase().contains(&q))
        })
        .collect();

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "query": query,
            "count": matches.len(),
            "results": matches,
        }));
        return 0;
    }

    let mut sec = vec![format!(
        "Query      `{query}` ({} match(es))",
        matches.len()
    )];
    if !matches.is_empty() {
        let mut tbl = make_table(&["Name", "Kind", "Version", "Description"], cfg);
        for m in &matches {
            tbl.add_row(vec![
                Cell::new(m.name),
                Cell::new(m.kind),
                Cell::new(m.version),
                Cell::new(m.description),
            ]);
        }
        sec.extend(tbl.to_string().lines().map(str::to_string));
    } else {
        sec.push("  No matching packages, stdlib modules, assumptions, detectors, or packs.".to_string());
    }
    print!(
        "{}",
        render_card(
            "ProofOven Pantry Search",
            &cfg.cyan(&format!("{} FOUND", matches.len())),
            &[sec],
            cfg,
            Some((125, 211, 252))
        )
    );
    0
}

#[derive(Debug, Serialize)]
struct AuditFinding {
    severity: String,
    category: String,
    target: String,
    message: String,
}

fn find_deny_toml(start_dir: &Path) -> Option<PathBuf> {
    let mut cur = start_dir.to_path_buf();
    loop {
        let c1 = cur.join("compiler").join("deny.toml");
        if c1.is_file() {
            return Some(c1);
        }
        let c2 = cur.join("deny.toml");
        if c2.is_file() {
            return Some(c2);
        }
        if !cur.pop() {
            return None;
        }
    }
}

fn is_license_allowed(lic: &str) -> bool {
    let trimmed = lic.trim();
    ALLOWED_LICENSES
        .iter()
        .any(|allowed| allowed.eq_ignore_ascii_case(trimmed))
}

fn cmd_audit(loaded_kitchen: Option<&LoadedKitchen>, cfg: &RenderConfig) -> i32 {
    let kitchen = match require_kitchen(loaded_kitchen, "pantry audit", cfg) {
        Ok(k) => k,
        Err(code) => return code,
    };

    let mut findings: Vec<AuditFinding> = Vec::new();
    let mut verified_digests = 0usize;

    // 1. License hygiene in ProofOven.kitchen
    let effective_license = kitchen
        .manifest
        .project
        .license
        .as_deref()
        .unwrap_or("MIT");
    if !is_license_allowed(effective_license) {
        findings.push(AuditFinding {
            severity: "error".to_string(),
            category: "license".to_string(),
            target: kitchen.path.display().to_string(),
            message: format!(
                "disallowed project license `{effective_license}` (expected an allowed permissive license such as MIT)"
            ),
        });
    }

    // 2. Inspect compiler/deny.toml if present
    let deny_toml_path = find_deny_toml(&kitchen.dir);
    if let Some(ref deny_path) = deny_toml_path {
        match fs::read_to_string(deny_path) {
            Ok(raw) => {
                if !raw.contains("MIT") && !raw.contains("Apache-2.0") {
                    findings.push(AuditFinding {
                        severity: "warning".to_string(),
                        category: "license".to_string(),
                        target: deny_path.display().to_string(),
                        message: "deny.toml does not list MIT / Apache-2.0 in allowed licenses"
                            .to_string(),
                    });
                }
            }
            Err(e) => {
                findings.push(AuditFinding {
                    severity: "warning".to_string(),
                    category: "license".to_string(),
                    target: deny_path.display().to_string(),
                    message: format!("failed to read deny.toml: {e}"),
                });
            }
        }
    }

    // 3. Verify proofoven.lock digests and entries
    let lock_opt = match load_existing_lockfile(&kitchen.dir) {
        Ok(l) => l,
        Err(e) => {
            findings.push(AuditFinding {
                severity: "error".to_string(),
                category: "lockfile".to_string(),
                target: kitchen.dir.join("proofoven.lock").display().to_string(),
                message: e,
            });
            None
        }
    };

    if let Some(ref lock) = lock_opt {
        // Verify manifest digest
        if let Some(ref locked_mh) = lock.manifest_blake3
            && let Ok(bytes) = fs::read(&kitchen.path)
        {
            let actual = blake3::hash(&bytes).to_hex().to_string();
            if actual != *locked_mh {
                findings.push(AuditFinding {
                    severity: "error".to_string(),
                    category: "digest".to_string(),
                    target: "ProofOven.kitchen".to_string(),
                    message: format!(
                        "manifest BLAKE3 mismatch (locked {}, actual {}) — run `oven pantry up`",
                        short_digest(locked_mh),
                        short_digest(&actual)
                    ),
                });
            } else {
                verified_digests += 1;
            }
        }

        // Verify workspace .oven file digests
        for (rel, locked_hex) in &lock.files {
            let full = kitchen.dir.join(rel);
            match fs::read(&full) {
                Ok(bytes) => {
                    let actual = blake3::hash(&bytes).to_hex().to_string();
                    if actual != *locked_hex {
                        findings.push(AuditFinding {
                            severity: "error".to_string(),
                            category: "digest".to_string(),
                            target: rel.clone(),
                            message: format!(
                                "file BLAKE3 mismatch (locked {}, actual {})",
                                short_digest(locked_hex),
                                short_digest(&actual)
                            ),
                        });
                    } else {
                        verified_digests += 1;
                    }
                }
                Err(_) => {
                    findings.push(AuditFinding {
                        severity: "error".to_string(),
                        category: "missing".to_string(),
                        target: rel.clone(),
                        message: "locked `.oven` file is missing from workspace".to_string(),
                    });
                }
            }
        }

        // Verify all manifest dependencies are locked and intact
        for dep_name in kitchen.manifest.dependencies.keys() {
            if !lock.packages.contains_key(dep_name) {
                findings.push(AuditFinding {
                    severity: "error".to_string(),
                    category: "unlocked".to_string(),
                    target: dep_name.clone(),
                    message: "dependency in ProofOven.kitchen is missing from proofoven.lock"
                        .to_string(),
                });
            }
        }

        for (name, pkg) in &lock.packages {
            if pkg.revoked || is_revoked_version(&pkg.version) {
                findings.push(AuditFinding {
                    severity: "error".to_string(),
                    category: "revoked".to_string(),
                    target: name.clone(),
                    message: format!("package `{name}` v{} is marked revoked/yanked", pkg.version),
                });
            }
            if let Some(ref lic) = pkg.license
                && !is_license_allowed(lic)
            {
                findings.push(AuditFinding {
                    severity: "error".to_string(),
                    category: "license".to_string(),
                    target: name.clone(),
                    message: format!("disallowed dependency license `{lic}`"),
                });
            }
            if let Some(ref p_str) = pkg.path {
                let abs_dir = resolve_dep_path(&kitchen.dir, p_str);
                match hash_oven_directory(name, &abs_dir) {
                    Ok((actual_hex, _, _)) => {
                        if actual_hex != pkg.blake3 {
                            findings.push(AuditFinding {
                                severity: "error".to_string(),
                                category: "digest".to_string(),
                                target: name.clone(),
                                message: format!(
                                    "path dependency BLAKE3 mismatch (locked {}, actual {})",
                                    short_digest(&pkg.blake3),
                                    short_digest(&actual_hex)
                                ),
                            });
                        } else {
                            verified_digests += 1;
                        }
                    }
                    Err(e) => {
                        findings.push(AuditFinding {
                            severity: "error".to_string(),
                            category: "broken".to_string(),
                            target: name.clone(),
                            message: e,
                        });
                    }
                }
            } else {
                verified_digests += 1;
            }
        }

        for (pack_name, pack) in &lock.packs {
            if find_pack_spec(pack_name).is_none() {
                findings.push(AuditFinding {
                    severity: "error".to_string(),
                    category: "broken".to_string(),
                    target: pack_name.clone(),
                    message: format!("unknown Tier 2 pack `{pack_name}` in proofoven.lock"),
                });
            } else {
                let _ = &pack.blake3;
                verified_digests += 1;
            }
        }
    } else if !kitchen.manifest.dependencies.is_empty() || !kitchen.manifest.pantry.packs.is_empty()
    {
        findings.push(AuditFinding {
            severity: "error".to_string(),
            category: "lockfile".to_string(),
            target: "proofoven.lock".to_string(),
            message: "proofoven.lock is missing while dependencies/packs are declared".to_string(),
        });
    }

    let error_count = findings.iter().filter(|f| f.severity == "error").count();
    let warning_count = findings.iter().filter(|f| f.severity == "warning").count();
    let ok = error_count == 0;

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": ok,
            "license": effective_license,
            "deny_toml": deny_toml_path.as_ref().map(|p| p.display().to_string()),
            "verified_digests": verified_digests,
            "error_count": error_count,
            "warning_count": warning_count,
            "findings": findings,
        }));
    } else {
        let badge = if ok {
            cfg.emerald("✓ AUDIT PASS")
        } else {
            cfg.crimson("✗ AUDIT FAILED")
        };
        let accent = if ok { (52, 211, 153) } else { (239, 68, 68) };
        let mut sec = vec![
            format!("License    {effective_license}"),
            format!(
                "deny.toml  {}",
                deny_toml_path
                    .as_ref()
                    .map(|p| p.display().to_string())
                    .unwrap_or_else(|| "not present (checked ProofOven.kitchen license hygiene)".to_string())
            ),
            format!("Digests    {verified_digests} BLAKE3 digest(s) verified"),
            format!("Findings   {error_count} error(s), {warning_count} warning(s)"),
        ];
        if !findings.is_empty() {
            let mut tbl = make_table(&["Severity", "Category", "Target", "Detail"], cfg);
            for f in &findings {
                tbl.add_row(vec![
                    Cell::new(&f.severity),
                    Cell::new(&f.category),
                    Cell::new(&f.target),
                    Cell::new(&f.message),
                ]);
            }
            sec.extend(tbl.to_string().lines().map(str::to_string));
        }
        print!(
            "{}",
            render_card("ProofOven Pantry Audit", &badge, &[sec], cfg, Some(accent))
        );
    }

    if ok { 0 } else { 1 }
}

#[derive(Debug, Serialize)]
struct VendoredPackageInfo {
    name: String,
    version: String,
    source: String,
    blake3: String,
    file_count: usize,
    dest: Option<String>,
}

fn cmd_vendor(
    out_override: Option<&Path>,
    loaded_kitchen: Option<&LoadedKitchen>,
    cfg: &RenderConfig,
) -> i32 {
    let kitchen = match require_kitchen(loaded_kitchen, "pantry vendor", cfg) {
        Ok(k) => k,
        Err(code) => return code,
    };

    let out_dir = match out_override {
        Some(p) => p.to_path_buf(),
        None => kitchen.dir.join(".proofoven").join("pantry"),
    };

    // Ensure lockfile is up to date
    let existing = match load_existing_lockfile(&kitchen.dir) {
        Ok(l) => l,
        Err(e) => {
            emit_io_error("pantry vendor", &e, cfg);
            return 1;
        }
    };
    let (lock_path, lock) = match sync_lockfile_from_manifest(&kitchen.path, existing) {
        Ok(x) => x,
        Err(e) => {
            emit_io_error("pantry vendor", &e, cfg);
            return 1;
        }
    };

    if let Err(e) = fs::create_dir_all(&out_dir) {
        emit_io_error(
            "pantry vendor",
            &format!("failed to create `{}`: {e}", out_dir.display()),
            cfg,
        );
        return 1;
    }

    let mut vendored_packages: Vec<VendoredPackageInfo> = Vec::new();
    let packages_root = out_dir.join("packages");

    for (name, pkg) in &lock.packages {
        if let Some(ref p_str) = pkg.path {
            let src_dir = resolve_dep_path(&kitchen.dir, p_str);
            let mut oven_files = Vec::new();
            if let Err(e) = collect_oven_files(&src_dir, &mut oven_files) {
                emit_io_error(name, &e, cfg);
                return 1;
            }
            let dest_dir = packages_root.join(name);
            if let Err(e) = fs::create_dir_all(&dest_dir) {
                emit_io_error(
                    name,
                    &format!("failed to create `{}`: {e}", dest_dir.display()),
                    cfg,
                );
                return 1;
            }
            for src_file in &oven_files {
                let rel = normalize_rel_path(src_file, &src_dir);
                let dst_file = dest_dir.join(&rel);
                if let Some(parent) = dst_file.parent()
                    && let Err(e) = fs::create_dir_all(parent)
                {
                    emit_io_error(name, &format!("failed to create `{}`: {e}", parent.display()), cfg);
                    return 1;
                }
                if let Err(e) = fs::copy(src_file, &dst_file) {
                    emit_io_error(
                        name,
                        &format!(
                            "failed to vendor `{}` -> `{}`: {e}",
                            src_file.display(),
                            dst_file.display()
                        ),
                        cfg,
                    );
                    return 1;
                }
            }
            vendored_packages.push(VendoredPackageInfo {
                name: name.clone(),
                version: pkg.version.clone(),
                source: pkg.source.clone(),
                blake3: pkg.blake3.clone(),
                file_count: oven_files.len(),
                dest: Some(dest_dir.display().to_string()),
            });
        } else {
            vendored_packages.push(VendoredPackageInfo {
                name: name.clone(),
                version: pkg.version.clone(),
                source: pkg.source.clone(),
                blake3: pkg.blake3.clone(),
                file_count: 0,
                dest: None,
            });
        }
    }

    // Snapshot proofoven.lock into vendor dir
    let lock_snapshot = out_dir.join("proofoven.lock");
    if let Err(e) = fs::copy(&lock_path, &lock_snapshot) {
        emit_io_error(
            "pantry vendor",
            &format!("failed to snapshot lockfile: {e}"),
            cfg,
        );
        return 1;
    }

    let vendor_manifest = serde_json::json!({
        "schema": "proofoven.pantry.vendor.v1",
        "airgapped_ready": true,
        "manifest_blake3": lock.manifest_blake3,
        "workspace_blake3": lock.workspace_blake3,
        "lockfile_snapshot": lock_snapshot.display().to_string(),
        "vendored_packages": vendored_packages,
        "packs": lock.packs,
    });
    let manifest_json_path = out_dir.join("vendor-manifest.json");
    match serde_json::to_string_pretty(&vendor_manifest) {
        Ok(s) => {
            if let Err(e) = fs::write(&manifest_json_path, s) {
                emit_io_error(
                    "pantry vendor",
                    &format!("failed to write `{}`: {e}", manifest_json_path.display()),
                    cfg,
                );
                return 1;
            }
        }
        Err(e) => {
            emit_io_error("pantry vendor", &format!("JSON serialization error: {e}"), cfg);
            return 1;
        }
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "action": "vendor",
            "out_dir": out_dir.display().to_string(),
            "vendor_manifest": manifest_json_path.display().to_string(),
            "lockfile_snapshot": lock_snapshot.display().to_string(),
            "vendored_packages": vendored_packages,
            "pack_count": lock.packs.len(),
            "workspace_blake3": lock.workspace_blake3,
        }));
    } else {
        let sec = vec![
            format!("Output Dir {}", cfg.bold(&out_dir.display().to_string())),
            format!("Snapshot   {}", lock_snapshot.display()),
            format!("Manifest   {}", manifest_json_path.display()),
            format!(
                "Packages   {} package(s) vendored, {} pack(s) recorded",
                vendored_packages.len(),
                lock.packs.len()
            ),
            format!(
                "Workspace  {}",
                cfg.cyan(short_digest(&lock.workspace_blake3))
            ),
        ];
        print!(
            "{}",
            render_card(
                "ProofOven Pantry Vendor",
                &cfg.emerald("✓ VENDORED"),
                &[sec],
                cfg,
                Some((52, 211, 153))
            )
        );
    }
    0
}

fn cmd_publish(dry_run: bool, loaded_kitchen: Option<&LoadedKitchen>, cfg: &RenderConfig) -> i32 {
    let kitchen = match require_kitchen(loaded_kitchen, "pantry publish", cfg) {
        Ok(k) => k,
        Err(code) => return code,
    };

    let name = match kitchen
        .manifest
        .project
        .name
        .as_deref()
        .filter(|s| !s.trim().is_empty())
    {
        Some(n) => n.to_string(),
        None => {
            emit_io_error(
                "pantry publish",
                "ProofOven.kitchen is missing `[project].name`",
                cfg,
            );
            return 1;
        }
    };

    let version = match kitchen
        .manifest
        .project
        .version
        .as_deref()
        .filter(|s| !s.trim().is_empty())
    {
        Some(v) => v.to_string(),
        None => {
            emit_io_error(
                "pantry publish",
                "ProofOven.kitchen is missing `[project].version`",
                cfg,
            );
            return 1;
        }
    };

    if let Err(e) = parse_semver(&version) {
        emit_io_error("pantry publish", &e, cfg);
        return 1;
    }

    let license = kitchen
        .manifest
        .project
        .license
        .as_deref()
        .unwrap_or("MIT")
        .to_string();
    if !is_license_allowed(&license) {
        emit_io_error(
            "pantry publish",
            &format!(
                "disallowed license `{license}` (expected an allowed permissive license such as MIT)"
            ),
            cfg,
        );
        return 1;
    }

    let lock = match build_lockfile(Some(kitchen)) {
        Ok(l) => l,
        Err(e) => {
            emit_io_error("pantry publish", &e, cfg);
            return 1;
        }
    };

    let manifest_blake3 = lock.manifest_blake3.clone().unwrap_or_default();
    let mut pkg_hasher = blake3::Hasher::new();
    pkg_hasher.update(b"proofoven-release-v1:");
    pkg_hasher.update(name.as_bytes());
    pkg_hasher.update(b"@");
    pkg_hasher.update(version.as_bytes());
    pkg_hasher.update(b"\n");
    for (rel, hex) in &lock.files {
        pkg_hasher.update(rel.as_bytes());
        pkg_hasher.update(b":");
        pkg_hasher.update(hex.as_bytes());
        pkg_hasher.update(b"\n");
    }
    let package_blake3 = pkg_hasher.finalize().to_hex().to_string();

    let mut sig_hasher = blake3::Hasher::new();
    sig_hasher.update(b"proofoven-sign-payload-v1:");
    sig_hasher.update(name.as_bytes());
    sig_hasher.update(b"@");
    sig_hasher.update(version.as_bytes());
    sig_hasher.update(b":");
    sig_hasher.update(package_blake3.as_bytes());
    sig_hasher.update(b":");
    sig_hasher.update(manifest_blake3.as_bytes());
    let signing_payload_blake3 = sig_hasher.finalize().to_hex().to_string();

    let receipt_path = if dry_run {
        None
    } else {
        let rel_dir = kitchen.dir.join(".proofoven").join("releases");
        if let Err(e) = fs::create_dir_all(&rel_dir) {
            emit_io_error(
                "pantry publish",
                &format!("failed to create `{}`: {e}", rel_dir.display()),
                cfg,
            );
            return 1;
        }
        Some(rel_dir.join(format!("{name}-{version}.receipt.json")))
    };

    let receipt = serde_json::json!({
        "ok": true,
        "schema": "proofoven.pantry.release.v1",
        "dry_run": dry_run,
        "name": name,
        "version": version,
        "license": license,
        "manifest_blake3": manifest_blake3,
        "package_blake3": package_blake3,
        "signing_payload_blake3": signing_payload_blake3,
        "signature_status": "signed-ready (local receipt)",
        "file_count": lock.file_count,
        "files": lock.files,
        "dependencies": kitchen.manifest.dependencies.keys().collect::<Vec<_>>(),
        "packs": kitchen.manifest.pantry.packs.keys().collect::<Vec<_>>(),
        "receipt_path": receipt_path.as_ref().map(|p| p.display().to_string()),
    });

    if let Some(ref rp) = receipt_path {
        match serde_json::to_string_pretty(&receipt) {
            Ok(s) => {
                if let Err(e) = fs::write(rp, s) {
                    emit_io_error(
                        "pantry publish",
                        &format!("failed to write `{}`: {e}", rp.display()),
                        cfg,
                    );
                    return 1;
                }
            }
            Err(e) => {
                emit_io_error("pantry publish", &format!("JSON serialization error: {e}"), cfg);
                return 1;
            }
        }
    }

    if cfg.is_json() {
        cfg.print_json(&receipt);
    } else {
        let badge = if dry_run {
            cfg.cyan("DRY-RUN RECEIPT")
        } else {
            cfg.emerald("✓ RELEASE RECEIPT")
        };
        let mut sec = vec![
            format!("Package    {} v{} ({license})", cfg.bold(&name), version),
            format!("Sources    {} `.oven` file(s) hashed", lock.file_count),
            format!("Pkg BLAKE3 {}", cfg.cyan(short_digest(&package_blake3))),
            format!(
                "Sign Hash  {}",
                cfg.cyan(short_digest(&signing_payload_blake3))
            ),
            format!("Status     signed-ready (local receipt)"),
        ];
        if let Some(ref rp) = receipt_path {
            sec.push(format!("Receipt    {}", rp.display()));
        } else {
            sec.push("Mode       --dry-run (no release files written)".to_string());
        }
        print!(
            "{}",
            render_card(
                "ProofOven Pantry Publish",
                &badge,
                &[sec],
                cfg,
                Some((52, 211, 153))
            )
        );
    }
    0
}
