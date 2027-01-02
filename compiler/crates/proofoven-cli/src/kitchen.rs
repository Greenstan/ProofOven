use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Component, Path, PathBuf};

/// Seed value in `ProofOven.kitchen` (either a string like `"0x5052..."` or an integer).
#[derive(Debug, Clone, Deserialize, Serialize)]
#[serde(untagged)]
pub enum SeedValue {
    Str(String),
    Int(u64),
}

impl SeedValue {
    pub fn as_string(&self) -> String {
        match self {
            SeedValue::Str(s) => s.clone(),
            SeedValue::Int(n) => n.to_string(),
        }
    }
}

#[derive(Debug, Clone, Default, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
pub struct ProjectSection {
    pub name: Option<String>,
    pub version: Option<String>,
    pub edition: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub license: Option<String>,
    pub level: Option<String>,
    pub entry: Option<String>,
    pub src_dirs: Vec<String>,
    pub test_dirs: Vec<String>,
}

#[derive(Debug, Clone, Default, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
pub struct SecuritySection {
    pub target_bits: Option<u32>,
    pub metric: Option<String>,
    pub quantum: Option<bool>,
    pub strict: Option<bool>,
    pub falsify_budget_secs: Option<u64>,
}

#[derive(Debug, Clone, Default, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
pub struct ExecSection {
    pub seed: Option<SeedValue>,
    pub device: Option<String>,
    pub threads: Option<usize>,
    pub max_steps: Option<usize>,
    pub property_trials: Option<usize>,
    pub allow_io_dirs: Vec<String>,
}

#[derive(Debug, Clone, Default, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
pub struct CookLatexSection {
    pub out_dir: Option<String>,
    pub style: Option<String>,
    pub bib: Option<bool>,
    pub strict_camera_ready: Option<bool>,
}

#[derive(Debug, Clone, Default, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
pub struct CookBinSection {
    pub out_dir: Option<String>,
    pub opt_level: Option<String>,
    pub target: Option<String>,
    pub constant_time: Option<bool>,
}

#[derive(Debug, Clone, Default, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
pub struct CookLeanSection {
    pub out_dir: Option<String>,
    pub kernel_version: Option<String>,
}

#[derive(Debug, Clone, Default, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
pub struct CookSection {
    pub latex: Option<CookLatexSection>,
    pub bin: Option<CookBinSection>,
    pub lean: Option<CookLeanSection>,
}

#[derive(Debug, Clone, Default, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
pub struct LintSection {
    pub deny_warnings: Option<bool>,
    pub ascii_only: Option<bool>,
    pub require_domain_sep: Option<bool>,
    pub warn_bigo_mismatch: Option<bool>,
}

#[derive(Debug, Clone, Default, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
pub struct SolversSection {
    pub timeout_secs: Option<u64>,
    pub max_memory_mib: Option<u64>,
    pub cache: Option<bool>,
    pub tier2_packs: Vec<String>,
}

#[derive(Debug, Clone, Default, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
pub struct ProfileOverride {
    pub level: Option<String>,
    pub entry: Option<String>,
    pub src_dirs: Option<Vec<String>>,
    pub test_dirs: Option<Vec<String>>,
    pub target_bits: Option<u32>,
    pub metric: Option<String>,
    pub quantum: Option<bool>,
    pub strict: Option<bool>,
    pub falsify_budget_secs: Option<u64>,
    pub seed: Option<SeedValue>,
    pub device: Option<String>,
    pub threads: Option<usize>,
    pub max_steps: Option<usize>,
    pub property_trials: Option<usize>,
    pub allow_io_dirs: Option<Vec<String>>,
    pub out_dir: Option<String>,
    pub style: Option<String>,
    pub bib: Option<bool>,
    pub strict_camera_ready: Option<bool>,
    pub deny_warnings: Option<bool>,
    pub ascii_only: Option<bool>,
    pub require_domain_sep: Option<bool>,
    pub warn_bigo_mismatch: Option<bool>,
    pub timeout_secs: Option<u64>,
    pub max_memory_mib: Option<u64>,
    pub cache: Option<bool>,
}

#[derive(Debug, Clone, Default, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
pub struct PantrySection {
    pub packs: BTreeMap<String, toml::Value>,
}

#[derive(Debug, Clone, Default, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
pub struct KitchenManifest {
    pub project: ProjectSection,
    pub security: SecuritySection,
    pub exec: ExecSection,
    pub cook: CookSection,
    pub lint: LintSection,
    pub solvers: SolversSection,
    pub pantry: PantrySection,
    pub dependencies: BTreeMap<String, toml::Value>,
    pub profile: BTreeMap<String, ProfileOverride>,
}

/// Flattened effective configuration after merging built-in defaults < manifest < profile.
#[derive(Debug, Clone)]
pub struct ResolvedConfig {
    pub profile_name: Option<String>,
    pub level: Option<String>,
    pub entry: Option<String>,
    pub src_dirs: Vec<String>,
    pub test_dirs: Vec<String>,
    pub target_bits: u32,
    pub metric: Option<String>,
    pub quantum: bool,
    pub strict: bool,
    pub falsify_budget_secs: u64,
    pub seed: Option<String>,
    pub device: Option<String>,
    pub threads: usize,
    pub max_steps: usize,
    pub property_trials: usize,
    pub allow_io_dirs: Vec<String>,
    pub latex_out_dir: Option<String>,
    pub latex_style: Option<String>,
    pub latex_bib: bool,
    pub latex_strict_camera_ready: bool,
    pub deny_warnings: bool,
    pub ascii_only: bool,
    pub require_domain_sep: bool,
    pub warn_bigo_mismatch: bool,
    pub solver_timeout_secs: u64,
    pub solver_max_memory_mib: u64,
    pub solver_cache: bool,
}

impl Default for ResolvedConfig {
    fn default() -> Self {
        Self {
            profile_name: None,
            level: None,
            entry: None,
            src_dirs: Vec::new(),
            test_dirs: Vec::new(),
            target_bits: 128,
            metric: None,
            quantum: false,
            strict: false,
            falsify_budget_secs: 15,
            seed: None,
            device: None,
            threads: 0,
            max_steps: 0,
            property_trials: 1_000,
            allow_io_dirs: Vec::new(),
            latex_out_dir: None,
            latex_style: None,
            latex_bib: false,
            latex_strict_camera_ready: false,
            deny_warnings: false,
            ascii_only: true,
            require_domain_sep: true,
            warn_bigo_mismatch: true,
            solver_timeout_secs: 30,
            solver_max_memory_mib: 4096,
            solver_cache: true,
        }
    }
}

impl KitchenManifest {
    pub fn parse_toml(raw: &str) -> Result<Self, String> {
        toml::from_str(raw).map_err(|e| format!("failed to parse ProofOven.kitchen: {e}"))
    }

    pub fn resolve(&self, profile: Option<&str>) -> Result<ResolvedConfig, String> {
        let mut cfg = ResolvedConfig::default();

        if let Some(ref v) = self.project.level {
            crate::common::parse_level(v)?;
            cfg.level = Some(v.clone());
            // Ensure `[project] level` is honored even when `--profile` is omitted.
            if profile.is_none() {
                cfg.profile_name = Some("__project__".to_string());
            }
        }
        if let Some(ref v) = self.project.entry {
            cfg.entry = Some(v.clone());
        }
        if !self.project.src_dirs.is_empty() {
            cfg.src_dirs = self.project.src_dirs.clone();
        }
        if !self.project.test_dirs.is_empty() {
            cfg.test_dirs = self.project.test_dirs.clone();
        }

        if let Some(v) = self.security.target_bits {
            if v == 0 {
                return Err(
                    "invalid `[security].target_bits = 0` in ProofOven.kitchen: target_bits must be > 0"
                        .to_string(),
                );
            }
            cfg.target_bits = v;
        }
        if let Some(ref v) = self.security.metric {
            crate::common::parse_metric(v)?;
            cfg.metric = Some(v.clone());
        }
        if let Some(v) = self.security.quantum {
            cfg.quantum = v;
        }
        if let Some(v) = self.security.strict {
            cfg.strict = v;
        }
        if let Some(v) = self.security.falsify_budget_secs {
            cfg.falsify_budget_secs = v;
        }

        if let Some(ref v) = self.exec.seed {
            cfg.seed = Some(v.as_string());
        }
        if let Some(ref v) = self.exec.device {
            cfg.device = Some(v.clone());
        }
        if let Some(v) = self.exec.threads {
            cfg.threads = v;
        }
        if let Some(v) = self.exec.max_steps {
            cfg.max_steps = v;
        }
        if let Some(v) = self.exec.property_trials {
            cfg.property_trials = v;
        }
        if !self.exec.allow_io_dirs.is_empty() {
            cfg.allow_io_dirs = self.exec.allow_io_dirs.clone();
        }

        if let Some(ref lx) = self.cook.latex {
            if let Some(ref v) = lx.out_dir {
                cfg.latex_out_dir = Some(v.clone());
            }
            if let Some(ref v) = lx.style {
                cfg.latex_style = Some(v.clone());
            }
            if let Some(v) = lx.bib {
                cfg.latex_bib = v;
            }
            if let Some(v) = lx.strict_camera_ready {
                cfg.latex_strict_camera_ready = v;
            }
        }

        if let Some(v) = self.lint.deny_warnings {
            cfg.deny_warnings = v;
        }
        if let Some(v) = self.lint.ascii_only {
            cfg.ascii_only = v;
        }
        if let Some(v) = self.lint.require_domain_sep {
            cfg.require_domain_sep = v;
        }
        if let Some(v) = self.lint.warn_bigo_mismatch {
            cfg.warn_bigo_mismatch = v;
        }

        if let Some(v) = self.solvers.timeout_secs {
            cfg.solver_timeout_secs = v;
        }
        if let Some(v) = self.solvers.max_memory_mib {
            cfg.solver_max_memory_mib = v;
        }
        if let Some(v) = self.solvers.cache {
            cfg.solver_cache = v;
        }

        if let Some(prof_name) = profile {
            let prof = self.profile.get(prof_name).ok_or_else(|| {
                let avail: Vec<&str> = self.profile.keys().map(|s| s.as_str()).collect();
                if avail.is_empty() {
                    format!("unknown profile `{prof_name}` (no [profile.*] sections defined in ProofOven.kitchen)")
                } else {
                    format!(
                        "unknown profile `{prof_name}` (available: {})",
                        avail.join(", ")
                    )
                }
            })?;
            cfg.profile_name = Some(prof_name.to_string());
            if let Some(ref v) = prof.level {
                crate::common::parse_level(v)?;
                cfg.level = Some(v.clone());
            }
            if let Some(ref v) = prof.entry {
                cfg.entry = Some(v.clone());
            }
            if let Some(ref v) = prof.src_dirs {
                cfg.src_dirs = v.clone();
            }
            if let Some(ref v) = prof.test_dirs {
                cfg.test_dirs = v.clone();
            }
            if let Some(v) = prof.target_bits {
                if v == 0 {
                    return Err(format!(
                        "invalid `[profile.{prof_name}].target_bits = 0` in ProofOven.kitchen: target_bits must be > 0"
                    ));
                }
                cfg.target_bits = v;
            }
            if let Some(ref v) = prof.metric {
                crate::common::parse_metric(v)?;
                cfg.metric = Some(v.clone());
            }
            if let Some(v) = prof.quantum {
                cfg.quantum = v;
            }
            if let Some(v) = prof.strict {
                cfg.strict = v;
            }
            if let Some(v) = prof.falsify_budget_secs {
                cfg.falsify_budget_secs = v;
            }
            if let Some(ref v) = prof.seed {
                cfg.seed = Some(v.as_string());
            }
            if let Some(ref v) = prof.device {
                cfg.device = Some(v.clone());
            }
            if let Some(v) = prof.threads {
                cfg.threads = v;
            }
            if let Some(v) = prof.max_steps {
                cfg.max_steps = v;
            }
            if let Some(v) = prof.property_trials {
                cfg.property_trials = v;
            }
            if let Some(ref v) = prof.allow_io_dirs {
                cfg.allow_io_dirs = v.clone();
            }
            if let Some(ref v) = prof.out_dir {
                cfg.latex_out_dir = Some(v.clone());
            }
            if let Some(ref v) = prof.style {
                cfg.latex_style = Some(v.clone());
            }
            if let Some(v) = prof.bib {
                cfg.latex_bib = v;
            }
            if let Some(v) = prof.strict_camera_ready {
                cfg.latex_strict_camera_ready = v;
            }
            if let Some(v) = prof.deny_warnings {
                cfg.deny_warnings = v;
            }
            if let Some(v) = prof.ascii_only {
                cfg.ascii_only = v;
            }
            if let Some(v) = prof.require_domain_sep {
                cfg.require_domain_sep = v;
            }
            if let Some(v) = prof.warn_bigo_mismatch {
                cfg.warn_bigo_mismatch = v;
            }
            if let Some(v) = prof.timeout_secs {
                cfg.solver_timeout_secs = v;
            }
            if let Some(v) = prof.max_memory_mib {
                cfg.solver_max_memory_mib = v;
            }
            if let Some(v) = prof.cache {
                cfg.solver_cache = v;
            }
        }

        Ok(cfg)
    }
}

#[derive(Debug, Clone)]
pub struct LoadedKitchen {
    pub path: PathBuf,
    pub dir: PathBuf,
    pub manifest: KitchenManifest,
    pub resolved: ResolvedConfig,
}

pub fn discover_kitchen(
    explicit: Option<&Path>,
    profile: Option<&str>,
) -> Result<Option<LoadedKitchen>, String> {
    let manifest_path = if let Some(p) = explicit {
        if !p.exists() {
            return Err(format!("manifest file `{}` not found", p.display()));
        }
        p.to_path_buf()
    } else {
        let mut cur = match std::env::current_dir() {
            Ok(d) => d,
            Err(_) => return Ok(None),
        };
        let mut found = None;
        loop {
            let candidate = cur.join("ProofOven.kitchen");
            if candidate.is_file() {
                found = Some(candidate);
                break;
            }
            if !cur.pop() {
                break;
            }
        }
        match found {
            Some(p) => p,
            None => {
                if let Some(prof) = profile {
                    return Err(format!(
                        "cannot apply --profile `{prof}`: no ProofOven.kitchen found in current directory or ancestors"
                    ));
                }
                return Ok(None);
            }
        }
    };

    let raw = fs::read_to_string(&manifest_path)
        .map_err(|e| format!("failed to read `{}`: {e}", manifest_path.display()))?;
    let manifest = KitchenManifest::parse_toml(&raw)?;
    let resolved = manifest.resolve(profile)?;
    let dir = manifest_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("."));
    Ok(Some(LoadedKitchen {
        path: manifest_path,
        dir,
        manifest,
        resolved,
    }))
}

pub fn resolve_entry_file(
    explicit: Option<&Path>,
    kitchen: Option<&LoadedKitchen>,
) -> Result<PathBuf, String> {
    if let Some(p) = explicit {
        return Ok(p.to_path_buf());
    }
    if let Some(k) = kitchen
        && let Some(ref entry) = k.resolved.entry
    {
        let entry_path = Path::new(entry);
        return if entry_path.is_absolute() {
            Ok(entry_path.to_path_buf())
        } else {
            Ok(k.dir.join(entry_path))
        };
    }
    Err("missing `<file>` argument and no `project.entry` set in ProofOven.kitchen".to_string())
}

pub fn resolve_dir_against_manifest(dir: &str, manifest_dir: Option<&Path>) -> PathBuf {
    let p = Path::new(dir);
    if p.is_absolute() {
        p.to_path_buf()
    } else if let Some(base) = manifest_dir {
        base.join(p)
    } else {
        p.to_path_buf()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct LockedPackage {
    pub version: String,
    pub req: String,
    pub source: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub path: Option<String>,
    pub blake3: String,
    #[serde(default)]
    pub file_count: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub license: Option<String>,
    #[serde(default)]
    pub revoked: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct LockedPack {
    pub pack: String,
    pub version: String,
    pub tier: String,
    pub status: String,
    pub binaries: Vec<String>,
    #[serde(default)]
    pub detected: BTreeMap<String, String>,
    pub blake3: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub files_blake3: Option<String>,
    pub license: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Lockfile {
    pub lock_version: u32,
    pub manifest: Option<String>,
    pub manifest_blake3: Option<String>,
    pub workspace_blake3: String,
    pub file_count: usize,
    pub files: BTreeMap<String, String>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub packages: BTreeMap<String, LockedPackage>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub packs: BTreeMap<String, LockedPack>,
}

fn should_skip_dir(name: &str) -> bool {
    matches!(
        name,
        "target" | ".git" | ".lake" | ".proofoven" | "node_modules" | "build"
    )
}

fn collect_oven_files_inner(
    dir: &Path,
    canon_root: &Path,
    visited_dirs: &mut BTreeSet<PathBuf>,
    out: &mut Vec<PathBuf>,
) -> Result<(), String> {
    if !dir.exists() {
        return Ok(());
    }
    let canon_dir = fs::canonicalize(dir)
        .map_err(|e| format!("failed to canonicalize directory `{}`: {e}", dir.display()))?;
    if !canon_dir.starts_with(canon_root) {
        return Err(format!(
            "refusing to traverse directory `{}` escaping workspace root `{}`",
            dir.display(),
            canon_root.display()
        ));
    }
    if !visited_dirs.insert(canon_dir) {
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
        let meta = fs::symlink_metadata(&p)
            .map_err(|e| format!("failed to stat `{}`: {e}", p.display()))?;
        let is_symlink = meta.file_type().is_symlink();
        if is_symlink {
            let Ok(target) = fs::canonicalize(&p) else {
                continue;
            };
            if !target.starts_with(canon_root) {
                return Err(format!(
                    "refusing to follow symlink `{}` escaping workspace root `{}`",
                    p.display(),
                    canon_root.display()
                ));
            }
            if target.is_dir() {
                let skip = p
                    .file_name()
                    .and_then(|s| s.to_str())
                    .is_some_and(should_skip_dir);
                if !skip {
                    collect_oven_files_inner(&target, canon_root, visited_dirs, out)?;
                }
            } else if target.extension().and_then(|s| s.to_str()) == Some("oven") {
                out.push(p);
            }
        } else if meta.is_dir() {
            let skip = p
                .file_name()
                .and_then(|s| s.to_str())
                .is_some_and(should_skip_dir);
            if !skip {
                collect_oven_files_inner(&p, canon_root, visited_dirs, out)?;
            }
        } else if p.extension().and_then(|s| s.to_str()) == Some("oven") {
            out.push(p);
        }
    }
    Ok(())
}

fn collect_oven_files(dir: &Path, canon_root: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let mut visited = BTreeSet::new();
    collect_oven_files_inner(dir, canon_root, &mut visited, out)
}

pub(crate) fn recompute_workspace_blake3(lock: &mut Lockfile) {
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
        if let Some(ref fb3) = pack.files_blake3 {
            hasher.update(b":files=");
            hasher.update(fb3.as_bytes());
        }
        hasher.update(b"\n");
    }
    lock.workspace_blake3 = hasher.finalize().to_hex().to_string();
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

pub fn build_lockfile(kitchen: Option<&LoadedKitchen>) -> Result<Lockfile, String> {
    let base_dir = kitchen
        .map(|k| k.dir.clone())
        .unwrap_or_else(|| std::env::current_dir().unwrap_or_else(|_| PathBuf::from(".")));

    let (manifest_name, manifest_blake3) = if let Some(k) = kitchen {
        let bytes = fs::read(&k.path)
            .map_err(|e| format!("failed to read manifest `{}`: {e}", k.path.display()))?;
        let digest = blake3::hash(&bytes).to_hex().to_string();
        let name = normalize_rel_path(&k.path, &base_dir);
        let name = if name.is_empty() {
            "ProofOven.kitchen".to_string()
        } else {
            name
        };
        (Some(name), Some(digest))
    } else {
        (None, None)
    };

    let canon_base = fs::canonicalize(&base_dir).unwrap_or_else(|_| base_dir.clone());
    let mut scan_dirs: Vec<PathBuf> = Vec::new();
    if let Some(k) = kitchen {
        for d in k.resolved.src_dirs.iter().chain(k.resolved.test_dirs.iter()) {
            let resolved = resolve_dir_against_manifest(d, Some(&k.dir));
            if !resolved.exists() {
                return Err(format!(
                    "declared directory `{d}` ({}) in ProofOven.kitchen does not exist",
                    resolved.display()
                ));
            }
            let canon_target = fs::canonicalize(&resolved).map_err(|e| {
                format!(
                    "failed to canonicalize declared directory `{}`: {e}",
                    resolved.display()
                )
            })?;
            if !canon_target.starts_with(&canon_base) {
                return Err(format!(
                    "declared directory `{d}` escapes workspace root `{}`",
                    canon_base.display()
                ));
            }
            scan_dirs.push(resolved);
        }
        if let Some(ref entry) = k.resolved.entry {
            let entry_path = resolve_dir_against_manifest(entry, Some(&k.dir));
            if !entry_path.exists() {
                return Err(format!(
                    "declared entry file `{entry}` ({}) in ProofOven.kitchen does not exist",
                    entry_path.display()
                ));
            }
            let canon_entry = fs::canonicalize(&entry_path).map_err(|e| {
                format!(
                    "failed to canonicalize declared entry `{}`: {e}",
                    entry_path.display()
                )
            })?;
            if !canon_entry.starts_with(&canon_base) {
                return Err(format!(
                    "declared entry `{entry}` escapes workspace root `{}`",
                    canon_base.display()
                ));
            }
            if entry_path.is_file() {
                scan_dirs.push(entry_path);
            }
        }
    }
    if scan_dirs.is_empty() {
        scan_dirs.push(base_dir.clone());
    }

    let mut oven_paths = Vec::new();
    for target in scan_dirs {
        if target.is_file() {
            if target.extension().and_then(|s| s.to_str()) == Some("oven") {
                oven_paths.push(target);
            }
        } else {
            collect_oven_files(&target, &canon_base, &mut oven_paths)?;
        }
    }

    let mut files: BTreeMap<String, String> = BTreeMap::new();
    for p in oven_paths {
        let bytes =
            fs::read(&p).map_err(|e| format!("failed to read `{}`: {e}", p.display()))?;
        let digest = blake3::hash(&bytes).to_hex().to_string();
        let key = normalize_rel_path(&p, &base_dir);
        files.insert(key, digest);
    }

    let mut lock = Lockfile {
        lock_version: 1,
        manifest: manifest_name,
        manifest_blake3,
        workspace_blake3: String::new(),
        file_count: files.len(),
        files,
        packages: BTreeMap::new(),
        packs: BTreeMap::new(),
    };
    recompute_workspace_blake3(&mut lock);
    Ok(lock)
}

pub fn write_lockfile(
    kitchen: Option<&LoadedKitchen>,
    out_override: Option<&Path>,
) -> Result<(PathBuf, Lockfile), String> {
    let mut lock = build_lockfile(kitchen)?;
    let out_path = if let Some(p) = out_override {
        p.to_path_buf()
    } else if let Some(k) = kitchen {
        k.dir.join("proofoven.lock")
    } else {
        PathBuf::from("proofoven.lock")
    };
    if let Some(k) = kitchen
        && out_path.is_file()
    {
        let raw = fs::read_to_string(&out_path)
            .map_err(|e| format!("failed to read existing `{}`: {e}", out_path.display()))?;
        let prev: Lockfile = toml::from_str(&raw)
            .map_err(|e| format!("failed to parse existing `{}`: {e}", out_path.display()))?;
        for (name, pkg) in prev.packages {
            if k.manifest.dependencies.contains_key(&name) {
                lock.packages.insert(name, pkg);
            }
        }
        for (name, pack) in prev.packs {
            if k.manifest.pantry.packs.contains_key(&name) {
                lock.packs.insert(name, pack);
            }
        }
        recompute_workspace_blake3(&mut lock);
    }
    if let Some(parent) = out_path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create `{}`: {e}", parent.display()))?;
    }
    let toml_out = toml::to_string_pretty(&lock)
        .map_err(|e| format!("failed to serialize proofoven.lock: {e}"))?;
    fs::write(&out_path, toml_out)
        .map_err(|e| format!("failed to write `{}`: {e}", out_path.display()))?;
    Ok((out_path, lock))
}

pub fn cmd_lock(
    kitchen: Option<&LoadedKitchen>,
    out_override: Option<&Path>,
    cfg: &crate::render::RenderConfig,
) -> i32 {
    match write_lockfile(kitchen, out_override) {
        Ok((path, lock)) => {
            if cfg.is_json() {
                cfg.print_json(&serde_json::json!({
                    "ok": true,
                    "path": path.display().to_string(),
                    "lock": lock,
                }));
            } else {
                let sec = vec![
                    format!("Lockfile   {}", cfg.bold(&path.display().to_string())),
                    format!(
                        "Workspace  {}",
                        cfg.cyan(crate::common::short_digest(&lock.workspace_blake3))
                    ),
                    format!("Manifest   {}", lock.manifest.as_deref().unwrap_or("(none)")),
                    format!("Files      {} `.oven` file(s) locked", lock.file_count),
                ];
                print!(
                    "{}",
                    crate::render::render_card(
                        "ProofOven Lock",
                        &cfg.emerald("✓ LOCKED"),
                        &[sec],
                        cfg,
                        Some((52, 211, 153))
                    )
                );
            }
            0
        }
        Err(e) => {
            crate::common::emit_io_error("lock", &e, cfg);
            1
        }
    }
}
