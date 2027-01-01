use crate::replay::ReplayVerification;
use crate::status::ParsedEngineReport;
use std::path::{Path, PathBuf};

fn create_private_dir(path: &Path) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::{DirBuilderExt, PermissionsExt};
        let mut builder = std::fs::DirBuilder::new();
        builder.recursive(true).mode(0o700);
        match builder.create(path) {
            Ok(()) => {}
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
            Err(e) => return Err(e),
        }
        let meta = std::fs::symlink_metadata(path)?;
        if meta.file_type().is_symlink() || !meta.is_dir() {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                "bug bundle path is not a regular directory",
            ));
        }
        std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o700))?;
        Ok(())
    }
    #[cfg(not(unix))]
    {
        std::fs::create_dir_all(path)
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn write_bug_bundle(
    bundle_root: Option<&Path>,
    prefix: &str,
    digest: &str,
    oven_source: &str,
    spthy_source: &str,
    pv_source: &str,
    tamarin_report: Option<&ParsedEngineReport>,
    proverif_report: Option<&ParsedEngineReport>,
    replays: &[ReplayVerification],
    notes: &[String],
) -> Option<PathBuf> {
    // Opus:RT-6-4: write bug bundles into a private user-scoped 0700 directory (pid-scoped
    // default under temp_dir, never predictable world-readable `/tmp/proofoven_bug_bundles`).
    let base_dir = bundle_root.map(PathBuf::from).unwrap_or_else(|| {
        std::env::temp_dir().join(format!("proofoven_bug_bundles_{}", std::process::id()))
    });
    let short_hash = &digest[..12.min(digest.len())];
    let dir = base_dir.join(format!("{prefix}_{short_hash}"));
    if create_private_dir(&base_dir).is_err() || create_private_dir(&dir).is_err() {
        return None;
    }
    let _ = std::fs::write(dir.join("source.oven"), oven_source);
    if !spthy_source.is_empty() {
        let _ = std::fs::write(dir.join("model.spthy"), spthy_source);
    }
    if !pv_source.is_empty() {
        let _ = std::fs::write(dir.join("model.pv"), pv_source);
    }
    if let Some(tr) = tamarin_report {
        if let Ok(json) = serde_json::to_string_pretty(tr) {
            let _ = std::fs::write(dir.join("tamarin_report.json"), json);
        }
    }
    if let Some(pr) = proverif_report {
        if let Ok(json) = serde_json::to_string_pretty(pr) {
            let _ = std::fs::write(dir.join("proverif_report.json"), json);
        }
    }
    let meta = serde_json::json!({
        "kind": prefix,
        "model_digest": digest,
        "notes": notes,
        "replays": replays,
        "tamarin_version": tamarin_report.and_then(|r| r.version.clone()),
        "proverif_version": proverif_report.and_then(|r| r.version.clone()),
    });
    if let Ok(json) = serde_json::to_string_pretty(&meta) {
        let _ = std::fs::write(dir.join("metadata.json"), json);
    }
    Some(dir)
}
