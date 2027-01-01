#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct SemVer {
    major: u64,
    minor: u64,
    patch: u64,
    pre: Option<String>,
}

pub(super) fn parse_semver(raw: &str) -> Result<SemVer, String> {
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

pub(super) fn resolve_sec_semver(req: &str, catalog_latest: Option<&str>) -> Result<String, String> {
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

pub(super) fn is_revoked_version(ver: &str) -> bool {
    let lower = ver.to_ascii_lowercase();
    lower.contains("revoked") || lower.contains("yanked")
}

pub(super) fn validate_package_name(name: &str) -> Result<(), String> {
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
