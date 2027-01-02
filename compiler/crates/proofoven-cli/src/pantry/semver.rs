use std::cmp::Ordering;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct SemVer {
    major: u64,
    minor: u64,
    patch: u64,
    pre: Option<String>,
}

fn compare_prerelease(a: &str, b: &str) -> Ordering {
    let mut ai = a.split('.');
    let mut bi = b.split('.');
    loop {
        match (ai.next(), bi.next()) {
            (None, None) => return Ordering::Equal,
            (None, Some(_)) => return Ordering::Less,
            (Some(_), None) => return Ordering::Greater,
            (Some(pa), Some(pb)) => {
                if pa == pb {
                    continue;
                }
                let a_num = !pa.is_empty() && pa.bytes().all(|c| c.is_ascii_digit());
                let b_num = !pb.is_empty() && pb.bytes().all(|c| c.is_ascii_digit());
                let ord = match (a_num, b_num) {
                    (true, true) => match (pa.parse::<u128>(), pb.parse::<u128>()) {
                        (Ok(na), Ok(nb)) => na.cmp(&nb),
                        _ => pa.len().cmp(&pb.len()).then_with(|| pa.cmp(pb)),
                    },
                    // SemVer 2.0: numeric identifiers have lower precedence than non-numeric.
                    (true, false) => Ordering::Less,
                    (false, true) => Ordering::Greater,
                    (false, false) => pa.cmp(pb),
                };
                if ord != Ordering::Equal {
                    return ord;
                }
            }
        }
    }
}

impl Ord for SemVer {
    fn cmp(&self, other: &Self) -> Ordering {
        (self.major, self.minor, self.patch)
            .cmp(&(other.major, other.minor, other.patch))
            .then_with(|| match (&self.pre, &other.pre) {
                (None, None) => Ordering::Equal,
                // SemVer 2.0: pre-release has lower precedence than normal release.
                (Some(_), None) => Ordering::Less,
                (None, Some(_)) => Ordering::Greater,
                (Some(a), Some(b)) => compare_prerelease(a, b),
            })
    }
}

impl PartialOrd for SemVer {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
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

pub(super) fn satisfies_sec_semver(req: &str, candidate: &SemVer) -> Result<bool, String> {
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
    if name.len() > 64 {
        return Err(format!("package name `{name}` exceeds 64 characters"));
    }
    if name.contains("..") || name.contains('/') || name.contains('\\') || name.starts_with('.') {
        return Err(format!(
            "invalid package name `{name}` (path separators, leading `.`, and `..` are forbidden)"
        ));
    }
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return Err("package name cannot be empty".to_string());
    };
    if !first.is_ascii_alphanumeric() {
        return Err(format!(
            "invalid package name `{name}` (must start with an ASCII letter or digit)"
        ));
    }
    let valid = chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.'));
    if !valid {
        return Err(format!(
            "invalid package name `{name}` (allowed: ASCII letters, digits, `-`, `_`, `.`)"
        ));
    }
    Ok(())
}
