//! Canonical qualified-name mangler (Spec 14 J.7-1).
//!
//! Maps `(module_path, scheme?, member)` tuples to deterministic, collision-free,
//! exact round-trip internal symbol identifiers (`__q__...`) and clean dotted
//! display names (`Mod.MyShift.encrypt`, `MyShift.encrypt`) for diagnostics,
//! stack traces, and LaTeX rendering.
//!
//! Also provides [`ImportMangle`] and [`mangle_imported`] to replace ad-hoc
//! `__m<hash>_` and `__s<Scheme>__<method>` prefixes across lowering, evaluation,
//! and the bytecode VM.

use serde::{Deserialize, Serialize};
use std::fmt;

/// Canonical prefix for qualified internal symbol names.
pub const QUALIFIED_PREFIX: &str = "__q__";

/// Canonical prefix for import-scoped mangled symbol names.
pub const IMPORT_PREFIX: &str = "__qi__";

/// Every declaration kind that can live inside a ProofOven module or scheme namespace.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum NamespaceMemberKind {
    Fn,
    Protocol,
    Const,
    TypeAlias,
    Struct,
    Enum,
    SBox,
    Stub,
    Module,
    Scheme,
    Alias,
}

impl NamespaceMemberKind {
    /// Stable lowercase identifier for this member kind.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Fn => "fn",
            Self::Protocol => "protocol",
            Self::Const => "const",
            Self::TypeAlias => "type",
            Self::Struct => "struct",
            Self::Enum => "enum",
            Self::SBox => "sbox",
            Self::Stub => "stub",
            Self::Module => "module",
            Self::Scheme => "scheme",
            Self::Alias => "alias",
        }
    }
}

impl fmt::Display for NamespaceMemberKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Canonical structured path of a declaration or member inside modules and/or a scheme.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct QualifiedName {
    pub module_path: Vec<String>,
    pub scheme: Option<String>,
    pub member: String,
}

impl QualifiedName {
    /// Construct a qualified name from explicit module path, optional scheme, and member name.
    pub fn new(
        module_path: Vec<String>,
        scheme: Option<String>,
        member: impl Into<String>,
    ) -> Self {
        Self {
            module_path,
            scheme,
            member: member.into(),
        }
    }

    /// Construct a top-level (unqualified) symbol name.
    pub fn top_level(member: impl Into<String>) -> Self {
        Self {
            module_path: Vec::new(),
            scheme: None,
            member: member.into(),
        }
    }

    /// Construct a symbol qualified by one or more module segments.
    pub fn in_module(module_path: Vec<String>, member: impl Into<String>) -> Self {
        Self {
            module_path,
            scheme: None,
            member: member.into(),
        }
    }

    /// Construct a member directly inside a top-level scheme.
    pub fn in_scheme(scheme: impl Into<String>, member: impl Into<String>) -> Self {
        Self {
            module_path: Vec::new(),
            scheme: Some(scheme.into()),
            member: member.into(),
        }
    }

    /// Construct a member inside a scheme nested within one or more modules.
    pub fn in_module_scheme(
        module_path: Vec<String>,
        scheme: impl Into<String>,
        member: impl Into<String>,
    ) -> Self {
        Self {
            module_path,
            scheme: Some(scheme.into()),
            member: member.into(),
        }
    }

    /// Return a new `QualifiedName` with an outer module segment prepended to `module_path`.
    pub fn with_module_prefix(&self, module: impl Into<String>) -> Self {
        let mut path = Vec::with_capacity(self.module_path.len() + 1);
        path.push(module.into());
        path.extend(self.module_path.iter().cloned());
        Self {
            module_path: path,
            scheme: self.scheme.clone(),
            member: self.member.clone(),
        }
    }

    /// Returns `true` if this name has no enclosing module path and no enclosing scheme.
    pub fn is_top_level(&self) -> bool {
        self.module_path.is_empty() && self.scheme.is_none()
    }

    /// Deterministic, collision-free, exact-inverse internal symbol name.
    ///
    /// Grammar (byte-length-prefixed segments guarantee injectivity even when
    /// identifiers contain arbitrary underscores, double underscores, or digits):
    ///
    /// ```text
    /// internal := "__q__" ( "m" <len> "_" <mod> "__" )* ( "s" <len> "_" <scheme> "__" )? <len> "_" <member>
    /// ```
    ///
    /// Examples:
    /// - `Mod.MyShift.encrypt` -> `__q__m3_Mod__s7_MyShift__7_encrypt`
    /// - `MyShift.encrypt`     -> `__q__s7_MyShift__7_encrypt`
    /// - `A_B.c`               -> `__q__m3_A_B__1_c`
    /// - `A.B_c`               -> `__q__m1_A__3_B_c`
    pub fn internal_name(&self) -> String {
        let mut cap = QUALIFIED_PREFIX.len() + self.member.len() + 8;
        for m in &self.module_path {
            cap += m.len() + 8;
        }
        if let Some(s) = &self.scheme {
            cap += s.len() + 8;
        }

        let mut out = String::with_capacity(cap);
        out.push_str(QUALIFIED_PREFIX);
        for m in &self.module_path {
            out.push('m');
            push_len_prefixed(&mut out, m);
            out.push_str("__");
        }
        if let Some(s) = &self.scheme {
            out.push('s');
            push_len_prefixed(&mut out, s);
            out.push_str("__");
        }
        push_len_prefixed(&mut out, &self.member);
        out
    }

    /// Clean dotted display name (e.g. `Mod.MyShift.encrypt`, `MyShift.encrypt`, or `encrypt`)
    /// for diagnostics, stack traces, and LaTeX output.
    pub fn display_name(&self) -> String {
        let mut parts: Vec<&str> = Vec::with_capacity(
            self.module_path.len() + usize::from(self.scheme.is_some()) + 1,
        );
        for m in &self.module_path {
            parts.push(m.as_str());
        }
        if let Some(s) = &self.scheme {
            parts.push(s.as_str());
        }
        parts.push(self.member.as_str());
        parts.join(".")
    }

    /// Exact round-trip inverse of [`QualifiedName::internal_name`].
    ///
    /// Rejects non-canonical encodings (leading-zero lengths, out-of-order
    /// module/scheme segments, duplicate scheme segments, truncated UTF-8
    /// boundaries, or trailing bytes).
    pub fn parse_internal(internal: &str) -> Option<QualifiedName> {
        let mut rest = internal.strip_prefix(QUALIFIED_PREFIX)?;
        let mut module_path = Vec::new();
        let mut scheme: Option<String> = None;

        loop {
            match rest.as_bytes().first().copied()? {
                b'm' if scheme.is_none() => {
                    let (seg, after) = parse_len_prefixed(&rest[1..])?;
                    rest = after.strip_prefix("__")?;
                    module_path.push(seg.to_string());
                }
                b's' if scheme.is_none() => {
                    let (seg, after) = parse_len_prefixed(&rest[1..])?;
                    rest = after.strip_prefix("__")?;
                    scheme = Some(seg.to_string());
                }
                b'0'..=b'9' => {
                    let (seg, after) = parse_len_prefixed(rest)?;
                    if !after.is_empty() {
                        return None;
                    }
                    return Some(QualifiedName {
                        module_path,
                        scheme,
                        member: seg.to_string(),
                    });
                }
                _ => return None,
            }
        }
    }
}

impl fmt::Display for QualifiedName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.display_name())
    }
}

/// Helper for mangling symbols imported from another `.oven` file, replacing
/// ad-hoc `__m<hash>_` and `__s<Scheme>__<method>` string concatenation.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct ImportMangle {
    pub file_digest_prefix: String,
}

impl ImportMangle {
    /// Construct an `ImportMangle` from an explicit file digest prefix (e.g. 16 hex chars).
    pub fn new(file_digest_prefix: impl Into<String>) -> Self {
        Self {
            file_digest_prefix: file_digest_prefix.into(),
        }
    }

    /// Derive a deterministic 16-hex-character BLAKE3 prefix from a canonical file path string.
    pub fn from_canonical_path(canonical_path: &str) -> Self {
        let hash = blake3::hash(canonical_path.as_bytes()).to_hex();
        Self {
            file_digest_prefix: hash.as_str()[..16].to_string(),
        }
    }

    /// Borrow the file digest prefix.
    pub fn file_digest_prefix(&self) -> &str {
        &self.file_digest_prefix
    }

    /// Mangle a bare or already-qualified symbol name under this import scope.
    pub fn mangle(&self, name: &str) -> String {
        mangle_imported(&self.file_digest_prefix, name)
    }

    /// Mangle a [`QualifiedName`] under this import scope.
    pub fn mangle_qualified(&self, qname: &QualifiedName) -> String {
        mangle_imported(&self.file_digest_prefix, &qname.internal_name())
    }

    /// Mangle `name` only if it does not already carry an import mangling prefix.
    pub fn mangle_if_unmangled(&self, name: &str) -> String {
        if is_import_mangled(name) {
            name.to_string()
        } else {
            self.mangle(name)
        }
    }

    /// Exact inverse of [`mangle_imported`], returning `(file_digest_prefix, inner_name)`.
    pub fn parse_imported(internal: &str) -> Option<(String, String)> {
        parse_imported(internal)
    }
}

/// Produce a collision-free, reversible imported symbol name scoped to `file_digest_prefix`.
///
/// Format: `__qi__<prefix_len>_<file_digest_prefix>__<name_len>_<name>`.
/// Accepts either bare identifiers (`encrypt`) or already-qualified internal names
/// (`__q__s7_MyShift__7_encrypt`).
pub fn mangle_imported(file_digest_prefix: &str, name: &str) -> String {
    let mut out = String::with_capacity(
        IMPORT_PREFIX.len() + file_digest_prefix.len() + name.len() + 16,
    );
    out.push_str(IMPORT_PREFIX);
    push_len_prefixed(&mut out, file_digest_prefix);
    out.push_str("__");
    push_len_prefixed(&mut out, name);
    out
}

/// Exact inverse of [`mangle_imported`], returning `(file_digest_prefix, inner_name)`.
pub fn parse_imported(internal: &str) -> Option<(String, String)> {
    let (prefix, inner) = parse_imported_borrowed(internal)?;
    Some((prefix.to_string(), inner.to_string()))
}

/// Returns `true` if `name` carries either a canonical `__qi__` or legacy `__m<hex>_` import prefix.
pub fn is_import_mangled(name: &str) -> bool {
    parse_imported_borrowed(name).is_some() || strip_legacy_import_prefix(name).is_some()
}

/// Returns `true` if `name` is any canonical (`__q__`, `__qi__`) or legacy (`__m<hex>_`,
/// `__s<Scheme>__<member>`) internal mangled identifier.
pub fn is_internal_name(name: &str) -> bool {
    QualifiedName::parse_internal(name).is_some()
        || is_import_mangled(name)
        || parse_legacy_scheme_name(name).is_some()
}

/// Convert any internal symbol name (canonical `__q__...`, imported `__qi__...`,
/// legacy `__m<hex>_...`, or legacy `__s<Scheme>__<member>`) into a clean
/// user-facing dotted display name. Plain identifiers are returned unchanged.
pub fn display_from_any_internal(name: &str) -> String {
    let mut current = name;
    loop {
        if let Some((_, inner)) = parse_imported_borrowed(current) {
            current = inner;
            continue;
        }
        if let Some(qn) = QualifiedName::parse_internal(current) {
            return qn.display_name();
        }
        if let Some(rest) = strip_legacy_import_prefix(current) {
            current = rest;
            continue;
        }
        if let Some((scheme, member)) = parse_legacy_scheme_name(current) {
            return format!("{scheme}.{member}");
        }
        return current.to_string();
    }
}

fn push_len_prefixed(out: &mut String, seg: &str) {
    use std::fmt::Write;
    let _ = write!(out, "{}_{}", seg.len(), seg);
}

fn parse_len_prefixed(input: &str) -> Option<(&str, &str)> {
    let underscore_idx = input.find('_')?;
    if underscore_idx == 0 {
        return None;
    }
    let len_str = &input[..underscore_idx];
    let bytes = len_str.as_bytes();
    if !bytes.iter().all(|b| b.is_ascii_digit()) {
        return None;
    }
    // Reject non-canonical leading zeros (e.g. "03"), while allowing "0".
    if bytes.len() > 1 && bytes[0] == b'0' {
        return None;
    }
    let len: usize = len_str.parse().ok()?;
    let body = &input[underscore_idx + 1..];
    if len > body.len() || !body.is_char_boundary(len) {
        return None;
    }
    Some((&body[..len], &body[len..]))
}

fn parse_imported_borrowed(internal: &str) -> Option<(&str, &str)> {
    let rest = internal.strip_prefix(IMPORT_PREFIX)?;
    let (prefix, after_prefix) = parse_len_prefixed(rest)?;
    let rest2 = after_prefix.strip_prefix("__")?;
    let (inner, trailing) = parse_len_prefixed(rest2)?;
    if !trailing.is_empty() {
        return None;
    }
    Some((prefix, inner))
}

fn strip_legacy_import_prefix(name: &str) -> Option<&str> {
    let rest = name.strip_prefix("__m")?;
    let underscore_idx = rest.find('_')?;
    // Real legacy import prefixes carry 8- or 16-hex-char digests; short names
    // like `__mac_tag` or `__m0_helper` are valid user identifiers.
    if !matches!(underscore_idx, 8 | 16) {
        return None;
    }
    let hex = &rest[..underscore_idx];
    if !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    let tail = &rest[underscore_idx + 1..];
    if tail.is_empty() {
        return None;
    }
    Some(tail)
}

fn parse_legacy_scheme_name(name: &str) -> Option<(&str, &str)> {
    let rest = name.strip_prefix("__s")?;
    let sep_idx = rest.find("__")?;
    let scheme = &rest[..sep_idx];
    let member = &rest[sep_idx + 2..];
    // Legacy scheme names are PascalCase (`__sMyShift__encrypt`), avoiding
    // collisions with snake_case user identifiers such as `__secret__key`.
    if scheme.is_empty()
        || !scheme.as_bytes()[0].is_ascii_uppercase()
        || member.is_empty()
    {
        return None;
    }
    Some((scheme, member))
}
