use proofoven_syntax::{Attr, Expr};

use super::types::{PrimitiveInfo, PrimitiveKind, PrimitiveStatus, SignatureSpec};

/// Generic fallback metadata for wildcard `std.classical.*` or `std.legacy.*` imports.
pub(super) static CLASSICAL_NAMESPACE_INFO: PrimitiveInfo = PrimitiveInfo {
    name: "std.classical",
    category: "Broken Classical Ciphers Namespace",
    status: PrimitiveStatus::Broken,
    classical_bits: "0–8 bits — BROKEN",
    quantum_bits: "0 bits — BROKEN",
    known_attacks: "Historical/educational ciphers broken by frequency analysis, Kasiski, or linear algebra",
    replacement: "AES_GCM or ChaCha20 (std.sym.AES_GCM / std.sym.ChaCha20)",
    broken_assumption: "Classical historical ciphers provide zero modern cryptographic security",
    kind: PrimitiveKind::ClassicalCipher,
    caps: &[],
    views: &[],
    signature: SignatureSpec {
        ops: &["encrypt", "decrypt"],
        key_bits: 0,
        nonce_bits: 0,
        tag_or_out_bits: 0,
    },
    classical_bits_num: 0,
    quantum_bits_num: 0,
    assumptions: &["Classical-BROKEN"],
    constant_time: false,
    runtime_backed: true,
    perf_tier: 1,
};

pub(super) static LEGACY_NAMESPACE_INFO: PrimitiveInfo = PrimitiveInfo {
    name: "std.legacy",
    category: "Broken / Deprecated Legacy Primitives Namespace",
    status: PrimitiveStatus::Broken,
    classical_bits: "Broken / Deprecated",
    quantum_bits: "Broken",
    known_attacks: "Deprecated primitives (MD5, SHA1, DES, RC4, AES_ECB, TextbookRSA, TripleDES) with known practical breaks",
    replacement: "SHA256/BLAKE3, AES_GCM/ChaCha20Poly1305, RSA_OAEP/MLKEM",
    broken_assumption: "Legacy cryptographic primitives in std.legacy have known practical attacks",
    kind: PrimitiveKind::ClassicalCipher,
    caps: &[],
    views: &[],
    signature: SignatureSpec {
        ops: &[],
        key_bits: 0,
        nonce_bits: 0,
        tag_or_out_bits: 0,
    },
    classical_bits_num: 0,
    quantum_bits_num: 0,
    assumptions: &["Legacy-BROKEN"],
    constant_time: false,
    runtime_backed: true,
    perf_tier: 1,
};

/// Check if an attribute list contains `@allow(legacy_primitive)` or `[allow(legacy_primitive)]`.
pub fn has_allow_legacy_attr(attrs: &[Attr]) -> bool {
    attrs.iter().any(attr_allows_legacy)
}

fn attr_allows_legacy(attr: &Attr) -> bool {
    if attr.name == "allow" {
        return attr.args.iter().any(|a| is_legacy_allow_arg(&a.value.node));
    }
    if attr.name.is_empty() {
        for arg in &attr.args {
            if let Expr::Call { callee, args, .. } = &arg.value.node {
                if matches!(&callee.node, Expr::Ident(s) if s == "allow")
                    && args.iter().any(|a| is_legacy_allow_arg(&a.value.node))
                {
                    return true;
                }
            }
            if is_legacy_allow_arg(&arg.value.node) {
                return true;
            }
        }
    }
    false
}

fn is_legacy_allow_arg(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(s) | Expr::Str(s) => matches!(
            s.as_str(),
            "legacy_primitive" | "legacy_primitives" | "broken_primitive" | "broken_primitives"
        ),
        _ => false,
    }
}

/// Detect file-level `@allow(legacy_primitive)` or `[allow(legacy_primitive)]`
/// appearing before `level` or `import` (or as `#![allow(legacy_primitive)]`).
pub fn file_allows_legacy_primitive(source: &str) -> bool {
    let lines: Vec<&str> = source.lines().collect();
    for (idx, raw) in lines.iter().enumerate() {
        let trimmed = raw.trim();
        if trimmed.is_empty() || trimmed.starts_with("//") {
            continue;
        }
        if trimmed.contains("#![allow(legacy_primitive")
            || trimmed.contains("#![allow(broken_primitive")
        {
            return true;
        }
        let is_allow_line = trimmed == "@allow(legacy_primitive)"
            || trimmed == "[allow(legacy_primitive)]"
            || trimmed == "@allow(broken_primitive)"
            || trimmed == "[allow(broken_primitive)]";
        if is_allow_line {
            for next_raw in &lines[idx + 1..] {
                let next = next_raw.trim();
                if next.is_empty() || next.starts_with("//") {
                    continue;
                }
                if next.starts_with("level ")
                    || next.starts_with("import ")
                    || next.starts_with("@allow(")
                    || next.starts_with("[allow(")
                {
                    return true;
                }
                break;
            }
        }
    }
    false
}
