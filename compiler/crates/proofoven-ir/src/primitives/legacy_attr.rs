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

/// Strip `//` line comments and `/* ... */` block comments outside quoted strings.
fn strip_comments_by_line(source: &str) -> Vec<String> {
    let mut lines = Vec::new();
    let mut cur = String::new();
    let bytes = source.as_bytes();
    let mut i = 0usize;
    let mut in_block = false;
    let mut in_str = false;
    while i < bytes.len() {
        let b = bytes[i];
        if in_block {
            if b == b'*' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                in_block = false;
                i += 2;
            } else {
                if b == b'\n' {
                    lines.push(std::mem::take(&mut cur));
                }
                i += 1;
            }
            continue;
        }
        if in_str {
            if b == b'\\' && i + 1 < bytes.len() {
                if let Some(ch) = source[i..].chars().next() {
                    i += ch.len_utf8();
                }
                if let Some(ch2) = source[i..].chars().next() {
                    i += ch2.len_utf8();
                }
                continue;
            }
            if b == b'"' {
                in_str = false;
                cur.push('"');
                i += 1;
                continue;
            }
            if let Some(ch) = source[i..].chars().next() {
                i += ch.len_utf8();
            } else {
                break;
            }
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            in_block = true;
            i += 2;
            continue;
        }
        if b == b'"' {
            in_str = true;
            cur.push('"');
            i += 1;
            continue;
        }
        if b == b'\n' {
            lines.push(std::mem::take(&mut cur));
            i += 1;
            continue;
        }
        if let Some(ch) = source[i..].chars().next() {
            cur.push(ch);
            i += ch.len_utf8();
        } else {
            break;
        }
    }
    if !cur.is_empty() {
        lines.push(cur);
    }
    lines
}

fn is_legacy_allow_tag(tag: &str) -> bool {
    matches!(
        tag,
        "legacy_primitive" | "legacy_primitives" | "broken_primitive" | "broken_primitives"
    )
}

/// Detect file-level `@allow(legacy_primitive)` or `[allow(legacy_primitive)]`
/// appearing strictly before `level` or `import` (or a standalone `#![allow(legacy_primitive)]`
/// directive outside comments and strings).
pub fn file_allows_legacy_primitive(source: &str) -> bool {
    // 1. Standalone `#![allow(legacy_primitive)]` outside comments/strings (exact directive only).
    for line in strip_comments_by_line(source) {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if matches!(
            trimmed,
            "#![allow(legacy_primitive)]"
                | "#![allow(legacy_primitives)]"
                | "#![allow(broken_primitive)]"
                | "#![allow(broken_primitives)]"
        ) {
            return true;
        }
    }

    // 2. Tokenized file-header `@allow(...)` / `[allow(...)]` before `level` or `import`.
    let Ok(tokens) = proofoven_syntax::lexer::tokenize(source) else {
        return false;
    };
    use proofoven_syntax::lexer::TokenKind;
    let mut i = 0usize;
    let mut found_allow = false;
    while i < tokens.len() {
        match &tokens[i].kind {
            TokenKind::Newline | TokenKind::Semicolon => {
                i += 1;
            }
            TokenKind::At
                if matches!(tokens.get(i + 1).map(|t| &t.kind), Some(TokenKind::Ident(s)) if s == "allow")
                    && matches!(tokens.get(i + 2).map(|t| &t.kind), Some(TokenKind::LParen)) =>
            {
                let mut j = i + 3;
                let mut matched = false;
                while j < tokens.len() {
                    match &tokens[j].kind {
                        TokenKind::RParen => break,
                        TokenKind::Ident(tag) | TokenKind::Str(tag)
                            if is_legacy_allow_tag(tag) =>
                        {
                            matched = true;
                        }
                        TokenKind::Comma => {}
                        _ => {
                            matched = false;
                            while j < tokens.len() && !matches!(tokens[j].kind, TokenKind::RParen) {
                                j += 1;
                            }
                            break;
                        }
                    }
                    j += 1;
                }
                if matched && matches!(tokens.get(j).map(|t| &t.kind), Some(TokenKind::RParen)) {
                    found_allow = true;
                }
                i = j.saturating_add(1);
            }
            TokenKind::LBracket
                if matches!(tokens.get(i + 1).map(|t| &t.kind), Some(TokenKind::Ident(s)) if s == "allow")
                    && matches!(tokens.get(i + 2).map(|t| &t.kind), Some(TokenKind::LParen)) =>
            {
                let mut j = i + 3;
                let mut matched = false;
                while j < tokens.len() {
                    match &tokens[j].kind {
                        TokenKind::RParen => break,
                        TokenKind::Ident(tag) | TokenKind::Str(tag)
                            if is_legacy_allow_tag(tag) =>
                        {
                            matched = true;
                        }
                        TokenKind::Comma => {}
                        _ => {
                            matched = false;
                            while j < tokens.len() && !matches!(tokens[j].kind, TokenKind::RParen) {
                                j += 1;
                            }
                            break;
                        }
                    }
                    j += 1;
                }
                if matched
                    && matches!(tokens.get(j).map(|t| &t.kind), Some(TokenKind::RParen))
                    && matches!(tokens.get(j + 1).map(|t| &t.kind), Some(TokenKind::RBracket))
                {
                    found_allow = true;
                }
                i = j.saturating_add(2);
            }
            TokenKind::Import => {
                return found_allow;
            }
            TokenKind::Ident(kw) if kw == "level" => {
                return found_allow;
            }
            _ => break,
        }
    }
    false
}
