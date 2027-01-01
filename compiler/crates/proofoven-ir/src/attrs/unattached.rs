use std::collections::BTreeSet;

use proofoven_syntax::lexer::{tokenize, TokenKind};
use proofoven_syntax::Span;

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};

use super::registry::{is_valid_allow_tag, ALLOWED_ALLOW_TAGS};
use super::validate::emit_unknown_allow_tag;

// ---------------------------------------------------------------------------
// File/const-level unattached `@allow(...)` / `[allow(...)]` validation
// ---------------------------------------------------------------------------

/// `TopDecl::Level`, `TopDecl::Import`, `TopDecl::Const`, `TopDecl::SecParam`, and
/// `TopDecl::TypeAlias` accept leading `@allow(...)` / `[allow(...)]` in the parser
/// without storing `attrs` on those AST variants. Validate any unattached `@allow(...)`
/// or `[allow(...)]` directly from the token stream so `@allow(does_not_exist)` is
/// never silently accepted before `level`, `import`, or `const`.
pub(super) fn validate_unattached_allow_attrs(
    source: &str,
    seen_spans: &BTreeSet<(usize, usize)>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    if source.is_empty() {
        return;
    }
    let Ok(tokens) = tokenize(source) else {
        return;
    };

    let mut i = 0usize;
    while i < tokens.len() {
        let is_decl_boundary = i == 0
            || matches!(
                tokens[i - 1].kind,
                TokenKind::Newline
                    | TokenKind::Indent
                    | TokenKind::Dedent
                    | TokenKind::Semicolon
                    | TokenKind::RParen
                    | TokenKind::RBracket
            );

        // Form 1: `@allow(...)` or bare `@allow`
        if matches!(tokens[i].kind, TokenKind::At)
            && matches!(&tokens.get(i + 1).map(|t| &t.kind), Some(TokenKind::Ident(s)) if s == "allow")
        {
            let start_span = tokens[i].span;
            if matches!(tokens.get(i + 2).map(|t| &t.kind), Some(TokenKind::LParen)) {
                if let Some(close_idx) = find_matching_delim(&tokens, i + 2, TokenKind::LParen, TokenKind::RParen) {
                    let full_span = start_span.merge(tokens[close_idx].span);
                    if !span_overlaps_seen(full_span, seen_spans) {
                        validate_allow_token_slice(&tokens[i + 3..close_idx], full_span, diags);
                    }
                    i = close_idx + 1;
                    continue;
                }
            } else {
                let full_span = start_span.merge(tokens[i + 1].span);
                if !span_overlaps_seen(full_span, seen_spans) {
                    validate_allow_token_slice(&[], full_span, diags);
                }
                i += 2;
                continue;
            }
        }

        // Form 2: `[allow(...)]` at declaration boundary
        if is_decl_boundary
            && matches!(tokens[i].kind, TokenKind::LBracket)
            && matches!(&tokens.get(i + 1).map(|t| &t.kind), Some(TokenKind::Ident(s)) if s == "allow")
            && matches!(tokens.get(i + 2).map(|t| &t.kind), Some(TokenKind::LParen))
        {
            if let Some(close_paren) =
                find_matching_delim(&tokens, i + 2, TokenKind::LParen, TokenKind::RParen)
            {
                if matches!(
                    tokens.get(close_paren + 1).map(|t| &t.kind),
                    Some(TokenKind::RBracket)
                ) {
                    let bracket_span = tokens[i].span.merge(tokens[close_paren + 1].span);
                    let inner_span = tokens[i + 1].span.merge(tokens[close_paren].span);
                    if !span_overlaps_seen(bracket_span, seen_spans)
                        && !span_overlaps_seen(inner_span, seen_spans)
                        && followed_by_unattached_decl(&tokens, close_paren + 2)
                    {
                        validate_allow_token_slice(
                            &tokens[i + 3..close_paren],
                            inner_span,
                            diags,
                        );
                    }
                    i = close_paren + 2;
                    continue;
                }
            }
        }

        i += 1;
    }
}

fn followed_by_unattached_decl(tokens: &[proofoven_syntax::lexer::Token], mut idx: usize) -> bool {
    while idx < tokens.len() {
        match &tokens[idx].kind {
            TokenKind::Newline | TokenKind::Semicolon => idx += 1,
            TokenKind::Import | TokenKind::At | TokenKind::LBracket => return true,
            TokenKind::Ident(kw) => {
                return matches!(
                    kw.as_str(),
                    "level" | "const" | "field" | "secparam" | "type"
                );
            }
            _ => return false,
        }
    }
    false
}

fn find_matching_delim(
    tokens: &[proofoven_syntax::lexer::Token],
    open_idx: usize,
    open: TokenKind,
    close: TokenKind,
) -> Option<usize> {
    let open_disc = std::mem::discriminant(&open);
    let close_disc = std::mem::discriminant(&close);
    let mut depth = 0usize;
    for (offset, tok) in tokens[open_idx..].iter().enumerate() {
        let d = std::mem::discriminant(&tok.kind);
        if d == open_disc {
            depth += 1;
        } else if d == close_disc {
            depth -= 1;
            if depth == 0 {
                return Some(open_idx + offset);
            }
        }
    }
    None
}

fn span_overlaps_seen(span: Span, seen: &BTreeSet<(usize, usize)>) -> bool {
    seen.iter()
        .any(|&(s, e)| s <= span.end && span.start <= e && (s != e || span.start != span.end))
}

fn validate_allow_token_slice(
    inner: &[proofoven_syntax::lexer::Token],
    attr_span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    if inner.is_empty() {
        diags.push(
            DiagnosticEnvelope::error(
                "E_ATTR_INVALID_ARG",
                OvenVerdict::Raw,
                attr_span,
                "@allow(...) requires at least one allow tag",
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!("Valid @allow tags: {}.", ALLOWED_ALLOW_TAGS.join(", "))),
        );
        return;
    }

    // Split by top-level commas.
    let mut depth = 0usize;
    let mut start = 0usize;
    let mut chunks = Vec::new();
    for (idx, tok) in inner.iter().enumerate() {
        match tok.kind {
            TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth += 1,
            TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                depth = depth.saturating_sub(1);
            }
            TokenKind::Comma if depth == 0 => {
                chunks.push(&inner[start..idx]);
                start = idx + 1;
            }
            _ => {}
        }
    }
    if start < inner.len() {
        chunks.push(&inner[start..]);
    }

    for chunk in chunks {
        if chunk.len() == 1 {
            match &chunk[0].kind {
                TokenKind::Ident(tag) | TokenKind::Str(tag) => {
                    if !is_valid_allow_tag(tag) {
                        emit_unknown_allow_tag(tag, chunk[0].span, diags);
                    }
                    continue;
                }
                _ => {}
            }
        }
        let sp = chunk
            .first()
            .zip(chunk.last())
            .map(|(a, b)| a.span.merge(b.span))
            .unwrap_or(attr_span);
        diags.push(
            DiagnosticEnvelope::error(
                "E_ATTR_INVALID_ARG",
                OvenVerdict::Raw,
                sp,
                "@allow(...) expects an identifier tag from the closed allow-tag set",
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!("Valid @allow tags: {}.", ALLOWED_ALLOW_TAGS.join(", "))),
        );
    }
}
