use proofoven_syntax::{CallArg, Expr};

use super::types::ModelError;

/// Reserved keywords/identifiers across Tamarin, ProVerif, and ProofOven's
/// generated backends that must never appear unprefixed as generated identifiers
/// (prevents translator injection and internal-name collisions).
const RESERVED_KEYWORDS: &[&str] = &[
    // ProofOven generated internal identifiers / channels
    "secret",
    "c",
    "ov_net_ch",
    "self_h",
    "peer_h",
    "sk_self",
    "pk_peer",
    "dishi",
    "ski",
    "g2b",
    "pktable",
    // Tamarin
    "theory",
    "begin",
    "end",
    "builtins",
    "functions",
    "equations",
    "rule",
    "lemma",
    "difflemma",
    "restriction",
    "axiom",
    "predicates",
    "tactic",
    "process",
    "export",
    "let",
    "in",
    "out",
    "new",
    "if",
    "then",
    "else",
    "event",
    "insert",
    "lookup",
    "delete",
    "lock",
    "unlock",
    "all",
    "ex",
    "exists",
    "not",
    "last",
    "diff",
    "fr",
    "ku",
    "kd",
    "k",
    // ProVerif
    "free",
    "fun",
    "reduc",
    "equation",
    "forall",
    "query",
    "noninterf",
    "weaksecret",
    "choice",
    "channel",
    "bitstring",
    "host",
    "skey",
    "pkey",
    "exponent",
    "bool",
    "nat",
    "table",
    "get",
    "suchthat",
    "phase",
    "sync",
    "set",
    "param",
    "type",
    "const",
    "true",
    "false",
    "otherwise",
    "attacker",
    "mess",
    "inj",
    "pk",
    "sk",
    "aenc",
    "adec",
    "senc",
    "sdec",
    "h",
    "hash",
    "hmac",
    "sign",
    "checksign",
    "exp",
    "g",
    "pair",
    "fst",
    "snd",
    "xor",
    "zero",
    "one",
];

/// Strictly validate and sanitize an identifier destined for `.spthy` / `.pv`.
///
/// Rejects any non-`[A-Za-z0-9_]` characters (quotes, newlines, comment tokens,
/// parens, semicolons, colons, whitespace) so crafted `.oven` identifiers cannot
/// inject raw Tamarin/ProVerif syntax.
///
/// Uses four pairwise-disjoint prefix namespaces so the mapping is
/// mathematically injective on all valid inputs:
/// - Leading ASCII digit -> `ov_d_{raw}`
/// - Leading `ov_` (case-insensitive) -> `ov_u_{raw}`
/// - Reserved keyword (case-insensitive) -> `ov_k_{raw}`
/// - Otherwise -> `{raw}`
pub fn sanitize_ident(raw: &str) -> Result<String, ModelError> {
    if raw.is_empty() {
        return Err(ModelError::UnsafeIdentifier {
            raw: raw.to_string(),
            reason: "empty identifier".to_string(),
        });
    }
    if !raw
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err(ModelError::UnsafeIdentifier {
            raw: raw.to_string(),
            reason: "contains characters outside ASCII [A-Za-z0-9_]".to_string(),
        });
    }
    if raw.as_bytes()[0].is_ascii_digit() {
        return Ok(format!("ov_d_{raw}"));
    }
    let lower = raw.to_ascii_lowercase();
    if lower.starts_with("ov_") {
        return Ok(format!("ov_u_{raw}"));
    }
    if RESERVED_KEYWORDS.contains(&lower.as_str()) {
        return Ok(format!("ov_k_{raw}"));
    }
    Ok(raw.to_string())
}

/// Resolve positional and named call arguments for a supported symbolic
/// primitive into canonical parameter order.
///
/// Delegates to [`proofoven_ir::call_schema::resolve_call_args`] so all
/// ProofOven analyzers share a single canonical parameter schema.
pub fn resolve_call_args<'a>(fname: &str, args: &'a [CallArg]) -> Result<Vec<&'a Expr>, ModelError> {
    proofoven_ir::call_schema::resolve_call_args(fname, args)
        .map_err(ModelError::UnsupportedConstruct)
}

/// Convert an arbitrary string constant into a strictly safe alphanumeric tag
/// (`str_<blake3_8>`), preventing comment/quote/axiom injection from string literals.
pub fn escape_string_tag(raw: &str) -> String {
    if !raw.is_empty()
        && raw.len() <= 16
        && raw
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && !RESERVED_KEYWORDS.contains(&raw.to_ascii_lowercase().as_str())
    {
        return format!("c_{raw}");
    }
    let h = blake3::hash(raw.as_bytes()).to_hex();
    format!("str_{}", &h[..10])
}
