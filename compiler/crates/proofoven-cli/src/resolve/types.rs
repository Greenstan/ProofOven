use proofoven_ir::{DiagnosticEnvelope, ResolveOutcome, ResolveQuery};
use proofoven_syntax::{Level, Span};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// Concrete counterexample recorded when a runtime-backed candidate violates a behavioral `law`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LawRejection {
    pub candidate: String,
    pub law_name: String,
    pub trial: usize,
    pub inputs: BTreeMap<String, String>,
    pub reason: String,
}

/// Deterministic per-stub resolution record shared identically by `oven resolve --format json` and WASM.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResolvedStubJson {
    pub stub_name: String,
    pub query: ResolveQuery,
    pub outcome: ResolveOutcome,
    pub law_rejections: Vec<LawRejection>,
    pub using_flag: Option<String>,
}

/// Deterministic program-level resolution report shared identically by native CLI & WASM.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ResolveJsonReport {
    pub ok: bool,
    pub level: String,
    pub allow_legacy: bool,
    pub quantum: bool,
    pub entries: Vec<ResolvedStubJson>,
    pub emit_using: Vec<String>,
    pub diagnostics: Vec<DiagnosticEnvelope>,
    pub error: Option<String>,
}

/// Internal resolution entry carrying AST source span for `--write` materialization.
#[derive(Debug, Clone)]
pub struct ResolvedStubWithSpan {
    pub span: Span,
    pub entry: ResolvedStubJson,
}

/// Full resolution result (both spans for CLI editing and deterministic JSON payload).
#[derive(Debug, Clone)]
pub struct FullResolveOutput {
    pub level: Level,
    pub spans: Vec<ResolvedStubWithSpan>,
    pub json: ResolveJsonReport,
}

/// Map a stdlib primitive name to its canonical `.oven` import module path.
pub fn stdlib_namespace_for_primitive(name: &str) -> &'static str {
    match name {
        "P256" | "P384" | "Ristretto255" | "BLS12_381" => "std.ec",
        "RSA_OAEP" | "RSA_PSS" => "std.pk",
        "SigmaBullets" => "std.zk",
        "TraitorTracing" | "BroadcastEnc" | "IPFE" | "ABE" | "PuncturedPRF" | "VDF" | "TLP"
        | "FROST" | "AdaptorSig" | "PathORAM" => "std.adv",
        "CBC_MAC" | "TripleDES" | "AES_CBC_NoMAC" | "MD5" | "SHA1" | "DES" | "DoubleDES"
        | "RC4" | "AES_ECB" | "TextbookRSA" | "CRC32" => "std.legacy",
        "Caesar" | "Vigenere" | "Affine" | "Substitution" | "Hill" | "RailFence" => {
            "std.classical"
        }
        _ => "std.crypto",
    }
}

/// Map a primitive name from `proofoven-ir` to the runtime identifier bound in `proofoven-eval`.
pub(super) fn runtime_eval_name(name: &str) -> &str {
    match name {
        "ChaCha20Poly1305" => "ChaCha20_Poly1305",
        other => other,
    }
}
