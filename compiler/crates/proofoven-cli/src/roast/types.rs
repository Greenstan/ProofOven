use crate::kitchen::ResolvedConfig;
use proofoven_eval::TraceEvent;
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict, Severity};
use std::fs;
use std::path::Path;

/// Returns `true` for hard static errors (syntax/type/linearity/attribute/duplicate/
/// undefined-name/cross-party/invalid-threat) that must fail `oven test` and `oven roast`.
/// Intentionally excludes `Underbaked` (L3 proof admits / adequacy gaps) and `Burnt`
/// (cryptanalysis / nonce-reuse / broken-scheme findings) so unit tests verifying attacks
/// or testing L3 specs with open admits still execute.
pub(super) fn is_hard_static_error(d: &DiagnosticEnvelope) -> bool {
    d.severity == Severity::Error && d.verdict_impact == OvenVerdict::Raw
}

pub struct EvalOverrides<'a> {
    pub scenario: Option<&'a str>,
    pub inputs: &'a [String],
    pub gen_override: Option<&'a str>,
    pub random_inputs: bool,
    pub redact_secrets: bool,
    pub max_steps: Option<usize>,
    pub auto_resolve: bool,
    pub resolved: &'a ResolvedConfig,
    pub manifest_dir: Option<&'a Path>,
}

/// Write a deterministic, replayable trace JSONL (schema v2).
///
/// Line kinds:
/// - `meta`: `{ "record": "meta", "version": 2, "file": ..., "seed": ..., "events": N, "party_views": M }`
/// - `event`: the `TraceEvent` fields flattened with `"record": "event", "version": 2`
/// - `party_view`: `{ "record": "party_view", "version": 2, "view": PartyView }`
///
/// Older readers that expect one raw `TraceEvent` per line are still accepted by
/// `proofoven_cryptanalysis::targeted_oven::parse_trace_jsonl`, which also reads
/// legacy v1 event-only files.
pub(super) fn write_trace_jsonl(
    path: &Path,
    trace: &[TraceEvent],
    views: &std::collections::BTreeMap<String, proofoven_eval::PartyView>,
    file_label: Option<&str>,
    seed: Option<u64>,
) -> Result<(), String> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create dir `{}`: {e}", parent.display()))?;
    }
    let mut buf = String::new();
    let meta = serde_json::json!({
        "record": "meta",
        "version": 2,
        "file": file_label,
        "seed": seed.map(|s| format!("0x{s:016x}")),
        "events": trace.len(),
        "party_views": views.len(),
    });
    buf.push_str(&serde_json::to_string(&meta).map_err(|e| format!("failed to serialize trace meta: {e}"))?);
    buf.push('\n');
    for ev in trace {
        let mut value = serde_json::to_value(ev)
            .map_err(|e| format!("failed to serialize trace event: {e}"))?;
        if let Some(obj) = value.as_object_mut() {
            obj.insert("record".to_string(), serde_json::Value::String("event".to_string()));
            obj.insert("version".to_string(), serde_json::Value::from(2));
        }
        buf.push_str(
            &serde_json::to_string(&value)
                .map_err(|e| format!("failed to serialize trace event: {e}"))?,
        );
        buf.push('\n');
    }
    for view in views.values() {
        let value = serde_json::json!({
            "record": "party_view",
            "version": 2,
            "view": view,
        });
        buf.push_str(
            &serde_json::to_string(&value)
                .map_err(|e| format!("failed to serialize party view: {e}"))?,
        );
        buf.push('\n');
    }
    fs::write(path, buf).map_err(|e| format!("failed to write trace `{}`: {e}", path.display()))
}

