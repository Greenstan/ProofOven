use super::engine::resolve_ast_full;
use super::types::{runtime_eval_name, ResolvedStubJson};
use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::{Level, SourceFile};
use serde::Serialize;
use std::collections::BTreeMap;

/// Auto-wiring result returned to `oven roast --auto-resolve` and `oven bake --auto-resolve`.
#[derive(Debug, Clone, Serialize)]
pub struct AutoResolveWiring {
    pub bindings: BTreeMap<String, String>,
    pub using_args: Vec<String>,
    pub banner_lines: Vec<String>,
    pub entries: Vec<ResolvedStubJson>,
    pub diagnostics: Vec<DiagnosticEnvelope>,
}

/// Resolve constrained stubs for `--auto-resolve` in `roast` or `bake`, enforcing the
/// `E_L3_UNPINNED_AUTO_RESOLVE` pinning gate whenever `eff_level == L3 && strict`.
pub fn run_auto_resolve(
    ast: &SourceFile,
    eff_level: Level,
    strict: bool,
    quantum: bool,
    require_runtime_backed: bool,
    existing_using: &[String],
) -> AutoResolveWiring {
    let full = resolve_ast_full(ast, false, quantum, strict, true, require_runtime_backed);
    let mut diagnostics = full.json.diagnostics;

    // Also enforce L3 strict gate when `--level L3` CLI override elevated an L0/L1/L2 file!
    if eff_level == Level::L3
        && strict
        && !full.spans.is_empty()
        && !diagnostics
            .iter()
            .any(|d| d.code == "E_L3_UNPINNED_AUTO_RESOLVE")
    {
        for item in &full.spans {
            diagnostics.push(
                DiagnosticEnvelope::error(
                    "E_L3_UNPINNED_AUTO_RESOLVE",
                    OvenVerdict::Underbaked,
                    item.span,
                    format!(
                        "L3 strict mode forbids auto-resolving unpinned stub '{}'; pin a concrete primitive before L3 certification",
                        item.entry.stub_name
                    ),
                )
                .with_cause(BurnCause::CapabilityGap)
                .with_repair(format!(
                    "Run `oven resolve --write` or pin '{}' to a concrete primitive before L3 strict certification.",
                    item.entry.stub_name
                )),
            );
        }
    }

    let mut explicit_keys = std::collections::BTreeSet::new();
    for item in existing_using {
        if let Some((k, _)) = item.split_once('=') {
            explicit_keys.insert(k.trim().to_string());
        }
    }

    let mut bindings = BTreeMap::new();
    let mut using_args = Vec::new();
    let mut banner_lines = Vec::new();
    for entry in &full.json.entries {
        if explicit_keys.contains(&entry.stub_name) {
            continue;
        }
        if let Some(top) = entry.outcome.candidates().first() {
            let rt = runtime_eval_name(&top.name).to_string();
            bindings.insert(entry.stub_name.clone(), top.name.clone());
            using_args.push(format!("{}={rt}", entry.stub_name));
            banner_lines.push(format!(
                "[auto-resolve] Wired stub `{}` -> `{}` (rank #1, --using {}={rt})",
                entry.stub_name, top.name, entry.stub_name
            ));
        }
    }

    AutoResolveWiring {
        bindings,
        using_args,
        banner_lines,
        entries: full.json.entries,
        diagnostics,
    }
}
