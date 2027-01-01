use super::types::{runtime_eval_name, stdlib_namespace_for_primitive, ResolvedStubWithSpan};

/// Materialize rank-#1 concrete primitive imports/bindings in place of resolved `stub` blocks.
pub fn materialize_resolved_source(
    source: &str,
    spans: &[ResolvedStubWithSpan],
) -> Result<(String, Vec<(String, String)>), String> {
    let mut edits: Vec<(usize, usize, String, String, String)> = Vec::new();
    for item in spans {
        let Some(top) = item.entry.outcome.candidates().first() else {
            continue;
        };
        let start = item.span.start;
        let end = item.span.end;
        if start > end || end > source.len() || !source.is_char_boundary(start) || !source.is_char_boundary(end) {
            return Err(format!(
                "invalid source span {}..{} for stub `{}`",
                start, end, item.entry.stub_name
            ));
        }

        let replacement = if top.is_combinator {
            let mut lines = vec![format!(
                "// Resolved stub `{}` -> combinator {} (rank #1)",
                item.entry.stub_name, top.name
            )];
            for comp in &top.components {
                let rt = runtime_eval_name(comp);
                let ns = stdlib_namespace_for_primitive(rt);
                lines.push(format!("import {ns}.{rt}"));
            }
            if let Some(first_comp) = top.components.first() {
                let rt = runtime_eval_name(first_comp);
                let ns = stdlib_namespace_for_primitive(rt);
                if rt != item.entry.stub_name {
                    lines.push(format!("import {ns}.{rt} as {}", item.entry.stub_name));
                }
            }
            lines.join("\n")
        } else {
            let rt = runtime_eval_name(&top.name);
            let ns = stdlib_namespace_for_primitive(rt);
            if rt == item.entry.stub_name {
                format!(
                    "// Resolved stub `{}` -> {} (rank #1)\nimport {ns}.{rt}",
                    item.entry.stub_name, top.name
                )
            } else {
                format!(
                    "// Resolved stub `{}` -> {} (rank #1)\nimport {ns}.{rt} as {}",
                    item.entry.stub_name, top.name, item.entry.stub_name
                )
            }
        };

        edits.push((
            start,
            end,
            replacement,
            item.entry.stub_name.clone(),
            top.name.clone(),
        ));
    }

    if edits.is_empty() {
        return Ok((source.to_string(), Vec::new()));
    }

    // Apply edits from end to start so byte offsets remain exact.
    edits.sort_by(|a, b| b.0.cmp(&a.0));
    let mut updated = source.to_string();
    let mut materialized = Vec::with_capacity(edits.len());
    for (start, end, mut rep, stub_name, cand_name) in edits {
        if end < updated.len()
            && !updated[end..].starts_with('\n')
            && !updated[end..].starts_with('\r')
            && !rep.ends_with('\n')
        {
            rep.push('\n');
        }
        updated.replace_range(start..end, &rep);
        materialized.push((stub_name, cand_name));
    }
    materialized.reverse();

    // Verify materialized `.oven` source re-parses cleanly before writing!
    if let Err(errs) = proofoven_syntax::parse(&updated) {
        let joined = errs
            .iter()
            .map(|e| e.message.clone())
            .collect::<Vec<_>>()
            .join("; ");
        return Err(format!(
            "materialized `.oven` output failed syntax check: {joined}"
        ));
    }

    Ok((updated, materialized))
}
