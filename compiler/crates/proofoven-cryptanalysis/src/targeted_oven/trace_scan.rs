//! Trace JSONL v1/v2 parsing and structured text scanning helpers.

use crate::targeted::{parse_bigint, EcdsaSample};
use num_bigint::BigInt;
use proofoven_eval::{PartyView, TraceEvent};
use serde::{Deserialize, Serialize};
use serde_json::Value as JsonValue;
use std::collections::BTreeMap;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TraceMetaV2 {
    pub version: u32,
    pub record: String,
    #[serde(default)]
    pub file: Option<String>,
    #[serde(default)]
    pub seed: Option<String>,
    #[serde(default)]
    pub events: usize,
    #[serde(default)]
    pub party_views: usize,
}

/// Parse a trace JSONL file (supports both legacy raw `TraceEvent` lines and
/// v2 structured records: `meta`, `event`, `party_view`).
pub fn parse_trace_jsonl(raw: &str) -> Result<(Option<TraceMetaV2>, Vec<TraceEvent>, BTreeMap<String, PartyView>), String> {
    let mut meta = None;
    let mut events = Vec::new();
    let mut views = BTreeMap::new();
    for (idx, line) in raw.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let value: JsonValue = serde_json::from_str(trimmed)
            .map_err(|e| format!("trace line {}: invalid JSON: {e}", idx + 1))?;
        let record = value.get("record").and_then(|v| v.as_str()).map(str::to_string);
        match record.as_deref() {
            Some("meta") => {
                let m: TraceMetaV2 = serde_json::from_value(value)
                    .map_err(|e| format!("trace line {}: invalid meta record: {e}", idx + 1))?;
                meta = Some(m);
            }
            Some("party_view") => {
                let view_val = value.get("view").cloned().unwrap_or(value.clone());
                let pv: PartyView = serde_json::from_value(view_val)
                    .map_err(|e| format!("trace line {}: invalid party_view record: {e}", idx + 1))?;
                views.insert(pv.party.clone(), pv);
            }
            Some("event") => {
                // Event fields are flattened alongside `record`/`version`.
                let ev: TraceEvent = serde_json::from_value(value)
                    .map_err(|e| format!("trace line {}: invalid event record: {e}", idx + 1))?;
                events.push(ev);
            }
            _ => {
                // Legacy raw TraceEvent line.
                let ev: TraceEvent = serde_json::from_value(value)
                    .map_err(|e| format!("trace line {}: invalid legacy event: {e}", idx + 1))?;
                events.push(ev);
            }
        }
    }
    Ok((meta, events, views))
}

pub(super) fn partial_hint_from_text(s: &str) -> Option<crate::targeted::PartialPrimeHint> {
    let map = scan_named_map(s)?;
    Some(crate::targeted::PartialPrimeHint {
        bits: map.get("bits").and_then(|x| x.trim().parse().ok())?,
        value: map.get("value").and_then(|x| parse_bigint(x).ok())?,
        p_bits: map
            .get("p_bits")
            .and_then(|x| x.trim().parse().ok()),
    })
}

fn split_top_level_kv(part: &str) -> Option<(&str, &str)> {
    let mut depth = 0i32;
    let mut in_quote: Option<char> = None;
    let mut escaped = false;
    for (idx, ch) in part.char_indices() {
        if let Some(q) = in_quote {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == q {
                in_quote = None;
            }
            continue;
        }
        match ch {
            '"' | '\'' => in_quote = Some(ch),
            '{' | '[' | '(' => depth += 1,
            '}' | ']' | ')' => depth -= 1,
            ':' | '=' if depth == 0 => {
                return Some((&part[..idx], &part[idx + ch.len_utf8()..]));
            }
            _ => {}
        }
    }
    None
}

pub(super) fn scan_named_map(text: &str) -> Option<BTreeMap<String, String>> {
    let t = text.trim();
    if !(t.starts_with('{') && t.ends_with('}')) {
        return None;
    }
    let inner = &t[1..t.len() - 1];
    let mut out = BTreeMap::new();
    let mut depth = 0i32;
    let mut in_quote: Option<char> = None;
    let mut escaped = false;
    let mut cur = String::new();
    let mut parts = Vec::new();
    for ch in inner.chars() {
        if let Some(q) = in_quote {
            cur.push(ch);
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == q {
                in_quote = None;
            }
            continue;
        }
        match ch {
            '"' | '\'' => {
                in_quote = Some(ch);
                cur.push(ch);
            }
            '{' | '[' | '(' => {
                depth += 1;
                cur.push(ch);
            }
            '}' | ']' | ')' => {
                depth -= 1;
                cur.push(ch);
            }
            ',' | ';' | '\n' if depth == 0 => {
                parts.push(std::mem::take(&mut cur));
            }
            _ => cur.push(ch),
        }
    }
    if !cur.trim().is_empty() {
        parts.push(cur);
    }
    for part in parts {
        let Some((k, v)) = split_top_level_kv(&part) else {
            continue;
        };
        let key = unquote_field(k);
        let val = unquote_field(v);
        if !key.is_empty() && !val.is_empty() {
            out.insert(key, val);
        }
    }
    if out.is_empty() { None } else { Some(out) }
}

fn unquote_field(raw: &str) -> String {
    let s = raw.trim();
    if s.len() >= 2 {
        let bytes = s.as_bytes();
        let first = bytes[0] as char;
        let last = bytes[bytes.len() - 1] as char;
        if (first == '"' || first == '\'') && first == last {
            let inner = &s[1..s.len() - 1];
            let mut out = String::with_capacity(inner.len());
            let mut chars = inner.chars();
            while let Some(c) = chars.next() {
                if c == '\\' {
                    match chars.next() {
                        Some('n') => out.push('\n'),
                        Some('r') => out.push('\r'),
                        Some('t') => out.push('\t'),
                        Some(other) => out.push(other),
                        None => out.push('\\'),
                    }
                } else {
                    out.push(c);
                }
            }
            return out;
        }
    }
    s.to_string()
}

fn balanced_brace_end(text: &str, start: usize) -> Option<usize> {
    let bytes = text.as_bytes();
    if bytes.get(start) != Some(&b'{') {
        return None;
    }
    let mut depth = 0i32;
    let mut in_quote: Option<u8> = None;
    let mut escaped = false;
    for (offset, &b) in bytes[start..].iter().enumerate() {
        if let Some(q) = in_quote {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == q {
                in_quote = None;
            }
            continue;
        }
        match b {
            b'"' | b'\'' => in_quote = Some(b),
            b'{' => depth += 1,
            b'}' => {
                depth -= 1;
                if depth == 0 {
                    return Some(start + offset);
                }
            }
            _ => {}
        }
    }
    None
}

pub(super) fn scan_all_named_maps(text: &str) -> Vec<BTreeMap<String, String>> {
    let mut out = Vec::new();
    let bytes = text.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'{'
            && let Some(end) = balanced_brace_end(text, i)
            && let Some(map) = scan_named_map(&text[i..=end])
        {
            out.push(map);
        }
        i += 1;
    }
    out
}

fn sample_from_named_map(map: &BTreeMap<String, String>) -> Option<EcdsaSample> {
    let (Some(r), Some(s), Some(z)) = (
        map.get("r").and_then(|x| parse_bigint(x).ok()),
        map.get("s").and_then(|x| parse_bigint(x).ok()),
        map.get("z")
            .or_else(|| map.get("h"))
            .and_then(|x| parse_bigint(x).ok()),
    ) else {
        return None;
    };
    let leaked = map
        .get("leaked_value")
        .or_else(|| map.get("leak"))
        .or_else(|| map.get("leaked"))
        .or_else(|| map.get("known"))
        .and_then(|x| parse_bigint(x).ok());
    Some(EcdsaSample {
        r,
        s,
        z,
        leaked_value: leaked,
    })
}

pub(super) fn samples_from_text(text: &str) -> Vec<EcdsaSample> {
    let mut out = Vec::new();
    let bytes = text.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'{'
            && let Some(end) = balanced_brace_end(text, i)
            && let Some(map) = scan_named_map(&text[i..=end])
            && let Some(smp) = sample_from_named_map(&map)
        {
            out.push(smp);
        }
        i += 1;
    }
    // Also parse flat `r=..., s=..., z=...` fragments.
    if out.is_empty() {
        let map = scan_named_map(&format!("{{{text}}}"));
        if let Some(map) = map
            && let Some(smp) = sample_from_named_map(&map)
        {
            out.push(smp);
        }
    }
    out
}

pub(super) fn scan_all_texts(views: &BTreeMap<String, PartyView>, events: &[TraceEvent]) -> Vec<String> {
    let mut texts = Vec::new();
    for ev in events {
        texts.push(ev.detail.clone());
    }
    for pv in views.values() {
        texts.extend(pv.outputs.iter().cloned());
        texts.extend(pv.inputs.values().cloned());
        texts.extend(pv.coins.iter().map(|(_, v)| v.clone()));
        texts.extend(pv.sent.iter().map(|(_, _, m)| m.clone()));
        texts.extend(pv.received.iter().map(|(_, _, m)| m.clone()));
        for (_, snap) in &pv.state_snapshots {
            texts.extend(snap.values().cloned());
        }
    }
    texts
}

pub(super) fn bigint_list_from_text(s: &str) -> Option<Vec<BigInt>> {
    let t = s.trim();
    let inner = t.strip_prefix('[')?.strip_suffix(']')?;
    let mut out = Vec::new();
    for item in inner.split(',') {
        let cleaned = unquote_field(item);
        if cleaned.is_empty() {
            continue;
        }
        out.push(parse_bigint(&cleaned).ok()?);
    }
    if out.is_empty() { None } else { Some(out) }
}

