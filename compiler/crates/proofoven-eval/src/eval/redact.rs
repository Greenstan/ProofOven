use crate::value::{EvalReport, PartyView, Value};

fn is_secret_key(key: &str) -> bool {
    let lower = key.to_ascii_lowercase();
    let leaf = lower.rsplit('.').next().unwrap_or(&lower);
    if matches!(
        leaf,
        "pk" | "pubkey" | "pub_key" | "public" | "public_key"
    ) || leaf.starts_with("pk_")
        || leaf.starts_with("pub_")
        || leaf.starts_with("public")
    {
        return false;
    }
    matches!(
        leaf,
        "sk" | "key" | "secret" | "nonce" | "k" | "r" | "wit" | "witness" | "seed" | "coins"
    ) || leaf.starts_with("priv")
        || leaf.contains("sk")
        || leaf.contains("secret")
        || leaf.contains("nonce")
        || leaf.contains("key")
}

fn redact_party_view(pv: &mut PartyView) {
    for (k, v) in pv.inputs.iter_mut() {
        if is_secret_key(k) {
            *v = "<REDACTED>".to_string();
        }
    }
    for (_label, v) in pv.coins.iter_mut() {
        *v = "<REDACTED>".to_string();
    }
    for (_round, snap) in pv.state_snapshots.iter_mut() {
        for (k, v) in snap.iter_mut() {
            if is_secret_key(k) {
                *v = "<REDACTED>".to_string();
            }
        }
    }
}

fn redact_value(val: &mut Value) {
    match val {
        Value::PartyViewVal(pv) => redact_party_view(pv),
        Value::Struct { fields, .. } => {
            for v in fields.values_mut() {
                redact_value(v);
            }
        }
        Value::Map(m) => {
            for v in m.values_mut() {
                redact_value(v);
            }
        }
        Value::List(xs) | Value::Tuple(xs) | Value::Set(xs) => {
            for x in xs {
                redact_value(x);
            }
        }
        _ => {}
    }
}

fn redact_detail_string(detail: &str) -> String {
    let bytes = detail.as_bytes();
    let mut out = String::with_capacity(detail.len());
    let mut i = 0;
    while i < bytes.len() {
        let Some(ch) = detail[i..].chars().next() else {
            break;
        };
        if ch.is_ascii_alphabetic() || ch == '_' {
            let start = i;
            i += ch.len_utf8();
            while i < bytes.len() {
                let Some(c) = detail[i..].chars().next() else {
                    break;
                };
                if c.is_ascii_alphanumeric() || c == '_' || c == '.' {
                    i += c.len_utf8();
                } else {
                    break;
                }
            }
            let ident = &detail[start..i];
            let mut j = i;
            while j < bytes.len() && bytes[j] == b' ' {
                j += 1;
            }
            if j < bytes.len() && (bytes[j] == b'=' || bytes[j] == b':') && is_secret_key(ident) {
                // Avoid rewriting '==' comparisons
                if bytes[j] == b'=' && j + 1 < bytes.len() && bytes[j + 1] == b'=' {
                    out.push_str(ident);
                    continue;
                }
                let sep = bytes[j] as char;
                out.push_str(ident);
                out.push_str(&detail[i..j]);
                out.push(sep);
                j += 1;
                let ws_start = j;
                while j < bytes.len() && bytes[j] == b' ' {
                    j += 1;
                }
                out.push_str(&detail[ws_start..j]);
                // Skip value until delimiter (respecting quotes)
                if j < bytes.len() && bytes[j] == b'"' {
                    j += 1;
                    while j < bytes.len() && bytes[j] != b'"' {
                        if bytes[j] == b'\\' && j + 1 < bytes.len() {
                            j += 2;
                        } else {
                            j += 1;
                        }
                    }
                    if j < bytes.len() {
                        j += 1;
                    }
                } else {
                    while j < bytes.len() {
                        let Some(c) = detail[j..].chars().next() else {
                            break;
                        };
                        if matches!(c, ',' | ')' | '}' | ']' | ';') || c.is_whitespace() {
                            break;
                        }
                        j += c.len_utf8();
                    }
                }
                out.push_str("<REDACTED>");
                i = j;
                continue;
            }
            out.push_str(ident);
        } else {
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

pub(super) fn redact_report(report: &mut EvalReport) {
    for pv in report.party_views.values_mut() {
        redact_party_view(pv);
    }
    for ev in report.trace.iter_mut() {
        if matches!(ev.kind.as_str(), "coin" | "coins") {
            ev.detail = "<REDACTED>".to_string();
        } else {
            ev.detail = redact_detail_string(&ev.detail);
        }
    }
    redact_value(&mut report.last_value);
}
