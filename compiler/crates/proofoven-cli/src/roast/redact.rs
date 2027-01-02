use proofoven_eval::{EvalReport, PartyView};
use proofoven_syntax::{
    Attr, Expr, Pattern, ProtoStmt, SourceFile, Spanned, Stmt, TopDecl,
};
use std::collections::BTreeSet;

fn is_secret_ident_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    matches!(
        low.as_str(),
        "sk" | "msk" | "dk" | "seed" | "priv" | "privkey" | "private_key" | "secret"
            | "secret_key" | "password" | "passwd" | "token" | "key" | "k" | "nonce"
    ) || low.starts_with("sk_")
        || low.ends_with("_sk")
        || low.starts_with("secret_")
        || low.ends_with("_secret")
        || low.starts_with("priv_")
        || low.ends_with("_priv")
        || low.contains("password")
        || low.contains("private_key")
        || low.contains("secret_key")
        || low.ends_with("_key")
        || low.ends_with("_seed")
        || low.ends_with("_token")
        || low.ends_with("_nonce")
}

fn has_secret_attr(attrs: &[Attr]) -> bool {
    attrs
        .iter()
        .any(|a| a.name.eq_ignore_ascii_case("secret"))
}

fn extract_secret_literal(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Str(s) if s.len() >= 4 => Some(s.clone()),
        Expr::HexBytes(bs) if bs.len() >= 4 => {
            let mut hex = String::with_capacity(bs.len() * 2);
            for b in bs {
                hex.push_str(&format!("{b:02x}"));
            }
            Some(hex)
        }
        Expr::Bits { raw, .. } if raw.len() >= 4 => Some(raw.clone()),
        _ => None,
    }
}

fn scan_stmts(
    stmts: &[Spanned<Stmt>],
    in_secret_scope: bool,
    secret_idents: &mut BTreeSet<String>,
    secret_literals: &mut BTreeSet<String>,
) {
    for st in stmts {
        match &st.node {
            Stmt::Assign { pattern, value, .. } => {
                if let Pattern::Ident(name) = pattern
                    && (in_secret_scope || is_secret_ident_name(name))
                {
                    secret_idents.insert(name.clone());
                    if let Some(lit) = extract_secret_literal(&value.node) {
                        secret_literals.insert(lit);
                    }
                }
            }
            Stmt::Sample { pattern, .. } => {
                if let Pattern::Ident(name) = pattern
                    && (in_secret_scope || is_secret_ident_name(name))
                {
                    secret_idents.insert(name.clone());
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                scan_stmts(body, in_secret_scope, secret_idents, secret_literals);
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                scan_stmts(then_branch, in_secret_scope, secret_idents, secret_literals);
                if let Some(eb) = else_branch {
                    scan_stmts(eb, in_secret_scope, secret_idents, secret_literals);
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    scan_stmts(body, in_secret_scope, secret_idents, secret_literals);
                }
            }
            _ => {}
        }
    }
}

fn scan_proto_stmts(
    pstmts: &[Spanned<ProtoStmt>],
    in_secret_scope: bool,
    secret_idents: &mut BTreeSet<String>,
    secret_literals: &mut BTreeSet<String>,
) {
    for ps in pstmts {
        match &ps.node {
            ProtoStmt::State(binds) => {
                for (name, expr) in binds {
                    if in_secret_scope || is_secret_ident_name(name) {
                        secret_idents.insert(name.clone());
                        if let Some(lit) = extract_secret_literal(&expr.node) {
                            secret_literals.insert(lit);
                        }
                    }
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                scan_proto_stmts(body, in_secret_scope, secret_idents, secret_literals);
            }
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                scan_stmts(body, in_secret_scope, secret_idents, secret_literals);
            }
            ProtoStmt::Stmt(st) => {
                let single = vec![Spanned::new(st.clone(), ps.span)];
                scan_stmts(&single, in_secret_scope, secret_idents, secret_literals);
            }
            ProtoStmt::SendArrow { .. } => {}
        }
    }
}

fn scan_decls(
    items: &[Spanned<TopDecl>],
    secret_idents: &mut BTreeSet<String>,
    secret_literals: &mut BTreeSet<String>,
) {
    for item in items {
        match &item.node {
            TopDecl::Const { name, value, .. } => {
                if is_secret_ident_name(name) {
                    secret_idents.insert(name.clone());
                    if let Some(lit) = extract_secret_literal(&value.node) {
                        secret_literals.insert(lit);
                    }
                }
            }
            TopDecl::Fn { attrs, body, .. }
            | TopDecl::Test { attrs, body, .. }
            | TopDecl::Property { attrs, body, .. }
            | TopDecl::Game { attrs, body, .. }
            | TopDecl::Simulator { attrs, body, .. } => {
                scan_stmts(body, has_secret_attr(attrs), secret_idents, secret_literals);
            }
            TopDecl::Protocol { attrs, body, .. } => {
                scan_proto_stmts(body, has_secret_attr(attrs), secret_idents, secret_literals);
            }
            TopDecl::Functionality {
                attrs, state, body, ..
            } => {
                let sec = has_secret_attr(attrs);
                for (name, expr) in state {
                    if sec || is_secret_ident_name(name) {
                        secret_idents.insert(name.clone());
                        if let Some(lit) = extract_secret_literal(&expr.node) {
                            secret_literals.insert(lit);
                        }
                    }
                }
                scan_proto_stmts(body, sec, secret_idents, secret_literals);
            }
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Algebra { body, .. } => {
                scan_decls(body, secret_idents, secret_literals);
            }
            TopDecl::Stmt(st) => {
                let single = vec![Spanned::new(st.clone(), item.span)];
                scan_stmts(&single, false, secret_idents, secret_literals);
            }
            _ => {}
        }
    }
}

fn redact_kv_assignments(input: &str, secret_idents: &BTreeSet<String>) -> String {
    let mut out = String::with_capacity(input.len());
    let mut chars = input.char_indices().peekable();
    while let Some((idx, ch)) = chars.next() {
        if ch.is_ascii_alphabetic() || ch == '_' {
            let start = idx;
            let mut end = idx + ch.len_utf8();
            while let Some(&(next_i, next_ch)) = chars.peek() {
                if next_ch.is_ascii_alphanumeric() || next_ch == '_' {
                    end = next_i + next_ch.len_utf8();
                    chars.next();
                } else {
                    break;
                }
            }
            let ident = &input[start..end];
            out.push_str(ident);
            let is_secret = secret_idents.contains(ident) || is_secret_ident_name(ident);
            if is_secret {
                let rest = &input[end..];
                let ws_len = rest.len() - rest.trim_start_matches([' ', '\t']).len();
                let after_ws = &rest[ws_len..];
                if let Some(sep_ch) = after_ws.chars().next()
                    && (sep_ch == '=' || sep_ch == ':')
                    && !after_ws.starts_with("==")
                {
                    let sep_end = end + ws_len + sep_ch.len_utf8();
                    let val_start_ws = input[sep_end..]
                        .len()
                        .saturating_sub(input[sep_end..].trim_start_matches([' ', '\t']).len());
                    let val_start = sep_end + val_start_ws;
                    let mut val_end = val_start;
                    if let Some('"') = input[val_start..].chars().next() {
                        let mut escaped = false;
                        for (off, c) in input[val_start + 1..].char_indices() {
                            if escaped {
                                escaped = false;
                                continue;
                            }
                            if c == '\\' {
                                escaped = true;
                            } else if c == '"' {
                                val_end = val_start + 1 + off + 1;
                                break;
                            }
                        }
                        if val_end == val_start {
                            val_end = input.len();
                        }
                    } else {
                        val_end = input[val_start..]
                            .find(|c: char| {
                                c.is_whitespace() || matches!(c, ',' | ';' | ')' | ']' | '}')
                            })
                            .map(|off| val_start + off)
                            .unwrap_or(input.len());
                    }
                    out.push_str(&input[end..val_start]);
                    out.push_str("<REDACTED>");
                    while let Some(&(ci, _)) = chars.peek() {
                        if ci < val_end {
                            chars.next();
                        } else {
                            break;
                        }
                    }
                    continue;
                }
            }
        } else {
            out.push(ch);
        }
    }
    out
}

fn redact_text(
    input: &str,
    secret_idents: &BTreeSet<String>,
    sorted_literals: &[&str],
) -> String {
    let mut s = redact_kv_assignments(input, secret_idents);
    for lit in sorted_literals {
        if s.contains(lit) {
            s = s.replace(lit, "<REDACTED>");
        }
    }
    s
}

fn redact_party_view(
    pv: &mut PartyView,
    secret_idents: &BTreeSet<String>,
    sorted_literals: &[&str],
) {
    for (k, v) in pv.inputs.iter_mut() {
        if secret_idents.contains(k) || is_secret_ident_name(k) {
            *v = "<REDACTED>".to_string();
        } else {
            *v = redact_text(v, secret_idents, sorted_literals);
        }
    }
    for (_k, v) in pv.coins.iter_mut() {
        *v = "<REDACTED>".to_string();
    }
    for (_, _, msg) in pv.sent.iter_mut() {
        *msg = redact_text(msg, secret_idents, sorted_literals);
    }
    for (_, _, msg) in pv.received.iter_mut() {
        *msg = redact_text(msg, secret_idents, sorted_literals);
    }
    for (_, inp, out) in pv.ro_queries.iter_mut() {
        *inp = redact_text(inp, secret_idents, sorted_literals);
        *out = redact_text(out, secret_idents, sorted_literals);
    }
    for out in pv.outputs.iter_mut() {
        *out = redact_text(out, secret_idents, sorted_literals);
    }
    for (_, snap) in pv.state_snapshots.iter_mut() {
        for (k, v) in snap.iter_mut() {
            if secret_idents.contains(k) || is_secret_ident_name(k) {
                *v = "<REDACTED>".to_string();
            } else {
                *v = redact_text(v, secret_idents, sorted_literals);
            }
        }
    }
    if let Some(ref mut ab) = pv.aborted {
        *ab = redact_text(ab, secret_idents, sorted_literals);
    }
}

/// CLI-layer secret redaction pass applied across `prints`, `logs`, `warnings`,
/// `trace`, and `party_views` when `--redact-secrets` is enabled (`R3-CLI-05`).
pub(super) fn redact_eval_report(report: &mut EvalReport, ast: &SourceFile) {
    let mut secret_idents = BTreeSet::new();
    let mut secret_literals = BTreeSet::new();
    scan_decls(&ast.items, &mut secret_idents, &mut secret_literals);
    let mut sorted_literals: Vec<&str> = secret_literals.iter().map(String::as_str).collect();
    sorted_literals.sort_by(|a, b| b.len().cmp(&a.len()).then_with(|| a.cmp(b)));

    for p in report.prints.iter_mut() {
        *p = redact_text(p, &secret_idents, &sorted_literals);
    }
    for l in report.logs.iter_mut() {
        *l = redact_text(l, &secret_idents, &sorted_literals);
    }
    for w in report.warnings.iter_mut() {
        *w = redact_text(w, &secret_idents, &sorted_literals);
    }
    for ev in report.trace.iter_mut() {
        if matches!(ev.kind.as_str(), "coin" | "coins" | "sample") {
            ev.detail = "<REDACTED>".to_string();
        } else {
            ev.detail = redact_text(&ev.detail, &secret_idents, &sorted_literals);
        }
    }
    for pv in report.party_views.values_mut() {
        redact_party_view(pv, &secret_idents, &sorted_literals);
    }
}
