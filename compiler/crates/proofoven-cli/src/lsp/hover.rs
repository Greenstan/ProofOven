use crate::common::{effect_label, short_digest};
use super::format::{format_expr_for_lsp, format_fn_signature};
use super::position::lsp_pos_to_offset;
use proofoven_ir::{lookup_primitive, PrimitiveInfo, PrimitiveStatus, TypedIr};
use proofoven_syntax::{Expr, Pattern, SourceFile, Spanned, Stmt, TopDecl, UnaryOp};

fn format_scheme_member_hover(
    source: &str,
    scheme_name: &str,
    kinds: &[String],
    body: &[Spanned<TopDecl>],
    member_name: &str,
    ast: &SourceFile,
) -> Option<String> {
    for item in body {
        match &item.node {
            TopDecl::Fn {
                name, params, ret, ..
            } if name == member_name => {
                let sig = format_fn_signature(source, params, ret.as_ref());
                let mut md = format!("```oven\n{scheme_name}.{name}{sig}\n```");
                if !kinds.is_empty() {
                    md.push_str(&format!("\n- **Scheme**: `{scheme_name}` (*{}*)", kinds.join(" + ")));
                }
                if matches!(name.as_str(), "encrypt" | "enc" | "encode") {
                    if let Some(derived) = derive_scheme_alias_source(ast, scheme_name, body, name, &format!("{name}_inv")) {
                        md.push_str(&format!(
                            "\n\n**Derived inverse (Tier C):**\n```oven\n{derived}\n```"
                        ));
                    }
                }
                return Some(md);
            }
            TopDecl::SchemeAlias { name, value, .. } if name == member_name => {
                let rhs = format_expr_for_lsp(source, value);
                let mut md = format!("```oven\n{scheme_name}.{name} = {rhs}\n```");
                if !kinds.is_empty() {
                    md.push_str(&format!("\n- **Scheme**: `{scheme_name}` (*{}*)", kinds.join(" + ")));
                }
                if let Expr::Unary { op: UnaryOp::Inv, expr: inner } = &value.node {
                    if let Expr::Ident(tname) = &inner.node {
                        if let Some(derived) = derive_scheme_alias_source(ast, scheme_name, body, tname, name) {
                            md.push_str(&format!(
                                "\n\n**Derived inverse (Tier C):**\n```oven\n{derived}\n```"
                            ));
                        }
                    }
                }
                return Some(md);
            }
            TopDecl::Stmt(Stmt::Assign {
                pattern: Pattern::Ident(name),
                value,
                ..
            }) if name == member_name => {
                let rhs = format_expr_for_lsp(source, value);
                let mut md = format!("```oven\n{scheme_name}.{name} = {rhs}\n```");
                if !kinds.is_empty() {
                    md.push_str(&format!("\n- **Scheme**: `{scheme_name}` (*{}*)", kinds.join(" + ")));
                }
                return Some(md);
            }
            _ => {}
        }
    }
    None
}

fn derive_scheme_alias_source(
    ast: &SourceFile,
    scheme_name: &str,
    body: &[Spanned<TopDecl>],
    target_name: &str,
    alias_name: &str,
) -> Option<String> {
    use proofoven_ir::invert::{context_from_source_file, derive_inverse, format_fn_decl, FnDecl};
    let target = body.iter().find_map(|item| match &item.node {
        TopDecl::Fn { attrs, name, params, ret, body: fn_body, .. } if name == target_name => {
            Some(FnDecl::from_top_decl(name, attrs, params, ret.as_ref(), fn_body))
        }
        _ => None,
    })?;
    let ctx = context_from_source_file(ast);
    let schemes = proofoven_ir::schemes::analyze_all_schemes(ast);
    let info = schemes
        .iter()
        .find(|s| s.name == scheme_name || s.qualified_name == scheme_name || s.qualified_name.ends_with(&format!(".{scheme_name}")));
    let mut wrt = String::new();
    if let Some(info) = info {
        if let Some(roles) = info.roles.as_ref() {
            if let Some(msg) = roles.msg.as_deref() {
                if target.params.iter().any(|p| p.name == msg) {
                    wrt = msg.to_string();
                }
            }
            if wrt.is_empty() {
                if let Some(ct) = roles.ct.first() {
                    if target.params.iter().any(|p| p.name == *ct) {
                        wrt = ct.clone();
                    }
                }
            }
        }
    }
    if wrt.is_empty() {
        for cand in ["pt", "msg", "m", "plain", "block", "x"] {
            if target.params.iter().any(|p| p.name == cand) {
                wrt = cand.to_string();
                break;
            }
        }
    }
    if wrt.is_empty() {
        wrt = target.params.first()?.name.clone();
    }
    let mut derived = derive_inverse(&target, &wrt, &ctx).ok()?;
    derived.name = alias_name.to_string();
    Some(format_fn_decl(&derived))
}

fn find_scheme_in_decls<'a>(
    decls: &'a [Spanned<TopDecl>],
    scheme_name: &str,
) -> Option<(&'a str, &'a [String], &'a [Spanned<TopDecl>])> {
    for d in decls {
        match &d.node {
            TopDecl::Scheme {
                name, kinds, body, ..
            } if name == scheme_name => {
                return Some((name.as_str(), kinds.as_slice(), body.as_slice()));
            }
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Impl { body, .. } => {
                if let Some(hit) = find_scheme_in_decls(body, scheme_name) {
                    return Some(hit);
                }
            }
            _ => {}
        }
    }
    None
}

fn find_enclosing_scheme<'a>(
    decls: &'a [Spanned<TopDecl>],
    cursor_offset: usize,
) -> Option<(&'a str, &'a [String], &'a [Spanned<TopDecl>])> {
    for d in decls {
        match &d.node {
            TopDecl::Scheme {
                name, kinds, body, ..
            } => {
                if cursor_offset >= d.span.start && cursor_offset <= d.span.end {
                    return Some((name.as_str(), kinds.as_slice(), body.as_slice()));
                }
            }
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Impl { body, .. } => {
                if let Some(hit) = find_enclosing_scheme(body, cursor_offset) {
                    return Some(hit);
                }
            }
            _ => {}
        }
    }
    None
}

pub(super) fn build_scheme_member_hover_markdown(
    ast: &SourceFile,
    source: &str,
    line: usize,
    character: usize,
    qualifier: Option<&str>,
    ident: &str,
) -> Option<String> {
    if let Some(scheme_name) = qualifier
        && let Some((name, kinds, body)) = find_scheme_in_decls(&ast.items, scheme_name)
    {
        return format_scheme_member_hover(source, name, kinds, body, ident, ast);
    }
    if qualifier.is_none()
        && let Some(cursor_offset) = lsp_pos_to_offset(source, line, character)
        && let Some((name, kinds, body)) = find_enclosing_scheme(&ast.items, cursor_offset)
    {
        return format_scheme_member_hover(source, name, kinds, body, ident, ast);
    }
    None
}

pub(super) fn build_scheme_summary_hover_markdown(
    ast: &SourceFile,
    source: &str,
    ident: &str,
) -> Option<String> {
    let (name, kinds, body) = find_scheme_in_decls(&ast.items, ident)?;
    let header = if kinds.is_empty() {
        format!("scheme {name}")
    } else {
        format!("scheme {name} is {}", kinds.join(" + "))
    };
    let mut lines = vec![format!("```oven\n{header}\n```")];
    let members: Vec<String> = body
        .iter()
        .filter_map(|item| match &item.node {
            TopDecl::Fn {
                name: m,
                params,
                ret,
                ..
            } => Some(format!(
                "`{name}.{m}{}`",
                format_fn_signature(source, params, ret.as_ref())
            )),
            TopDecl::SchemeAlias { name: m, value, .. } => {
                Some(format!("`{name}.{m} = {}`", format_expr_for_lsp(source, value)))
            }
            TopDecl::Stmt(Stmt::Assign {
                pattern: Pattern::Ident(m),
                value,
                ..
            }) => Some(format!("`{name}.{m} = {}`", format_expr_for_lsp(source, value))),
            _ => None,
        })
        .collect();
    if !members.is_empty() {
        lines.push(format!("- **Members**: {}", members.join(", ")));
    }
    Some(lines.join("\n"))
}

fn format_effects(ir: &TypedIr) -> String {
    if ir.effects.is_empty() {
        "Pure".to_string()
    } else {
        ir.effects
            .iter()
            .map(effect_label)
            .collect::<Vec<_>>()
            .join(", ")
    }
}

pub(super) fn enclosing_module_prefix(
    ast: &SourceFile,
    source: &str,
    line: usize,
    character: usize,
) -> Option<String> {
    fn walk(decls: &[Spanned<TopDecl>], cursor_offset: usize, prefix: &mut Vec<String>) -> bool {
        for d in decls {
            if let TopDecl::Module { name, body, .. } = &d.node
                && cursor_offset >= d.span.start
                && cursor_offset <= d.span.end
            {
                prefix.push(name.clone());
                let _ = walk(body, cursor_offset, prefix);
                return true;
            }
        }
        false
    }
    let cursor_offset = lsp_pos_to_offset(source, line, character)?;
    let mut prefix = Vec::new();
    if walk(&ast.items, cursor_offset, &mut prefix) && !prefix.is_empty() {
        Some(prefix.join("."))
    } else {
        None
    }
}

fn find_scoped_item<'a, T>(
    items: &'a [T],
    name_of: impl Fn(&T) -> &str,
    ident: &str,
    qualifier: Option<&str>,
    enclosing_mod: Option<&str>,
) -> Option<&'a T> {
    if let Some(q) = qualifier {
        let exact = format!("{q}.{ident}");
        if let Some(hit) = items.iter().find(|i| name_of(i) == exact) {
            return Some(hit);
        }
        if let Some(m) = enclosing_mod {
            let mut prefix_opt = Some(m);
            while let Some(prefix) = prefix_opt {
                let scoped = format!("{prefix}.{q}.{ident}");
                if let Some(hit) = items.iter().find(|i| name_of(i) == scoped) {
                    return Some(hit);
                }
                prefix_opt = prefix.rsplit_once('.').map(|(p, _)| p);
            }
        }
        let suffix = format!(".{q}.{ident}");
        let mut suffix_hits = items.iter().filter(|i| name_of(i).ends_with(&suffix));
        if let Some(first) = suffix_hits.next()
            && suffix_hits.next().is_none()
        {
            return Some(first);
        }
        return None;
    }
    if let Some(m) = enclosing_mod {
        let mut prefix_opt = Some(m);
        while let Some(prefix) = prefix_opt {
            let scoped = format!("{prefix}.{ident}");
            if let Some(hit) = items.iter().find(|i| name_of(i) == scoped) {
                return Some(hit);
            }
            prefix_opt = prefix.rsplit_once('.').map(|(p, _)| p);
        }
    }
    if let Some(hit) = items.iter().find(|i| name_of(i) == ident) {
        return Some(hit);
    }
    let mut short_hits = items
        .iter()
        .filter(|i| name_of(i).rsplit('.').next().unwrap_or_else(|| name_of(i)) == ident);
    let first = short_hits.next()?;
    if short_hits.next().is_none() {
        Some(first)
    } else {
        None
    }
}

pub(super) fn build_hover_markdown(
    ir: &TypedIr,
    ident: &str,
    qualifier: Option<&str>,
    enclosing_mod: Option<&str>,
) -> Option<String> {
    let bigo = ir.bigo_estimates.iter().find(|b| b.target == ident);
    let mut lines: Vec<String> = Vec::new();
    let mut found = false;

    if let Some(item) = ir.alglatq_items.iter().find(|i| i.name == ident) {
        found = true;
        lines.push(format!("### `{}` (*{} · AlgLatQIR*)", item.name, item.kind));
        if !item.params.is_empty() {
            lines.push(format!("- **Params**: `{}`", item.params.join(", ")));
        }
        if let Some(ref dev) = item.device_hint {
            lines.push(format!("- **Device Hint**: `{dev}`"));
        }
    } else if let Some(item) = ir.bitword_items.iter().find(|i| i.name == ident) {
        found = true;
        lines.push(format!("### `{}` (*{} · BitWordIR*)", item.name, item.kind));
        lines.push(format!(
            "- **Constant-Time**: `{}`",
            if item.constant_time { "yes" } else { "no" }
        ));
    } else if let Some(item) =
        find_scoped_item(&ir.proto_items, |i| i.name.as_str(), ident, qualifier, enclosing_mod)
    {
        found = true;
        lines.push(format!("### `{}` (*Protocol · ProtoIR*)", item.name));
        if let Some(ref real) = item.realizes {
            lines.push(format!("- **Realizes**: `{real}`"));
        }
        lines.push(format!(
            "- **Parties**: `{}` · **Rounds**: `{}` · **Stateful**: `{}`",
            item.parties.join(", "),
            item.rounds_expr,
            item.stateful
        ));
        lines.push(format!(
            "- **Guards**: verify=`{}`, replay_guard=`{}`",
            item.has_verify, item.has_replay_guard
        ));
        if let Some(ref threat) = item.threat {
            lines.push(format!("- **Threat**: `{threat}`"));
        }
        if !item.assuming.is_empty() {
            lines.push(format!("- **Assumptions**: {}", item.assuming.join(", ")));
        }
        if !item.requires.is_empty() {
            lines.push(format!("- **Requires**: {}", item.requires.join(", ")));
        }
    } else if let Some(item) =
        find_scoped_item(&ir.zktx_items, |i| i.name.as_str(), ident, qualifier, enclosing_mod)
    {
        found = true;
        lines.push(format!("### `{}` (*zk_tx*)", item.name));
        lines.push(format!(
            "- **Public Inputs**: `{}`",
            if item.public_inputs.is_empty() {
                "none".to_string()
            } else {
                item.public_inputs.join(", ")
            }
        ));
        lines.push(format!(
            "- **Private Witnesses**: `{}`",
            if item.private_witnesses.is_empty() {
                "none".to_string()
            } else {
                item.private_witnesses.join(", ")
            }
        ));
        lines.push(format!("- **Constraints**: `{}`", item.constraint_count));
    } else if let Some(item) = find_scoped_item(
        &ir.theorem_items,
        |i| i.name.as_str(),
        ident,
        qualifier,
        enclosing_mod,
    ) {
        found = true;
        lines.push(format!("### `{}` (*Theorem*)", item.name));
        if let Some(ref claim) = item.claim {
            lines.push(format!("- **Claim**: `{claim}`"));
        }
        if let Some(ref bound) = item.bound {
            lines.push(format!("- **Bound**: `{bound}`"));
        }
        lines.push(format!(
            "- **Hops**: `{}` · **Open Admits**: `{}`",
            item.hop_count, item.admit_count
        ));
        if let Some(ref threat) = item.threat {
            lines.push(format!("- **Threat**: `{threat}`"));
        }
        if !item.assuming.is_empty() {
            lines.push(format!("- **Assumptions**: {}", item.assuming.join(", ")));
        }
        if !item.requires.is_empty() {
            lines.push(format!("- **Requires**: {}", item.requires.join(", ")));
        }
    } else if let Some(est) = bigo {
        found = true;
        lines.push(format!("### `{}` (*Symbol*)", est.target));
    } else if let Some(prim) = lookup_primitive(ident) {
        return Some(format_primitive_hover_markdown(prim));
    }

    if !found {
        return None;
    }

    if let Some(est) = bigo {
        let mut bigo_line = format!(
            "- **Big-O**: Time `{}`, Rounds `{}`, Queries `{}`, Space `{}`",
            est.time, est.rounds, est.queries, est.space
        );
        if let Some(ref decl) = est.declared_cost {
            let status = if est.matches_declared { "match" } else { "mismatch" };
            bigo_line.push_str(&format!(" (declared `{decl}`: {status})"));
        }
        lines.push(bigo_line);
    }

    lines.push(format!("- **Effects**: `{}`", format_effects(ir)));
    lines.push(format!(
        "- **IR Digest**: `{}`",
        short_digest(&ir.blake3_digest)
    ));
    if let Some(src) = derive_free_fn_source(&ir.ast, ident) {
        lines.push(format!("**Derived inverse (Tier C):**\n```oven\n{src}\n```"));
    }
    Some(lines.join("\n"))
}

fn derive_free_fn_source(ast: &SourceFile, name: &str) -> Option<String> {
    use proofoven_ir::invert::{context_from_source_file, derive_inverse, format_fn_decl};
    let ctx = context_from_source_file(ast);
    let decl = ctx.functions.get(name)?;
    if decl.params.is_empty() {
        return None;
    }
    let wrt = decl.params[0].name.clone();
    let derived = derive_inverse(decl, &wrt, &ctx).ok()?;
    Some(format_fn_decl(&derived))
}

pub(super) fn format_primitive_hover_markdown(prim: &PrimitiveInfo) -> String {
    let status_badge = match prim.status {
        PrimitiveStatus::Recommended => "✓ **RECOMMENDED**",
        PrimitiveStatus::Legacy => "⚠ **LEGACY / DEPRECATED**",
        PrimitiveStatus::Broken => "🔥 **BROKEN** (Do Not Use)",
    };
    let mut lines = vec![
        format!("### `{}` (*{} · Stdlib Primitive*)", prim.name, prim.category),
        format!("- **Security Status**: {status_badge}"),
        format!("- **Classical Security**: `{}`", prim.classical_bits),
        format!("- **Quantum Security**: `{}`", prim.quantum_bits),
        format!("- **Known Attacks**: {}", prim.known_attacks),
        format!("- **Replacement**: {}", prim.replacement),
    ];
    if !prim.broken_assumption.is_empty() {
        lines.push(format!("- **Broken Assumption**: {}", prim.broken_assumption));
    }
    lines.join("\n")
}
