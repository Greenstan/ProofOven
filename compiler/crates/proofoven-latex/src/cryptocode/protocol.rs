use super::expr::render_expr;
use super::proofs::{
    decls_contain_admit, render_assumption_cryptocode, render_game_patch_lines,
    render_reduction_cryptocode, render_simulator_cryptocode, render_theorem_or_lemma,
};
use super::stmt::render_stmt_cryptocode;
use super::text::{
    ascii_to_latex_math, draft_tag, escape_latex_text, format_params, indent_quads, render_ident,
    sanitize_latex_label,
};
use proofoven_ir::{ProtoItem, TypedIr};
use proofoven_syntax::ast::{Expr, GamePatch, Level, Param, ProtoStmt, Spanned, Stmt, TopDecl};

fn collect_protocol_parties(body: &[Spanned<ProtoStmt>], out: &mut Vec<String>) {
    for stmt in body {
        match &stmt.node {
            ProtoStmt::PartyBlock { party, .. } => {
                if !out.contains(party) {
                    out.push(party.clone());
                }
            }
            ProtoStmt::SendArrow { from, to, .. } => {
                if !out.contains(from) {
                    out.push(from.clone());
                }
                if !out.contains(to) {
                    out.push(to.clone());
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_protocol_parties(body, out),
            ProtoStmt::State(_) | ProtoStmt::OnHandler { .. } | ProtoStmt::Stmt(_) => {}
        }
    }
}


fn render_proto_rows(
    body: &[Spanned<ProtoStmt>],
    parties: &[String],
    depth: usize,
    rows: &mut Vec<String>,
) {
    let is_two_party = parties.len() == 2;
    let ind = indent_quads(depth);

    for item in body {
        match &item.node {
            ProtoStmt::State(bindings) => {
                let text = bindings
                    .iter()
                    .map(|(k, v)| format!(r"{} \gets {}", render_ident(k), render_expr(&v.node)))
                    .collect::<Vec<_>>()
                    .join(r";\; ");
                if is_two_party {
                    rows.push(format!(r"  {ind}\mathsf{{state}}:\; {text} \< \< \\"));
                } else {
                    rows.push(format!(r"  {ind}\mathsf{{state}}:\; {text} \\"));
                }
            }
            ProtoStmt::ManualRound { round_num, body } => {
                rows.push(r"  \pclb".to_string());
                rows.push(format!(r"  \pcintertext[dotted]{{Round {round_num}}} \\"));
                render_proto_rows(body, parties, depth, rows);
            }
            ProtoStmt::LoopRound { var, range, body } => {
                let loop_hdr = format!(
                    r"{ind}\pcfor {} \in {} \pcdo",
                    render_ident(var),
                    render_expr(&range.node)
                );
                let loop_end = format!(r"{ind}\pcendfor");
                rows.push(r"  \pclb".to_string());
                rows.push(format!(
                    r"  \pcintertext[dotted]{{Looped Rounds ${} \in {}$}} \\",
                    render_ident(var),
                    render_expr(&range.node)
                ));
                if is_two_party {
                    rows.push(format!(r"  {loop_hdr} \< \< \\"));
                } else {
                    rows.push(format!(r"  {loop_hdr} \\"));
                }
                render_proto_rows(body, parties, depth + 1, rows);
                if is_two_party {
                    rows.push(format!(r"  {loop_end} \< \< \\"));
                } else {
                    rows.push(format!(r"  {loop_end} \\"));
                }
            }
            ProtoStmt::Phase { name, body } => {
                rows.push(r"  \pclb".to_string());
                rows.push(format!(
                    r"  \pcintertext[dotted]{{{}}} \\",
                    escape_latex_text(name)
                ));
                render_proto_rows(body, parties, depth, rows);
            }
            ProtoStmt::PartyBlock { party, body } => {
                let stmt_lines: Vec<String> = body
                    .iter()
                    .flat_map(|s| render_stmt_cryptocode(&s.node, depth))
                    .collect();
                if is_two_party {
                    let is_left = parties.first().map(|p| p == party).unwrap_or(true);
                    for line in stmt_lines {
                        if is_left {
                            rows.push(format!(r"  {line} \< \< \\"));
                        } else {
                            rows.push(format!(r"  \< \< {line} \\"));
                        }
                    }
                } else {
                    rows.push(format!(
                        r"  {ind}\textbf{{{}}}: \\",
                        escape_latex_text(party)
                    ));
                    for line in stmt_lines {
                        rows.push(format!(r"  \quad {line} \\"));
                    }
                }
            }
            ProtoStmt::SendArrow { from, to, msg } => {
                let msg_tex = render_expr(&msg.node);
                if is_two_party {
                    let from_idx = parties.iter().position(|p| p == from).unwrap_or(0);
                    let to_idx = parties.iter().position(|p| p == to).unwrap_or(1);
                    if from_idx <= to_idx {
                        rows.push(format!(r"  \< \sendmessageright*{{{msg_tex}}} \< \\"));
                    } else {
                        rows.push(format!(r"  \< \sendmessageleft*{{{msg_tex}}} \< \\"));
                    }
                } else {
                    rows.push(format!(
                        r"  {ind}\mathsf{{{}}} \rightarrow \mathsf{{{}}}: {msg_tex} \\",
                        escape_latex_text(from),
                        escape_latex_text(to)
                    ));
                }
            }
            ProtoStmt::OnHandler {
                trigger,
                args,
                guard,
                body,
            } => {
                let arg_str = args
                    .iter()
                    .map(|a| render_expr(&a.node))
                    .collect::<Vec<_>>()
                    .join(", ");
                let guard_str = guard
                    .as_ref()
                    .map(|g| format!(r"\ \mathbf{{if}}\ {}", render_expr(&g.node)))
                    .unwrap_or_default();
                let hdr = format!(
                    r"{ind}\mathbf{{on}}\ \mathsf{{{}}}({arg_str}){guard_str}:",
                    escape_latex_text(trigger)
                );
                if is_two_party {
                    rows.push(format!(r"  {hdr} \< \< \\"));
                } else {
                    rows.push(format!(r"  {hdr} \\"));
                }
                for s in body {
                    for line in render_stmt_cryptocode(&s.node, depth + 1) {
                        if is_two_party {
                            rows.push(format!(r"  {line} \< \< \\"));
                        } else {
                            rows.push(format!(r"  {line} \\"));
                        }
                    }
                }
            }
            ProtoStmt::Stmt(s) => {
                for line in render_stmt_cryptocode(s, depth) {
                    if is_two_party {
                        rows.push(format!(r"  {line} \< \< \\"));
                    } else {
                        rows.push(format!(r"  {line} \\"));
                    }
                }
            }
        }
    }
}


fn render_protocol_cryptocode(
    name: &str,
    params: &[Param],
    realizes: Option<&Spanned<Expr>>,
    requires: &[Spanned<Expr>],
    assuming: &[Spanned<Expr>],
    threat: Option<&str>,
    body: &[Spanned<ProtoStmt>],
    level: Level,
) -> String {
    let mut parties = Vec::new();
    collect_protocol_parties(body, &mut parties);

    let mut rows = Vec::new();
    let is_two_party = parties.len() == 2;
    let push_meta = |rows: &mut Vec<String>, label: &str, value_tex: String| {
        if is_two_party {
            rows.push(format!(r"  \text{{\textbf{{{label}:}} {value_tex}}} \< \< \\"));
        } else {
            rows.push(format!(r"  \text{{\textbf{{{label}:}} {value_tex}}} \\"));
        }
    };
    if let Some(t) = threat {
        push_meta(&mut rows, "Threat", escape_latex_text(t));
    }
    if let Some(r) = realizes {
        push_meta(&mut rows, "Realizes", format!("${}$", render_expr(&r.node)));
    }
    if !assuming.is_empty() {
        let joined = assuming
            .iter()
            .map(|e| format!("${}$", render_expr(&e.node)))
            .collect::<Vec<_>>()
            .join(", ");
        push_meta(&mut rows, "Assuming", joined);
    }
    if !requires.is_empty() {
        let joined = requires
            .iter()
            .map(|e| format!("${}$", render_expr(&e.node)))
            .collect::<Vec<_>>()
            .join(", ");
        push_meta(&mut rows, "Requires", joined);
    }
    if is_two_party {
        rows.push(format!(
            r"  \textbf{{{}}} \< \< \textbf{{{}}} \\",
            escape_latex_text(&parties[0]),
            escape_latex_text(&parties[1])
        ));
    }
    render_proto_rows(body, &parties, 0, &mut rows);

    // Strip trailing `\\` on the very last row if present for clean cryptocode syntax.
    if let Some(last) = rows.last_mut() {
        if let Some(stripped) = last.strip_suffix(r" \\") {
            *last = stripped.to_string();
        }
    }

    let param_str = if params.is_empty() {
        String::new()
    } else {
        format!("$({})$", format_params(params))
    };
    let draft = draft_tag(level);
    let safe_label = sanitize_latex_label(name);

    format!(
        concat!(
            "\\begin{{figure}}[t]\n",
            "\\centering\n",
            "\\procedure[linenumbering, codesize=\\small]{{\n",
            "  Protocol $\\mathsf{{{name}}}${param_str}{draft}\n",
            "}}{{\n",
            "{body}\n",
            "}}\n",
            "\\caption{{Protocol $\\mathsf{{{name}}}${draft} (auto-generated by ProofOven).}}\n",
            "\\label{{fig:{label}}}\n",
            "\\end{{figure}}\n"
        ),
        name = escape_latex_text(name),
        param_str = param_str,
        draft = draft,
        body = rows.join("\n"),
        label = safe_label,
    )
}

fn render_game_cryptocode(
    name: &str,
    params: &[Param],
    base: Option<&Spanned<Expr>>,
    patches: &[Spanned<GamePatch>],
    body: &[Spanned<Stmt>],
    level: Level,
) -> String {
    let mut lines = render_game_patch_lines(patches, 0)
        .into_iter()
        .map(|l| format!("  {l}"))
        .collect::<Vec<_>>();
    for s in body {
        for l in render_stmt_cryptocode(&s.node, 0) {
            lines.push(format!("  {l}"));
        }
    }

    let body_tex = lines.join(" \\\\\n");
    let param_str = if params.is_empty() {
        String::new()
    } else {
        format!("({})", format_params(params))
    };
    let base_str = base
        .map(|b| format!(r" (from ${}$)", render_expr(&b.node)))
        .unwrap_or_default();
    let draft = draft_tag(level);

    format!(
        concat!(
            "\\procedure[linenumbering]{{\n",
            "  $\\mathsf{{{name}}}{param_str}${base_str}{draft}\n",
            "}}{{\n",
            "{body}\n",
            "}}\n"
        ),
        name = escape_latex_text(name),
        param_str = param_str,
        base_str = base_str,
        draft = draft,
        body = body_tex,
    )
}

fn render_fn_cryptocode(
    name: &str,
    params: &[Param],
    body: &[Spanned<Stmt>],
    level: Level,
) -> String {
    let lines: Vec<String> = body
        .iter()
        .flat_map(|s| render_stmt_cryptocode(&s.node, 0))
        .map(|l| format!("  {l}"))
        .collect();
    let param_str = format_params(params);
    let draft = draft_tag(level);

    format!(
        concat!(
            "\\procedure[linenumbering]{{\n",
            "  $\\mathsf{{{name}}}({param_str})${draft}\n",
            "}}{{\n",
            "{body}\n",
            "}}\n"
        ),
        name = escape_latex_text(name),
        param_str = param_str,
        draft = draft,
        body = lines.join(" \\\\\n"),
    )
}

fn render_fallback_proto_item(item: &ProtoItem, level: Level) -> String {
    let draft = draft_tag(level);
    let parties_tex = item
        .parties
        .iter()
        .map(|p| format!(r"\textbf{{{}}}", escape_latex_text(p)))
        .collect::<Vec<_>>()
        .join(r",\; ");
    let rounds_tex = ascii_to_latex_math(&item.rounds_expr);
    let safe_label = sanitize_latex_label(&item.name);
    format!(
        concat!(
            "\\begin{{figure}}[t]\n",
            "\\centering\n",
            "\\procedure[linenumbering, codesize=\\small]{{\n",
            "  Protocol $\\mathsf{{{name}}}${draft}\n",
            "}}{{\n",
            "  \\text{{Parties: }} {parties} \\\\\n",
            "  \\text{{Rounds: }} ${rounds}$\n",
            "}}\n",
            "\\caption{{Protocol $\\mathsf{{{name}}}${draft} (auto-generated by ProofOven).}}\n",
            "\\label{{fig:{label}}}\n",
            "\\end{{figure}}\n"
        ),
        name = escape_latex_text(&item.name),
        draft = draft,
        parties = parties_tex,
        rounds = rounds_tex,
        label = safe_label,
    )
}

fn render_decls_cryptocode(decls: &[Spanned<TopDecl>], level: Level, blocks: &mut Vec<String>) {
    for decl in decls {
        match &decl.node {
            TopDecl::Protocol {
                name,
                params,
                realizes,
                requires,
                assuming,
                threat,
                body,
                ..
            } => {
                blocks.push(render_protocol_cryptocode(
                    name,
                    params,
                    realizes.as_ref(),
                    requires,
                    assuming,
                    threat.as_deref(),
                    body,
                    level,
                ));
            }
            TopDecl::Functionality {
                name, params, body, ..
            } => {
                blocks.push(render_protocol_cryptocode(
                    name,
                    params,
                    None,
                    &[],
                    &[],
                    None,
                    body,
                    level,
                ));
            }
            TopDecl::Game {
                name,
                params,
                base,
                patches,
                body,
                ..
            } => {
                blocks.push(render_game_cryptocode(
                    name,
                    params,
                    base.as_ref(),
                    patches,
                    body,
                    level,
                ));
            }
            TopDecl::Theorem {
                name,
                params,
                headers,
                proof,
                ..
            } => {
                blocks.push(render_theorem_or_lemma(
                    "Theorem", name, params, headers, proof, level,
                ));
            }
            TopDecl::Lemma {
                name,
                params,
                headers,
                proof,
                ..
            } => {
                blocks.push(render_theorem_or_lemma(
                    "Lemma", name, params, headers, proof, level,
                ));
            }
            TopDecl::Reduction {
                name,
                params,
                assumption,
                body,
                methods,
                ..
            } => {
                blocks.push(render_reduction_cryptocode(
                    name,
                    params,
                    assumption.as_ref(),
                    body,
                    methods,
                    level,
                ));
            }
            TopDecl::Simulator {
                name,
                for_proto,
                realizing,
                synthesize,
                body,
                ..
            } => {
                blocks.push(render_simulator_cryptocode(
                    name,
                    for_proto,
                    realizing,
                    *synthesize,
                    body,
                    level,
                ));
            }
            TopDecl::Assumption {
                name,
                params,
                body,
                games,
                ..
            } => {
                blocks.push(render_assumption_cryptocode(
                    name, params, body, games, level,
                ));
            }
            TopDecl::Fn {
                name, params, body, ..
            } => {
                blocks.push(render_fn_cryptocode(name, params, body, level));
            }
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. }
            | TopDecl::Algebra { body, .. } => {
                render_decls_cryptocode(body, level, blocks);
            }
            _ => {}
        }
    }
}

/// Render all protocols, games, theorems, lemmas, reductions, simulators, assumptions,
/// and procedures in `TypedIr` into publication-ready Overleaf `cryptocode` LaTeX.
pub fn render_cryptocode(ir: &TypedIr) -> String {
    let has_admit = decls_contain_admit(&ir.ast.items)
        || ir.theorem_items.iter().any(|t| t.admit_count > 0);
    let mut out = String::new();
    out.push_str(
        "% Required: \\usepackage[advantage, operators, keys, sets, adversary, primitives, events, lambda]{cryptocode}\n",
    );
    if ir.level == Level::L0 || has_admit {
        out.push_str("% Draft warning: unresolved admits or L0 prototype tagged with \\PODraft\n");
        out.push_str("\\providecommand{\\PODraft}[1]{\\textcolor{red}{\\textbf{[DRAFT: #1]}}}\n");
    }
    if has_admit {
        out.push_str("\\providecommand{\\POAdmit}[1]{\\textcolor{red}{\\textbf{[ADMIT: #1]}}}\n");
    }
    out.push('\n');

    let mut blocks = Vec::new();
    render_decls_cryptocode(&ir.ast.items, ir.level, &mut blocks);

    if blocks.is_empty() {
        for item in &ir.proto_items {
            blocks.push(render_fallback_proto_item(item, ir.level));
        }
    }

    if blocks.is_empty() && ir.level == Level::L0 {
        blocks.push("\\PODraft{L0 Prototype — Empty Specification}\n".to_string());
    }

    out.push_str(&blocks.join("\n"));
    out
}
