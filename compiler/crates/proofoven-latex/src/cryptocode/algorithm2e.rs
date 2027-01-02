use super::expr::{render_expr, render_pattern};
use super::stmt::render_stmt_cryptocode;
use super::text::{draft_tag, escape_latex_text, format_params, render_ident};
use proofoven_ir::TypedIr;
use proofoven_syntax::ast::{Level, ProtoStmt, Spanned, Stmt, TopDecl};

fn render_stmt_algorithm2e(stmt: &Stmt, indent: usize) -> Vec<String> {
    let pad = "  ".repeat(indent);
    match stmt {
        Stmt::Assign { pattern, value, .. } => vec![format!(
            "{pad}${} \\gets {}$\\;",
            render_pattern(pattern),
            render_expr(&value.node)
        )],
        Stmt::Sample { pattern, dist, .. } => vec![format!(
            "{pad}${} \\sample {}$\\;",
            render_pattern(pattern),
            render_expr(&dist.node)
        )],
        Stmt::Verify { cond, .. } => vec![format!(
            "{pad}\\If{{$\\neg ({})$}}{{\\textbf{{abort}}\\;}}",
            render_expr(&cond.node)
        )],
        Stmt::Output(e) | Stmt::Return(Some(e)) => {
            vec![format!("{pad}\\Return{{${}$}}\\;", render_expr(&e.node))]
        }
        Stmt::Abort(_) => vec![format!("{pad}\\textbf{{abort}}\\;")] ,
        Stmt::For { var, iter, body } => {
            let mut lines = vec![format!(
                "{pad}\\For{{${} \\in {}$}}{{",
                render_pattern(var),
                render_expr(&iter.node)
            )];
            for s in body {
                lines.extend(render_stmt_algorithm2e(&s.node, indent + 1));
            }
            lines.push(format!("{pad}}}"));
            lines
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let mut lines = vec![format!("{pad}\\If{{${}$}}{{", render_expr(&cond.node))];
            for s in then_branch {
                lines.extend(render_stmt_algorithm2e(&s.node, indent + 1));
            }
            if let Some(eb) = else_branch {
                lines.push(format!("{pad}}}\\Else{{"));
                for s in eb {
                    lines.extend(render_stmt_algorithm2e(&s.node, indent + 1));
                }
            }
            lines.push(format!("{pad}}}"));
            lines
        }
        other => render_stmt_cryptocode(other, 0)
            .into_iter()
            .map(|l| format!("{pad}${l}$\\;"))
            .collect(),
    }
}

fn render_proto_algorithm2e(body: &[Spanned<ProtoStmt>], indent: usize, lines: &mut Vec<String>) {
    let pad = "  ".repeat(indent);
    for stmt in body {
        match &stmt.node {
            ProtoStmt::ManualRound { round_num, body } => {
                lines.push(format!("{pad}\\tcp{{Round {round_num}}}"));
                render_proto_algorithm2e(body, indent, lines);
            }
            ProtoStmt::LoopRound { var, range, body } => {
                lines.push(format!(
                    "{pad}\\For{{${} \\in {}$}}{{",
                    render_ident(var),
                    render_expr(&range.node)
                ));
                render_proto_algorithm2e(body, indent + 1, lines);
                lines.push(format!("{pad}}}"));
            }
            ProtoStmt::Phase { name, body } => {
                lines.push(format!("{pad}\\tcp{{{}}}", escape_latex_text(name)));
                render_proto_algorithm2e(body, indent, lines);
            }
            ProtoStmt::PartyBlock { party, body } => {
                lines.push(format!("{pad}\\tcp{{Party {}}}", escape_latex_text(party)));
                for s in body {
                    lines.extend(render_stmt_algorithm2e(&s.node, indent));
                }
            }
            ProtoStmt::SendArrow { from, to, msg } => {
                lines.push(format!(
                    "{pad}$\\mathsf{{{}}} \\rightarrow \\mathsf{{{}}}: {}$\\;",
                    escape_latex_text(from),
                    escape_latex_text(to),
                    render_expr(&msg.node)
                ));
            }
            ProtoStmt::State(bindings) => {
                for (k, v) in bindings {
                    lines.push(format!(
                        "{pad}${} \\gets {}$\\;",
                        render_ident(k),
                        render_expr(&v.node)
                    ));
                }
            }
            ProtoStmt::OnHandler { trigger, body, .. } => {
                lines.push(format!("{pad}\\tcp{{on {}}}", escape_latex_text(trigger)));
                for s in body {
                    lines.extend(render_stmt_algorithm2e(&s.node, indent + 1));
                }
            }
            ProtoStmt::Stmt(s) => lines.extend(render_stmt_algorithm2e(s, indent)),
        }
    }
}

/// Render protocols/functions in `algorithm2e` style for venues that prefer it over `cryptocode`.
pub fn render_algorithm2e(ir: &TypedIr) -> String {
    let mut out = String::from("% Required: \\usepackage[ruled,vlined]{algorithm2e}\n");
    if ir.level == Level::L0 {
        out.push_str("\\providecommand{\\PODraft}[1]{\\textcolor{red}{\\textbf{[DRAFT: #1]}}}\n");
    }
    out.push('\n');
    let draft = draft_tag(ir.level);

    fn visit(decls: &[Spanned<TopDecl>], draft: &str, out: &mut String) {
        for decl in decls {
            match &decl.node {
                TopDecl::Protocol {
                    name, params, body, ..
                }
                | TopDecl::Functionality {
                    name, params, body, ..
                } => {
                    let mut lines = Vec::new();
                    render_proto_algorithm2e(body, 1, &mut lines);
                    let safe_label = name.to_lowercase().replace('_', "-");
                    out.push_str(&format!(
                        concat!(
                            "\\begin{{algorithm}}[t]\n",
                            "\\DontPrintSemicolon\n",
                            "\\caption{{Protocol $\\mathsf{{{name}}}${draft}}}\n",
                            "\\label{{alg:{label}}}\n",
                            "\\KwIn{{${params}$}}\n",
                            "{body}\n",
                            "\\end{{algorithm}}\n\n"
                        ),
                        name = escape_latex_text(name),
                        draft = draft,
                        label = safe_label,
                        params = format_params(params),
                        body = lines.join("\n"),
                    ));
                }
                TopDecl::Fn {
                    name, params, body, ..
                } => {
                    let lines: Vec<String> = body
                        .iter()
                        .flat_map(|s| render_stmt_algorithm2e(&s.node, 1))
                        .collect();
                    let safe_label = name.to_lowercase().replace('_', "-");
                    out.push_str(&format!(
                        concat!(
                            "\\begin{{algorithm}}[t]\n",
                            "\\DontPrintSemicolon\n",
                            "\\caption{{Algorithm $\\mathsf{{{name}}}${draft}}}\n",
                            "\\label{{alg:{label}}}\n",
                            "\\KwIn{{${params}$}}\n",
                            "{body}\n",
                            "\\end{{algorithm}}\n\n"
                        ),
                        name = escape_latex_text(name),
                        draft = draft,
                        label = safe_label,
                        params = format_params(params),
                        body = lines.join("\n"),
                    ));
                }
                TopDecl::Module { body, .. }
                | TopDecl::Scheme { body, .. }
                | TopDecl::Impl { body, .. } => visit(body, draft, out),
                _ => {}
            }
        }
    }

    visit(&ir.ast.items, draft, &mut out);
    out
}
