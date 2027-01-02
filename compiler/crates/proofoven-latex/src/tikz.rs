use proofoven_ir::{ProtoItem, TypedIr};
use proofoven_syntax::ast::{Level, ProtoStmt, Spanned, TopDecl};

use crate::cryptocode::{
    ascii_to_latex_math, escape_latex_text, render_expr, render_ident, sanitize_latex_label,
};

#[derive(Debug, Clone)]
enum SequenceStep {
    RoundBanner(String),
    LoopStart { label: String },
    LoopEnd,
    Message {
        from: String,
        to: String,
        label_tex: String,
    },
}

fn collect_sequence(
    body: &[Spanned<ProtoStmt>],
    parties: &mut Vec<String>,
    steps: &mut Vec<SequenceStep>,
) {
    for stmt in body {
        match &stmt.node {
            ProtoStmt::PartyBlock { party, .. } => {
                if !parties.contains(party) {
                    parties.push(party.clone());
                }
            }
            ProtoStmt::SendArrow { from, to, msg } => {
                if !parties.contains(from) {
                    parties.push(from.clone());
                }
                if !parties.contains(to) {
                    parties.push(to.clone());
                }
                steps.push(SequenceStep::Message {
                    from: from.clone(),
                    to: to.clone(),
                    label_tex: render_expr(&msg.node),
                });
            }
            ProtoStmt::ManualRound { round_num, body } => {
                steps.push(SequenceStep::RoundBanner(format!("Round {round_num}")));
                collect_sequence(body, parties, steps);
            }
            ProtoStmt::LoopRound { var, range, body } => {
                steps.push(SequenceStep::LoopStart {
                    label: format!(
                        r"Loop ${} \in {}$",
                        render_ident(var),
                        render_expr(&range.node)
                    ),
                });
                collect_sequence(body, parties, steps);
                steps.push(SequenceStep::LoopEnd);
            }
            ProtoStmt::Phase { name, body } => {
                steps.push(SequenceStep::RoundBanner(escape_latex_text(name)));
                collect_sequence(body, parties, steps);
            }
            ProtoStmt::State(_) | ProtoStmt::OnHandler { .. } | ProtoStmt::Stmt(_) => {}
        }
    }
}

fn render_single_diagram(
    name: &str,
    parties: &[String],
    steps: &[SequenceStep],
    level: Level,
) -> String {
    let mut out = String::new();
    let draft_note = if level == Level::L0 {
        r" \PODraft{L0 Prototype}"
    } else {
        ""
    };

    let spacing_cm: f64 = 4.5;
    let total_steps = steps
        .iter()
        .filter(|s| !matches!(s, SequenceStep::LoopEnd))
        .count()
        .max(1);
    let max_depth_cm = (total_steps as f64) * 1.15 + 1.2;

    out.push_str("\\begin{figure}[t]\n");
    out.push_str("\\centering\n");
    out.push_str("\\begin{tikzpicture}[\n");
    out.push_str("  party/.style={draw, rounded corners=2pt, fill=gray!10, minimum width=2.2cm, minimum height=0.75cm, font=\\bfseries\\small},\n");
    out.push_str("  lifeline/.style={dashed, gray!70, thick},\n");
    out.push_str("  msgarrow/.style={->, >=stealth, thick},\n");
    out.push_str("  roundlabel/.style={font=\\footnotesize\\itshape, text=black!75, fill=white, inner sep=2pt},\n");
    out.push_str("  loopbox/.style={draw=blue!45!black, dashed, rounded corners=2pt}\n");
    out.push_str("]\n");

    // Draw participant headers and vertical lifelines.
    for (idx, party) in parties.iter().enumerate() {
        let x = (idx as f64) * spacing_cm;
        out.push_str(&format!(
            "  \\node[party] (P{idx}) at ({x:.2}, 0) {{{}}};\n",
            escape_latex_text(party)
        ));
        out.push_str(&format!(
            "  \\draw[lifeline] (P{idx}.south) -- ({x:.2}, -{max_depth_cm:.2});\n"
        ));
    }

    let left_x = -0.8_f64;
    let right_x = ((parties.len().saturating_sub(1)) as f64) * spacing_cm + 0.8;
    let mid_x = (left_x + right_x) / 2.0;

    let mut y = 1.0_f64;
    let mut loop_stack: Vec<(f64, String)> = Vec::new();

    for step in steps {
        match step {
            SequenceStep::RoundBanner(label) => {
                out.push_str(&format!(
                    "  \\draw[dotted, gray!60] ({left_x:.2}, -{y:.2}) -- ({right_x:.2}, -{y:.2});\n"
                ));
                out.push_str(&format!(
                    "  \\node[roundlabel] at ({mid_x:.2}, -{y:.2}) {{{label}}};\n"
                ));
                y += 0.9;
            }
            SequenceStep::LoopStart { label } => {
                loop_stack.push((y - 0.35, label.clone()));
                out.push_str(&format!(
                    "  \\node[roundlabel, anchor=west] at ({:.2}, -{y:.2}) {{{label}}};\n",
                    left_x + 0.15
                ));
                y += 0.85;
            }
            SequenceStep::LoopEnd => {
                if let Some((top_y, _)) = loop_stack.pop() {
                    let bot_y = y - 0.15;
                    out.push_str(&format!(
                        "  \\draw[loopbox] ({left_x:.2}, -{top_y:.2}) rectangle ({right_x:.2}, -{bot_y:.2});\n"
                    ));
                    y += 0.45;
                }
            }
            SequenceStep::Message {
                from,
                to,
                label_tex,
            } => {
                let from_idx = parties.iter().position(|p| p == from).unwrap_or(0);
                let to_idx = parties.iter().position(|p| p == to).unwrap_or(0);
                let x_from = (from_idx as f64) * spacing_cm;
                let x_to = (to_idx as f64) * spacing_cm;

                if from_idx == to_idx {
                    out.push_str(&format!(
                        "  \\draw[msgarrow] ({x_from:.2}, -{y:.2}) .. controls ({:.2}, -{:.2}) and ({:.2}, -{:.2}) .. ({x_from:.2}, -{:.2}) node[midway, right, font=\\small] {{${label_tex}$}};\n",
                        x_from + 1.0,
                        y + 0.1,
                        x_from + 1.0,
                        y + 0.55,
                        y + 0.65
                    ));
                    y += 1.25;
                } else {
                    out.push_str(&format!(
                        "  \\draw[msgarrow] ({x_from:.2}, -{y:.2}) -- node[above, midway, font=\\small] {{${label_tex}$}} ({x_to:.2}, -{y:.2});\n"
                    ));
                    y += 1.15;
                }
            }
        }
    }

    out.push_str("\\end{tikzpicture}\n");
    let safe_label = sanitize_latex_label(name);
    out.push_str(&format!(
        "\\caption{{Message-flow sequence diagram for $\\mathsf{{{}}}${draft_note}.}}\n",
        escape_latex_text(name)
    ));
    out.push_str(&format!("\\label{{fig:tikz-{safe_label}}}\n"));
    out.push_str("\\end{figure}\n");
    out
}

fn render_fallback_proto_item_tikz(item: &ProtoItem, level: Level) -> String {
    let parties = if item.parties.is_empty() {
        vec!["Client".to_string(), "Server".to_string()]
    } else {
        item.parties.clone()
    };
    let steps = vec![SequenceStep::RoundBanner(format!(
        "Rounds: ${}$",
        ascii_to_latex_math(&item.rounds_expr)
    ))];
    render_single_diagram(&item.name, &parties, &steps, level)
}

fn visit_protocols(
    decls: &[Spanned<TopDecl>],
    proto_items: &[ProtoItem],
    level: Level,
    diagrams: &mut Vec<String>,
) {
    for decl in decls {
        match &decl.node {
            TopDecl::Protocol { name, body, .. } | TopDecl::Functionality { name, body, .. } => {
                let mut parties = proto_items
                    .iter()
                    .find(|p| p.name == *name)
                    .map(|p| p.parties.clone())
                    .unwrap_or_default();
                let mut steps = Vec::new();
                collect_sequence(body, &mut parties, &mut steps);
                if parties.is_empty() {
                    parties.push("Party".to_string());
                }
                diagrams.push(render_single_diagram(name, &parties, &steps, level));
            }
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                visit_protocols(body, proto_items, level, diagrams);
            }
            _ => {}
        }
    }
}

/// Generate clean TikZ multi-party message-flow sequence diagrams from `TypedIr`.
pub fn render_tikz(ir: &TypedIr) -> String {
    let mut out = String::from("% Required: \\usepackage{tikz}\n");
    if ir.level == Level::L0 {
        out.push_str("\\providecommand{\\PODraft}[1]{\\textcolor{red}{\\textbf{[DRAFT: #1]}}}\n");
    }
    out.push('\n');

    let mut diagrams = Vec::new();
    visit_protocols(&ir.ast.items, &ir.proto_items, ir.level, &mut diagrams);

    if diagrams.is_empty() {
        for item in &ir.proto_items {
            diagrams.push(render_fallback_proto_item_tikz(item, ir.level));
        }
    }

    if diagrams.is_empty() {
        out.push_str("% No protocol message flows present in TypedIr.\n");
    } else {
        out.push_str(&diagrams.join("\n"));
    }

    out
}
