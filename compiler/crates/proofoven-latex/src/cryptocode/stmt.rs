use super::expr::{render_call_args, render_expr, render_pattern};
use super::text::{escape_latex_text, indent_quads};
use proofoven_syntax::ast::Stmt;

/// Render a single statement into one or more `cryptocode` math lines.
pub fn render_stmt_cryptocode(stmt: &Stmt, depth: usize) -> Vec<String> {
    let ind = indent_quads(depth);
    match stmt {
        Stmt::Assign { pattern, value, .. } => {
            vec![format!(
                r"{ind}{} \gets {}",
                render_pattern(pattern),
                render_expr(&value.node)
            )]
        }
        Stmt::Sample { pattern, dist, .. } => {
            vec![format!(
                r"{ind}{} \sample {}",
                render_pattern(pattern),
                render_expr(&dist.node)
            )]
        }
        Stmt::Recv { pattern, source, .. } => {
            vec![format!(
                r"{ind}{} \gets \mathsf{{recv}}({})",
                render_pattern(pattern),
                render_expr(&source.node)
            )]
        }
        Stmt::Verify { cond, abort_msg } => {
            let note = abort_msg
                .as_ref()
                .map(|m| format!(r"\; \text{{(\texttt{{{}}})}}", escape_latex_text(m)))
                .unwrap_or_default();
            vec![format!(
                r"{ind}\pcif \neg ({}) \pcthen \pcabort{note} \pcendif",
                render_expr(&cond.node)
            )]
        }
        Stmt::Assert { cond, .. } => {
            vec![format!(r"{ind}\pcassert {}", render_expr(&cond.node))]
        }
        Stmt::Print(es) | Stmt::Log(es) => {
            let joined = es
                .iter()
                .map(|e| render_expr(&e.node))
                .collect::<Vec<_>>()
                .join(", ");
            vec![format!(r"{ind}\mathsf{{log}}({joined})")]
        }
        Stmt::Output(e) => vec![format!(r"{ind}\pcreturn {}", render_expr(&e.node))],
        Stmt::Deliver { party, msg } => vec![format!(
            r"{ind}\mathsf{{deliver}}({}) \rightarrow \mathsf{{{}}}",
            render_expr(&msg.node),
            escape_latex_text(party)
        )],
        Stmt::Leak(args) => vec![format!(r"{ind}\mathsf{{leak}}({})", render_call_args(args))],
        Stmt::Send { msg, to } => vec![format!(
            r"{ind}\mathsf{{send}}({}) \rightarrow \mathsf{{{}}}",
            render_expr(&msg.node),
            escape_latex_text(to)
        )],
        Stmt::Yield(e) => vec![format!(r"{ind}\mathsf{{yield}}\ {}", render_expr(&e.node))],
        Stmt::Return(Some(e)) => vec![format!(r"{ind}\pcreturn {}", render_expr(&e.node))],
        Stmt::Return(None) => vec![format!(r"{ind}\pcreturn \bot")],
        Stmt::Abort(Some(msg)) => vec![format!(
            r"{ind}\pcabort\; \text{{(\texttt{{{}}})}}",
            escape_latex_text(msg)
        )],
        Stmt::Abort(None) => vec![format!(r"{ind}\pcabort")],
        Stmt::Break(_) => vec![format!(r"{ind}\mathbf{{break}}")],
        Stmt::Continue => vec![format!(r"{ind}\mathbf{{continue}}")],
        Stmt::For { var, iter, body } => {
            let mut lines = vec![format!(
                r"{ind}\pcfor {} \in {} \pcdo",
                render_pattern(var),
                render_expr(&iter.node)
            )];
            for s in body {
                lines.extend(render_stmt_cryptocode(&s.node, depth + 1));
            }
            lines.push(format!(r"{ind}\pcendfor"));
            lines
        }
        Stmt::While { cond, body, .. } => {
            let mut lines = vec![format!(r"{ind}\pcwhile {} \pcdo", render_expr(&cond.node))];
            for s in body {
                lines.extend(render_stmt_cryptocode(&s.node, depth + 1));
            }
            lines.push(format!(r"{ind}\pcendwhile"));
            lines
        }
        Stmt::Loop { body } => {
            let mut lines = vec![format!(r"{ind}\mathbf{{loop}}")];
            for s in body {
                lines.extend(render_stmt_cryptocode(&s.node, depth + 1));
            }
            lines.push(format!(r"{ind}\mathbf{{endloop}}"));
            lines
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let mut lines = vec![format!(r"{ind}\pcif {} \pcthen", render_expr(&cond.node))];
            for s in then_branch {
                lines.extend(render_stmt_cryptocode(&s.node, depth + 1));
            }
            if let Some(eb) = else_branch {
                lines.push(format!(r"{ind}\pcelse"));
                for s in eb {
                    lines.extend(render_stmt_cryptocode(&s.node, depth + 1));
                }
            }
            lines.push(format!(r"{ind}\pcendif"));
            lines
        }
        Stmt::Match { scrutinee, arms } => {
            let mut lines = vec![format!(
                r"{ind}\mathbf{{match}}\ {}",
                render_expr(&scrutinee.node)
            )];
            for (pat, arm_body) in arms {
                lines.push(format!(
                    r"{}\mathbf{{case}}\ {} \Rightarrow",
                    indent_quads(depth + 1),
                    render_pattern(pat)
                ));
                for s in arm_body {
                    lines.extend(render_stmt_cryptocode(&s.node, depth + 2));
                }
            }
            lines
        }
        Stmt::StepRound { round } => {
            vec![format!(r"{ind}\mathsf{{step}}({})", render_expr(&round.node))]
        }
        Stmt::Time { expr, .. } => {
            vec![format!(r"{ind}\mathsf{{time}}({})", render_expr(&expr.node))]
        }
        Stmt::BigO { target, .. } => {
            vec![format!(r"{ind}O({})", render_expr(&target.node))]
        }
        Stmt::Plot { args } => vec![format!(r"{ind}\mathsf{{plot}}({})", render_call_args(args))],
        Stmt::Expr(e) => vec![format!("{ind}{}", render_expr(&e.node))],
    }
}
