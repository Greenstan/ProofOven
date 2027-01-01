use proofoven_ir::{ProtoItem, TypedIr};
use proofoven_syntax::ast::{
    BinOp, CallArg, Expr, GamePatch, LambdaBody, Level, Param, Pattern, ProtoStmt, Spanned, Stmt,
    TopDecl, TypeArg, TypeExpr, UnaryOp,
};

/// Escape plain text for safe LaTeX prose/labels outside math mode.
pub fn escape_latex_text(input: &str) -> String {
    let mut out = String::with_capacity(input.len() + 8);
    for ch in input.chars() {
        match ch {
            '\\' => out.push_str(r"\textbackslash{}"),
            '{' => out.push_str(r"\{"),
            '}' => out.push_str(r"\}"),
            '_' => out.push_str(r"\_"),
            '&' => out.push_str(r"\&"),
            '%' => out.push_str(r"\%"),
            '#' => out.push_str(r"\#"),
            '$' => out.push_str(r"\$"),
            '~' => out.push_str(r"\textasciitilde{}"),
            '^' => out.push_str(r"\textasciicircum{}"),
            _ => out.push(ch),
        }
    }
    out
}

/// Convert keyboard-ASCII ProofOven operators and Greek names inside a formula
/// string into textbook LaTeX math notation.
///
/// Handles:
/// - `xor` -> `\oplus`
/// - `<-$` -> `\sample`
/// - `->` -> `\rightarrow`
/// - `<-` -> `\gets`
/// - `inter` -> `\cap`
/// - `union` -> `\cup`
/// - `<=` -> `\le`
/// - `>=` -> `\ge`
/// - `!=` -> `\neq`
/// - `~=` -> `\approx_c`
/// - `<=>` -> `\Leftrightarrow`
/// - `=>` -> `\Rightarrow`
/// - `delta` -> `\delta`
/// - `lambda` -> `\lambda`
pub fn ascii_to_latex_text(input: &str) -> String {
    let bytes = input.as_bytes();
    let len = bytes.len();
    let mut i = 0;
    let mut out = String::with_capacity(input.len() + 16);

    while i < len {
        // Preserve already-escaped LaTeX control sequences verbatim.
        if bytes[i] == b'\\' {
            out.push('\\');
            i += 1;
            while i < len && bytes[i].is_ascii_alphabetic() {
                out.push(bytes[i] as char);
                i += 1;
            }
            continue;
        }

        let rest = &input[i..];

        // Multi-character symbolic operators (longest first).
        if rest.starts_with("<-$") {
            out.push_str(r"\sample");
            i += 3;
            continue;
        }
        if rest.starts_with("<=>") {
            out.push_str(r"\Leftrightarrow");
            i += 3;
            continue;
        }
        if rest.starts_with("->") {
            out.push_str(r"\rightarrow");
            i += 2;
            continue;
        }
        if rest.starts_with("<-") {
            out.push_str(r"\gets");
            i += 2;
            continue;
        }
        if rest.starts_with("<=") {
            out.push_str(r"\le");
            i += 2;
            continue;
        }
        if rest.starts_with(">=") {
            out.push_str(r"\ge");
            i += 2;
            continue;
        }
        if rest.starts_with("!=") {
            out.push_str(r"\neq");
            i += 2;
            continue;
        }
        if rest.starts_with("~=") {
            out.push_str(r"\approx_c");
            i += 2;
            continue;
        }
        if rest.starts_with("=>") {
            out.push_str(r"\Rightarrow");
            i += 2;
            continue;
        }
        if rest.starts_with("++") {
            out.push_str(r"\parallel");
            i += 2;
            continue;
        }

        // Identifier / keyword token scan.
        if bytes[i].is_ascii_alphabetic() {
            let start = i;
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let word = &input[start..i];
            match word {
                "xor" => out.push_str(r"\oplus"),
                "inter" => out.push_str(r"\cap"),
                "union" => out.push_str(r"\cup"),
                "delta" => out.push_str(r"\delta"),
                "Delta" => out.push_str(r"\Delta"),
                "lambda" => out.push_str(r"\lambda"),
                "Lambda" => out.push_str(r"\Lambda"),
                "kappa" => out.push_str(r"\kappa"),
                "sigma" => out.push_str(r"\sigma"),
                "epsilon" => out.push_str(r"\varepsilon"),
                "theta" => out.push_str(r"\theta"),
                "alpha" => out.push_str(r"\alpha"),
                "beta" => out.push_str(r"\beta"),
                "gamma" => out.push_str(r"\gamma"),
                "in" => out.push_str(r"\in"),
                _ => out.push_str(word),
            }
            continue;
        }

        let Some(ch) = rest.chars().next() else {
            break;
        };
        out.push(ch);
        i += ch.len_utf8();
    }

    out
}

/// Render an identifier in LaTeX math mode, mapping Greek names and subscripts cleanly.
pub fn render_ident(name: &str) -> String {
    match name {
        "delta" => return r"\delta".to_string(),
        "Delta" => return r"\Delta".to_string(),
        "lambda" => return r"\lambda".to_string(),
        "Lambda" => return r"\Lambda".to_string(),
        "kappa" => return r"\kappa".to_string(),
        "sigma" => return r"\sigma".to_string(),
        "Sigma" => return r"\Sigma".to_string(),
        "pi" => return r"\pi".to_string(),
        "Pi" => return r"\Pi".to_string(),
        "eps" | "epsilon" => return r"\varepsilon".to_string(),
        "mu" => return r"\mu".to_string(),
        "rho" => return r"\rho".to_string(),
        "theta" => return r"\theta".to_string(),
        "tau" => return r"\tau".to_string(),
        "alpha" => return r"\alpha".to_string(),
        "beta" => return r"\beta".to_string(),
        "gamma" => return r"\gamma".to_string(),
        "omega" => return r"\omega".to_string(),
        "phi" => return r"\phi".to_string(),
        "psi" => return r"\psi".to_string(),
        "bot" => return r"\bot".to_string(),
        "Z_p" => return r"\mathbb{Z}_p".to_string(),
        "Z_q" => return r"\mathbb{Z}_q".to_string(),
        "Z_p_star" => return r"\mathbb{Z}_p^*".to_string(),
        "Z_q_star" => return r"\mathbb{Z}_q^*".to_string(),
        _ => {}
    }

    if let Some((base, sub)) = name.split_once('_') {
        if !sub.contains('_') && !base.is_empty() && !sub.is_empty() {
            let rendered_base = if base == "Z" {
                r"\mathbb{Z}".to_string()
            } else if base.len() <= 2 || is_greek(base) {
                render_ident(base)
            } else {
                format!(r"\mathsf{{{}}}", escape_latex_text(base))
            };
            let rendered_sub = if sub.len() <= 2 || is_greek(sub) {
                render_ident(sub)
            } else {
                format!(r"\mathsf{{{}}}", escape_latex_text(sub))
            };
            return format!("{rendered_base}_{{{rendered_sub}}}");
        }
        return format!(r"\mathsf{{{}}}", escape_latex_text(name));
    }

    if name.len() == 1 {
        name.to_string()
    } else {
        format!(r"\mathsf{{{}}}", escape_latex_text(name))
    }
}

fn is_greek(s: &str) -> bool {
    matches!(
        s,
        "delta"
            | "Delta"
            | "lambda"
            | "Lambda"
            | "kappa"
            | "sigma"
            | "Sigma"
            | "pi"
            | "Pi"
            | "eps"
            | "epsilon"
            | "mu"
            | "rho"
            | "theta"
            | "tau"
            | "alpha"
            | "beta"
            | "gamma"
            | "omega"
            | "phi"
            | "psi"
    )
}

fn render_type_arg(arg: &TypeArg) -> String {
    match arg {
        TypeArg::Type(t) => render_type(t),
        TypeArg::Expr(e) => render_expr(&e.node),
        TypeArg::Named { name, value } => {
            format!("{} = {}", render_ident(name), render_type_arg(value))
        }
        TypeArg::Star => "*".to_string(),
    }
}

pub fn render_type(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named { path, args } => {
            let head = path
                .iter()
                .map(|p| render_ident(p))
                .collect::<Vec<_>>()
                .join(".");
            if args.is_empty() {
                head
            } else {
                let rendered_args = args
                    .iter()
                    .map(render_type_arg)
                    .collect::<Vec<_>>()
                    .join(", ");
                format!(r"{}\langle {} \rangle", head, rendered_args)
            }
        }
        TypeExpr::Bits(Some(e)) => format!(r"\{{0,1\}}^{{{}}}", render_expr(&e.node)),
        TypeExpr::Bits(None) => r"\{0,1\}^*".to_string(),
        TypeExpr::Word(e) => format!(r"\mathsf{{Word}}_{{{}}}", render_expr(&e.node)),
        TypeExpr::Array { elem, len } => match len {
            Some(l) => format!("{}^{{{}}}", render_type(elem), render_expr(&l.node)),
            None => format!("{}^*", render_type(elem)),
        },
        TypeExpr::Tuple(elems) => format!(
            "({})",
            elems.iter().map(render_type).collect::<Vec<_>>().join(r" \times ")
        ),
        TypeExpr::Fn { params, ret } => format!(
            r"({}) \rightarrow {}",
            params.iter().map(render_type).collect::<Vec<_>>().join(", "),
            render_type(ret)
        ),
        TypeExpr::Circuit { input, output } => format!(
            r"\mathsf{{Circuit}}({} \rightarrow {})",
            render_type(input),
            render_type(output)
        ),
        TypeExpr::Share { inner, threshold } => format!(
            r"\llbracket {} \rrbracket_{{{}}}",
            render_type(inner),
            render_expr(&threshold.node)
        ),
    }
}

pub fn render_pattern(pat: &Pattern) -> String {
    match pat {
        Pattern::Ident(s) => render_ident(s),
        Pattern::Wildcard => r"\_".to_string(),
        Pattern::Tuple(ps) => format!(
            "({})",
            ps.iter().map(render_pattern).collect::<Vec<_>>().join(", ")
        ),
        Pattern::Index { base, index } => {
            format!("{}_{{{}}}", render_ident(base), render_expr(&index.node))
        }
        Pattern::Field { base, field } => {
            format!(r"{}.\mathsf{{{}}}", render_ident(base), escape_latex_text(field))
        }
        Pattern::Literal(e) => render_expr(&e.node),
        Pattern::Constructor { name, args } => {
            let rendered_args = args
                .iter()
                .map(render_pattern)
                .collect::<Vec<_>>()
                .join(", ");
            format!(r"\mathsf{{{}}}({})", escape_latex_text(name), rendered_args)
        }
    }
}

fn render_call_args(args: &[CallArg]) -> String {
    args.iter()
        .map(|arg| match &arg.name {
            Some(k) => format!("{} = {}", render_ident(k), render_expr(&arg.value.node)),
            None => render_expr(&arg.value.node),
        })
        .collect::<Vec<_>>()
        .join(", ")
}

/// Render an AST expression into textbook LaTeX math.
pub fn render_expr(expr: &Expr) -> String {
    match expr {
        Expr::Int(n) => n.to_string(),
        Expr::BigInt(s) => s.clone(),
        Expr::Float(f) => format!("{f}"),
        Expr::Bool(true) => r"\mathsf{true}".to_string(),
        Expr::Bool(false) => r"\mathsf{false}".to_string(),
        Expr::Str(s) => format!(r"\text{{``{}''}}", escape_latex_text(s)),
        Expr::Bits { raw, width } => match width {
            Some(w) => format!(r"\texttt{{{}}}_{{{w}}}", escape_latex_text(raw)),
            None => format!(r"\texttt{{{}}}", escape_latex_text(raw)),
        },
        Expr::HexBytes(bs) => {
            use std::fmt::Write as _;
            let mut hex = String::with_capacity(bs.len() * 2);
            for b in bs {
                let _ = write!(&mut hex, "{b:02x}");
            }
            format!(r"\texttt{{0x{hex}}}")
        }
        Expr::Ident(name) => render_ident(name),
        Expr::Unary { op, expr } => {
            let inner = render_expr(&expr.node);
            match op {
                UnaryOp::Neg => format!("-{inner}"),
                UnaryOp::BitNot | UnaryOp::Not => format!(r"\neg {inner}"),
                UnaryOp::Inv => match expr.node {
                    Expr::Binary { .. } | Expr::Unary { .. } => format!("({inner})^{{-1}}"),
                    _ => format!("{inner}^{{-1}}"),
                },
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            let l = render_expr(&lhs.node);
            let r = render_expr(&rhs.node);
            match op {
                BinOp::Pow => match lhs.node {
                    Expr::Binary { .. } | Expr::Unary { .. } => format!("({l})^{{{r}}}"),
                    _ => format!("{l}^{{{r}}}"),
                },
                BinOp::Mul => format!(r"{l} \cdot {r}"),
                BinOp::Div => format!(r"\frac{{{l}}}{{{r}}}"),
                BinOp::Mod => format!(r"{l} \bmod {r}"),
                BinOp::ClMul => format!(r"{l} \otimes {r}"),
                BinOp::Add => format!("{l} + {r}"),
                BinOp::Sub => format!("{l} - {r}"),
                BinOp::RotL => format!(r"{l} \lll {r}"),
                BinOp::RotR => format!(r"{l} \ggg {r}"),
                BinOp::Shl => format!(r"{l} \ll {r}"),
                BinOp::Shr => format!(r"{l} \gg {r}"),
                BinOp::Concat => format!(r"{l} \parallel {r}"),
                BinOp::Inter => format!(r"{l} \cap {r}"),
                BinOp::Union => format!(r"{l} \cup {r}"),
                BinOp::BitAnd => format!(r"{l} \mathbin{{\&}} {r}"),
                BinOp::Xor => format!(r"{l} \oplus {r}"),
                BinOp::BitOr => format!(r"{l} \mid {r}"),
                BinOp::Eq => format!("{l} = {r}"),
                BinOp::Ne => format!(r"{l} \neq {r}"),
                BinOp::Lt => format!("{l} < {r}"),
                BinOp::Le => format!(r"{l} \le {r}"),
                BinOp::Gt => format!("{l} > {r}"),
                BinOp::Ge => format!(r"{l} \ge {r}"),
                BinOp::In => format!(r"{l} \in {r}"),
                BinOp::Indist | BinOp::IndistComp => format!(r"{l} \approx_c {r}"),
                BinOp::IndistStat => format!(r"{l} \approx_s {r}"),
                BinOp::IndistPerf => format!(r"{l} \equiv {r}"),
                BinOp::IsNotion => format!(r"{l} \models {r}"),
                BinOp::And => format!(r"{l} \land {r}"),
                BinOp::Or => format!(r"{l} \lor {r}"),
                BinOp::Implies => format!(r"{l} \Rightarrow {r}"),
                BinOp::Iff => format!(r"{l} \Leftrightarrow {r}"),
                BinOp::Tensor => format!(r"{l} \otimes {r}"),
                BinOp::After => format!(r"{l} \circ {r}"),
            }
        }
        Expr::Call { callee, using, args } => {
            let head = render_expr(&callee.node);
            let sup = if using.is_empty() {
                String::new()
            } else {
                let oracles = using
                    .iter()
                    .map(|(k, _)| render_ident(k))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("^{{{oracles}}}")
            };
            format!("{head}{sup}({})", render_call_args(args))
        }
        Expr::Field { base, field } => {
            format!(
                r"{}.\mathsf{{{}}}",
                render_expr(&base.node),
                escape_latex_text(field)
            )
        }
        Expr::Index { base, index } => {
            format!("{}_{{{}}}", render_expr(&base.node), render_expr(&index.node))
        }
        Expr::Slice { base, start, end } => {
            let s = start
                .as_ref()
                .map(|e| render_expr(&e.node))
                .unwrap_or_default();
            let e = end
                .as_ref()
                .map(|e| render_expr(&e.node))
                .unwrap_or_default();
            format!("{}[{s}..{e}]", render_expr(&base.node))
        }
        Expr::Range {
            start,
            end,
            inclusive,
        } => {
            let s = render_expr(&start.node);
            let e = render_expr(&end.node);
            if *inclusive {
                format!(r"{s}, \dots, {e}")
            } else {
                format!(r"{s}, \dots, {e} - 1")
            }
        }
        Expr::Tuple(elems) => format!(
            "({})",
            elems
                .iter()
                .map(|e| render_expr(&e.node))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Expr::List(elems) => format!(
            r"[\, {} \,]",
            elems
                .iter()
                .map(|e| render_expr(&e.node))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Expr::Set(elems) => format!(
            r"\{{ {} \}}",
            elems
                .iter()
                .map(|e| render_expr(&e.node))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Expr::Map(pairs) => format!(
            r"\{{ {} \}}",
            pairs
                .iter()
                .map(|(k, v)| format!(
                    r"{} \mapsto {}",
                    render_expr(&k.node),
                    render_expr(&v.node)
                ))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Expr::ListComp {
            elem,
            var,
            iter,
            filter,
        } => {
            let f = filter
                .as_ref()
                .map(|fl| format!(r",\ {}", render_expr(&fl.node)))
                .unwrap_or_default();
            format!(
                r"[\, {} \mid {} \in {}{} \,]",
                render_expr(&elem.node),
                render_pattern(var),
                render_expr(&iter.node),
                f
            )
        }
        Expr::SetComp {
            elem,
            var,
            iter,
            filter,
        } => {
            let f = filter
                .as_ref()
                .map(|fl| format!(r",\ {}", render_expr(&fl.node)))
                .unwrap_or_default();
            format!(
                r"\{{ {} \mid {} \in {}{} \}}",
                render_expr(&elem.node),
                render_pattern(var),
                render_expr(&iter.node),
                f
            )
        }
        Expr::Lambda { params, body } => {
            let ps = params
                .iter()
                .map(|p| render_ident(&p.name))
                .collect::<Vec<_>>()
                .join(", ");
            let b = match body {
                LambdaBody::Expr(e) => render_expr(&e.node),
                LambdaBody::Block(stmts) => stmts
                    .iter()
                    .flat_map(|s| render_stmt_cryptocode(&s.node, 0))
                    .collect::<Vec<_>>()
                    .join("; "),
            };
            format!(r"({ps}) \mapsto {b}")
        }
        Expr::InlineSample(dist) => format!(r"\sample {}", render_expr(&dist.node)),
        Expr::Card(inner) => format!("|{}|", render_expr(&inner.node)),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => format!(
            r"\text{{if }} {} \text{{ then }} {} \text{{ else }} {}",
            render_expr(&cond.node),
            render_expr(&then_expr.node),
            render_expr(&else_expr.node)
        ),
        Expr::Prob(inner) => format!(r"\Pr\left[{}\right]", render_expr(&inner.node)),
        Expr::Realizes { proto, func } => format!(
            r"{} \models {}",
            render_expr(&proto.node),
            render_expr(&func.node)
        ),
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => match simulator {
            Some(sim) => format!(
                r"{} \approx_{{\text{{indiff}}}}^{{{}}} {}",
                render_expr(&construction.node),
                render_expr(&sim.node),
                render_expr(&ideal.node)
            ),
            None => format!(
                r"{} \approx_{{\text{{indiff}}}} {}",
                render_expr(&construction.node),
                render_expr(&ideal.node)
            ),
        },
    }
}

fn indent_quads(depth: usize) -> String {
    if depth == 0 {
        String::new()
    } else {
        r"\quad ".repeat(depth)
    }
}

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
        Stmt::Sample { pattern, dist } => {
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

fn format_params(params: &[Param]) -> String {
    params
        .iter()
        .map(|p| render_ident(&p.name))
        .collect::<Vec<_>>()
        .join(", ")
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

fn draft_tag(level: Level) -> &'static str {
    if level == Level::L0 {
        r" \PODraft{L0 Prototype}"
    } else {
        ""
    }
}

fn render_protocol_cryptocode(
    name: &str,
    params: &[Param],
    body: &[Spanned<ProtoStmt>],
    level: Level,
) -> String {
    let mut parties = Vec::new();
    collect_protocol_parties(body, &mut parties);

    let mut rows = Vec::new();
    if parties.len() == 2 {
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
    let safe_label = name.to_lowercase().replace('_', "-");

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
    patches: &[Spanned<GamePatch>],
    body: &[Spanned<Stmt>],
    level: Level,
) -> String {
    let mut lines = Vec::new();
    for patch in patches {
        match &patch.node {
            GamePatch::Replace {
                target,
                replacement,
            } => {
                lines.push(format!(
                    r"  \pcbox{{{} \mapsto {}}}",
                    render_expr(&target.node),
                    render_expr(&replacement.node)
                ));
            }
            GamePatch::OnHandler {
                trigger,
                args,
                body,
                ..
            } => {
                let arg_str = args
                    .iter()
                    .map(|a| render_expr(&a.node))
                    .collect::<Vec<_>>()
                    .join(", ");
                lines.push(format!(
                    r"  \mathbf{{on}}\ \mathsf{{{}}}({arg_str}):",
                    escape_latex_text(trigger)
                ));
                for s in body {
                    for l in render_stmt_cryptocode(&s.node, 1) {
                        lines.push(format!("  {l}"));
                    }
                }
            }
            GamePatch::Stmt(s) => {
                for l in render_stmt_cryptocode(s, 0) {
                    lines.push(format!(r"  \pcbox{{{l}}}"));
                }
            }
        }
    }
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
    let draft = draft_tag(level);

    format!(
        concat!(
            "\\procedure[linenumbering]{{\n",
            "  $\\mathsf{{{name}}}{param_str}${draft}\n",
            "}}{{\n",
            "{body}\n",
            "}}\n"
        ),
        name = escape_latex_text(name),
        param_str = param_str,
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
    let rounds_tex = ascii_to_latex_text(&item.rounds_expr);
    let safe_label = item.name.to_lowercase().replace('_', "-");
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
                name, params, body, ..
            } => {
                blocks.push(render_protocol_cryptocode(name, params, body, level));
            }
            TopDecl::Functionality {
                name, params, body, ..
            } => {
                blocks.push(render_protocol_cryptocode(name, params, body, level));
            }
            TopDecl::Game {
                name,
                params,
                patches,
                body,
                ..
            } => {
                blocks.push(render_game_cryptocode(name, params, patches, body, level));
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

/// Render all protocols, games, and procedures in `TypedIr` into publication-ready
/// Overleaf `cryptocode` LaTeX.
pub fn render_cryptocode(ir: &TypedIr) -> String {
    let mut out = String::new();
    out.push_str(
        "% Required: \\usepackage[advantage, operators, keys, sets, adversary, primitives, events, lambda]{cryptocode}\n",
    );
    if ir.level == Level::L0 {
        out.push_str("% Draft warning: L0 prototype tagged with \\PODraft\n");
        out.push_str("\\providecommand{\\PODraft}[1]{\\textcolor{red}{\\textbf{[DRAFT: #1]}}}\n");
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

fn render_stmt_algorithm2e(stmt: &Stmt, indent: usize) -> Vec<String> {
    let pad = "  ".repeat(indent);
    match stmt {
        Stmt::Assign { pattern, value, .. } => vec![format!(
            "{pad}${} \\gets {}$\\;",
            render_pattern(pattern),
            render_expr(&value.node)
        )],
        Stmt::Sample { pattern, dist } => vec![format!(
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
