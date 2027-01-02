use super::expr::render_expr;
use super::stmt::render_stmt_cryptocode;
use super::text::{
    draft_tag, escape_latex_text, format_params, indent_quads, sanitize_latex_label,
};
use proofoven_syntax::ast::{
    Expr, GamePatch, HopStrategy, Level, Param, ProofItem, Spanned, Stmt, TheoremHeaders, TopDecl,
};

pub(super) fn is_admit_strategy(strategy: &HopStrategy) -> bool {
    let kind = strategy.kind.to_ascii_lowercase();
    kind == "admit" || kind == "admit_hop" || kind.starts_with("admit")
}

pub(super) fn count_admits_in_proof_items(items: &[Spanned<ProofItem>]) -> usize {
    let mut total = 0usize;
    for item in items {
        match &item.node {
            ProofItem::Case { body, .. } => total += count_admits_in_proof_items(body),
            ProofItem::HopChain { hops, .. } => {
                for hop in hops {
                    if is_admit_strategy(&hop.strategy) {
                        total += 1;
                    }
                }
            }
            ProofItem::ByStrategy(strategy) => {
                if is_admit_strategy(strategy) {
                    total += 1;
                }
            }
            ProofItem::Game { .. } | ProofItem::CheckBound { .. } | ProofItem::Stmt(_) => {}
        }
    }
    total
}

pub(super) fn decls_contain_admit(decls: &[Spanned<TopDecl>]) -> bool {
    for decl in decls {
        match &decl.node {
            TopDecl::Theorem { proof, .. } | TopDecl::Lemma { proof, .. } => {
                if count_admits_in_proof_items(proof) > 0 {
                    return true;
                }
            }
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. }
            | TopDecl::Algebra { body, .. } => {
                if decls_contain_admit(body) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn render_strategy_tex(strategy: &HopStrategy) -> String {
    let detail_raw = strategy.detail.trim();
    if is_admit_strategy(strategy) {
        let note = if detail_raw.is_empty() {
            if strategy.args.is_empty() {
                "unresolved admit".to_string()
            } else {
                strategy
                    .args
                    .iter()
                    .map(|a| format!("${}$", render_expr(&a.node)))
                    .collect::<Vec<_>>()
                    .join(", ")
            }
        } else {
            escape_latex_text(detail_raw)
        };
        return format!(r"\POAdmit{{{note}}}");
    }
    let kind_tex = escape_latex_text(&strategy.kind);
    let args_tex = if strategy.args.is_empty() {
        String::new()
    } else {
        format!(
            "({})",
            strategy
                .args
                .iter()
                .map(|a| render_expr(&a.node))
                .collect::<Vec<_>>()
                .join(", ")
        )
    };
    if detail_raw.is_empty() {
        format!(r"\mathsf{{{kind_tex}}}{args_tex}")
    } else {
        format!(
            r"\mathsf{{{kind_tex}}}\; \text{{{}}}{args_tex}",
            escape_latex_text(detail_raw)
        )
    }
}

pub(super) fn render_game_patch_lines(
    patches: &[Spanned<GamePatch>],
    depth: usize,
) -> Vec<String> {
    let ind = indent_quads(depth);
    let mut lines = Vec::new();
    for patch in patches {
        match &patch.node {
            GamePatch::Replace {
                target,
                replacement,
            } => {
                lines.push(format!(
                    r"{ind}\pcbox{{{} \mapsto {}}}",
                    render_expr(&target.node),
                    render_expr(&replacement.node)
                ));
            }
            GamePatch::OnHandler {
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
                lines.push(format!(
                    r"{ind}\mathbf{{on}}\ \mathsf{{{}}}({arg_str}){guard_str}:",
                    escape_latex_text(trigger)
                ));
                for s in body {
                    for l in render_stmt_cryptocode(&s.node, depth + 1) {
                        lines.push(l);
                    }
                }
            }
            GamePatch::Stmt(s) => {
                for l in render_stmt_cryptocode(s, depth) {
                    lines.push(format!(r"{ind}\pcbox{{{l}}}"));
                }
            }
        }
    }
    lines
}

fn render_proof_items(items: &[Spanned<ProofItem>], depth: usize, lines: &mut Vec<String>) {
    let ind = indent_quads(depth);
    for item in items {
        match &item.node {
            ProofItem::Case {
                kind,
                parties,
                using,
                body,
            } => {
                let party_list = parties
                    .iter()
                    .map(|p| escape_latex_text(p))
                    .collect::<Vec<_>>()
                    .join(", ");
                let using_tex = using
                    .as_ref()
                    .map(|u| format!(r" \textbf{{using}} ${}$", render_expr(&u.node)))
                    .unwrap_or_default();
                lines.push(format!(
                    r"{ind}\textbf{{Case}} $\mathsf{{{}}}$({party_list}){using_tex}:",
                    escape_latex_text(kind.as_str())
                ));
                render_proof_items(body, depth + 1, lines);
            }
            ProofItem::Game {
                name,
                base,
                patches,
                body,
            } => {
                let base_tex = base
                    .as_ref()
                    .map(|b| format!(r" (from ${}$)", render_expr(&b.node)))
                    .unwrap_or_default();
                lines.push(format!(
                    r"{ind}\textbf{{Game}} $\mathsf{{{}}}${base_tex}:",
                    escape_latex_text(name)
                ));
                for l in render_game_patch_lines(patches, depth + 1) {
                    lines.push(format!("${l}$"));
                }
                for s in body {
                    for l in render_stmt_cryptocode(&s.node, depth + 1) {
                        lines.push(format!("${l}$"));
                    }
                }
            }
            ProofItem::HopChain { start, hops } => {
                let mut cur = render_expr(&start.node);
                for hop in hops {
                    let tgt = render_expr(&hop.target.node);
                    let strat = render_strategy_tex(&hop.strategy);
                    let strat_tex = if is_admit_strategy(&hop.strategy) {
                        strat
                    } else {
                        format!("${strat}$")
                    };
                    let loss_tex = hop
                        .loss
                        .as_ref()
                        .or_else(|| hop.strategy.loss.as_deref())
                        .map(|l| format!(r" $\mid$ loss: ${}$", render_expr(&l.node)))
                        .unwrap_or_default();
                    lines.push(format!(
                        r"{ind}${cur} \leadsto {tgt}$ \textbf{{by}} {strat_tex}{loss_tex}"
                    ));
                    cur = tgt;
                }
            }
            ProofItem::ByStrategy(strategy) => {
                let strat = render_strategy_tex(strategy);
                let strat_tex = if is_admit_strategy(strategy) {
                    strat
                } else {
                    format!("${strat}$")
                };
                let loss_tex = strategy
                    .loss
                    .as_deref()
                    .map(|l| format!(r" $\mid$ loss: ${}$", render_expr(&l.node)))
                    .unwrap_or_default();
                lines.push(format!(r"{ind}\textbf{{by}} {strat_tex}{loss_tex}"));
            }
            ProofItem::CheckBound { lhs, rhs } => {
                lines.push(format!(
                    r"{ind}\textbf{{Check bound:}}\ ${} \le {}$",
                    render_expr(&lhs.node),
                    render_expr(&rhs.node)
                ));
            }
            ProofItem::Stmt(s) => {
                for l in render_stmt_cryptocode(s, depth) {
                    lines.push(format!("${l}$"));
                }
            }
        }
    }
}

pub(super) fn render_theorem_or_lemma(
    kind_label: &str,
    name: &str,
    params: &[Param],
    headers: &TheoremHeaders,
    proof: &[Spanned<ProofItem>],
    level: Level,
) -> String {
    let admits = count_admits_in_proof_items(proof);
    let mut draft = draft_tag(level).to_string();
    if admits > 0 {
        draft.push_str(&format!(r" \PODraft{{{admits} unresolved admit(s)}}"));
    }
    let param_str = if params.is_empty() {
        String::new()
    } else {
        format!("$({})$", format_params(params))
    };

    let mut header_lines = Vec::new();
    if let Some(ref threat) = headers.threat {
        header_lines.push(format!(
            r"  \item \textbf{{Threat:}} {}",
            escape_latex_text(threat)
        ));
    }
    if !headers.requires.is_empty() {
        let reqs = headers
            .requires
            .iter()
            .map(|e| format!("${}$", render_expr(&e.node)))
            .collect::<Vec<_>>()
            .join(", ");
        header_lines.push(format!(r"  \item \textbf{{Requires:}} {reqs}"));
    }
    if !headers.assuming.is_empty() {
        let asms = headers
            .assuming
            .iter()
            .map(|e| format!("${}$", render_expr(&e.node)))
            .collect::<Vec<_>>()
            .join(", ");
        header_lines.push(format!(r"  \item \textbf{{Assuming:}} {asms}"));
    }
    if let Some(ref claim) = headers.claim {
        header_lines.push(format!(
            r"  \item \textbf{{Claim:}} ${}$",
            render_expr(&claim.node)
        ));
    }
    if let Some(ref bound) = headers.bound {
        header_lines.push(format!(
            r"  \item \textbf{{Bound:}} ${}$",
            render_expr(&bound.node)
        ));
    }

    let mut proof_lines = Vec::new();
    render_proof_items(proof, 0, &mut proof_lines);
    let proof_block = if proof_lines.is_empty() {
        r"  \POAdmit{empty proof body}".to_string()
    } else {
        proof_lines
            .into_iter()
            .map(|l| format!("  {l}"))
            .collect::<Vec<_>>()
            .join(" \\\\\n")
    };

    let meta_block = if header_lines.is_empty() {
        String::new()
    } else {
        format!("\\begin{{itemize}}\n{}\n\\end{{itemize}}\n", header_lines.join("\n"))
    };
    let safe_label = sanitize_latex_label(name);

    format!(
        concat!(
            "\\begin{{trivlist}}\\item[]\n",
            "\\textbf{{{kind_label} $\\mathsf{{{name}}}${param_str}}}{draft}\n",
            "\\label{{thm:{label}}}\n",
            "{meta}",
            "\\textbf{{Proof.}}\\\\\n",
            "{proof}\n",
            "\\end{{trivlist}}\n"
        ),
        kind_label = kind_label,
        name = escape_latex_text(name),
        param_str = param_str,
        draft = draft,
        label = safe_label,
        meta = meta_block,
        proof = proof_block,
    )
}

pub(super) fn render_reduction_cryptocode(
    name: &str,
    params: &[Param],
    assumption: Option<&Spanned<Expr>>,
    body: &[Spanned<Stmt>],
    methods: &[Spanned<TopDecl>],
    level: Level,
) -> String {
    let mut lines: Vec<String> = body
        .iter()
        .flat_map(|s| render_stmt_cryptocode(&s.node, 0))
        .map(|l| format!("  {l}"))
        .collect();
    for m in methods {
        if let TopDecl::Fn {
            name: mname,
            params: mparams,
            body: mbody,
            ..
        } = &m.node
        {
            lines.push(format!(
                r"  \mathbf{{fn}}\ \mathsf{{{}}}({}):",
                escape_latex_text(mname),
                format_params(mparams)
            ));
            for s in mbody {
                for l in render_stmt_cryptocode(&s.node, 1) {
                    lines.push(format!("  {l}"));
                }
            }
        }
    }
    let assump_note = assumption
        .map(|a| format!(r" (for ${}$)", render_expr(&a.node)))
        .unwrap_or_default();
    let draft = draft_tag(level);
    format!(
        concat!(
            "\\procedure[linenumbering]{{\n",
            "  Reduction $\\mathsf{{{name}}}({params})${assump}{draft}\n",
            "}}{{\n",
            "{body}\n",
            "}}\n"
        ),
        name = escape_latex_text(name),
        params = format_params(params),
        assump = assump_note,
        draft = draft,
        body = lines.join(" \\\\\n"),
    )
}

pub(super) fn render_simulator_cryptocode(
    name: &str,
    for_proto: &Spanned<Expr>,
    realizing: &Spanned<Expr>,
    synthesize: bool,
    body: &[Spanned<Stmt>],
    level: Level,
) -> String {
    let mut lines: Vec<String> = body
        .iter()
        .flat_map(|s| render_stmt_cryptocode(&s.node, 0))
        .map(|l| format!("  {l}"))
        .collect();
    if lines.is_empty() {
        let note = if synthesize {
            "synthesized simulator body omitted"
        } else {
            "empty simulator body"
        };
        lines.push(format!(r"  \text{{({note})}}"));
    }
    let draft = draft_tag(level);
    format!(
        concat!(
            "\\procedure[linenumbering]{{\n",
            "  Simulator $\\mathsf{{{name}}}$ (for ${for_p}$ realizing ${real}$){draft}\n",
            "}}{{\n",
            "{body}\n",
            "}}\n"
        ),
        name = escape_latex_text(name),
        for_p = render_expr(&for_proto.node),
        real = render_expr(&realizing.node),
        draft = draft,
        body = lines.join(" \\\\\n"),
    )
}

pub(super) fn render_assumption_cryptocode(
    name: &str,
    params: &[Param],
    body: &[Spanned<Stmt>],
    games: &[Spanned<TopDecl>],
    level: Level,
) -> String {
    let mut lines: Vec<String> = body
        .iter()
        .flat_map(|s| render_stmt_cryptocode(&s.node, 0))
        .map(|l| format!("  {l}"))
        .collect();
    for g in games {
        if let TopDecl::Game {
            name: gname,
            base: gbase,
            patches: gpatches,
            body: gbody,
            ..
        } = &g.node
        {
            let base_tex = gbase
                .as_ref()
                .map(|b| format!(r"\ (\text{{from }} {})", render_expr(&b.node)))
                .unwrap_or_default();
            lines.push(format!(
                r"  \mathbf{{game}}\ \mathsf{{{}}}{base_tex}:",
                escape_latex_text(gname)
            ));
            for l in render_game_patch_lines(gpatches, 1) {
                lines.push(format!("  {l}"));
            }
            for s in gbody {
                for l in render_stmt_cryptocode(&s.node, 1) {
                    lines.push(format!("  {l}"));
                }
            }
        }
    }
    let draft = draft_tag(level);
    format!(
        concat!(
            "\\procedure[linenumbering]{{\n",
            "  Assumption $\\mathsf{{{name}}}({params})${draft}\n",
            "}}{{\n",
            "{body}\n",
            "}}\n"
        ),
        name = escape_latex_text(name),
        params = format_params(params),
        draft = draft,
        body = lines.join(" \\\\\n"),
    )
}
