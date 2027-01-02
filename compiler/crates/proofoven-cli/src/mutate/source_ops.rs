use proofoven_syntax::{
    BinOp, Expr, Param, Pattern, ProtoStmt, SourceFile, Span, Spanned, Stmt, TopDecl, TypeExpr,
    UnaryOp,
};
use std::collections::BTreeSet;

pub(super) struct SourceMutantCandidate {
    pub(super) id: &'static str,
    pub(super) target: &'static str,
    pub(super) description: &'static str,
    pub(super) mutated_source: String,
}

fn replace_span(source: &str, span: Span, replacement: &str) -> Option<String> {
    if span.end <= span.start || span.end > source.len() {
        return None;
    }
    if !source.is_char_boundary(span.start) || !source.is_char_boundary(span.end) {
        return None;
    }
    let mut out = String::with_capacity(source.len() + replacement.len());
    out.push_str(&source[..span.start]);
    out.push_str(replacement);
    out.push_str(&source[span.end..]);
    if out == source { None } else { Some(out) }
}

fn span_slice(source: &str, span: Span) -> Option<&str> {
    if span.end <= span.start || span.end > source.len() {
        return None;
    }
    source.get(span.start..span.end)
}

fn zero_literal_for_type(ty: Option<&TypeExpr>) -> String {
    match ty {
        Some(TypeExpr::Bits(Some(w))) => {
            if let Expr::Int(bits) = w.node
                && bits > 0
            {
                format!("0:{bits}")
            } else {
                "0".to_string()
            }
        }
        Some(TypeExpr::Named { path, .. }) => match path.last().map(String::as_str) {
            Some("Bytes") => "hex\"00\"".to_string(),
            Some("Byte" | "u8") => "0:8".to_string(),
            _ => "0".to_string(),
        },
        _ => "0".to_string(),
    }
}

fn collect_decls<'a>(items: &'a [Spanned<TopDecl>], out: &mut Vec<&'a Spanned<TopDecl>>) {
    for item in items {
        out.push(item);
        match &item.node {
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => collect_decls(body, out),
            _ => {}
        }
    }
}

fn find_mul_pow_in_expr<'a>(expr: &'a Spanned<Expr>) -> Option<(&'a Spanned<Expr>, &'a Spanned<Expr>, &'a Spanned<Expr>)> {
    match &expr.node {
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } if matches!(rhs.node, Expr::Binary { op: BinOp::Pow, .. }) => Some((expr, lhs, rhs)),
        Expr::Tuple(items) | Expr::List(items) | Expr::Set(items) => {
            items.iter().find_map(find_mul_pow_in_expr)
        }
        Expr::Call { args, .. } => args.iter().find_map(|a| find_mul_pow_in_expr(&a.value)),
        Expr::Binary { lhs, rhs, .. } => {
            find_mul_pow_in_expr(lhs).or_else(|| find_mul_pow_in_expr(rhs))
        }
        _ => None,
    }
}

fn find_if_mul_expr<'a>(expr: &'a Spanned<Expr>) -> Option<(&'a Spanned<Expr>, &'a Spanned<Expr>)> {
    match &expr.node {
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } if matches!(lhs.node, Expr::IfExpr { .. }) => Some((expr, rhs)),
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } if matches!(rhs.node, Expr::IfExpr { .. }) => Some((expr, lhs)),
        Expr::Tuple(items) | Expr::List(items) | Expr::Set(items) => {
            items.iter().find_map(find_if_mul_expr)
        }
        Expr::Call { args, .. } => args.iter().find_map(|a| find_if_mul_expr(&a.value)),
        Expr::Binary { lhs, rhs, .. } => {
            find_if_mul_expr(lhs).or_else(|| find_if_mul_expr(rhs))
        }
        _ => None,
    }
}

fn find_and_not_in_expr<'a>(expr: &'a Spanned<Expr>) -> Option<(&'a Spanned<Expr>, &'a Spanned<Expr>)> {
    if let Expr::Binary {
        op: BinOp::And,
        lhs,
        rhs,
    } = &expr.node
        && matches!(
            &rhs.node,
            Expr::Unary {
                op: UnaryOp::Not,
                expr: inner
            } if matches!(inner.node, Expr::Binary { op: BinOp::In, .. })
        )
    {
        return Some((expr, lhs));
    }
    None
}

fn find_if_mul_in_stmts<'a>(stmts: &'a [Spanned<Stmt>]) -> Option<(&'a Spanned<Expr>, &'a Spanned<Expr>)> {
    for st in stmts {
        match &st.node {
            Stmt::Assign { value, .. }
            | Stmt::Recv { source: value, .. }
            | Stmt::Return(Some(value))
            | Stmt::Output(value)
            | Stmt::Expr(value) => {
                if let Some(hit) = find_if_mul_expr(value) {
                    return Some(hit);
                }
            }
            _ => {}
        }
    }
    None
}

fn find_and_not_in_stmts<'a>(stmts: &'a [Spanned<Stmt>]) -> Option<(&'a Spanned<Expr>, &'a Spanned<Expr>)> {
    for st in stmts {
        match &st.node {
            Stmt::Return(Some(value)) | Stmt::Assign { value, .. } | Stmt::Expr(value) => {
                if let Some(hit) = find_and_not_in_expr(value) {
                    return Some(hit);
                }
            }
            _ => {}
        }
    }
    None
}

fn collect_sampled_idents(stmts: &[Spanned<Stmt>], out: &mut BTreeSet<String>) {
    for st in stmts {
        match &st.node {
            Stmt::Sample {
                pattern: Pattern::Ident(name),
                ..
            } => {
                out.insert(name.clone());
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                collect_sampled_idents(body, out);
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                collect_sampled_idents(then_branch, out);
                if let Some(eb) = else_branch {
                    collect_sampled_idents(eb, out);
                }
            }
            _ => {}
        }
    }
}

fn collect_proto_sampled_idents(body: &[Spanned<ProtoStmt>], out: &mut BTreeSet<String>) {
    for ps in body {
        match &ps.node {
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                collect_sampled_idents(body, out);
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_proto_sampled_idents(body, out),
            ProtoStmt::Stmt(Stmt::Sample {
                pattern: Pattern::Ident(name),
                ..
            }) => {
                out.insert(name.clone());
            }
            _ => {}
        }
    }
}

fn find_masked_mod_in_expr<'a>(
    expr: &'a Spanned<Expr>,
    sampled: &BTreeSet<String>,
) -> Option<(&'a Spanned<Expr>, &'a Spanned<Expr>)> {
    if let Expr::Binary {
        op: BinOp::Mod,
        lhs,
        ..
    } = &expr.node
        && let Expr::Binary {
            op: BinOp::Add,
            lhs: add_l,
            rhs: add_r,
        } = &lhs.node
    {
        if expr_mentions_sampled(&add_r.node, sampled) && !expr_mentions_sampled(&add_l.node, sampled)
        {
            return Some((expr, add_l));
        }
        if expr_mentions_sampled(&add_l.node, sampled) && !expr_mentions_sampled(&add_r.node, sampled)
        {
            return Some((expr, add_r));
        }
    }
    match &expr.node {
        Expr::Tuple(items) | Expr::List(items) | Expr::Set(items) => {
            items.iter().find_map(|e| find_masked_mod_in_expr(e, sampled))
        }
        Expr::Call { args, .. } => args
            .iter()
            .find_map(|a| find_masked_mod_in_expr(&a.value, sampled)),
        _ => None,
    }
}

fn expr_mentions_sampled(expr: &Expr, sampled: &BTreeSet<String>) -> bool {
    match expr {
        Expr::Ident(n) => sampled.contains(n),
        Expr::Binary { lhs, rhs, .. } => {
            expr_mentions_sampled(&lhs.node, sampled) || expr_mentions_sampled(&rhs.node, sampled)
        }
        Expr::Unary { expr, .. } => expr_mentions_sampled(&expr.node, sampled),
        _ => false,
    }
}

fn find_masked_mod_in_proto<'a>(
    body: &'a [Spanned<ProtoStmt>],
    sampled: &BTreeSet<String>,
) -> Option<(&'a Spanned<Expr>, &'a Spanned<Expr>)> {
    for ps in body {
        match &ps.node {
            ProtoStmt::SendArrow { msg, .. } => {
                if let Some(hit) = find_masked_mod_in_expr(msg, sampled) {
                    return Some(hit);
                }
            }
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for st in body {
                    if let Stmt::Assign { value, .. }
                    | Stmt::Send { msg: value, .. }
                    | Stmt::Output(value)
                    | Stmt::Return(Some(value)) = &st.node
                        && let Some(hit) = find_masked_mod_in_expr(value, sampled)
                    {
                        return Some(hit);
                    }
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                if let Some(hit) = find_masked_mod_in_proto(body, sampled) {
                    return Some(hit);
                }
            }
            _ => {}
        }
    }
    None
}

fn find_first_honest_input(body: &[Spanned<ProtoStmt>]) -> Option<String> {
    for ps in body {
        match &ps.node {
            ProtoStmt::OnHandler {
                trigger, args, ..
            } if trigger == "input" => {
                if let Some(last) = args.last()
                    && let Expr::Ident(n) = &last.node
                {
                    return Some(n.clone());
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                if let Some(n) = find_first_honest_input(body) {
                    return Some(n);
                }
            }
            _ => {}
        }
    }
    None
}

fn push_if_valid(
    out: &mut Vec<SourceMutantCandidate>,
    id: &'static str,
    target: &'static str,
    description: &'static str,
    mutated_source: Option<String>,
) {
    if let Some(m) = mutated_source
        && proofoven_syntax::parse(&m).is_ok()
    {
        out.push(SourceMutantCandidate {
            id,
            target,
            description,
            mutated_source: m,
        });
    }
}

fn scheme_method<'a>(body: &'a [Spanned<TopDecl>], method_name: &str) -> Option<(&'a [Param], Option<&'a TypeExpr>, &'a [Spanned<Stmt>])> {
    for item in body {
        if let TopDecl::Fn {
            name,
            params,
            ret,
            body,
            ..
        } = &item.node
            && name == method_name
        {
            return Some((params, ret.as_ref(), body));
        }
    }
    None
}

fn find_dem_param_name(params: &[Param]) -> Option<&str> {
    for p in params {
        if let Some(TypeExpr::Named { path, .. }) = &p.ty
            && path
                .last()
                .is_some_and(|s| matches!(s.as_str(), "SymEnc" | "AEAD" | "DEM"))
        {
            return Some(p.name.as_str());
        }
    }
    None
}

fn is_hybrid_scheme(params: &[Param]) -> bool {
    let has_kem = params.iter().any(|p| {
        matches!(
            &p.ty,
            Some(TypeExpr::Named { path, .. }) if path.last().is_some_and(|s| s == "KEM")
        )
    });
    has_kem && find_dem_param_name(params).is_some()
}

fn find_scheme_line_mutations(
    source: &str,
    ast: &SourceFile,
    all_decls: &[&Spanned<TopDecl>],
    out: &mut Vec<SourceMutantCandidate>,
) {
    let _ = ast;
    for decl in all_decls {
        let TopDecl::Scheme {
            params,
            kinds,
            body,
            ..
        } = &decl.node
        else {
            continue;
        };
        let is_pke = kinds.iter().any(|k| k == "PKE");
        let is_mac = kinds.iter().any(|k| k == "MAC");
        let is_hybrid = is_hybrid_scheme(params);

        // Slice 1 (`PKE` scheme): alpha-renaming safe AST mutations
        if is_pke && !is_hybrid {
            if let Some((_eparams, _eret, ebody)) = scheme_method(body, "encrypt") {
                for st in ebody {
                    let expr_opt = match &st.node {
                        Stmt::Return(Some(e)) | Stmt::Assign { value: e, .. } => Some(e),
                        _ => None,
                    };
                    if let Some(e) = expr_opt
                        && let Some((mul_sp, lhs_sp, rhs_sp)) = find_mul_pow_in_expr(e)
                        && let (Some(lhs_txt), Some(rhs_txt)) =
                            (span_slice(source, lhs_sp.span), span_slice(source, rhs_sp.span))
                    {
                        push_if_valid(
                            out,
                            "SRC-MUT-01",
                            "encrypt",
                            "Drop encryption mask (multiplicative mask removed in `encrypt`)",
                            replace_span(source, mul_sp.span, lhs_txt),
                        );
                        push_if_valid(
                            out,
                            "SRC-MUT-04",
                            "encrypt",
                            "Replace group multiplication `*` with `+` in `encrypt`",
                            replace_span(source, mul_sp.span, &format!("{lhs_txt} + {rhs_txt}")),
                        );
                        break;
                    }
                }
            }
            if let Some((_kparams, _kret, kbody)) = scheme_method(body, "keygen") {
                let mut sampled = BTreeSet::new();
                collect_sampled_idents(kbody, &mut sampled);
                for st in kbody {
                    if let Stmt::Return(Some(ret_e)) = &st.node
                        && let Expr::Tuple(elems) = &ret_e.node
                        && elems.len() == 2
                        && let Expr::Ident(sk_name) = &elems[1].node
                        && sampled.contains(sk_name)
                        && let Expr::Binary {
                            op: BinOp::Pow,
                            rhs: exp_rhs,
                            ..
                        } = &elems[0].node
                        && expr_mentions_sampled(&exp_rhs.node, &sampled)
                    {
                        push_if_valid(
                            out,
                            "SRC-MUT-02",
                            "keygen",
                            "Replace random public key exponent with constant `1` in `keygen`",
                            replace_span(source, exp_rhs.span, "1"),
                        );
                        break;
                    }
                }
            }
        }

        // Slice 2 (`MAC` scheme): type-preserving semantic mutations (R4-PRV-09)
        if is_mac && let Some((tparams, tret, tbody)) = scheme_method(body, "tag") {
            let zero_tag = zero_literal_for_type(tret);
            for st in tbody {
                if let Stmt::Return(Some(ret_e)) = &st.node {
                    push_if_valid(
                        out,
                        "SRC-MUT-MAC-01",
                        "tag",
                        "Replace PRF-MAC tag with type-preserving constant zero",
                        replace_span(source, ret_e.span, &zero_tag),
                    );
                    if let Expr::Call { args, .. } = &ret_e.node
                        && args.len() >= 2
                        && let Some(key_param) = tparams.first()
                    {
                        let zero_key = zero_literal_for_type(key_param.ty.as_ref());
                        push_if_valid(
                            out,
                            "SRC-MUT-MAC-02",
                            "tag",
                            "Replace MAC secret key with type-preserving constant zero inside PRF call",
                            replace_span(source, args[0].value.span, &zero_key),
                        );
                    }
                    break;
                }
            }
        }

        // Slice 4 (`HybridPKE` functor): alpha-renaming safe AST mutations
        if is_hybrid
            && let Some(dem_name) = find_dem_param_name(params)
            && let Some((eparams, _eret, ebody)) = scheme_method(body, "encrypt")
        {
            let msg_param = eparams.get(1).map(|p| p.name.as_str()).unwrap_or("m");
            for st in ebody {
                if let Stmt::Assign { value, .. } | Stmt::Recv { source: value, .. } = &st.node
                    && let Expr::Call { callee, args, .. } = &value.node
                    && let Expr::Field { base, field } = &callee.node
                    && matches!(&base.node, Expr::Ident(b) if b == dem_name)
                    && field == "encrypt"
                    && !args.is_empty()
                {
                    push_if_valid(
                        out,
                        "SRC-MUT-HYB-01",
                        "encrypt",
                        "Replace KEM shared secret with constant DEM key (`0`)",
                        replace_span(source, args[0].value.span, "0"),
                    );
                }
                if let Stmt::Return(Some(ret_e)) = &st.node
                    && let Expr::Tuple(elems) = &ret_e.node
                    && elems.len() == 2
                {
                    push_if_valid(
                        out,
                        "SRC-MUT-HYB-02",
                        "encrypt",
                        "Return plaintext in clear inside hybrid ciphertext tuple",
                        replace_span(source, elems[1].span, msg_param),
                    );
                }
            }
        }
    }
}

fn find_reduction_mutations(
    source: &str,
    all_decls: &[&Spanned<TopDecl>],
    is_hybrid_functor: bool,
    out: &mut Vec<SourceMutantCandidate>,
) {
    for decl in all_decls {
        let TopDecl::Reduction {
            body, methods, ..
        } = &decl.node
        else {
            continue;
        };
        let mut all_stmts: Vec<&[Spanned<Stmt>]> = vec![body.as_slice()];
        for m in methods {
            if let TopDecl::Fn { body: mbody, .. } = &m.node {
                all_stmts.push(mbody.as_slice());
            }
        }
        for stmts in &all_stmts {
            if let Some((mul_sp, z_sp)) = find_if_mul_in_stmts(stmts)
                && let Some(z_txt) = span_slice(source, z_sp.span)
            {
                push_if_valid(
                    out,
                    "SRC-MUT-03",
                    "reduction",
                    "Reduction drops challenge message (forwards bare challenge term to adversary)",
                    replace_span(source, mul_sp.span, z_txt),
                );
            }
            if let Some((and_sp, lhs_sp)) = find_and_not_in_stmts(stmts)
                && let Some(lhs_txt) = span_slice(source, lhs_sp.span)
            {
                push_if_valid(
                    out,
                    "SRC-MUT-MAC-03",
                    "reduction",
                    "Drop EUF-CMA fresh-message guard (`and not (m in Q)` removed)",
                    replace_span(source, and_sp.span, lhs_txt),
                );
            }
        }
    }

    if is_hybrid_functor {
        return;
    }

    // SRC-MUT-05 & SRC-MUT-06: structural line-level `.choose(` / `.guess(` transforms inside reduction block
    let lines: Vec<&str> = source.lines().collect();
    let Some(red_start) = lines
        .iter()
        .position(|l| l.trim_start().starts_with("reduction "))
    else {
        return;
    };
    if let Some(rel_idx) = lines[red_start..].iter().position(|l| l.contains(".guess(")) {
        let guess_idx = red_start + rel_idx;
        let guess_line = lines[guess_idx];
        let indent_len = guess_line.len() - guess_line.trim_start().len();
        let indent = &guess_line[..indent_len];
        let trimmed = guess_line.trim_start();
        if let Some((lhs_raw, rhs)) = trimmed.split_once("<-") {
            let lhs = lhs_raw.trim();
            let dup_var = format!("{lhs}_dup");
            let dup_line = format!("{indent}{dup_var} <-{rhs}");
            let mut new_lines: Vec<String> = Vec::with_capacity(lines.len() + 1);
            for (i, l) in lines.iter().enumerate() {
                if i == guess_idx {
                    new_lines.push((*l).to_string());
                    new_lines.push(dup_line.clone());
                } else if i == guess_idx + 1 && l.trim_start().starts_with("return ") {
                    new_lines.push(l.replacen(lhs, &dup_var, 1));
                } else {
                    new_lines.push((*l).to_string());
                }
            }
            let mut m = new_lines.join("\n");
            if source.ends_with('\n') {
                m.push('\n');
            }
            push_if_valid(
                out,
                "SRC-MUT-05",
                "reduction",
                "Duplicate adversary `.guess(...)` call inside `reduction`",
                Some(m),
            );
        }
    }
    let choose_idx = lines[red_start..]
        .iter()
        .position(|l| l.contains(".choose("))
        .map(|i| red_start + i);
    let guess_idx = lines[red_start..]
        .iter()
        .position(|l| l.contains(".guess("))
        .map(|i| red_start + i);
    if let (Some(ci), Some(gi)) = (choose_idx, guess_idx)
        && ci < gi
    {
        let mut new_lines: Vec<String> = lines.iter().map(|s| (*s).to_string()).collect();
        let choose_line = new_lines[ci].clone();
        let mut guess_line = new_lines[gi].clone();
        // When `b <-$ Bool` sits between choose and guess, simplify `if ... then ... else ... * Z` to `Z` via AST.
        if gi == ci + 2 && new_lines[ci + 1].trim().contains("<-$ Bool") {
            let coin_line = new_lines[ci + 1].clone();
            if let Ok(mini) = proofoven_syntax::parse(source) {
                let mut decls = Vec::new();
                collect_decls(&mini.items, &mut decls);
                for d in decls {
                    if let TopDecl::Reduction { body, methods, .. } = &d.node {
                        let mut found = find_if_mul_in_stmts(body);
                        if found.is_none() {
                            for m in methods {
                                if let TopDecl::Fn { body: mb, .. } = &m.node {
                                    found = find_if_mul_in_stmts(mb);
                                    if found.is_some() {
                                        break;
                                    }
                                }
                            }
                        }
                        if let Some((mul_sp, z_sp)) = found
                            && let (Some(mul_txt), Some(z_txt)) =
                                (span_slice(source, mul_sp.span), span_slice(source, z_sp.span))
                        {
                            guess_line = guess_line.replace(mul_txt, z_txt);
                        }
                    }
                }
            }
            new_lines[ci] = coin_line;
            new_lines[ci + 1] = guess_line;
            new_lines[gi] = choose_line;
        } else {
            new_lines[ci] = guess_line;
            new_lines[gi] = choose_line;
        }
        let mut m = new_lines.join("\n");
        if source.ends_with('\n') {
            m.push('\n');
        }
        push_if_valid(
            out,
            "SRC-MUT-06",
            "reduction",
            "Swap `.choose(...)` and `.guess(...)` call order inside `reduction`",
            Some(m),
        );
    }
}

pub(super) fn generate_source_mutants(source: &str) -> Vec<SourceMutantCandidate> {
    let mut out = Vec::new();
    let Ok(ast) = proofoven_syntax::parse(source) else {
        return out;
    };
    let mut all_decls = Vec::new();
    collect_decls(&ast.items, &mut all_decls);

    let is_hybrid_functor = all_decls.iter().any(|d| {
        matches!(&d.node, TopDecl::Scheme { params, .. } if is_hybrid_scheme(params))
    });

    find_scheme_line_mutations(source, &ast, &all_decls, &mut out);
    find_reduction_mutations(source, &all_decls, is_hybrid_functor, &mut out);

    // Slice 2 (`MAC`) & Slice 4 (`HybridPKE`) theorem header mutations
    for decl in &all_decls {
        let (TopDecl::Theorem { headers, .. } | TopDecl::Lemma { headers, .. }) = &decl.node
        else {
            continue;
        };
        if is_hybrid_functor {
            if headers.assuming.len() >= 2 {
                let first_sp = headers.assuming[0].span;
                let second_sp = headers.assuming[1].span;
                if first_sp.end <= second_sp.start && second_sp.start <= source.len() {
                    let drop_span = Span {
                        start: first_sp.start,
                        end: second_sp.start,
                        line: first_sp.line,
                        col: first_sp.col,
                    };
                    push_if_valid(
                        &mut out,
                        "SRC-MUT-HYB-03",
                        "assumptions",
                        "Drop first security assumption from `assuming` clause",
                        replace_span(source, drop_span, ""),
                    );
                }
            }
            if let Some(bound_sp) = &headers.bound
                && let Expr::Binary {
                    op: BinOp::Add,
                    lhs,
                    ..
                } = &bound_sp.node
                && let Some(lhs_txt) = span_slice(source, lhs.span)
            {
                push_if_valid(
                    &mut out,
                    "SRC-MUT-HYB-04",
                    "bound",
                    "Drop second advantage term from hybrid security bound",
                    replace_span(source, bound_sp.span, lhs_txt),
                );
            }
        } else if let Some(bound_sp) = &headers.bound {
            // Find any `<ident> / <denom>` term (e.g. `q_V / 2^128`) regardless of variable name
            fn find_ident_div<'a>(e: &'a Spanned<Expr>) -> Option<&'a Spanned<Expr>> {
                match &e.node {
                    Expr::Binary {
                        op: BinOp::Div,
                        lhs,
                        ..
                    } if matches!(lhs.node, Expr::Ident(_)) => Some(lhs),
                    Expr::Binary { lhs, rhs, .. } => {
                        find_ident_div(lhs).or_else(|| find_ident_div(rhs))
                    }
                    _ => None,
                }
            }
            if let Some(num_sp) = find_ident_div(bound_sp) {
                push_if_valid(
                    &mut out,
                    "SRC-MUT-MAC-04",
                    "bound",
                    "Understate guessing bound numerator (`q / ...` -> `1 / ...`)",
                    replace_span(source, num_sp.span, "1"),
                );
            }
        }
    }

    // Slice 3 (`realizes` / `simulator`) AST-driven mutations
    let mut honest_input: Option<String> = None;
    for decl in &all_decls {
        if let TopDecl::Protocol { body, .. } = &decl.node {
            let mut sampled = BTreeSet::new();
            collect_proto_sampled_idents(body, &mut sampled);
            if honest_input.is_none() {
                honest_input = find_first_honest_input(body);
            }
            if let Some((mod_sp, secret_sp)) = find_masked_mod_in_proto(body, &sampled)
                && let Some(secret_txt) = span_slice(source, secret_sp.span)
            {
                push_if_valid(
                    &mut out,
                    "SRC-MUT-SIM-01",
                    "protocol",
                    "Remove uniform random mask in protocol modular addition",
                    replace_span(source, mod_sp.span, secret_txt),
                );
            }
        }
    }
    if source.contains("case corrupt(") {
        let lines: Vec<&str> = source.lines().collect();
        if let Some(last_case_idx) = lines
            .iter()
            .rposition(|l| l.trim_start().starts_with("case corrupt("))
        {
            let case_indent = lines[last_case_idx].len() - lines[last_case_idx].trim_start().len();
            let mut end_idx = last_case_idx + 1;
            while end_idx < lines.len() {
                let trimmed = lines[end_idx].trim();
                if trimmed.is_empty() {
                    end_idx += 1;
                    continue;
                }
                let ind = lines[end_idx].len() - lines[end_idx].trim_start().len();
                if ind > case_indent {
                    end_idx += 1;
                } else {
                    break;
                }
            }
            let mut new_lines: Vec<&str> = Vec::with_capacity(lines.len());
            for (i, l) in lines.iter().enumerate() {
                if i < last_case_idx || i >= end_idx {
                    new_lines.push(*l);
                }
            }
            let mut m = new_lines.join("\n");
            if source.ends_with('\n') {
                m.push('\n');
            }
            push_if_valid(
                &mut out,
                "SRC-MUT-SIM-03",
                "proof",
                "Drop a `case corrupt(...)` branch from simulation proof",
                Some(m),
            );
        }
    }
    for decl in &all_decls {
        if let TopDecl::Simulator { body, .. } = &decl.node {
            for st in body {
                if let Stmt::Output(out_e) | Stmt::Return(Some(out_e)) = &st.node
                    && let Expr::Tuple(elems) = &out_e.node
                    && elems.len() >= 2
                {
                    let leak_target = honest_input.as_deref().unwrap_or("msg");
                    push_if_valid(
                        &mut out,
                        "SRC-MUT-SIM-04",
                        "simulator",
                        "Simulator reads honest secret input directly (breaks isolation)",
                        replace_span(source, elems[1].span, leak_target),
                    );
                    push_if_valid(
                        &mut out,
                        "SRC-MUT-SIM-05",
                        "simulator",
                        "Simulator references undeclared leakage symbol (`undeclared_leak`)",
                        replace_span(source, elems[0].span, "undeclared_leak"),
                    );
                    break;
                }
            }
        }
    }

    out
}
