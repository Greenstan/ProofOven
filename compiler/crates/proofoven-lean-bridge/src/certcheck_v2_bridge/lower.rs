//! AST & `CanonExpr` lowering to `proofoven_certcheck::GameIr`.

use proofoven_certcheck::{
    CryptoBinOp, CryptoConst, CryptoExpr, CryptoUnOp, Domain, GameIr, GameStmt, RigorLevel,
    ALLOWED_LEAN_AXIOMS,
};
use proofoven_ir::TypedIr;
use proofoven_prover::game_lower::{
    collect_resolved_games, expr_eq_ignore_span, extract_assumption_games, lower_syntax_expr,
    resolve_local_game, CanonBinOp, CanonExpr, CanonUnaryOp, ResolvedGame,
};
use proofoven_prover::TheoremProofReport;
use proofoven_syntax::{BinOp, Expr, Level, Param, Pattern, ProofItem, Spanned, Stmt, TopDecl};
use std::collections::BTreeMap;

pub(super) fn convert_level(level: Level) -> RigorLevel {
    match level {
        Level::L0 => RigorLevel::L0,
        Level::L1 => RigorLevel::L1,
        Level::L2 => RigorLevel::L2,
        Level::L3 => RigorLevel::L3,
    }
}

fn is_valid_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

pub(super) fn canonical_typed_ir_blake3(ir: &TypedIr, thm: Option<&TheoremProofReport>) -> String {
    if let Some(t) = thm {
        if is_valid_blake3_hex(&t.protocol_blake3) {
            return t.protocol_blake3.clone();
        }
    }
    if is_valid_blake3_hex(&ir.blake3_digest) {
        return ir.blake3_digest.clone();
    }
    blake3::hash(ir.ast.source.as_bytes()).to_hex().to_string()
}

pub(super) fn allowed_axioms_vec() -> Vec<String> {
    ALLOWED_LEAN_AXIOMS.iter().map(|s| (*s).to_string()).collect()
}

pub(super) fn canon_expr_to_crypto(e: &CanonExpr) -> CryptoExpr {
    match e {
        CanonExpr::Int(0) => CryptoExpr::Const(CryptoConst::Zero),
        CanonExpr::Int(1) => CryptoExpr::Const(CryptoConst::One),
        CanonExpr::Int(n) if *n > 1 => CryptoExpr::Const(CryptoConst::Nat(*n as u64)),
        CanonExpr::Int(n) => CryptoExpr::Const(CryptoConst::Sym(n.to_string())),
        CanonExpr::Bool(false) => CryptoExpr::Const(CryptoConst::Zero),
        CanonExpr::Bool(true) => CryptoExpr::Const(CryptoConst::One),
        CanonExpr::Str(s) => CryptoExpr::Const(CryptoConst::Sym(s.clone())),
        CanonExpr::Var(v) => CryptoExpr::Var(v.clone()),
        CanonExpr::Unary { op, expr } => {
            let uop = match op {
                CanonUnaryOp::Neg => CryptoUnOp::Neg,
                CanonUnaryOp::BitNot | CanonUnaryOp::Not => CryptoUnOp::BvNot,
            };
            CryptoExpr::UnOp(uop, Box::new(canon_expr_to_crypto(expr)))
        }
        CanonExpr::Binary { op, lhs, rhs } => {
            let l = canon_expr_to_crypto(lhs);
            let r = canon_expr_to_crypto(rhs);
            match op {
                CanonBinOp::Pow => CryptoExpr::BinOp(CryptoBinOp::Gexp, Box::new(l), Box::new(r)),
                CanonBinOp::Mul => CryptoExpr::BinOp(CryptoBinOp::ModMul, Box::new(l), Box::new(r)),
                CanonBinOp::Add => CryptoExpr::BinOp(CryptoBinOp::ModAdd, Box::new(l), Box::new(r)),
                CanonBinOp::Sub => CryptoExpr::BinOp(CryptoBinOp::ModSub, Box::new(l), Box::new(r)),
                CanonBinOp::Xor => CryptoExpr::BinOp(CryptoBinOp::Xor, Box::new(l), Box::new(r)),
                CanonBinOp::BitAnd => {
                    CryptoExpr::BinOp(CryptoBinOp::BvAnd, Box::new(l), Box::new(r))
                }
                CanonBinOp::BitOr => CryptoExpr::BinOp(CryptoBinOp::BvOr, Box::new(l), Box::new(r)),
                CanonBinOp::Shl => CryptoExpr::BinOp(CryptoBinOp::BvShl, Box::new(l), Box::new(r)),
                CanonBinOp::Shr => CryptoExpr::BinOp(CryptoBinOp::BvShr, Box::new(l), Box::new(r)),
                CanonBinOp::RotL => CryptoExpr::BinOp(CryptoBinOp::Rotl, Box::new(l), Box::new(r)),
                CanonBinOp::RotR => CryptoExpr::BinOp(CryptoBinOp::Rotr, Box::new(l), Box::new(r)),
                CanonBinOp::Eq => CryptoExpr::App("eq".to_string(), vec![l, r]),
                CanonBinOp::Ne => CryptoExpr::App("ne".to_string(), vec![l, r]),
                CanonBinOp::Lt => CryptoExpr::App("lt".to_string(), vec![l, r]),
                CanonBinOp::Le => CryptoExpr::App("le".to_string(), vec![l, r]),
                CanonBinOp::Gt => CryptoExpr::App("gt".to_string(), vec![l, r]),
                CanonBinOp::Ge => CryptoExpr::App("ge".to_string(), vec![l, r]),
                CanonBinOp::And => CryptoExpr::App("and".to_string(), vec![l, r]),
                CanonBinOp::Or => CryptoExpr::App("or".to_string(), vec![l, r]),
                CanonBinOp::Div => CryptoExpr::App("div".to_string(), vec![l, r]),
                CanonBinOp::Mod => CryptoExpr::App("mod".to_string(), vec![l, r]),
                CanonBinOp::Concat => CryptoExpr::App("concat".to_string(), vec![l, r]),
                CanonBinOp::Other => CryptoExpr::App("op".to_string(), vec![l, r]),
            }
        }
        CanonExpr::Call { callee, args } => CryptoExpr::App(
            callee.clone(),
            args.iter().map(canon_expr_to_crypto).collect(),
        ),
        CanonExpr::Tuple(xs) => CryptoExpr::App(
            format!("tuple{}", xs.len()),
            xs.iter().map(canon_expr_to_crypto).collect(),
        ),
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => CryptoExpr::App(
            "ite".to_string(),
            vec![
                canon_expr_to_crypto(cond),
                canon_expr_to_crypto(then_expr),
                canon_expr_to_crypto(else_expr),
            ],
        ),
        CanonExpr::Lambda { body, .. } => canon_expr_to_crypto(body),
        CanonExpr::MatchArmAssign { target, value } => CryptoExpr::App(
            "$arm_assign$".to_string(),
            vec![CryptoExpr::Var(target.clone()), canon_expr_to_crypto(value)],
        ),
        CanonExpr::StmtMatch { scrutinee, arms } => {
            let mut args = Vec::with_capacity(1 + arms.len());
            args.push(canon_expr_to_crypto(scrutinee));
            args.extend(arms.iter().map(canon_expr_to_crypto));
            CryptoExpr::App("$stmt_match$".to_string(), args)
        }
        CanonExpr::BranchDepthCutoff { depth, captured } => CryptoExpr::App(
            format!("$branch_depth_cutoff_{depth}$"),
            captured.iter().map(canon_expr_to_crypto).collect(),
        ),
    }
}

pub(super) fn lower_pattern_var(pat: &Pattern) -> String {
    match pat {
        Pattern::Ident(s) if !s.trim().is_empty() => s.clone(),
        Pattern::Tuple(ps) => {
            let joined = ps
                .iter()
                .map(lower_pattern_var)
                .collect::<Vec<_>>()
                .join("_");
            if joined.is_empty() {
                "tmp".to_string()
            } else {
                joined
            }
        }
        Pattern::Index { base, .. }
        | Pattern::Field { base, .. }
        | Pattern::Place { root: base, .. }
            if !base.trim().is_empty() =>
        {
            base.clone()
        }
        Pattern::Constructor { name, .. } if !name.trim().is_empty() => name.clone(),
        _ => "tmp".to_string(),
    }
}

pub(super) fn lower_domain(expr: &Expr) -> Domain {
    match expr {
        Expr::Ident(s) => {
            let lc = s.to_ascii_lowercase();
            if lc == "z_q" || lc == "zq" || lc == "g" || lc.contains("group") {
                Domain::Group {
                    name: "G".to_string(),
                    order_bits: 256,
                }
            } else if lc.contains("256") {
                Domain::Bits { n: 256 }
            } else {
                Domain::Bits { n: 128 }
            }
        }
        Expr::Call { callee, args, .. } => {
            let cname = match &callee.node {
                Expr::Ident(s) => s.to_ascii_lowercase(),
                _ => String::new(),
            };
            let bits = args
                .first()
                .and_then(|a| match &a.value.node {
                    Expr::Int(n) if *n > 0 && *n <= 1024 => Some(*n as u64),
                    _ => None,
                })
                .unwrap_or(128);
            if cname.contains("zmod") || cname.contains("fin") {
                Domain::Fin { q: bits.max(2) }
            } else if cname.contains("group") {
                Domain::Group {
                    name: "G".to_string(),
                    order_bits: bits.max(128),
                }
            } else {
                Domain::Bits { n: bits }
            }
        }
        _ => Domain::Bits { n: 128 },
    }
}

pub(super) fn lower_ast_stmts(stmts: &[Spanned<Stmt>]) -> Vec<GameStmt> {
    let mut out = Vec::new();
    for sp in stmts {
        match &sp.node {
            Stmt::Assign { pattern, value, .. } => {
                let var = lower_pattern_var(pattern);
                let expr = canon_expr_to_crypto(&lower_syntax_expr(&value.node));
                out.push(GameStmt::Assign { var, expr });
            }
            Stmt::Sample { pattern, dist, .. } => {
                let var = lower_pattern_var(pattern);
                let domain = lower_domain(&dist.node);
                out.push(GameStmt::Sample { var, domain });
            }
            Stmt::Return(Some(e)) => {
                let expr = canon_expr_to_crypto(&lower_syntax_expr(&e.node));
                out.push(GameStmt::Return { expr });
            }
            Stmt::Return(None) => {
                out.push(GameStmt::Return {
                    expr: CryptoExpr::Const(CryptoConst::Zero),
                });
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let c = canon_expr_to_crypto(&lower_syntax_expr(&cond.node));
                let t = lower_ast_stmts(then_branch);
                let e = else_branch
                    .as_deref()
                    .map(lower_ast_stmts)
                    .unwrap_or_default();
                out.push(GameStmt::If {
                    cond: c,
                    then_stmts: t,
                    else_stmts: e,
                });
            }
            Stmt::For { var, body, .. } => {
                let idx = lower_pattern_var(var);
                out.push(GameStmt::Loop {
                    bound_expr: "q".to_string(),
                    bound_val: 1,
                    idx_var: idx,
                    body: lower_ast_stmts(body),
                });
            }
            Stmt::Expr(e) => {
                let ce = canon_expr_to_crypto(&lower_syntax_expr(&e.node));
                out.push(GameStmt::Assign {
                    var: format!("_stmt_{}", out.len()),
                    expr: ce,
                });
            }
            _ => {}
        }
    }
    if !matches!(out.last(), Some(GameStmt::Return { .. })) {
        out.push(GameStmt::Return {
            expr: CryptoExpr::Const(CryptoConst::Zero),
        });
    }
    out
}

fn flatten_top_decls<'a>(items: &'a [Spanned<TopDecl>], out: &mut Vec<&'a Spanned<TopDecl>>) {
    for item in items {
        out.push(item);
        match &item.node {
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => flatten_top_decls(body, out),
            TopDecl::Assumption { games, .. } => flatten_top_decls(games, out),
            _ => {}
        }
    }
}

fn collect_proof_local_games(
    items: &[Spanned<ProofItem>],
    resolved: &mut BTreeMap<String, ResolvedGame>,
) {
    for it in items {
        match &it.node {
            ProofItem::Game {
                name,
                base,
                patches,
                body,
            } => {
                let rg = resolve_local_game(base.as_ref(), patches, body, resolved);
                resolved.insert(name.clone(), rg);
            }
            ProofItem::Case { body, .. } => collect_proof_local_games(body, resolved),
            _ => {}
        }
    }
}

/// Public source-binding helper: lower all concrete AST games (with transitive `with:`
/// patches and proof-local games) to certificate `GameIr`s for comparison against a
/// certificate's carried game table.
pub fn source_game_ir_map(ir: &TypedIr) -> BTreeMap<String, GameIr> {
    let mut out = BTreeMap::new();
    collect_ast_games(&ir.ast.items, &mut out);
    out
}

/// Collect all AST games with transitive `game H2 = H1 with:` patches applied (Spec 14 PRF-13).
/// NEVER substitutes synthetic `default_canonical_game` entries (Spec 14 PRF-17).
pub(super) fn collect_ast_games(items: &[Spanned<TopDecl>], out: &mut BTreeMap<String, GameIr>) {
    let mut all_decls = Vec::new();
    flatten_top_decls(items, &mut all_decls);
    let mut resolved = collect_resolved_games(&all_decls);

    // Also include proof-local `game H = Base with:` declarations so patched games in proofs lower cleanly.
    for d in &all_decls {
        match &d.node {
            TopDecl::Theorem { proof, .. } | TopDecl::Lemma { proof, .. } => {
                collect_proof_local_games(proof, &mut resolved);
            }
            _ => {}
        }
    }

    for (name, rg) in resolved {
        if rg.body.is_empty() {
            continue;
        }
        let param_names: Vec<String> = rg
            .params
            .into_iter()
            .filter(|s| !s.trim().is_empty())
            .collect();
        let stmts = lower_ast_stmts(&rg.body);
        out.insert(
            name.clone(),
            GameIr {
                name,
                params: param_names,
                private_state: Vec::new(),
                stmts,
            },
        );
    }
}

pub(super) struct AstReduction<'a> {
    pub(super) params: &'a [Param],
    pub(super) body: &'a [Spanned<Stmt>],
}

pub(super) fn collect_ast_reductions_and_assumptions<'a>(
    items: &'a [Spanned<TopDecl>],
) -> (
    BTreeMap<String, AstReduction<'a>>,
    BTreeMap<String, (Vec<Spanned<Stmt>>, Vec<Spanned<Stmt>>)>,
) {
    let mut all_decls = Vec::new();
    flatten_top_decls(items, &mut all_decls);
    let mut reds = BTreeMap::new();
    let mut assumps = BTreeMap::new();
    for d in all_decls {
        match &d.node {
            TopDecl::Reduction {
                name, params, body, ..
            } => {
                reds.insert(
                    name.clone(),
                    AstReduction {
                        params: params.as_slice(),
                        body: body.as_slice(),
                    },
                );
            }
            TopDecl::Assumption { name, games, .. } => {
                if let Some(pair) = extract_assumption_games(games) {
                    let base = name
                        .split('(')
                        .next()
                        .unwrap_or(name)
                        .trim()
                        .to_ascii_lowercase();
                    assumps.insert(base, pair);
                }
            }
            _ => {}
        }
    }
    (reds, assumps)
}

pub(super) fn find_theorem_claim_endpoints_v2(
    items: &[Spanned<TopDecl>],
    target_name: &str,
) -> Option<(String, String, bool)> {
    let mut all_decls = Vec::new();
    flatten_top_decls(items, &mut all_decls);
    for d in all_decls {
        match &d.node {
            TopDecl::Theorem { name, headers, .. } | TopDecl::Lemma { name, headers, .. }
                if name == target_name =>
            {
                if let Some(claim) = &headers.claim {
                    if let Expr::Binary {
                        op: BinOp::Indist | BinOp::IndistComp | BinOp::IndistStat | BinOp::IndistPerf,
                        lhs,
                        rhs,
                    } = &claim.node
                    {
                        let l = proofoven_prover::bound_algebra::format_expr_compact(&lhs.node);
                        let r = proofoven_prover::bound_algebra::format_expr_compact(&rhs.node);
                        let identical = expr_eq_ignore_span(&lhs.node, &rhs.node);
                        return Some((l, r, identical));
                    }
                }
                return None;
            }
            _ => {}
        }
    }
    None
}
