//! Phase 10 (`ProofCertificateV2`) bridge between ProofOven's `(TypedIr, ProverReport)`,
//! pure-Rust `proofoven-certcheck` V2 (`ProofCertificateV2`, `GameIr`, `HopEvidenceV2`),
//! and live Lean 4 `ProofOven.Kernel.HopProofV2` + `ProofOven.Metatheory.GameIrSoundness`.

use crate::certcheck_bridge::{
    parse_rat_bound, DifferentialCertReport, E_CERTCHECK_LEAN_DIVERGENCE,
};
use crate::crypto_expr::{
    find_rewrite_path, normalize_expr_for_lean, sexp_to_deep_crypto_expr,
    RewriteDir as BridgeRewriteDir,
};
use crate::emit::{derive_module_name, lean_string, sanitize_ident, sanitize_module_name};
use crate::runner;
use proofoven_certcheck::{
    apply_prhl_step, apply_rule_at, canonical_assumption_games, check_certificate_v2,
    inline_all_oracle_calls, lookup_rule_ref, replay_prhl_steps, subst_expr, subst_var_in_stmts,
    validate_hop_v2, CheckLimits, CnfClause, CnfFormula, CryptoBinOp, CryptoConst, CryptoExpr,
    CryptoExprStep, CryptoUnOp, Domain, ExprPath, GameIr, GameStmt, HopEvidenceV2, HopProofV2,
    LratStep, NonNegRat, O2hVariant, PrBadProof, PrhlStep, ProofCertificateV2, RatBound,
    RewriteDir, RigorLevel, StatRuleV2, ALLOWED_LEAN_AXIOMS,
};
use proofoven_ir::{TheoremItem, TypedIr};
use proofoven_prover::game_lower::{
    builtin_assumption_games, collect_resolved_games, expr_eq_ignore_span,
    extract_assumption_games, lower_syntax_expr, resolve_local_game, CanonBinOp, CanonExpr,
    CanonUnaryOp, DeepCryptoBinOp, DeepCryptoConst, DeepCryptoExpr, DeepCryptoUnOp, ResolvedGame,
};
use proofoven_prover::{HopStatus, HopVerification, ProverReport, TheoremProofReport};
use proofoven_syntax::{BinOp, Expr, Level, Param, Pattern, ProofItem, Spanned, Stmt, TopDecl};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::time::Instant;

// ============================================================================
// 1. AST & DeepCryptoExpr Lowering to `proofoven_certcheck::GameIr`
// ============================================================================

fn convert_level(level: Level) -> RigorLevel {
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

fn canonical_typed_ir_blake3(ir: &TypedIr, thm: Option<&TheoremProofReport>) -> String {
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

fn allowed_axioms_vec() -> Vec<String> {
    ALLOWED_LEAN_AXIOMS.iter().map(|s| (*s).to_string()).collect()
}

fn convert_deep_const(c: &DeepCryptoConst) -> CryptoConst {
    match c {
        DeepCryptoConst::Zero => CryptoConst::Zero,
        DeepCryptoConst::One => CryptoConst::One,
        DeepCryptoConst::Id => CryptoConst::Id,
        DeepCryptoConst::Bot => CryptoConst::Bot,
        DeepCryptoConst::AllOnes => CryptoConst::AllOnes,
        DeepCryptoConst::Nat(n) => CryptoConst::Nat(*n),
        DeepCryptoConst::Sym(s) => CryptoConst::Sym(s.clone()),
    }
}

fn convert_deep_unop(op: DeepCryptoUnOp) -> CryptoUnOp {
    match op {
        DeepCryptoUnOp::Neg => CryptoUnOp::Neg,
        DeepCryptoUnOp::BvNeg => CryptoUnOp::BvNeg,
        DeepCryptoUnOp::BvNot => CryptoUnOp::BvNot,
        DeepCryptoUnOp::GrpInv => CryptoUnOp::GrpInv,
        DeepCryptoUnOp::Ntt => CryptoUnOp::Ntt,
        DeepCryptoUnOp::Intt => CryptoUnOp::Intt,
        DeepCryptoUnOp::RoHash => CryptoUnOp::RoHash,
        DeepCryptoUnOp::SpongePad => CryptoUnOp::SpongePad,
        DeepCryptoUnOp::MdChop => CryptoUnOp::MdChop,
        DeepCryptoUnOp::BlindHandle => CryptoUnOp::BlindHandle,
        DeepCryptoUnOp::ProjFst => CryptoUnOp::ProjFst,
        DeepCryptoUnOp::ProjSnd => CryptoUnOp::ProjSnd,
    }
}

fn convert_deep_binop(op: DeepCryptoBinOp) -> CryptoBinOp {
    match op {
        DeepCryptoBinOp::Xor => CryptoBinOp::Xor,
        DeepCryptoBinOp::BvAnd => CryptoBinOp::BvAnd,
        DeepCryptoBinOp::BvOr => CryptoBinOp::BvOr,
        DeepCryptoBinOp::BvAdd => CryptoBinOp::BvAdd,
        DeepCryptoBinOp::BvSub => CryptoBinOp::BvSub,
        DeepCryptoBinOp::BvShl => CryptoBinOp::BvShl,
        DeepCryptoBinOp::BvShr => CryptoBinOp::BvShr,
        DeepCryptoBinOp::Rotl => CryptoBinOp::Rotl,
        DeepCryptoBinOp::Rotr => CryptoBinOp::Rotr,
        DeepCryptoBinOp::ModAdd => CryptoBinOp::ModAdd,
        DeepCryptoBinOp::ModSub => CryptoBinOp::ModSub,
        DeepCryptoBinOp::ModMul => CryptoBinOp::ModMul,
        DeepCryptoBinOp::Gmul => CryptoBinOp::Gmul,
        DeepCryptoBinOp::Gexp => CryptoBinOp::Gexp,
        DeepCryptoBinOp::Pairing => CryptoBinOp::Pairing,
        DeepCryptoBinOp::CtMul => CryptoBinOp::CtMul,
        DeepCryptoBinOp::Dec => CryptoBinOp::Dec,
        DeepCryptoBinOp::TdpEval => CryptoBinOp::TdpEval,
        DeepCryptoBinOp::TdpInv => CryptoBinOp::TdpInv,
        DeepCryptoBinOp::PedersenCom => CryptoBinOp::PedersenCom,
        DeepCryptoBinOp::GlInnerProd => CryptoBinOp::GlInnerProd,
        DeepCryptoBinOp::RoQuery => CryptoBinOp::RoQuery,
        DeepCryptoBinOp::RoDomainSplit => CryptoBinOp::RoDomainSplit,
        DeepCryptoBinOp::PkgSeq => CryptoBinOp::PkgSeq,
        DeepCryptoBinOp::PkgPar => CryptoBinOp::PkgPar,
        DeepCryptoBinOp::FrameSep => CryptoBinOp::FrameSep,
        DeepCryptoBinOp::PresampleCommit => CryptoBinOp::PresampleCommit,
        DeepCryptoBinOp::PresampleReprogram => CryptoBinOp::PresampleReprogram,
        DeepCryptoBinOp::RejectUnroll => CryptoBinOp::RejectUnroll,
        DeepCryptoBinOp::HcoeffSplit => CryptoBinOp::HcoeffSplit,
        DeepCryptoBinOp::IndiffSim => CryptoBinOp::IndiffSim,
        DeepCryptoBinOp::AgmLinRep => CryptoBinOp::AgmLinRep,
        DeepCryptoBinOp::AgmPairCheck => CryptoBinOp::AgmPairCheck,
        DeepCryptoBinOp::KzgOpen => CryptoBinOp::KzgOpen,
    }
}

fn convert_deep_expr(e: &DeepCryptoExpr) -> CryptoExpr {
    let norm = normalize_expr_for_lean(e.clone());
    convert_deep_expr_inner(&norm)
}

fn convert_deep_expr_inner(e: &DeepCryptoExpr) -> CryptoExpr {
    match e {
        DeepCryptoExpr::Var(s) => CryptoExpr::Var(s.clone()),
        DeepCryptoExpr::Const(c) => CryptoExpr::Const(convert_deep_const(c)),
        DeepCryptoExpr::UnOp(op, inner) => {
            CryptoExpr::UnOp(convert_deep_unop(*op), Box::new(convert_deep_expr_inner(inner)))
        }
        DeepCryptoExpr::BinOp(op, l, r) => CryptoExpr::BinOp(
            convert_deep_binop(*op),
            Box::new(convert_deep_expr_inner(l)),
            Box::new(convert_deep_expr_inner(r)),
        ),
        DeepCryptoExpr::LetBind(x, val, body) => CryptoExpr::LetBind(
            x.clone(),
            Box::new(convert_deep_expr_inner(val)),
            Box::new(convert_deep_expr_inner(body)),
        ),
        DeepCryptoExpr::Sample(x, dist, body) => {
            CryptoExpr::Sample(x.clone(), dist.clone(), Box::new(convert_deep_expr_inner(body)))
        }
        DeepCryptoExpr::App(f, args) => {
            CryptoExpr::App(f.clone(), args.iter().map(convert_deep_expr_inner).collect())
        }
    }
}

fn canon_expr_to_crypto(e: &CanonExpr) -> CryptoExpr {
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

fn lower_pattern_var(pat: &Pattern) -> String {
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
        Pattern::Index { base, .. } | Pattern::Field { base, .. } if !base.trim().is_empty() => {
            base.clone()
        }
        Pattern::Constructor { name, .. } if !name.trim().is_empty() => name.clone(),
        _ => "tmp".to_string(),
    }
}

fn lower_domain(expr: &Expr) -> Domain {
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

fn lower_ast_stmts(stmts: &[Spanned<Stmt>]) -> Vec<GameStmt> {
    let mut out = Vec::new();
    for sp in stmts {
        match &sp.node {
            Stmt::Assign { pattern, value, .. } => {
                let var = lower_pattern_var(pattern);
                let expr = canon_expr_to_crypto(&lower_syntax_expr(&value.node));
                out.push(GameStmt::Assign { var, expr });
            }
            Stmt::Sample { pattern, dist } => {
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
fn collect_ast_games(items: &[Spanned<TopDecl>], out: &mut BTreeMap<String, GameIr>) {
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

struct AstReduction<'a> {
    params: &'a [Param],
    body: &'a [Spanned<Stmt>],
}

fn collect_ast_reductions_and_assumptions<'a>(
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

fn find_theorem_claim_endpoints_v2(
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

// ============================================================================
// 2. Honest Non-Fabricating V2 Helpers (`PRF-17`)
// ============================================================================

fn extract_assumption_name(hop: &HopVerification, item: Option<&TheoremItem>) -> String {
    let strat = hop.strategy.trim();
    if let Some(rest) = strat.split_once(':').map(|(_, r)| r.trim()) {
        if !rest.is_empty() {
            return rest.to_string();
        }
    }
    if let Some(rest) = strat
        .split_once('(')
        .and_then(|(_, r)| r.strip_suffix(')'))
        .map(str::trim)
    {
        if !rest.is_empty() {
            return rest.to_string();
        }
    }
    if let Some(i) = item {
        for a in &i.assuming {
            let trimmed = a.trim();
            if !trimmed.is_empty()
                && (hop.loss_expr.contains(trimmed)
                    || hop.detail.contains(trimmed)
                    || hop.strategy.contains(trimmed))
            {
                return trimmed.to_string();
            }
        }
    }
    if let Some(i) = item {
        if let Some(first) = i.assuming.first() {
            if !first.trim().is_empty() {
                return first.trim().to_string();
            }
        }
    }
    let loss = hop.loss_expr.trim();
    if !loss.is_empty() && loss != "0" {
        return loss.to_string();
    }
    "Assump".to_string()
}

fn infer_advantage_factor(loss: &RatBound, assumption_name: &str) -> NonNegRat {
    let adv_paren = format!("Adv({assumption_name})");
    let adv_under = format!("Adv_{assumption_name}");
    if let Some(c) = loss
        .terms
        .get(assumption_name)
        .or_else(|| loss.terms.get(&adv_paren))
        .or_else(|| loss.terms.get(&adv_under))
    {
        if c.is_positive() {
            return c.clone();
        }
    }
    NonNegRat::one()
}

fn extract_reduction_name_from_detail(detail: &str) -> Option<String> {
    // Matches `verified reduction '<RedName>' to ...` emitted by prover.rs.
    let marker = "verified reduction '";
    let start = detail.find(marker)? + marker.len();
    let rest = &detail[start..];
    let end = rest.find('\'')?;
    let name = rest[..end].trim();
    if name.is_empty() {
        None
    } else {
        Some(name.to_string())
    }
}

fn convert_rewrite_steps_to_prhl(
    trace: &proofoven_rewrite::RewriteProofTrace,
) -> Option<(CryptoExpr, CryptoExpr, Vec<CryptoExprStep>)> {
    if trace.lhs.trim().is_empty() || trace.rhs.trim().is_empty() {
        return None;
    }
    let lhs_deep = sexp_to_deep_crypto_expr(&trace.lhs);
    let rhs_deep = sexp_to_deep_crypto_expr(&trace.rhs);
    let lhs = convert_deep_expr(&lhs_deep);
    let rhs = convert_deep_expr(&rhs_deep);

    let mut steps = Vec::with_capacity(trace.steps.len());
    for st in &trace.steps {
        let bridge_dir = BridgeRewriteDir::from_str(&st.direction);
        let dir = match bridge_dir {
            BridgeRewriteDir::Forward => RewriteDir::Forward,
            BridgeRewriteDir::Backward => RewriteDir::Backward,
        };
        let before_deep = sexp_to_deep_crypto_expr(&st.before);
        let after_deep = sexp_to_deep_crypto_expr(&st.after);
        let before_ce = convert_deep_expr(&before_deep);
        let indices =
            find_rewrite_path(&st.rule_id, bridge_dir, &before_deep, &after_deep).unwrap_or_default();
        let path = ExprPath::from_indices(&indices, &before_ce).unwrap_or(ExprPath::Here);
        steps.push(CryptoExprStep {
            rule_id: st.rule_id.clone(),
            dir,
            path,
        });
    }
    Some((lhs, rhs, steps))
}

/// Collect all valid sub-expression `ExprPath`s inside `expr` (bounded by `max_paths`).
fn collect_expr_paths(expr: &CryptoExpr, out: &mut Vec<ExprPath>, max_paths: usize) {
    if out.len() >= max_paths {
        return;
    }
    out.push(ExprPath::Here);
    match expr {
        CryptoExpr::UnOp(_, inner) => {
            let mut sub = Vec::new();
            collect_expr_paths(inner, &mut sub, max_paths.saturating_sub(out.len()));
            for p in sub {
                if out.len() >= max_paths {
                    break;
                }
                out.push(ExprPath::UnArg(Box::new(p)));
            }
        }
        CryptoExpr::BinOp(_, l, r) => {
            let mut sub_l = Vec::new();
            collect_expr_paths(l, &mut sub_l, max_paths.saturating_sub(out.len()));
            for p in sub_l {
                if out.len() >= max_paths {
                    break;
                }
                out.push(ExprPath::BinL(Box::new(p)));
            }
            let mut sub_r = Vec::new();
            collect_expr_paths(r, &mut sub_r, max_paths.saturating_sub(out.len()));
            for p in sub_r {
                if out.len() >= max_paths {
                    break;
                }
                out.push(ExprPath::BinR(Box::new(p)));
            }
        }
        CryptoExpr::App(_, args) => {
            for (idx, arg) in args.iter().enumerate() {
                if out.len() >= max_paths {
                    break;
                }
                let mut sub = Vec::new();
                collect_expr_paths(arg, &mut sub, max_paths.saturating_sub(out.len()));
                for p in sub {
                    if out.len() >= max_paths {
                        break;
                    }
                    out.push(ExprPath::AppArg(idx, Box::new(p)));
                }
            }
        }
        _ => {}
    }
}

/// Strip leading `SampleBody` / `LetBody` path wrappers when adapting a whole-game rewrite
/// trace path to an inner statement expression.
fn strip_binder_path_prefix(mut p: ExprPath) -> ExprPath {
    loop {
        match p {
            ExprPath::SampleBody(inner) | ExprPath::LetBody(inner) => p = *inner,
            other => return other,
        }
    }
}

/// Sound algebraic rules commonly needed for statement-level `ExprRewriteAt` synthesis
/// (e.g., `(g^a)^b === g^(a * b)`, XOR/Mod/Group commutativity/associativity/cancellation).
const ALGEBRAIC_V2_RULES: &[&str] = &[
    "rw_gexp_mul",
    "rw_gexp_add",
    "rw_gexp_zero",
    "rw_grp_exp_one",
    "rw_grp_exp_mul_dist",
    "rw_grp_exp_neg",
    "rw_gmul_comm",
    "rw_gmul_assoc",
    "rw_gmul_id_right",
    "rw_grp_mul_id_left",
    "rw_gmul_inv_right",
    "rw_grp_mul_inv_self",
    "rw_grp_inv_inv",
    "rw_xor_comm",
    "rw_xor_assoc",
    "rw_xor_zero_right",
    "rw_xor_zero_left",
    "rw_xor_self",
    "rw_xor_cancel_right",
    "rw_bv_xor_cancel_left",
    "rw_add_comm",
    "rw_add_assoc",
    "rw_add_zero_right",
    "rw_mod_add_zero",
    "rw_mod_sub_self",
    "rw_mod_sub_cancel",
    "rw_mod_sub_zero",
    "rw_mul_comm",
    "rw_mul_assoc",
    "rw_mul_one_right",
    "rw_mod_mul_one",
    "rw_mod_mul_zero",
    "rw_mod_mul_zero_left",
    "rw_mod_dist_left",
    "rw_mod_dist_right",
    "rw_pairing_bilin_left",
    "rw_pairing_bilin_right",
];

/// Synthesize a sound `Vec<CryptoExprStep>` rewriting `from_expr` to `to_expr` using
/// `apply_rule_at` (verified by `replay_prhl_steps` at the caller).
fn find_expr_rewrite_steps(
    from_expr: &CryptoExpr,
    to_expr: &CryptoExpr,
    trace: Option<&proofoven_rewrite::RewriteProofTrace>,
) -> Option<Vec<CryptoExprStep>> {
    if from_expr == to_expr {
        return Some(Vec::new());
    }

    // 1. Try converting the prover's rewrite trace directly, or with binder path wrappers stripped.
    if let Some(tr) = trace {
        if let Some((_lhs, _rhs, ce_steps)) = convert_rewrite_steps_to_prhl(tr) {
            for stripped in [false, true] {
                let mut cur = from_expr.clone();
                let mut out_steps = Vec::with_capacity(ce_steps.len());
                let mut ok = !ce_steps.is_empty();
                for st in &ce_steps {
                    let path = if stripped {
                        strip_binder_path_prefix(st.path.clone())
                    } else {
                        st.path.clone()
                    };
                    let Some(rule) = lookup_rule_ref(&st.rule_id) else {
                        ok = false;
                        break;
                    };
                    match apply_rule_at(rule, st.dir, &path, &cur) {
                        Some(next) => {
                            cur = next;
                            out_steps.push(CryptoExprStep {
                                rule_id: st.rule_id.clone(),
                                dir: st.dir,
                                path,
                            });
                        }
                        None => {
                            // Try locating any matching sub-path in `cur` for this trace rule.
                            let mut paths = Vec::new();
                            collect_expr_paths(&cur, &mut paths, 64);
                            let mut matched = None;
                            for p in paths {
                                if let Some(next) = apply_rule_at(rule, st.dir, &p, &cur) {
                                    matched = Some((next, p));
                                    break;
                                }
                            }
                            if let Some((next, p)) = matched {
                                cur = next;
                                out_steps.push(CryptoExprStep {
                                    rule_id: st.rule_id.clone(),
                                    dir: st.dir,
                                    path: p,
                                });
                            } else {
                                ok = false;
                                break;
                            }
                        }
                    }
                }
                if ok && &cur == to_expr {
                    return Some(out_steps);
                }
            }
        }
    }

    // 2. Direct 1-step algebraic rewrite over all sub-paths of `from_expr` (e.g. `(g^a)^b -> g^(a*b)`).
    let mut paths = Vec::new();
    collect_expr_paths(from_expr, &mut paths, 64);
    let mut frontier: Vec<(CryptoExpr, CryptoExprStep)> = Vec::new();
    for rule_id in ALGEBRAIC_V2_RULES {
        let Some(rule) = lookup_rule_ref(rule_id) else {
            continue;
        };
        for dir in [RewriteDir::Forward, RewriteDir::Backward] {
            for p in &paths {
                if let Some(next) = apply_rule_at(rule, dir, p, from_expr) {
                    let step = CryptoExprStep {
                        rule_id: (*rule_id).to_string(),
                        dir,
                        path: p.clone(),
                    };
                    if &next == to_expr {
                        return Some(vec![step]);
                    }
                    if frontier.len() < 48 && &next != from_expr {
                        frontier.push((next, step));
                    }
                }
            }
        }
    }

    // 3. Direct 2-step algebraic rewrite (e.g. `rw_gexp_mul` + `rw_mul_comm`).
    for (mid, step1) in &frontier {
        let mut mid_paths = Vec::new();
        collect_expr_paths(mid, &mut mid_paths, 48);
        for rule_id in ALGEBRAIC_V2_RULES {
            let Some(rule) = lookup_rule_ref(rule_id) else {
                continue;
            };
            for dir in [RewriteDir::Forward, RewriteDir::Backward] {
                for p in &mid_paths {
                    if let Some(next) = apply_rule_at(rule, dir, p, mid) {
                        if &next == to_expr {
                            return Some(vec![
                                step1.clone(),
                                CryptoExprStep {
                                    rule_id: (*rule_id).to_string(),
                                    dir,
                                    path: p.clone(),
                                },
                            ]);
                        }
                    }
                }
            }
        }
    }

    None
}

/// Attempt to synthesize a genuine, replayable `Vec<PrhlStep>` equating two concrete
/// `GameIr`s (`from` -> `to`) using ONLY sound pRHL transformations verified by `replay_prhl_steps`.
fn find_real_prhl_steps(
    from: &GameIr,
    to: &GameIr,
    trace: Option<&proofoven_rewrite::RewriteProofTrace>,
    limits: &CheckLimits,
) -> Option<Vec<PrhlStep>> {
    // 1. Direct structural equality (0 steps).
    if replay_prhl_steps(from, to, &[], limits).is_ok() {
        return Some(Vec::new());
    }

    // 2. Single adjacent independent swap (e.g., `Sample k; Sample r` <-> `Sample r; Sample k`).
    for idx in 0..from.stmts.len().saturating_sub(1) {
        let step = vec![PrhlStep::SwapIndependent { stmt_idx: idx }];
        if replay_prhl_steps(from, to, &step, limits).is_ok() {
            return Some(step);
        }
    }

    // 2b. Single dead assignment/sample elimination (`from` has 1 extra dead statement).
    if from.stmts.len() == to.stmts.len() + 1 {
        for idx in 0..from.stmts.len() {
            let step = vec![PrhlStep::DeadAssignElim { stmt_idx: idx }];
            if replay_prhl_steps(from, to, &step, limits).is_ok() {
                return Some(step);
            }
        }
    }

    // 3. Greedy AlphaRename + SwapIndependent + ExprRewriteAt alignment for matching statement counts.
    if from.stmts.len() == to.stmts.len() {
        let mut cur = from.clone();
        let mut steps = Vec::new();
        let mut progressed = true;
        while progressed && cur.stmts != to.stmts && steps.len() < 32 {
            progressed = false;
            for i in 0..cur.stmts.len() {
                if cur.stmts[i] == to.stmts[i] {
                    continue;
                }
                // Try swapping adjacent independent statements if `cur[i+1]` matches `to[i]`
                if i + 1 < cur.stmts.len() && cur.stmts[i + 1] == to.stmts[i] {
                    let st = PrhlStep::SwapIndependent { stmt_idx: i };
                    if let Ok(next) = apply_prhl_step(&cur, &st, limits) {
                        cur = next;
                        steps.push(st);
                        progressed = true;
                        break;
                    }
                }
                // Try alpha-renaming binder at `i`
                let binder_pair = match (&cur.stmts[i], &to.stmts[i]) {
                    (
                        GameStmt::Sample {
                            var: v1,
                            domain: d1,
                        },
                        GameStmt::Sample {
                            var: v2,
                            domain: d2,
                        },
                    ) if d1 == d2 && v1 != v2 => Some((v1.clone(), v2.clone())),
                    (
                        GameStmt::Assign { var: v1, .. },
                        GameStmt::Assign { var: v2, .. },
                    ) if v1 != v2 => Some((v1.clone(), v2.clone())),
                    _ => None,
                };
                if let Some((old_var, new_var)) = binder_pair {
                    let st = PrhlStep::AlphaRename { old_var, new_var };
                    if let Ok(next) = apply_prhl_step(&cur, &st, limits) {
                        cur = next;
                        steps.push(st);
                        progressed = true;
                        break;
                    }
                }
                // W1-P2-30: Try sound algebraic `ExprRewriteAt` on `Return`, `Assign`, or `If` cond
                // (e.g., `(g^a)^b === g^(a * b)`).
                let expr_pair = match (&cur.stmts[i], &to.stmts[i]) {
                    (GameStmt::Return { expr: e1 }, GameStmt::Return { expr: e2 }) if e1 != e2 => {
                        Some((e1, e2))
                    }
                    (
                        GameStmt::Assign { var: v1, expr: e1 },
                        GameStmt::Assign { var: v2, expr: e2 },
                    ) if v1 == v2 && e1 != e2 => Some((e1, e2)),
                    (
                        GameStmt::If {
                            cond: c1,
                            then_stmts: t1,
                            else_stmts: el1,
                        },
                        GameStmt::If {
                            cond: c2,
                            then_stmts: t2,
                            else_stmts: el2,
                        },
                    ) if c1 != c2 && t1 == t2 && el1 == el2 => Some((c1, c2)),
                    _ => None,
                };
                if let Some((from_e, to_e)) = expr_pair {
                    if let Some(ce_steps) = find_expr_rewrite_steps(from_e, to_e, trace) {
                        let st = PrhlStep::ExprRewriteAt {
                            stmt_idx: i,
                            expected_rhs: to_e.clone(),
                            steps: ce_steps,
                        };
                        if let Ok(next) = apply_prhl_step(&cur, &st, limits) {
                            cur = next;
                            steps.push(st);
                            progressed = true;
                            break;
                        }
                    }
                }
            }
        }
        if replay_prhl_steps(from, to, &steps, limits).is_ok() {
            return Some(steps);
        }
    }

    // 4. Single expression rewrite at a differing statement backed by a real rewrite trace.
    if let Some(tr) = trace {
        if let Some((_lhs, rhs, ce_steps)) = convert_rewrite_steps_to_prhl(tr) {
            if from.stmts.len() == to.stmts.len() {
                let mut diff_indices = Vec::new();
                for i in 0..from.stmts.len() {
                    if from.stmts[i] != to.stmts[i] {
                        diff_indices.push(i);
                    }
                }
                if diff_indices.len() == 1 {
                    let idx = diff_indices[0];
                    let expected_rhs = match &to.stmts[idx] {
                        GameStmt::Assign { expr, .. }
                        | GameStmt::Return { expr }
                        | GameStmt::If { cond: expr, .. } => expr.clone(),
                        _ => rhs,
                    };
                    let step = vec![PrhlStep::ExprRewriteAt {
                        stmt_idx: idx,
                        expected_rhs,
                        steps: ce_steps,
                    }];
                    if replay_prhl_steps(from, to, &step, limits).is_ok() {
                        return Some(step);
                    }
                }
            }
        }
    }

    None
}

/// Lower a functional-oracle `TopDecl::Reduction` (e.g. `reduction Red_PRF_CPA(f) for PRF:`)
/// into a concrete `GameIr` with `GameStmt::OracleCall` at every call `f(args...)`.
fn lower_oracle_reduction_ctx(
    red_name: &str,
    red: &AstReduction<'_>,
    oracle_name: &str,
) -> Option<GameIr> {
    let oracle_param = red.params.first()?.name.as_str();
    let mut out = Vec::new();
    let mut saw_oracle_call = false;
    for sp in red.body {
        match &sp.node {
            Stmt::Assign { pattern, value, .. } => {
                let var = lower_pattern_var(pattern);
                if let Expr::Call { callee, args, .. } = &value.node {
                    if matches!(&callee.node, Expr::Ident(c) if c == oracle_param) {
                        saw_oracle_call = true;
                        let call_args = args
                            .iter()
                            .map(|a| canon_expr_to_crypto(&lower_syntax_expr(&a.value.node)))
                            .collect();
                        out.push(GameStmt::OracleCall {
                            dst: var,
                            oracle_name: oracle_name.to_string(),
                            args: call_args,
                        });
                        continue;
                    }
                }
                let expr = canon_expr_to_crypto(&lower_syntax_expr(&value.node));
                out.push(GameStmt::Assign { var, expr });
            }
            Stmt::Sample { pattern, dist } => {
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
            _ => return None,
        }
    }
    if !saw_oracle_call {
        return None;
    }
    Some(GameIr {
        name: red_name.to_string(),
        params: Vec::new(),
        private_state: Vec::new(),
        stmts: out,
    })
}

fn lower_assumption_pair_from_stmts(
    assump_name: &str,
    real_stmts: &[Spanned<Stmt>],
    ideal_stmts: &[Spanned<Stmt>],
) -> (GameIr, GameIr) {
    let mk = |suffix: &str, stmts: &[Spanned<Stmt>]| {
        let lowered = lower_ast_stmts(stmts);
        let mut priv_state = Vec::new();
        for st in &lowered {
            if let GameStmt::Sample { var, .. } = st {
                // Keep key/secret samples private when not directly returned.
                let directly_returned = matches!(
                    lowered.last(),
                    Some(GameStmt::Return { expr: CryptoExpr::Var(rv) }) if rv == var
                );
                if !directly_returned {
                    priv_state.push(var.clone());
                }
            }
        }
        // Collapse trailing `Assign { var: y, expr }; Return { expr: Var(y) }` into `Return { expr }`
        // when `y` is the final output so `splice_callee_call` binds the caller's `dst` directly.
        let mut compact = lowered;
        if compact.len() >= 2 {
            let last_ret_var = match compact.last() {
                Some(GameStmt::Return {
                    expr: CryptoExpr::Var(v),
                }) => Some(v.clone()),
                _ => None,
            };
            if let Some(rv) = last_ret_var {
                if let GameStmt::Assign { var, expr } = &compact[compact.len() - 2] {
                    if var == &rv {
                        let ret_e = expr.clone();
                        compact.pop();
                        compact.pop();
                        compact.push(GameStmt::Return { expr: ret_e });
                    }
                }
            }
        }
        let params = if compact.iter().any(|s| match s {
            GameStmt::Return { expr } | GameStmt::Assign { expr, .. } => {
                format!("{expr:?}").contains("\"x\"")
            }
            _ => false,
        }) {
            vec!["x".to_string()]
        } else {
            Vec::new()
        };
        GameIr {
            name: format!("{}_{suffix}", sanitize_ident(assump_name)),
            params,
            private_state: priv_state,
            stmts: compact,
        }
    };
    (mk("real", real_stmts), mk("ideal", ideal_stmts))
}

// ============================================================================
// 3. `try_emit_certcheck_v2` & `emit_certcheck_v2` (Spec 14 PRF-17 Fail-Closed)
// ============================================================================

#[allow(clippy::too_many_arguments)]
fn try_emit_theorem_v2(
    ir: &TypedIr,
    thm: &TheoremProofReport,
    ast_games: &BTreeMap<String, GameIr>,
    ast_reductions: &BTreeMap<String, AstReduction<'_>>,
    ast_assumptions: &BTreeMap<String, (Vec<Spanned<Stmt>>, Vec<Spanned<Stmt>>)>,
    protocol_name: &str,
    rigor_level: RigorLevel,
    limits: &CheckLimits,
) -> Result<Vec<ProofCertificateV2>, String> {
    let item = ir.theorem_items.iter().find(|t| t.name == thm.theorem_name);
    let typed_ir_blake3 = canonical_typed_ir_blake3(ir, Some(thm));
    // Spec 14 PRF-17: NEVER mutate or inflate `claimed_bound`!
    let claimed_bound = parse_rat_bound(&thm.claimed_bound);

    if thm.admit_count > 0 {
        return Err(format!(
            "theorem '{}' has {} open admit/unchecked gap(s) and cannot emit a V2 certificate",
            thm.theorem_name, thm.admit_count
        ));
    }

    let mut case_groups: Vec<(String, Vec<&HopVerification>)> = Vec::new();
    for h in &thm.hops {
        if let Some((_, list)) = case_groups.iter_mut().find(|(k, _)| k == &h.case_name) {
            list.push(h);
        } else {
            case_groups.push((h.case_name.clone(), vec![h]));
        }
    }
    if case_groups.is_empty() {
        case_groups.push(("default".to_string(), Vec::new()));
    }

    let multi_case = case_groups.len() > 1;
    let claim_endpoints = find_theorem_claim_endpoints_v2(&ir.ast.items, &thm.theorem_name);
    let mut certs = Vec::new();

    for (case_name, case_hops) in case_groups {
        let mut declared_assumptions: BTreeSet<String> = BTreeSet::new();
        if let Some(i) = item {
            for a in &i.assuming {
                let trimmed = a.trim();
                if !trimmed.is_empty() {
                    declared_assumptions.insert(trimmed.to_string());
                }
            }
        }

        let mut games: BTreeMap<String, GameIr> = BTreeMap::new();
        let mut hops: Vec<HopProofV2> = Vec::with_capacity(case_hops.len());

        // Empty hop list: ONLY valid if claim endpoints are syntactically identical AND defined in AST!
        if case_hops.is_empty() {
            match &claim_endpoints {
                Some((lhs, rhs, true)) => {
                    let Some(g) = ast_games.get(lhs).cloned() else {
                        return Err(format!(
                            "missing concrete AST GameIr for reflexive claim endpoint '{lhs}' in '{}' (PRF-17)",
                            thm.theorem_name
                        ));
                    };
                    games.insert(lhs.clone(), g);
                    let theorem_name = if multi_case {
                        format!("{}__{}", thm.theorem_name, sanitize_ident(&case_name))
                    } else {
                        thm.theorem_name.clone()
                    };
                    let mut cert = ProofCertificateV2 {
                        schema_version: 2,
                        rigor_level,
                        protocol_name: protocol_name.to_string(),
                        theorem_name,
                        typed_ir_blake3: typed_ir_blake3.clone(),
                        proof_pure_digest: String::new(),
                        claim_start: lhs.clone(),
                        claim_end: rhs.clone(),
                        games,
                        declared_assumptions: declared_assumptions.into_iter().collect(),
                        claimed_bound: claimed_bound.clone(),
                        hops: Vec::new(),
                        axioms: allowed_axioms_vec(),
                        lrat_proofs: Vec::new(),
                    };
                    cert.seal_pure_digest();
                    let res = check_certificate_v2(&cert, limits);
                    if !res.accepted {
                        return Err(format!(
                            "V2 certificate for '{}' failed self-check: {:?}",
                            thm.theorem_name, res.reject_reason
                        ));
                    }
                    certs.push(cert);
                    continue;
                }
                _ => {
                    return Err(format!(
                        "unproved theorem '{}' has empty proof with non-identical endpoints (PRF-01 / PRF-17)",
                        thm.theorem_name
                    ));
                }
            }
        }

        for (hop_idx, h) in case_hops.iter().enumerate() {
            // Spec 14 PRF-17: NEVER inflate `loss` or fabricate evidence for unverified hops!
            if h.status != HopStatus::Verified {
                return Err(format!(
                    "theorem '{}' hop #{hop_idx} ({} ~> {}) is not mechanically verified (status {:?}, strategy '{}')",
                    thm.theorem_name, h.from_game, h.to_game, h.status, h.strategy
                ));
            }
            let loss = parse_rat_bound(&h.loss_expr);
            let strat_lower = h.strategy.to_ascii_lowercase();

            // Spec 14 PRF-17: Both endpoint games MUST come strictly from real AST games!
            let Some(g_from) = ast_games.get(&h.from_game).cloned() else {
                return Err(format!(
                    "theorem '{}' hop #{hop_idx}: missing concrete AST GameIr for '{}' (refusing default_canonical_game per PRF-17)",
                    thm.theorem_name, h.from_game
                ));
            };
            let Some(g_to) = ast_games.get(&h.to_game).cloned() else {
                return Err(format!(
                    "theorem '{}' hop #{hop_idx}: missing concrete AST GameIr for '{}' (refusing default_canonical_game per PRF-17)",
                    thm.theorem_name, h.to_game
                ));
            };

            let evidence = if (strat_lower == "egg"
                || strat_lower == "canonicalize"
                || strat_lower == "rewrite")
                && loss.is_zero()
            {
                let Some(steps) =
                    find_real_prhl_steps(&g_from, &g_to, h.proof_trace.as_ref(), limits)
                else {
                    return Err(format!(
                        "theorem '{}' hop #{hop_idx} ({} ~> {}): could not construct replayable V2 pRHL steps over real AST GameIrs without fabrication (PRF-17)",
                        thm.theorem_name, h.from_game, h.to_game
                    ));
                };
                HopEvidenceV2::ProgramEquiv { steps }
            } else if strat_lower == "reduce"
                && h.reduction_real_trace.is_some()
                && h.reduction_ideal_trace.is_some()
            {
                let assumption_name = extract_assumption_name(h, item);
                let Some(red_name) = extract_reduction_name_from_detail(&h.detail) else {
                    return Err(format!(
                        "theorem '{}' hop #{hop_idx}: missing declared reduction name for V2 ReductionV2 (PRF-17)",
                        thm.theorem_name
                    ));
                };
                let Some(red_decl) = ast_reductions.get(&red_name) else {
                    return Err(format!(
                        "theorem '{}' hop #{hop_idx}: reduction '{red_name}' not found in AST (PRF-17)",
                        thm.theorem_name
                    ));
                };
                if loss.is_zero() {
                    return Err(format!(
                        "theorem '{}' hop #{hop_idx}: ReductionV2 cannot have zero loss (PRF-17)",
                        thm.theorem_name
                    ));
                }
                let advantage_factor = infer_advantage_factor(&loss, &assumption_name);
                let oracle_name = format!("O_{}", sanitize_ident(&assumption_name));
                let Some(reduction_ctx) =
                    lower_oracle_reduction_ctx(&red_name, red_decl, &oracle_name)
                else {
                    return Err(format!(
                        "theorem '{}' hop #{hop_idx}: reduction '{red_name}' cannot be lowered faithfully to V2 GameIr OracleCall without game substitution (PRF-17)",
                        thm.theorem_name
                    ));
                };

                let assump_base_low = assumption_name
                    .split('(')
                    .next()
                    .unwrap_or(&assumption_name)
                    .trim()
                    .to_ascii_lowercase();

                let mut candidate_pairs: Vec<(GameIr, GameIr, Option<(GameIr, GameIr)>)> = Vec::new();
                if let Some((ur, ui)) = ast_assumptions.get(&assump_base_low) {
                    let pair = lower_assumption_pair_from_stmts(&assumption_name, ur, ui);
                    candidate_pairs.push((pair.0.clone(), pair.1.clone(), Some(pair)));
                }
                if let Some((cr, ci)) = canonical_assumption_games(&assumption_name) {
                    candidate_pairs.push((cr, ci, None));
                }
                if let Some((br, bi)) = builtin_assumption_games(&assumption_name) {
                    let pair = lower_assumption_pair_from_stmts(&assumption_name, &br, &bi);
                    candidate_pairs.push((pair.0.clone(), pair.1.clone(), Some(pair)));
                }

                let mut built_ev: Option<HopEvidenceV2> = None;
                let decl_refs: BTreeSet<&str> = declared_assumptions
                    .iter()
                    .map(String::as_str)
                    .chain(std::iter::once(assumption_name.as_str()))
                    .collect();

                for (l_a, r_a, custom_opt) in candidate_pairs {
                    let (Ok(inst_r), Ok(inst_i)) = (
                        inline_all_oracle_calls(&reduction_ctx, &oracle_name, &l_a),
                        inline_all_oracle_calls(&reduction_ctx, &oracle_name, &r_a),
                    ) else {
                        continue;
                    };
                    // Try forward orientation: g_from == inst_r && inst_i == g_to
                    if let (Some(rs), Some(is)) = (
                        find_real_prhl_steps(&g_from, &inst_r, None, limits),
                        find_real_prhl_steps(&inst_i, &g_to, None, limits),
                    ) {
                        let cand = HopEvidenceV2::ReductionV2 {
                            assumption_name: assumption_name.clone(),
                            reduction_ctx: reduction_ctx.clone(),
                            oracle_name: oracle_name.clone(),
                            real_steps: rs,
                            ideal_steps: is,
                            advantage_factor: advantage_factor.clone(),
                            reduction_loss_term: loss.clone(),
                            custom_assumption_games: custom_opt.clone(),
                        };
                        if validate_hop_v2(
                            hop_idx, &g_from, &g_to, &loss, &cand, &decl_refs, limits, 0,
                        )
                        .is_ok()
                        {
                            built_ev = Some(cand);
                            break;
                        }
                    }
                    // Try reversed orientation: g_from == inst_i && inst_r == g_to
                    if let (Some(rs), Some(is)) = (
                        find_real_prhl_steps(&g_from, &inst_i, None, limits),
                        find_real_prhl_steps(&inst_r, &g_to, None, limits),
                    ) {
                        let cand = HopEvidenceV2::ReductionV2 {
                            assumption_name: assumption_name.clone(),
                            reduction_ctx: reduction_ctx.clone(),
                            oracle_name: oracle_name.clone(),
                            real_steps: rs,
                            ideal_steps: is,
                            advantage_factor: advantage_factor.clone(),
                            reduction_loss_term: loss.clone(),
                            custom_assumption_games: custom_opt,
                        };
                        if validate_hop_v2(
                            hop_idx, &g_from, &g_to, &loss, &cand, &decl_refs, limits, 0,
                        )
                        .is_ok()
                        {
                            built_ev = Some(cand);
                            break;
                        }
                    }
                }

                let Some(ev) = built_ev else {
                    return Err(format!(
                        "theorem '{}' hop #{hop_idx} ({} ~> {}): verified reduction '{red_name}' lacks replayable V2 pRHL endpoint steps over real AST GameIrs (refusing to fabricate games or bounds per PRF-17)",
                        thm.theorem_name, h.from_game, h.to_game
                    ));
                };
                declared_assumptions.insert(assumption_name);
                ev
            } else {
                // Spec 14 PRF-17: Refuse to fabricate HybridLiftV2, BadEventV2, HCoeffV2, IndiffV2,
                // AgmV2, QromO2hV2, TreeForkingV2, or StatisticalV2 from hop labels!
                return Err(format!(
                    "theorem '{}' hop #{hop_idx} ({} ~> {}): tactic '{}' lacks concrete non-fabricated V2 GameIr evidence (PRF-17)",
                    thm.theorem_name, h.from_game, h.to_game, h.strategy
                ));
            };

            games.insert(h.from_game.clone(), g_from);
            games.insert(h.to_game.clone(), g_to);
            hops.push(HopProofV2 {
                from_game: h.from_game.clone(),
                to_game: h.to_game.clone(),
                loss,
                evidence,
            });
        }

        let claim_endpoints: Option<(String, String)> = item
            .and_then(|t| t.claim.as_deref())
            .and_then(|claim_txt| {
                for op in ["===", "~=_c", "~=_s", "~="] {
                    if let Some((l, r)) = claim_txt.split_once(op) {
                        let lhs = l.trim().split('(').next().unwrap_or("").trim();
                        let rhs = r.trim().split('(').next().unwrap_or("").trim();
                        if !lhs.is_empty() && !rhs.is_empty() {
                            return Some((lhs.to_string(), rhs.to_string()));
                        }
                    }
                }
                None
            });
        let (claim_start, claim_end) = match claim_endpoints {
            Some((lhs, rhs)) => (lhs, rhs),
            None => match (hops.first(), hops.last()) {
                (Some(first), Some(last)) => (first.from_game.clone(), last.to_game.clone()),
                _ => {
                    return Err(format!(
                        "theorem '{}' produced no hops for V2 certificate",
                        thm.theorem_name
                    ));
                }
            },
        };
        let theorem_name = if multi_case {
            format!("{}__{}", thm.theorem_name, sanitize_ident(&case_name))
        } else {
            thm.theorem_name.clone()
        };

        let mut cert = ProofCertificateV2 {
            schema_version: 2,
            rigor_level,
            protocol_name: protocol_name.to_string(),
            theorem_name,
            typed_ir_blake3: typed_ir_blake3.clone(),
            proof_pure_digest: String::new(),
            claim_start,
            claim_end,
            games,
            declared_assumptions: declared_assumptions.into_iter().collect(),
            claimed_bound: claimed_bound.clone(),
            hops,
            axioms: allowed_axioms_vec(),
            lrat_proofs: Vec::new(),
        };
        cert.seal_pure_digest();

        // Fail-closed self-check: NEVER return a V2 certificate that violates claimed_bound or V2 checks!
        let check = check_certificate_v2(&cert, limits);
        if !check.accepted {
            return Err(format!(
                "theorem '{}' V2 certificate failed check_certificate_v2: {:?}",
                thm.theorem_name, check.reject_reason
            ));
        }

        certs.push(cert);
    }

    Ok(certs)
}

/// Fallible Phase 10 `ProofCertificateV2` emitter (Spec 14 PRF-13 & PRF-17):
/// derives `GameIr` strictly from resolved `.oven` AST games (with `with:` patches applied),
/// NEVER substitutes `default_canonical_game`, NEVER fabricates evidence from hop labels,
/// and NEVER inflates `hop_loss` or `claimed_bound`. Returns `Err(...)` whenever real evidence
/// is missing.
pub fn try_emit_certcheck_v2(
    ir: &TypedIr,
    report: &ProverReport,
    _strict_l3: bool,
) -> Result<Vec<ProofCertificateV2>, String> {
    let mut ast_games = BTreeMap::new();
    collect_ast_games(&ir.ast.items, &mut ast_games);
    let (ast_reductions, ast_assumptions) = collect_ast_reductions_and_assumptions(&ir.ast.items);

    let mut certs = Vec::new();
    let rigor_level = convert_level(ir.level);
    let limits = CheckLimits::default();
    let protocol_name = ir
        .proto_items
        .first()
        .map(|p| p.name.clone())
        .unwrap_or_else(|| {
            derive_module_name(ir, report)
                .rsplit('.')
                .next()
                .unwrap_or("ProofOvenModule")
                .to_string()
        });

    for thm in &report.theorems {
        certs.extend(try_emit_theorem_v2(
            ir,
            thm,
            &ast_games,
            &ast_reductions,
            &ast_assumptions,
            &protocol_name,
            rigor_level,
            &limits,
        )?);
    }

    Ok(certs)
}

/// Lower verified ProofOven `(TypedIr, ProverReport)` theorems into canonical Phase 10
/// `ProofCertificateV2` certificates, returning BOTH the emitted certificates and
/// `(theorem_name, error)` for every theorem whose V2 certificate could not be synthesized
/// (W1-P2-28: callers must NEVER silently swallow uncertified theorems in multi-theorem files).
pub fn emit_certcheck_v2_with_errors(
    ir: &TypedIr,
    report: &ProverReport,
    _strict_l3: bool,
) -> (Vec<ProofCertificateV2>, Vec<(String, String)>) {
    let mut ast_games = BTreeMap::new();
    collect_ast_games(&ir.ast.items, &mut ast_games);
    let (ast_reductions, ast_assumptions) = collect_ast_reductions_and_assumptions(&ir.ast.items);

    let mut certs = Vec::new();
    let mut errors = Vec::new();
    let rigor_level = convert_level(ir.level);
    let limits = CheckLimits::default();
    let protocol_name = ir
        .proto_items
        .first()
        .map(|p| p.name.clone())
        .unwrap_or_else(|| {
            derive_module_name(ir, report)
                .rsplit('.')
                .next()
                .unwrap_or("ProofOvenModule")
                .to_string()
        });

    for thm in &report.theorems {
        match try_emit_theorem_v2(
            ir,
            thm,
            &ast_games,
            &ast_reductions,
            &ast_assumptions,
            &protocol_name,
            rigor_level,
            &limits,
        ) {
            Ok(thm_certs) => certs.extend(thm_certs),
            Err(err) => errors.push((thm.theorem_name.clone(), err)),
        }
    }

    (certs, errors)
}

/// Lower verified ProofOven `(TypedIr, ProverReport)` theorems into canonical Phase 10
/// `ProofCertificateV2` certificates when real non-fabricated V2 evidence exists (PRF-17).
/// Theorems with missing AST games, open admits, or unchecked tactics are omitted rather than
/// fabricated. Use [`try_emit_certcheck_v2`] or [`emit_certcheck_v2_with_errors`] to inspect
/// the exact error reason.
pub fn emit_certcheck_v2(
    ir: &TypedIr,
    report: &ProverReport,
    strict_l3: bool,
) -> Vec<ProofCertificateV2> {
    emit_certcheck_v2_with_errors(ir, report, strict_l3).0
}

// ============================================================================
// 4. Lean 4 V2 Term Serializers (1-to-1 with `GameIr.lean` & `HopProofV2.lean`)
// ============================================================================

fn lean_string_list(items: &[String]) -> String {
    if items.is_empty() {
        "[]".to_string()
    } else {
        let inner = items
            .iter()
            .map(|s| lean_string(s))
            .collect::<Vec<_>>()
            .join(", ");
        format!("[{inner}]")
    }
}

fn lean_rigor_level(level: RigorLevel) -> &'static str {
    match level {
        RigorLevel::L0 => ".L0",
        RigorLevel::L1 => ".L1",
        RigorLevel::L2 => ".L2",
        RigorLevel::L3 => ".L3",
    }
}

fn lean_non_neg_rat(r: &NonNegRat) -> String {
    if r.is_zero() {
        "NonNegRat.zero".to_string()
    } else {
        let num_s = r.num().to_string();
        let den_s = r.den().to_string();
        if den_s == "1" {
            format!("(NonNegRat.ofNat {num_s})")
        } else {
            format!("(NonNegRat.mkPos {num_s} {den_s})")
        }
    }
}

fn lean_rat_bound(b: &RatBound) -> String {
    if b.const_part.is_zero() && b.terms.is_empty() {
        return "RatBound.zero".to_string();
    }
    let terms_str = if b.terms.is_empty() {
        "[]".to_string()
    } else {
        let inner = b
            .terms
            .iter()
            .map(|(k, v)| format!("({}, {})", lean_string(k), lean_non_neg_rat(v)))
            .collect::<Vec<_>>()
            .join(", ");
        format!("[{inner}]")
    };
    format!(
        "{{ constPart := {}, symTerms := {} }}",
        lean_non_neg_rat(&b.const_part),
        terms_str
    )
}

fn lean_crypto_const(c: &CryptoConst) -> String {
    match c {
        CryptoConst::Zero => ".zero".to_string(),
        CryptoConst::One => ".one".to_string(),
        CryptoConst::Id => ".id".to_string(),
        CryptoConst::Bot => ".bot".to_string(),
        CryptoConst::AllOnes => ".allOnes".to_string(),
        CryptoConst::Nat(n) => format!("(.nat {n})"),
        CryptoConst::Sym(s) => format!("(.sym {})", lean_string(s)),
    }
}

fn lean_crypto_unop(op: CryptoUnOp) -> &'static str {
    match op {
        CryptoUnOp::Neg => ".neg",
        CryptoUnOp::BvNeg => ".bvNeg",
        CryptoUnOp::BvNot => ".bvNot",
        CryptoUnOp::GrpInv => ".grpInv",
        CryptoUnOp::Ntt => ".ntt",
        CryptoUnOp::Intt => ".intt",
        CryptoUnOp::RoHash => ".roHash",
        CryptoUnOp::SpongePad => ".spongePad",
        CryptoUnOp::MdChop => ".mdChop",
        CryptoUnOp::BlindHandle => ".blindHandle",
        CryptoUnOp::ProjFst => ".projFst",
        CryptoUnOp::ProjSnd => ".projSnd",
    }
}

fn lean_crypto_binop(op: CryptoBinOp) -> &'static str {
    match op {
        CryptoBinOp::Xor => ".xor",
        CryptoBinOp::BvAnd => ".bvAnd",
        CryptoBinOp::BvOr => ".bvOr",
        CryptoBinOp::BvAdd => ".bvAdd",
        CryptoBinOp::BvSub => ".bvSub",
        CryptoBinOp::BvShl => ".bvShl",
        CryptoBinOp::BvShr => ".bvShr",
        CryptoBinOp::Rotl => ".rotl",
        CryptoBinOp::Rotr => ".rotr",
        CryptoBinOp::ModAdd => ".modAdd",
        CryptoBinOp::ModSub => ".modSub",
        CryptoBinOp::ModMul => ".modMul",
        CryptoBinOp::Gmul => ".gmul",
        CryptoBinOp::Gexp => ".gexp",
        CryptoBinOp::Pairing => ".pairing",
        CryptoBinOp::CtMul => ".ctMul",
        CryptoBinOp::Dec => ".dec",
        CryptoBinOp::TdpEval => ".tdpEval",
        CryptoBinOp::TdpInv => ".tdpInv",
        CryptoBinOp::PedersenCom => ".pedersenCom",
        CryptoBinOp::GlInnerProd => ".glInnerProd",
        CryptoBinOp::RoQuery => ".roQuery",
        CryptoBinOp::RoDomainSplit => ".roDomainSplit",
        CryptoBinOp::PkgSeq => ".pkgSeq",
        CryptoBinOp::PkgPar => ".pkgPar",
        CryptoBinOp::FrameSep => ".frameSep",
        CryptoBinOp::PresampleCommit => ".presampleCommit",
        CryptoBinOp::PresampleReprogram => ".presampleReprogram",
        CryptoBinOp::RejectUnroll => ".rejectUnroll",
        CryptoBinOp::HcoeffSplit => ".hcoeffSplit",
        CryptoBinOp::IndiffSim => ".indiffSim",
        CryptoBinOp::AgmLinRep => ".agmLinRep",
        CryptoBinOp::AgmPairCheck => ".agmPairCheck",
        CryptoBinOp::KzgOpen => ".kzgOpen",
    }
}

fn lean_crypto_expr(e: &CryptoExpr) -> String {
    match e {
        CryptoExpr::Var(s) => format!("(.var {})", lean_string(s)),
        CryptoExpr::Const(c) => format!("(.const {})", lean_crypto_const(c)),
        CryptoExpr::UnOp(op, inner) => {
            format!("(.unOp {} {})", lean_crypto_unop(*op), lean_crypto_expr(inner))
        }
        CryptoExpr::BinOp(op, l, r) => format!(
            "(.binOp {} {} {})",
            lean_crypto_binop(*op),
            lean_crypto_expr(l),
            lean_crypto_expr(r)
        ),
        CryptoExpr::LetBind(x, val, body) => format!(
            "(.letBind {} {} {})",
            lean_string(x),
            lean_crypto_expr(val),
            lean_crypto_expr(body)
        ),
        CryptoExpr::Sample(x, dist, body) => format!(
            "(.sample {} {} {})",
            lean_string(x),
            lean_string(dist),
            lean_crypto_expr(body)
        ),
        CryptoExpr::App(f, args) => {
            let inner = args
                .iter()
                .map(lean_crypto_expr)
                .collect::<Vec<_>>()
                .join(", ");
            format!("(.app {} [{inner}])", lean_string(f))
        }
    }
}

fn lean_rewrite_dir(dir: RewriteDir) -> &'static str {
    match dir {
        RewriteDir::Forward => ".forward",
        RewriteDir::Backward => ".backward",
    }
}

fn lean_o2h_variant(v: O2hVariant) -> &'static str {
    match v {
        O2hVariant::StandardO2h => ".standardO2h",
        O2hVariant::SemiClassicalO2h => ".semiClassicalO2h",
        O2hVariant::DoubleSidedO2h => ".doubleSidedO2h",
        O2hVariant::MeasureAndReprogram => ".measureAndReprogram",
    }
}

fn lean_domain(d: &Domain) -> String {
    match d {
        Domain::Bits { n } => format!("(Domain.bits {n})"),
        Domain::Fin { q } => format!("(Domain.fin {q})"),
        Domain::Group { name, order_bits } => {
            format!("(Domain.group {} {order_bits})", lean_string(name))
        }
        Domain::Named { name, card } => format!("(Domain.named {} {card})", lean_string(name)),
    }
}

fn lean_game_stmt(s: &GameStmt) -> String {
    match s {
        GameStmt::Assign { var, expr } => {
            format!("(.assign {} {})", lean_string(var), lean_crypto_expr(expr))
        }
        GameStmt::Sample { var, domain } => {
            format!("(.sample {} {})", lean_string(var), lean_domain(domain))
        }
        GameStmt::If {
            cond,
            then_stmts,
            else_stmts,
        } => format!(
            "(.ite {} {} {})",
            lean_crypto_expr(cond),
            lean_game_stmts(then_stmts),
            lean_game_stmts(else_stmts)
        ),
        GameStmt::Loop {
            bound_expr,
            bound_val,
            idx_var,
            body,
        } => format!(
            "(.loop {} {bound_val} {} {})",
            lean_string(bound_expr),
            lean_string(idx_var),
            lean_game_stmts(body)
        ),
        GameStmt::OracleCall {
            dst,
            oracle_name,
            args,
        } => {
            let args_lit = args
                .iter()
                .map(lean_crypto_expr)
                .collect::<Vec<_>>()
                .join(", ");
            format!(
                "(.oracleCall {} {} [{args_lit}])",
                lean_string(dst),
                lean_string(oracle_name)
            )
        }
        GameStmt::AdvCall {
            dst,
            adv_id,
            args,
            read_state,
            write_state,
        } => {
            let args_lit = args
                .iter()
                .map(lean_crypto_expr)
                .collect::<Vec<_>>()
                .join(", ");
            format!(
                "(.advCall {} {} [{args_lit}] {} {})",
                lean_string(dst),
                lean_string(adv_id),
                lean_string_list(read_state),
                lean_string_list(write_state)
            )
        }
        GameStmt::SetFlag { bad_flag } => format!("(.setFlag {})", lean_string(bad_flag)),
        GameStmt::Return { expr } => format!("(.ret {})", lean_crypto_expr(expr)),
    }
}

fn lean_game_stmts(stmts: &[GameStmt]) -> String {
    if stmts.is_empty() {
        "[]".to_string()
    } else {
        let inner = stmts
            .iter()
            .map(lean_game_stmt)
            .collect::<Vec<_>>()
            .join(", ");
        format!("[{inner}]")
    }
}

fn lean_game_ir(g: &GameIr) -> String {
    format!(
        "{{ name := {}, params := {}, privateState := {}, stmts := {} }}",
        lean_string(&g.name),
        lean_string_list(&g.params),
        lean_string_list(&g.private_state),
        lean_game_stmts(&g.stmts)
    )
}

fn lean_cnf_clause(c: &CnfClause) -> String {
    if c.is_empty() {
        "[]".to_string()
    } else {
        let inner = c
            .iter()
            .map(|l| format!("({l} : Int)"))
            .collect::<Vec<_>>()
            .join(", ");
        format!("[{inner}]")
    }
}

fn lean_cnf_formula(cnf: &CnfFormula) -> String {
    if cnf.is_empty() {
        "[]".to_string()
    } else {
        let inner = cnf
            .iter()
            .map(lean_cnf_clause)
            .collect::<Vec<_>>()
            .join(", ");
        format!("[{inner}]")
    }
}

fn lean_nat_list(ids: &[u64]) -> String {
    if ids.is_empty() {
        "[]".to_string()
    } else {
        let inner = ids.iter().map(u64::to_string).collect::<Vec<_>>().join(", ");
        format!("[{inner}]")
    }
}

fn lean_lrat_steps(steps: &[LratStep]) -> String {
    if steps.is_empty() {
        "[]".to_string()
    } else {
        let inner = steps
            .iter()
            .map(|s| match s {
                LratStep::Add { cid, lits, hints } => format!(
                    ".add {cid} {} {}",
                    lean_cnf_clause(lits),
                    lean_nat_list(hints)
                ),
                LratStep::Del { cid, ids } => format!(".del {cid} {}", lean_nat_list(ids)),
            })
            .collect::<Vec<_>>()
            .join(", ");
        format!("[{inner}]")
    }
}

fn lean_crypto_expr_steps(
    lhs: &CryptoExpr,
    rhs: &CryptoExpr,
    steps: &[CryptoExprStep],
) -> (String, String) {
    if steps.is_empty() {
        return ("[]".to_string(), "true".to_string());
    }
    let mut cur = lhs.clone();
    let mut step_lits = Vec::with_capacity(steps.len());

    for (idx, step) in steps.iter().enumerate() {
        let indices = step.path.to_indices().unwrap_or_else(|| vec![999_999]);
        let path_lit = format!(
            "[{}]",
            indices
                .iter()
                .map(usize::to_string)
                .collect::<Vec<_>>()
                .join(", ")
        );
        let computed_next = lookup_rule_ref(&step.rule_id)
            .and_then(|rule| apply_rule_at(rule, step.dir, &step.path, &cur));
        let (after_expr, advance) = match computed_next {
            Some(next) => (next.clone(), Some(next)),
            None => {
                let fallback = if idx + 1 == steps.len() {
                    rhs.clone()
                } else {
                    cur.clone()
                };
                (fallback, None)
            }
        };
        step_lits.push(format!(
            "{{ ruleId := {}, dir := {}, path := {path_lit}, before := {}, after := {} }}",
            lean_string(&step.rule_id),
            lean_rewrite_dir(step.dir),
            lean_crypto_expr(&cur),
            lean_crypto_expr(&after_expr)
        ));
        if let Some(next) = advance {
            cur = next;
        }
    }

    let steps_lit = format!("[{}]", step_lits.join(", "));
    let fresh_check = format!("({steps_lit}).all checkStepBinderFresh");
    (steps_lit, fresh_check)
}

fn subst_single_expr(expr: &CryptoExpr, x: &str, rep: &CryptoExpr) -> CryptoExpr {
    let mut map = BTreeMap::new();
    map.insert(x.to_string(), rep.clone());
    subst_expr(&map, expr)
}

/// Serialize a `Vec<PrhlStep>` into Lean `List GameIr.PrhlStep`, advancing `cur_game` via
/// `apply_prhl_step` so every `ExprRewriteAt` and `BijectiveSample` carries exact `before`/`after`
/// expressions for Lean's `CryptoExpr.CryptoExprStep`!
fn lean_prhl_steps(
    start_game: Option<&GameIr>,
    steps: &[PrhlStep],
    extra_checks: &mut Vec<String>,
) -> String {
    if steps.is_empty() {
        return "[]".to_string();
    }
    let limits = CheckLimits::default();
    let mut cur: Option<GameIr> = start_game.cloned();
    let mut lits = Vec::with_capacity(steps.len());

    for step in steps {
        let lit = match step {
            PrhlStep::AlphaRename { old_var, new_var } => {
                format!(
                    "(.alphaRename {} {})",
                    lean_string(old_var),
                    lean_string(new_var)
                )
            }
            PrhlStep::DeadAssignElim { stmt_idx } => format!("(.deadAssignElim {stmt_idx})"),
            PrhlStep::SwapIndependent { stmt_idx } => format!("(.swapIndependent {stmt_idx})"),
            PrhlStep::BijectiveSample {
                stmt_idx,
                var,
                param_var,
                fwd_expr,
                inv_expr,
                fwd_inv_steps,
                inv_fwd_steps,
            } => {
                let comp1 = subst_single_expr(fwd_expr, param_var, inv_expr);
                let comp2 = subst_single_expr(inv_expr, param_var, fwd_expr);
                let target = CryptoExpr::Var(param_var.clone());
                let (fi_lit, fi_fresh) = lean_crypto_expr_steps(&comp1, &target, fwd_inv_steps);
                let (if_lit, if_fresh) = lean_crypto_expr_steps(&comp2, &target, inv_fwd_steps);
                if fi_fresh != "true" {
                    extra_checks.push(fi_fresh);
                }
                if if_fresh != "true" {
                    extra_checks.push(if_fresh);
                }
                format!(
                    "(.bijectiveSample {stmt_idx} {} {} {} {} {fi_lit} {if_lit})",
                    lean_string(var),
                    lean_string(param_var),
                    lean_crypto_expr(fwd_expr),
                    lean_crypto_expr(inv_expr)
                )
            }
            PrhlStep::ExprRewriteAt {
                stmt_idx,
                expected_rhs,
                steps: ce_steps,
            } => {
                let lhs_expr = cur
                    .as_ref()
                    .and_then(|g| g.stmts.get(*stmt_idx))
                    .and_then(|st| match st {
                        GameStmt::Assign { expr, .. }
                        | GameStmt::Return { expr }
                        | GameStmt::If { cond: expr, .. } => Some(expr.clone()),
                        _ => None,
                    })
                    .unwrap_or(CryptoExpr::Const(CryptoConst::Bot));
                let (steps_lit, fresh) =
                    lean_crypto_expr_steps(&lhs_expr, expected_rhs, ce_steps);
                if fresh != "true" {
                    extra_checks.push(fresh);
                }
                format!(
                    "(.exprRewriteAt {stmt_idx} {} {steps_lit})",
                    lean_crypto_expr(expected_rhs)
                )
            }
            PrhlStep::InlineCall { stmt_idx, callee } => {
                format!("(.inlineCall {stmt_idx} {})", lean_game_ir(callee))
            }
            PrhlStep::LoopUnroll { stmt_idx } => format!("(.loopUnroll {stmt_idx})"),
            PrhlStep::BranchCollapse { stmt_idx } => format!("(.branchCollapse {stmt_idx})"),
        };
        lits.push(lit);
        cur = cur.and_then(|g| apply_prhl_step(&g, step, &limits).ok());
    }

    format!("[{}]", lits.join(", "))
}

fn lean_pr_bad_proof(p: &PrBadProof) -> String {
    match p {
        PrBadProof::UnionBound {
            queries,
            per_query_num,
            per_query_den,
        } => format!("(.unionBound {queries} {per_query_num} {per_query_den})"),
        PrBadProof::BirthdayCollision {
            queries,
            domain_bits,
        } => format!("(.birthdayCollision {queries} {domain_bits})"),
        PrBadProof::DomainGuess { domain_bits } => format!("(.domainGuess {domain_bits})"),
        PrBadProof::FailureEvent {
            count,
            failure_prob,
        } => format!("(.failureEvent {count} {})", lean_non_neg_rat(failure_prob)),
    }
}

fn lean_stat_rule_v2(
    rule: &StatRuleV2,
    g_from: Option<&GameIr>,
    extra_checks: &mut Vec<String>,
) -> String {
    match rule {
        StatRuleV2::UniformBijection { steps } => {
            let steps_lit = lean_prhl_steps(g_from, steps, extra_checks);
            format!("(.uniformBijection {steps_lit})")
        }
        StatRuleV2::BirthdayBound {
            queries,
            domain_bits,
        } => format!("(.birthdayBound {queries} {domain_bits})"),
        StatRuleV2::FailureUnionBound { count, per_step } => {
            format!("(.failureUnionBound {count} {})", lean_non_neg_rat(per_step))
        }
        StatRuleV2::LeftoverHash {
            min_entropy_bits,
            out_bits,
        } => format!("(.leftoverHash {min_entropy_bits} {out_bits})"),
        StatRuleV2::SchwartzZippel {
            degree,
            field_order,
        } => format!("(.schwartzZippel {degree} {field_order})"),
        StatRuleV2::StatisticalSmearing { shift, noise_bound } => {
            format!("(.statisticalSmearing {shift} {noise_bound})")
        }
        StatRuleV2::LagrangeInterpolation {
            threshold,
            share_count,
        } => format!("(.lagrangeInterpolation {threshold} {share_count})"),
    }
}

fn lean_hop_evidence_v2(
    ev: &HopEvidenceV2,
    g_from: Option<&GameIr>,
    _g_to: Option<&GameIr>,
    _hop_loss: &RatBound,
    extra_checks: &mut Vec<String>,
    live_witnesses: &mut Vec<(String, String)>,
) -> String {
    let limits = CheckLimits::default();
    match ev {
        HopEvidenceV2::ProgramEquiv { steps } => {
            let steps_lit = lean_prhl_steps(g_from, steps, extra_checks);
            format!("(.programEquiv {steps_lit})")
        }
        HopEvidenceV2::BadEventV2 {
            bad_flag,
            pr_bad_proof,
            pr_bad_bound,
        } => format!(
            "(.badEventV2 {} {} {})",
            lean_string(bad_flag),
            lean_pr_bad_proof(pr_bad_proof),
            lean_rat_bound(pr_bad_bound)
        ),
        HopEvidenceV2::ReductionV2 {
            assumption_name,
            reduction_ctx,
            oracle_name,
            real_steps,
            ideal_steps,
            advantage_factor,
            reduction_loss_term,
            custom_assumption_games,
        } => {
            // AUD-CERT-36 / R3-BRG-06 / R4-PRV-02: Mirror fail-closed ReductionV2 checks in Lean parity.
            if custom_assumption_games.is_some()
                || reduction_loss_term.terms.is_empty()
                || reduction_loss_term.terms.values().any(|v| v.is_zero())
            {
                extra_checks.push("false".to_string());
            }
            let assump_pair = if custom_assumption_games.is_some() {
                None
            } else {
                canonical_assumption_games(assumption_name)
            };
            let ideal_start = match assump_pair {
                Some((l_a, r_a)) => {
                    let inst_r = inline_all_oracle_calls(reduction_ctx, oracle_name, &l_a);
                    let inst_i = inline_all_oracle_calls(reduction_ctx, oracle_name, &r_a);
                    match (inst_r, inst_i) {
                        (Ok(ir_g), Ok(ii_g)) => {
                            let fwd_ok = g_from.is_some_and(|gf| {
                                replay_prhl_steps(gf, &ir_g, real_steps, &limits).is_ok()
                            });
                            if fwd_ok {
                                Some(ii_g)
                            } else {
                                Some(ir_g)
                            }
                        }
                        _ => {
                            extra_checks.push("false".to_string());
                            None
                        }
                    }
                }
                None => {
                    extra_checks.push("false".to_string());
                    None
                }
            };

            let real_steps_lit = lean_prhl_steps(g_from, real_steps, extra_checks);
            let ideal_steps_lit =
                lean_prhl_steps(ideal_start.as_ref(), ideal_steps, extra_checks);
            let custom_lit = match custom_assumption_games {
                Some((l, r)) => format!("(some ({}, {}))", lean_game_ir(l), lean_game_ir(r)),
                None => "none".to_string(),
            };
            format!(
                "(.reductionV2 {} {} {} {real_steps_lit} {ideal_steps_lit} {} {} {custom_lit})",
                lean_string(assumption_name),
                lean_game_ir(reduction_ctx),
                lean_string(oracle_name),
                lean_non_neg_rat(advantage_factor),
                lean_rat_bound(reduction_loss_term)
            )
        }
        HopEvidenceV2::StatisticalV2 {
            rule,
            distance_bound,
        } => format!(
            "(.statisticalV2 {} {})",
            lean_stat_rule_v2(rule, g_from, extra_checks),
            lean_rat_bound(distance_bound)
        ),
        HopEvidenceV2::HybridLiftV2 {
            index_var,
            hybrid_count,
            template,
            start_steps,
            end_steps,
            step_loss,
            step_evidence,
        } => {
            let h_n = GameIr {
                name: format!("{}_N", template.name),
                params: template.params.clone(),
                private_state: template.private_state.clone(),
                stmts: subst_var_in_stmts(
                    &template.stmts,
                    index_var,
                    &CryptoExpr::Const(CryptoConst::Nat(*hybrid_count)),
                ),
            };
            let start_lit = lean_prhl_steps(g_from, start_steps, extra_checks);
            let end_lit = lean_prhl_steps(Some(&h_n), end_steps, extra_checks);
            let step_ev_lit = lean_hop_evidence_v2(
                step_evidence,
                Some(template),
                None,
                step_loss,
                extra_checks,
                live_witnesses,
            );
            format!(
                "(.hybridLiftV2 {} {hybrid_count} {} {start_lit} {end_lit} {} {step_ev_lit})",
                lean_string(index_var),
                lean_game_ir(template),
                lean_rat_bound(step_loss)
            )
        }
        HopEvidenceV2::QromO2hV2 {
            variant,
            reprogram_var,
            query_count,
            guess_prob,
            extract_bound,
        } => {
            // S17-A-02 / PC-03: fail closed in Lean parity as well.
            extra_checks.push("false".to_string());
            format!(
                "(.qromO2hV2 {} {} {query_count} {} {})",
                lean_o2h_variant(*variant),
                lean_string(reprogram_var),
                lean_non_neg_rat(guess_prob),
                lean_rat_bound(extract_bound)
            )
        }
        HopEvidenceV2::HCoeffV2 {
            bad_flag,
            bad_prob_proof,
            bad_prob_bound,
            good_ratio_deficit,
        } => {
            extra_checks.push("false".to_string());
            format!(
                "(.hCoeffV2 {} {} {} {})",
                lean_string(bad_flag),
                lean_pr_bad_proof(bad_prob_proof),
                lean_rat_bound(bad_prob_bound),
                lean_rat_bound(good_ratio_deficit)
            )
        }
        HopEvidenceV2::IndiffV2 {
            construction,
            ideal_primitive,
            simulator_game,
            private_vars,
            query_budget,
            capacity_bits,
            dist_bound,
        } => {
            extra_checks.push("false".to_string());
            format!(
                "(.indiffV2 {} {} {} {} {query_budget} {capacity_bits} {})",
                lean_string(construction),
                lean_string(ideal_primitive),
                lean_game_ir(simulator_game),
                lean_string_list(private_vars),
                lean_rat_bound(dist_bound)
            )
        }
        HopEvidenceV2::AgmV2 {
            group_name,
            assumption_name,
            poly_degree,
            field_bits,
            linear_rep_vars,
            extract_bound,
            quantum_threat,
        } => {
            extra_checks.push("false".to_string());
            format!(
                "(.agmV2 {} {} {poly_degree} {field_bits} {} {} {quantum_threat})",
                lean_string(group_name),
                lean_string(assumption_name),
                lean_string_list(linear_rep_vars),
                lean_rat_bound(extract_bound)
            )
        }
        HopEvidenceV2::TreeForkingV2 {
            arities,
            query_count,
            challenge_bits,
            extract_bound,
        } => {
            extra_checks.push("false".to_string());
            format!(
                "(.treeForkingV2 {} {query_count} {challenge_bits} {})",
                lean_nat_list(arities),
                lean_rat_bound(extract_bound)
            )
        }
        HopEvidenceV2::LratUnsatV2 { cnf, steps } => {
            extra_checks.push("false".to_string());
            format!(
                "(.lratUnsatV2 {} {})",
                lean_cnf_formula(cnf),
                lean_lrat_steps(steps)
            )
        }
        HopEvidenceV2::LeanWitnessV2 {
            theorem_name,
            live_verified,
        } => {
            // PC-05 / R2-LEAN-05: fail closed unconditionally for unverified LeanWitnessV2.
            extra_checks.push("false".to_string());
            let _ = live_witnesses;
            format!("(.leanWitnessV2 {} {live_verified})", lean_string(theorem_name))
        }
    }
}

fn serialize_cert_v2_struct(
    cert: &ProofCertificateV2,
    extra_checks: &mut Vec<String>,
    live_witnesses: &mut Vec<(String, String)>,
) -> String {
    // R3-BRG-06: Enforce Unicode blank-string parity (including NBSP `\u{00A0}`) in Lean checks.
    let limits = CheckLimits::default();
    if cert.protocol_name.trim().is_empty()
        || cert.theorem_name.trim().is_empty()
        || cert.claim_start.trim().is_empty()
        || cert.claim_end.trim().is_empty()
    {
        extra_checks.push("false".to_string());
    }
    for game in cert.games.values() {
        if proofoven_certcheck::game_ir::validate_game_limits(game, &limits).is_err() {
            extra_checks.push("false".to_string());
        }
    }
    let games_lits: Vec<String> = cert
        .games
        .iter()
        .map(|(k, g)| format!("({}, {})", lean_string(k), lean_game_ir(g)))
        .collect();
    let games_block = if games_lits.is_empty() {
        "[]".to_string()
    } else {
        format!("[\n    {}\n  ]", games_lits.join(",\n    "))
    };

    let hop_lits: Vec<String> = cert
        .hops
        .iter()
        .map(|hop| {
            let g_from = cert.games.get(&hop.from_game);
            let g_to = cert.games.get(&hop.to_game);
            let ev_lit = lean_hop_evidence_v2(
                &hop.evidence,
                g_from,
                g_to,
                &hop.loss,
                extra_checks,
                live_witnesses,
            );
            format!(
                "{{ fromGame := {}, toGame := {}, loss := {}, evidence := {ev_lit} }}",
                lean_string(&hop.from_game),
                lean_string(&hop.to_game),
                lean_rat_bound(&hop.loss)
            )
        })
        .collect();
    let hops_block = if hop_lits.is_empty() {
        "[]".to_string()
    } else {
        format!("[\n    {}\n  ]", hop_lits.join(",\n    "))
    };

    let lrat_lits: Vec<String> = cert
        .lrat_proofs
        .iter()
        .map(|p| format!("({}, {})", lean_cnf_formula(&p.cnf), lean_lrat_steps(&p.steps)))
        .collect();
    let lrat_block = if lrat_lits.is_empty() {
        "[]".to_string()
    } else {
        format!("[{}]", lrat_lits.join(", "))
    };

    format!(
        "{{\n\
           schemaVersion       := {}\n\
           rigorLevel          := {}\n\
           protocolName        := {}\n\
           theoremName         := {}\n\
           claimStart          := {}\n\
           claimEnd            := {}\n\
           games               := {games_block}\n\
           declaredAssumptions := {}\n\
           claimedBound        := {}\n\
           hops                := {hops_block}\n\
           lratProofs          := {lrat_block}\n\
         }}",
        cert.schema_version,
        lean_rigor_level(cert.rigor_level),
        lean_string(&cert.protocol_name),
        lean_string(&cert.theorem_name),
        lean_string(&cert.claim_start),
        lean_string(&cert.claim_end),
        lean_string_list(&cert.declared_assumptions),
        lean_rat_bound(&cert.claimed_bound),
    )
}

const LEAN_V2_HELPERS: &str = r#"private def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

private def isValidBlake3Hex (s : String) : Bool :=
  s.data.length == 64 && s.data.all isLowerHexChar

private def isAllowedAxiom (ax : String) : Bool :=
  ax == "propext" || ax == "Classical.choice" || ax == "Quot.sound"

private def listNth? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listNth? xs n

private def getSubExpr : CryptoExpr.ExprPath → CryptoExpr → Option CryptoExpr
  | [], e => some e
  | 0 :: rest, .unOp _ e => getSubExpr rest e
  | 0 :: rest, .binOp _ l _ => getSubExpr rest l
  | 1 :: rest, .binOp _ _ r => getSubExpr rest r
  | 0 :: rest, .letBind _ r _ => getSubExpr rest r
  | 1 :: rest, .letBind _ _ b => getSubExpr rest b
  | 0 :: rest, .sample _ _ b => getSubExpr rest b
  | idx :: rest, .app _ args =>
      match listNth? args idx with
      | some a => getSubExpr rest a
      | none => none
  | _, _ => none

private def notFreeInSubst (σ : CryptoExpr.Subst) (binder metavar : String) : Bool :=
  match CryptoExpr.lookupSubst σ metavar with
  | none => true
  | some e => !CryptoExpr.hasFreeVar binder e

private def binderVarLiteral (σ : CryptoExpr.Subst) (binder : String) : Bool :=
  match CryptoExpr.lookupSubst σ binder with
  | none => true
  | some e => e == .var binder

private def checkBinderFresh (ruleId : String) (σ : CryptoExpr.Subst) : Bool :=
  match ruleId with
  | "rw_otp_mask_elim" | "rw_add_mask_elim" | "rw_xor_mask_left_elim"
  | "rw_add_mask_left_elim" | "rw_mul_mask_left_elim" =>
      binderVarLiteral σ "k" && notFreeInSubst σ "k" "m"
  | "rw_gexp_blind" =>
      binderVarLiteral σ "r" && notFreeInSubst σ "r" "g" && notFreeInSubst σ "r" "x"
  | "rw_dead_sample_elim" | "rw_dead_sample_elim_zq" =>
      notFreeInSubst σ "k" "body"
  | "rw_sample_unused_elim" =>
      notFreeInSubst σ "x" "body"
  | "rw_kem_implicit_reject_uniform" =>
      binderVarLiteral σ "s" && notFreeInSubst σ "s" "ct"
  | "rw_hcoeff_cbc_iv_xor" =>
      binderVarLiteral σ "iv" && notFreeInSubst σ "iv" "k" && notFreeInSubst σ "iv" "m"
  | "rw_game_dead_assign_elim" =>
      notFreeInSubst σ "x" "b"
  | "rw_game_alpha_rename" =>
      notFreeInSubst σ "x" "b" && notFreeInSubst σ "y" "b"
  | _ => true

private def checkStepBinderFresh (s : CryptoExpr.CryptoExprStep) : Bool :=
  match CryptoExpr.lookupRule s.ruleId, getSubExpr s.path s.before with
  | some rule, some sub =>
      let pat := match s.dir with
        | .forward => rule.lhs
        | .backward => rule.rhs
      match CryptoExpr.matchPat pat sub [] with
      | some σ => checkBinderFresh s.ruleId σ
      | none => false
  | _, _ => false

"#;

fn lean_ident_from_dotted_if_safe(dotted: &str) -> Option<String> {
    let trimmed = dotted.trim();
    if trimmed.is_empty() {
        return None;
    }
    let segs: Vec<&str> = trimmed.split('.').collect();
    for seg in &segs {
        if seg.is_empty() {
            return None;
        }
        let mut chars = seg.chars();
        let first = chars.next()?;
        if !(first.is_ascii_alphabetic() || first == '_') {
            return None;
        }
        if !chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'') {
            return None;
        }
    }
    Some(format!("_root_.{}", segs.join(".")))
}

fn lean_name_expr_from_dotted(dotted: &str) -> String {
    let segs: Vec<&str> = dotted.split('.').filter(|s| !s.is_empty()).collect();
    if segs.is_empty() {
        return "Lean.Name.anonymous".to_string();
    }
    let mut acc = "Lean.Name.anonymous".to_string();
    for seg in segs {
        acc = format!("Lean.Name.str ({acc}) {}", lean_string(seg));
    }
    acc
}

/// Emit a complete, compiling Lean 4 `ProofCertificateV2` verification module directly
/// from a canonical `ProofCertificateV2`, proving:
/// 1. `cert_v2_sound : ProofCertificateV2.check certV2 = true ∧ certV2MetaValid = true := by decide`
///    (pure kernel reduction, ZERO `Lean.ofReduceBool` / `Lean.trustCompiler`!)
/// 2. `cert_v2_chain_sound` derived directly from `ProofOven.Metatheory.GameIrSoundness.checkHopChainV2_sound`
/// 3. Compile-time `#eval` axiom hygiene audit verifying ONLY `[propext, Classical.choice, Quot.sound]`
///    (plus live existence & axiom audit for any `LeanWitnessV2 { live_verified: true }` theorem!).
pub fn emit_lean_from_cert_v2(cert: &ProofCertificateV2) -> String {
    let mod_seg = sanitize_module_name(&format!("{}_{}", cert.protocol_name, cert.theorem_name));
    let module_ns = format!("ProofOven.Cert.V2.{mod_seg}");
    let expected_pure = cert.compute_pure_digest();

    let mut extra_checks = Vec::new();
    let mut live_witnesses = Vec::new();
    let cert_struct = serialize_cert_v2_struct(cert, &mut extra_checks, &mut live_witnesses);

    let extra_expr = if extra_checks.is_empty() {
        "true".to_string()
    } else {
        extra_checks.join(" && ")
    };

    let mut witness_type_checks = String::new();
    for (wthm, expected) in &live_witnesses {
        if let Some(ident) = lean_ident_from_dotted_if_safe(wthm) {
            witness_type_checks.push_str(&format!("example : {expected} := {ident}\n\n"));
        }
    }
    let witness_check_block = if live_witnesses.is_empty() {
        String::new()
    } else {
        let names_lit = live_witnesses
            .iter()
            .map(|(w, _)| lean_name_expr_from_dotted(w))
            .collect::<Vec<_>>()
            .join(", ");
        let mut blk = String::new();
        blk.push_str(&format!("  let witnessThms : List Name := [{names_lit}]\n"));
        blk.push_str("  for wthm in witnessThms do\n");
        blk.push_str("    if !env.contains wthm then\n");
        blk.push_str("      throwError \"E_LEAN_WITNESS_MISSING: unverified LeanWitnessV2 theorem {wthm}\"\n");
        blk.push_str("    let wAxioms := ((CollectAxioms.collect wthm).run env).run {} |>.2.axioms\n");
        blk.push_str("    for ax in wAxioms do\n");
        blk.push_str("      if !allowed.contains ax then\n");
        blk.push_str("        throwError \"E_LEAN_AXIOM_AUDIT_FAIL: forbidden axiom {ax} used by LeanWitnessV2 {wthm}\"\n");
        blk
    };

    let mut out = String::new();
    out.push_str("/-\n");
    out.push_str(&format!(
        "  Generated by proofoven-lean-bridge::emit_lean_from_cert_v2 ({module_ns})\n"
    ));
    out.push_str("  Phase 10 1-to-1 Live Lean 4 <-> proofoven-certcheck V2 Differential Oracle\n");
    out.push_str("-/\n\n");
    out.push_str("import Lean\n");
    out.push_str("import ProofOven.Kernel.HopProofV2\n");
    out.push_str("import ProofOven.Metatheory.GameIrSoundness\n\n");
    out.push_str("open ProofOven.Kernel\n");
    out.push_str("open ProofOven.Metatheory.GameIrSoundness\n\n");
    out.push_str(&format!("namespace {module_ns}\n\n"));
    out.push_str(LEAN_V2_HELPERS);

    out.push_str(&format!(
        "def certTypedIrBlake3 : String := {}\n\
         def certClaimedPureDigest : String := {}\n\
         def certExpectedPureDigest : String := {}\n\
         def certAxioms : List String := {}\n\n\
         def certV2 : ProofCertificateV2 := {cert_struct}\n\n\
         def certV2MetaValid : Bool :=\n\
           isValidBlake3Hex certTypedIrBlake3 &&\n\
           isValidBlake3Hex certClaimedPureDigest &&\n\
           (certClaimedPureDigest == certExpectedPureDigest) &&\n\
           certAxioms.all isAllowedAxiom &&\n\
           ({extra_expr})\n\n",
        lean_string(&cert.typed_ir_blake3),
        lean_string(&cert.proof_pure_digest),
        lean_string(&expected_pure),
        lean_string_list(&cert.axioms),
    ));

    out.push_str(
        "theorem cert_v2_sound :\n\
           ProofCertificateV2.check certV2 = true ∧\n\
           certV2MetaValid = true := by decide\n\n\
         theorem cert_v2_chain_sound\n\
             (E : CryptoExpr.CryptoCongruence) (hE : CryptoExpr.CanonicalTableValid E) :\n\
             sumHopLossesV2 certV2.hops ≤ certV2.claimedBound ∧\n\
             (lookupGame certV2.games certV2.claimStart).isSome = true ∧\n\
             (lookupGame certV2.games certV2.claimEnd).isSome = true ∧\n\
             checkGameContinuityV2 certV2.hops = true := by\n\
           have h := cert_v2_sound.1\n\
           unfold ProofCertificateV2.check at h\n\
           simp only [Bool.and_eq_true] at h\n\
           have hcs := checkHopChainV2_sound E hE certV2.games certV2.declaredAssumptions certV2.claimStart certV2.claimEnd certV2.hops certV2.claimedBound h.1.2\n\
           exact ⟨hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2.1⟩\n\n\
         #print axioms cert_v2_sound\n\
         #print axioms cert_v2_chain_sound\n\n",
    );

    out.push_str(&witness_type_checks);
    out.push_str("open Lean Elab Command in\n");
    out.push_str("#eval show CommandElabM Unit from do\n");
    out.push_str("  let env ← getEnv\n");
    out.push_str("  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]\n");
    out.push_str(&format!(
        "  let thms : List Name := [`{module_ns}.cert_v2_sound, `{module_ns}.cert_v2_chain_sound]\n"
    ));
    out.push_str("  for thm in thms do\n");
    out.push_str("    if !env.contains thm then\n");
    out.push_str("      throwError \"E_LEAN_AXIOM_AUDIT_FAIL: missing theorem {thm}\"\n");
    out.push_str("    let axioms := ((CollectAxioms.collect thm).run env).run {} |>.2.axioms\n");
    out.push_str("    for ax in axioms do\n");
    out.push_str("      if !allowed.contains ax then\n");
    out.push_str(
        "        throwError \"E_LEAN_AXIOM_AUDIT_FAIL: forbidden axiom {ax} used by {thm}\"\n",
    );
    out.push_str(&witness_check_block);
    out.push_str(&format!("\nend {module_ns}\n"));

    out
}

// ============================================================================
// 5. Dual Rust + Live Lean 4 V2 Differential Verifiers
// ============================================================================

/// Feed the EXACT same `ProofCertificateV2` to BOTH pure-Rust `check_certificate_v2`
/// AND live `lake env lean` (via `emit_lean_from_cert_v2`), flagging any disagreement
/// with `E_CERTCHECK_LEAN_DIVERGENCE`.
pub fn verify_cert_v2_differential(
    cert: &ProofCertificateV2,
    lean_root: &Path,
) -> Result<DifferentialCertReport, String> {
    let rust_start = Instant::now();
    let rust_res = check_certificate_v2(cert, &CheckLimits::default());
    let rust_elapsed_us = rust_start.elapsed().as_micros() as u64;

    let lean_source = emit_lean_from_cert_v2(cert);
    let mod_name = format!(
        "ProofOven.Cert.V2.{}",
        sanitize_module_name(&format!("{}_{}", cert.protocol_name, cert.theorem_name))
    );
    let lean_res = runner::verify_lean_source(&mod_name, &lean_source, lean_root)?;

    let rust_ok = rust_res.accepted;
    let lean_ok = lean_res.verified && lean_res.axiom_audit_clean;
    let agreed = rust_ok == lean_ok;

    let mut rust_reasons = Vec::new();
    if let Some(reason) = rust_res.reject_reason {
        rust_reasons.push(reason.to_string());
    }
    if !agreed {
        rust_reasons.push(format!(
            "{E_CERTCHECK_LEAN_DIVERGENCE}: pure-Rust check_certificate_v2 returned rust_ok={rust_ok} while live Lean 4 returned lean_ok={lean_ok} for V2 cert {}",
            rust_res.cert_blake3
        ));
    }

    Ok(DifferentialCertReport {
        rust_ok,
        lean_ok,
        agreed,
        rust_elapsed_us,
        lean_elapsed_ms: lean_res.elapsed_ms,
        cert_blake3: rust_res.cert_blake3,
        rust_reasons,
        lean_stderr: lean_res.stderr,
    })
}

/// Emit `ProofCertificateV2` certificates from `(TypedIr, ProverReport)` and verify every
/// certificate differentially against BOTH pure-Rust `proofoven-certcheck` and live Lean 4.
/// Returns `Err(...)` whenever real non-fabricated V2 evidence cannot be emitted (PRF-17).
pub fn verify_with_certcheck_v2_and_lean(
    ir: &TypedIr,
    report: &ProverReport,
    strict_l3: bool,
    lean_root: &Path,
) -> Result<Vec<DifferentialCertReport>, String> {
    let certs = try_emit_certcheck_v2(ir, report, strict_l3)?;
    let mut reports = Vec::with_capacity(certs.len());
    for cert in &certs {
        reports.push(verify_cert_v2_differential(cert, lean_root)?);
    }
    Ok(reports)
}

/// High-throughput batch differential verifier: evaluates `ProofCertificateV2.check`
/// (plus full metadata/digest/axiom/binder-freshness parity checks) on N certificates in a
/// SINGLE live `lake env lean --stdin` invocation, returning `(label, rust_ok, lean_ok)`
/// for every certificate!
pub fn verify_cert_v2_batch_differential(
    certs: &[(&str, ProofCertificateV2)],
    lean_root: &Path,
) -> Result<Vec<(String, bool, bool)>, String> {
    if certs.is_empty() {
        return Ok(Vec::new());
    }

    let limits = CheckLimits::default();
    let mut rust_outcomes = Vec::with_capacity(certs.len());

    let mut lean_src = String::new();
    lean_src.push_str("import ProofOven.Kernel.HopProofV2\n\n");
    lean_src.push_str("open ProofOven.Kernel\n\n");
    lean_src.push_str("namespace ProofOven.Cert.V2.BatchDiff\n\n");
    lean_src.push_str(LEAN_V2_HELPERS);

    for (idx, (_, cert)) in certs.iter().enumerate() {
        let rust_ok = check_certificate_v2(cert, &limits).accepted;
        rust_outcomes.push(rust_ok);

        let mut extra_checks = Vec::new();
        let mut live_witnesses = Vec::new();
        let cert_struct = serialize_cert_v2_struct(cert, &mut extra_checks, &mut live_witnesses);
        if !live_witnesses.is_empty() {
            // PC-05: the batch differential path checks only the boolean certificate
            // kernel and does not elaborate witness theorem statements, so fail closed
            // for LeanWitnessV2 certs here; use `verify_cert_v2_differential` for the
            // statement-bound live Lean witness check.
            extra_checks.push("false".to_string());
        }
        let expected_pure = cert.compute_pure_digest();
        let extra_expr = if extra_checks.is_empty() {
            "true".to_string()
        } else {
            extra_checks.join(" && ")
        };

        lean_src.push_str(&format!(
            "def cert_{idx} : ProofCertificateV2 := {cert_struct}\n\
             def ok_{idx} : Bool :=\n\
               ProofCertificateV2.check cert_{idx} &&\n\
               isValidBlake3Hex {} &&\n\
               isValidBlake3Hex {} &&\n\
               ({} == {}) &&\n\
               ({}).all isAllowedAxiom &&\n\
               ({extra_expr})\n\n",
            lean_string(&cert.typed_ir_blake3),
            lean_string(&cert.proof_pure_digest),
            lean_string(&cert.proof_pure_digest),
            lean_string(&expected_pure),
            lean_string_list(&cert.axioms),
        ));
    }

    lean_src.push_str("def runBatch : IO Unit := do\n");
    for idx in 0..certs.len() {
        lean_src.push_str(&format!(
            "  IO.println s!\"BATCH_RESULT:{idx}:{{ok_{idx}}}\"\n"
        ));
    }
    lean_src.push_str("\n#eval runBatch\n\n");
    lean_src.push_str("end ProofOven.Cert.V2.BatchDiff\n");

    let (exit_ok, stdout, stderr, _elapsed_ms) =
        runner::run_lake_env_lean_stdin(lean_root, &lean_src)?;
    if !exit_ok {
        return Err(format!(
            "batch Lean V2 differential module failed to elaborate:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
        ));
    }

    let mut lean_map: BTreeMap<usize, bool> = BTreeMap::new();
    for line in stdout.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("BATCH_RESULT:") {
            if let Some((idx_s, val_s)) = rest.split_once(':') {
                if let Ok(idx) = idx_s.parse::<usize>() {
                    match val_s.trim() {
                        "true" => {
                            lean_map.insert(idx, true);
                        }
                        "false" => {
                            lean_map.insert(idx, false);
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    let mut results = Vec::with_capacity(certs.len());
    for (idx, (label, _)) in certs.iter().enumerate() {
        let Some(&lean_ok) = lean_map.get(&idx) else {
            return Err(format!(
                "missing BATCH_RESULT for index {idx} (`{label}`) in Lean output:\n{stdout}"
            ));
        };
        results.push(((*label).to_string(), rust_outcomes[idx], lean_ok));
    }

    Ok(results)
}
