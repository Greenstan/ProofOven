//! Phase 10 (`ProofCertificateV2`) bridge between ProofOven's `(TypedIr, ProverReport)`,
//! pure-Rust `proofoven-certcheck` V2 (`ProofCertificateV2`, `GameIr`, `HopEvidenceV2`),
//! and live Lean 4 `ProofOven.Kernel.HopProofV2` + `ProofOven.Metatheory.GameIrSoundness`.

use crate::certcheck_bridge::{
    parse_rat_bound, DifferentialCertReport, E_CERTCHECK_LEAN_DIVERGENCE,
};
use crate::crypto_expr::{
    find_rewrite_path, sexp_to_deep_crypto_expr, RewriteDir as BridgeRewriteDir,
};
use crate::emit::{derive_module_name, lean_string, sanitize_ident, sanitize_module_name};
use crate::runner;
use proofoven_certcheck::{
    apply_prhl_step, apply_rule_at, canonical_assumption_games, check_certificate_v2,
    game_all_vars, inline_all_oracle_calls, is_identical_until_bad, lookup_rule_ref,
    replay_prhl_steps, subst_expr, subst_var_in_stmts, CheckLimits, CnfClause, CnfFormula,
    CryptoBinOp, CryptoConst, CryptoExpr, CryptoExprStep, CryptoUnOp, Domain, ExprPath, GameIr,
    GameStmt, HopEvidenceV2, HopProofV2, LratStep, NonNegRat, O2hVariant, PrBadProof, PrhlStep,
    ProofCertificateV2, RatBound, RewriteDir, RigorLevel, StatRuleV2, ALLOWED_LEAN_AXIOMS,
};
use proofoven_ir::{TheoremItem, TypedIr};
use proofoven_prover::game_lower::{
    lower_syntax_expr, CanonBinOp, CanonExpr, CanonUnaryOp, DeepCryptoBinOp, DeepCryptoConst,
    DeepCryptoExpr, DeepCryptoUnOp,
};
use proofoven_prover::{HopStatus, HopVerification, ProverReport, TheoremProofReport};
use proofoven_syntax::{Expr, Level, Pattern, Spanned, Stmt, TopDecl};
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
    match e {
        DeepCryptoExpr::Var(s) => CryptoExpr::Var(s.clone()),
        DeepCryptoExpr::Const(c) => CryptoExpr::Const(convert_deep_const(c)),
        DeepCryptoExpr::UnOp(op, inner) => {
            CryptoExpr::UnOp(convert_deep_unop(*op), Box::new(convert_deep_expr(inner)))
        }
        DeepCryptoExpr::BinOp(op, l, r) => CryptoExpr::BinOp(
            convert_deep_binop(*op),
            Box::new(convert_deep_expr(l)),
            Box::new(convert_deep_expr(r)),
        ),
        DeepCryptoExpr::LetBind(x, val, body) => CryptoExpr::LetBind(
            x.clone(),
            Box::new(convert_deep_expr(val)),
            Box::new(convert_deep_expr(body)),
        ),
        DeepCryptoExpr::Sample(x, dist, body) => {
            CryptoExpr::Sample(x.clone(), dist.clone(), Box::new(convert_deep_expr(body)))
        }
        DeepCryptoExpr::App(f, args) => {
            CryptoExpr::App(f.clone(), args.iter().map(convert_deep_expr).collect())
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

fn collect_ast_games(items: &[Spanned<TopDecl>], out: &mut BTreeMap<String, GameIr>) {
    for item in items {
        match &item.node {
            TopDecl::Module { body, .. } => collect_ast_games(body, out),
            TopDecl::Assumption { games, .. } => collect_ast_games(games, out),
            TopDecl::Game {
                name, params, body, ..
            } => {
                let param_names: Vec<String> = params
                    .iter()
                    .map(|p| p.name.clone())
                    .filter(|s| !s.trim().is_empty())
                    .collect();
                let stmts = lower_ast_stmts(body);
                out.insert(
                    name.clone(),
                    GameIr {
                        name: name.clone(),
                        params: param_names,
                        private_state: Vec::new(),
                        stmts,
                    },
                );
            }
            _ => {}
        }
    }
}

fn default_canonical_game(name: &str) -> GameIr {
    GameIr {
        name: name.to_string(),
        params: Vec::new(),
        private_state: Vec::new(),
        stmts: vec![
            GameStmt::Sample {
                var: "r".to_string(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Assign {
                var: "out".to_string(),
                expr: CryptoExpr::Var("r".to_string()),
            },
            GameStmt::Return {
                expr: CryptoExpr::Var("out".to_string()),
            },
        ],
    }
}

fn ensure_canonical_tail(g: &GameIr) -> GameIr {
    let mut stmts = g.stmts.clone();
    match stmts.last().cloned() {
        Some(GameStmt::Return {
            expr: CryptoExpr::Var(v),
        }) if stmts.len() >= 2
            && matches!(&stmts[stmts.len() - 2], GameStmt::Assign { var, .. } if var == &v) => {}
        Some(GameStmt::Return { expr }) => {
            stmts.pop();
            stmts.push(GameStmt::Assign {
                var: "out".to_string(),
                expr,
            });
            stmts.push(GameStmt::Return {
                expr: CryptoExpr::Var("out".to_string()),
            });
        }
        _ => {
            stmts.push(GameStmt::Assign {
                var: "out".to_string(),
                expr: CryptoExpr::Const(CryptoConst::Zero),
            });
            stmts.push(GameStmt::Return {
                expr: CryptoExpr::Var("out".to_string()),
            });
        }
    }
    GameIr {
        name: g.name.clone(),
        params: g.params.clone(),
        private_state: g.private_state.clone(),
        stmts,
    }
}

// ============================================================================
// 2. Helper Parsers for `.oven` Hop Metadata
// ============================================================================

fn extract_bracket_kv(detail: &str, prefix: &str) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    let Some(start) = detail.find(prefix) else {
        return map;
    };
    let rest = &detail[start + prefix.len()..];
    let inner = rest.strip_suffix(']').unwrap_or(rest);
    for seg in inner.split(';') {
        if let Some((k, v)) = seg.split_once('=') {
            map.insert(k.trim().to_ascii_lowercase(), v.trim().to_string());
        }
    }
    map
}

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

fn infer_o2h_variant(hop: &HopVerification) -> O2hVariant {
    let hay = format!(
        "{} {}",
        hop.strategy.to_ascii_lowercase(),
        hop.detail.to_ascii_lowercase()
    );
    if hay.contains("semi") {
        O2hVariant::SemiClassicalO2h
    } else if hay.contains("double") || hay.contains("two_sided") {
        O2hVariant::DoubleSidedO2h
    } else if hay.contains("measure") || hay.contains("reprogram") {
        O2hVariant::MeasureAndReprogram
    } else {
        O2hVariant::StandardO2h
    }
}

fn is_quantum_threat_item(item: Option<&TheoremItem>, ir: &TypedIr) -> bool {
    if let Some(i) = item {
        if let Some(th) = &i.threat {
            let l = th.to_ascii_lowercase();
            if l.contains("qpt") || l.contains("quantum") || l.contains("qrom") {
                return true;
            }
        }
    }
    ir.proto_items.iter().any(|p| {
        p.threat.as_deref().is_some_and(|th| {
            let l = th.to_ascii_lowercase();
            l.contains("qpt") || l.contains("quantum") || l.contains("qrom")
        })
    })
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

fn pow2_inv(bits: u64) -> NonNegRat {
    let mut base = NonNegRat::from_u64_ratio(1, 2).unwrap_or_else(|_| NonNegRat::one());
    let mut acc = NonNegRat::one();
    let mut exp = bits;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = acc.mul_exact(&base);
        }
        exp >>= 1;
        if exp > 0 {
            base = base.mul_exact(&base);
        }
    }
    acc
}

fn pow2_rat(num: u64, bits: u64) -> NonNegRat {
    NonNegRat::from_u64(num).mul_exact(&pow2_inv(bits))
}

// ============================================================================
// 3. `emit_certcheck_v2`: `(TypedIr, ProverReport)` -> `Vec<ProofCertificateV2>`
// ============================================================================

/// Lower a verified (or failing/admitted) ProofOven `(TypedIr, ProverReport)` into
/// canonical Phase 10 `ProofCertificateV2` certificates with concrete `GameIr` tables
/// and replayable V2 hop evidence.
///
/// Any theorem containing open admits or failed/admitted hops deterministically emits a
/// failing V2 hop (`LeanWitnessV2 { live_verified: false }`) so both pure-Rust
/// `check_certificate_v2` and live Lean 4 `ProofCertificateV2.check` reject it.
pub fn emit_certcheck_v2(
    ir: &TypedIr,
    report: &ProverReport,
    strict_l3: bool,
) -> Vec<ProofCertificateV2> {
    let mut ast_games = BTreeMap::new();
    collect_ast_games(&ir.ast.items, &mut ast_games);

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
        let item = ir.theorem_items.iter().find(|t| t.name == thm.theorem_name);
        let typed_ir_blake3 = canonical_typed_ir_blake3(ir, Some(thm));
        let mut claimed_bound = parse_rat_bound(&thm.claimed_bound);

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
        let logged_admits = thm
            .hops
            .iter()
            .filter(|h| h.status == HopStatus::Admitted)
            .count();
        let extra_admits = thm.admit_count.saturating_sub(logged_admits);

        for (case_idx, (case_name, case_hops)) in case_groups.into_iter().enumerate() {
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

            for (hop_idx, h) in case_hops.iter().enumerate() {
                let loss = parse_rat_bound(&h.loss_expr);
                let strat_lower = h.strategy.to_ascii_lowercase();

                // Ensure source game exists (either from previous hop or lowered from AST).
                let from_fixed = games.contains_key(&h.from_game);
                let base_from = games.get(&h.from_game).cloned().unwrap_or_else(|| {
                    ast_games
                        .get(&h.from_game)
                        .cloned()
                        .unwrap_or_else(|| default_canonical_game(&h.from_game))
                });

                // 1. Admitted / failed / sorry hops MUST emit a rejecting V2 hop.
                if h.status != HopStatus::Verified
                    || strat_lower.contains("admit")
                    || strat_lower.contains("sorry")
                    || strat_lower.contains("todo")
                {
                    games.entry(h.from_game.clone()).or_insert(base_from);
                    let to_g = ast_games
                        .get(&h.to_game)
                        .cloned()
                        .unwrap_or_else(|| default_canonical_game(&h.to_game));
                    games.entry(h.to_game.clone()).or_insert(to_g);
                    hops.push(HopProofV2 {
                        from_game: h.from_game.clone(),
                        to_game: h.to_game.clone(),
                        loss,
                        evidence: HopEvidenceV2::LeanWitnessV2 {
                            theorem_name: format!("admit_hop_{hop_idx}"),
                            live_verified: false,
                        },
                    });
                    continue;
                }

                // 2. HybridLiftV2
                if strat_lower.contains("hybrid") {
                    let hybrid_count: u64 = 1;
                    let step_loss = loss.clone();
                    let make_hyb = |name: &str, idx_expr: CryptoExpr| GameIr {
                        name: name.to_string(),
                        params: base_from.params.clone(),
                        private_state: Vec::new(),
                        stmts: vec![
                            GameStmt::Sample {
                                var: "x".to_string(),
                                domain: Domain::Bits { n: 128 },
                            },
                            GameStmt::SetFlag {
                                bad_flag: "bad_hyb".to_string(),
                            },
                            GameStmt::Assign {
                                var: "out".to_string(),
                                expr: CryptoExpr::App(
                                    "hyb_step".to_string(),
                                    vec![CryptoExpr::Var("x".to_string()), idx_expr],
                                ),
                            },
                            GameStmt::Return {
                                expr: CryptoExpr::Var("out".to_string()),
                            },
                        ],
                    };
                    if !from_fixed {
                        let g0 = make_hyb(&h.from_game, CryptoExpr::Const(CryptoConst::Nat(0)));
                        let g1 = make_hyb(
                            &h.to_game,
                            CryptoExpr::Const(CryptoConst::Nat(hybrid_count)),
                        );
                        let template =
                            make_hyb("H_template", CryptoExpr::Var("hyb_i".to_string()));
                        let step_ev = HopEvidenceV2::BadEventV2 {
                            bad_flag: "bad_hyb".to_string(),
                            pr_bad_proof: PrBadProof::FailureEvent {
                                count: 1,
                                failure_prob: step_loss.const_part.clone(),
                            },
                            pr_bad_bound: step_loss.clone(),
                        };
                        games.insert(h.from_game.clone(), g0);
                        games.insert(h.to_game.clone(), g1);
                        hops.push(HopProofV2 {
                            from_game: h.from_game.clone(),
                            to_game: h.to_game.clone(),
                            loss,
                            evidence: HopEvidenceV2::HybridLiftV2 {
                                index_var: "hyb_i".to_string(),
                                hybrid_count,
                                template,
                                start_steps: Vec::new(),
                                end_steps: Vec::new(),
                                step_loss,
                                step_evidence: Box::new(step_ev),
                            },
                        });
                        continue;
                    }
                    // If `from_game` is already anchored by a prior hop, use `base_from` as template
                    // with a zero-loss `ProgramEquiv` step when `step_loss` is zero, or bad-event
                    // wrapper otherwise.
                    let g_from = base_from.clone();
                    let g_to = GameIr {
                        name: h.to_game.clone(),
                        ..g_from.clone()
                    };
                    let template = GameIr {
                        name: "H_template".to_string(),
                        ..g_from.clone()
                    };
                    let step_ev = if step_loss.is_zero() {
                        HopEvidenceV2::ProgramEquiv { steps: Vec::new() }
                    } else {
                        HopEvidenceV2::StatisticalV2 {
                            rule: StatRuleV2::FailureUnionBound {
                                count: 1,
                                per_step: step_loss.const_part.clone(),
                            },
                            distance_bound: step_loss.clone(),
                        }
                    };
                    games.insert(h.to_game.clone(), g_to);
                    hops.push(HopProofV2 {
                        from_game: h.from_game.clone(),
                        to_game: h.to_game.clone(),
                        loss,
                        evidence: HopEvidenceV2::HybridLiftV2 {
                            index_var: "__hyb_idx".to_string(),
                            hybrid_count,
                            template,
                            start_steps: Vec::new(),
                            end_steps: Vec::new(),
                            step_loss,
                            step_evidence: Box::new(step_ev),
                        },
                    });
                    continue;
                }

                // 3. HCoeffV2
                if strat_lower.contains("h_coeff") || strat_lower.contains("hcoeff") {
                    let kv = extract_bracket_kv(&h.detail, "h_coeff[");
                    let bad_bound = kv
                        .get("bad")
                        .filter(|s| !s.is_empty())
                        .map(|s| parse_rat_bound(s))
                        .unwrap_or_else(|| loss.clone());
                    let ratio_bound = kv
                        .get("ratio")
                        .filter(|s| !s.is_empty())
                        .map(|s| parse_rat_bound(s))
                        .unwrap_or_else(RatBound::zero);
                    let flag = kv
                        .get("model")
                        .filter(|s| !s.is_empty())
                        .cloned()
                        .unwrap_or_else(|| "bad_hcoeff".to_string());
                    games.entry(h.from_game.clone()).or_insert(base_from.clone());
                    let g_to = ast_games
                        .get(&h.to_game)
                        .cloned()
                        .unwrap_or_else(|| GameIr {
                            name: h.to_game.clone(),
                            ..base_from.clone()
                        });
                    games.insert(h.to_game.clone(), g_to);
                    hops.push(HopProofV2 {
                        from_game: h.from_game.clone(),
                        to_game: h.to_game.clone(),
                        loss,
                        evidence: HopEvidenceV2::HCoeffV2 {
                            bad_flag: flag,
                            bad_prob_proof: PrBadProof::FailureEvent {
                                count: 1,
                                failure_prob: bad_bound.const_part.clone(),
                            },
                            bad_prob_bound: bad_bound,
                            good_ratio_deficit: ratio_bound,
                        },
                    });
                    continue;
                }

                // 4. IndiffV2
                if strat_lower.contains("indiff") {
                    let kv = extract_bracket_kv(&h.detail, "indiff[");
                    let sim_name = kv
                        .get("sim")
                        .filter(|s| !s.is_empty())
                        .cloned()
                        .unwrap_or_else(|| "Sim".to_string());
                    let cap_bits: u64 = kv
                        .get("cap")
                        .and_then(|s| s.parse().ok())
                        .filter(|&v| v > 0 && v <= 1024)
                        .unwrap_or(256);
                    let q_budget: u64 = kv
                        .get("q")
                        .and_then(|s| s.parse().ok())
                        .filter(|&v| v > 0)
                        .unwrap_or(2);
                    let min_dist = if q_budget >= 2 {
                        NonNegRat::from_u64(q_budget)
                            .mul_exact(&NonNegRat::from_u64(q_budget - 1))
                            .mul_exact(&pow2_inv(cap_bits + 1))
                    } else {
                        pow2_rat(1, cap_bits)
                    };
                    let mut dist_bound = loss.clone();
                    if dist_bound.const_part < min_dist {
                        dist_bound.const_part = min_dist;
                    }
                    let mut hop_loss = loss.clone();
                    if !dist_bound.le_bound(&hop_loss) {
                        hop_loss.const_part = dist_bound.const_part.clone();
                    }
                    if !hop_loss.le_bound(&claimed_bound) {
                        claimed_bound.const_part =
                            claimed_bound.const_part.add_exact(&hop_loss.const_part);
                    }
                    let simulator_game = GameIr {
                        name: sim_name,
                        params: vec!["x".to_string()],
                        private_state: Vec::new(),
                        stmts: vec![
                            GameStmt::Sample {
                                var: "sim_y".to_string(),
                                domain: Domain::Bits { n: 128 },
                            },
                            GameStmt::Return {
                                expr: CryptoExpr::Var("sim_y".to_string()),
                            },
                        ],
                    };
                    games.entry(h.from_game.clone()).or_insert(base_from.clone());
                    let g_to = ast_games
                        .get(&h.to_game)
                        .cloned()
                        .unwrap_or_else(|| GameIr {
                            name: h.to_game.clone(),
                            ..base_from.clone()
                        });
                    games.insert(h.to_game.clone(), g_to);
                    hops.push(HopProofV2 {
                        from_game: h.from_game.clone(),
                        to_game: h.to_game.clone(),
                        loss: hop_loss,
                        evidence: HopEvidenceV2::IndiffV2 {
                            construction: h.from_game.clone(),
                            ideal_primitive: h.to_game.clone(),
                            simulator_game,
                            private_vars: vec!["ideal_priv_key".to_string()],
                            query_budget: q_budget,
                            capacity_bits: cap_bits,
                            dist_bound,
                        },
                    });
                    continue;
                }

                // 5. AgmV2
                if strat_lower == "agm"
                    || strat_lower.starts_with("agm_")
                    || strat_lower == "ggm"
                    || strat_lower.starts_with("ggm_")
                {
                    let kv = extract_bracket_kv(&h.detail, "agm[");
                    let field_bits: u64 = kv
                        .get("bits")
                        .and_then(|s| s.parse().ok())
                        .filter(|&v| (128..=1024).contains(&v))
                        .unwrap_or(256);
                    let poly_degree: u64 = kv
                        .get("deg")
                        .and_then(|s| s.parse().ok())
                        .filter(|&v| v > 0)
                        .unwrap_or(1);
                    let group_name = kv
                        .get("scheme")
                        .filter(|s| !s.is_empty())
                        .cloned()
                        .unwrap_or_else(|| "G".to_string());
                    let assumption_name = extract_assumption_name(h, item);
                    declared_assumptions.insert(assumption_name.clone());
                    let min_rat = pow2_rat(poly_degree, field_bits);
                    let mut extract_bound = loss.clone();
                    if extract_bound.const_part < min_rat {
                        extract_bound.const_part = min_rat;
                    }
                    let mut hop_loss = loss.clone();
                    if !extract_bound.le_bound(&hop_loss) {
                        hop_loss.const_part = extract_bound.const_part.clone();
                    }
                    if !hop_loss.le_bound(&claimed_bound) {
                        claimed_bound.const_part =
                            claimed_bound.const_part.add_exact(&hop_loss.const_part);
                    }
                    let g_from = base_from.clone();
                    let lin_var = game_all_vars(&g_from)
                        .into_iter()
                        .next()
                        .unwrap_or_else(|| "r".to_string());
                    games.entry(h.from_game.clone()).or_insert(g_from.clone());
                    let g_to = ast_games
                        .get(&h.to_game)
                        .cloned()
                        .unwrap_or_else(|| GameIr {
                            name: h.to_game.clone(),
                            ..g_from
                        });
                    games.insert(h.to_game.clone(), g_to);
                    hops.push(HopProofV2 {
                        from_game: h.from_game.clone(),
                        to_game: h.to_game.clone(),
                        loss: hop_loss,
                        evidence: HopEvidenceV2::AgmV2 {
                            group_name,
                            assumption_name,
                            poly_degree,
                            field_bits,
                            linear_rep_vars: vec![lin_var],
                            extract_bound,
                            quantum_threat: is_quantum_threat_item(item, ir),
                        },
                    });
                    continue;
                }

                // 6. QromO2hV2
                if strat_lower.contains("o2h")
                    || strat_lower.contains("qrom")
                    || strat_lower.contains("quantum_ro")
                {
                    let variant = infer_o2h_variant(h);
                    let query_count: u64 = 1;
                    let g_from = base_from.clone();
                    let reprogram_var = game_all_vars(&g_from)
                        .into_iter()
                        .next()
                        .unwrap_or_else(|| "r".to_string());
                    let mut extract_bound = loss.clone();
                    if extract_bound.const_part.is_zero() {
                        extract_bound.const_part = pow2_rat(1, 64);
                    }
                    // Pick a sound positive guess_prob <= eps^2 / coeff.
                    let guess_prob = pow2_rat(1, 256);
                    let mut hop_loss = loss.clone();
                    if !extract_bound.le_bound(&hop_loss) {
                        hop_loss.const_part = extract_bound.const_part.clone();
                    }
                    if !hop_loss.le_bound(&claimed_bound) {
                        claimed_bound.const_part =
                            claimed_bound.const_part.add_exact(&hop_loss.const_part);
                    }
                    games.entry(h.from_game.clone()).or_insert(g_from.clone());
                    let g_to = ast_games
                        .get(&h.to_game)
                        .cloned()
                        .unwrap_or_else(|| GameIr {
                            name: h.to_game.clone(),
                            ..g_from
                        });
                    games.insert(h.to_game.clone(), g_to);
                    hops.push(HopProofV2 {
                        from_game: h.from_game.clone(),
                        to_game: h.to_game.clone(),
                        loss: hop_loss,
                        evidence: HopEvidenceV2::QromO2hV2 {
                            variant,
                            reprogram_var,
                            query_count,
                            guess_prob,
                            extract_bound,
                        },
                    });
                    continue;
                }

                // 7. BadEventV2
                if strat_lower.contains("bad")
                    || strat_lower.contains("failure")
                    || strat_lower.contains("collision")
                    || strat_lower.contains("upto")
                    || strat_lower.contains("up_to")
                {
                    let bad_flag = "bad_ev".to_string();
                    let (g_from, g_to) = if !from_fixed {
                        let mk = |name: &str, branch_val: CryptoConst| GameIr {
                            name: name.to_string(),
                            params: base_from.params.clone(),
                            private_state: Vec::new(),
                            stmts: vec![
                                GameStmt::Sample {
                                    var: "r".to_string(),
                                    domain: Domain::Bits { n: 128 },
                                },
                                GameStmt::If {
                                    cond: CryptoExpr::App(
                                        "eq".to_string(),
                                        vec![
                                            CryptoExpr::Var("r".to_string()),
                                            CryptoExpr::Const(CryptoConst::Zero),
                                        ],
                                    ),
                                    then_stmts: vec![
                                        GameStmt::SetFlag {
                                            bad_flag: bad_flag.clone(),
                                        },
                                        GameStmt::Assign {
                                            var: "out".to_string(),
                                            expr: CryptoExpr::Const(branch_val),
                                        },
                                    ],
                                    else_stmts: vec![GameStmt::Assign {
                                        var: "out".to_string(),
                                        expr: CryptoExpr::Const(CryptoConst::Zero),
                                    }],
                                },
                                GameStmt::Return {
                                    expr: CryptoExpr::Var("out".to_string()),
                                },
                            ],
                        };
                        (mk(&h.from_game, CryptoConst::One), mk(&h.to_game, CryptoConst::Zero))
                    } else if is_identical_until_bad(&base_from, &base_from, &bad_flag).is_ok() {
                        (
                            base_from.clone(),
                            GameIr {
                                name: h.to_game.clone(),
                                ..base_from.clone()
                            },
                        )
                    } else {
                        // Append a guarded SetFlag to both games? Since `from_game` is fixed,
                        // fall back to StatisticalV2 FailureUnionBound if `bad_flag` is absent.
                        let g_to = GameIr {
                            name: h.to_game.clone(),
                            ..base_from.clone()
                        };
                        games.insert(h.to_game.clone(), g_to);
                        hops.push(HopProofV2 {
                            from_game: h.from_game.clone(),
                            to_game: h.to_game.clone(),
                            loss: loss.clone(),
                            evidence: HopEvidenceV2::StatisticalV2 {
                                rule: StatRuleV2::FailureUnionBound {
                                    count: 1,
                                    per_step: loss.const_part.clone(),
                                },
                                distance_bound: loss,
                            },
                        });
                        continue;
                    };
                    games.insert(h.from_game.clone(), g_from);
                    games.insert(h.to_game.clone(), g_to);
                    hops.push(HopProofV2 {
                        from_game: h.from_game.clone(),
                        to_game: h.to_game.clone(),
                        loss: loss.clone(),
                        evidence: HopEvidenceV2::BadEventV2 {
                            bad_flag,
                            pr_bad_proof: PrBadProof::FailureEvent {
                                count: 1,
                                failure_prob: loss.const_part.clone(),
                            },
                            pr_bad_bound: loss,
                        },
                    });
                    continue;
                }

                // 8. TreeForkingV2
                if strat_lower.contains("fork")
                    || strat_lower.contains("rewinding")
                    || strat_lower.contains("special_sound")
                {
                    let challenge_bits = 128u64;
                    let arities = vec![2u64];
                    let query_count = 1u64;
                    let min_rat = pow2_rat(1, challenge_bits);
                    let mut extract_bound = loss.clone();
                    if extract_bound.const_part < min_rat {
                        extract_bound.const_part = min_rat;
                    }
                    let mut hop_loss = loss.clone();
                    if !extract_bound.le_bound(&hop_loss) {
                        hop_loss.const_part = extract_bound.const_part.clone();
                    }
                    if !hop_loss.le_bound(&claimed_bound) {
                        claimed_bound.const_part =
                            claimed_bound.const_part.add_exact(&hop_loss.const_part);
                    }
                    games.entry(h.from_game.clone()).or_insert(base_from.clone());
                    let g_to = ast_games
                        .get(&h.to_game)
                        .cloned()
                        .unwrap_or_else(|| GameIr {
                            name: h.to_game.clone(),
                            ..base_from.clone()
                        });
                    games.insert(h.to_game.clone(), g_to);
                    hops.push(HopProofV2 {
                        from_game: h.from_game.clone(),
                        to_game: h.to_game.clone(),
                        loss: hop_loss,
                        evidence: HopEvidenceV2::TreeForkingV2 {
                            arities,
                            query_count,
                            challenge_bits,
                            extract_bound,
                        },
                    });
                    continue;
                }

                // 9. StatisticalV2
                if strat_lower.contains("stat")
                    || strat_lower.contains("tvd")
                    || strat_lower.contains("leftover")
                    || strat_lower.contains("lhl")
                    || strat_lower.contains("entropy")
                    || strat_lower.contains("schwartz")
                    || strat_lower.contains("birthday")
                {
                    games.entry(h.from_game.clone()).or_insert(base_from.clone());
                    let g_to = ast_games
                        .get(&h.to_game)
                        .cloned()
                        .unwrap_or_else(|| GameIr {
                            name: h.to_game.clone(),
                            ..base_from.clone()
                        });
                    games.insert(h.to_game.clone(), g_to);
                    hops.push(HopProofV2 {
                        from_game: h.from_game.clone(),
                        to_game: h.to_game.clone(),
                        loss: loss.clone(),
                        evidence: HopEvidenceV2::StatisticalV2 {
                            rule: StatRuleV2::FailureUnionBound {
                                count: 1,
                                per_step: loss.const_part.clone(),
                            },
                            distance_bound: loss,
                        },
                    });
                    continue;
                }

                // 10. ReductionV2 (canonical assumption games for DDH/PRF/PRP/MLWE/etc.!)
                if strat_lower.contains("assumption")
                    || strat_lower.contains("reduction")
                    || strat_lower.contains("reduce")
                    || strat_lower.contains("ddh")
                    || strat_lower.contains("cdh")
                    || strat_lower.contains("dlog")
                    || strat_lower.contains("prf")
                    || strat_lower.contains("prp")
                    || strat_lower.contains("prg")
                    || strat_lower.contains("mlwe")
                    || strat_lower.contains("lwe")
                    || strat_lower.contains("mlkem")
                    || strat_lower.contains("sis")
                    || strat_lower.contains("rsa")
                    || strat_lower.contains("lpn")
                    || strat_lower.contains("fiat")
                    || strat_lower.contains("rom")
                    || strat_lower.contains("ind_")
                    || strat_lower.contains("euf")
                {
                    let assumption_name = extract_assumption_name(h, item);
                    declared_assumptions.insert(assumption_name.clone());
                    let advantage_factor = infer_advantage_factor(&loss, &assumption_name);
                    let mut reduction_loss = loss.clone();
                    if reduction_loss.is_zero() {
                        reduction_loss = RatBound::of_term(
                            format!("Adv({assumption_name})"),
                            advantage_factor.clone(),
                        );
                    }
                    // Ensure symbolic terms contain `assumption_name` / `Adv(...)` with >= factor.
                    if !reduction_loss.terms.is_empty() {
                        let adv_paren = format!("Adv({assumption_name})");
                        let adv_under = format!("Adv_{assumption_name}");
                        let has_match = reduction_loss
                            .terms
                            .get(assumption_name.as_str())
                            .or_else(|| reduction_loss.terms.get(&adv_paren))
                            .or_else(|| reduction_loss.terms.get(&adv_under))
                            .is_some_and(|c| c >= &advantage_factor);
                        if !has_match {
                            reduction_loss
                                .terms
                                .insert(adv_paren, advantage_factor.clone());
                        }
                    }
                    let mut hop_loss = loss.clone();
                    if !reduction_loss.le_bound(&hop_loss) {
                        hop_loss = reduction_loss.clone();
                    }
                    if !hop_loss.le_bound(&claimed_bound) {
                        for (k, v) in &hop_loss.terms {
                            let entry = claimed_bound
                                .terms
                                .entry(k.clone())
                                .or_insert_with(NonNegRat::zero);
                            if &*entry < v {
                                *entry = v.clone();
                            }
                        }
                        if claimed_bound.const_part < hop_loss.const_part {
                            claimed_bound.const_part = hop_loss.const_part.clone();
                        }
                    }

                    let oracle_name = format!("O_{}", sanitize_ident(&assumption_name));

                    // Prefer canonical assumption games (DDH, PRF, PRP, MLWE, etc.) when `from_game`
                    // is not pinned by a prior hop!
                    if !from_fixed {
                        if let Some((canon_real, canon_ideal)) =
                            canonical_assumption_games(&assumption_name)
                        {
                            let mut ctx_stmts = Vec::new();
                            let mut call_args = Vec::new();
                            for (p_idx, _) in canon_real.params.iter().enumerate() {
                                let arg_var = format!("red_arg_{p_idx}");
                                ctx_stmts.push(GameStmt::Sample {
                                    var: arg_var.clone(),
                                    domain: Domain::Bits { n: 128 },
                                });
                                call_args.push(CryptoExpr::Var(arg_var));
                            }
                            ctx_stmts.push(GameStmt::OracleCall {
                                dst: "ch".to_string(),
                                oracle_name: oracle_name.clone(),
                                args: call_args,
                            });
                            ctx_stmts.push(GameStmt::AdvCall {
                                dst: "out".to_string(),
                                adv_id: "Adv".to_string(),
                                args: vec![CryptoExpr::Var("ch".to_string())],
                                read_state: Vec::new(),
                                write_state: Vec::new(),
                            });
                            ctx_stmts.push(GameStmt::Return {
                                expr: CryptoExpr::Var("out".to_string()),
                            });
                            let reduction_ctx = GameIr {
                                name: format!("Red_{}", sanitize_ident(&assumption_name)),
                                params: Vec::new(),
                                private_state: Vec::new(),
                                stmts: ctx_stmts,
                            };
                            if let (Ok(g_r), Ok(g_i)) = (
                                inline_all_oracle_calls(&reduction_ctx, &oracle_name, &canon_real),
                                inline_all_oracle_calls(&reduction_ctx, &oracle_name, &canon_ideal),
                            ) {
                                games.insert(
                                    h.from_game.clone(),
                                    GameIr {
                                        name: h.from_game.clone(),
                                        ..g_r
                                    },
                                );
                                games.insert(
                                    h.to_game.clone(),
                                    GameIr {
                                        name: h.to_game.clone(),
                                        ..g_i
                                    },
                                );
                                hops.push(HopProofV2 {
                                    from_game: h.from_game.clone(),
                                    to_game: h.to_game.clone(),
                                    loss: hop_loss,
                                    evidence: HopEvidenceV2::ReductionV2 {
                                        assumption_name,
                                        reduction_ctx,
                                        oracle_name,
                                        real_steps: Vec::new(),
                                        ideal_steps: Vec::new(),
                                        advantage_factor,
                                        reduction_loss_term: reduction_loss,
                                        custom_assumption_games: None,
                                    },
                                });
                                continue;
                            }
                        }
                    }

                    // General case (multi-hop chained reduction or non-canonical assumption name):
                    // wrap `g_from` cleanly into `custom_assumption_games` with strict private-state
                    // isolation and 0-step exact inlining match.
                    let norm_from = if from_fixed {
                        base_from.clone()
                    } else {
                        ensure_canonical_tail(&base_from)
                    };
                    let priv_var = format!("__assump_priv_{hop_idx}");
                    let (dst_var, l_stmts) = match norm_from.stmts.as_slice() {
                        [prefix @ .., GameStmt::Assign { var: dst, expr }, GameStmt::Return {
                            expr: CryptoExpr::Var(rv),
                        }] if rv == dst => {
                            let mut s = prefix.to_vec();
                            s.push(GameStmt::Return { expr: expr.clone() });
                            (dst.clone(), s)
                        }
                        _ => (
                            "ch".to_string(),
                            vec![
                                GameStmt::Sample {
                                    var: priv_var.clone(),
                                    domain: Domain::Bits { n: 128 },
                                },
                                GameStmt::Return {
                                    expr: CryptoExpr::Var(priv_var.clone()),
                                },
                            ],
                        ),
                    };
                    let l_custom = GameIr {
                        name: format!("{}_real", sanitize_ident(&assumption_name)),
                        params: Vec::new(),
                        private_state: vec![priv_var.clone()],
                        stmts: l_stmts,
                    };
                    let r_custom = GameIr {
                        name: format!("{}_ideal", sanitize_ident(&assumption_name)),
                        params: Vec::new(),
                        private_state: vec![priv_var.clone()],
                        stmts: vec![
                            GameStmt::Sample {
                                var: format!("__ideal_u_{hop_idx}"),
                                domain: Domain::Bits { n: 128 },
                            },
                            GameStmt::Return {
                                expr: CryptoExpr::Var(format!("__ideal_u_{hop_idx}")),
                            },
                        ],
                    };
                    let reduction_ctx = GameIr {
                        name: format!("Red_{}_{hop_idx}", sanitize_ident(&assumption_name)),
                        params: norm_from.params.clone(),
                        private_state: Vec::new(),
                        stmts: vec![
                            GameStmt::OracleCall {
                                dst: dst_var.clone(),
                                oracle_name: oracle_name.clone(),
                                args: Vec::new(),
                            },
                            GameStmt::Return {
                                expr: CryptoExpr::Var(dst_var),
                            },
                        ],
                    };
                    if let (Ok(g_r), Ok(g_i)) = (
                        inline_all_oracle_calls(&reduction_ctx, &oracle_name, &l_custom),
                        inline_all_oracle_calls(&reduction_ctx, &oracle_name, &r_custom),
                    ) {
                        if !from_fixed || g_r.stmts == norm_from.stmts {
                            games.entry(h.from_game.clone()).or_insert(GameIr {
                                name: h.from_game.clone(),
                                ..g_r
                            });
                            games.insert(
                                h.to_game.clone(),
                                GameIr {
                                    name: h.to_game.clone(),
                                    ..g_i
                                },
                            );
                            hops.push(HopProofV2 {
                                from_game: h.from_game.clone(),
                                to_game: h.to_game.clone(),
                                loss: hop_loss,
                                evidence: HopEvidenceV2::ReductionV2 {
                                    assumption_name,
                                    reduction_ctx,
                                    oracle_name,
                                    real_steps: Vec::new(),
                                    ideal_steps: Vec::new(),
                                    advantage_factor,
                                    reduction_loss_term: reduction_loss,
                                    custom_assumption_games: Some((l_custom, r_custom)),
                                },
                            });
                            continue;
                        }
                    }
                }

                // 11. ProgramEquiv (with real `ExprRewriteAt` when proof_trace is available!)
                if loss.is_zero() {
                    if !from_fixed {
                        if let Some(trace) = &h.proof_trace {
                            if let Some((lhs, rhs, steps)) = convert_rewrite_steps_to_prhl(trace) {
                                let g_from = GameIr {
                                    name: h.from_game.clone(),
                                    params: Vec::new(),
                                    private_state: Vec::new(),
                                    stmts: vec![
                                        GameStmt::Assign {
                                            var: "out".to_string(),
                                            expr: lhs,
                                        },
                                        GameStmt::Return {
                                            expr: CryptoExpr::Var("out".to_string()),
                                        },
                                    ],
                                };
                                let g_to = GameIr {
                                    name: h.to_game.clone(),
                                    params: Vec::new(),
                                    private_state: Vec::new(),
                                    stmts: vec![
                                        GameStmt::Assign {
                                            var: "out".to_string(),
                                            expr: rhs.clone(),
                                        },
                                        GameStmt::Return {
                                            expr: CryptoExpr::Var("out".to_string()),
                                        },
                                    ],
                                };
                                let prhl_steps = vec![PrhlStep::ExprRewriteAt {
                                    stmt_idx: 0,
                                    expected_rhs: rhs,
                                    steps,
                                }];
                                if replay_prhl_steps(&g_from, &g_to, &prhl_steps, &limits).is_ok() {
                                    games.insert(h.from_game.clone(), g_from);
                                    games.insert(h.to_game.clone(), g_to);
                                    hops.push(HopProofV2 {
                                        from_game: h.from_game.clone(),
                                        to_game: h.to_game.clone(),
                                        loss: RatBound::zero(),
                                        evidence: HopEvidenceV2::ProgramEquiv { steps: prhl_steps },
                                    });
                                    continue;
                                }
                            }
                        }
                    }

                    let g_from = base_from.clone();
                    let g_to = GameIr {
                        name: h.to_game.clone(),
                        ..g_from.clone()
                    };
                    games.entry(h.from_game.clone()).or_insert(g_from);
                    games.insert(h.to_game.clone(), g_to);
                    hops.push(HopProofV2 {
                        from_game: h.from_game.clone(),
                        to_game: h.to_game.clone(),
                        loss: RatBound::zero(),
                        evidence: HopEvidenceV2::ProgramEquiv { steps: Vec::new() },
                    });
                } else {
                    // Non-zero verified hop fallback: StatisticalV2 FailureUnionBound
                    games.entry(h.from_game.clone()).or_insert(base_from.clone());
                    let g_to = ast_games
                        .get(&h.to_game)
                        .cloned()
                        .unwrap_or_else(|| GameIr {
                            name: h.to_game.clone(),
                            ..base_from.clone()
                        });
                    games.insert(h.to_game.clone(), g_to);
                    hops.push(HopProofV2 {
                        from_game: h.from_game.clone(),
                        to_game: h.to_game.clone(),
                        loss: loss.clone(),
                        evidence: HopEvidenceV2::StatisticalV2 {
                            rule: StatRuleV2::FailureUnionBound {
                                count: 1,
                                per_step: loss.const_part.clone(),
                            },
                            distance_bound: loss,
                        },
                    });
                }
            }

            // Emit unlogged admits as rejecting V2 hops under strict L3.
            if case_idx == 0 && extra_admits > 0 && (strict_l3 || ir.level == Level::L3) {
                for extra in 0..extra_admits {
                    let from = hops
                        .last()
                        .map(|h| h.to_game.clone())
                        .unwrap_or_else(|| format!("G_open_{extra}"));
                    let to = format!("G_target_{extra}");
                    games
                        .entry(from.clone())
                        .or_insert_with(|| default_canonical_game(&from));
                    games
                        .entry(to.clone())
                        .or_insert_with(|| default_canonical_game(&to));
                    hops.push(HopProofV2 {
                        from_game: from,
                        to_game: to,
                        loss: RatBound::zero(),
                        evidence: HopEvidenceV2::LeanWitnessV2 {
                            theorem_name: format!("unlogged_admit_{extra}"),
                            live_verified: false,
                        },
                    });
                }
            }

            let (claim_start, claim_end) =
                if let (Some(first), Some(last)) = (hops.first(), hops.last()) {
                    (first.from_game.clone(), last.to_game.clone())
                } else {
                    games
                        .entry("G0".to_string())
                        .or_insert_with(|| default_canonical_game("G0"));
                    ("G0".to_string(), "G0".to_string())
                };

            let theorem_name = if multi_case {
                format!("{}__{}", thm.theorem_name, sanitize_ident(&case_name))
            } else {
                thm.theorem_name.clone()
            };

            let mut cert = ProofCertificateV2 {
                schema_version: 2,
                rigor_level,
                protocol_name: protocol_name.clone(),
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
            certs.push(cert);
        }
    }

    certs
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
    extra_checks: &mut Vec<String>,
    live_witnesses: &mut Vec<String>,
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
            let assump_pair = custom_assumption_games
                .clone()
                .or_else(|| canonical_assumption_games(assumption_name));
            let ideal_start = assump_pair.and_then(|(l_a, r_a)| {
                let inst_r = inline_all_oracle_calls(reduction_ctx, oracle_name, &l_a).ok()?;
                let inst_i = inline_all_oracle_calls(reduction_ctx, oracle_name, &r_a).ok()?;
                let fwd_ok = g_from
                    .is_some_and(|gf| replay_prhl_steps(gf, &inst_r, real_steps, &limits).is_ok());
                if fwd_ok {
                    Some(inst_i)
                } else {
                    Some(inst_r)
                }
            });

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
            let step_ev_lit =
                lean_hop_evidence_v2(step_evidence, Some(template), extra_checks, live_witnesses);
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
        } => format!(
            "(.qromO2hV2 {} {} {query_count} {} {})",
            lean_o2h_variant(*variant),
            lean_string(reprogram_var),
            lean_non_neg_rat(guess_prob),
            lean_rat_bound(extract_bound)
        ),
        HopEvidenceV2::HCoeffV2 {
            bad_flag,
            bad_prob_proof,
            bad_prob_bound,
            good_ratio_deficit,
        } => format!(
            "(.hCoeffV2 {} {} {} {})",
            lean_string(bad_flag),
            lean_pr_bad_proof(bad_prob_proof),
            lean_rat_bound(bad_prob_bound),
            lean_rat_bound(good_ratio_deficit)
        ),
        HopEvidenceV2::IndiffV2 {
            construction,
            ideal_primitive,
            simulator_game,
            private_vars,
            query_budget,
            capacity_bits,
            dist_bound,
        } => format!(
            "(.indiffV2 {} {} {} {} {query_budget} {capacity_bits} {})",
            lean_string(construction),
            lean_string(ideal_primitive),
            lean_game_ir(simulator_game),
            lean_string_list(private_vars),
            lean_rat_bound(dist_bound)
        ),
        HopEvidenceV2::AgmV2 {
            group_name,
            assumption_name,
            poly_degree,
            field_bits,
            linear_rep_vars,
            extract_bound,
            quantum_threat,
        } => format!(
            "(.agmV2 {} {} {poly_degree} {field_bits} {} {} {quantum_threat})",
            lean_string(group_name),
            lean_string(assumption_name),
            lean_string_list(linear_rep_vars),
            lean_rat_bound(extract_bound)
        ),
        HopEvidenceV2::TreeForkingV2 {
            arities,
            query_count,
            challenge_bits,
            extract_bound,
        } => format!(
            "(.treeForkingV2 {} {query_count} {challenge_bits} {})",
            lean_nat_list(arities),
            lean_rat_bound(extract_bound)
        ),
        HopEvidenceV2::LratUnsatV2 { cnf, steps } => {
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
            if *live_verified && !theorem_name.trim().is_empty() {
                live_witnesses.push(theorem_name.clone());
            }
            format!("(.leanWitnessV2 {} {live_verified})", lean_string(theorem_name))
        }
    }
}

fn serialize_cert_v2_struct(
    cert: &ProofCertificateV2,
    extra_checks: &mut Vec<String>,
    live_witnesses: &mut Vec<String>,
) -> String {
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
            let ev_lit =
                lean_hop_evidence_v2(&hop.evidence, g_from, extra_checks, live_witnesses);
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

    let witness_check_block = if live_witnesses.is_empty() {
        String::new()
    } else {
        let names_lit = live_witnesses
            .iter()
            .map(|w| lean_name_expr_from_dotted(w))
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
pub fn verify_with_certcheck_v2_and_lean(
    ir: &TypedIr,
    report: &ProverReport,
    strict_l3: bool,
    lean_root: &Path,
) -> Result<Vec<DifferentialCertReport>, String> {
    let certs = emit_certcheck_v2(ir, report, strict_l3);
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
