//! Lean 4 V2 term serializers (1-to-1 with `GameIr.lean` & `HopProofV2.lean`).

use crate::emit::lean_string;
use proofoven_certcheck::{
    CnfClause, CnfFormula, CryptoBinOp, CryptoConst, CryptoExpr, CryptoUnOp, Domain, GameIr,
    GameStmt, LratStep, NonNegRat, O2hVariant, RatBound, RewriteDir, RigorLevel,
};

pub(super) fn lean_string_list(items: &[String]) -> String {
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

pub(super) fn lean_rigor_level(level: RigorLevel) -> &'static str {
    match level {
        RigorLevel::L0 => ".L0",
        RigorLevel::L1 => ".L1",
        RigorLevel::L2 => ".L2",
        RigorLevel::L3 => ".L3",
    }
}

pub(super) fn lean_non_neg_rat(r: &NonNegRat) -> String {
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

pub(super) fn lean_rat_bound(b: &RatBound) -> String {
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

pub(super) fn lean_crypto_expr(e: &CryptoExpr) -> String {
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

pub(super) fn lean_rewrite_dir(dir: RewriteDir) -> &'static str {
    match dir {
        RewriteDir::Forward => ".forward",
        RewriteDir::Backward => ".backward",
    }
}

pub(super) fn lean_o2h_variant(v: O2hVariant) -> &'static str {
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

pub(super) fn lean_game_ir(g: &GameIr) -> String {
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

pub(super) fn lean_cnf_formula(cnf: &CnfFormula) -> String {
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

pub(super) fn lean_nat_list(ids: &[u64]) -> String {
    if ids.is_empty() {
        "[]".to_string()
    } else {
        let inner = ids.iter().map(u64::to_string).collect::<Vec<_>>().join(", ");
        format!("[{inner}]")
    }
}

pub(super) fn lean_lrat_steps(steps: &[LratStep]) -> String {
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
