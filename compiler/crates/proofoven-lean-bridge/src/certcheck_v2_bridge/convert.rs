//! `DeepCryptoExpr` -> `proofoven_certcheck::CryptoExpr` conversion helpers for V2.

use crate::crypto_expr::normalize_expr_for_lean;
use proofoven_certcheck::{CryptoBinOp, CryptoConst, CryptoExpr, CryptoUnOp};
use proofoven_prover::game_lower::{
    DeepCryptoBinOp, DeepCryptoConst, DeepCryptoExpr, DeepCryptoUnOp,
};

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

pub(super) fn convert_deep_expr(e: &DeepCryptoExpr) -> CryptoExpr {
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
