//! Lean 4 term serializers for `ProofCertificateV1`.

use crate::emit::lean_string;
use proofoven_certcheck::{
    apply_rule_at, lookup_rule_ref, CnfClause, CnfFormula, CryptoBinOp, CryptoConst, CryptoExpr,
    CryptoExprStep, CryptoUnOp, LratStep, NonNegRat, O2hVariant, RatBound,
    ReductionEndpointTrace, RewriteDir, RigorLevel, StatMethod,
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

fn lean_rewrite_dir(dir: RewriteDir) -> &'static str {
    match dir {
        RewriteDir::Forward => ".forward",
        RewriteDir::Backward => ".backward",
    }
}

pub(super) fn lean_stat_method(m: &StatMethod) -> String {
    match m {
        StatMethod::TotalVariation => ".totalVariation".to_string(),
        StatMethod::LeftoverHashLemma => ".leftoverHashLemma".to_string(),
        StatMethod::SchwartzZippel => ".schwartzZippel".to_string(),
        StatMethod::BirthdayBound => ".birthdayBound".to_string(),
        StatMethod::LagrangeInterp => ".lagrangeInterp".to_string(),
        StatMethod::Smearing => ".smearing".to_string(),
        StatMethod::Custom(name) => format!("(.custom {})", lean_string(name)),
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

fn lean_nat_list(ids: &[u64]) -> String {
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

/// Emit Lean `CryptoExpr.CryptoExprStep` list from a `ProofCertificateV1` rewrite step list.
/// Also returns a Lean `Bool` expression checking binder freshness for every step.
pub(super) fn lean_crypto_expr_steps(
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
                // If step failed in Rust (unknown rule, wrong path, capture forgery, or mismatch),
                // emit the target `rhs` (on final step) or `cur` so Lean's own kernel evaluates
                // `replayCryptoExprSteps` and `checkStepBinderFresh` directly!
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

pub(super) fn lean_opt_reduction_endpoint_trace(
    opt: Option<&ReductionEndpointTrace>,
) -> (String, String) {
    let Some(tr) = opt else {
        return ("none".to_string(), "true".to_string());
    };
    let (steps_lit, fresh_check) = lean_crypto_expr_steps(&tr.lhs, &tr.rhs, &tr.steps);
    let tr_lean = format!(
        "some {{ lhs := {}, rhs := {}, steps := {steps_lit} }}",
        lean_crypto_expr(&tr.lhs),
        lean_crypto_expr(&tr.rhs)
    );
    (tr_lean, fresh_check)
}
