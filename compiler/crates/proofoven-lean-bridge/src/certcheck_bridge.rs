//! Canonical bridge between ProofOven's `(TypedIr, ProverReport)`, pure-Rust
//! `proofoven-certcheck` (`ProofCertificateV1`), and live Lean 4 `ProofOven.Kernel`
//! for 1-to-1 differential verification.

use crate::crypto_expr::{
    find_rewrite_path, normalize_expr_for_lean, sexp_to_deep_crypto_expr,
    RewriteDir as BridgeRewriteDir,
};
use crate::emit::{derive_module_name, lean_string, sanitize_ident, sanitize_module_name};
use crate::runner;
use proofoven_certcheck::{
    apply_rule_at, check_certificate, check_certificate_with_source_binding, lookup_rule,
    lookup_rule_ref, AgmEvidence, BadEventEvidence, CheckLimits, CnfClause, CnfFormula,
    CryptoBinOp, CryptoConst, CryptoExpr, CryptoExprStep, CryptoUnOp, ExprPath, HCoeffEvidence,
    HopEvidence, HopProof, IndiffEvidence, LeanWitnessEvidence, LratStep, NonNegRat, O2hVariant,
    ProofCertificateV1, QromO2hEvidence, RatBound, ReductionEndpointTrace, ReductionEvidence,
    RewriteDir, RigorLevel, StatMethod, StatisticalEvidence, VerifiedSourceBinding,
    ALLOWED_LEAN_AXIOMS,
};
use proofoven_ir::{TheoremItem, TypedIr};
use proofoven_prover::game_lower::{
    expr_eq_ignore_span, DeepCryptoBinOp, DeepCryptoConst, DeepCryptoExpr, DeepCryptoUnOp,
};
use proofoven_prover::{
    HopStatus, HopVerification, ProverReport, ReductionEndpointTraceIR, TheoremProofReport,
};
use proofoven_syntax::{BinOp, Expr, Level, Spanned, TopDecl};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::time::Instant;

/// Diagnostic code emitted whenever pure-Rust `proofoven-certcheck` and live Lean 4 disagree.
pub const E_CERTCHECK_LEAN_DIVERGENCE: &str = "E_CERTCHECK_LEAN_DIVERGENCE";

/// Result of running BOTH pure-Rust `proofoven-certcheck` AND live `lake env lean`
/// on the exact same canonical `ProofCertificateV1`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DifferentialCertReport {
    pub rust_ok: bool,
    pub lean_ok: bool,
    pub agreed: bool,
    pub rust_elapsed_us: u64,
    pub lean_elapsed_ms: u64,
    pub cert_blake3: String,
    pub rust_reasons: Vec<String>,
    pub lean_stderr: String,
}

// ============================================================================
// 1. DeepCryptoExpr <-> proofoven_certcheck::CryptoExpr Conversion
// ============================================================================

fn convert_const(c: &DeepCryptoConst) -> CryptoConst {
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

fn convert_unop(op: DeepCryptoUnOp) -> CryptoUnOp {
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

fn convert_binop(op: DeepCryptoBinOp) -> CryptoBinOp {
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

fn convert_expr(e: &DeepCryptoExpr) -> CryptoExpr {
    let norm = normalize_expr_for_lean(e.clone());
    convert_expr_inner(&norm)
}

fn convert_expr_inner(e: &DeepCryptoExpr) -> CryptoExpr {
    match e {
        DeepCryptoExpr::Var(s) => CryptoExpr::Var(s.clone()),
        DeepCryptoExpr::Const(c) => CryptoExpr::Const(convert_const(c)),
        DeepCryptoExpr::UnOp(op, inner) => {
            CryptoExpr::UnOp(convert_unop(*op), Box::new(convert_expr_inner(inner)))
        }
        DeepCryptoExpr::BinOp(op, l, r) => CryptoExpr::BinOp(
            convert_binop(*op),
            Box::new(convert_expr_inner(l)),
            Box::new(convert_expr_inner(r)),
        ),
        DeepCryptoExpr::LetBind(x, val, body) => CryptoExpr::LetBind(
            x.clone(),
            Box::new(convert_expr_inner(val)),
            Box::new(convert_expr_inner(body)),
        ),
        DeepCryptoExpr::Sample(x, dist, body) => {
            CryptoExpr::Sample(x.clone(), dist.clone(), Box::new(convert_expr_inner(body)))
        }
        DeepCryptoExpr::App(f, args) => {
            CryptoExpr::App(f.clone(), args.iter().map(convert_expr_inner).collect())
        }
    }
}

// ============================================================================
// 2. Exact RatBound Parser Matching `emit.rs`'s `RatBoundRepr`
// ============================================================================

fn strip_outer_parens(mut s: &str) -> &str {
    loop {
        let t = s.trim();
        if !(t.starts_with('(') && t.ends_with(')')) {
            return t;
        }
        let mut depth = 0usize;
        let mut wraps_all = true;
        for (idx, ch) in t.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 && idx + ch.len_utf8() < t.len() {
                        wraps_all = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if wraps_all && depth == 0 {
            s = &t[1..t.len() - 1];
        } else {
            return t;
        }
    }
}

fn split_top_level(s: &str, op: char) -> Option<(&str, &str)> {
    let mut depth = 0usize;
    let mut bracket = 0usize;
    let mut last_match = None;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            '[' => bracket += 1,
            ']' => bracket = bracket.saturating_sub(1),
            c if c == op && depth == 0 && bracket == 0 => {
                if idx > 0 && idx + c.len_utf8() < s.len() {
                    last_match = Some((idx, c.len_utf8()));
                }
            }
            _ => {}
        }
    }
    let (idx, len) = last_match?;
    Some((&s[..idx], &s[idx + len..]))
}

fn parse_exact_rat(raw: &str) -> Option<NonNegRat> {
    let s = strip_outer_parens(raw.trim());
    if s.is_empty() {
        return None;
    }
    if let Ok(n) = s.parse::<u64>() {
        return Some(NonNegRat::from_u64(n));
    }
    if let Some((l, r)) = split_top_level(s, '/') {
        let l_num = strip_outer_parens(l.trim()).parse::<u64>().ok()?;
        let r_den = strip_outer_parens(r.trim()).parse::<u64>().ok()?;
        if r_den > 0 {
            return NonNegRat::from_u64_ratio(l_num, r_den).ok();
        }
    }
    if let Some((int_part, frac_part)) = s.split_once('.') {
        if int_part.chars().all(|c| c.is_ascii_digit())
            && !frac_part.is_empty()
            && frac_part.chars().all(|c| c.is_ascii_digit())
            && frac_part.len() <= 9
        {
            let den = 10u64.pow(frac_part.len() as u32);
            let i = int_part.parse::<u64>().ok()?;
            let f = frac_part.parse::<u64>().ok()?;
            let num = i.saturating_mul(den).saturating_add(f);
            return NonNegRat::from_u64_ratio(num, den).ok();
        }
    }
    None
}

fn canonicalize_sym_key(raw: &str) -> String {
    let s = strip_outer_parens(raw.trim());
    let collapsed: String = s.split_whitespace().collect::<Vec<_>>().join(" ");
    collapsed
        .replace(" * ", "*")
        .replace('*', " * ")
        .replace(" / ", "/")
        .replace('/', " / ")
        .replace(" ^ ", "^")
        .replace(" ^", "^")
        .replace("^ ", "^")
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
}

fn split_mul_factors(s: &str) -> Vec<String> {
    let clean = strip_outer_parens(s.trim());
    if let Some((l, r)) = split_top_level(clean, '*') {
        let mut out = split_mul_factors(l);
        out.extend(split_mul_factors(r));
        out
    } else {
        vec![canonicalize_sym_key(clean)]
    }
}

fn collect_product_factors(s: &str, coeff: &mut NonNegRat, syms: &mut Vec<String>) {
    let clean = strip_outer_parens(s.trim());
    if let Some((l, r)) = split_top_level(clean, '*') {
        collect_product_factors(l, coeff, syms);
        collect_product_factors(r, coeff, syms);
    } else if let Some(c) = parse_exact_rat(clean) {
        *coeff = coeff.mul_exact(&c);
    } else if !clean.is_empty() {
        syms.push(canonicalize_sym_key(clean));
    }
}

fn add_bound_term(bound: &mut RatBound, key: String, coeff: NonNegRat) {
    if coeff.is_zero() || key.is_empty() {
        return;
    }
    bound
        .terms
        .entry(key)
        .and_modify(|existing| *existing = existing.add_exact(&coeff))
        .or_insert(coeff);
}

fn add_bound_assign(dst: &mut RatBound, src: &RatBound) {
    dst.const_part = dst.const_part.add_exact(&src.const_part);
    for (k, v) in &src.terms {
        add_bound_term(dst, k.clone(), v.clone());
    }
}

fn scale_bound(b: &RatBound, factor: &NonNegRat) -> RatBound {
    if factor.is_zero() {
        return RatBound::zero();
    }
    let mut out = RatBound {
        const_part: b.const_part.mul_exact(factor),
        terms: BTreeMap::new(),
    };
    for (k, v) in &b.terms {
        add_bound_term(&mut out, k.clone(), v.mul_exact(factor));
    }
    out
}

fn mul_sym_factor(b: &RatBound, sym_factor: &str) -> RatBound {
    let mut out = RatBound::zero();
    let norm_f = canonicalize_sym_key(sym_factor);
    if !b.const_part.is_zero() {
        add_bound_term(&mut out, norm_f.clone(), b.const_part.clone());
    }
    for (k, v) in &b.terms {
        let mut parts = split_mul_factors(k);
        parts.extend(split_mul_factors(&norm_f));
        parts.sort();
        add_bound_term(&mut out, parts.join(" * "), v.clone());
    }
    out
}

/// Parse a ProofOven symbolic/rational bound string into an exact `proofoven_certcheck::RatBound`.
pub fn parse_rat_bound(input: &str) -> RatBound {
    let s = strip_outer_parens(input.trim());
    if s.is_empty() || s == "0" || s == "0.0" {
        return RatBound::zero();
    }

    if let Some((l, r)) = split_top_level(s, '+') {
        let mut acc = parse_rat_bound(l);
        add_bound_assign(&mut acc, &parse_rat_bound(r));
        acc.canonicalize();
        return acc;
    }

    if let Some(r) = parse_exact_rat(s) {
        return RatBound::of_rat(r);
    }

    if let Some((l, r)) = split_top_level(s, '*') {
        let l_clean = strip_outer_parens(l.trim());
        let r_clean = strip_outer_parens(r.trim());
        if let Some(c) = parse_exact_rat(l_clean) {
            return scale_bound(&parse_rat_bound(r_clean), &c);
        }
        if let Some(c) = parse_exact_rat(r_clean) {
            return scale_bound(&parse_rat_bound(l_clean), &c);
        }
        if split_top_level(l_clean, '+').is_some() {
            return mul_sym_factor(&parse_rat_bound(l_clean), r_clean);
        }
        if split_top_level(r_clean, '+').is_some() {
            return mul_sym_factor(&parse_rat_bound(r_clean), l_clean);
        }
        let mut coeff = NonNegRat::one();
        let mut sym_factors = Vec::new();
        collect_product_factors(s, &mut coeff, &mut sym_factors);
        sym_factors.sort();
        return if sym_factors.is_empty() {
            RatBound::of_rat(coeff)
        } else {
            RatBound::of_term(sym_factors.join(" * "), coeff)
        };
    }

    if let Some((l, r)) = split_top_level(s, '/') {
        let l_clean = strip_outer_parens(l.trim());
        let r_clean = strip_outer_parens(r.trim());
        if let Ok(den) = r_clean.parse::<u64>() {
            if den > 0 {
                if let Ok(inv) = NonNegRat::from_u64_ratio(1, den) {
                    return scale_bound(&parse_rat_bound(l_clean), &inv);
                }
            }
        }
    }

    RatBound::of_term(canonicalize_sym_key(s), NonNegRat::one())
}

// ============================================================================
// 3. `emit_certcheck_v1`: `(TypedIr, ProverReport)` -> `Vec<ProofCertificateV1>`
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

fn non_empty_detail<'a>(hop: &'a HopVerification, fallback: &'a str) -> &'a str {
    let d = hop.detail.trim();
    if !d.is_empty() {
        return d;
    }
    let s = hop.strategy.trim();
    if !s.is_empty() {
        return s;
    }
    fallback
}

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
    // Check if any declared assumption name appears in hop.detail or hop.loss_expr.
    if let Some(i) = item {
        for a in &i.assuming {
            let trimmed = a.trim();
            if !trimmed.is_empty()
                && (hop.loss_expr.contains(trimmed) || hop.detail.contains(trimmed))
            {
                return trimmed.to_string();
            }
        }
    }
    let loss = hop.loss_expr.trim();
    if !loss.is_empty() && loss != "0" {
        return loss.to_string();
    }
    if let Some(i) = item {
        if let Some(first) = i.assuming.first() {
            return first.clone();
        }
    }
    if !hop.detail.trim().is_empty() {
        return hop.detail.trim().to_string();
    }
    "Assump".to_string()
}

fn extract_leading_factor_str(loss: &str) -> String {
    let s = loss.trim();
    if s.is_empty() || s == "0" {
        return "1".to_string();
    }
    if let Some((left, _)) = split_top_level(s, '*') {
        let l = left.trim();
        if !l.is_empty() {
            return l.to_string();
        }
    }
    "1".to_string()
}

fn infer_advantage_factor(loss_expr: &str) -> NonNegRat {
    let s = strip_outer_parens(loss_expr.trim());
    if let Some((left, _)) = split_top_level(s, '*') {
        if let Some(r) = parse_exact_rat(left) {
            if r.is_positive() {
                return r;
            }
        }
    }
    if let Some(r) = parse_exact_rat(s) {
        if r.is_positive() {
            return r;
        }
    }
    NonNegRat::one()
}

fn infer_stat_method(hop: &HopVerification) -> StatMethod {
    let hay = format!(
        "{} {}",
        hop.strategy.to_ascii_lowercase(),
        hop.detail.to_ascii_lowercase()
    );
    if hay.contains("leftover") || hay.contains("lhl") || hay.contains("entropy") {
        StatMethod::LeftoverHashLemma
    } else if hay.contains("schwartz") || hay.contains("zippel") {
        StatMethod::SchwartzZippel
    } else if hay.contains("birthday") {
        StatMethod::BirthdayBound
    } else if hay.contains("lagrange") || hay.contains("interp") || hay.contains("shamir") {
        StatMethod::LagrangeInterp
    } else if hay.contains("smear")
        || hay.contains("flood")
        || hay.contains("renyi")
        || hay.contains("drown")
    {
        StatMethod::Smearing
    } else if hay.contains("tvd")
        || hay.contains("total_variation")
        || hay.contains("total variation")
        || hay.contains("stat")
    {
        StatMethod::TotalVariation
    } else {
        StatMethod::Custom(non_empty_detail(hop, "statistical").to_string())
    }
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

fn infer_o2h_query_count(hop: &HopVerification) -> u64 {
    for src in [&hop.detail, &hop.strategy] {
        for tok in src.split(|c: char| !c.is_ascii_alphanumeric() && c != '_') {
            if let Ok(n) = tok.parse::<u64>() {
                if n > 0 {
                    return n;
                }
            }
        }
    }
    1
}

fn allowed_axioms_vec() -> Vec<String> {
    ALLOWED_LEAN_AXIOMS.iter().map(|s| (*s).to_string()).collect()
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

fn convert_rewrite_trace(
    trace: &proofoven_rewrite::RewriteProofTrace,
    fallback_label: &str,
) -> HopEvidence {
    if !trace.steps.is_empty() {
        let lhs_deep = sexp_to_deep_crypto_expr(&trace.lhs);
        let rhs_deep = sexp_to_deep_crypto_expr(&trace.rhs);
        let lhs = convert_expr(&lhs_deep);
        let rhs = convert_expr(&rhs_deep);

        let mut steps = Vec::with_capacity(trace.steps.len());
        for st in &trace.steps {
            let bridge_dir = BridgeRewriteDir::from_str(&st.direction);
            let dir = match bridge_dir {
                BridgeRewriteDir::Forward => RewriteDir::Forward,
                BridgeRewriteDir::Backward => RewriteDir::Backward,
            };
            let before_deep = sexp_to_deep_crypto_expr(&st.before);
            let after_deep = sexp_to_deep_crypto_expr(&st.after);
            let before_ce = convert_expr(&before_deep);
            let indices = find_rewrite_path(&st.rule_id, bridge_dir, &before_deep, &after_deep)
                .unwrap_or_default();
            let path = ExprPath::from_indices(&indices, &before_ce).unwrap_or(ExprPath::Here);
            steps.push(CryptoExprStep {
                rule_id: st.rule_id.clone(),
                dir,
                path,
            });
        }
        return HopEvidence::CryptoExprEquiv {
            lhs,
            rhs,
            steps,
            reversed: trace.reversed,
        };
    }

    if trace.lhs == trace.rhs && !trace.lhs.trim().is_empty() {
        let expr = convert_expr(&sexp_to_deep_crypto_expr(&trace.lhs));
        return HopEvidence::CryptoExprEquiv {
            lhs: expr.clone(),
            rhs: expr,
            steps: Vec::new(),
            reversed: false,
        };
    }

    // If trace carries a registered rule ID in `used_rules`, instantiate its canonical 1-step witness.
    for rule_id in &trace.used_rules {
        if let Some(rule) = lookup_rule(rule_id) {
            return HopEvidence::CryptoExprEquiv {
                lhs: rule.lhs,
                rhs: rule.rhs,
                steps: vec![CryptoExprStep {
                    rule_id: rule_id.clone(),
                    dir: RewriteDir::Forward,
                    path: ExprPath::Here,
                }],
                reversed: false,
            };
        }
    }

    HopEvidence::LeanWitness(LeanWitnessEvidence {
        theorem_name: format!("equiv_{}", sanitize_ident(fallback_label)),
        axioms: allowed_axioms_vec(),
    })
}

fn find_registered_rule_in_text(text: &str) -> Option<String> {
    for tok in text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_') {
        if tok.starts_with("rw_") && lookup_rule_ref(tok).is_some() {
            return Some(tok.to_string());
        }
    }
    None
}

fn convert_hop_evidence(
    hop: &HopVerification,
    loss: &RatBound,
    item: Option<&TheoremItem>,
    ir: &TypedIr,
    assumptions_out: &mut BTreeSet<String>,
) -> HopEvidence {
    let detail_text = non_empty_detail(hop, "hop");
    let strat_lower = hop.strategy.to_ascii_lowercase();

    if strat_lower.contains("hybrid") {
        let count_expr = extract_leading_factor_str(&hop.loss_expr);
        let inner = if hop.status != HopStatus::Verified
            || strat_lower.contains("admit")
            || strat_lower.contains("sorry")
        {
            HopEvidence::Admit {
                reason: detail_text.to_string(),
            }
        } else if let Some(trace) = &hop.proof_trace {
            convert_rewrite_trace(trace, &hop.strategy)
        } else if detail_text.to_ascii_lowercase().contains("bad") {
            build_bad_event(hop, loss)
        } else if detail_text.to_ascii_lowercase().contains("stat") {
            build_statistical(hop, loss)
        } else if detail_text.to_ascii_lowercase().contains("o2h")
            || detail_text.to_ascii_lowercase().contains("qrom")
        {
            build_qrom_o2h(hop, loss)
        } else {
            build_reduction(hop, loss, item, assumptions_out)
        };
        return HopEvidence::HybridLift {
            count_expr,
            inner: Box::new(inner),
        };
    }

    if hop.status != HopStatus::Verified
        || strat_lower.contains("admit")
        || strat_lower.contains("sorry")
        || strat_lower.contains("todo")
    {
        return HopEvidence::Admit {
            reason: detail_text.to_string(),
        };
    }

    if strat_lower.contains("h_coeff") || strat_lower.contains("hcoeff") {
        let kv = extract_bracket_kv(&hop.detail, "h_coeff[");
        let bad_str = kv
            .get("bad")
            .filter(|s| !s.is_empty())
            .cloned()
            .unwrap_or_else(|| hop.loss_expr.clone());
        let ratio_str = kv
            .get("ratio")
            .filter(|s| !s.is_empty())
            .cloned()
            .unwrap_or_else(|| "0".to_string());
        let model_str = kv
            .get("model")
            .filter(|s| !s.is_empty())
            .cloned()
            .unwrap_or_else(|| detail_text.to_string());
        return HopEvidence::HCoeff(HCoeffEvidence {
            bad_flag: model_str,
            bad_prob_bound: parse_rat_bound(&bad_str),
            ratio_deficit_bound: parse_rat_bound(&ratio_str),
        });
    }

    if strat_lower.contains("indiff") {
        let kv = extract_bracket_kv(&hop.detail, "indiff[");
        let simulator = kv
            .get("sim")
            .filter(|s| !s.is_empty())
            .cloned()
            .unwrap_or_else(|| "Sim".to_string());
        let low = hop.detail.to_ascii_lowercase().replace(' ', "");
        let sim_isolated = !(low.contains("sim_isolated=false")
            || low.contains("simisolated=false")
            || low.contains("secretescape"));
        return HopEvidence::Indiff(IndiffEvidence {
            construction: hop.from_game.clone(),
            ideal_primitive: hop.to_game.clone(),
            simulator,
            sim_isolated,
            dist_bound: loss.clone(),
        });
    }

    if strat_lower == "agm"
        || strat_lower.starts_with("agm_")
        || strat_lower == "ggm"
        || strat_lower.starts_with("ggm_")
    {
        let kv = extract_bracket_kv(&hop.detail, "agm[");
        let field_bits = kv
            .get("bits")
            .and_then(|s| s.parse::<u64>().ok())
            .filter(|&v| v > 0)
            .unwrap_or(256);
        let poly_degree = kv
            .get("deg")
            .and_then(|s| s.parse::<u64>().ok())
            .filter(|&v| v > 0)
            .unwrap_or(1);
        let group_name = kv
            .get("scheme")
            .filter(|s| !s.is_empty())
            .cloned()
            .unwrap_or_else(|| "G".to_string());
        let assumption_name = extract_assumption_name(hop, item);
        assumptions_out.insert(assumption_name.clone());
        return HopEvidence::Agm(AgmEvidence {
            group_name,
            assumption_name,
            poly_degree,
            field_bits,
            extract_bound: loss.clone(),
            quantum_threat: is_quantum_threat_item(item, ir),
        });
    }

    if strat_lower.contains("o2h")
        || strat_lower.contains("qrom")
        || strat_lower.contains("quantum_ro")
    {
        return build_qrom_o2h(hop, loss);
    }

    if strat_lower.contains("bad")
        || strat_lower.contains("failure")
        || strat_lower.contains("collision")
        || strat_lower.contains("upto")
        || strat_lower.contains("up_to")
    {
        return build_bad_event(hop, loss);
    }

    if strat_lower.contains("stat")
        || strat_lower.contains("tvd")
        || strat_lower.contains("leftover")
        || strat_lower.contains("lhl")
        || strat_lower.contains("entropy")
        || strat_lower.contains("schwartz")
        || strat_lower.contains("birthday")
    {
        return build_statistical(hop, loss);
    }

    if strat_lower.contains("fork")
        || strat_lower.contains("rewinding")
        || strat_lower.contains("special_sound")
    {
        if item.is_some_and(|i| !i.assuming.is_empty()) {
            return build_reduction(hop, loss, item, assumptions_out);
        }
        return HopEvidence::Statistical(StatisticalEvidence {
            method: StatMethod::Custom("tree_forking".to_string()),
            detail: detail_text.to_string(),
            distance_max: loss.clone(),
        });
    }

    if strat_lower.contains("lean") {
        return HopEvidence::LeanWitness(LeanWitnessEvidence {
            theorem_name: detail_text.to_string(),
            axioms: allowed_axioms_vec(),
        });
    }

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
        return build_reduction(hop, loss, item, assumptions_out);
    }

    if let Some(trace) = &hop.proof_trace {
        return convert_rewrite_trace(trace, detail_text);
    }

    // Check if the hop cites a canonical rewrite rule ID directly in detail/strategy.
    if loss.is_zero() {
        if let Some(rule_id) =
            find_registered_rule_in_text(&hop.detail).or_else(|| find_registered_rule_in_text(&hop.strategy))
        {
            if let Some(rule) = lookup_rule(&rule_id) {
                return HopEvidence::CryptoExprEquiv {
                    lhs: rule.lhs,
                    rhs: rule.rhs,
                    steps: vec![CryptoExprStep {
                        rule_id,
                        dir: RewriteDir::Forward,
                        path: ExprPath::Here,
                    }],
                    reversed: false,
                };
            }
        }
    }

    // Spec 14 PRF-16: Never fabricate a synthetic `LeanWitness` when a rewrite hop has no
    // replayable trace and no registered rule ID; emit an explicit `Admit` so L3 rejects it.
    if loss.is_zero() {
        HopEvidence::Admit {
            reason: format!("unverified zero-loss hop without replayable trace: {detail_text}"),
        }
    } else {
        HopEvidence::Statistical(StatisticalEvidence {
            method: StatMethod::Custom(non_empty_detail(hop, "equiv").to_string()),
            detail: detail_text.to_string(),
            distance_max: loss.clone(),
        })
    }
}

fn build_bad_event(hop: &HopVerification, loss: &RatBound) -> HopEvidence {
    let flag = non_empty_detail(hop, "bad_event").to_string();
    let low = hop.detail.to_ascii_lowercase().replace(' ', "");
    let identical_outside = !(low.contains("identicaloutside=false")
        || low.contains("identical_outside=false")
        || low.contains("diff_outside"));
    HopEvidence::BadEvent(BadEventEvidence {
        bad_flag: flag,
        identical_outside,
        pr_bad_bound: loss.clone(),
    })
}

fn build_statistical(hop: &HopVerification, loss: &RatBound) -> HopEvidence {
    HopEvidence::Statistical(StatisticalEvidence {
        method: infer_stat_method(hop),
        detail: non_empty_detail(hop, "statistical").to_string(),
        distance_max: loss.clone(),
    })
}

fn convert_reduction_endpoint_trace(
    trace: &ReductionEndpointTraceIR,
) -> ReductionEndpointTrace {
    let lhs = convert_expr(&trace.lhs);
    let rhs = convert_expr(&trace.rhs);
    let mut steps = Vec::with_capacity(trace.steps.len());
    for st in &trace.steps {
        let bridge_dir = BridgeRewriteDir::from_str(&st.direction);
        let dir = match bridge_dir {
            BridgeRewriteDir::Forward => RewriteDir::Forward,
            BridgeRewriteDir::Backward => RewriteDir::Backward,
        };
        let before_deep = sexp_to_deep_crypto_expr(&st.before);
        let after_deep = sexp_to_deep_crypto_expr(&st.after);
        let before_ce = convert_expr(&before_deep);
        let indices = find_rewrite_path(&st.rule_id, bridge_dir, &before_deep, &after_deep)
            .unwrap_or_default();
        let path = ExprPath::from_indices(&indices, &before_ce).unwrap_or(ExprPath::Here);
        steps.push(CryptoExprStep {
            rule_id: st.rule_id.clone(),
            dir,
            path,
        });
    }
    if trace.reversed {
        ReductionEndpointTrace {
            lhs: rhs,
            rhs: lhs,
            steps,
        }
    } else {
        ReductionEndpointTrace { lhs, rhs, steps }
    }
}

fn build_reduction(
    hop: &HopVerification,
    loss: &RatBound,
    item: Option<&TheoremItem>,
    assumptions_out: &mut BTreeSet<String>,
) -> HopEvidence {
    let assumption_name = extract_assumption_name(hop, item);
    if !assumption_name.trim().is_empty() {
        assumptions_out.insert(assumption_name.clone());
    }
    let adversary_name = format!("B_{}", sanitize_ident(&assumption_name));
    let advantage_factor = infer_advantage_factor(&hop.loss_expr);
    let real_endpoint_trace = hop
        .reduction_real_trace
        .as_ref()
        .map(convert_reduction_endpoint_trace);
    let ideal_endpoint_trace = hop
        .reduction_ideal_trace
        .as_ref()
        .map(convert_reduction_endpoint_trace);
    HopEvidence::Reduction(ReductionEvidence {
        assumption_name,
        adversary_name,
        advantage_factor,
        reduction_loss_term: loss.clone(),
        real_endpoint_trace,
        ideal_endpoint_trace,
    })
}

fn build_qrom_o2h(hop: &HopVerification, loss: &RatBound) -> HopEvidence {
    HopEvidence::QromO2h(QromO2hEvidence {
        variant: infer_o2h_variant(hop),
        query_count: infer_o2h_query_count(hop),
        detail: non_empty_detail(hop, "qrom_o2h").to_string(),
        extract_bound: loss.clone(),
    })
}

fn find_theorem_claim_endpoints_v1(
    items: &[Spanned<TopDecl>],
    target_name: &str,
) -> Option<(String, String, bool)> {
    for item in items {
        match &item.node {
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                if let Some(found) = find_theorem_claim_endpoints_v1(body, target_name) {
                    return Some(found);
                }
            }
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

fn try_emit_theorem_certcheck_v1(
    ir: &TypedIr,
    thm: &TheoremProofReport,
    protocol_name: &str,
    rigor_level: RigorLevel,
    strict_l3: bool,
) -> Result<Vec<ProofCertificateV1>, String> {
    let mut certs = Vec::new();
    let item = ir.theorem_items.iter().find(|t| t.name == thm.theorem_name);
    let typed_ir_blake3 = canonical_typed_ir_blake3(ir, Some(thm));
    let claimed_bound = parse_rat_bound(&thm.claimed_bound);

    // Group hops by proof case so multi-case UC/simulation proofs emit one contiguous
    // chain per case (mirroring `emit.rs`).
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
    let claim_endpoints = find_theorem_claim_endpoints_v1(&ir.ast.items, &thm.theorem_name);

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

        let mut hops: Vec<HopProof> = Vec::with_capacity(case_hops.len());
        for h in &case_hops {
            let loss = parse_rat_bound(&h.loss_expr);
            let evidence = convert_hop_evidence(h, &loss, item, ir, &mut declared_assumptions);
            hops.push(HopProof {
                from_game: h.from_game.clone(),
                to_game: h.to_game.clone(),
                loss,
                evidence,
            });
        }

        if case_idx == 0 && extra_admits > 0 && (strict_l3 || ir.level == Level::L3) {
            for extra in 0..extra_admits {
                let from = hops
                    .last()
                    .map(|h| h.to_game.clone())
                    .unwrap_or_else(|| format!("G_open_{extra}"));
                hops.push(HopProof {
                    from_game: from,
                    to_game: format!("G_target_{extra}"),
                    loss: RatBound::zero(),
                    evidence: HopEvidence::Admit {
                        reason: "unlogged admit".to_string(),
                    },
                });
            }
        }

        // Spec 14 PRF-01 / PRF-16 & Spec 17 R3-PRV-02: Bind `claim_start`/`claim_end` to
        // `claim: LHS === RHS` (or `~=_c`/`~=_s`) whenever present so an unanchored chain
        // like `Real ~> Real` for `claim: Real === Ideal` is rejected by `check_certificate`.
        let (claim_start, claim_end) = match (&claim_endpoints, hops.first(), hops.last()) {
            (Some((lhs, rhs, _)), Some(_), Some(_))
                if !lhs.trim().is_empty() && !rhs.trim().is_empty() =>
            {
                (lhs.clone(), rhs.clone())
            }
            (_, Some(first), Some(last)) => (first.from_game.clone(), last.to_game.clone()),
            (Some((lhs, rhs, true)), None, None) => {
                if lhs.trim().is_empty() || thm.admit_count > 0 {
                    return Err(format!(
                        "unproved theorem cannot emit certificate: '{}'",
                        thm.theorem_name
                    ));
                }
                (lhs.clone(), rhs.clone())
            }
            _ => {
                return Err(format!(
                    "unproved theorem cannot emit certificate: '{}' has empty proof with non-identical endpoints",
                    thm.theorem_name
                ));
            }
        };

        let theorem_name = if multi_case {
            format!("{}__{}", thm.theorem_name, sanitize_ident(&case_name))
        } else {
            thm.theorem_name.clone()
        };

        let mut cert = ProofCertificateV1 {
            schema_version: 1,
            rigor_level,
            protocol_name: protocol_name.to_string(),
            theorem_name,
            typed_ir_blake3: typed_ir_blake3.clone(),
            proof_pure_digest: String::new(),
            claim_start,
            claim_end,
            declared_assumptions: declared_assumptions.into_iter().collect(),
            claimed_bound: claimed_bound.clone(),
            hops,
            axioms: allowed_axioms_vec(),
            lrat_proofs: Vec::new(),
        };
        cert.seal_pure_digest();
        certs.push(cert);
    }

    Ok(certs)
}

/// Fallible V1 certificate emitter (Spec 14 PRF-01 / PRF-16): returns `Err(...)` whenever any
/// theorem has an empty proof with non-identical endpoints instead of synthesizing `G0 == G0`.
pub fn try_emit_certcheck_v1(
    ir: &TypedIr,
    report: &ProverReport,
    strict_l3: bool,
) -> Result<Vec<ProofCertificateV1>, String> {
    let mut certs = Vec::new();
    let rigor_level = convert_level(ir.level);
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
        certs.extend(try_emit_theorem_certcheck_v1(
            ir,
            thm,
            &protocol_name,
            rigor_level,
            strict_l3,
        )?);
    }

    Ok(certs)
}

/// Emit canonical `ProofCertificateV1` structs for all theorems in `report`, returning both
/// the emitted certificates and `(theorem_name, error)` for any theorem whose certificate
/// could not be synthesized (W1-P2-28: callers must NEVER silently swallow failed theorems).
pub fn emit_certcheck_v1_with_errors(
    ir: &TypedIr,
    report: &ProverReport,
    strict_l3: bool,
) -> (Vec<ProofCertificateV1>, Vec<(String, String)>) {
    let mut certs = Vec::new();
    let mut errors = Vec::new();
    let rigor_level = convert_level(ir.level);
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
        match try_emit_theorem_certcheck_v1(ir, thm, &protocol_name, rigor_level, strict_l3) {
            Ok(thm_certs) => certs.extend(thm_certs),
            Err(err) => errors.push((thm.theorem_name.clone(), err)),
        }
    }

    (certs, errors)
}

/// Convert ProofOven's `(TypedIr, ProverReport)` into canonical `ProofCertificateV1` structs
/// verifiable directly by `proofoven_certcheck::check_certificate` AND `emit_lean_from_cert_v1`.
/// Unproved theorems with empty proofs and non-identical endpoints are NEVER synthesized into
/// vacuous `G0 == G0` certificates (Spec 14 PRF-01 / PRF-16).
pub fn emit_certcheck_v1(
    ir: &TypedIr,
    report: &ProverReport,
    strict_l3: bool,
) -> Vec<ProofCertificateV1> {
    emit_certcheck_v1_with_errors(ir, report, strict_l3).0
}

// ============================================================================
// 4. `emit_lean_from_cert_v1`: Canonical `ProofCertificateV1` -> Lean 4 Module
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

fn lean_stat_method(m: &StatMethod) -> String {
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

fn lean_o2h_variant(v: O2hVariant) -> &'static str {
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

/// Emit Lean `CryptoExpr.CryptoExprStep` list from a `ProofCertificateV1` rewrite step list.
/// Also returns a Lean `Bool` expression checking binder freshness for every step.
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

fn lean_opt_reduction_endpoint_trace(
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

/// Emit Lean `HopEvidence` expression AND an accompanying Lean `Bool` expression checking
/// all fine-grained L3 certificate invariants (`proofoven-certcheck` parity checks).
fn lean_hop_evidence_and_extra(
    evidence: &HopEvidence,
    hop_loss: &RatBound,
    declared_assumptions_ident: &str,
) -> (String, String) {
    match evidence {
        HopEvidence::CryptoExprEquiv {
            lhs,
            rhs,
            steps,
            reversed,
        } => {
            let (start_expr, end_expr) = if *reversed { (rhs, lhs) } else { (lhs, rhs) };
            let (steps_lit, fresh_check) = lean_crypto_expr_steps(start_expr, end_expr, steps);
            let ev_lean = if *reversed {
                format!(
                    ".cryptoExprEquiv {} {} {steps_lit} true",
                    lean_crypto_expr(lhs),
                    lean_crypto_expr(rhs)
                )
            } else {
                format!(
                    ".cryptoExprEquiv {} {} {steps_lit}",
                    lean_crypto_expr(lhs),
                    lean_crypto_expr(rhs)
                )
            };
            let extra = format!(
                "(isZeroRatBound ({}) && {fresh_check})",
                lean_rat_bound(hop_loss)
            );
            (ev_lean, extra)
        }
        HopEvidence::LegacyRewriteEquiv { lhs, rhs, steps } => {
            let st_lits = steps
                .iter()
                .map(|s| {
                    format!(
                        "{{ ruleId := {}, direction := {}, beforeExp := {}, afterExp := {} }}",
                        lean_string(&s.rule_id),
                        lean_string(&s.direction),
                        lean_string(&s.before_exp),
                        lean_string(&s.after_exp)
                    )
                })
                .collect::<Vec<_>>()
                .join(", ");
            let ev_lean = format!(
                ".rewriteEquiv {} {} [{st_lits}]",
                lean_string(lhs),
                lean_string(rhs)
            );
            // Already rejected by `checkCryptoExprHopChain`'s `isZeroTcb`, reinforced here.
            (ev_lean, "false".to_string())
        }
        HopEvidence::BadEvent(ev) => {
            let ev_lean = format!(
                ".badEvent {{ badFlag := {}, identicalOutside := {}, prBadBound := {} }}",
                lean_string(&ev.bad_flag),
                ev.identical_outside,
                lean_rat_bound(&ev.pr_bad_bound)
            );
            let extra = format!("(!isBlank {})", lean_string(&ev.bad_flag));
            (ev_lean, extra)
        }
        HopEvidence::Statistical(ev) => {
            let ev_lean = format!(
                ".statistical {{ method := {}, distanceMax := {}, detail := {} }}",
                lean_stat_method(&ev.method),
                lean_rat_bound(&ev.distance_max),
                lean_string(&ev.detail)
            );
            let method_extra = match &ev.method {
                StatMethod::Custom(name) => format!("(!isBlank {})", lean_string(name)),
                _ => "true".to_string(),
            };
            let extra = format!("({method_extra} && !isBlank {})", lean_string(&ev.detail));
            (ev_lean, extra)
        }
        HopEvidence::Reduction(ev) => {
            let (real_tr_lean, real_fresh) =
                lean_opt_reduction_endpoint_trace(ev.real_endpoint_trace.as_ref());
            let (ideal_tr_lean, ideal_fresh) =
                lean_opt_reduction_endpoint_trace(ev.ideal_endpoint_trace.as_ref());
            let ev_lean = format!(
                ".assumptionReduction {{ assumptionName := {}, adversaryName := {}, advantageFactor := {}, reductionLossTerm := {}, realEndpointTrace := {real_tr_lean}, idealEndpointTrace := {ideal_tr_lean} }}",
                lean_string(&ev.assumption_name),
                lean_string(&ev.adversary_name),
                lean_non_neg_rat(&ev.advantage_factor),
                lean_rat_bound(&ev.reduction_loss_term)
            );
            let extra = format!(
                "(!isBlank {} && !isBlank {} && ({declared_assumptions_ident}).contains {} && {real_fresh} && {ideal_fresh})",
                lean_string(&ev.assumption_name),
                lean_string(&ev.adversary_name),
                lean_string(&ev.assumption_name)
            );
            (ev_lean, extra)
        }
        HopEvidence::QromO2h(ev) => {
            let ev_lean = format!(
                ".qromO2h {{ variant := {}, queryCount := {}, extractBound := {}, detail := {} }}",
                lean_o2h_variant(ev.variant),
                ev.query_count,
                lean_rat_bound(&ev.extract_bound),
                lean_string(&ev.detail)
            );
            let extra = format!("(!isBlank {})", lean_string(&ev.detail));
            (ev_lean, extra)
        }
        HopEvidence::HCoeff(ev) => {
            let bad_lean = lean_rat_bound(&ev.bad_prob_bound);
            let ratio_lean = lean_rat_bound(&ev.ratio_deficit_bound);
            let total_expr = format!("(RatBound.add ({bad_lean}) ({ratio_lean}))");
            let ev_lean = format!(
                ".hCoeff {{ badTranscriptBound := {bad_lean}, goodRatioDeficit := {ratio_lean}, totalBound := {total_expr}, transcriptModel := {} }}",
                lean_string(&ev.bad_flag)
            );
            // Enforce non-blank bad_flag AND non-vacuous total.constPart < 1 (`!(1 ≤ constPart)`).
            let extra = format!(
                "(!isBlank {} && !(NonNegRat.one.leBool ({total_expr}).constPart))",
                lean_string(&ev.bad_flag)
            );
            (ev_lean, extra)
        }
        HopEvidence::Indiff(ev) => {
            let ev_lean = format!(
                ".indiff {{ simulatorName := {}, queryBudget := 1, capacityBits := 256, indiffBound := {} }}",
                lean_string(&ev.simulator),
                lean_rat_bound(&ev.dist_bound)
            );
            let extra = format!(
                "(!isBlank {} && !isBlank {} && !isBlank {} && {} && !isUnchoppedMerkleDamgard {})",
                lean_string(&ev.construction),
                lean_string(&ev.ideal_primitive),
                lean_string(&ev.simulator),
                ev.sim_isolated,
                lean_string(&ev.construction)
            );
            (ev_lean, extra)
        }
        HopEvidence::Agm(ev) => {
            let ev_lean = format!(
                ".agm {{ groupOrderBits := {}, polyDegree := {}, numGroupInputs := 1, extractionBound := {}, schemeTag := {} }}",
                ev.field_bits,
                ev.poly_degree,
                lean_rat_bound(&ev.extract_bound),
                lean_string(&ev.group_name)
            );
            let extra = format!(
                "(!isBlank {} && !isBlank {} && decide ({} ≥ 128) && !({} && !isPqHybridAssumption {} {declared_assumptions_ident}))",
                lean_string(&ev.group_name),
                lean_string(&ev.assumption_name),
                ev.field_bits,
                ev.quantum_threat,
                lean_string(&ev.assumption_name)
            );
            (ev_lean, extra)
        }
        HopEvidence::LeanWitness(ev) => {
            let ev_lean = format!(".leanWitness {}", lean_string(&ev.theorem_name));
            let extra = format!(
                "(!isBlank {} && ({}).all isAllowedAxiom)",
                lean_string(&ev.theorem_name),
                lean_string_list(&ev.axioms)
            );
            (ev_lean, extra)
        }
        HopEvidence::LratUnsat { cnf, steps } => {
            let cnf_lit = lean_cnf_formula(cnf);
            let steps_lit = lean_lrat_steps(steps);
            let ev_lean = format!(".cryptanalyticLrat {cnf_lit} {steps_lit}");
            // DEEP-SLV-01: unlinked V1 LratUnsat hop fails closed in both Rust and Lean.
            (ev_lean, "false".to_string())
        }
        HopEvidence::HybridLift { count_expr, inner } => {
            let (inner_lean, inner_extra) =
                lean_hop_evidence_and_extra(inner, hop_loss, declared_assumptions_ident);
            let ev_lean = format!(".hybridLift {} ({inner_lean})", lean_string(count_expr));
            let extra = format!("(!isBlank {} && {inner_extra})", lean_string(count_expr));
            (ev_lean, extra)
        }
        HopEvidence::CaseSplit { branches } => {
            if branches.is_empty() {
                (
                    ".admitHop \"empty CaseSplit\"".to_string(),
                    "false".to_string(),
                )
            } else {
                let mut branch_leans = Vec::with_capacity(branches.len());
                let mut branch_extras = Vec::with_capacity(branches.len());
                let loss_lit = lean_rat_bound(hop_loss);
                for br in branches {
                    let (b_lean, b_extra) =
                        lean_hop_evidence_and_extra(br, hop_loss, declared_assumptions_ident);
                    branch_leans.push(b_lean.clone());
                    branch_extras.push(format!(
                        "(({b_lean} : HopEvidence).isValidFor ({loss_lit}) && ({b_lean} : HopEvidence).isZeroTcb && ({b_lean} : HopEvidence).assumptionsDeclared {declared_assumptions_ident} && {b_extra})"
                    ));
                }
                let primary = branch_leans[0].clone();
                let extra = format!("({})", branch_extras.join(" && "));
                (primary, extra)
            }
        }
        HopEvidence::Admit { reason } => (
            format!(".admitHop {}", lean_string(reason)),
            "false".to_string(),
        ),
    }
}

fn hop_cert_summary(hop: &HopProof) -> String {
    let from = lean_string(&hop.from_game);
    let to = lean_string(&hop.to_game);
    match &hop.evidence {
        HopEvidence::Admit { reason } => {
            format!(".admitHop {from} {to} {} .zero", lean_string(reason))
        }
        HopEvidence::HybridLift { count_expr, inner } => {
            let dummy = HopProof {
                from_game: hop.from_game.clone(),
                to_game: hop.to_game.clone(),
                loss: hop.loss.clone(),
                evidence: (**inner).clone(),
            };
            format!(
                ".hybridLift {from} {to} (.var {}) ({})",
                lean_string(count_expr),
                hop_cert_summary(&dummy)
            )
        }
        HopEvidence::BadEvent(ev) => {
            format!(".badEvent {from} {to} {} .zero", lean_string(&ev.bad_flag))
        }
        HopEvidence::Statistical(ev) => {
            format!(".statistical {from} {to} {} .zero", lean_string(&ev.detail))
        }
        HopEvidence::Reduction(ev) => {
            format!(
                ".assumptionReduction {from} {to} {} (.const 1)",
                lean_string(&ev.assumption_name)
            )
        }
        HopEvidence::QromO2h(ev) => {
            format!(".qromO2h {from} {to} {} .zero", lean_string(&ev.detail))
        }
        HopEvidence::LeanWitness(ev) => {
            format!(
                ".leanEscape {from} {to} {}",
                lean_string(&ev.theorem_name)
            )
        }
        _ => format!(".eggEquiv {from} {to} []"),
    }
}

/// Emit a complete, compiling Lean 4 `HopProof.lean` / `CryptoExpr.lean` verification module
/// directly from a canonical `ProofCertificateV1`.
///
/// The emitted module mirrors `proofoven_certcheck::check_certificate` 1-to-1 so that the
/// exact same `ProofCertificateV1` can be verified simultaneously by pure-Rust
/// `proofoven-certcheck` AND live `lake env lean`.
pub fn emit_lean_from_cert_v1(cert: &ProofCertificateV1) -> String {
    let mod_seg = sanitize_module_name(&format!("{}_{}", cert.protocol_name, cert.theorem_name));
    let module_ns = format!("ProofOven.Cert.V1.{mod_seg}");
    let expected_pure = cert.compute_pure_digest();

    let mut hop_proof_lits = Vec::with_capacity(cert.hops.len());
    let mut hop_extra_checks = Vec::with_capacity(cert.hops.len());
    let mut hop_cert_lits = Vec::with_capacity(cert.hops.len());

    for hop in &cert.hops {
        let (ev_lean, extra) =
            lean_hop_evidence_and_extra(&hop.evidence, &hop.loss, "certDeclaredAssumptions");
        hop_proof_lits.push(format!(
            "{{ fromGame := {}, toGame := {}, loss := {}, evidence := {} }}",
            lean_string(&hop.from_game),
            lean_string(&hop.to_game),
            lean_rat_bound(&hop.loss),
            ev_lean
        ));
        hop_extra_checks.push(extra);
        hop_cert_lits.push(hop_cert_summary(hop));
    }

    let hops_block = if hop_proof_lits.is_empty() {
        "[]".to_string()
    } else {
        format!("[\n    {}\n  ]", hop_proof_lits.join(",\n    "))
    };
    let hop_certs_block = if hop_cert_lits.is_empty() {
        "[]".to_string()
    } else {
        format!("[\n    {}\n  ]", hop_cert_lits.join(",\n    "))
    };
    let extra_hops_expr = if hop_extra_checks.is_empty() {
        "true".to_string()
    } else {
        hop_extra_checks.join(" &&\n  ")
    };

    let attached_lrat_expr = if cert.lrat_proofs.is_empty() {
        "true".to_string()
    } else {
        cert.lrat_proofs
            .iter()
            .map(|p| {
                let cnf_lit = lean_cnf_formula(&p.cnf);
                let steps_lit = lean_lrat_steps(&p.steps);
                format!(
                    "(({cnf_lit}).all (fun c => c.all (fun l => l != (0 : Int))) && ProofOven.Kernel.Lrat.checkLrat {cnf_lit} {steps_lit})"
                )
            })
            .collect::<Vec<_>>()
            .join(" &&\n  ")
    };

    let mut out = String::new();
    out.push_str("/-\n");
    out.push_str(&format!("  Generated by proofoven-lean-bridge::emit_lean_from_cert_v1 ({module_ns})\n"));
    out.push_str("  1-to-1 Live Lean 4 <-> proofoven-certcheck Differential Oracle Module\n");
    out.push_str("-/\n\n");
    out.push_str("import Lean\n");
    out.push_str("import ProofOven.Kernel\n\n");
    out.push_str("open ProofOven.Kernel\n\n");
    out.push_str(&format!("namespace {module_ns}\n\n"));

    // Pure-Init Lean 4 helper predicates matching `proofoven-certcheck` 1-to-1.
    out.push_str(
        r#"private def isUnicodeWhitespace (c : Char) : Bool :=
  let n := c.toNat
  c == ' ' || c == '\t' || c == '\n' || c == '\r' ||
  n == 0x000B || n == 0x000C || n == 0x0085 || n == 0x00A0 ||
  n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 ||
  n == 0x2029 || n == 0x202F || n == 0x205F || n == 0x3000

private def isBlank (s : String) : Bool :=
  s.data.all isUnicodeWhitespace

private def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

private def isValidBlake3Hex (s : String) : Bool :=
  s.data.length == 64 && s.data.all isLowerHexChar

private def isAllowedAxiom (ax : String) : Bool :=
  ax == "propext" || ax == "Classical.choice" || ax == "Quot.sound"

private def isZeroRatBound (b : RatBound) : Bool :=
  b.constPart.num == 0 && b.symTerms.all (fun p => p.2.num == 0)

private def lastToGame : List HopProof → Option String
  | [] => none
  | [h] => some h.toGame
  | _ :: rest => lastToGame rest

private def checkEndpoints (startGame endGame : String) (hops : List HopProof) : Bool :=
  match hops with
  | [] => startGame == endGame
  | h :: _ => (h.fromGame == startGame) && (lastToGame hops == some endGame)

private def toLowerAsciiChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

private def isAsciiAlphaNum (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

private def startsWithChars : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | h :: hs, n :: ns => (h == n) && startsWithChars hs ns

private def containsChars : List Char → List Char → Bool
  | hay, needle =>
      if startsWithChars hay needle then true
      else match hay with
           | [] => false
           | _ :: rest => containsChars rest needle

private def containsSub (hay needle : String) : Bool :=
  containsChars (hay.data.map toLowerAsciiChar) (needle.data.map toLowerAsciiChar)

private def normAlphaNumLowerChars (s : String) : List Char :=
  (s.data.filter isAsciiAlphaNum).map toLowerAsciiChar

private def isUnchoppedMerkleDamgard (construction : String) : Bool :=
  let norm := normAlphaNumLowerChars construction
  let isMd := norm == "md".data || containsChars norm "merkledamgard".data
  let hasMit := containsChars norm "chop".data || containsChars norm "prefixfree".data ||
                containsChars norm "hmac".data || containsChars norm "nmac".data ||
                containsChars norm "widepipe".data
  isMd && !hasMit

private def isPqFamilyBase (base : List Char) : Bool :=
  let s := String.mk base
  s == "mlwe" || s == "rlwe" || s == "lwe" || s == "msis" || s == "sis" || s == "ringsis" ||
  s == "mlkem" || s == "mlkem512" || s == "mlkem768" || s == "mlkem1024" ||
  s == "kyber" || s == "kyber512" || s == "kyber768" || s == "kyber1024" ||
  s == "mldsa" || s == "mldsa44" || s == "mldsa65" || s == "mldsa87" ||
  s == "dilithium" || s == "dilithium2" || s == "dilithium3" || s == "dilithium5" ||
  s == "slhdsa" || s == "slhdsa128" || s == "slhdsa192" || s == "slhdsa256" ||
  s == "sphincs" || s == "ntru" || s == "ntcf" || s == "latticetlp" ||
  s == "pqtlp" || s == "lweltp" || s == "mlweltp" || s == "fndsa" || s == "falcon"

private def splitTopLevelPipeAux : List Char → Nat → List Char → List (List Char) → Option (List (List Char))
  | [], depth, cur, acc =>
      if depth != 0 then none
      else some (acc ++ [cur.reverse])
  | ch :: rest, depth, cur, acc =>
      if ch == '(' || ch == '[' || ch == '{' then
        splitTopLevelPipeAux rest (depth + 1) (ch :: cur) acc
      else if ch == ')' || ch == ']' || ch == '}' then
        if depth == 0 then none
        else splitTopLevelPipeAux rest (depth - 1) (ch :: cur) acc
      else if ch == '|' && depth == 0 then
        splitTopLevelPipeAux rest 0 [] (acc ++ [cur.reverse])
      else
        splitTopLevelPipeAux rest depth (ch :: cur) acc

private def takeBeforeParen : List Char → List Char
  | [] => []
  | '(' :: _ => []
  | c :: cs => c :: takeBeforeParen cs

private def stripStdAssumpPrefix (cs : List Char) : List Char :=
  let pref := "std.assump.".data
  if startsWithChars cs pref then cs.drop pref.length else cs

private def normDisjunctBase (cs : List Char) : List Char :=
  let trimmed := cs.dropWhile (fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r')
  let lc := trimmed.map toLowerAsciiChar
  let noPrefix := stripStdAssumpPrefix lc
  let beforeParen := takeBeforeParen noPrefix
  (beforeParen.filter isAsciiAlphaNum).map toLowerAsciiChar

private def isPqHybridStr (s : String) : Bool :=
  match splitTopLevelPipeAux s.data 0 [] [] with
  | none => false
  | some parts =>
      if parts.length < 2 then false
      else
        let bases := parts.map normDisjunctBase
        if bases.any List.isEmpty then false
        else bases.any isPqFamilyBase

private def declGuardsAssumptionAsPqHybrid (decl target : String) : Bool :=
  let t := normDisjunctBase target.data
  match splitTopLevelPipeAux decl.data 0 [] [] with
  | none => false
  | some parts =>
      if parts.length < 2 then false
      else
        let bases := parts.map normDisjunctBase
        if bases.any List.isEmpty then false
        else
          bases.contains t && bases.any (fun b => b != t && isPqFamilyBase b)

private def isPqHybridAssumption (assump : String) (declared : List String) : Bool :=
  isPqHybridStr assump || declared.any (fun d => declGuardsAssumptionAsPqHybrid d assump)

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

"#,
    );

    out.push_str(&format!(
        "def certMeta : ProofCertificateV1 String := {{\n\
           schemaVersion       := {}\n\
           protocolBlake3      := {}\n\
           scenarioId          := {}\n\
           rigorLevel          := {}\n\
           targetClaim         := .gameIndist\n\
           declaredAssumptions := {}\n\
           hops                := {hop_certs_block}\n\
           finalBoundAst       := .zero\n\
           axiomPolicy         := .strictClassical\n\
         }}\n\n\
         def certProtocolName : String := {}\n\
         def certTheoremName : String := {}\n\
         def certClaimStart : String := {}\n\
         def certClaimEnd : String := {}\n\
         def certTypedIrBlake3 : String := {}\n\
         def certClaimedPureDigest : String := {}\n\
         def certExpectedPureDigest : String := {}\n\
         def certAxioms : List String := {}\n\
         def certDeclaredAssumptions : List String := {}\n\
         def certClaimed : RatBound := {}\n\
         def certHops : List HopProof := {hops_block}\n\n",
        cert.schema_version,
        lean_string(&cert.typed_ir_blake3),
        lean_string(&cert.theorem_name),
        lean_rigor_level(cert.rigor_level),
        lean_string_list(&cert.declared_assumptions),
        lean_string(&cert.protocol_name),
        lean_string(&cert.theorem_name),
        lean_string(&cert.claim_start),
        lean_string(&cert.claim_end),
        lean_string(&cert.typed_ir_blake3),
        lean_string(&cert.proof_pure_digest),
        lean_string(&expected_pure),
        lean_string_list(&cert.axioms),
        lean_string_list(&cert.declared_assumptions),
        lean_rat_bound(&cert.claimed_bound),
    ));

    out.push_str(&format!(
        "def certExtraChecks : Bool :=\n\
           (!isBlank certProtocolName) &&\n\
           (!isBlank certTheoremName) &&\n\
           (!isBlank certClaimStart) &&\n\
           (!isBlank certClaimEnd) &&\n\
           isValidBlake3Hex certTypedIrBlake3 &&\n\
           isValidBlake3Hex certClaimedPureDigest &&\n\
           (certClaimedPureDigest == certExpectedPureDigest) &&\n\
           certAxioms.all isAllowedAxiom &&\n\
           checkEndpoints certClaimStart certClaimEnd certHops &&\n\
           certHops.all (fun h => h.evidence.assumptionsDeclared certDeclaredAssumptions) &&\n\
           ({extra_hops_expr}) &&\n\
           ({attached_lrat_expr})\n\n"
    ));

    out.push_str(
        "theorem cert_v1_valid :\n\
           certMeta.isStrictL3Valid = true ∧\n\
           checkCryptoExprHopChain certHops certClaimed = true ∧\n\
           certExtraChecks = true := by decide\n\n\
         theorem cert_v1_bound_sound : sumHopLosses certHops ≤ certClaimed := by\n\
           have h := cert_v1_valid.2.1\n\
           unfold checkCryptoExprHopChain at h\n\
           simp only [Bool.and_eq_true] at h\n\
           exact hop_chain_bound_sound certHops certClaimed h.1\n\n\
         #print axioms cert_v1_valid\n\
         #print axioms cert_v1_bound_sound\n\n",
    );

    out.push_str(&format!(
        "open Lean Elab Command in\n\
         #eval show CommandElabM Unit from do\n\
           let env ← getEnv\n\
           let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]\n\
           let thms : List Name := [`{module_ns}.cert_v1_valid, `{module_ns}.cert_v1_bound_sound]\n\
           for thm in thms do\n\
             if !env.contains thm then\n\
               throwError \"E_LEAN_AXIOM_AUDIT_FAIL: missing theorem {{thm}}\"\n\
             let axioms := ((CollectAxioms.collect thm).run env).run {{}} |>.2.axioms\n\
             for ax in axioms do\n\
               if !allowed.contains ax then\n\
                 throwError \"E_LEAN_AXIOM_AUDIT_FAIL: forbidden axiom {{ax}} used by {{thm}}\"\n\n\
         end {module_ns}\n"
    ));

    out
}

// ============================================================================
// 5. 1-to-1 Differential Verifier (`verify_with_certcheck_and_lean`)
// ============================================================================

/// Feed the EXACT same `ProofCertificateV1` to BOTH pure-Rust `proofoven_certcheck`
/// (fail-closed without a [`VerifiedSourceBinding`]) AND live `lake env lean`.
pub fn verify_with_certcheck_and_lean(
    cert: &ProofCertificateV1,
    lean_root: &Path,
) -> Result<DifferentialCertReport, String> {
    verify_with_certcheck_and_lean_bound(cert, lean_root, None)
}

/// Feed the EXACT same `ProofCertificateV1` to BOTH pure-Rust `proofoven_certcheck`
/// (using an optional caller-attested [`VerifiedSourceBinding`]) AND live `lake env lean`,
/// returning a `DifferentialCertReport` and flagging any disagreement with
/// `E_CERTCHECK_LEAN_DIVERGENCE`.
pub fn verify_with_certcheck_and_lean_bound(
    cert: &ProofCertificateV1,
    lean_root: &Path,
    binding: Option<&VerifiedSourceBinding>,
) -> Result<DifferentialCertReport, String> {
    let rust_start = Instant::now();
    let diff_limits = CheckLimits::default();
    let rust_res = match binding {
        Some(b) => check_certificate_with_source_binding(cert, &diff_limits, b),
        None => check_certificate(cert, &diff_limits),
    };
    let rust_elapsed_us = rust_start.elapsed().as_micros() as u64;

    let lean_source = emit_lean_from_cert_v1(cert);
    let mod_name = format!(
        "ProofOven.Cert.V1.{}",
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
            "{E_CERTCHECK_LEAN_DIVERGENCE}: pure-Rust proofoven-certcheck returned rust_ok={rust_ok} while live Lean 4 returned lean_ok={lean_ok} for cert {}",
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
