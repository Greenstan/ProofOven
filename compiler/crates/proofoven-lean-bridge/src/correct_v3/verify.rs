//! Correctness proof method inference, certificate synthesis, and live Lean 4 certification.

use super::lower_scheme::lower_scheme_sym_with_trace;
use super::{CorrectV3Outcome, LeanCorrectV3Result};
use crate::certcheck_v3_slices234::run_and_audit_lean_v3;
use proofoven_certcheck::core_v3_correct::{
    check_correct_cert_v3, check_correct_proof, correct_domains_within_exhaustive_budget,
    emit_lean_v3_correct_module, sanitize_lean_ident, CCKind, CCScheme, CDomain, CExpr,
    CorrectProof, ProofCertificateV3Correct, CORE_V3_CORRECT_KIND, CORE_V3_CORRECT_SCHEMA_VERSION,
};
use proofoven_ir::invert::TraceRule;
use proofoven_ir::schemes::{SchemeInfo, SchemeKind};
use proofoven_ir::TypedIr;
use std::path::Path;

fn find_mod_q(e: &CExpr) -> Option<u64> {
    match e {
        CExpr::ModAdd(_, _, q) | CExpr::ModSub(_, _, q) => Some(*q),
        CExpr::Add(a, b)
        | CExpr::Sub(a, b)
        | CExpr::Mul(a, b)
        | CExpr::Mod(a, b)
        | CExpr::Xor(a, b)
        | CExpr::BitAnd(a, b)
        | CExpr::BitOr(a, b)
        | CExpr::Shl(a, b)
        | CExpr::Shr(a, b)
        | CExpr::Eq(a, b)
        | CExpr::Lt(a, b)
        | CExpr::Le(a, b)
        | CExpr::BAnd(a, b)
        | CExpr::BOr(a, b)
        | CExpr::Pair(a, b)
        | CExpr::ListCons(a, b)
        | CExpr::Index(a, b) => find_mod_q(a).or_else(|| find_mod_q(b)),
        CExpr::Fst(a) | CExpr::Snd(a) | CExpr::Len(a) | CExpr::BNot(a) => find_mod_q(a),
        CExpr::Ite(c, t, f) => find_mod_q(c).or_else(|| find_mod_q(t)).or_else(|| find_mod_q(f)),
        CExpr::LetIn { value, body, .. } => find_mod_q(value).or_else(|| find_mod_q(body)),
        CExpr::MapList { list, body, .. } | CExpr::MapRange { bound: list, body, .. } => {
            find_mod_q(list).or_else(|| find_mod_q(body))
        }
        CExpr::ZipMap { list_a, list_b, body, .. } => find_mod_q(list_a)
            .or_else(|| find_mod_q(list_b))
            .or_else(|| find_mod_q(body)),
        _ => None,
    }
}

fn has_xor_body(e: &CExpr) -> bool {
    match e {
        CExpr::MapList { body, .. } | CExpr::ZipMap { body, .. } => {
            matches!(body.as_ref(), CExpr::Xor(_, _))
        }
        _ => matches!(e, CExpr::Xor(_, _)),
    }
}

fn small_domain_size_capped(d: &CDomain, cap: u64) -> Option<u64> {
    match d {
        CDomain::Nat(n) if *n > 0 && *n <= cap => Some(*n),
        CDomain::Bool if 2 <= cap => Some(2),
        CDomain::Pair(a, b) => {
            let sa = small_domain_size_capped(a, cap)?;
            let sb = small_domain_size_capped(b, cap)?;
            sa.checked_mul(sb).filter(|&p| p <= cap)
        }
        CDomain::ListOf(elem, Some(len)) => {
            let se = small_domain_size_capped(elem, cap)?;
            if se == 1 {
                return (*len <= 10_000).then_some(1);
            }
            let mut acc = 1u64;
            for _ in 0..*len {
                acc = acc.checked_mul(se)?;
                if acc > cap {
                    return None;
                }
            }
            Some(acc)
        }
        _ => None,
    }
}

fn within_lean_fast_exhaustive_budget(core: &CCScheme) -> bool {
    const LEAN_FAST_EXHAUSTIVE_PAIRS: u64 = 1_024;
    let Some(ks) = small_domain_size_capped(&core.key_domain, LEAN_FAST_EXHAUSTIVE_PAIRS) else {
        return false;
    };
    let Some(ms) = small_domain_size_capped(&core.msg_domain, LEAN_FAST_EXHAUSTIVE_PAIRS) else {
        return false;
    };
    ks.checked_mul(ms)
        .is_some_and(|p| p <= LEAN_FAST_EXHAUSTIVE_PAIRS)
}

fn infer_proof_method(core: &CCScheme) -> CorrectProof {
    // Tiny domains (<= 1,024 pairs, e.g. Z_26 x Z_26 = 676) verify instantaneously by exhaustion
    // in Lean 4. Larger domains such as 1-byte `(Bits(8), Bits(8))` (65,536 pairs, `AUD-KRN-12`)
    // MUST prioritize O(1) algebraic proofs (`XorScalar` / `AddModScalar`) to avoid Lean's
    // 200k-heartbeat `whnf` timeout!
    if within_lean_fast_exhaustive_budget(core) {
        return CorrectProof::Exhaustive;
    }
    let mut algebraic_candidates = Vec::new();
    if let Some(q) = find_mod_q(&core.encrypt.body).or_else(|| find_mod_q(&core.decrypt.body)) {
        algebraic_candidates.push(CorrectProof::AddModScalar(q));
        algebraic_candidates.push(CorrectProof::AddModListScalarKey(q));
        algebraic_candidates.push(CorrectProof::AddModZipKey(q));
    }
    algebraic_candidates.push(CorrectProof::XorScalar);
    algebraic_candidates.push(CorrectProof::XorListScalarKey);
    algebraic_candidates.push(CorrectProof::XorZipKey);
    for cand in algebraic_candidates {
        if check_correct_proof(core, &cand) {
            return cand;
        }
    }
    if correct_domains_within_exhaustive_budget(core) {
        return CorrectProof::Exhaustive;
    }
    let key_scalar_nat = matches!(core.key_domain, CDomain::Nat(_) | CDomain::AnyNat);
    let msg_scalar_nat = matches!(core.msg_domain, CDomain::Nat(_) | CDomain::AnyNat);
    if key_scalar_nat && msg_scalar_nat {
        if let Some(q) = find_mod_q(&core.encrypt.body).or_else(|| find_mod_q(&core.decrypt.body)) {
            return CorrectProof::AddModScalar(q);
        }
        return CorrectProof::XorScalar;
    }
    if key_scalar_nat {
        match core.encrypt.body {
            CExpr::MapList { ref body, .. } => {
                if let CExpr::ModAdd(_, _, q) | CExpr::ModSub(_, _, q) = body.as_ref() {
                    return CorrectProof::AddModListScalarKey(*q);
                }
                return CorrectProof::XorListScalarKey;
            }
            _ => {}
        }
    }
    if let CExpr::ZipMap { ref body, .. } = core.encrypt.body {
        if let CExpr::ModAdd(_, _, q) | CExpr::ModSub(_, _, q) = body.as_ref() {
            return CorrectProof::AddModZipKey(*q);
        }
        if matches!(body.as_ref(), CExpr::Xor(_, _)) {
            return CorrectProof::XorZipKey;
        }
    }
    if let Some(q) = find_mod_q(&core.encrypt.body) {
        if matches!(core.key_domain, CDomain::ListOf(_, Some(_))) {
            return CorrectProof::AddModZipKey(q);
        }
        return CorrectProof::AddModListScalarKey(q);
    }
    if has_xor_body(&core.encrypt.body) {
        match core.key_domain {
            CDomain::ListOf(_, Some(_)) => return CorrectProof::XorZipKey,
            _ => return CorrectProof::XorListScalarKey,
        }
    }
    CorrectProof::Exhaustive
}

pub fn kind_to_cc(kind: SchemeKind) -> Option<CCKind> {
    match kind {
        SchemeKind::SymEnc => Some(CCKind::SymEnc),
        SchemeKind::BlockCipher => Some(CCKind::BlockCipher),
        SchemeKind::Codec => Some(CCKind::Codec),
        _ => None,
    }
}

pub fn synthesize_correct_v3_for_scheme(
    ir: &TypedIr,
    scheme: &SchemeInfo,
) -> Result<CorrectV3Outcome, String> {
    synthesize_correct_v3_for_scheme_with_trace_override(ir, scheme, None)
}

pub(super) fn synthesize_correct_v3_for_scheme_with_trace_override(
    ir: &TypedIr,
    scheme: &SchemeInfo,
    override_steps: Option<&[TraceRule]>,
) -> Result<CorrectV3Outcome, String> {
    let kind = scheme.effective_kind.or_else(|| scheme.declared_kinds.first().copied());
    let Some(kind) = kind else {
        return Err(format!("scheme `{}` has unknown kind", scheme.name));
    };
    let Some(cc_kind) = kind_to_cc(kind) else {
        return Err(format!(
            "scheme `{}` kind `{kind}` has no supported concrete Core correctness domain yet",
            scheme.name
        ));
    };
    let (core, derived_rules) =
        lower_scheme_sym_with_trace(ir, scheme, cc_kind, override_steps)?;
    let proof = if let Some(rules) = derived_rules {
        CorrectProof::Derived { rules }
    } else {
        infer_proof_method(&core)
    };
    let theorem_name = format!("{}_correct", scheme.name);
    let mut cert = ProofCertificateV3Correct {
        schema_version: CORE_V3_CORRECT_SCHEMA_VERSION,
        kind: CORE_V3_CORRECT_KIND.to_string(),
        theorem_name: theorem_name.clone(),
        scheme_name: core.scheme_name.clone(),
        scheme_kind: kind.name().to_string(),
        core_blake3: String::new(),
        core: core.clone(),
        proof: proof.clone(),
    };
    cert.seal_core_blake3();
    let digest = cert.core_blake3.clone();
    let trusted_base = vec![
        format!("Lean 4 kernel (ProofOven.Kernel.CoreV3Correct; proof={})", proof.kind_label()),
        format!(".oven -> CoreV3Correct lowering (blake3:{digest})"),
    ];
    let check = check_correct_cert_v3(&cert);
    if !check.accepted {
        let reason = check
            .error
            .clone()
            .unwrap_or_else(|| "proofoven-certcheck rejected correctness certificate".to_string());
        return Ok(CorrectV3Outcome {
            scheme_name: scheme.qualified_name.clone(),
            theorem_name,
            certificate: Some(cert),
            check: Some(check),
            rust_accepted: false,
            failure_reason: Some(reason),
            proved_statement: None,
            trusted_base,
            counterexample_summary: Some(format!(
                "small-instance/structural correctness counterexample in scheme `{}` ({})",
                scheme.name,
                proof.kind_label()
            )),
        });
    }
    let proved = format!(
        "∀ k ∈ keyDomain, ∀ m ∈ msgDomain: decrypt(k, encrypt(k, m)) = m  [scheme `{}`, obligation `{}`, proof={}, core_blake3={}]",
        scheme.qualified_name,
        theorem_name,
        proof.kind_label(),
        digest
    );
    Ok(CorrectV3Outcome {
        scheme_name: scheme.qualified_name.clone(),
        theorem_name,
        certificate: Some(cert),
        check: Some(check),
        rust_accepted: true,
        failure_reason: None,
        proved_statement: Some(proved),
        trusted_base,
        counterexample_summary: None,
    })
}

pub fn certify_correct_v3_with_lean(
    cert: &ProofCertificateV3Correct,
    lean_root: Option<&Path>,
) -> LeanCorrectV3Result {
    let lean_source = emit_lean_v3_correct_module(cert);
    let expected = sanitize_lean_ident(&cert.theorem_name);
    let tmp_prefix = format!("v3_correct_{expected}");
    let res: crate::certcheck_v3_bridge::LeanV3CertResult = run_and_audit_lean_v3(
        lean_source,
        lean_root,
        &tmp_prefix,
        &expected,
    );
    LeanCorrectV3Result {
        accepted: res.accepted,
        elapsed_ms: res.elapsed_ms,
        axioms: res.axioms,
        forbidden_axioms: res.forbidden_axioms,
        lean_source: res.lean_source,
        stdout: res.stdout,
        stderr: res.stderr,
        error: res.error,
    }
}

pub fn synthesize_correct_v3_for_ir(ir: &TypedIr) -> Vec<(String, Result<CorrectV3Outcome, String>)> {
    let mut out = Vec::new();
    for scheme in &ir.schemes {
        let kind = scheme.effective_kind.or_else(|| scheme.declared_kinds.first().copied());
        if !matches!(
            kind,
            Some(SchemeKind::SymEnc | SchemeKind::BlockCipher | SchemeKind::Codec)
        ) {
            continue;
        }
        let res = synthesize_correct_v3_for_scheme(ir, scheme);
        out.push((scheme.qualified_name.clone(), res));
    }
    out
}
