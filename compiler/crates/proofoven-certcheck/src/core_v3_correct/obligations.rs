//! Proof shape checks, AST resource limits, certificate checker, and strict JSON parser.

use super::digest::compute_correct_cert_v3_blake3;
use super::domain::{
    domain_is_list_nat, domain_list_below, domain_nat_below, domain_nat_only, domain_non_empty,
    exhaustive_check,
};
use super::symbolic::{
    check_derived_rules_for_scheme, compose_derived_fwd, compose_derived_inv, normalize_c_expr,
};
use super::types::{
    CCKind, CCScheme, CDomain, CExpr, CertCheckResultV3Correct, CorrectProof, DerivedRule,
    ProofCertificateV3Correct, CORE_V3_CORRECT_KIND, CORE_V3_CORRECT_SCHEMA_VERSION,
    MAX_CORRECT_EXPR_DEPTH, MAX_CORRECT_EXPR_NODES,
};
use crate::cert::{is_valid_blake3_hex, prescan_strict_json};

// ============================================================================
// 3. Proof Shape Checker
// ============================================================================

fn kind_ok(s: &CCScheme) -> bool {
    matches!(s.kind, CCKind::SymEnc | CCKind::BlockCipher | CCKind::Codec)
}
fn params_ok(s: &CCScheme) -> bool {
    s.encrypt.params == vec!["m".to_string(), "k".to_string()]
        && s.decrypt.params == vec!["c".to_string(), "k".to_string()]
}
fn no_pre(s: &CCScheme) -> bool {
    s.encrypt.precondition.is_none() && s.decrypt.precondition.is_none()
}
fn body_xor(e: &CExpr, a: &CExpr, b: &CExpr) -> bool {
    *e == CExpr::Xor(Box::new(a.clone()), Box::new(b.clone()))
        || *e == CExpr::Xor(Box::new(b.clone()), Box::new(a.clone()))
}
fn body_map_list_xor(e: &CExpr, list_e: &CExpr, a: &CExpr, b: &CExpr) -> bool {
    let body1 = CExpr::Xor(Box::new(a.clone()), Box::new(b.clone()));
    let body2 = CExpr::Xor(Box::new(b.clone()), Box::new(a.clone()));
    *e == CExpr::MapList {
        var: "x".to_string(),
        list: Box::new(list_e.clone()),
        body: Box::new(body1),
    } || *e == CExpr::MapList {
        var: "x".to_string(),
        list: Box::new(list_e.clone()),
        body: Box::new(body2),
    }
}
fn body_zip_map_xor(e: &CExpr, la: &CExpr, lb: &CExpr, a: &CExpr, b: &CExpr) -> bool {
    let body1 = CExpr::Xor(Box::new(a.clone()), Box::new(b.clone()));
    let body2 = CExpr::Xor(Box::new(b.clone()), Box::new(a.clone()));
    *e == CExpr::ZipMap {
        var_a: "x".to_string(),
        var_b: "y".to_string(),
        list_a: Box::new(la.clone()),
        list_b: Box::new(lb.clone()),
        body: Box::new(body1),
    } || *e == CExpr::ZipMap {
        var_a: "x".to_string(),
        var_b: "y".to_string(),
        list_a: Box::new(la.clone()),
        list_b: Box::new(lb.clone()),
        body: Box::new(body2),
    }
}
fn key_list_nat_and_msg_list_nat_same_len(s: &CCScheme) -> bool {
    match (&s.key_domain, &s.msg_domain) {
        (CDomain::ListOf(ek, Some(n)), CDomain::ListOf(em, Some(m))) => {
            domain_nat_only(ek) && domain_nat_only(em) && n == m
        }
        _ => false,
    }
}
fn key_list_nat_and_msg_list_below_same_len(q: u64, s: &CCScheme) -> bool {
    match (&s.key_domain, &s.msg_domain) {
        (CDomain::ListOf(ek, Some(n)), CDomain::ListOf(em, Some(m))) => {
            domain_nat_only(ek) && domain_nat_below(q, em) && n == m
        }
        _ => false,
    }
}
fn msg_list_nat(s: &CCScheme) -> bool {
    domain_is_list_nat(&s.msg_domain)
}
fn msg_list_below(q: u64, s: &CCScheme) -> bool {
    domain_list_below(q, &s.msg_domain)
}

pub fn check_correct_proof(s: &CCScheme, proof: &CorrectProof) -> bool {
    if !domain_non_empty(&s.key_domain) || !domain_non_empty(&s.msg_domain) {
        return false;
    }
    match proof {
        CorrectProof::Exhaustive => kind_ok(s) && exhaustive_check(s),
        CorrectProof::XorScalar => {
            kind_ok(s)
                && params_ok(s)
                && no_pre(s)
                && domain_nat_only(&s.key_domain)
                && domain_nat_only(&s.msg_domain)
                && body_xor(&s.encrypt.body, &CExpr::Var("m".into()), &CExpr::Var("k".into()))
                && body_xor(&s.decrypt.body, &CExpr::Var("c".into()), &CExpr::Var("k".into()))
        }
        CorrectProof::XorListScalarKey => {
            kind_ok(s)
                && params_ok(s)
                && no_pre(s)
                && domain_nat_only(&s.key_domain)
                && msg_list_nat(s)
                && body_map_list_xor(
                    &s.encrypt.body,
                    &CExpr::Var("m".into()),
                    &CExpr::Var("x".into()),
                    &CExpr::Var("k".into()),
                )
                && body_map_list_xor(
                    &s.decrypt.body,
                    &CExpr::Var("c".into()),
                    &CExpr::Var("x".into()),
                    &CExpr::Var("k".into()),
                )
        }
        CorrectProof::XorZipKey => {
            kind_ok(s)
                && params_ok(s)
                && no_pre(s)
                && key_list_nat_and_msg_list_nat_same_len(s)
                && body_zip_map_xor(
                    &s.encrypt.body,
                    &CExpr::Var("m".into()),
                    &CExpr::Var("k".into()),
                    &CExpr::Var("x".into()),
                    &CExpr::Var("y".into()),
                )
                && body_zip_map_xor(
                    &s.decrypt.body,
                    &CExpr::Var("c".into()),
                    &CExpr::Var("k".into()),
                    &CExpr::Var("x".into()),
                    &CExpr::Var("y".into()),
                )
        }
        CorrectProof::AddModScalar(q) => {
            kind_ok(s)
                && *q > 0
                && params_ok(s)
                && no_pre(s)
                && domain_nat_only(&s.key_domain)
                && domain_nat_below(*q, &s.msg_domain)
                && s.encrypt.body
                    == CExpr::ModAdd(
                        Box::new(CExpr::Var("k".into())),
                        Box::new(CExpr::Var("m".into())),
                        *q,
                    )
                && s.decrypt.body
                    == CExpr::ModSub(
                        Box::new(CExpr::Var("c".into())),
                        Box::new(CExpr::Var("k".into())),
                        *q,
                    )
        }
        CorrectProof::AddModListScalarKey(q) => {
            kind_ok(s)
                && *q > 0
                && params_ok(s)
                && no_pre(s)
                && domain_nat_only(&s.key_domain)
                && msg_list_below(*q, s)
                && s.encrypt.body
                    == CExpr::MapList {
                        var: "x".into(),
                        list: Box::new(CExpr::Var("m".into())),
                        body: Box::new(CExpr::ModAdd(
                            Box::new(CExpr::Var("k".into())),
                            Box::new(CExpr::Var("x".into())),
                            *q,
                        )),
                    }
                && s.decrypt.body
                    == CExpr::MapList {
                        var: "x".into(),
                        list: Box::new(CExpr::Var("c".into())),
                        body: Box::new(CExpr::ModSub(
                            Box::new(CExpr::Var("x".into())),
                            Box::new(CExpr::Var("k".into())),
                            *q,
                        )),
                    }
        }
        CorrectProof::AddModZipKey(q) => {
            kind_ok(s)
                && *q > 0
                && params_ok(s)
                && no_pre(s)
                && key_list_nat_and_msg_list_below_same_len(*q, s)
                && s.encrypt.body
                    == CExpr::ZipMap {
                        var_a: "x".into(),
                        var_b: "y".into(),
                        list_a: Box::new(CExpr::Var("m".into())),
                        list_b: Box::new(CExpr::Var("k".into())),
                        body: Box::new(CExpr::ModAdd(
                            Box::new(CExpr::Var("x".into())),
                            Box::new(CExpr::Var("y".into())),
                            *q,
                        )),
                    }
                && s.decrypt.body
                    == CExpr::ZipMap {
                        var_a: "x".into(),
                        var_b: "y".into(),
                        list_a: Box::new(CExpr::Var("c".into())),
                        list_b: Box::new(CExpr::Var("k".into())),
                        body: Box::new(CExpr::ModSub(
                            Box::new(CExpr::Var("x".into())),
                            Box::new(CExpr::Var("y".into())),
                            *q,
                        )),
                    }
        }
        CorrectProof::Derived { rules } => {
            kind_ok(s)
                && params_ok(s)
                && no_pre(s)
                && check_derived_rules_for_scheme(&s.key_domain, &s.msg_domain, rules)
                && normalize_c_expr(&s.encrypt.body)
                    == normalize_c_expr(&compose_derived_fwd(rules, CExpr::Var("m".into())))
                && normalize_c_expr(&s.decrypt.body)
                    == normalize_c_expr(&compose_derived_inv(rules, CExpr::Var("c".into())))
        }
    }
}

// ============================================================================
// 4. Limits, Certificate Checker, Strict JSON Parser
// ============================================================================

fn validate_expr(expr: &CExpr, depth: usize, nodes: &mut usize) -> Result<(), String> {
    if depth > MAX_CORRECT_EXPR_DEPTH {
        return Err(format!(
            "expression depth {} exceeds limit {}",
            depth, MAX_CORRECT_EXPR_DEPTH
        ));
    }
    *nodes += 1;
    if *nodes > MAX_CORRECT_EXPR_NODES {
        return Err(format!(
            "expression node count exceeds limit {}",
            MAX_CORRECT_EXPR_NODES
        ));
    }
    match expr {
        CExpr::Var(_)
        | CExpr::NatLit(_)
        | CExpr::BoolLit(_)
        | CExpr::ListNil
        | CExpr::NatList(_)
        | CExpr::Err => {}
        CExpr::Fst(a)
        | CExpr::Snd(a)
        | CExpr::Len(a)
        | CExpr::BNot(a)
        | CExpr::ReverseList(a) => validate_expr(a, depth + 1, nodes)?,
        CExpr::Pair(a, b)
        | CExpr::ListCons(a, b)
        | CExpr::Index(a, b)
        | CExpr::Add(a, b)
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
        | CExpr::ModAdd(a, b, _)
        | CExpr::ModSub(a, b, _) => {
            validate_expr(a, depth + 1, nodes)?;
            validate_expr(b, depth + 1, nodes)?;
        }
        CExpr::MapList { list, body, .. } | CExpr::MapRange { bound: list, body, .. } => {
            validate_expr(list, depth + 1, nodes)?;
            validate_expr(body, depth + 1, nodes)?;
        }
        CExpr::ZipMap {
            list_a,
            list_b,
            body,
            ..
        } => {
            validate_expr(list_a, depth + 1, nodes)?;
            validate_expr(list_b, depth + 1, nodes)?;
            validate_expr(body, depth + 1, nodes)?;
        }
        CExpr::RotList { list, amount, .. } => {
            validate_expr(list, depth + 1, nodes)?;
            validate_expr(amount, depth + 1, nodes)?;
        }
        CExpr::Ite(c, t, f) => {
            validate_expr(c, depth + 1, nodes)?;
            validate_expr(t, depth + 1, nodes)?;
            validate_expr(f, depth + 1, nodes)?;
        }
        CExpr::LetIn { value, body, .. } => {
            validate_expr(value, depth + 1, nodes)?;
            validate_expr(body, depth + 1, nodes)?;
        }
    }
    Ok(())
}

fn validate_core_limits(s: &CCScheme) -> Result<(), String> {
    let mut nodes = 0usize;
    validate_expr(&s.encrypt.body, 1, &mut nodes)?;
    if let Some(pre) = &s.encrypt.precondition {
        validate_expr(pre, 1, &mut nodes)?;
    }
    validate_expr(&s.decrypt.body, 1, &mut nodes)?;
    if let Some(pre) = &s.decrypt.precondition {
        validate_expr(pre, 1, &mut nodes)?;
    }
    Ok(())
}

pub fn check_correct_cert_v3(cert: &ProofCertificateV3Correct) -> CertCheckResultV3Correct {
    let computed = compute_correct_cert_v3_blake3(cert);
    let thm = cert.theorem_name.clone();
    let pk = cert.proof.kind_label();
    let reject = |code: &str| CertCheckResultV3Correct::reject(computed.clone(), thm.clone(), pk, code);
    if cert.schema_version != CORE_V3_CORRECT_SCHEMA_VERSION {
        return reject(&format!(
            "invalid schema_version: expected {}, found {}",
            CORE_V3_CORRECT_SCHEMA_VERSION, cert.schema_version
        ));
    }
    if cert.kind != CORE_V3_CORRECT_KIND {
        return reject(&format!(
            "invalid kind: expected `{}`, found `{}`",
            CORE_V3_CORRECT_KIND, cert.kind
        ));
    }
    for (field, val) in [
        ("theorem_name", cert.theorem_name.as_str()),
        ("scheme_name", cert.scheme_name.as_str()),
        ("scheme_kind", cert.scheme_kind.as_str()),
    ] {
        if val.trim().is_empty() {
            return reject(&format!("certificate field `{field}` must be non-empty"));
        }
    }
    if cert.core.scheme_name != cert.scheme_name {
        return reject(&format!(
            "core.scheme_name `{}` does not match certificate scheme_name `{}`",
            cert.core.scheme_name, cert.scheme_name
        ));
    }
    if !cert.core.kind.matches_label(&cert.scheme_kind) {
        return reject(&format!(
            "certificate scheme_kind `{}` does not match core.kind `{:?}`",
            cert.scheme_kind, cert.core.kind
        ));
    }
    if !cert.theorem_name.ends_with("_correct") {
        return reject("theorem_name must end with `_correct` (the <Scheme>_correct obligation)");
    }
    if !is_valid_blake3_hex(&cert.core_blake3) || cert.core_blake3 != computed {
        return reject(&format!(
            "core_blake3 mismatch: claimed `{}`, computed `{}`",
            cert.core_blake3, computed
        ));
    }
    if let Err(e) = validate_core_limits(&cert.core) {
        return reject(&e);
    }
    if let CorrectProof::Derived { rules } = &cert.proof {
        let mut nodes = 0usize;
        fn validate_rule(rule: &DerivedRule, depth: usize, nodes: &mut usize) -> Result<(), String> {
            if depth > MAX_CORRECT_EXPR_DEPTH {
                return Err(format!("derived rule depth exceeds {}", MAX_CORRECT_EXPR_DEPTH));
            }
            *nodes += 1;
            if *nodes > MAX_CORRECT_EXPR_NODES {
                return Err(format!("derived rule node count exceeds {}", MAX_CORRECT_EXPR_NODES));
            }
            match rule {
                DerivedRule::XorScalar { other }
                | DerivedRule::XorList { other }
                | DerivedRule::AddMod { other, .. }
                | DerivedRule::SubMod { other, .. } => validate_expr(other, depth + 1, nodes)?,
                DerivedRule::MapList { inner } => validate_rule(inner, depth + 1, nodes)?,
                DerivedRule::RotList { amount, .. } => validate_expr(amount, depth + 1, nodes)?,
                DerivedRule::Feistel { f } => validate_expr(f, depth + 1, nodes)?,
                DerivedRule::Loop { body, .. } => {
                    for b in body {
                        validate_rule(b, depth + 1, nodes)?;
                    }
                }
                DerivedRule::ReverseList
                | DerivedRule::Permute { .. }
                | DerivedRule::Sbox { .. }
                | DerivedRule::SwapPair
                | DerivedRule::Unsupported => {}
            }
            Ok(())
        }
        for r in rules {
            if let Err(e) = validate_rule(r, 1, &mut nodes) {
                return reject(&e);
            }
        }
    }
    if !check_correct_proof(&cert.core, &cert.proof) {
        return reject(&format!(
            "correctness obligation `{}` for scheme `{}` is not discharged by proof `{}`: decrypt(encrypt(m)) != m for some key/message (or proof shape/domain check failed)",
            cert.theorem_name, cert.scheme_name, pk
        ));
    }
    CertCheckResultV3Correct::accept(computed, thm, pk)
}

pub fn check_correct_cert_v3_json(json: &str) -> CertCheckResultV3Correct {
    let raw_digest = blake3::hash(json.as_bytes()).to_hex().to_string();
    if let Err(reason) = prescan_strict_json(json) {
        return CertCheckResultV3Correct::reject(
            raw_digest,
            String::new(),
            "",
            format!("strict JSON prescan rejected payload: {reason}"),
        );
    }
    match serde_json::from_str::<ProofCertificateV3Correct>(json) {
        Ok(cert) => check_correct_cert_v3(&cert),
        Err(err) => CertCheckResultV3Correct::reject(
            raw_digest,
            String::new(),
            "",
            format!("malformed ProofCertificateV3Correct JSON: {err}"),
        ),
    }
}
