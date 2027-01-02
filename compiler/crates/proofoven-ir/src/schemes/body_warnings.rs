use proofoven_syntax::{Expr, Pattern, Span, Spanned, Stmt};
use std::collections::{BTreeMap, BTreeSet};

use crate::flow::{FunctionFlowSummary, ProgramFlowAnalysis};
use crate::type_canon::CanonType;

use super::contract_helpers::{
    find_param, is_iv_param_name, is_key_param_name, is_nonce_param_name, is_pk_param_name,
    is_sk_param_name,
};
use super::kinds::SchemeKind;
use super::read_idents::collect_read_idents_in_stmts;
use super::single::MethodRecord;
use super::types::{InferredRoles, SchemeDiag};

// ---------------------------------------------------------------------------
// Body-level warnings (§4.3 — ALWAYS warnings, never errors)
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
pub(super) fn check_body_warnings(
    scheme_name: &str,
    qualified_name: &str,
    scheme_span: Span,
    effective_kind: Option<SchemeKind>,
    _is_aead: bool,
    records: &[MethodRecord<'_>],
    by_role: &BTreeMap<&'static str, usize>,
    roles: Option<&InferredRoles>,
    flow_analysis: &ProgramFlowAnalysis,
    warnings: &mut Vec<SchemeDiag>,
) {
    // 1. W_SCHEME_UNUSED_PARAM: required role param (key/nonce/iv/aad/pk/sk) never referenced in body
    let mut required_role_names: BTreeSet<String> = BTreeSet::new();
    if let Some(r) = roles {
        for opt in [&r.key, &r.pk, &r.sk, &r.nonce, &r.iv, &r.aad]
            .into_iter()
            .flatten()
        {
            required_role_names.insert(opt.clone());
        }
        if matches!(
            effective_kind,
            Some(SchemeKind::SymEnc | SchemeKind::BlockCipher | SchemeKind::PKE)
        ) {
            for s in &r.shared {
                required_role_names.insert(s.clone());
            }
        }
    }

    for rec in records {
        if rec.info.is_alias {
            continue;
        }
        let Some(body) = rec.body else {
            continue;
        };
        let read_idents = collect_read_idents_in_stmts(body);
        let has_key_param = rec.info.params.iter().any(|p| {
            required_role_names.contains(&p.name)
                || is_key_param_name(&p.name)
                || is_pk_param_name(&p.name)
                || is_sk_param_name(&p.name)
        });
        for p in &rec.info.params {
            if p.name == "_" {
                continue;
            }
            let is_required_role = required_role_names.contains(&p.name)
                || is_key_param_name(&p.name)
                || is_pk_param_name(&p.name)
                || is_sk_param_name(&p.name)
                || is_nonce_param_name(&p.name, has_key_param)
                || is_iv_param_name(&p.name);
            if is_required_role && !read_idents.contains(&p.name) {
                warnings.push(SchemeDiag {
                    code: "W_SCHEME_UNUSED_PARAM".to_string(),
                    is_error: false,
                    message: format!(
                        "scheme '{scheme_name}': required parameter `{}` in `{}` is never referenced in its body",
                        p.name, rec.info.name
                    ),
                    repair: format!(
                        "Use `{}` in `{}`'s implementation or remove it if it is not part of the scheme.",
                        p.name, rec.info.name
                    ),
                    span: rec.info.span,
                });
            }
        }
    }

    // 2. W_SCHEME_WEAK_KEY_TYPE: key param typed as Int/Str when keygen returns fixed-width Byte[N]/Bits(N)/Z(n)
    if let Some(&kg_i) = by_role.get("keygen") {
        let kg = &records[kg_i];
        if !kg.info.is_alias {
            match effective_kind {
                Some(SchemeKind::SymEnc | SchemeKind::BlockCipher | SchemeKind::MAC) => {
                    if is_fixed_width_key_type(&kg.info.canon_ret) {
                        check_weak_key_on_methods(
                            scheme_name,
                            &kg.info.canon_ret,
                            roles.and_then(|r| r.key.as_deref()),
                            &["encrypt", "decrypt", "tag", "verify"],
                            records,
                            by_role,
                            warnings,
                        );
                    }
                }
                Some(SchemeKind::PKE | SchemeKind::KEM | SchemeKind::Sig) => {
                    if let CanonType::Tuple(elems) = &kg.info.canon_ret {
                        if elems.len() == 2 {
                            if is_fixed_width_key_type(&elems[0]) {
                                check_weak_key_on_methods(
                                    scheme_name,
                                    &elems[0],
                                    roles.and_then(|r| r.pk.as_deref()),
                                    &["encrypt", "encapsulate", "verify"],
                                    records,
                                    by_role,
                                    warnings,
                                );
                            }
                            if is_fixed_width_key_type(&elems[1]) {
                                check_weak_key_on_methods(
                                    scheme_name,
                                    &elems[1],
                                    roles.and_then(|r| r.sk.as_deref()),
                                    &["decrypt", "decapsulate", "sign"],
                                    records,
                                    by_role,
                                    warnings,
                                );
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    // 3. W_SCHEME_NO_KEYGEN: SymEnc or MAC with no `keygen`
    if matches!(effective_kind, Some(SchemeKind::SymEnc | SchemeKind::MAC))
        && !by_role.contains_key("keygen")
    {
        let kind_label = effective_kind.map(SchemeKind::name).unwrap_or("scheme");
        warnings.push(SchemeDiag {
            code: "W_SCHEME_NO_KEYGEN".to_string(),
            is_error: false,
            message: format!(
                "{kind_label} scheme '{scheme_name}' does not define a `keygen` method"
            ),
            repair: format!(
                "Add a `keygen()` method to '{scheme_name}' so keys can be sampled directly and tested automatically."
            ),
            span: scheme_span,
        });
    }

    // 4. W_SCHEME_DETERMINISTIC_ENCRYPT: randomness/nonce must actually flow into the
    //    returned ciphertext (resolved value-flow summary, no parameter-name matching).
    //    Explicitly skipped for BlockCipher where deterministic permutation is intended.
    if effective_kind == Some(SchemeKind::SymEnc) {
        if let Some(&enc_i) = by_role.get("encrypt") {
            let enc = &records[enc_i];
            if !enc.info.is_alias {
                let summary = flow_analysis.method_summary(qualified_name, &enc.info.name);
                let has_non_name_randomness = summary.is_some_and(|sum| {
                    if sum.output_is_random {
                        return true;
                    }
                    sum.params.iter().zip(sum.param_flows.iter()).any(|(p, pf)| {
                        if !pf.flows_to_output {
                            return false;
                        }
                        if pf.used_as_nonce {
                            return true;
                        }
                        // Existing inferred nonce/iv roles are only honoured when the
                        // parameter provably flows into the ciphertext.
                        roles.is_some_and(|r| {
                            r.nonce.as_deref() == Some(p.as_str())
                                || r.iv.as_deref() == Some(p.as_str())
                        })
                    })
                });
                if !has_non_name_randomness {
                    warnings.push(SchemeDiag {
                        code: "W_SCHEME_DETERMINISTIC_ENCRYPT".to_string(),
                        is_error: false,
                        message: format!(
                            "SymEnc scheme '{scheme_name}': `{}` has no sampled randomness or fresh nonce flowing into its ciphertext (deterministic encryption is not IND-CPA secure)",
                            enc.info.name
                        ),
                        repair: "Sample fresh randomness (`<-$`) inside `encrypt` whose value reaches the ciphertext, or pass a fresh nonce/IV through a resolved encryption primitive (or declare `is BlockCipher` if a deterministic permutation is intended).".to_string(),
                        span: enc.info.span,
                    });
                }
            }
        }
    }

    // 5. W_SCHEME_SHORT_NONCE: unified check flagging narrow (< 64-bit) nonces/IVs or sampled
    //    randomness across all randomized scheme kinds (`SymEnc`, `AEAD`, `PKE`, `KEM`, `Sig`).
    let nonce_target_role = match effective_kind {
        Some(SchemeKind::SymEnc | SchemeKind::PKE) => Some("encrypt"),
        Some(SchemeKind::KEM) => Some("encapsulate"),
        Some(SchemeKind::Sig) => Some("sign"),
        _ => None,
    };
    if let Some(role) = nonce_target_role
        && let Some(&method_i) = by_role.get(role)
    {
        let method = &records[method_i];
        if !method.info.is_alias {
            let kind_label = if _is_aead && effective_kind == Some(SchemeKind::SymEnc) {
                "AEAD"
            } else {
                effective_kind.map(SchemeKind::name).unwrap_or("scheme")
            };
            let summary = flow_analysis.method_summary(qualified_name, &method.info.name);
            check_short_nonce_warnings(kind_label, scheme_name, method, roles, summary, warnings);
        }
    }
}

const MIN_NONCE_ENTROPY_BITS: f64 = 64.0;

fn canon_entropy_bits(ty: &CanonType) -> Option<f64> {
    use crate::type_canon::ModSpec;
    match ty {
        CanonType::Bool => Some(1.0),
        CanonType::Byte => Some(8.0),
        CanonType::Bits(Some(w)) | CanonType::Word(Some(w)) => Some(*w as f64),
        CanonType::ZMod(ModSpec::Const(q)) | CanonType::Field(ModSpec::Const(q)) if *q >= 1 => {
            Some((*q as f64).log2())
        }
        CanonType::Array(elem, Some(len)) => Some(canon_entropy_bits(elem)? * (*len as f64)),
        _ => None,
    }
}

fn sample_dist_entropy_bits(expr: &Expr) -> Option<f64> {
    use crate::type_canon::{eval_const_u128, eval_const_u64};
    match expr {
        Expr::Ident(s) => match s.as_str() {
            "Bool" => Some(1.0),
            "Byte" => Some(8.0),
            _ => s
                .strip_prefix("Z_")
                .and_then(|r| r.parse::<u128>().ok())
                .filter(|&q| q >= 1)
                .map(|q| (q as f64).log2()),
        },
        Expr::Call { callee, args, .. } if args.len() == 1 => {
            let Expr::Ident(fn_name) = &callee.node else {
                return None;
            };
            let arg = &args[0].value.node;
            match fn_name.as_str() {
                "Bits" | "Word" => eval_const_u64(arg).map(|w| w as f64),
                "Z" | "Field" => eval_const_u128(arg)
                    .filter(|&q| q >= 1)
                    .map(|q| (q as f64).log2()),
                "uniform" => match arg {
                    Expr::Range {
                        start,
                        end,
                        inclusive,
                    } => {
                        let lo = eval_const_u128(&start.node)?;
                        let hi = eval_const_u128(&end.node)?;
                        let span = if *inclusive {
                            hi.checked_sub(lo)?.checked_add(1)?
                        } else {
                            hi.checked_sub(lo)?
                        };
                        (span >= 1).then(|| (span as f64).log2())
                    }
                    Expr::Set(xs) | Expr::List(xs) if !xs.is_empty() => {
                        Some((xs.len() as f64).log2())
                    }
                    Expr::Index { base, index } => {
                        let elem_bits = sample_dist_entropy_bits(&base.node)?;
                        let len = eval_const_u64(&index.node)?;
                        Some(elem_bits * (len as f64))
                    }
                    other => sample_dist_entropy_bits(other),
                },
                _ => None,
            }
        }
        Expr::Index { base, index } => {
            let elem_bits = sample_dist_entropy_bits(&base.node)?;
            let len = eval_const_u64(&index.node)?;
            Some(elem_bits * (len as f64))
        }
        Expr::Set(xs) | Expr::List(xs) if !xs.is_empty() => Some((xs.len() as f64).log2()),
        _ => None,
    }
}

fn collect_samples_in_stmts(stmts: &[Spanned<Stmt>], out: &mut Vec<(String, f64, Span)>) {
    for st in stmts {
        match &st.node {
            Stmt::Sample { pattern, dist, .. } => {
                if let (Pattern::Ident(var), Some(bits)) =
                    (pattern, sample_dist_entropy_bits(&dist.node))
                {
                    out.push((var.clone(), bits, st.span));
                }
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                collect_samples_in_stmts(then_branch, out);
                if let Some(eb) = else_branch {
                    collect_samples_in_stmts(eb, out);
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                collect_samples_in_stmts(body, out);
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    collect_samples_in_stmts(body, out);
                }
            }
            _ => {}
        }
    }
}

fn check_short_nonce_warnings(
    kind_label: &str,
    scheme_name: &str,
    enc: &MethodRecord<'_>,
    roles: Option<&InferredRoles>,
    summary: Option<&FunctionFlowSummary>,
    warnings: &mut Vec<SchemeDiag>,
) {
    let Some(body) = enc.body else {
        return;
    };
    let read_idents = collect_read_idents_in_stmts(body);

    // (a) Check declared nonce/iv parameters with narrow fixed-width types.
    if let Some(r) = roles {
        for pname in [&r.nonce, &r.iv].into_iter().flatten() {
            if !read_idents.contains(pname) {
                continue;
            }
            if let Some(p) = find_param(&enc.info, pname)
                && let Some(bits) = canon_entropy_bits(&p.canon_ty)
                && bits < MIN_NONCE_ENTROPY_BITS
            {
                warnings.push(SchemeDiag {
                    code: "W_SCHEME_SHORT_NONCE".to_string(),
                    is_error: false,
                    message: format!(
                        "{kind_label} scheme '{scheme_name}': nonce/IV parameter `{}` in `{}` has only {bits:.0} bits of width (`{}`), below the minimum {MIN_NONCE_ENTROPY_BITS:.0}-bit nonce/IV threshold",
                        p.name, enc.info.name, p.canon_ty
                    ),
                    repair: "Use a nonce/IV with at least 96 bits for AES-GCM/ChaCha20-Poly1305 or 128 bits for CBC/CTR/signatures/KEM (at minimum >= 64 bits).".to_string(),
                    span: enc.info.span,
                });
            }
        }
    }

    // (b) Check sampled randomness inside the randomized method when all referenced samples are < 64 bits.
    let mut samples = Vec::new();
    collect_samples_in_stmts(body, &mut samples);
    let used_samples: Vec<&(String, f64, Span)> = samples
        .iter()
        .filter(|(name, _, _)| read_idents.contains(name))
        .collect();
    if !used_samples.is_empty() {
        let max_bits = used_samples
            .iter()
            .map(|(_, b, _)| *b)
            .fold(0.0f64, f64::max);
        let has_wide_nonce_param = roles.is_some_and(|r| {
            [&r.nonce, &r.iv].into_iter().flatten().any(|pn| {
                let flows_to_output = summary.is_some_and(|sum| {
                    sum.params
                        .iter()
                        .zip(sum.param_flows.iter())
                        .any(|(p, pf)| p == pn && pf.flows_to_output)
                });
                flows_to_output
                    && find_param(&enc.info, pn)
                        .and_then(|p| canon_entropy_bits(&p.canon_ty))
                        .is_some_and(|b| b >= MIN_NONCE_ENTROPY_BITS)
            })
        });
        if !has_wide_nonce_param && max_bits < MIN_NONCE_ENTROPY_BITS {
            if let Some((var, bits, sp)) = used_samples.iter().max_by(|a, b| a.1.total_cmp(&b.1)) {
                warnings.push(SchemeDiag {
                    code: "W_SCHEME_SHORT_NONCE".to_string(),
                    is_error: false,
                    message: format!(
                        "{kind_label} scheme '{scheme_name}': sampled randomness `{var}` in `{}` provides only {bits:.1} bits of entropy, below the minimum {MIN_NONCE_ENTROPY_BITS:.0}-bit nonce/IV threshold",
                        enc.info.name
                    ),
                    repair: "Sample a fresh nonce/IV with at least 96 bits for AES-GCM/ChaCha20-Poly1305 or 128 bits for CBC/CTR/signatures/KEM (at minimum >= 64 bits).".to_string(),
                    span: *sp,
                });
            }
        }
    }
}

fn is_fixed_width_key_type(ty: &CanonType) -> bool {
    match ty {
        CanonType::Bits(Some(_))
        | CanonType::Word(Some(_))
        | CanonType::ZMod(_)
        | CanonType::Field(_) => true,
        CanonType::Array(elem, Some(_)) => elem.is_byte_like(),
        _ => false,
    }
}

fn is_weak_unbounded_key_type(ty: &CanonType) -> bool {
    matches!(ty, CanonType::Int | CanonType::Str)
}

fn check_weak_key_on_methods(
    scheme_name: &str,
    keygen_key_ty: &CanonType,
    role_param_name: Option<&str>,
    method_roles: &[&str],
    records: &[MethodRecord<'_>],
    by_role: &BTreeMap<&'static str, usize>,
    warnings: &mut Vec<SchemeDiag>,
) {
    for &mr in method_roles {
        let Some(&idx) = by_role.get(mr) else {
            continue;
        };
        let rec = &records[idx];
        if rec.info.is_alias {
            continue;
        }
        let target_param = role_param_name
            .and_then(|n| find_param(&rec.info, n))
            .or_else(|| {
                rec.info
                    .params
                    .iter()
                    .find(|p| is_key_param_name(&p.name) || is_pk_param_name(&p.name) || is_sk_param_name(&p.name))
            });
        if let Some(p) = target_param {
            if is_weak_unbounded_key_type(&p.canon_ty) {
                warnings.push(SchemeDiag {
                    code: "W_SCHEME_WEAK_KEY_TYPE".to_string(),
                    is_error: false,
                    message: format!(
                        "scheme '{scheme_name}': key parameter `{}` in `{}` is typed as unbounded `{}` while `keygen` returns fixed-width `{keygen_key_ty}`",
                        p.name, rec.info.name, p.canon_ty
                    ),
                    repair: format!(
                        "Type key parameter `{}` as `{keygen_key_ty}` instead of `{}`.",
                        p.name, p.canon_ty
                    ),
                    span: rec.info.span,
                });
            }
        }
    }
}
