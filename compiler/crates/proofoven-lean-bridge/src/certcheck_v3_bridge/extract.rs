//! AST extraction of scheme methods, reduction `distinguish`, algebra instances, and claims.

use super::guards::extract_roles_map;
use super::scope::{find_refine_stmts_checked, FnDeclRef};
use proofoven_prover::estimator::RefineProfile;
use proofoven_prover::SchemeNotionClaimInfo;
use proofoven_syntax::{BinOp, Expr, Spanned, TopDecl};
use std::collections::BTreeMap;

pub(super) struct SchemeMethodsV3<'a> {
    pub(super) keygen_name: String,
    pub(super) encrypt_name: String,
    pub(super) decrypt_name: String,
    pub(super) keygen: FnDeclRef<'a>,
    pub(super) encrypt: FnDeclRef<'a>,
    pub(super) decrypt: FnDeclRef<'a>,
    pub(super) encrypt_roles: BTreeMap<String, String>,
    pub(super) decrypt_roles: BTreeMap<String, String>,
}

/// RT3-1-2: Resolve a scheme method's canonical role (`keygen` / `encrypt` / `decrypt`)
/// matching Stage 1 `proofoven_ir::schemes::canonical_method_role`, PKE aliases
/// (`dec`, `decipher`, `open`, `enc`, `encipher`, `gen`), and explicit `@roles(...)` overrides.
fn resolve_pke_method_role(
    method_name: &str,
    scheme_roles: &BTreeMap<String, String>,
    method_roles: &BTreeMap<String, String>,
) -> Option<&'static str> {
    // 1. Method-level explicit `@roles(role = "decrypt")` or `@roles(method = "decrypt")`
    for key in ["role", "method"] {
        if let Some(val) = method_roles.get(key) {
            if let Some(canon) = proofoven_ir::schemes::canonical_method_role(val.as_str()) {
                return Some(canon);
            }
            match val.as_str() {
                "decipher" | "open" => return Some("decrypt"),
                "encipher" => return Some("encrypt"),
                _ => {}
            }
        }
    }
    // 2. Scheme-level explicit `@roles(keygen = "...", encrypt = "...", decrypt = "...")`
    for role in ["keygen", "encrypt", "decrypt"] {
        if scheme_roles.get(role).map(String::as_str) == Some(method_name) {
            return Some(role);
        }
    }
    // 3. Canonical Stage 1 IR method role aliases (`keygen`/`gen`, `encrypt`/`enc`, `decrypt`/`dec`)
    if let Some(canon) = proofoven_ir::schemes::canonical_method_role(method_name) {
        return Some(canon);
    }
    // 4. Extended PKE aliases (`decipher`, `open`, `encipher`)
    match method_name {
        "decipher" | "open" => Some("decrypt"),
        "encipher" => Some("encrypt"),
        _ => None,
    }
}

pub(super) fn find_scheme_methods<'a>(
    decls: &[&'a Spanned<TopDecl>],
    scheme_name: &str,
) -> Result<SchemeMethodsV3<'a>, String> {
    let scheme_decl = decls.iter().find_map(|d| match &d.node {
        TopDecl::Scheme {
            attrs, name, body, ..
        } if name == scheme_name => Some((attrs.as_slice(), body.as_slice())),
        _ => None,
    });
    let Some((scheme_attrs, body)) = scheme_decl else {
        return Err(format!("scheme `{scheme_name}` not found in module AST"));
    };

    let scheme_roles = extract_roles_map(scheme_attrs);
    let mut encrypt_roles = scheme_roles.clone();
    let mut decrypt_roles = scheme_roles.clone();
    let mut keygen_name = String::new();
    let mut encrypt_name = String::new();
    let mut decrypt_name = String::new();
    let mut keygen = None;
    let mut encrypt = None;
    let mut decrypt = None;
    for item in body {
        if let TopDecl::Fn {
            attrs,
            name,
            params,
            body,
            ..
        } = &item.node
        {
            let method_roles = extract_roles_map(attrs);
            let fn_ref = FnDeclRef {
                params: params.as_slice(),
                body: body.as_slice(),
            };
            match resolve_pke_method_role(name.as_str(), &scheme_roles, &method_roles) {
                Some("keygen") => {
                    if keygen.is_some() {
                        return Err(format!(
                            "scheme `{scheme_name}` defines duplicate `keygen` method (`{name}`)"
                        ));
                    }
                    keygen_name = name.clone();
                    keygen = Some(fn_ref);
                }
                Some("encrypt") => {
                    if encrypt.is_some() {
                        return Err(format!(
                            "scheme `{scheme_name}` defines duplicate `encrypt` method (`{name}`)"
                        ));
                    }
                    for (k, v) in &method_roles {
                        encrypt_roles.insert(k.clone(), v.clone());
                    }
                    encrypt_name = name.clone();
                    encrypt = Some(fn_ref);
                }
                Some("decrypt") => {
                    if decrypt.is_some() {
                        return Err(format!(
                            "scheme `{scheme_name}` defines duplicate `decrypt` method (`{name}`)"
                        ));
                    }
                    for (k, v) in &method_roles {
                        decrypt_roles.insert(k.clone(), v.clone());
                    }
                    decrypt_name = name.clone();
                    decrypt = Some(fn_ref);
                }
                _ => {}
            }
        }
    }

    let kg = keygen.ok_or_else(|| format!("scheme `{scheme_name}` missing `keygen` method"))?;
    let enc = encrypt.ok_or_else(|| format!("scheme `{scheme_name}` missing `encrypt` method"))?;
    let dec = decrypt.ok_or_else(|| {
        format!(
            "scheme `{scheme_name}` missing `decrypt` method (mandatory for PKE CoreV3 certification)"
        )
    })?;
    Ok(SchemeMethodsV3 {
        keygen_name,
        encrypt_name,
        decrypt_name,
        keygen: kg,
        encrypt: enc,
        decrypt: dec,
        encrypt_roles,
        decrypt_roles,
    })
}

pub(super) fn find_reduction_distinguish<'a>(
    decls: &[&'a Spanned<TopDecl>],
    reduction_name: &str,
) -> Result<(String, Option<String>, FnDeclRef<'a>), String> {
    let red = decls.iter().find_map(|d| match &d.node {
        TopDecl::Reduction {
            name,
            params,
            assumption,
            body,
            methods,
            ..
        } if name == reduction_name => Some((
            params.as_slice(),
            assumption
                .as_ref()
                .map(|a| proofoven_prover::bound_algebra::format_expr_compact(&a.node)),
            body.as_slice(),
            methods.as_slice(),
        )),
        _ => None,
    });
    let Some((red_params, red_assumption, red_body, methods)) = red else {
        return Err(format!(
            "reduction `{reduction_name}` not found in module AST"
        ));
    };

    let adv_param = red_params
        .first()
        .map(|p| p.name.clone())
        .unwrap_or_else(|| "A".to_string());

    for item in methods {
        if let TopDecl::Fn {
            name, params, body, ..
        } = &item.node
        {
            if name == "distinguish" {
                return Ok((
                    adv_param,
                    red_assumption,
                    FnDeclRef {
                        params: params.as_slice(),
                        body: body.as_slice(),
                    },
                ));
            }
        }
    }

    if !red_body.is_empty() {
        return Ok((
            adv_param,
            red_assumption,
            FnDeclRef {
                params: red_params,
                body: red_body,
            },
        ));
    }

    Err(format!(
        "reduction `{reduction_name}` has neither a `distinguish` method nor a body"
    ))
}

pub(super) fn parse_assumption_base_and_group(assumption_name: &str) -> (String, Option<String>) {
    let trimmed = assumption_name.trim();
    if let Some((base, rest)) = trimmed.split_once('(') {
        let group = rest
            .strip_suffix(')')
            .unwrap_or(rest)
            .split(',')
            .next()
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(ToOwned::to_owned);
        (base.trim().to_string(), group)
    } else {
        (trimmed.to_string(), None)
    }
}

fn is_supported_prime_order_algebra_bound(bound: &str) -> bool {
    let base = bound.split('(').next().unwrap_or(bound).trim();
    matches!(
        base,
        "PrimeOrderGroup" | "CyclicGroup" | "EllipticCurve" | "PrimeOrderCyclicGroup"
    )
}

pub(super) fn find_algebra_and_trusted_instance(
    decls: &[&Spanned<TopDecl>],
    source: &str,
    theorem_name: &str,
    preferred_group: Option<&str>,
) -> Result<(String, Option<String>), String> {
    let mut group_name = preferred_group.map(ToOwned::to_owned);
    let mut algebra_bound = "PrimeOrderGroup".to_string();
    let mut found_algebra = false;

    for d in decls {
        if let TopDecl::Algebra { name, bounds, .. } = &d.node {
            let matches_pref = preferred_group.map_or(true, |g| g == name);
            if matches_pref {
                found_algebra = true;
                group_name = Some(name.clone());
                if let Some(first_bound) = bounds.first() {
                    // DEEP-KRN-08: Reject non-prime-order algebras like `Z_p_star` where DDH is broken.
                    if !is_supported_prime_order_algebra_bound(first_bound) {
                        return Err(format!(
                            "algebra `{name}` declares unsupported group bound `{first_bound}` for CoreV3 DDH (requires PrimeOrderGroup)"
                        ));
                    }
                    let base_bound = first_bound
                        .split('(')
                        .next()
                        .unwrap_or(first_bound)
                        .trim();
                    if !base_bound.is_empty() {
                        algebra_bound = base_bound.to_string();
                    }
                }
                break;
            }
        }
    }
    if let Some(pref) = preferred_group {
        if !found_algebra {
            return Err(format!(
                "algebra `{pref}` referenced by DDH({pref}) is not declared in theorem scope"
            ));
        }
    }
    let group_name = group_name.unwrap_or_else(|| "G".to_string());

    let refine_stmts = find_refine_stmts_checked(decls, theorem_name)?;

    let trusted_instance = match refine_stmts {
        Some(stmts) => {
            let profile = RefineProfile::from_refine_stmts(stmts, source);
            let group_key = proofoven_ir::assumptions::normalize_ident_key(&group_name);
            let raw_val = profile
                .explicit_algebraic_params
                .get(&group_key)
                .cloned()
                .or_else(|| profile.explicit_params.get(&group_name).cloned())
                .or_else(|| profile.group_param.clone());
            match raw_val {
                Some(raw) if !raw.trim().is_empty() => {
                    let cleaned = raw.trim();
                    let candidate = format!("{cleaned} satisfies {algebra_bound}");
                    // EXT-GW5-130: Delegate directly to certcheck's single-source-of-truth validator.
                    proofoven_certcheck::core_v3::validate_trusted_instance_v3(&candidate)
                        .map_err(|err| {
                            format!(
                                "invalid group parameter `{group_name} = {cleaned}` in refine block: {err}"
                            )
                        })?;
                    Some(candidate)
                }
                _ => None,
            }
        }
        None => None,
    };

    Ok((group_name, trusted_instance))
}

pub(super) fn extract_claim_from_ast(
    decls: &[&Spanned<TopDecl>],
    theorem_name: &str,
) -> Option<SchemeNotionClaimInfo> {
    for d in decls {
        if let TopDecl::Theorem {
            name,
            headers,
            proof,
            ..
        } = &d.node
        {
            if name != theorem_name {
                continue;
            }
            let claim_expr = headers.claim.as_ref()?;
            let Expr::Binary {
                op: BinOp::IsNotion,
                lhs,
                rhs,
            } = &claim_expr.node
            else {
                return None;
            };
            let Expr::Ident(scheme_name) = &lhs.node else {
                return None;
            };
            let Expr::Ident(notion_name) = &rhs.node else {
                return None;
            };
            for item in proof {
                if let proofoven_syntax::ProofItem::ByStrategy(strat) = &item.node {
                    if strat.kind == "reduce" {
                        let assumption_name = strat
                            .args
                            .first()
                            .map(|e| proofoven_prover::bound_algebra::format_expr_compact(&e.node))
                            .unwrap_or_else(|| "DDH(G)".to_string());
                        let reduction_name = strat
                            .args
                            .get(1)
                            .map(|e| proofoven_prover::bound_algebra::format_expr_compact(&e.node))
                            .unwrap_or_default();
                        if !reduction_name.is_empty() {
                            let assumptions = headers
                                .assuming
                                .iter()
                                .map(|e| proofoven_prover::bound_algebra::format_expr_compact(&e.node))
                                .collect();
                            let claimed_bound = headers
                                .bound
                                .as_ref()
                                .map(|e| proofoven_prover::bound_algebra::format_expr_compact(&e.node))
                                .unwrap_or_default();
                            return Some(SchemeNotionClaimInfo {
                                scheme_name: scheme_name.clone(),
                                notion_name: notion_name.clone(),
                                assumption_name,
                                reduction_name,
                                assumptions,
                                has_bad_event_hop: false,
                                is_hybrid_kem_dem: false,
                                claimed_bound,
                            });
                        }
                    }
                }
            }
        }
    }
    None
}
