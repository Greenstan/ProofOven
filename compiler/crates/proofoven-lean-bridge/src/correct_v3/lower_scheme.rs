//! End-to-end scheme lowering into `CCScheme` and optional `DerivedRule` trace.

use super::extract::{
    alias_inverse_target, canon_to_domain, cexpr_contains_raw_sub, cexpr_contains_xor,
    cexpr_guaranteed_lt_bound, collect_helpers_for_scheme, explicit_bit_width,
    explicit_elem_bit_width, find_fn_decl_full, find_scheme_alias, find_scheme_body, fn_decl,
    is_key_name, method_role,
};
use super::shapes::{shape_from_canon, shape_from_type_expr, Lowerer};
use super::trace_loop::{
    convert_trace_rules, expand_for_stmts, sbox_table_maps, shapes_from_fn_decl,
    shapes_from_method_info,
};
use proofoven_certcheck::core_v3_correct::{
    compose_derived_fwd, compose_derived_inv, flatten_derived_rules, normalize_c_expr, CCKind,
    CCMethod, CCScheme, CDomain, CExpr, DerivedRule,
};
use proofoven_ir::invert::{context_from_source_file, derive_inverse_with_trace, TraceRule};
use proofoven_ir::schemes::SchemeInfo;
use proofoven_ir::type_canon::CanonType;
use proofoven_ir::TypedIr;
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn lower_scheme_sym_with_trace(
    ir: &TypedIr,
    scheme: &SchemeInfo,
    kind: CCKind,
    override_steps: Option<&[TraceRule]>,
) -> Result<(CCScheme, Option<Vec<DerivedRule>>), String> {
    let mut path = Vec::new();
    let scheme_body = find_scheme_body(&ir.ast.items, &mut path, &scheme.qualified_name)
        .ok_or_else(|| format!("scheme `{}` AST body not found", scheme.qualified_name))?;
    let derive_ctx = context_from_source_file(&ir.ast);
    // AUD-COR-39: Scope helpers strictly to enclosing modules + target scheme body.
    let mut helpers = BTreeMap::new();
    let mut helper_path = Vec::new();
    collect_helpers_for_scheme(&ir.ast.items, &mut helper_path, &scheme.qualified_name, &mut helpers);
    let (sbox_tables, sbox_inv_tables) = sbox_table_maps(&derive_ctx);
    let (enc_role, dec_role) = match kind {
        CCKind::Codec => ("encode", "decode"),
        _ => ("encrypt", "decrypt"),
    };
    let enc_info = method_role(scheme, enc_role)
        .ok_or_else(|| format!("scheme `{}` has no {enc_role} method", scheme.name))?;
    let dec_info = method_role(scheme, dec_role)
        .ok_or_else(|| format!("scheme `{}` has no {dec_role} method", scheme.name))?;
    let (enc_ast_params, enc_body) = fn_decl(scheme_body, &enc_info.name)
        .ok_or_else(|| format!("{enc_role} method `{}` AST body not found", enc_info.name))?;
    let dec_ast_info = fn_decl(scheme_body, &dec_info.name);
    let is_codec = matches!(kind, CCKind::Codec);
    let roles = scheme.roles.as_ref();
    let mut key_name = roles.and_then(|r| r.key.clone());
    if key_name.is_none() {
        key_name = enc_ast_params.iter().find(|p| is_key_name(p)).cloned();
    }
    let key_name = if key_name.is_some() {
        key_name
    } else if is_codec && enc_ast_params.len() == 1 {
        None
    } else {
        Some(
            enc_ast_params
                .last()
                .cloned()
                .ok_or_else(|| format!("cannot infer key parameter for {enc_role}"))?,
        )
    };
    let msg_name = roles
        .and_then(|r| r.msg.clone())
        .or_else(|| {
            enc_ast_params
                .iter()
                .find(|p| key_name.as_deref() != Some(p.as_str()))
                .cloned()
        })
        .ok_or_else(|| format!("cannot infer message parameter for {enc_role}"))?;
    let alias_derivation = if dec_info.is_alias {
        let alias_expr = find_scheme_alias(scheme_body, &dec_info.name)
            .ok_or_else(|| format!("scheme alias `{}` AST not found", dec_info.name))?;
        let target_name = alias_inverse_target(&alias_expr.node).ok_or_else(|| {
            format!(
                "scheme alias `{}.{}` is not of the form `encrypt^-1`",
                scheme.qualified_name, dec_info.name
            )
        })?;
        if target_name != enc_info.name {
            return Err(format!(
                "scheme alias `{}.{}` inverts `{target_name}`, expected `{}`",
                scheme.qualified_name, dec_info.name, enc_info.name
            ));
        }
        let enc_fn = find_fn_decl_full(scheme_body, &enc_info.name)
            .ok_or_else(|| format!("{enc_role} method `{}` FnDecl not found", enc_info.name))?;
        let derived = derive_inverse_with_trace(&enc_fn, &msg_name, &derive_ctx).map_err(|e| {
            format!(
                "Tier C inverse derivation failed for `{}.{}`: {e}",
                scheme.qualified_name, enc_info.name
            )
        })?;
        if !derived.context_stmts.is_empty() {
            return Err(
                "derived inverse has context statements not yet supported by derived kernel proof"
                    .to_string(),
            );
        }
        Some(derived)
    } else {
        None
    };
    let dec_ast_params_owned: Vec<String> = if let Some(ref derived) = alias_derivation {
        derived.decl.params.iter().map(|p| p.name.clone()).collect()
    } else {
        dec_ast_info
            .as_ref()
            .map(|(ps, _)| ps.clone())
            .ok_or_else(|| format!("{dec_role} method `{}` AST body not found", dec_info.name))?
    };
    let dec_ast_params = &dec_ast_params_owned;
    let dec_body_opt = dec_ast_info.as_ref().map(|(_, b)| *b);
    let dec_key_name = match &key_name {
        Some(k) if dec_ast_params.contains(k) => Some(k.clone()),
        Some(_) => dec_ast_params
            .iter()
            .find(|p| is_key_name(p))
            .cloned(),
        None => None,
    };
    if key_name.is_some() && dec_key_name.is_none() {
        return Err(format!("cannot infer key parameter for {dec_role}"));
    }
    let ct_name = roles
        .and_then(|r| r.ct.first().cloned())
        .filter(|n| dec_ast_params.contains(n))
        .or_else(|| {
            dec_ast_params
                .iter()
                .find(|p| dec_key_name.as_deref() != Some(p.as_str()))
                .cloned()
        })
        .ok_or_else(|| format!("cannot infer ciphertext parameter for {dec_role}"))?;
    let key_info_param = key_name.as_ref().and_then(|k| {
        enc_info
            .params
            .iter()
            .find(|p| p.name == *k)
            .or_else(|| enc_info.params.first())
    });
    let msg_info_param = enc_info
        .params
        .iter()
        .find(|p| p.name == msg_name)
        .or_else(|| enc_info.params.last());
    let key_domain = if let Some(kg) = method_role(scheme, "keygen")
        && !matches!(kg.canon_ret, CanonType::Any)
    {
        canon_to_domain(&kg.canon_ret)?
    } else if let Some(p) = key_info_param {
        canon_to_domain(&p.canon_ty)?
    } else if key_name.is_none() {
        // Keyless Codec: single dummy key keeps the canonical two-parameter Core ABI.
        CDomain::Nat(1)
    } else {
        CDomain::AnyNat
    };
    let msg_domain = match msg_info_param {
        Some(p) => canon_to_domain(&p.canon_ty)?,
        None => CDomain::AnyNat,
    };
    // AUD-KRN-11: Validate explicit bit widths (including w > 63 which erase to AnyNat)
    // and ciphertext/return domain compatibility before lowering.
    let key_canon_ty = method_role(scheme, "keygen")
        .filter(|kg| !matches!(kg.canon_ret, CanonType::Any))
        .map(|kg| &kg.canon_ret)
        .or_else(|| key_info_param.map(|p| &p.canon_ty));
    let msg_canon_ty = msg_info_param.map(|p| &p.canon_ty);
    let enc_ret_ty = &enc_info.canon_ret;
    let dec_ct_param_ty = dec_info
        .params
        .iter()
        .find(|p| p.name == ct_name)
        .map(|p| &p.canon_ty);
    let dec_ret_ty = &dec_info.canon_ret;

    let key_bw = key_canon_ty.and_then(explicit_bit_width);
    let msg_bw = msg_canon_ty.and_then(explicit_bit_width);
    let enc_ret_bw = explicit_bit_width(enc_ret_ty);
    let dec_ct_bw = dec_ct_param_ty.and_then(explicit_bit_width);
    let dec_ret_bw = explicit_bit_width(dec_ret_ty);
    if let (Some(ew), Some(dw)) = (enc_ret_bw, dec_ct_bw)
        && ew != dw
    {
        return Err(format!(
            "ciphertext bit-width mismatch between {enc_role} return Bits({ew}) and {dec_role} param Bits({dw})"
        ));
    }
    if let (Some(ew), Some(mw)) = (enc_ret_bw, msg_bw)
        && ew < mw
    {
        return Err(format!(
            "ciphertext width Bits({ew}) is strictly smaller than plaintext width Bits({mw}); round-trip cannot hold"
        ));
    }
    if let (Some(drw), Some(mw)) = (dec_ret_bw, msg_bw)
        && drw != mw
    {
        return Err(format!(
            "{dec_role} return width Bits({drw}) disagrees with plaintext width Bits({mw})"
        ));
    }
    if let (Some(klw), Some(mlw)) = (
        key_canon_ty.and_then(explicit_elem_bit_width),
        msg_canon_ty.and_then(explicit_elem_bit_width),
    ) && klw != mlw
    {
        return Err(format!(
            "list element bit-width mismatch between key (Bits({klw})) and message (Bits({mlw}))"
        ));
    }
    if !matches!(enc_ret_ty, CanonType::Any)
        && let Ok(ct_dom) = canon_to_domain(enc_ret_ty)
    {
        if let (CDomain::Nat(ct_n), CDomain::Nat(m_n)) = (&ct_dom, &msg_domain)
            && ct_n < m_n
        {
            return Err(format!(
                "ciphertext domain size {ct_n} is strictly smaller than message domain size {m_n}"
            ));
        }
        if let Some(d_ct_ty) = dec_ct_param_ty
            && !matches!(d_ct_ty, CanonType::Any)
            && let Ok(d_ct_dom) = canon_to_domain(d_ct_ty)
            && ct_dom != d_ct_dom
        {
            return Err(format!(
                "ciphertext domain `{ct_dom:?}` from {enc_role} disagrees with {dec_role} input domain `{d_ct_dom:?}`"
            ));
        }
    }
    let mut enc_env = BTreeMap::new();
    enc_env.insert(msg_name.clone(), CExpr::Var("m".to_string()));
    if let Some(ref k) = key_name {
        enc_env.insert(k.clone(), CExpr::Var("k".to_string()));
    }
    let mut dec_env = BTreeMap::new();
    dec_env.insert(ct_name.clone(), CExpr::Var("c".to_string()));
    if let Some(ref k) = dec_key_name {
        dec_env.insert(k.clone(), CExpr::Var("k".to_string()));
    }
    let key_src = key_name.clone();
    let enc_shapes = shapes_from_method_info(enc_info);
    if let Some(derived) = alias_derivation {
        let mut trace_env = BTreeMap::new();
        if let Some(ref k) = key_name {
            trace_env.insert(k.clone(), CExpr::Var("k".to_string()));
        }
        let steps_owned: Vec<TraceRule> = match override_steps {
            Some(steps) => steps.to_vec(),
            None => derived.steps.clone(),
        };
        let raw_rules = convert_trace_rules(
            &steps_owned,
            &trace_env,
            &enc_shapes,
            &helpers,
            &sbox_tables,
            &sbox_inv_tables,
            key_src.clone(),
        )?;
        let mut rules_inv = flatten_derived_rules(&raw_rules);

        // Certificate encrypt body is the real Lowerer lowering of the user's
        // encrypt AST body (not reconstructed from the trace).
        let enc_body_exp = expand_for_stmts(&enc_body)?;
        let mut no_comp = None;
        let mut enc_pre: Option<CExpr> = None;
        let mut enc_lower = Lowerer {
            helpers: helpers.clone(),
            sbox_tables: sbox_tables.clone(),
            sbox_inv_tables: sbox_inv_tables.clone(),
            depth: 0,
            key_src: key_src.clone(),
            helper_bind_x: true,
            bound_c_vars: BTreeSet::new(),
            fresh_counter: 0,
            expected_ret_ring: shape_from_canon(enc_ret_ty).elem_ring_mod(),
        };
        let enc_core = enc_lower.lower_block(
            &enc_body_exp,
            enc_env.clone(),
            enc_shapes.clone(),
            &mut enc_pre,
            &mut no_comp,
        )?;
        if enc_pre.is_some() {
            return Err(
                "derived encrypt lowering produced a precondition not supported by derived kernel proof"
                    .to_string(),
            );
        }

        // Certificate decrypt body is the Lowerer lowering of the derived FnDecl
        // body returned by derive_inverse_with_trace (the code actually executed).
        let dec_body_exp = expand_for_stmts(&derived.decl.body)?;
        let dec_shapes = shapes_from_fn_decl(&derived.decl);
        let mut no_comp2 = None;
        let mut dec_pre: Option<CExpr> = None;
        let mut dec_lower = Lowerer {
            helpers: helpers.clone(),
            sbox_tables: sbox_tables.clone(),
            sbox_inv_tables: sbox_inv_tables.clone(),
            depth: 0,
            key_src: key_src.clone(),
            helper_bind_x: true,
            bound_c_vars: BTreeSet::new(),
            fresh_counter: 0,
            expected_ret_ring: derived
                .decl
                .ret
                .as_ref()
                .map(shape_from_type_expr)
                .and_then(|s| s.elem_ring_mod())
                .or_else(|| msg_canon_ty.and_then(|t| shape_from_canon(t).elem_ring_mod())),
        };
        let dec_core = dec_lower.lower_block(
            &dec_body_exp,
            dec_env.clone(),
            dec_shapes,
            &mut dec_pre,
            &mut no_comp2,
        )?;
        if dec_pre.is_some() {
            return Err(
                "derived decrypt lowering produced a precondition not supported by derived kernel proof"
                    .to_string(),
            );
        }
        // R5-PRV-05: `derive_inverse_with_trace` destructures a final swapped return
        // `return (r, l)` directly into `(r, l) = c` without pushing `TraceRule::SwapPair`.
        // When `override_steps.is_none()` and prepending `SwapPair` makes BOTH lowered
        // `enc_core` and `dec_core` match `compose_derived_fwd` / `compose_derived_inv`,
        // record that explicit `SwapPair` step so Rust & Lean verify the full chain.
        if override_steps.is_none() {
            let enc_norm = normalize_c_expr(&enc_core);
            let dec_norm = normalize_c_expr(&dec_core);
            let direct_ok = enc_norm
                == normalize_c_expr(&compose_derived_fwd(&rules_inv, CExpr::Var("m".into())))
                && dec_norm
                    == normalize_c_expr(&compose_derived_inv(&rules_inv, CExpr::Var("c".into())));
            if !direct_ok {
                let mut with_swap = Vec::with_capacity(rules_inv.len() + 1);
                with_swap.push(DerivedRule::SwapPair);
                with_swap.extend(rules_inv.iter().cloned());
                if enc_norm
                    == normalize_c_expr(&compose_derived_fwd(&with_swap, CExpr::Var("m".into())))
                    && dec_norm
                        == normalize_c_expr(&compose_derived_inv(
                            &with_swap,
                            CExpr::Var("c".into()),
                        ))
                {
                    rules_inv = with_swap;
                }
            }
        }
        if let (Some(kw), Some(mw)) = (key_bw, msg_bw)
            && kw != mw
            && (cexpr_contains_xor(&enc_core) || cexpr_contains_xor(&dec_core))
        {
            return Err(format!(
                "mismatched bitvector widths in XOR scheme: key is Bits({kw}) vs message is Bits({mw})"
            ));
        }
        return Ok((
            CCScheme {
                scheme_name: scheme.qualified_name.clone(),
                kind,
                key_domain,
                msg_domain,
                encrypt: CCMethod {
                    params: vec!["m".to_string(), "k".to_string()],
                    body: enc_core,
                    precondition: enc_pre,
                },
                decrypt: CCMethod {
                    params: vec!["c".to_string(), "k".to_string()],
                    body: dec_core,
                    precondition: dec_pre,
                },
            },
            Some(rules_inv),
        ));
    }
    let dec_body = dec_body_opt
        .ok_or_else(|| format!("{dec_role} method `{}` AST body not found", dec_info.name))?;
    let enc_body_exp = expand_for_stmts(&enc_body)?;
    let mut no_comp = None;
    let mut enc_pre: Option<CExpr> = None;
    let mut enc_lower = Lowerer {
        helpers: helpers.clone(),
        sbox_tables: sbox_tables.clone(),
        sbox_inv_tables: sbox_inv_tables.clone(),
        depth: 0,
        key_src: key_src.clone(),
        helper_bind_x: true,
        bound_c_vars: BTreeSet::new(),
        fresh_counter: 0,
        expected_ret_ring: shape_from_canon(enc_ret_ty).elem_ring_mod(),
    };
    let enc_core = enc_lower.lower_block(
        &enc_body_exp,
        enc_env,
        enc_shapes,
        &mut enc_pre,
        &mut no_comp,
    )?;
    let dec_body_exp = expand_for_stmts(&dec_body)?;
    let dec_shapes = shapes_from_method_info(dec_info);
    let mut no_comp2 = None;
    let mut dec_pre: Option<CExpr> = None;
    let mut dec_lower = Lowerer {
        helpers,
        sbox_tables,
        sbox_inv_tables,
        depth: 0,
        key_src,
        helper_bind_x: true,
        bound_c_vars: BTreeSet::new(),
        fresh_counter: 0,
        expected_ret_ring: shape_from_canon(dec_ret_ty).elem_ring_mod(),
    };
    let dec_core = dec_lower.lower_block(
        &dec_body_exp,
        dec_env,
        dec_shapes,
        &mut dec_pre,
        &mut no_comp2,
    )?;
    // AUD-KRN-11: Reject cross-width scalar XOR schemes (`Bits(128) xor Bits(8)`).
    if let (Some(kw), Some(mw)) = (key_bw, msg_bw)
        && kw != mw
        && (cexpr_contains_xor(&enc_core) || cexpr_contains_xor(&dec_core))
    {
        return Err(format!(
            "mismatched bitvector widths in XOR scheme: key is Bits({kw}) vs message is Bits({mw})"
        ));
    }
    // AUD-COR-43: When `encrypt` returns a bounded `Byte` or `Bits(w <= 63)` type, `.oven`
    // runtime enforces `0 <= ct < 2^w` (unreduced `Byte + Byte` overflows at runtime instead of
    // wrapping mod 256!). Enforce `enc_core < bound` in `enc_pre` whenever `enc_core` is not
    // structurally guaranteed to stay within `[0, bound)`, and reject raw `Nat.sub` underflow.
    if let Some(ew) = enc_ret_bw
        && ew > 0
        && ew <= 63
    {
        let bound = 1u64 << ew;
        let key_nat = match key_domain {
            CDomain::Nat(n) => Some(n),
            _ => None,
        };
        let msg_nat = match msg_domain {
            CDomain::Nat(n) => Some(n),
            _ => None,
        };
        if !cexpr_guaranteed_lt_bound(&enc_core, bound, key_nat, msg_nat) {
            let range_check = CExpr::Lt(Box::new(enc_core.clone()), Box::new(CExpr::NatLit(bound)));
            enc_pre = Some(match enc_pre.take() {
                None => range_check,
                Some(p) => CExpr::BAnd(Box::new(p), Box::new(range_check)),
            });
        }
        if cexpr_contains_raw_sub(&enc_core) {
            return Err(format!(
                "unreduced subtraction in `{enc_role}` returning bounded `Bits({ew})`/`Byte` can underflow at runtime; use explicit modular reduction"
            ));
        }
    }
    Ok((
        CCScheme {
            scheme_name: scheme.qualified_name.clone(),
            kind,
            key_domain,
            msg_domain,
            encrypt: CCMethod {
                params: vec!["m".to_string(), "k".to_string()],
                body: enc_core,
                precondition: enc_pre,
            },
            decrypt: CCMethod {
                params: vec!["c".to_string(), "k".to_string()],
                body: dec_core,
                precondition: dec_pre,
            },
        },
        None,
    ))
}
