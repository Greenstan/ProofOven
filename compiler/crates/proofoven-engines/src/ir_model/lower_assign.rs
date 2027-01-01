use proofoven_ir::scheme_roles::{resolve_call_schema, PrimitiveRole};
use proofoven_syntax::{Expr, Pattern, Spanned};
use std::collections::{BTreeMap, BTreeSet};

use super::ast_scan::{collect_expr_idents, expr_callee_path, pattern_single_ident};
use super::inline::{expand_user_fns_in_expr_budget, MAX_INLINE_EXPANSIONS};
use super::lower_ctx::LowerCtx;
use super::recv::PendingSend;
use super::sanitize::sanitize_ident;
use super::terms::{clear_role_var_state, detect_keystream_use, pending_send_wire_var};
use super::types::{ModelError, RecvExpect, RecvPatternItem, RoleStep, SymTerm};

impl<'a> LowerCtx<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_assign_stmt(
        &mut self,
        party: &str,
        pattern: &Pattern,
        value: &Spanned<Expr>,
        known_by_role: &mut BTreeMap<String, BTreeSet<String>>,
        raw_env_by_role: &mut BTreeMap<String, BTreeMap<String, SymTerm>>,
        adec_alias_by_role: &mut BTreeMap<String, BTreeMap<String, SymTerm>>,
        var_origin_by_role: &mut BTreeMap<String, BTreeMap<String, String>>,
        fixed_width_by_role: &mut BTreeMap<String, BTreeSet<String>>,
        emitted_session_keys: &mut BTreeSet<String>,
        ks_counter: &mut usize,
        recv_expect_by_role_var: &BTreeMap<(String, String), RecvExpect>,
        pending_sends: &[PendingSend],
    ) -> Result<Vec<RoleStep>, ModelError> {
        let mut out = Vec::new();
        let exp_val = expand_user_fns_in_expr_budget(
            &value.node,
            self.user_fns,
            0,
            &mut self.fn_inline_budget,
        );
        if !self.user_fns.is_empty() && self.fn_inline_budget == 0 {
            self.unsupported.push(format!(
                "user function inline expansion budget {MAX_INLINE_EXPANSIONS} exceeded"
            ));
        }
        // If RHS uses any session key not yet emitted, generate it in `party`.
        let mut refs = BTreeSet::new();
        collect_expr_idents(&exp_val, &mut refs);
        for r in refs {
            let sr = sanitize_ident(&r)?;
            if self.session_keys.contains(&sr) && emitted_session_keys.insert(sr.clone()) {
                out.push(RoleStep::FreshSessionKey { var: sr.clone() });
                clear_role_var_state(
                    party,
                    &sr,
                    fixed_width_by_role,
                    adec_alias_by_role,
                    var_origin_by_role,
                    raw_env_by_role,
                );
                known_by_role
                    .entry(party.to_string())
                    .or_default()
                    .insert(sr.clone());
                var_origin_by_role
                    .entry(party.to_string())
                    .or_default()
                    .insert(sr.clone(), party.to_string());
                fixed_width_by_role
                    .entry(party.to_string())
                    .or_default()
                    .insert(sr);
            }
        }

        let env = raw_env_by_role.get(party).cloned().unwrap_or_default();
        let adec_env = adec_alias_by_role.get(party).cloned().unwrap_or_default();
        let fw_set = fixed_width_by_role.get(party).cloned().unwrap_or_default();
        let prev_origins = var_origin_by_role.get(party).cloned().unwrap_or_default();
        let term = self.lower_expr(party, &value.node, &env, &adec_env, &fw_set, 0)?;

        // Handle tuple destructuring `(a, b) = PKE_Dec(sk, m)` or `(a, b) = (x, y)`
        // via exact positional dataflow.
        if let Pattern::Tuple(pats) = pattern {
            let mut names = Vec::with_capacity(pats.len());
            for p in pats {
                match p {
                    Pattern::Ident(id) => names.push(Some(sanitize_ident(id)?)),
                    Pattern::Wildcard => names.push(None),
                    other => {
                        return Err(ModelError::UnsupportedConstruct(format!(
                            "unsupported nested LHS pattern in symbolic protocol: {other:?}"
                        )));
                    }
                }
            }
            let extracted: Option<Vec<SymTerm>> = match &term {
                SymTerm::Tuple(elems) if elems.len() == names.len() => Some(elems.clone()),
                SymTerm::Adec { ct, .. } => {
                    if let SymTerm::Var(ct_var) = ct.as_ref() {
                        match recv_expect_by_role_var.get(&(party.to_string(), ct_var.clone())) {
                            Some(RecvExpect::AencTuple { items })
                                if items.len() == names.len() =>
                            {
                                Some(
                                    items
                                        .iter()
                                        .map(|it| match it {
                                            RecvPatternItem::BindVar(v)
                                            | RecvPatternItem::CheckVar(v) => {
                                                SymTerm::Var(v.clone())
                                            }
                                            RecvPatternItem::BindPeer
                                            | RecvPatternItem::CheckPeer => {
                                                let peer = pending_sends
                                                    .iter()
                                                    .enumerate()
                                                    .find(|(si, (_, to, mv, _, _, _))| {
                                                        to == party
                                                            && pending_send_wire_var(*si, mv)
                                                                == *ct_var
                                                    })
                                                    .map(|(_, (from, ..))| from.clone())
                                                    .unwrap_or_default();
                                                SymTerm::PartyId(peer)
                                            }
                                        })
                                        .collect(),
                                )
                            }
                            _ => None,
                        }
                    } else {
                        None
                    }
                }
                SymTerm::Sdec { ct, .. } => {
                    if let SymTerm::Var(ct_var) = ct.as_ref() {
                        pending_sends
                            .iter()
                            .enumerate()
                            .find(|(si, (_, to, mv, _, _, _))| {
                                to == party
                                    && pending_send_wire_var(*si, mv) == *ct_var
                            })
                            .and_then(|(_, (_, _, _, _, sent_msg, _))| match sent_msg {
                                SymTerm::Senc { msg, .. } => match msg.as_ref() {
                                    SymTerm::Tuple(elems) if elems.len() == names.len() => {
                                        Some(elems.clone())
                                    }
                                    _ => None,
                                },
                                _ => None,
                            })
                    } else {
                        None
                    }
                }
                SymTerm::Senc { .. } if names.len() == 2 => {
                    let is_aead_call = match &value.node {
                        Expr::Call { callee, args, .. } => {
                            expr_callee_path(&callee.node).is_some_and(|path| {
                                resolve_call_schema(&path, args.len(), self.schemes).role
                                    == PrimitiveRole::Aead
                            })
                        }
                        _ => false,
                    };
                    if is_aead_call {
                        Some(vec![
                            term.clone(),
                            SymTerm::FuncApp {
                                name: "aead_tag".to_string(),
                                args: vec![term.clone()],
                            },
                        ])
                    } else {
                        None
                    }
                }
                _ => None,
            };
            let Some(elems) = extracted else {
                return Err(ModelError::UnsupportedConstruct(
                    "tuple destructuring LHS does not match RHS arity/shape".to_string(),
                ));
            };
            let is_adec = matches!(&term, SymTerm::Adec { .. });
            for (opt_name, elem) in names.into_iter().zip(elems.into_iter()) {
                let Some(safe_v) = opt_name else { continue };
                clear_role_var_state(
                    party,
                    &safe_v,
                    fixed_width_by_role,
                    adec_alias_by_role,
                    var_origin_by_role,
                    raw_env_by_role,
                );
                if is_adec {
                    adec_alias_by_role
                        .entry(party.to_string())
                        .or_default()
                        .insert(safe_v.clone(), elem.clone());
                }
                if let SymTerm::Var(src_v) = &elem {
                    if let Some(orig) = prev_origins.get(src_v).cloned() {
                        var_origin_by_role
                            .entry(party.to_string())
                            .or_default()
                            .insert(safe_v.clone(), orig);
                    }
                }
                if matches!(&elem, SymTerm::Hash(_) | SymTerm::Hmac { .. }) {
                    fixed_width_by_role
                        .entry(party.to_string())
                        .or_default()
                        .insert(safe_v.clone());
                }
                raw_env_by_role
                    .entry(party.to_string())
                    .or_default()
                    .insert(safe_v.clone(), elem.clone());
                known_by_role
                    .entry(party.to_string())
                    .or_default()
                    .insert(safe_v.clone());
                if !is_adec {
                    out.push(RoleStep::Bind {
                        var: safe_v,
                        term: elem,
                    });
                }
            }
            return Ok(out);
        }

        let var = pattern_single_ident(pattern)?;
        let safe_var = sanitize_ident(&var)?;
        clear_role_var_state(
            party,
            &safe_var,
            fixed_width_by_role,
            adec_alias_by_role,
            var_origin_by_role,
            raw_env_by_role,
        );

        // Exact decryption/alias dataflow (replaces legacy `_rec` stem heuristic!):
        // When `x = PKE_Dec(sk, ct)` unpacks a ciphertext whose `RecvExpect` binds
        // a single unambiguous non-peer variable (or checks a single variable when
        // none are newly bound), map `x -> Var(target)` in `adec_alias_by_role`.
        if let SymTerm::Adec { ct, .. } = &term {
            if let SymTerm::Var(ct_var) = ct.as_ref() {
                if let Some(expect) =
                    recv_expect_by_role_var.get(&(party.to_string(), ct_var.clone()))
                {
                    let alias_var: Option<&String> = match expect {
                        RecvExpect::AencSingle {
                            item: RecvPatternItem::BindVar(v) | RecvPatternItem::CheckVar(v),
                        } => Some(v),
                        RecvExpect::AencTuple { items } => {
                            let bound: Vec<&String> = items
                                .iter()
                                .filter_map(|it| match it {
                                    RecvPatternItem::BindVar(v) => Some(v),
                                    _ => None,
                                })
                                .collect();
                            if bound.len() == 1 {
                                Some(bound[0])
                            } else if bound.is_empty() {
                                let checked: Vec<&String> = items
                                    .iter()
                                    .filter_map(|it| match it {
                                        RecvPatternItem::CheckVar(v) => Some(v),
                                        _ => None,
                                    })
                                    .collect();
                                if checked.len() == 1 {
                                    Some(checked[0])
                                } else {
                                    None
                                }
                            } else {
                                None
                            }
                        }
                        _ => None,
                    };
                    if let Some(target_v) = alias_var {
                        adec_alias_by_role
                            .entry(party.to_string())
                            .or_default()
                            .insert(safe_var.clone(), SymTerm::Var(target_v.clone()));
                        let orig = prev_origins
                            .get(target_v)
                            .cloned()
                            .unwrap_or_else(|| party.to_string());
                        var_origin_by_role
                            .entry(party.to_string())
                            .or_default()
                            .insert(safe_var.clone(), orig);
                    }
                }
            }
        } else if let SymTerm::Var(src_v) = &term {
            // Propagate origin through variable copy `y = x`.
            if let Some(o) = prev_origins.get(src_v).cloned() {
                var_origin_by_role
                    .entry(party.to_string())
                    .or_default()
                    .insert(safe_var.clone(), o);
            }
            if fw_set.contains(src_v) {
                fixed_width_by_role
                    .entry(party.to_string())
                    .or_default()
                    .insert(safe_var.clone());
            }
        }

        if matches!(&term, SymTerm::Hash(_) | SymTerm::Hmac { .. }) {
            fixed_width_by_role
                .entry(party.to_string())
                .or_default()
                .insert(safe_var.clone());
        }

        // Detect keystream encryption: `c = msg xor ks` where `ks = H(key || nonce)`
        if let SymTerm::Xor { lhs, rhs } = &term {
            if let Some((key, nonce, plaintext)) =
                detect_keystream_use(lhs, rhs, &env)
            {
                *ks_counter += 1;
                let label = match rhs.as_ref() {
                    SymTerm::Var(v) => v.clone(),
                    _ => format!("ks_{}", *ks_counter),
                };
                out.push(RoleStep::KeystreamUse {
                    key,
                    nonce,
                    label,
                    plaintext,
                });
            }
        }

        raw_env_by_role
            .entry(party.to_string())
            .or_default()
            .insert(safe_var.clone(), term.clone());
        known_by_role
            .entry(party.to_string())
            .or_default()
            .insert(safe_var.clone());
        out.push(RoleStep::Bind {
            var: safe_var,
            term,
        });
        Ok(out)
    }
}
