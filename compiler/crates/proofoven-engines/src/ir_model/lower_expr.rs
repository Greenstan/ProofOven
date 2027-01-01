use proofoven_ir::scheme_roles::{resolve_owner_role_with_info, PrimitiveRole};
use proofoven_syntax::{BinOp, CallArg, Expr, UnaryOp};
use std::collections::{BTreeMap, BTreeSet};

use super::ast_scan::{
    expr_callee_path, is_fixed_width_concat_lhs, is_unsupported_prelude_fn, match_key_owner,
};
use super::inline::try_inline_user_fn;
use super::lower_ctx::LowerCtx;
use super::sanitize::{escape_string_tag, resolve_call_args, sanitize_ident};
use super::terms::flatten_tuple;
use super::types::{ModelError, SymTerm};

impl<'a> LowerCtx<'a> {
    pub(super) fn lower_expr(
        &mut self,
        party: &str,
        expr: &Expr,
        env: &BTreeMap<String, SymTerm>,
        adec_env: &BTreeMap<String, SymTerm>,
        fw_set: &BTreeSet<String>,
        depth: usize,
    ) -> Result<SymTerm, ModelError> {
        match expr {
            Expr::Int(n) => Ok(SymTerm::Const(escape_string_tag(&n.to_string()))),
            Expr::BigInt(s) => Ok(SymTerm::Const(escape_string_tag(s))),
            Expr::Bool(b) => Ok(SymTerm::Const(if *b { "c_true".to_string() } else { "c_false".to_string() })),
            Expr::Str(s) => Ok(SymTerm::Const(escape_string_tag(s))),
            Expr::Ident(id) => {
                if id == "g" {
                    self.flags.has_dh = true;
                    return Ok(SymTerm::Gen);
                }
                if let Some(owner) = match_key_owner(id, "pk_", self.parties) {
                    self.flags.has_pke = true;
                    return Ok(SymTerm::PubKey { role: owner });
                }
                if let Some(owner) = match_key_owner(id, "sk_", self.parties) {
                    self.flags.has_pke = true;
                    return Ok(SymTerm::SecKey { role: owner });
                }
                if self.parties.iter().any(|p| p == id) {
                    return Ok(SymTerm::PartyId(id.clone()));
                }
                let safe = sanitize_ident(id)?;
                if let Some(alias) = adec_env.get(&safe) {
                    return Ok(alias.clone());
                }
                if self.shared_keys.contains(&safe) {
                    return Ok(SymTerm::SymKey(safe));
                }
                if self.public_msgs.contains(&safe) {
                    return Ok(SymTerm::PublicMsg(safe));
                }
                Ok(SymTerm::Var(safe))
            }
            Expr::Tuple(items) => {
                let mut lowered = Vec::with_capacity(items.len());
                for it in items {
                    lowered.push(self.lower_expr(party, &it.node, env, adec_env, fw_set, depth)?);
                }
                Ok(SymTerm::Tuple(lowered))
            }
            Expr::Unary { op, expr } => {
                let inner = self.lower_expr(party, &expr.node, env, adec_env, fw_set, depth)?;
                match op {
                    UnaryOp::Neg => Ok(SymTerm::FuncApp {
                        name: "ov_neg".to_string(),
                        args: vec![inner],
                    }),
                    UnaryOp::Not => Ok(SymTerm::FuncApp {
                        name: "ov_not".to_string(),
                        args: vec![inner],
                    }),
                    _ => {
                        self.unsupported.push(format!("unsupported unary op {op:?}"));
                        Ok(inner)
                    }
                }
            }
            Expr::Binary { op, lhs, rhs } => {
                let l = self.lower_expr(party, &lhs.node, env, adec_env, fw_set, depth)?;
                let r = self.lower_expr(party, &rhs.node, env, adec_env, fw_set, depth)?;
                match op {
                    BinOp::Pow => {
                        self.flags.has_dh = true;
                        Ok(SymTerm::DhExp {
                            base: Box::new(l),
                            exp: Box::new(r),
                        })
                    }
                    BinOp::Xor => {
                        self.flags.has_xor = true;
                        Ok(SymTerm::Xor {
                            lhs: Box::new(l),
                            rhs: Box::new(r),
                        })
                    }
                    BinOp::Concat => {
                        if !is_fixed_width_concat_lhs(&lhs.node, &l, fw_set) {
                            self.flags.has_unframed_concat = true;
                        }
                        Ok(flatten_tuple(l, r))
                    }
                    BinOp::Eq => Ok(SymTerm::Eq {
                        lhs: Box::new(l),
                        rhs: Box::new(r),
                    }),
                    _ => {
                        self.unsupported.push(format!("unsupported binary op {op:?}"));
                        Ok(SymTerm::Tuple(vec![l, r]))
                    }
                }
            }
            Expr::Call { callee, args, .. } => {
                let fname = match &callee.node {
                    Expr::Ident(s) => s.as_str(),
                    Expr::Field { base, field } => {
                        let owner_role = expr_callee_path(&base.node)
                            .map(|owner| resolve_owner_role_with_info(&owner, self.schemes))
                            .unwrap_or(PrimitiveRole::Unknown);
                        if owner_role == PrimitiveRole::Aead {
                            if field.eq_ignore_ascii_case("encrypt") {
                                "AEAD_Enc"
                            } else if field.eq_ignore_ascii_case("decrypt") {
                                "AEAD_Dec"
                            } else {
                                self.unsupported.push("indirect call expression".to_string());
                                return Ok(SymTerm::Const("c_unsupported".to_string()));
                            }
                        } else {
                            self.unsupported.push("indirect call expression".to_string());
                            return Ok(SymTerm::Const("c_unsupported".to_string()));
                        }
                    }
                    _ => {
                        self.unsupported.push("indirect call expression".to_string());
                        return Ok(SymTerm::Const("c_unsupported".to_string()));
                    }
                };
                self.lower_call(party, fname, args, env, adec_env, fw_set, depth)
            }
            other => {
                self.unsupported
                    .push(format!("unsupported expression in symbolic protocol: {other:?}"));
                Ok(SymTerm::Const("c_unsupported".to_string()))
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_call(
        &mut self,
        party: &str,
        fname: &str,
        args: &[CallArg],
        env: &BTreeMap<String, SymTerm>,
        adec_env: &BTreeMap<String, SymTerm>,
        fw_set: &BTreeSet<String>,
        depth: usize,
    ) -> Result<SymTerm, ModelError> {
        // Inline straight-line pure user-defined `fn` declarations first; fail closed
        // if a user `fn` cannot be soundly inlined (never emit as a free one-way FuncApp).
        if let Some(decl) = self.user_fns.get(fname) {
            match try_inline_user_fn(
                decl,
                args,
                self.user_fns,
                depth,
                &mut self.fn_inline_budget,
            ) {
                Ok(inlined) => {
                    return self.lower_expr(party, &inlined, env, adec_env, fw_set, depth + 1);
                }
                Err(reason) => {
                    self.unsupported.push(reason);
                    return Ok(SymTerm::Const("c_unsupported".to_string()));
                }
            }
        }

        // Reject known non-injective / length-leaking prelude builtins fail-closed.
        if is_unsupported_prelude_fn(fname) {
            self.unsupported.push(format!(
                "non-injective or length-leaking prelude function `{fname}` unsupported in symbolic protocol"
            ));
            return Ok(SymTerm::Const("c_unsupported".to_string()));
        }

        // Schema-driven named-arg resolution for all supported symbolic primitives.
        let ordered_exprs = match fname {
            "pair_e" | "pairing" | "e" => {
                if let Some(bad) = args.iter().find_map(|a| a.name.as_deref()) {
                    return Err(ModelError::UnsupportedConstruct(format!(
                        "named argument `{bad}` is not supported for `{fname}`"
                    )));
                }
                args.iter().map(|a| &a.value.node).collect::<Vec<_>>()
            }
            "PKE_Enc" | "aenc" | "PKE_Dec" | "adec" | "senc" | "sdec" | "encrypt" | "decrypt"
            | "AEAD_Enc" | "aead_enc" | "AES_GCM_Enc" | "AEAD_Dec" | "aead_dec"
            | "AES_GCM_Dec" | "SHA256" | "H" | "hash" | "HMAC_SHA256" | "HMAC" | "KDF"
            | "hmac" | "kdf" | "Sign" | "sign" | "VerifySig" | "verify_sig" | "diff"
            | "xor_bytes" | "declassify" => resolve_call_args(fname, args)?,
            other => {
                self.unsupported
                    .push(format!("unsupported callable `{other}` in symbolic protocol"));
                return Ok(SymTerm::Const("c_unsupported".to_string()));
            }
        };

        let mut largs = Vec::with_capacity(ordered_exprs.len());
        for expr in ordered_exprs {
            largs.push(self.lower_expr(party, expr, env, adec_env, fw_set, depth)?);
        }
        let missing_arg = |slot: &str| {
            ModelError::UnsupportedConstruct(format!(
                "`{fname}` missing required argument `{slot}`"
            ))
        };
        match fname {
            "PKE_Enc" | "aenc" => {
                self.flags.has_pke = true;
                let mut it = largs.into_iter();
                let pk = it.next().ok_or_else(|| missing_arg("pk"))?;
                let msg = it.next().ok_or_else(|| missing_arg("msg"))?;
                Ok(SymTerm::Aenc {
                    msg: Box::new(msg),
                    pk: Box::new(pk),
                })
            }
            "PKE_Dec" | "adec" => {
                self.flags.has_pke = true;
                let mut it = largs.into_iter();
                let sk = it.next().ok_or_else(|| missing_arg("sk"))?;
                let ct = it.next().ok_or_else(|| missing_arg("ct"))?;
                Ok(SymTerm::Adec {
                    ct: Box::new(ct),
                    sk: Box::new(sk),
                })
            }
            "senc" => {
                // Canonical order from `resolve_call_args`: (msg, key)
                self.flags.has_senc = true;
                let mut it = largs.into_iter();
                let msg = it.next().ok_or_else(|| missing_arg("msg"))?;
                let key = it.next().ok_or_else(|| missing_arg("key"))?;
                Ok(SymTerm::Senc {
                    msg: Box::new(msg),
                    key: Box::new(key),
                })
            }
            "sdec" => {
                // Canonical order from `resolve_call_args`: (ct, key)
                self.flags.has_senc = true;
                let mut it = largs.into_iter();
                let ct = it.next().ok_or_else(|| missing_arg("ct"))?;
                let key = it.next().ok_or_else(|| missing_arg("key"))?;
                Ok(SymTerm::Sdec {
                    ct: Box::new(ct),
                    key: Box::new(key),
                })
            }
            "encrypt" | "AEAD_Enc" | "aead_enc" | "AES_GCM_Enc" => {
                self.flags.has_senc = true;
                let mut it = largs.into_iter();
                let key = it.next().ok_or_else(|| missing_arg("key"))?;
                if it.len() == 1 {
                    let msg = it.next().ok_or_else(|| missing_arg("msg"))?;
                    Ok(SymTerm::Senc {
                        msg: Box::new(msg),
                        key: Box::new(key),
                    })
                } else {
                    let nonce = it.next().ok_or_else(|| missing_arg("nonce"))?;
                    let (ad, msg) = if it.len() == 2 {
                        (
                            Some(it.next().ok_or_else(|| missing_arg("ad"))?),
                            it.next().ok_or_else(|| missing_arg("msg"))?,
                        )
                    } else {
                        (None, it.next().ok_or_else(|| missing_arg("msg"))?)
                    };
                    self.flags.has_hmac = true;
                    let ctx = match ad {
                        Some(ad_term) => SymTerm::Tuple(vec![nonce, ad_term]),
                        None => nonce,
                    };
                    let derived_key = SymTerm::Hmac {
                        key: Box::new(key),
                        msg: Box::new(ctx),
                    };
                    Ok(SymTerm::Senc {
                        msg: Box::new(msg),
                        key: Box::new(derived_key),
                    })
                }
            }
            "decrypt" | "AEAD_Dec" | "aead_dec" | "AES_GCM_Dec" => {
                self.flags.has_senc = true;
                let mut it = largs.into_iter();
                let key = it.next().ok_or_else(|| missing_arg("key"))?;
                if it.len() == 1 {
                    let ct = it.next().ok_or_else(|| missing_arg("ct"))?;
                    Ok(SymTerm::Sdec {
                        ct: Box::new(ct),
                        key: Box::new(key),
                    })
                } else {
                    let nonce = it.next().ok_or_else(|| missing_arg("nonce"))?;
                    let (ad, ct) = if it.len() >= 2 {
                        (
                            Some(it.next().ok_or_else(|| missing_arg("ad"))?),
                            it.next().ok_or_else(|| missing_arg("ct"))?,
                        )
                    } else {
                        (None, it.next().ok_or_else(|| missing_arg("ct"))?)
                    };
                    self.flags.has_hmac = true;
                    let ctx = match ad {
                        Some(ad_term) => SymTerm::Tuple(vec![nonce, ad_term]),
                        None => nonce,
                    };
                    let derived_key = SymTerm::Hmac {
                        key: Box::new(key),
                        msg: Box::new(ctx),
                    };
                    Ok(SymTerm::Sdec {
                        ct: Box::new(ct),
                        key: Box::new(derived_key),
                    })
                }
            }
            "SHA256" | "H" | "hash" => {
                self.flags.has_hash = true;
                let inner = if largs.len() == 1 {
                    largs.remove(0)
                } else {
                    SymTerm::Tuple(largs)
                };
                Ok(SymTerm::Hash(Box::new(inner)))
            }
            "HMAC_SHA256" | "HMAC" | "KDF" | "hmac" | "kdf" => {
                self.flags.has_hmac = true;
                let mut it = largs.into_iter();
                let key = it.next().ok_or_else(|| missing_arg("key"))?;
                let msg = it.next().ok_or_else(|| missing_arg("msg"))?;
                Ok(SymTerm::Hmac {
                    key: Box::new(key),
                    msg: Box::new(msg),
                })
            }
            "Sign" | "sign" => {
                self.flags.has_sign = true;
                let mut it = largs.into_iter();
                let sk = it.next().ok_or_else(|| missing_arg("sk"))?;
                let msg = it.next().ok_or_else(|| missing_arg("msg"))?;
                Ok(SymTerm::Sign {
                    msg: Box::new(msg),
                    sk: Box::new(sk),
                })
            }
            "VerifySig" | "verify_sig" => {
                self.flags.has_sign = true;
                self.unsupported.push(format!(
                    "`{fname}` verification equation is not yet supported by symbolic backends"
                ));
                Ok(SymTerm::FuncApp {
                    name: "ov_verify_sig".to_string(),
                    args: largs,
                })
            }
            "xor_bytes" => {
                self.flags.has_xor = true;
                let mut it = largs.into_iter();
                let lhs = it.next().ok_or_else(|| missing_arg("lhs"))?;
                let rhs = it.next().ok_or_else(|| missing_arg("rhs"))?;
                Ok(SymTerm::Xor {
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                })
            }
            "declassify" => Ok(largs.remove(0)),
            "diff" => {
                self.flags.has_diff = true;
                let mut it = largs.into_iter();
                let left = it.next().ok_or_else(|| missing_arg("left"))?;
                let right = it.next().ok_or_else(|| missing_arg("right"))?;
                Ok(SymTerm::Diff {
                    left: Box::new(left),
                    right: Box::new(right),
                })
            }
            "pair_e" | "pairing" | "e" => {
                self.flags.has_pairing = true;
                let safe = sanitize_ident(fname)?;
                self.extra_fns.insert(safe.clone(), largs.len());
                Ok(SymTerm::FuncApp {
                    name: safe,
                    args: largs,
                })
            }
            _ => unreachable!("handled above"),
        }
    }
}
