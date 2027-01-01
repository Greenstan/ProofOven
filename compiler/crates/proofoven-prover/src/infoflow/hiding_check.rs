use proofoven_ir::call_schema::{hiding_key_arg_indices, resolve_call_args_aead_flex};
use proofoven_ir::scheme_roles::{PrimitiveRole, resolve_call_schema, scheme_info_to_role};
use proofoven_ir::schemes::{SchemeKind, canonical_method_role};
use proofoven_syntax::{CallArg, Expr};
use super::expr_predicates::{is_literal_expr, is_zero_expr_in_env};
use super::lattice::{FlowVal, Label};
use super::scheme_helpers::{arg_idx_for_expr, callee_path, find_scheme_method_info, is_pk_crypto_namespace, is_unkeyed_hiding_name, lookup_scheme_info_scoped, resolve_declared_key_arg, resolve_declared_msg_arg, split_path_owner};
use super::state::{InfoFlowAnalyzer, ScopeEnv};

impl InfoFlowAnalyzer {
    /// Verifies that a hiding builtin call genuinely hides its message (e.g.
    /// symmetric ciphers require a secret, non-constant, non-zero key; PKE
    /// requires a non-constant, non-zero public key; invalid arities/named args
    /// fail closed).
    pub(super) fn hiding_call_actually_hides(
        &self,
        callee: &Expr,
        args: &[CallArg],
        arg_vals: &[FlowVal],
        env: &ScopeEnv,
        scope: &[String],
    ) -> bool {
        let raw = callee_path(callee);
        let canon = self.canonicalize_path(&raw, env, scope);
        let tail_lc = canon
            .rsplit('.')
            .next()
            .unwrap_or(&canon)
            .to_ascii_lowercase();
        let owner_opt = canon.rsplit_once('.').map(|(o, _)| o);
        let raw_root = raw.split('.').next().unwrap_or(&raw);
        let is_pk_owner = owner_opt.is_some_and(is_pk_crypto_namespace)
            || env.pk_crypto_owners.contains(raw_root);

        // 0. Declared scheme methods on canonical (non-aliased) paths — checked first
        //    so `@roles(...)` and `is_aead` metadata govern both positional and named args
        //    (e.g. `FooBar.enc(m = secret, k = key)` for `AEAD`/`SymEnc`, `ToyKEM.encapsulate(pk)`).
        if let Some((Some(owner), method)) = split_path_owner(&canon) {
            if let Some(info) = lookup_scheme_info_scoped(&self.schemes, &owner, scope) {
                let role = canonical_method_role(&method);
                let prim_role = scheme_info_to_role(info);
                let schema_callee = format!("{}.{method}", info.qualified_name);
                let schema = resolve_call_schema(&schema_callee, args.len(), &self.schemes);
                return match (prim_role, role) {
                    (PrimitiveRole::Aead | PrimitiveRole::SymEnc, Some("encrypt"))
                    | (PrimitiveRole::Mac, Some("tag")) => {
                        if args.len() < 2 {
                            return false;
                        }
                        let Some((key_expr, kv)) = resolve_declared_key_arg(
                            info,
                            &method,
                            role,
                            schema.key_idx,
                            0,
                            args,
                            arg_vals,
                        ) else {
                            return false;
                        };
                        if is_literal_expr(key_expr) || is_zero_expr_in_env(key_expr, env) {
                            return false;
                        }
                        !kv.is_known_zero && !kv.is_known_constant && kv.label() == Label::Secret
                    }
                    (PrimitiveRole::Pke, Some("encrypt"))
                    | (PrimitiveRole::Kem, Some("encapsulate")) => {
                        if args.is_empty() {
                            return false;
                        }
                        let Some((key_expr, kv)) = resolve_declared_key_arg(
                            info,
                            &method,
                            role,
                            schema.key_idx,
                            0,
                            args,
                            arg_vals,
                        ) else {
                            return false;
                        };
                        if is_literal_expr(key_expr) || is_zero_expr_in_env(key_expr, env) {
                            return false;
                        }
                        !kv.is_known_zero && !kv.is_known_constant
                    }
                    (PrimitiveRole::Signature, Some("sign")) => {
                        if args.len() < 2 {
                            return false;
                        }
                        let Some((sk_expr, sk_val)) = resolve_declared_key_arg(
                            info,
                            &method,
                            role,
                            schema.key_idx,
                            0,
                            args,
                            arg_vals,
                        ) else {
                            return false;
                        };
                        if is_literal_expr(sk_expr)
                            || is_zero_expr_in_env(sk_expr, env)
                            || sk_val.is_known_zero
                            || sk_val.is_known_constant
                            || sk_val.label() != Label::Secret
                        {
                            return false;
                        }
                        // Signatures authenticate messages; they do not hide secret messages.
                        let msg_idx = schema.msg_idx.unwrap_or(1);
                        let key_param_name = schema.key_idx.and_then(|ki| {
                            find_scheme_method_info(info, &method, role)
                                .and_then(|m| m.params.get(ki))
                                .map(|p| p.name.as_str())
                        });
                        if args.iter().any(|a| a.name.is_some()) {
                            let Some((_, msg_val)) = resolve_declared_msg_arg(
                                info,
                                &method,
                                role,
                                schema.msg_idx,
                                1,
                                args,
                                arg_vals,
                            ) else {
                                return false;
                            };
                            if msg_val.label() == Label::Secret {
                                return false;
                            }
                            let key_idx = schema.key_idx.unwrap_or(0);
                            args.iter().enumerate().all(|(i, a)| {
                                let is_key = match (a.name.as_deref(), key_param_name) {
                                    (Some(an), Some(kn)) => an == kn,
                                    (Some(_), None) => false,
                                    (None, _) => i == key_idx,
                                };
                                is_key || arg_vals.get(i).is_some_and(|v| v.label() != Label::Secret)
                            })
                        } else {
                            let Some(msg_val) = arg_vals.get(msg_idx) else {
                                return false;
                            };
                            let key_idx = schema.key_idx.unwrap_or(0);
                            msg_val.label() != Label::Secret
                                && arg_vals.iter().enumerate().all(|(i, v)| {
                                    i == key_idx || v.label() != Label::Secret
                                })
                        }
                    }
                    (PrimitiveRole::Hash, Some("hash")) => !args.is_empty(),
                    (PrimitiveRole::Unknown, Some("commit"))
                        if info.effective_kind == Some(SchemeKind::Commitment) =>
                    {
                        !args.is_empty()
                    }
                    _ => false,
                };
            }
        }

        // 1. Canonical primitive schema validation (fail closed on any schema error).
        let resolved = match resolve_call_args_aead_flex(&canon, args) {
            Ok(resolved) => resolved,
            Err(_) => return false,
        };
        if matches!(tail_lc.as_str(), "sign" | "ds_sign") {
            let [sk_expr, msg_expr] = resolved.as_slice() else {
                return false;
            };
            if is_literal_expr(sk_expr) || is_zero_expr_in_env(sk_expr, env) {
                return false;
            }
            let Some(sk_val) = arg_idx_for_expr(args, sk_expr).and_then(|ai| arg_vals.get(ai))
            else {
                return false;
            };
            if sk_val.is_known_zero
                || sk_val.is_known_constant
                || sk_val.label() != Label::Secret
            {
                return false;
            }
            // Signatures authenticate messages; they do not hide secret messages.
            let Some(msg_val) = arg_idx_for_expr(args, msg_expr).and_then(|ai| arg_vals.get(ai))
            else {
                return false;
            };
            return msg_val.label() != Label::Secret;
        }
        if let Some(key_indices) = hiding_key_arg_indices(&canon, resolved.len()) {
            let is_pke = matches!(tail_lc.as_str(), "pke_enc" | "aenc") || is_pk_owner;
            for &idx in key_indices {
                let Some(key_expr) = resolved.get(idx) else {
                    return false;
                };
                let key_val = arg_idx_for_expr(args, key_expr).and_then(|ai| arg_vals.get(ai));
                if is_literal_expr(key_expr) || is_zero_expr_in_env(key_expr, env) {
                    return false;
                }
                if let Some(kv) = key_val {
                    if kv.is_known_zero || kv.is_known_constant {
                        return false;
                    }
                    if !is_pke && kv.label() != Label::Secret {
                        return false;
                    }
                } else if !is_pke {
                    return false;
                }
            }
            return true;
        }

        // 2. Exact public-key namespace encryption calls (e.g. `PKE.encrypt_batch`).
        if is_pk_owner && matches!(tail_lc.as_str(), "encrypt" | "encrypt_batch" | "enc") {
            if args.is_empty() {
                return false;
            }
            let named_key_indices: Vec<usize> = args
                .iter()
                .enumerate()
                .filter_map(|(i, a)| {
                    let n = a.name.as_deref()?;
                    matches!(n.to_ascii_lowercase().as_str(), "pk" | "pubkey" | "key")
                        .then_some(i)
                })
                .collect();
            let ki = if !named_key_indices.is_empty() {
                if named_key_indices.len() != 1 {
                    return false;
                }
                named_key_indices[0]
            } else if args[0].name.is_none() {
                0
            } else {
                return false;
            };
            let key_expr = &args[ki].value.node;
            if is_literal_expr(key_expr) || is_zero_expr_in_env(key_expr, env) {
                return false;
            }
            let Some(kv) = arg_vals.get(ki) else {
                return false;
            };
            if kv.is_known_zero || kv.is_known_constant {
                return false;
            }
            return true;
        }

        // 2a. Exact threshold/homomorphic operations on verified PK namespaces (e.g. `ElGamal.ThresholdExp`).
        if is_pk_owner
            && matches!(
                tail_lc.as_str(),
                "partial_dec_with_proof" | "combine_dlog_small" | "rerand_mul" | "hom_add"
            )
        {
            return !args.is_empty();
        }

        // 2b. Exact `aead_seal` keyed symmetric primitive compatibility
        // (`w5_infoflow_tests.rs:941`; not yet listed in `call_schema.rs`).
        if tail_lc == "aead_seal" {
            if !(2..=4).contains(&args.len()) || args.iter().any(|a| a.name.is_some()) {
                return false;
            }
            let key_expr = &args[0].value.node;
            if is_literal_expr(key_expr) || is_zero_expr_in_env(key_expr, env) {
                return false;
            }
            let Some(kv) = arg_vals.first() else {
                return false;
            };
            return !kv.is_known_zero && !kv.is_known_constant && kv.label() == Label::Secret;
        }

        // 3. Explicit exact unkeyed-hiding allowlist.
        if is_unkeyed_hiding_name(&tail_lc) {
            return !args.is_empty();
        }

        // 4. Everything else fails closed.
        false
    }
}
