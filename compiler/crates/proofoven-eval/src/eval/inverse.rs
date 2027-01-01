use super::session::EvalSession;
use super::types::SchemeInverseRedirect;
use crate::value::Value;
use proofoven_ir::names::{QualifiedName, display_from_any_internal};
use proofoven_ir::schemes::{SchemeInfo, SchemeKind, SchemeMethodInfo};
use proofoven_syntax::{SourceFile, TypeExpr};

fn scheme_method_not_invertible_reason(
    info: &SchemeInfo,
    kind: SchemeKind,
    role: Option<&str>,
    method: &SchemeMethodInfo,
) -> Option<String> {
    if info.one_way {
        return Some(format!(
            "scheme `{}` is marked @one_way and cannot be inverted",
            info.name
        ));
    }
    match kind {
        SchemeKind::PKE => Some(match role {
            Some("encrypt") => format!(
                "public-key encryption: inverting `{}.encrypt` needs `sk`; call `{}.decrypt(sk, ct)`",
                info.name, info.name
            ),
            Some("decrypt") => format!(
                "public-key decryption: inverting `{}.decrypt` needs `sk`; use `{}.encrypt(pk, m)` with the public key",
                info.name, info.name
            ),
            _ => format!(
                "public-key scheme `{}` is not invertible without its secret key",
                info.name
            ),
        }),
        SchemeKind::KEM => Some(format!(
            "key encapsulation: `{}.{}` is randomized / needs the decapsulation key; call `{}.decapsulate(sk, ct)`",
            info.name, method.name, info.name
        )),
        SchemeKind::Sig => Some(format!(
            "signature scheme: `{}.{}` is one-way; verify with `{}.verify(pk, m, sig)`",
            info.name, method.name, info.name
        )),
        SchemeKind::MAC => Some(format!(
            "message authentication code: `{}.{}` is one-way; verify with `{}.verify(k, m, tag)`",
            info.name, method.name, info.name
        )),
        SchemeKind::Hash => Some(format!(
            "hash function: `{}.{}` is one-way and cannot be inverted",
            info.name, method.name
        )),
        SchemeKind::SymEnc | SchemeKind::BlockCipher if info.probabilistic_encrypt => {
            if matches!(role, Some("encrypt") | Some("decrypt")) {
                Some(format!(
                    "probabilistic encryption: `{}.encrypt` is randomized and not a deterministic function; decrypt with `{}.decrypt(k, ct)`",
                    info.name, info.name
                ))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn compute_scheme_remap(
    info: &SchemeInfo,
    source: &SchemeMethodInfo,
    target: &SchemeMethodInfo,
) -> Option<Vec<usize>> {
    if source.params.len() != target.params.len() {
        return None;
    }
    let n = source.params.len();
    let mut remap = vec![usize::MAX; n];
    let mut used = vec![false; target.params.len()];
    for (i, sp) in source.params.iter().enumerate() {
        if let Some(j) = target.params.iter().position(|tp| tp.name == sp.name) {
            if !used[j] {
                remap[i] = j;
                used[j] = true;
            }
        }
    }
    let roles = info.roles.as_ref();
    let msg = roles.and_then(|r| r.msg.as_deref());
    let ct_names: Vec<&str> = roles
        .map(|r| r.ct.iter().map(String::as_str).collect())
        .unwrap_or_default();
    for (i, sp) in source.params.iter().enumerate() {
        if remap[i] != usize::MAX {
            continue;
        }
        if Some(sp.name.as_str()) == msg {
            let cts: Vec<usize> = target
                .params
                .iter()
                .enumerate()
                .filter(|(j, tp)| {
                    !used[*j] && ct_names.iter().any(|c| *c == tp.name.as_str())
                })
                .map(|(j, _)| j)
                .collect();
            if cts.len() == 1 {
                remap[i] = cts[0];
                used[cts[0]] = true;
                continue;
            }
            let unused: Vec<usize> = (0..target.params.len())
                .filter(|j| !used[*j])
                .collect();
            if unused.len() == 1 {
                remap[i] = unused[0];
                used[unused[0]] = true;
                continue;
            }
        } else if ct_names.contains(&sp.name.as_str()) {
            if let Some(msg_name) = msg {
                if let Some(j) = target.params.iter().enumerate().position(|(j, tp)| {
                    !used[j] && tp.name == msg_name
                }) {
                    remap[i] = j;
                    used[j] = true;
                    continue;
                }
            }
            let unused: Vec<usize> = (0..target.params.len())
                .filter(|j| !used[*j])
                .collect();
            if unused.len() == 1 {
                remap[i] = unused[0];
                used[unused[0]] = true;
                continue;
            }
        }
    }
    // Final positional fallback when the parameter counts line up.
    for i in 0..n {
        if remap[i] == usize::MAX && !used[i] {
            remap[i] = i;
            used[i] = true;
        }
    }
    if remap.iter().any(|&j| j == usize::MAX) {
        return None;
    }
    Some(remap)
}

pub(crate) fn make_inverse_value(
    target: Value,
    wrt: Option<String>,
    remap: Option<Vec<usize>>,
    display: String,
) -> Value {
    Value::Inverse {
        target: Box::new(target),
        wrt,
        remap,
        display,
    }
}

pub(crate) fn inverse_parts(
    v: &Value,
) -> Option<(Value, Option<String>, Option<Vec<usize>>, String)> {
    let Value::Inverse {
        target,
        wrt,
        remap,
        display,
    } = v
    else {
        return None;
    };
    Some(((**target).clone(), wrt.clone(), remap.clone(), display.clone()))
}

pub(super) fn is_inverse_value(v: &Value) -> bool {
    matches!(v, Value::Inverse { .. })
}

impl EvalSession {
    pub(super) fn target_params_for(
        &self,
        target: &Value,
    ) -> Result<Vec<(String, Option<TypeExpr>)>, String> {
        match target {
            Value::BuiltinFn(tag) => {
                if let Some(key) = tag.strip_prefix("fn:") {
                    let def = self
                        .fns
                        .get(key)
                        .ok_or_else(|| format!("E_INVERSE_NOT_FOUND: undefined function `{}`", display_from_any_internal(key)))?;
                    Ok(def
                        .params
                        .iter()
                        .map(|p| (p.name.clone(), p.ty.clone()))
                        .collect())
                } else if let Some(key) = tag.strip_prefix("sbox:") {
                    let def = self
                        .sboxes
                        .get(key)
                        .ok_or_else(|| format!("E_INVERSE_NOT_FOUND: undefined sbox `{}`", display_from_any_internal(key)))?;
                    Ok(vec![(def.param.name.clone(), def.param.ty.clone())])
                } else {
                    Err(format!(
                        "E_NOT_INVERTIBLE: builtin `{tag}` is not invertible"
                    ))
                }
            }
            Value::Closure { params, .. } => Ok(params
                .iter()
                .map(|p| (p.name.clone(), p.ty.clone()))
                .collect()),
            other if is_inverse_value(&other) => {
                let display = inverse_parts(&other)
                    .map(|(_, _, _, d)| d)
                    .unwrap_or_else(|| "<inverse>".to_string());
                Err(format!(
                    "E_NOT_INVERTIBLE: inverting `{display}` again is not supported"
                ))
            }
            other => Err(format!(
                "E_INVERSE_NOT_FOUND: cannot invert non-function value of type {}",
                other.type_name()
            )),
        }
    }

    pub(super) fn target_param_count(&self, target: &Value) -> Option<usize> {
        match target {
            Value::BuiltinFn(tag) => {
                if let Some(key) = tag.strip_prefix("fn:") {
                    self.fns.get(key).map(|d| d.params.len())
                } else if tag.starts_with("sbox:") {
                    Some(1)
                } else {
                    None
                }
            }
            Value::Closure { params, .. } => Some(params.len()),
            other if is_inverse_value(other) => inverse_parts(other)
                .and_then(|(t, _, _, _)| self.target_param_count(&t)),
            _ => None,
        }
    }

    pub(super) fn register_scheme_inverse_metadata(&mut self, ast: &SourceFile) {
        let schemes = proofoven_ir::schemes::analyze_all_schemes(ast);
        for info in &schemes {
            let Some(kind) = info.effective_kind else {
                continue;
            };
            let qparts: Vec<&str> = info.qualified_name.split('.').collect();
            let scheme_name = qparts.last().copied().unwrap_or(info.name.as_str());
            let module_path: Vec<String> = qparts[..qparts.len().saturating_sub(1)]
                .iter()
                .map(|s| (*s).to_string())
                .collect();
            let key_for = |method: &str| {
                QualifiedName::new(
                    module_path.clone(),
                    Some(scheme_name.to_string()),
                    method,
                )
                .internal_name()
            };
            let role_method = |role: &str| {
                info.methods
                    .iter()
                    .find(|m| m.role_key.as_deref() == Some(role))
            };
            if let Some(roles) = info.roles.as_ref() {
                for m in &info.methods {
                    let mkey = key_for(&m.name);
                    let wrt_name = match m.role_key.as_deref() {
                        Some("encrypt") | Some("encode") => roles.msg.clone(),
                        Some("decrypt") | Some("decode") => roles.ct.first().cloned(),
                        _ => None,
                    };
                    if let Some(w) = wrt_name {
                        self.scheme_method_wrt.insert(mkey, w);
                    }
                }
            }
            for m in &info.methods {
                let mkey = key_for(&m.name);
                let role = m.role_key.as_deref();
                if let Some(reason) = scheme_method_not_invertible_reason(info, kind, role, m) {
                    self.scheme_inverse_blocked.insert(mkey, reason);
                    continue;
                }
                if !matches!(
                    kind,
                    SchemeKind::SymEnc | SchemeKind::BlockCipher | SchemeKind::Codec
                ) {
                    self.scheme_inverse_blocked.insert(
                        mkey,
                        format!("scheme `{}` ({kind}) is not invertible", info.name),
                    );
                    continue;
                }
                let partner_role = match role {
                    Some("encrypt") => Some("decrypt"),
                    Some("decrypt") => Some("encrypt"),
                    Some("encode") => Some("decode"),
                    Some("decode") => Some("encode"),
                    _ => None,
                };
                if let Some(pr) = partner_role {
                    if let Some(partner) = role_method(pr) {
                        if !partner.is_alias {
                            if let Some(remap) = compute_scheme_remap(info, m, partner) {
                                self.scheme_inverse_redirects.insert(
                                    mkey,
                                    SchemeInverseRedirect {
                                        target_key: key_for(&partner.name),
                                        remap,
                                        display: format!("{}.{}", info.name, partner.name),
                                    },
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    /// Build a first-class inverse value for a function/closure/sbox value.
    pub(crate) fn invert_function_value(
        &mut self,
        target: Value,
        wrt: Option<String>,
    ) -> Result<Value, String> {
        match target {
            Value::BuiltinFn(tag) => {
                if let Some(key) = tag.strip_prefix("fn:") {
                    let wrt = wrt.or_else(|| self.scheme_method_wrt.get(key).cloned());
                    if let Some(redirect) = self.scheme_inverse_redirects.get(key).cloned() {
                        let target_val =
                            Value::BuiltinFn(format!("fn:{}", redirect.target_key));
                        return Ok(make_inverse_value(
                            target_val,
                            None,
                            Some(redirect.remap),
                            redirect.display,
                        ));
                    }
                    if let Some(reason) = self.scheme_inverse_blocked.get(key) {
                        return Err(format!("E_NOT_INVERTIBLE: {reason}"));
                    }
                    if let Some(partner) = self.inverse_pairs.get(key).cloned() {
                        let target_val = if self.fns.contains_key(&partner) {
                            Value::BuiltinFn(format!("fn:{partner}"))
                        } else if self.sboxes.contains_key(&partner) {
                            Value::BuiltinFn(format!("sbox:{partner}"))
                        } else {
                            return Err(format!(
                                "E_INVERSE_NOT_FOUND: inverse `{}` registered for `{}` does not exist",
                                display_from_any_internal(&partner),
                                display_from_any_internal(key)
                            ));
                        };
                        let Some(n) = self.target_param_count(&target_val) else {
                            return Err(format!(
                                "E_NOT_INVERTIBLE: function `{}` has no callable inverse target",
                                display_from_any_internal(key)
                            ));
                        };
                        return Ok(make_inverse_value(
                            target_val,
                            wrt,
                            Some((0..n).collect()),
                            format!("{}^-1", display_from_any_internal(key)),
                        ));
                    }
                    if let Some(def) = self.fns.get(key) {
                        if def.attrs.iter().any(|a| a.name == "one_way") {
                            return Err(format!(
                                "E_NOT_INVERTIBLE: function `{}` is marked @one_way and cannot be inverted",
                                display_from_any_internal(key)
                            ));
                        }
                    }
                    return Ok(make_inverse_value(
                        Value::BuiltinFn(tag.clone()),
                        wrt,
                        None,
                        format!("{}^-1", display_from_any_internal(key)),
                    ));
                }
                if let Some(key) = tag.strip_prefix("sbox:") {
                    return Ok(make_inverse_value(
                        Value::BuiltinFn(tag.clone()),
                        wrt,
                        None,
                        format!("{}^-1", display_from_any_internal(key)),
                    ));
                }
                Err(format!(
                    "E_NOT_INVERTIBLE: builtin `{tag}` is not invertible"
                ))
            }
            Value::Closure { .. } => Ok(make_inverse_value(
                target,
                wrt,
                None,
                "<lambda>^-1".to_string(),
            )),
            other if is_inverse_value(&other) => {
                let display = inverse_parts(&other)
                    .map(|(_, _, _, d)| d)
                    .unwrap_or_else(|| "<inverse>".to_string());
                Err(format!(
                    "E_NOT_INVERTIBLE: inverting `{display}` again is not supported"
                ))
            }
            other => Err(format!(
                "E_INVERSE_NOT_FOUND: cannot invert non-function value of type {}",
                other.type_name()
            )),
        }
    }
}
