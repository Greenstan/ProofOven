use super::state::{canonical_shk, lookup_env_var, EvalOutcome, SessionState};
use super::terms::DTerm;
use crate::ir_model::{ProtocolRole, SymTerm, SymbolicProtocolModel};

/// Evaluate a `SymTerm` inside a concrete role session.
/// Returns `EvalOutcome::Fail` on failed decryption (`adec`/`sdec`) or failed
/// signature verification (`verify`/`checksign`).
pub(super) fn eval_term(
    term: &SymTerm,
    role: &ProtocolRole,
    sess: &SessionState,
    model: &SymbolicProtocolModel,
    diff_left: Option<bool>,
) -> EvalOutcome {
    match term {
        SymTerm::Var(v) => match lookup_env_var(&sess.env, v) {
            Some(val) => EvalOutcome::Ok(val.clone()),
            None => EvalOutcome::Ok(DTerm::Const(v.clone())),
        },
        SymTerm::Const(c) | SymTerm::PublicMsg(c) => EvalOutcome::Ok(DTerm::Const(c.clone())),
        SymTerm::SymKey(k) => {
            if let Some(val) = sess.env.get(k) {
                return EvalOutcome::Ok(val.clone());
            }
            if model.shared_keys.contains(k) {
                let Some(peer) = sess.peer_agent.as_deref() else {
                    return EvalOutcome::Fail;
                };
                return EvalOutcome::Ok(canonical_shk(model, k, &sess.self_agent, peer));
            }
            EvalOutcome::Ok(DTerm::Const(k.clone()))
        }
        SymTerm::PartyId(pid) => {
            if pid == &role.name {
                EvalOutcome::Ok(DTerm::Agent(sess.self_agent.clone()))
            } else if role.peer_role.as_deref() == Some(pid.as_str()) {
                match &sess.peer_agent {
                    Some(p) => EvalOutcome::Ok(DTerm::Agent(p.clone())),
                    None => EvalOutcome::Fail,
                }
            } else {
                EvalOutcome::Ok(DTerm::Agent(pid.clone()))
            }
        }
        SymTerm::PubKey { role: owner } => {
            if owner == &role.name {
                EvalOutcome::Ok(DTerm::Pk(Box::new(DTerm::Sk(sess.self_agent.clone()))))
            } else if role.peer_role.as_deref() == Some(owner.as_str()) {
                match &sess.peer_agent {
                    Some(p) => EvalOutcome::Ok(DTerm::Pk(Box::new(DTerm::Sk(p.clone())))),
                    None => EvalOutcome::Fail,
                }
            } else {
                EvalOutcome::Ok(DTerm::Pk(Box::new(DTerm::Sk(owner.clone()))))
            }
        }
        SymTerm::SecKey { role: owner } => {
            if owner == &role.name {
                EvalOutcome::Ok(DTerm::Sk(sess.self_agent.clone()))
            } else {
                EvalOutcome::Ok(DTerm::Sk(owner.clone()))
            }
        }
        SymTerm::Gen => EvalOutcome::Ok(DTerm::Dh { exps: Vec::new() }),
        SymTerm::Tuple(xs) => {
            let mut items = Vec::with_capacity(xs.len());
            for x in xs {
                match eval_term(x, role, sess, model, diff_left) {
                    EvalOutcome::Ok(v) => items.push(v),
                    EvalOutcome::Fail => return EvalOutcome::Fail,
                }
            }
            EvalOutcome::Ok(DTerm::Tuple(items))
        }
        SymTerm::Aenc { msg, pk } => {
            let EvalOutcome::Ok(m) = eval_term(msg, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            let EvalOutcome::Ok(k) = eval_term(pk, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            EvalOutcome::Ok(DTerm::Aenc {
                msg: Box::new(m),
                pk: Box::new(k),
            })
        }
        SymTerm::Adec { ct, sk } => {
            let EvalOutcome::Ok(c) = eval_term(ct, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            let EvalOutcome::Ok(k) = eval_term(sk, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            match c {
                DTerm::Aenc { msg, pk } => {
                    if *pk == DTerm::Pk(Box::new(k)) {
                        EvalOutcome::Ok(*msg)
                    } else {
                        EvalOutcome::Fail
                    }
                }
                _ => EvalOutcome::Fail,
            }
        }
        SymTerm::Senc { msg, key } => {
            let EvalOutcome::Ok(m) = eval_term(msg, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            let EvalOutcome::Ok(k) = eval_term(key, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            EvalOutcome::Ok(DTerm::Senc {
                msg: Box::new(m),
                key: Box::new(k),
            })
        }
        SymTerm::Sdec { ct, key } => {
            let EvalOutcome::Ok(c) = eval_term(ct, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            let EvalOutcome::Ok(k) = eval_term(key, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            match c {
                DTerm::Senc { msg, key: enc_k } if *enc_k == k => EvalOutcome::Ok(*msg),
                _ => EvalOutcome::Fail,
            }
        }
        SymTerm::Hash(x) => {
            let EvalOutcome::Ok(v) = eval_term(x, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            EvalOutcome::Ok(DTerm::Hash(Box::new(v)))
        }
        SymTerm::Hmac { key, msg } => {
            let EvalOutcome::Ok(k) = eval_term(key, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            let EvalOutcome::Ok(m) = eval_term(msg, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            EvalOutcome::Ok(DTerm::Hmac {
                key: Box::new(k),
                msg: Box::new(m),
            })
        }
        SymTerm::Sign { msg, sk } => {
            let EvalOutcome::Ok(m) = eval_term(msg, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            let EvalOutcome::Ok(k) = eval_term(sk, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            EvalOutcome::Ok(DTerm::Sign {
                msg: Box::new(m),
                sk: Box::new(k),
            })
        }
        SymTerm::DhExp { base, exp } => {
            let EvalOutcome::Ok(b) = eval_term(base, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            let EvalOutcome::Ok(e) = eval_term(exp, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            EvalOutcome::Ok(DTerm::dh_exp(b, e))
        }
        SymTerm::Xor { lhs, rhs } => {
            let EvalOutcome::Ok(l) = eval_term(lhs, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            let EvalOutcome::Ok(r) = eval_term(rhs, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            EvalOutcome::Ok(DTerm::xor_canonical(l, r))
        }
        SymTerm::Diff { left, right } => match diff_left {
            Some(true) | None => eval_term(left, role, sess, model, diff_left),
            Some(false) => eval_term(right, role, sess, model, diff_left),
        },
        SymTerm::Eq { lhs, rhs } => {
            let EvalOutcome::Ok(l) = eval_term(lhs, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            let EvalOutcome::Ok(r) = eval_term(rhs, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            if l == r {
                EvalOutcome::Ok(DTerm::Const("c_true".to_string()))
            } else {
                EvalOutcome::Ok(DTerm::Const("c_false".to_string()))
            }
        }
        SymTerm::FuncApp { name, args } => {
            let mut vals = Vec::with_capacity(args.len());
            for a in args {
                match eval_term(a, role, sess, model, diff_left) {
                    EvalOutcome::Ok(v) => vals.push(v),
                    EvalOutcome::Fail => return EvalOutcome::Fail,
                }
            }
            // Signature verification primitives: Verify/checksign
            if (name == "verify" || name == "Verify") && vals.len() == 3 {
                // verify(sig, msg, pk)
                if let (DTerm::Sign { msg, sk }, expected_msg, pk) = (&vals[0], &vals[1], &vals[2]) {
                    if msg.as_ref() == expected_msg && &DTerm::Pk(sk.clone()) == pk {
                        return EvalOutcome::Ok(DTerm::Const("c_true".to_string()));
                    }
                }
                return EvalOutcome::Fail;
            }
            if name == "checksign" && vals.len() == 2 {
                if let (DTerm::Sign { msg, sk }, pk) = (&vals[0], &vals[1]) {
                    if &DTerm::Pk(sk.clone()) == pk {
                        return EvalOutcome::Ok(msg.as_ref().clone());
                    }
                }
                return EvalOutcome::Fail;
            }
            EvalOutcome::Ok(DTerm::FuncApp {
                name: name.clone(),
                args: vals,
            })
        }
    }
}
