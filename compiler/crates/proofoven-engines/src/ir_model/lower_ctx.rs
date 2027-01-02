use proofoven_ir::schemes::SchemeInfo;
use proofoven_syntax::{Expr, Stmt, TopDecl};
use std::collections::{BTreeMap, BTreeSet};

use super::ast_scan::{eval_concrete_range, is_fixed_width_bits_dist, pattern_single_ident};
use super::inline::{expand_user_fns_in_expr_budget, MAX_INLINE_EXPANSIONS};
use super::recv::PendingSend;
use super::sanitize::sanitize_ident;
use super::terms::clear_role_var_state;
use super::types::{ModelError, RecvExpect, RoleStep, SymTerm};

#[derive(Default)]
pub(super) struct FeatureFlags {
    pub(super) has_pke: bool,
    pub(super) has_senc: bool,
    pub(super) has_hash: bool,
    pub(super) has_hmac: bool,
    pub(super) has_sign: bool,
    pub(super) has_dh: bool,
    pub(super) has_xor: bool,
    pub(super) has_diff: bool,
    pub(super) has_pairing: bool,
    pub(super) has_unframed_concat: bool,
}

pub(super) struct LowerCtx<'a> {
    pub(super) parties: &'a [String],
    pub(super) user_fns: &'a BTreeMap<String, &'a TopDecl>,
    pub(super) schemes: &'a BTreeMap<String, SchemeInfo>,
    pub(super) sampled_nonces: &'a BTreeMap<String, Vec<(String, bool)>>,
    pub(super) shared_keys: &'a BTreeSet<String>,
    pub(super) session_keys: &'a BTreeSet<String>,
    pub(super) public_msgs: &'a BTreeSet<String>,
    pub(super) flags: &'a mut FeatureFlags,
    pub(super) extra_fns: &'a mut BTreeMap<String, usize>,
    pub(super) unsupported: &'a mut Vec<String>,
    pub(super) fn_inline_budget: usize,
}

impl<'a> LowerCtx<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_stmt(
        &mut self,
        party: &str,
        stmt: &Stmt,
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
        match stmt {
            Stmt::Sample { pattern, dist, .. } => {
                let var = pattern_single_ident(pattern)?;
                let safe_var = sanitize_ident(&var)?;
                let is_dh_exp = self
                    .sampled_nonces
                    .get(party)
                    .and_then(|list| list.iter().find(|(n, _)| n == &var).map(|(_, dh)| *dh))
                    .unwrap_or(false);
                if is_dh_exp {
                    self.flags.has_dh = true;
                }
                clear_role_var_state(
                    party,
                    &safe_var,
                    fixed_width_by_role,
                    adec_alias_by_role,
                    var_origin_by_role,
                    raw_env_by_role,
                );
                if is_fixed_width_bits_dist(&dist.node) {
                    fixed_width_by_role
                        .entry(party.to_string())
                        .or_default()
                        .insert(safe_var.clone());
                }
                known_by_role
                    .entry(party.to_string())
                    .or_default()
                    .insert(safe_var.clone());
                var_origin_by_role
                    .entry(party.to_string())
                    .or_default()
                    .insert(safe_var.clone(), party.to_string());
                out.push(RoleStep::FreshNonce {
                    var: safe_var,
                    is_dh_exp,
                });
            }
            Stmt::Assign { pattern, value, .. } => {
                return self.lower_assign_stmt(
                    party,
                    pattern,
                    value,
                    known_by_role,
                    raw_env_by_role,
                    adec_alias_by_role,
                    var_origin_by_role,
                    fixed_width_by_role,
                    emitted_session_keys,
                    ks_counter,
                    recv_expect_by_role_var,
                    pending_sends,
                );
            }
            Stmt::Assert { cond, .. } | Stmt::Verify { cond, .. } => {
                let env = raw_env_by_role.get(party).cloned().unwrap_or_default();
                let adec_env = adec_alias_by_role.get(party).cloned().unwrap_or_default();
                let fw_set = fixed_width_by_role.get(party).cloned().unwrap_or_default();
                let lowered = self.lower_expr(party, &cond.node, &env, &adec_env, &fw_set, 0)?;
                if let SymTerm::Eq { lhs, rhs } = lowered {
                    out.push(RoleStep::AssertEq { lhs: *lhs, rhs: *rhs });
                } else {
                    self.unsupported
                        .push("unlowered non-equality `verify`/`assert` condition in symbolic protocol".to_string());
                    out.push(RoleStep::Verify { cond: lowered });
                }
            }
            Stmt::Output(expr) => {
                let env = raw_env_by_role.get(party).cloned().unwrap_or_default();
                let adec_env = adec_alias_by_role.get(party).cloned().unwrap_or_default();
                let fw_set = fixed_width_by_role.get(party).cloned().unwrap_or_default();
                let exp_expr = expand_user_fns_in_expr_budget(
                    &expr.node,
                    self.user_fns,
                    0,
                    &mut self.fn_inline_budget,
                );
                if !self.user_fns.is_empty() && self.fn_inline_budget == 0 {
                    self.unsupported.push(format!(
                        "user function inline expansion budget {MAX_INLINE_EXPANSIONS} exceeded"
                    ));
                }
                let is_declassify = matches!(
                    &exp_expr,
                    Expr::Call { callee, .. }
                        if matches!(&callee.node, Expr::Ident(name) if name == "declassify")
                );
                let lowered = self.lower_expr(party, &expr.node, &env, &adec_env, &fw_set, 0)?;
                if is_declassify {
                    let to_role = self
                        .parties
                        .iter()
                        .find(|p| p.as_str() != party)
                        .cloned()
                        .unwrap_or_else(|| "Public".to_string());
                    let mv = match &lowered {
                        SymTerm::Var(v) | SymTerm::SymKey(v) => v.clone(),
                        _ => {
                            *ks_counter += 1;
                            format!("declassify_{}", *ks_counter)
                        }
                    };
                    out.push(RoleStep::Send {
                        to_role,
                        msg_var: mv,
                        msg: lowered,
                    });
                } else {
                    out.push(RoleStep::Output { term: lowered });
                }
            }
            Stmt::Send { msg, to } => {
                let env = raw_env_by_role.get(party).cloned().unwrap_or_default();
                let adec_env = adec_alias_by_role.get(party).cloned().unwrap_or_default();
                let fw_set = fixed_width_by_role.get(party).cloned().unwrap_or_default();
                let lowered = self.lower_expr(party, &msg.node, &env, &adec_env, &fw_set, 0)?;
                let mv = match &msg.node {
                    Expr::Ident(id) => sanitize_ident(id)?,
                    _ => "out_msg".to_string(),
                };
                out.push(RoleStep::Send {
                    to_role: to.clone(),
                    msg_var: mv,
                    msg: lowered,
                });
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let env = raw_env_by_role.get(party).cloned().unwrap_or_default();
                let adec_env = adec_alias_by_role.get(party).cloned().unwrap_or_default();
                let fw_set = fixed_width_by_role.get(party).cloned().unwrap_or_default();
                let lowered_cond =
                    self.lower_expr(party, &cond.node, &env, &adec_env, &fw_set, 0)?;
                let mut then_steps = Vec::new();
                for s in then_branch {
                    then_steps.append(&mut self.lower_stmt(
                        party,
                        &s.node,
                        known_by_role,
                        raw_env_by_role,
                        adec_alias_by_role,
                        var_origin_by_role,
                        fixed_width_by_role,
                        emitted_session_keys,
                        ks_counter,
                        recv_expect_by_role_var,
                        pending_sends,
                    )?);
                }
                let mut else_steps = Vec::new();
                if let Some(eb) = else_branch {
                    for s in eb {
                        else_steps.append(&mut self.lower_stmt(
                            party,
                            &s.node,
                            known_by_role,
                            raw_env_by_role,
                            adec_alias_by_role,
                            var_origin_by_role,
                            fixed_width_by_role,
                            emitted_session_keys,
                            ks_counter,
                            recv_expect_by_role_var,
                            pending_sends,
                        )?);
                    }
                }
                self.unsupported
                    .push("conditional branch (`if`) unsupported in symbolic protocol".to_string());
                out.push(RoleStep::If {
                    cond: lowered_cond,
                    then_steps,
                    else_steps,
                });
            }
            Stmt::For { iter, body, .. } => {
                if let Some(n) = eval_concrete_range(&iter.node) {
                    if n > 8 {
                        self.unsupported
                            .push(format!("for loop bound {n} exceeds concrete limit 8"));
                    } else {
                        for _ in 0..n {
                            for s in body {
                                out.append(&mut self.lower_stmt(
                                    party,
                                    &s.node,
                                    known_by_role,
                                    raw_env_by_role,
                                    adec_alias_by_role,
                                    var_origin_by_role,
                                    fixed_width_by_role,
                                    emitted_session_keys,
                                    ks_counter,
                                    recv_expect_by_role_var,
                                    pending_sends,
                                )?);
                            }
                        }
                    }
                } else {
                    self.unsupported
                        .push("non-concrete `for` loop in symbolic protocol".to_string());
                }
            }
            Stmt::While { .. } => {
                self.unsupported
                    .push("unbounded `while` loop in symbolic protocol".to_string());
            }
            Stmt::Loop { .. } => {
                self.unsupported
                    .push("unbounded `loop` in symbolic protocol".to_string());
            }
            Stmt::Match { .. } => {
                self.unsupported
                    .push("`match` statement in symbolic protocol".to_string());
            }
            other => {
                self.unsupported
                    .push(format!("unsupported statement in symbolic protocol: {other:?}"));
            }
        }
        Ok(out)
    }
}
