use std::collections::BTreeSet;

use proofoven_syntax::{Expr, ProofItem, ProtoStmt, Spanned, TheoremHeaders, TopDecl};

use crate::bound_algebra::{canonical_assump_name, format_expr_compact};
use crate::estimator::RefineProfile;
use crate::types::SimClaimInfo;

use super::context::ProofContext;
use super::helpers_ast::collect_expr_idents;
use super::helpers_decls::endpoint_model_name;
use super::helpers_builtins::{
    is_known_std_assumption,
    split_assump_base_and_params,
    is_it_assumption_name,
};

impl<'a> ProofContext<'a> {
    pub(super) fn is_registered_rewrite_rule(&self, hint: &str) -> bool {
        if proofoven_rewrite::is_registered_rule(hint) {
            return true;
        }
        let with_rw = format!("rw_{hint}");
        self.rewrite_rule_ids.contains(&with_rw)
    }

    pub(super) fn is_defined_claim_endpoint(&self, expr: &Expr, defined_games: &BTreeSet<String>) -> bool {
        let compact = format_expr_compact(expr);
        let base = compact.split('(').next().unwrap_or(&compact).trim();
        if base == "Bot" || compact == "Bot" {
            return true;
        }
        if defined_games.contains(&compact)
            || defined_games.contains(base)
            || self.defined_protocols.contains(base)
            || self.defined_functionalities.contains(base)
            || self.defined_schemes.contains(base)
            || self.simulators.contains_key(base)
        {
            return true;
        }
        if let Expr::Call { callee, args, .. } = expr {
            let cname = format_expr_compact(&callee.node);
            if cname == "Real" {
                if let Some(first) = args.first() {
                    let arg_txt = format_expr_compact(&first.value.node);
                    let arg_base = arg_txt.split('(').next().unwrap_or(&arg_txt).trim();
                    if self.defined_protocols.contains(arg_base)
                        || self.defined_modules.contains(arg_base)
                        || self.defined_functionalities.contains(arg_base)
                        || self.defined_schemes.contains(arg_base)
                        || defined_games.contains(arg_base)
                    {
                        return true;
                    }
                }
            } else if cname == "Ideal" {
                if let Some(first) = args.first() {
                    let arg_txt = format_expr_compact(&first.value.node);
                    let arg_base = arg_txt.split('(').next().unwrap_or(&arg_txt).trim();
                    if arg_base == "Bot"
                        || self.simulators.contains_key(arg_base)
                        || self.defined_functionalities.contains(arg_base)
                        || defined_games.contains(arg_base)
                    {
                        return true;
                    }
                }
            }
        }
        false
    }

    pub(super) fn is_valid_game_ref(
        &self,
        game: &str,
        defined_games: &BTreeSet<String>,
        claim_anchors: &BTreeSet<String>,
    ) -> bool {
        let g = game.trim();
        if g.is_empty() {
            return false;
        }
        let base = g.split('(').next().unwrap_or(g).trim();
        if defined_games.contains(g)
            || defined_games.contains(base)
            || self.known_decls.contains(g)
            || self.known_decls.contains(base)
            || claim_anchors.contains(g)
            || claim_anchors.contains(base)
        {
            return true;
        }
        // Canonical game / hybrid anchors: Start, Goal, Real, Ideal, Bot, Real_*, Ideal_*, H0..H99, G0..G99, H_*, G_*, Game*.
        if matches!(base, "Start" | "Goal" | "Real" | "Ideal" | "Bot") {
            return true;
        }
        if base.starts_with("Real_")
            || base.starts_with("Ideal_")
            || base.starts_with("H_")
            || base.starts_with("G_")
            || base.starts_with("Game")
        {
            return true;
        }
        if (base.starts_with('H') || base.starts_with('G'))
            && base.len() >= 2
            && base[1..].chars().all(|c| c.is_ascii_digit())
        {
            return true;
        }
        false
    }

    pub(super) fn collect_computational_assumptions_for_claim(
        &self,
        assumption_cone: &[String],
        claim: &Expr,
    ) -> Vec<String> {
        let mut all_assumps: Vec<String> = assumption_cone.to_vec();
        let mut claim_idents = BTreeSet::new();
        collect_expr_idents(claim, &mut claim_idents);
        for cid in claim_idents {
            if let Some(passumps) = self.protocol_assumptions.get(&cid) {
                all_assumps.extend(passumps.iter().cloned());
            }
        }
        all_assumps
            .into_iter()
            .filter(|a| !is_it_assumption_name(a))
            .collect()
    }

    pub(super) fn is_resolved_assumption(&self, raw: &str) -> bool {
        let base = split_assump_base_and_params(raw).0;
        if base.is_empty() {
            return false;
        }
        let key = proofoven_ir::assumptions::normalize_ident_key(base);
        let set_has_key = |set: &BTreeSet<String>| {
            set.iter()
                .any(|x| proofoven_ir::assumptions::normalize_ident_key(x) == key)
        };
        if set_has_key(&self.declared_assumptions)
            || set_has_key(&self.imported_assumptions)
            || set_has_key(&self.imported_notions)
            || is_known_std_assumption(base)
            || crate::notions_lib::lookup_std_notion(base).is_some()
        {
            return true;
        }
        // Support functor-scheme / scheme-parameterized dotted notions such as
        // `K.IND_CPA`, `D.OT_IND`, `K.KEM_IND_CPA`, `D.DEM_OT_IND`, `F.PRF`.
        if let Some((prefix, suffix)) = base.rsplit_once('.') {
            let prefix_in_scope = self.defined_schemes.contains(prefix)
                || self.declared_scheme_params.contains(prefix)
                || self.defined_stubs.contains(prefix)
                || self.defined_modules.contains(prefix)
                || proofoven_ir::assumptions::lookup_stdlib_primitive_name(prefix).is_some()
                || prefix.eq_ignore_ascii_case("ZKP")
                || prefix.eq_ignore_ascii_case("SigmaBullets");
            if prefix_in_scope {
                let suf_key = proofoven_ir::assumptions::normalize_ident_key(suffix);
                let suf_in_set = |set: &BTreeSet<String>| {
                    set.iter()
                        .any(|x| proofoven_ir::assumptions::normalize_ident_key(x) == suf_key)
                };
                if suf_in_set(&self.declared_assumptions)
                    || suf_in_set(&self.imported_assumptions)
                    || suf_in_set(&self.imported_notions)
                    || is_known_std_assumption(suffix)
                    || crate::notions_lib::lookup_std_notion(suffix).is_some()
                    || proofoven_ir::assumptions::is_known_capability_name(suffix)
                {
                    return true;
                }
            }
        }
        false
    }

    /// Seed `RefineProfile::declared_assumptions` with resolved standard security notions
    /// (e.g., `OT_IND(D)`, `KEM_IND_CPA(K)`, `DEM_OT_IND(D)`, `K.IND_CPA`, `D.OT_IND`)
    /// so `estimator.rs` does not report `UnknownAssumption(unmodeled)` for valid Slice 4
    /// composition assumptions while leaving unknown assumptions like `PPHH(G)` unmodeled.
    pub(super) fn register_resolved_notion_assumptions_in_profile(
        &self,
        headers: &TheoremHeaders,
        profile: &mut RefineProfile,
    ) {
        for expr in headers.assuming.iter().chain(headers.requires.iter()) {
            let cname = canonical_assump_name(&format_expr_compact(&expr.node));
            if cname.is_empty() || !self.is_resolved_assumption(&cname) {
                continue;
            }
            let base = split_assump_base_and_params(&cname).0;
            let base_low = base.to_ascii_lowercase();
            let is_notion_or_dotted = base_low.contains('.')
                || self.imported_notions.contains(&base_low)
                || crate::notions_lib::lookup_std_notion(base).is_some()
                || matches!(
                    base_low.as_str(),
                    "ot_ind"
                        | "kem_ind_cpa"
                        | "kem_ind_cca"
                        | "dem_ot_ind"
                        | "dem_ind_cpa"
                        | "sym_ind_cpa"
                        | "ow_cpa"
                        | "cr"
                );
            if is_notion_or_dotted {
                profile.declared_assumptions.insert(base_low);
            }
        }
    }

    pub(super) fn protocol_body(&self, name: &str) -> Option<&'a [Spanned<ProtoStmt>]> {
        for decl in &self.all_decls {
            if let TopDecl::Protocol { name: n, body, .. } = &decl.node
                && n == name
            {
                return Some(body.as_slice());
            }
        }
        None
    }

    /// Spec 15 Slice 3: Pre-check whether a `claim: P realizes F` theorem qualifies for
    /// `CoreV3Sim` handoff (declared `Protocol`, declared `Functionality`, at least one
    /// `case corrupt(...) using Sim:` branch, and EVERY referenced simulator is a declared
    /// `TopDecl::Simulator` in scope).
    pub(super) fn analyze_sim_claim_candidate(
        &self,
        headers: &TheoremHeaders,
        proof: &[Spanned<ProofItem>],
    ) -> Option<SimClaimInfo> {
        let claim = headers.claim.as_ref()?;
        let Expr::Realizes { proto, func } = &claim.node else {
            return None;
        };
        let proto_name = endpoint_model_name(&proto.node);
        let func_name = endpoint_model_name(&func.node);

        if !self.defined_protocols.contains(&proto_name)
            || !self.defined_functionalities.contains(&func_name)
        {
            return None;
        }
        // DS:EXT-GW5-139: Reject protocol declaring `realizes OtherF`.
        if let Some(Some(declared_func)) = self.protocol_realizes.get(&proto_name) {
            if declared_func != &func_name {
                return None;
            }
        }

        let mut corrupt_cases = 0usize;
        let mut all_sims_declared = true;
        let mut simulator_names: Vec<String> = Vec::new();
        let mut covered_cases: Vec<String> = Vec::new();
        self.collect_sim_claim_cases(
            proof,
            &proto_name,
            &func_name,
            &mut corrupt_cases,
            &mut all_sims_declared,
            &mut simulator_names,
            &mut covered_cases,
        );

        if corrupt_cases == 0 || !all_sims_declared || simulator_names.is_empty() {
            return None;
        }

        let threat = headers
            .threat
            .clone()
            .or_else(|| self.protocol_threats.get(&proto_name).cloned());

        Some(SimClaimInfo {
            protocol_name: proto_name,
            functionality_name: func_name,
            threat,
            simulator_names,
            covered_cases,
        })
    }

    pub(super) fn collect_sim_claim_cases(
        &self,
        items: &[Spanned<ProofItem>],
        claim_proto: &str,
        claim_func: &str,
        corrupt_cases: &mut usize,
        all_sims_declared: &mut bool,
        simulator_names: &mut Vec<String>,
        covered_cases: &mut Vec<String>,
    ) {
        for item in items {
            if let ProofItem::Case {
                kind,
                parties,
                using,
                body,
            } = &item.node
            {
                let is_corrupt = kind.eq_ignore_ascii_case("corrupt")
                    || kind.eq_ignore_ascii_case("malicious")
                    || kind.eq_ignore_ascii_case("sim");
                if is_corrupt {
                    *corrupt_cases += 1;
                    let case_label = format!("{}({})", kind, parties.join(", "));
                    if !covered_cases.contains(&case_label) {
                        covered_cases.push(case_label);
                    }
                    if let Some(sim_expr) = using {
                        let sim_txt = format_expr_compact(&sim_expr.node);
                        let sim_base = sim_txt
                            .split('(')
                            .next()
                            .unwrap_or(&sim_txt)
                            .trim()
                            .to_string();
                        let target_ok = self
                            .simulator_targets
                            .get(&sim_base)
                            .is_some_and(|(sp, sf)| sp == claim_proto && sf == claim_func);
                        if self.defined_simulators.contains(&sim_base) && target_ok {
                            if !simulator_names.contains(&sim_base) {
                                simulator_names.push(sim_base);
                            }
                        } else {
                            *all_sims_declared = false;
                        }
                    } else {
                        *all_sims_declared = false;
                    }
                } else if let Some(sim_expr) = using {
                    let sim_txt = format_expr_compact(&sim_expr.node);
                    let sim_base = sim_txt.split('(').next().unwrap_or(&sim_txt).trim();
                    let target_ok = self
                        .simulator_targets
                        .get(sim_base)
                        .is_some_and(|(sp, sf)| sp == claim_proto && sf == claim_func);
                    if !self.defined_simulators.contains(sim_base) || !target_ok {
                        *all_sims_declared = false;
                    }
                }
                self.collect_sim_claim_cases(
                    body,
                    claim_proto,
                    claim_func,
                    corrupt_cases,
                    all_sims_declared,
                    simulator_names,
                    covered_cases,
                );
            }
        }
    }
}
