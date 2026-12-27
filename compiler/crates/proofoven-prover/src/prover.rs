use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict, TypedIr};
use proofoven_rewrite::{EggBudget, EquivOutcome};
use proofoven_syntax::{
    Expr, GamePatch, HopStrategy, LambdaBody, Level, Pattern, ProofItem, ProtoStmt, Span, Spanned,
    Stmt, TheoremHeaders, TopDecl,
};

use crate::bound_algebra::{
    canonical_assump_name, extract_hybrid_multiplier, format_expr_compact, parse_bound_ast,
    parse_bound_str, BoundExpr, SymCoeff,
};
use crate::estimator::{estimate_theorem, RefineProfile};
use crate::infoflow::{check_infoflow, is_secret_name};
use crate::types::{
    ComplexityEstimate, HopStatus, HopVerification, ProverConfig, ProverReport, SecurityRegime,
    TheoremProofReport,
};

/// Party-ownership and information-flow secret tracking built from `SourceFile` + `TypedIr`.
/// Replaces string blocklists with real AST/IR ownership & `infoflow` analysis.
#[derive(Debug, Default)]
struct SecretOwnershipContext {
    /// All protocol/functionality party names declared in the file.
    all_parties: BTreeSet<String>,
    /// Variables sent directly in clear over protocol network arrows (`P -> Q: msg` / `send`).
    public_transcript_vars: BTreeSet<String>,
    /// Private state, inputs, and sampled coins owned by each party.
    party_secrets: BTreeMap<String, BTreeSet<String>>,
    /// Protocol-level `state:` variables and secret parameters.
    protocol_state_secrets: BTreeSet<String>,
    /// Functionality-level `state:` variables (ideal internal state).
    functionality_state_secrets: BTreeSet<String>,
    /// Explicit `zk_tx` `private:` parameters and private witnesses from `TypedIr`.
    private_secrets: BTreeSet<String>,
    /// Non-declassified secret variables reported by `infoflow::check_infoflow`.
    infoflow_secrets: BTreeSet<String>,
}

impl SecretOwnershipContext {
    fn build(ir: &TypedIr, all_decls: &[&Spanned<TopDecl>]) -> Self {
        let mut ctx = Self::default();

        // 1. Seed from `infoflow::check_infoflow` (real dataflow taint pass).
        let infoflow_rep = check_infoflow(&ir.ast, ir);
        let declassified: BTreeSet<String> = infoflow_rep.declassified_vars.into_iter().collect();
        for sv in infoflow_rep.secret_vars {
            if !declassified.contains(&sv) {
                ctx.infoflow_secrets.insert(sv);
            }
        }

        // 2. Seed from `TypedIr` ZkTx private witnesses.
        for zk in &ir.zktx_items {
            for wit in &zk.private_witnesses {
                ctx.private_secrets.insert(wit.clone());
            }
        }

        // 3. First pass: collect all parties and public wire transcript messages from protocols.
        for decl in all_decls {
            match &decl.node {
                TopDecl::Functionality {
                    parties,
                    state,
                    body,
                    ..
                } => {
                    for p in parties {
                        ctx.all_parties.insert(p.clone());
                    }
                    for (k, _) in state {
                        ctx.functionality_state_secrets.insert(k.clone());
                    }
                    ctx.collect_functionality_inputs(body);
                }
                TopDecl::Protocol { params, body, .. } => {
                    for p in params {
                        if is_secret_name(&p.name) {
                            ctx.protocol_state_secrets.insert(p.name.clone());
                        }
                    }
                    ctx.collect_protocol_wires_and_parties(body);
                }
                TopDecl::ZkTx { private_params, .. } => {
                    for p in private_params {
                        ctx.private_secrets.insert(p.name.clone());
                    }
                }
                _ => {}
            }
        }

        // 4. Second pass: collect per-party private state, sampled coins, and assignments
        //    (excluding public wire transcript variables).
        for decl in all_decls {
            if let TopDecl::Protocol { body, .. } = &decl.node {
                ctx.collect_protocol_secrets(body);
            }
        }

        // Remove any variable explicitly sent directly on the wire from state/infoflow secrets.
        for pub_v in &ctx.public_transcript_vars {
            ctx.protocol_state_secrets.remove(pub_v);
            ctx.infoflow_secrets.remove(pub_v);
            for vars in ctx.party_secrets.values_mut() {
                vars.remove(pub_v);
            }
        }

        ctx
    }

    fn collect_functionality_inputs(&mut self, body: &[Spanned<ProtoStmt>]) {
        for ps in body {
            if let ProtoStmt::OnHandler { trigger, args, .. } = &ps.node {
                if trigger == "input" && args.len() >= 2 {
                    if let Expr::Ident(party) = &args[0].node {
                        self.all_parties.insert(party.clone());
                        let mut input_vars = Vec::new();
                        collect_input_pattern_vars(&args[1].node, &mut input_vars);
                        let entry = self.party_secrets.entry(party.clone()).or_default();
                        for v in input_vars {
                            entry.insert(v);
                        }
                    }
                }
            }
        }
    }

    fn collect_protocol_wires_and_parties(&mut self, stmts: &[Spanned<ProtoStmt>]) {
        for ps in stmts {
            match &ps.node {
                ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                    self.collect_protocol_wires_and_parties(body);
                }
                ProtoStmt::LoopRound { var, body, .. } => {
                    self.public_transcript_vars.insert(var.clone());
                    self.collect_protocol_wires_and_parties(body);
                }
                ProtoStmt::PartyBlock { party, body } => {
                    self.all_parties.insert(party.clone());
                    self.collect_sent_vars_from_stmts(body);
                }
                ProtoStmt::SendArrow { from, to, msg } => {
                    self.all_parties.insert(from.clone());
                    self.all_parties.insert(to.clone());
                    collect_direct_wire_idents(&msg.node, &mut self.public_transcript_vars);
                }
                ProtoStmt::OnHandler { body, .. } => {
                    self.collect_sent_vars_from_stmts(body);
                }
                ProtoStmt::Stmt(s) => {
                    self.collect_sent_vars_from_stmt(s);
                }
                ProtoStmt::State(_) => {}
            }
        }
    }

    fn collect_sent_vars_from_stmts(&mut self, stmts: &[Spanned<Stmt>]) {
        for s in stmts {
            self.collect_sent_vars_from_stmt(&s.node);
        }
    }

    fn collect_sent_vars_from_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Send { msg, .. } => {
                collect_direct_wire_idents(&msg.node, &mut self.public_transcript_vars);
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                self.collect_sent_vars_from_stmts(then_branch);
                if let Some(eb) = else_branch {
                    self.collect_sent_vars_from_stmts(eb);
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                self.collect_sent_vars_from_stmts(body);
            }
            Stmt::Match { arms, .. } => {
                for (_, arm_body) in arms {
                    self.collect_sent_vars_from_stmts(arm_body);
                }
            }
            _ => {}
        }
    }

    fn collect_protocol_secrets(&mut self, stmts: &[Spanned<ProtoStmt>]) {
        for ps in stmts {
            match &ps.node {
                ProtoStmt::State(entries) => {
                    for (k, _) in entries {
                        self.protocol_state_secrets.insert(k.clone());
                    }
                }
                ProtoStmt::ManualRound { body, .. }
                | ProtoStmt::LoopRound { body, .. }
                | ProtoStmt::Phase { body, .. } => {
                    self.collect_protocol_secrets(body);
                }
                ProtoStmt::PartyBlock { party, body } => {
                    self.collect_party_stmt_secrets(party, body);
                }
                ProtoStmt::OnHandler { .. }
                | ProtoStmt::SendArrow { .. }
                | ProtoStmt::Stmt(_) => {}
            }
        }
    }

    fn collect_party_stmt_secrets(&mut self, party: &str, stmts: &[Spanned<Stmt>]) {
        for s in stmts {
            match &s.node {
                Stmt::Sample { pattern, .. } => {
                    let mut bound = Vec::new();
                    collect_pattern_idents(pattern, &mut bound);
                    let entry = self.party_secrets.entry(party.to_string()).or_default();
                    for var in bound {
                        if !is_public_coin_challenge(party, &var)
                            && !self.public_transcript_vars.contains(&var)
                        {
                            entry.insert(var);
                        }
                    }
                }
                Stmt::Assign { pattern, value, .. } => {
                    let mut bound = Vec::new();
                    collect_pattern_idents(pattern, &mut bound);
                    let entry = self.party_secrets.entry(party.to_string()).or_default();
                    for var in bound {
                        if !self.public_transcript_vars.contains(&var) {
                            entry.insert(var);
                        }
                    }
                    // Also record any secret-named identifiers referenced inside this party's block
                    // (e.g. `sk_s` in `S:` or `sk_l` in `L:`).
                    let mut referenced = BTreeSet::new();
                    collect_expr_idents(&value.node, &mut referenced);
                    for id in referenced {
                        if is_secret_name(&id) && !self.public_transcript_vars.contains(&id) {
                            entry.insert(id);
                        }
                    }
                }
                Stmt::Output(expr) | Stmt::Expr(expr) | Stmt::Return(Some(expr)) => {
                    let mut referenced = BTreeSet::new();
                    collect_expr_idents(&expr.node, &mut referenced);
                    let entry = self.party_secrets.entry(party.to_string()).or_default();
                    for id in referenced {
                        if is_secret_name(&id) && !self.public_transcript_vars.contains(&id) {
                            entry.insert(id);
                        }
                    }
                }
                Stmt::If {
                    then_branch,
                    else_branch,
                    ..
                } => {
                    self.collect_party_stmt_secrets(party, then_branch);
                    if let Some(eb) = else_branch {
                        self.collect_party_stmt_secrets(party, eb);
                    }
                }
                Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                    self.collect_party_stmt_secrets(party, body);
                }
                Stmt::Match { arms, .. } => {
                    for (_, arm_body) in arms {
                        self.collect_party_stmt_secrets(party, arm_body);
                    }
                }
                _ => {}
            }
        }
    }

    /// Compute the set of secret variables belonging to honest parties (not in `corrupted_parties`),
    /// plus protocol/functionality private state and non-declassified infoflow secrets.
    fn honest_secrets_for(&self, corrupted_parties: &BTreeSet<String>) -> BTreeSet<String> {
        let mut honest = BTreeSet::new();
        for (party, vars) in &self.party_secrets {
            if !corrupted_parties.contains(party) {
                honest.extend(vars.iter().cloned());
            }
        }

        let mut corrupted_only = BTreeSet::new();
        for cp in corrupted_parties {
            if let Some(vars) = self.party_secrets.get(cp) {
                for v in vars {
                    if !honest.contains(v) {
                        corrupted_only.insert(v.clone());
                    }
                }
            }
        }

        honest.extend(self.protocol_state_secrets.iter().cloned());
        honest.extend(self.functionality_state_secrets.iter().cloned());
        honest.extend(self.private_secrets.iter().cloned());
        for iv in &self.infoflow_secrets {
            if !corrupted_only.contains(iv) {
                honest.insert(iv.clone());
            }
        }
        for pub_v in &self.public_transcript_vars {
            honest.remove(pub_v);
        }
        honest
    }

    fn honest_parties_for(&self, corrupted_parties: &BTreeSet<String>) -> BTreeSet<String> {
        self.all_parties
            .iter()
            .filter(|p| !corrupted_parties.contains(*p))
            .cloned()
            .collect()
    }

    fn is_corrupted_owned(&self, ident: &str, corrupted_parties: &BTreeSet<String>) -> bool {
        let in_corrupted = corrupted_parties.iter().any(|cp| {
            self.party_secrets
                .get(cp)
                .is_some_and(|vars| vars.contains(ident))
        });
        let in_honest = self.party_secrets.iter().any(|(p, vars)| {
            !corrupted_parties.contains(p) && vars.contains(ident)
        });
        in_corrupted && !in_honest
    }
}

struct ProofContext<'a> {
    ir: &'a TypedIr,
    cfg: &'a ProverConfig,
    lemma_bounds: BTreeMap<String, BoundExpr>,
    known_decls: BTreeSet<String>,
    top_games: BTreeSet<String>,
    simulators: BTreeMap<String, (Span, &'a [Spanned<Stmt>])>,
    refine_map: BTreeMap<String, RefineProfile>,
    all_decls: Vec<&'a Spanned<TopDecl>>,
    rewrite_rule_ids: BTreeSet<String>,
    secrets: SecretOwnershipContext,
    has_file_rom_or_fs: bool,
    has_file_zkp: bool,
}

pub fn prove_ir(ir: &TypedIr, cfg: &ProverConfig) -> ProverReport {
    let ctx = ProofContext::build(ir, cfg);
    let mut theorems = Vec::new();
    let mut all_diags = Vec::new();
    let mut overall_verdict = OvenVerdict::Baked;
    let mut checked_simulators = BTreeSet::new();

    for decl in &ctx.all_decls {
        match &decl.node {
            TopDecl::Lemma {
                name,
                headers,
                proof,
                ..
            } => {
                let report = ctx.verify_decl(
                    name,
                    true,
                    headers,
                    proof,
                    &[],
                    decl.span,
                    &mut checked_simulators,
                );
                overall_verdict = combine_verdict(overall_verdict, report.verdict);
                all_diags.extend(report.diagnostics.clone());
                theorems.push(report);
            }
            TopDecl::Theorem {
                name,
                headers,
                proof,
                refine,
                ..
            } => {
                let report = ctx.verify_decl(
                    name,
                    false,
                    headers,
                    proof,
                    refine,
                    decl.span,
                    &mut checked_simulators,
                );
                overall_verdict = combine_verdict(overall_verdict, report.verdict);
                all_diags.extend(report.diagnostics.clone());
                theorems.push(report);
            }
            _ => {}
        }
    }

    // Also inspect any standalone `simulator` declarations not referenced by a `case corrupt(...)`.
    for (sim_name, (sim_span, sim_body)) in &ctx.simulators {
        if checked_simulators.contains(sim_name) {
            continue;
        }
        let corrupted = ctx.infer_corrupted_parties_from_sim_name(sim_name);
        let mut sim_diags = Vec::new();
        let mut sim_fail = false;
        let mut local_bound = BTreeSet::new();
        ctx.check_stmts_secret_escape(
            sim_body,
            &format!("simulator {sim_name}"),
            &corrupted,
            &mut local_bound,
            &mut sim_fail,
            &mut sim_diags,
        );
        if sim_fail {
            overall_verdict = combine_verdict(overall_verdict, OvenVerdict::Burnt);
            if sim_diags.is_empty() {
                sim_diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_SECRET_ESCAPE",
                        OvenVerdict::Burnt,
                        *sim_span,
                        format!("simulator '{sim_name}' accesses honest secret state"),
                    )
                    .with_cause(BurnCause::SecretEscape),
                );
            }
            all_diags.extend(sim_diags);
        }
    }

    ProverReport {
        verdict: overall_verdict,
        theorems,
        diagnostics: all_diags,
    }
}

pub fn estimate_ir(ir: &TypedIr, cfg: &ProverConfig) -> Vec<ComplexityEstimate> {
    let ctx = ProofContext::build(ir, cfg);
    let mut estimates = Vec::new();

    for decl in &ctx.all_decls {
        match &decl.node {
            TopDecl::Theorem {
                name,
                headers,
                proof,
                refine,
                ..
            } => {
                let bound = headers
                    .bound
                    .as_ref()
                    .map(|b| parse_bound_ast(&b.node))
                    .unwrap_or_else(BoundExpr::zero);
                let mut profile = ctx.refine_map.get(name).cloned().unwrap_or_default();
                if !refine.is_empty() {
                    profile = RefineProfile::from_refine_stmts(refine, &ir.ast.source);
                }
                profile.merge_from_decl_defaults(&ctx.all_decls);
                let has_forking = proof_contains_forking(proof);
                estimates.push(estimate_theorem(name, &bound, &profile, cfg, has_forking));
            }
            TopDecl::Lemma {
                name,
                headers,
                proof,
                ..
            } if ctx.refine_map.contains_key(name) => {
                let bound = headers
                    .bound
                    .as_ref()
                    .map(|b| parse_bound_ast(&b.node))
                    .unwrap_or_else(BoundExpr::zero);
                let mut profile = ctx.refine_map.get(name).cloned().unwrap_or_default();
                profile.merge_from_decl_defaults(&ctx.all_decls);
                let has_forking = proof_contains_forking(proof);
                estimates.push(estimate_theorem(name, &bound, &profile, cfg, has_forking));
            }
            _ => {}
        }
    }

    estimates
}

impl<'a> ProofContext<'a> {
    fn build(ir: &'a TypedIr, cfg: &'a ProverConfig) -> Self {
        let mut all_decls = Vec::new();
        collect_decls(&ir.ast.items, &mut all_decls);

        let mut lemma_bounds = BTreeMap::new();
        let mut known_decls = BTreeSet::new();
        let mut top_games = BTreeSet::new();
        let mut simulators = BTreeMap::new();
        let mut refine_map = BTreeMap::new();
        let mut has_file_rom_or_fs = false;
        let mut has_file_zkp = false;

        for decl in &all_decls {
            match &decl.node {
                TopDecl::Import(items) => {
                    for imp in items {
                        let full = imp.path.join(".");
                        if mentions_rom_or_fs(&full)
                            || imp.group.iter().any(|g| mentions_rom_or_fs(g))
                        {
                            has_file_rom_or_fs = true;
                        }
                        if mentions_zkp(&full) || imp.group.iter().any(|g| mentions_zkp(g)) {
                            has_file_zkp = true;
                        }
                    }
                }
                TopDecl::Lemma { name, headers, .. } | TopDecl::Theorem { name, headers, .. } => {
                    known_decls.insert(name.clone());
                    if let Some(b) = &headers.bound {
                        lemma_bounds.insert(name.clone(), parse_bound_ast(&b.node));
                    } else {
                        lemma_bounds.insert(name.clone(), BoundExpr::zero());
                    }
                }
                TopDecl::Game { name, .. } => {
                    known_decls.insert(name.clone());
                    top_games.insert(name.clone());
                }
                TopDecl::Simulator { name, body, .. } => {
                    known_decls.insert(name.clone());
                    simulators.insert(name.clone(), (decl.span, body.as_slice()));
                }
                TopDecl::Oracle { name, .. } => {
                    known_decls.insert(name.clone());
                    has_file_rom_or_fs = true;
                }
                TopDecl::Stub { name, as_ideal, .. } => {
                    known_decls.insert(name.clone());
                    if let Some(ideal) = as_ideal {
                        if mentions_rom_or_fs(&format_expr_compact(&ideal.node)) {
                            has_file_rom_or_fs = true;
                        }
                    }
                }
                TopDecl::Protocol {
                    name,
                    oracles,
                    requires,
                    ..
                } => {
                    known_decls.insert(name.clone());
                    for (oname, oexpr) in oracles {
                        if mentions_rom_or_fs(oname)
                            || mentions_rom_or_fs(&format_expr_compact(&oexpr.node))
                        {
                            has_file_rom_or_fs = true;
                        }
                    }
                    for req in requires {
                        if mentions_zkp(&format_expr_compact(&req.node)) {
                            has_file_zkp = true;
                        }
                    }
                }
                TopDecl::Assumption { name, .. } | TopDecl::Functionality { name, .. } => {
                    known_decls.insert(name.clone());
                }
                TopDecl::Refine { target, body } => {
                    refine_map.insert(
                        target.clone(),
                        RefineProfile::from_refine_stmts(body, &ir.ast.source),
                    );
                }
                _ => {}
            }
        }

        let rewrite_rule_ids = proofoven_rewrite::rule_manifest()
            .into_iter()
            .map(|r| r.id)
            .collect();
        let secrets = SecretOwnershipContext::build(ir, &all_decls);

        Self {
            ir,
            cfg,
            lemma_bounds,
            known_decls,
            top_games,
            simulators,
            refine_map,
            all_decls,
            rewrite_rule_ids,
            secrets,
            has_file_rom_or_fs,
            has_file_zkp,
        }
    }

    fn infer_corrupted_parties_from_sim_name(&self, sim_name: &str) -> BTreeSet<String> {
        let mut corrupted = BTreeSet::new();
        if let Some(rest) = sim_name
            .strip_prefix("Sim_")
            .or_else(|| sim_name.strip_prefix("sim_"))
        {
            for p in &self.secrets.all_parties {
                if p.eq_ignore_ascii_case(rest) {
                    corrupted.insert(p.clone());
                }
            }
        }
        corrupted
    }

    fn has_rom_or_fs_in_scope(&self, headers: &TheoremHeaders) -> bool {
        if self.has_file_rom_or_fs {
            return true;
        }
        if let Some(threat) = &headers.threat {
            if mentions_rom_or_fs(threat) {
                return true;
            }
        }
        for expr in headers.requires.iter().chain(headers.assuming.iter()) {
            if mentions_rom_or_fs(&format_expr_compact(&expr.node)) {
                return true;
            }
        }
        false
    }

    fn has_zkp_in_scope(&self, headers: &TheoremHeaders) -> bool {
        if self.has_file_zkp {
            return true;
        }
        for expr in headers.requires.iter().chain(headers.assuming.iter()) {
            if mentions_zkp(&format_expr_compact(&expr.node)) {
                return true;
            }
        }
        false
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_decl(
        &self,
        name: &str,
        is_lemma: bool,
        headers: &TheoremHeaders,
        proof: &[Spanned<ProofItem>],
        inline_refine: &[Spanned<Stmt>],
        span: Span,
        checked_simulators: &mut BTreeSet<String>,
    ) -> TheoremProofReport {
        let mut diags = Vec::new();
        let mut hops = Vec::new();
        let mut admit_count = 0usize;
        let mut has_failure = false;
        let mut has_underbaked = false;
        let mut has_forking = false;

        // Collect declared assumptions (`assuming`) and required capabilities (`requires`) separately
        // as well as combined `assumption_cone`.
        let mut assuming_only: Vec<String> = Vec::new();
        let mut assumption_cone: Vec<String> = Vec::new();
        for a in &headers.assuming {
            let cname = canonical_assump_name(&format_expr_compact(&a.node));
            assuming_only.push(cname.clone());
            assumption_cone.push(cname);
        }
        for r in &headers.requires {
            assumption_cone.push(canonical_assump_name(&format_expr_compact(&r.node)));
        }

        // Extract claim endpoint anchors (e.g. `Real_OTP`, `Ideal_Uniform`, `Feistel4`, `Forger_Schnorr`).
        let mut claim_anchors = BTreeSet::new();
        if let Some(claim) = &headers.claim {
            collect_claim_anchors(&claim.node, &mut claim_anchors);
        }

        let mut case_bounds: Vec<BoundExpr> = Vec::new();
        let mut top_bound = BoundExpr::zero();
        let mut saw_case = false;
        let mut defined_games: BTreeSet<String> = self.top_games.clone();
        let empty_corrupted = BTreeSet::new();

        for item in proof {
            match &item.node {
                ProofItem::Case {
                    kind,
                    parties,
                    using,
                    body,
                } => {
                    saw_case = true;
                    let case_label = format!("{}({})", kind, parties.join(", "));
                    let is_corrupt_case = kind.eq_ignore_ascii_case("corrupt")
                        || kind.eq_ignore_ascii_case("malicious")
                        || kind.eq_ignore_ascii_case("sim");
                    let corrupted_parties: BTreeSet<String> = if is_corrupt_case {
                        parties.iter().cloned().collect()
                    } else {
                        BTreeSet::new()
                    };

                    if let Some(sim_expr) = using {
                        let sim_txt = format_expr_compact(&sim_expr.node);
                        // Check inline simulator expression for direct secret escapes.
                        let mut local_bound = BTreeSet::new();
                        self.check_expr_secret_escape(
                            &sim_expr.node,
                            sim_expr.span,
                            &case_label,
                            &corrupted_parties,
                            &mut local_bound,
                            &mut has_failure,
                            &mut diags,
                        );
                        // If `using SimName` refers to a declared `TopDecl::Simulator`, verify its full body!
                        let sim_base = sim_txt.split('(').next().unwrap_or(&sim_txt).trim();
                        if let Some((_, sim_body)) = self.simulators.get(sim_base) {
                            checked_simulators.insert(sim_base.to_string());
                            let mut sim_bound = BTreeSet::new();
                            self.check_stmts_secret_escape(
                                sim_body,
                                &format!("{case_label} / simulator {sim_base}"),
                                &corrupted_parties,
                                &mut sim_bound,
                                &mut has_failure,
                                &mut diags,
                            );
                        }
                    }

                    let mut case_sum = BoundExpr::zero();
                    let mut case_local_bound = BTreeSet::new();
                    self.eval_proof_items(
                        &case_label,
                        is_corrupt_case,
                        &corrupted_parties,
                        headers,
                        body,
                        &assuming_only,
                        &assumption_cone,
                        &claim_anchors,
                        &mut defined_games,
                        &mut case_local_bound,
                        &mut case_sum,
                        &mut hops,
                        &mut admit_count,
                        &mut has_failure,
                        &mut has_underbaked,
                        &mut has_forking,
                        checked_simulators,
                        &mut diags,
                    );
                    case_bounds.push(case_sum);
                }
                _ => {
                    let mut top_local_bound = BTreeSet::new();
                    self.eval_proof_items(
                        "main",
                        false,
                        &empty_corrupted,
                        headers,
                        std::slice::from_ref(item),
                        &assuming_only,
                        &assumption_cone,
                        &claim_anchors,
                        &mut defined_games,
                        &mut top_local_bound,
                        &mut top_bound,
                        &mut hops,
                        &mut admit_count,
                        &mut has_failure,
                        &mut has_underbaked,
                        &mut has_forking,
                        checked_simulators,
                        &mut diags,
                    );
                }
            }
        }

        let summed_bound = if saw_case {
            case_bounds.push(top_bound);
            BoundExpr::max_all(&case_bounds)
        } else {
            top_bound
        };

        let claimed_expr = headers.bound.as_ref().map(|b| parse_bound_ast(&b.node));
        let claimed_bound_str = claimed_expr
            .as_ref()
            .map(BoundExpr::format_canonical)
            .unwrap_or_else(|| "0".to_string());

        let mut bound_algebra_valid = true;
        if let Some(claimed) = &claimed_expr {
            let mismatches = summed_bound.check_le(claimed);
            if !mismatches.is_empty() {
                bound_algebra_valid = false;
                has_failure = true;
                for mm in mismatches {
                    diags.push(
                        DiagnosticEnvelope::error(
                            mm.diagnostic_code(),
                            OvenVerdict::Burnt,
                            headers.bound.as_ref().map(|b| b.span).unwrap_or(span),
                            format!("in '{name}': {}", mm.message()),
                        )
                        .with_cause(BurnCause::BoundFalsified)
                        .with_repair("Adjust the theorem bound header to include every hop's assumption term and hybrid multiplier."),
                    );
                }
            }
        }

        let effective_bound = claimed_expr
            .clone()
            .unwrap_or_else(|| summed_bound.clone());
        let regime = if effective_bound.classify_regime() == SecurityRegime::Computational {
            SecurityRegime::Computational
        } else {
            summed_bound.classify_regime()
        };

        // Concrete complexity estimate (always for theorems; for lemmas only if explicitly refined).
        let has_refine = !inline_refine.is_empty() || self.refine_map.contains_key(name);
        let complexity = if !is_lemma || has_refine {
            let mut profile = if !inline_refine.is_empty() {
                RefineProfile::from_refine_stmts(inline_refine, &self.ir.ast.source)
            } else {
                self.refine_map.get(name).cloned().unwrap_or_default()
            };
            profile.merge_from_decl_defaults(&self.all_decls);
            Some(estimate_theorem(
                name,
                &effective_bound,
                &profile,
                self.cfg,
                has_forking,
            ))
        } else {
            None
        };

        let mut has_weak = false;
        if let Some(est) = &complexity {
            if est.regime != SecurityRegime::PerfectIT
                && est.overall_provable_bits + 1e-6 < est.target_bits
            {
                has_weak = true;
                let tightness_collapse = est.components.iter().any(|c| {
                    let direct = if self.cfg.quantum {
                        c.direct_quantum_bits.unwrap_or(0.0)
                    } else {
                        c.direct_classical_bits
                    };
                    let prov = if self.cfg.quantum {
                        c.provable_quantum_bits.unwrap_or(0.0)
                    } else {
                        c.provable_classical_bits
                    };
                    let loss = direct - prov;
                    loss > 0.0
                        && direct + 4.0 >= est.target_bits
                        && prov + 1e-6 < est.target_bits
                });
                let (code, cause, msg) = if tightness_collapse {
                    (
                        "E_COMPLEX_TIGHTNESS_COLLAPSE",
                        BurnCause::TightnessCollapse,
                        format!(
                            "theorem '{name}' suffers tightness collapse: provable {:.1} b < target {:.1} b (bottleneck: {}, gap: {:.1} b)",
                            est.overall_provable_bits, est.target_bits, est.bottleneck, est.tightness_gap_bits
                        ),
                    )
                } else {
                    (
                        "E_COMPLEX_BELOW_TARGET",
                        BurnCause::WeakBitSecurity,
                        format!(
                            "theorem '{name}' falls below target security: provable {:.1} b < target {:.1} b (bottleneck: {})",
                            est.overall_provable_bits, est.target_bits, est.bottleneck
                        ),
                    )
                };
                let mut d = DiagnosticEnvelope::error(code, OvenVerdict::BurntWeak, span, msg)
                    .with_cause(cause);
                for tip in &est.param_fix_suggestions {
                    d = d.with_repair(tip.clone());
                }
                diags.push(d);
            }
        }

        // Determine final verdict for this theorem/lemma:
        // Burnt > Underbaked > BurntWeak > ParBaked > Baked
        let verdict = if has_failure {
            OvenVerdict::Burnt
        } else if has_underbaked {
            OvenVerdict::Underbaked
        } else if has_weak {
            OvenVerdict::BurntWeak
        } else if admit_count > 0 {
            OvenVerdict::ParBaked
        } else {
            OvenVerdict::Baked
        };

        TheoremProofReport {
            theorem_name: name.to_string(),
            protocol_blake3: self.ir.blake3_digest.clone(),
            verdict,
            regime,
            claimed_bound: claimed_bound_str,
            summed_hop_bound: summed_bound.format_canonical(),
            bound_algebra_valid,
            hops,
            admit_count,
            complexity,
            diagnostics: diags,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_proof_items(
        &self,
        case_name: &str,
        is_corrupt_case: bool,
        corrupted_parties: &BTreeSet<String>,
        headers: &TheoremHeaders,
        items: &[Spanned<ProofItem>],
        assuming_only: &[String],
        assumption_cone: &[String],
        claim_anchors: &BTreeSet<String>,
        defined_games: &mut BTreeSet<String>,
        local_bound: &mut BTreeSet<String>,
        accum_bound: &mut BoundExpr,
        hops: &mut Vec<HopVerification>,
        admit_count: &mut usize,
        has_failure: &mut bool,
        has_underbaked: &mut bool,
        has_forking: &mut bool,
        checked_simulators: &mut BTreeSet<String>,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        for item in items {
            match &item.node {
                ProofItem::Game {
                    name,
                    patches,
                    body,
                    ..
                } => {
                    defined_games.insert(name.clone());
                    if is_corrupt_case {
                        for patch in patches {
                            self.check_game_patch_secret_escape(
                                patch,
                                case_name,
                                corrupted_parties,
                                local_bound,
                                has_failure,
                                diags,
                            );
                        }
                        let mut body_bound = local_bound.clone();
                        self.check_stmts_secret_escape(
                            body,
                            case_name,
                            corrupted_parties,
                            &mut body_bound,
                            has_failure,
                            diags,
                        );
                    }
                }
                ProofItem::HopChain { start, hops: chain } => {
                    let mut cur_game = format_expr_compact(&start.node);
                    for step in chain {
                        let next_game = format_expr_compact(&step.target.node);
                        let explicit_loss = step.loss.as_ref().map(|l| parse_bound_ast(&l.node));
                        let (hop, loss) = self.eval_strategy(
                            case_name,
                            is_corrupt_case,
                            corrupted_parties,
                            headers,
                            &cur_game,
                            &next_game,
                            false,
                            &step.strategy,
                            explicit_loss,
                            step.target.span,
                            assuming_only,
                            assumption_cone,
                            claim_anchors,
                            defined_games,
                            admit_count,
                            has_failure,
                            has_underbaked,
                            has_forking,
                            checked_simulators,
                            diags,
                        );
                        accum_bound.add_assign(&loss);
                        hops.push(hop);
                        cur_game = next_game;
                    }
                }
                ProofItem::ByStrategy(strat) => {
                    let (hop, loss) = self.eval_strategy(
                        case_name,
                        is_corrupt_case,
                        corrupted_parties,
                        headers,
                        "Start",
                        "Goal",
                        true,
                        strat,
                        None,
                        item.span,
                        assuming_only,
                        assumption_cone,
                        claim_anchors,
                        defined_games,
                        admit_count,
                        has_failure,
                        has_underbaked,
                        has_forking,
                        checked_simulators,
                        diags,
                    );
                    accum_bound.add_assign(&loss);
                    hops.push(hop);
                }
                ProofItem::CheckBound { lhs, rhs } => {
                    let lhs_s = format_expr_compact(&lhs.node);
                    let rhs_s = format_expr_compact(&rhs.node);
                    if rhs_s != "claimed_bound" && lhs_s != "max" && !lhs_s.starts_with("max(") {
                        let lb = parse_bound_ast(&lhs.node);
                        let rb = parse_bound_ast(&rhs.node);
                        for mm in lb.check_le(&rb) {
                            *has_failure = true;
                            diags.push(
                                DiagnosticEnvelope::error(
                                    mm.diagnostic_code(),
                                    OvenVerdict::Burnt,
                                    item.span,
                                    format!("check_bound failed: {}", mm.message()),
                                )
                                .with_cause(BurnCause::BoundFalsified),
                            );
                        }
                    }
                }
                ProofItem::Stmt(stmt) => {
                    if is_corrupt_case {
                        self.check_stmt_secret_escape(
                            stmt,
                            item.span,
                            case_name,
                            corrupted_parties,
                            local_bound,
                            has_failure,
                            diags,
                        );
                    } else {
                        // Even outside `case corrupt`, reject direct references to unguarded secret
                        // variables inside proof statements when locally unbound.
                        self.check_stmt_secret_escape(
                            stmt,
                            item.span,
                            case_name,
                            corrupted_parties,
                            local_bound,
                            has_failure,
                            diags,
                        );
                    }
                }
                ProofItem::Case { body, .. } => {
                    self.eval_proof_items(
                        case_name,
                        is_corrupt_case,
                        corrupted_parties,
                        headers,
                        body,
                        assuming_only,
                        assumption_cone,
                        claim_anchors,
                        defined_games,
                        local_bound,
                        accum_bound,
                        hops,
                        admit_count,
                        has_failure,
                        has_underbaked,
                        has_forking,
                        checked_simulators,
                        diags,
                    );
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_strategy(
        &self,
        case_name: &str,
        is_corrupt_case: bool,
        corrupted_parties: &BTreeSet<String>,
        headers: &TheoremHeaders,
        from_game: &str,
        to_game: &str,
        is_standalone_by: bool,
        strategy: &HopStrategy,
        explicit_loss: Option<BoundExpr>,
        span: Span,
        assuming_only: &[String],
        assumption_cone: &[String],
        claim_anchors: &BTreeSet<String>,
        defined_games: &BTreeSet<String>,
        admit_count: &mut usize,
        has_failure: &mut bool,
        has_underbaked: &mut bool,
        has_forking: &mut bool,
        checked_simulators: &mut BTreeSet<String>,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) -> (HopVerification, BoundExpr) {
        let kind = strategy.kind.as_str();
        let mut status = HopStatus::Verified;
        let mut proof_trace = None;
        let mut detail = String::new();
        let mut hop_loss = explicit_loss.clone().unwrap_or_else(BoundExpr::zero);

        match kind {
            "egg" | "rewrite" => {
                // 1. Exact equivalence MUST have loss == 0 (never non-zero or negative!).
                if let Some(ref loss) = explicit_loss {
                    if !loss.is_zero() || loss.has_negative_term() {
                        status = HopStatus::Failed;
                        *has_failure = true;
                        detail = format!(
                            "rewrite hop '{from_game} ~> {to_game}' claims non-zero loss '{}'",
                            loss.format_canonical()
                        );
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_REWRITE_NONZERO_LOSS",
                                OvenVerdict::Burnt,
                                span,
                                detail.clone(),
                            )
                            .with_cause(BurnCause::BoundFalsified)
                            .with_repair("`by egg` / `by rewrite` only proves exact (0-loss) equivalences."),
                        );
                    }
                }

                // 2. Validate that both game endpoints exist or are canonical anchors / claim endpoints.
                if !self.is_valid_game_ref(from_game, defined_games, claim_anchors)
                    || !self.is_valid_game_ref(to_game, defined_games, claim_anchors)
                {
                    status = HopStatus::Failed;
                    *has_failure = true;
                    detail = format!(
                        "rewrite hop references undefined game endpoint(s): '{from_game}' ~> '{to_game}'"
                    );
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_UNKNOWN_GAME",
                            OvenVerdict::Burnt,
                            span,
                            detail.clone(),
                        )
                        .with_repair("Define intermediate games with `game H = ...` or use canonical Real/Ideal/H*/G* anchors."),
                    );
                }

                // 3. Check secret escape in strategy arguments when inside a corrupt/simulator case.
                if is_corrupt_case {
                    let mut lb = BTreeSet::new();
                    let mut esc = false;
                    for a in &strategy.args {
                        self.check_expr_secret_escape(
                            &a.node,
                            a.span,
                            case_name,
                            corrupted_parties,
                            &mut lb,
                            &mut esc,
                            diags,
                        );
                    }
                    if esc {
                        status = HopStatus::Failed;
                        *has_failure = true;
                        detail = "secret escape in rewrite hop arguments".to_string();
                    }
                }

                // 4. Two S-expression arguments: MUST pass `proofoven_rewrite::prove_equiv` + `replay_trace`.
                if strategy.args.len() == 2 {
                    let a0 = expr_string_or_compact(&strategy.args[0].node);
                    let a1 = expr_string_or_compact(&strategy.args[1].node);
                    if a0.starts_with('(') || a1.starts_with('(') {
                        match proofoven_rewrite::prove_equiv(&a0, &a1, EggBudget::default()) {
                            EquivOutcome::Proved(trace) => {
                                if let Err(e) = proofoven_rewrite::replay_trace(&trace) {
                                    status = HopStatus::Failed;
                                    *has_failure = true;
                                    detail = format!("rewrite trace replay failed: {e}");
                                    diags.push(DiagnosticEnvelope::error(
                                        "E_PROVER_REWRITE_REPLAY",
                                        OvenVerdict::Burnt,
                                        span,
                                        detail.clone(),
                                    ));
                                } else {
                                    if status == HopStatus::Verified {
                                        detail = format!(
                                            "proved equivalent in {} rewrite step(s)",
                                            trace.steps.len()
                                        );
                                    }
                                    proof_trace = Some(trace);
                                }
                            }
                            EquivOutcome::NotEquivalent { reason } => {
                                status = HopStatus::Failed;
                                *has_failure = true;
                                detail = format!("rewrite equivalence failed: {reason}");
                                diags.push(DiagnosticEnvelope::error(
                                    "E_PROVER_REWRITE_FAIL",
                                    OvenVerdict::Burnt,
                                    span,
                                    detail.clone(),
                                ));
                            }
                            EquivOutcome::BudgetExhausted { reason, .. } => {
                                status = HopStatus::Inconclusive;
                                *has_failure = true;
                                detail = format!("rewrite budget exhausted: {reason}");
                                diags.push(DiagnosticEnvelope::error(
                                    "E_PROVER_REWRITE_BUDGET",
                                    OvenVerdict::Burnt,
                                    span,
                                    detail.clone(),
                                ));
                            }
                            EquivOutcome::SideConditionRejected { code, reason, .. } => {
                                status = HopStatus::Failed;
                                *has_failure = true;
                                detail =
                                    format!("rewrite side-condition rejected ({code}): {reason}");
                                diags.push(DiagnosticEnvelope::error(
                                    code,
                                    OvenVerdict::Burnt,
                                    span,
                                    detail.clone(),
                                ));
                            }
                        }
                        return (
                            HopVerification {
                                case_name: case_name.to_string(),
                                from_game: from_game.to_string(),
                                to_game: to_game.to_string(),
                                strategy: kind.to_string(),
                                loss_expr: hop_loss.format_canonical(),
                                status,
                                proof_trace,
                                detail,
                            },
                            hop_loss,
                        );
                    }
                }

                // 5. High-level `.oven` rewrite hint verification (NO blind whitelist!).
                if strategy.args.is_empty() {
                    status = HopStatus::Failed;
                    *has_failure = true;
                    detail = format!("hop '{from_game} ~> {to_game}' via {kind} has no rewrite rule or S-expression obligation");
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_UNKNOWN_REWRITE",
                            OvenVerdict::Burnt,
                            span,
                            detail.clone(),
                        )
                        .with_repair("Supply a registered Lean-sound rewrite rule ID or two CryptoLang s-expressions."),
                    );
                } else {
                    let mut unknown_hints = Vec::new();
                    let mut checked_hints = Vec::new();
                    for arg in &strategy.args {
                        let h = expr_string_or_compact(&arg.node);
                        checked_hints.push(h.clone());

                        // (a) Registered Lean-sound rule ID in `proofoven-rewrite` manifest.
                        if self.is_registered_rewrite_rule(&h) {
                            continue;
                        }

                        // (b) Domain-level algebraic/distributional obligation compiled to CryptoLang
                        //     and actually proved + replayed by `proofoven-rewrite`!
                        if let Some((lhs_s, rhs_s)) = algebraic_obligation_for_hint(&h) {
                            match proofoven_rewrite::prove_equiv(lhs_s, rhs_s, EggBudget::default())
                            {
                                EquivOutcome::Proved(trace) => {
                                    if let Err(e) = proofoven_rewrite::replay_trace(&trace) {
                                        status = HopStatus::Failed;
                                        *has_failure = true;
                                        detail = format!("obligation '{h}' trace replay failed: {e}");
                                        diags.push(DiagnosticEnvelope::error(
                                            "E_PROVER_REWRITE_REPLAY",
                                            OvenVerdict::Burnt,
                                            arg.span,
                                            detail.clone(),
                                        ));
                                    } else if proof_trace.is_none() {
                                        proof_trace = Some(trace);
                                    }
                                }
                                other => {
                                    status = HopStatus::Failed;
                                    *has_failure = true;
                                    detail = format!(
                                        "rewrite obligation '{h}' failed e-graph discharge: {other:?}"
                                    );
                                    diags.push(DiagnosticEnvelope::error(
                                        "E_PROVER_REWRITE_FAIL",
                                        OvenVerdict::Burnt,
                                        arg.span,
                                        detail.clone(),
                                    ));
                                }
                            }
                            continue;
                        }

                        // (c) Honest-case ZKP completeness: ONLY valid in `case honest(...)` with ZKP in scope.
                        if h == "zkp_complete"
                            && case_name.starts_with("honest")
                            && self.has_zkp_in_scope(headers)
                        {
                            continue;
                        }

                        // (d) Declared zero-loss lemma in scope.
                        if self.known_decls.contains(&h) {
                            if let Some(lb) = self.lemma_bounds.get(&h) {
                                if !lb.is_zero() {
                                    status = HopStatus::Failed;
                                    *has_failure = true;
                                    detail = format!(
                                        "lemma '{h}' has non-zero bound '{}' and cannot be discharged by exact `egg` hop",
                                        lb.format_canonical()
                                    );
                                    diags.push(DiagnosticEnvelope::error(
                                        "E_PROVER_REWRITE_NONZERO_LOSS",
                                        OvenVerdict::Burnt,
                                        arg.span,
                                        detail.clone(),
                                    ));
                                }
                            }
                            continue;
                        }

                        unknown_hints.push(h);
                    }

                    if !unknown_hints.is_empty() {
                        status = HopStatus::Failed;
                        *has_failure = true;
                        detail = format!("unregistered rewrite hint(s): {}", unknown_hints.join(", "));
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_UNKNOWN_REWRITE",
                                OvenVerdict::Burnt,
                                span,
                                format!(
                                    "hop '{from_game} ~> {to_game}' uses unrecognized/unverified rewrite hint(s): {}",
                                    unknown_hints.join(", ")
                                ),
                            )
                            .with_repair("Use a registered Lean-sound rule ID from proofoven-rewrite or explicit CryptoLang s-expressions."),
                        );
                    } else if status == HopStatus::Verified {
                        detail = format!("verified rewrite obligation(s): {}", checked_hints.join(", "));
                    }
                }
            }
            "reduce" => {
                let target_assump = if !strategy.detail.is_empty() {
                    canonical_assump_name(&strategy.detail)
                } else if let Some(a0) = strategy.args.first() {
                    canonical_assump_name(&format_expr_compact(&a0.node))
                } else {
                    String::new()
                };

                // Secret escape check in reduction arguments.
                let mut lb = BTreeSet::new();
                let mut esc = false;
                for a in &strategy.args {
                    self.check_expr_secret_escape(
                        &a.node,
                        a.span,
                        case_name,
                        corrupted_parties,
                        &mut lb,
                        &mut esc,
                        diags,
                    );
                }
                if esc {
                    status = HopStatus::Failed;
                    *has_failure = true;
                    detail = "secret escape in reduction argument".to_string();
                }

                // Target assumption MUST be declared in theorem's `assuming` or `requires`.
                if target_assump.is_empty() || !assump_in_cone(&target_assump, assumption_cone) {
                    status = HopStatus::Failed;
                    *has_failure = true;
                    detail = format!(
                        "assumption '{target_assump}' is not declared in theorem's assuming/requires cone"
                    );
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_UNSAT_OBLIGATION",
                            OvenVerdict::Burnt,
                            span,
                            format!(
                                "hop '{from_game} ~> {to_game}' reduces to undeclared assumption '{target_assump}'"
                            ),
                        )
                        .with_repair(format!(
                            "Add '{target_assump}' to the theorem's `assuming` or `requires` header."
                        )),
                    );
                }

                // Validate explicit loss when supplied: must be non-zero, non-negative, declared,
                // and reference `Adv(<target_assump>)` (or a declared underlying assumption for `requires` capabilities).
                if let Some(ref exp_b) = explicit_loss {
                    if exp_b.is_zero() || exp_b.has_negative_term() {
                        status = HopStatus::Failed;
                        *has_failure = true;
                        detail = format!(
                            "reduction to '{target_assump}' cannot claim zero or negative loss '{}'",
                            exp_b.format_canonical()
                        );
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_REDUCE_INVALID_LOSS",
                                OvenVerdict::Burnt,
                                span,
                                detail.clone(),
                            )
                            .with_cause(BurnCause::BoundFalsified),
                        );
                    } else {
                        for k in exp_b.adv_terms.keys() {
                            if !assump_in_cone(&k.name, assumption_cone) {
                                status = HopStatus::Failed;
                                *has_failure = true;
                                detail = format!(
                                    "reduction loss references undeclared assumption 'Adv({})'",
                                    k.name
                                );
                                diags.push(DiagnosticEnvelope::error(
                                    "E_PROVER_UNSAT_OBLIGATION",
                                    OvenVerdict::Burnt,
                                    span,
                                    detail.clone(),
                                ));
                            }
                        }
                        if !target_assump.is_empty()
                            && assump_in_cone(&target_assump, assuming_only)
                        {
                            let references_target = exp_b
                                .adv_terms
                                .keys()
                                .any(|k| assump_matches(&k.name, &target_assump));
                            if !references_target {
                                status = HopStatus::Failed;
                                *has_failure = true;
                                detail = format!(
                                    "reduction to '{target_assump}' must reference Adv({target_assump}) in its loss, got '{}'",
                                    exp_b.format_canonical()
                                );
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_PROVER_REDUCE_INVALID_LOSS",
                                        OvenVerdict::Burnt,
                                        span,
                                        detail.clone(),
                                    )
                                    .with_cause(BurnCause::BoundFalsified),
                                );
                            }
                        } else if !target_assump.is_empty()
                            && exp_b.adv_terms.is_empty()
                            && exp_b.stat_terms.is_empty()
                        {
                            status = HopStatus::Failed;
                            *has_failure = true;
                            detail = format!(
                                "reduction to '{target_assump}' requires an Adv(...) or concrete asymptotic loss term, got '{}'",
                                exp_b.format_canonical()
                            );
                            diags.push(DiagnosticEnvelope::error(
                                "E_PROVER_REDUCE_INVALID_LOSS",
                                OvenVerdict::Burnt,
                                span,
                                detail.clone(),
                            ));
                        }
                    }
                } else if !target_assump.is_empty() {
                    hop_loss = BoundExpr::adv(&target_assump, SymCoeff::constant(1.0));
                }

                if status == HopStatus::Verified {
                    detail = format!("reduced to declared assumption '{target_assump}'");
                }
            }
            "hybrid" => {
                let range_expr = strategy.args.first().map(|a| &a.node);
                let mult = range_expr
                    .map(extract_hybrid_multiplier)
                    .unwrap_or_else(|| SymCoeff::var("delta"));
                let using_ref = strategy
                    .args
                    .get(1)
                    .map(|a| canonical_assump_name(&format_expr_compact(&a.node)))
                    .unwrap_or_default();

                // Check negative loss or undeclared assumptions in explicit loss.
                if let Some(ref exp_b) = explicit_loss {
                    if exp_b.has_negative_term() {
                        status = HopStatus::Failed;
                        *has_failure = true;
                        detail = format!("hybrid hop has negative loss '{}'", exp_b.format_canonical());
                        diags.push(DiagnosticEnvelope::error(
                            "E_LEAN_COST_MISMATCH",
                            OvenVerdict::Burnt,
                            span,
                            detail.clone(),
                        ));
                    }
                    for k in exp_b.adv_terms.keys() {
                        if !assump_in_cone(&k.name, assumption_cone) {
                            status = HopStatus::Failed;
                            *has_failure = true;
                            detail = format!(
                                "hybrid loss references undeclared assumption 'Adv({})'",
                                k.name
                            );
                            diags.push(DiagnosticEnvelope::error(
                                "E_PROVER_UNSAT_OBLIGATION",
                                OvenVerdict::Burnt,
                                span,
                                detail.clone(),
                            ));
                        }
                    }
                }

                let ref_known = using_ref.is_empty()
                    || self.known_decls.contains(&using_ref)
                    || assump_in_cone(&using_ref, assumption_cone);

                if !ref_known {
                    status = HopStatus::Failed;
                    *has_failure = true;
                    detail = format!("hybrid step lemma/assumption '{using_ref}' not found");
                    diags.push(DiagnosticEnvelope::error(
                        "E_PROVER_UNSAT_OBLIGATION",
                        OvenVerdict::Burnt,
                        span,
                        format!(
                            "hop '{from_game} ~> {to_game}' references unknown hybrid lemma '{using_ref}'"
                        ),
                    ));
                } else {
                    let lemma_step_bound = self.lemma_bounds.get(&using_ref).cloned();
                    match (explicit_loss.clone(), lemma_step_bound) {
                        (None, Some(step_b)) => {
                            hop_loss = step_b.mul_by_coeff(&mult);
                        }
                        (Some(exp_b), Some(step_b)) => {
                            let expected = step_b.mul_by_coeff(&mult);
                            if !step_b.is_zero() {
                                let mms = expected.check_le(&exp_b);
                                if !mms.is_empty() {
                                    status = HopStatus::Failed;
                                    *has_failure = true;
                                    let first = &mms[0];
                                    detail = format!("hybrid loss undercounted: {}", first.message());
                                    diags.push(
                                        DiagnosticEnvelope::error(
                                            "E_LEAN_COST_MISMATCH",
                                            OvenVerdict::Burnt,
                                            span,
                                            format!(
                                                "hybrid hop '{from_game} ~> {to_game}' expected loss '{}' but claimed '{}'",
                                                expected.format_canonical(),
                                                exp_b.format_canonical()
                                            ),
                                        )
                                        .with_cause(BurnCause::BoundFalsified),
                                    );
                                }
                            }
                            hop_loss = exp_b;
                        }
                        (Some(exp_b), None) => {
                            hop_loss = exp_b;
                        }
                        (None, None) => {
                            if using_ref.to_ascii_lowercase().contains("hvzk") {
                                hop_loss = BoundExpr::zero();
                            } else if !using_ref.is_empty() {
                                hop_loss = BoundExpr::adv(&using_ref, mult.clone());
                            }
                        }
                    }
                    if status == HopStatus::Verified {
                        detail = format!(
                            "hybrid induction over {} using '{}' (multiplier {})",
                            strategy.detail,
                            using_ref,
                            mult.format_inline()
                        );
                    }
                }
            }
            "bad_event" => {
                let using_lemma = if !strategy.detail.is_empty() {
                    Some(canonical_assump_name(&strategy.detail))
                } else {
                    None
                };

                if let Some(ref lem) = using_lemma {
                    if !self.known_decls.contains(lem) && !assump_in_cone(lem, assumption_cone) {
                        status = HopStatus::Failed;
                        *has_failure = true;
                        detail = format!("bad_event justification lemma '{lem}' not declared");
                        diags.push(DiagnosticEnvelope::error(
                            "E_PROVER_UNSAT_OBLIGATION",
                            OvenVerdict::Burnt,
                            span,
                            detail.clone(),
                        ));
                    }
                }

                if let Some(ref exp_b) = explicit_loss {
                    if exp_b.is_zero() || exp_b.has_negative_term() {
                        status = HopStatus::Failed;
                        *has_failure = true;
                        detail = format!(
                            "bad_event hop requires a strictly positive statistical/collision loss, got '{}'",
                            exp_b.format_canonical()
                        );
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_BAD_EVENT_INVALID_LOSS",
                                OvenVerdict::Burnt,
                                span,
                                detail.clone(),
                            )
                            .with_cause(BurnCause::BoundFalsified),
                        );
                    } else {
                        for k in exp_b.adv_terms.keys() {
                            if !assump_in_cone(&k.name, assumption_cone) {
                                status = HopStatus::Failed;
                                *has_failure = true;
                                detail = format!(
                                    "bad_event loss references undeclared assumption 'Adv({})'",
                                    k.name
                                );
                                diags.push(DiagnosticEnvelope::error(
                                    "E_PROVER_UNSAT_OBLIGATION",
                                    OvenVerdict::Burnt,
                                    span,
                                    detail.clone(),
                                ));
                            }
                        }
                        if let Some(lem) = &using_lemma {
                            if let Some(lem_b) = self.lemma_bounds.get(lem) {
                                if !lem_b.is_zero() {
                                    let mms = lem_b.check_le(exp_b);
                                    if !mms.is_empty() {
                                        status = HopStatus::Failed;
                                        *has_failure = true;
                                        detail = format!(
                                            "bad_event loss '{}' is below justification lemma '{}' bound '{}'",
                                            exp_b.format_canonical(),
                                            lem,
                                            lem_b.format_canonical()
                                        );
                                        diags.push(
                                            DiagnosticEnvelope::error(
                                                "E_LEAN_BOUND_MISMATCH",
                                                OvenVerdict::Burnt,
                                                span,
                                                detail.clone(),
                                            )
                                            .with_cause(BurnCause::BoundFalsified),
                                        );
                                    }
                                }
                            }
                        }
                    }
                } else if let Some(lem) = &using_lemma {
                    if let Some(b) = self.lemma_bounds.get(lem) {
                        hop_loss = b.clone();
                        if hop_loss.is_zero() || hop_loss.has_negative_term() {
                            status = HopStatus::Failed;
                            *has_failure = true;
                            detail = format!(
                                "bad_event lemma '{lem}' has zero/negative bound '{}'",
                                hop_loss.format_canonical()
                            );
                            diags.push(DiagnosticEnvelope::error(
                                "E_PROVER_BAD_EVENT_INVALID_LOSS",
                                OvenVerdict::Burnt,
                                span,
                                detail.clone(),
                            ));
                        }
                    } else if self.known_decls.contains(lem) {
                        hop_loss = parse_bound_str("negl(lambda)");
                    }
                } else {
                    status = HopStatus::Failed;
                    *has_failure = true;
                    detail =
                        "bad_event hop requires a non-zero statistical/collision loss expression or justification lemma"
                            .to_string();
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_BAD_EVENT_INVALID_LOSS",
                            OvenVerdict::Burnt,
                            span,
                            detail.clone(),
                        )
                        .with_cause(BurnCause::BoundFalsified),
                    );
                }

                if status == HopStatus::Verified {
                    detail = format!(
                        "identical-until-bad hop{}",
                        using_lemma
                            .as_deref()
                            .map(|l| format!(" using '{l}'"))
                            .unwrap_or_default()
                    );
                }
            }
            "stat_tvd" => {
                // Verify statistical/IT step: no negative loss and no computational `Adv(...)` terms!
                if hop_loss.has_negative_term() {
                    status = HopStatus::Failed;
                    *has_failure = true;
                    detail = format!(
                        "stat_tvd hop has negative loss '{}'",
                        hop_loss.format_canonical()
                    );
                    diags.push(DiagnosticEnvelope::error(
                        "E_PROVER_STAT_TVD_INVALID_LOSS",
                        OvenVerdict::Burnt,
                        span,
                        detail.clone(),
                    ));
                }

                if !hop_loss.adv_terms.is_empty() {
                    status = HopStatus::Failed;
                    *has_failure = true;
                    detail = format!(
                        "stat_tvd hop cannot hide computational advantage term(s) in loss '{}'",
                        hop_loss.format_canonical()
                    );
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_STAT_TVD_COMPUTATIONAL",
                            OvenVerdict::Burnt,
                            span,
                            detail.clone(),
                        )
                        .with_repair("Use `reduce` or `hybrid` for computational assumptions; `stat_tvd` is strictly for statistical/IT bounds."),
                    );
                }

                // Check arguments don't smuggle computational assumptions or secret escapes.
                for a in &strategy.args {
                    let txt = format_expr_compact(&a.node);
                    let parsed_arg = parse_bound_ast(&a.node);
                    if !parsed_arg.adv_terms.is_empty()
                        || (!assuming_only.is_empty() && assump_in_cone(&txt, assuming_only))
                    {
                        status = HopStatus::Failed;
                        *has_failure = true;
                        detail = format!(
                            "stat_tvd argument '{txt}' references computational assumption; statistical TVD hops cannot rely on computational hardness"
                        );
                        diags.push(DiagnosticEnvelope::error(
                            "E_PROVER_STAT_TVD_COMPUTATIONAL",
                            OvenVerdict::Burnt,
                            a.span,
                            detail.clone(),
                        ));
                    }
                }

                // Standalone `by stat_tvd` with no explicit loss cannot discharge a computational theorem bound.
                if is_standalone_by && explicit_loss.is_none() {
                    if let Some(hb) = &headers.bound {
                        let parsed_hb = parse_bound_ast(&hb.node);
                        if !parsed_hb.adv_terms.is_empty() {
                            status = HopStatus::Failed;
                            *has_failure = true;
                            detail = format!(
                                "standalone `by stat_tvd` cannot discharge computational bound '{}'",
                                parsed_hb.format_canonical()
                            );
                            diags.push(DiagnosticEnvelope::error(
                                "E_PROVER_STAT_TVD_COMPUTATIONAL",
                                OvenVerdict::Burnt,
                                span,
                                detail.clone(),
                            ));
                        }
                    }
                }

                if explicit_loss.is_none() {
                    hop_loss = BoundExpr::zero();
                }
                if status == HopStatus::Verified {
                    detail = "statistical TVD hop verified".to_string();
                }
            }
            "forking" => {
                *has_forking = true;
                let target_assump = strategy
                    .args
                    .first()
                    .map(|a| canonical_assump_name(&format_expr_compact(&a.node)))
                    .unwrap_or_default();

                // 1. Forking lemma REQUIRES a ROM oracle or Fiat-Shamir transform in scope.
                if !self.has_rom_or_fs_in_scope(headers) {
                    status = HopStatus::Failed;
                    *has_failure = true;
                    detail = "forking-lemma hop requires a ROM oracle or FiatShamir transform in scope"
                        .to_string();
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_FORKING_REQUIRES_ROM",
                            OvenVerdict::Burnt,
                            span,
                            format!(
                                "hop '{from_game} ~> {to_game}' invokes `forking` without a ROM oracle or FiatShamir transform in scope"
                            ),
                        )
                        .with_repair("Declare `in ROM(H)` on the theorem `threat` header or add a `ROM` / `FiatShamir` oracle in scope."),
                    );
                }

                // 2. Target assumption must be declared in `assuming` or `requires`.
                if target_assump.is_empty() || !assump_in_cone(&target_assump, assumption_cone) {
                    status = HopStatus::Failed;
                    *has_failure = true;
                    detail = format!(
                        "forking target assumption '{target_assump}' is not declared in theorem's assuming/requires cone"
                    );
                    diags.push(DiagnosticEnvelope::error(
                        "E_PROVER_UNSAT_OBLIGATION",
                        OvenVerdict::Burnt,
                        span,
                        detail.clone(),
                    ));
                }

                // 3. Require a strictly non-zero, non-negative loss term.
                if let Some(ref exp_b) = explicit_loss {
                    if exp_b.is_zero() || exp_b.has_negative_term() {
                        status = HopStatus::Failed;
                        *has_failure = true;
                        detail = format!(
                            "forking hop requires a non-zero loss term, got '{}'",
                            exp_b.format_canonical()
                        );
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_FORKING_INVALID_LOSS",
                                OvenVerdict::Burnt,
                                span,
                                detail.clone(),
                            )
                            .with_cause(BurnCause::BoundFalsified),
                        );
                    }
                } else if !target_assump.is_empty() {
                    hop_loss = BoundExpr::adv_sqrt(&target_assump, SymCoeff::var("q_H"));
                }

                if status == HopStatus::Verified {
                    detail =
                        format!("forking-lemma hop (alpha = 1/2 root loss on '{target_assump}')");
                }
            }
            "sim_synth" => {
                let mut lb = BTreeSet::new();
                let mut esc = false;
                for a in &strategy.args {
                    self.check_expr_secret_escape(
                        &a.node,
                        a.span,
                        case_name,
                        corrupted_parties,
                        &mut lb,
                        &mut esc,
                        diags,
                    );
                    let sim_txt = format_expr_compact(&a.node);
                    let sim_base = sim_txt.split('(').next().unwrap_or(&sim_txt).trim();
                    if let Some((_, sim_body)) = self.simulators.get(sim_base) {
                        checked_simulators.insert(sim_base.to_string());
                        let mut sim_lb = BTreeSet::new();
                        self.check_stmts_secret_escape(
                            sim_body,
                            &format!("{case_name} / simulator {sim_base}"),
                            corrupted_parties,
                            &mut sim_lb,
                            &mut esc,
                            diags,
                        );
                    }
                }
                if esc {
                    status = HopStatus::Failed;
                    *has_failure = true;
                    detail = "simulator secret escape detected".to_string();
                } else {
                    detail = "simulator synthesis hop validated".to_string();
                }
            }
            "admit" => {
                *admit_count += 1;
                status = HopStatus::Admitted;
                if explicit_loss.is_none() {
                    for a in &strategy.args {
                        if let Expr::Binary {
                            op: proofoven_syntax::BinOp::Eq,
                            lhs,
                            rhs,
                        } = &a.node
                        {
                            if format_expr_compact(&lhs.node) == "bound" {
                                hop_loss = parse_bound_ast(&rhs.node);
                            }
                        }
                    }
                }
                if self.cfg.strict_l3 || self.ir.level == Level::L3 {
                    *has_underbaked = true;
                    diags.push(DiagnosticEnvelope::error(
                        "E_L3_ADMIT_FORBIDDEN",
                        OvenVerdict::Underbaked,
                        span,
                        format!(
                            "admit hop '{from_game} ~> {to_game}' is forbidden under L3 verification"
                        ),
                    ));
                    detail = "admitted hop rejected under L3".to_string();
                } else {
                    diags.push(DiagnosticEnvelope::warning(
                        "W_ADMIT_HOP",
                        span,
                        format!(
                            "open admitted hop '{from_game} ~> {to_game}' (PAR-BAKED until discharged)"
                        ),
                    ));
                    detail = "open admitted hop (L2 par-baked)".to_string();
                }
            }
            other => {
                status = HopStatus::Failed;
                *has_failure = true;
                detail = format!("unknown proof strategy '{other}'");
                diags.push(DiagnosticEnvelope::error(
                    "E_PROVER_UNKNOWN_STRATEGY",
                    OvenVerdict::Burnt,
                    span,
                    format!("hop '{from_game} ~> {to_game}' uses unknown strategy '{other}'"),
                ));
            }
        }

        (
            HopVerification {
                case_name: case_name.to_string(),
                from_game: from_game.to_string(),
                to_game: to_game.to_string(),
                strategy: kind.to_string(),
                loss_expr: hop_loss.format_canonical(),
                status,
                proof_trace,
                detail,
            },
            hop_loss,
        )
    }

    fn is_registered_rewrite_rule(&self, hint: &str) -> bool {
        if proofoven_rewrite::is_registered_rule(hint) {
            return true;
        }
        let with_rw = format!("rw_{hint}");
        self.rewrite_rule_ids.contains(&with_rw)
    }

    fn is_valid_game_ref(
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

    fn check_game_patch_secret_escape(
        &self,
        patch: &Spanned<GamePatch>,
        case_name: &str,
        corrupted_parties: &BTreeSet<String>,
        local_bound: &mut BTreeSet<String>,
        has_failure: &mut bool,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        match &patch.node {
            GamePatch::Replace { replacement, .. } => {
                // Only inspect `replacement` (simulator / hybrid substitution); `target` is the real-world expr being replaced.
                let mut lb = local_bound.clone();
                self.check_expr_secret_escape(
                    &replacement.node,
                    replacement.span,
                    case_name,
                    corrupted_parties,
                    &mut lb,
                    has_failure,
                    diags,
                );
            }
            GamePatch::OnHandler { args, guard, body, .. } => {
                let mut handler_bound = local_bound.clone();
                for a in args {
                    collect_expr_idents(&a.node, &mut handler_bound);
                }
                if let Some(g) = guard {
                    self.check_expr_secret_escape(
                        &g.node,
                        g.span,
                        case_name,
                        corrupted_parties,
                        &mut handler_bound,
                        has_failure,
                        diags,
                    );
                }
                self.check_stmts_secret_escape(
                    body,
                    case_name,
                    corrupted_parties,
                    &mut handler_bound,
                    has_failure,
                    diags,
                );
            }
            GamePatch::Stmt(stmt) => {
                self.check_stmt_secret_escape(
                    stmt,
                    patch.span,
                    case_name,
                    corrupted_parties,
                    local_bound,
                    has_failure,
                    diags,
                );
            }
        }
    }

    fn check_stmts_secret_escape(
        &self,
        stmts: &[Spanned<Stmt>],
        case_name: &str,
        corrupted_parties: &BTreeSet<String>,
        local_bound: &mut BTreeSet<String>,
        has_failure: &mut bool,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        for s in stmts {
            self.check_stmt_secret_escape(
                &s.node,
                s.span,
                case_name,
                corrupted_parties,
                local_bound,
                has_failure,
                diags,
            );
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_stmt_secret_escape(
        &self,
        stmt: &Stmt,
        span: Span,
        case_name: &str,
        corrupted_parties: &BTreeSet<String>,
        local_bound: &mut BTreeSet<String>,
        has_failure: &mut bool,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        match stmt {
            Stmt::Assign { pattern, value, .. } => {
                self.check_expr_secret_escape(
                    &value.node,
                    value.span,
                    case_name,
                    corrupted_parties,
                    local_bound,
                    has_failure,
                    diags,
                );
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                local_bound.extend(bound);
            }
            Stmt::Sample { pattern, dist } => {
                self.check_expr_secret_escape(
                    &dist.node,
                    dist.span,
                    case_name,
                    corrupted_parties,
                    local_bound,
                    has_failure,
                    diags,
                );
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                local_bound.extend(bound);
            }
            Stmt::Recv { pattern, source } => {
                self.check_expr_secret_escape(
                    &source.node,
                    source.span,
                    case_name,
                    corrupted_parties,
                    local_bound,
                    has_failure,
                    diags,
                );
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                local_bound.extend(bound);
            }
            Stmt::Output(e)
            | Stmt::Yield(e)
            | Stmt::Expr(e)
            | Stmt::Send { msg: e, .. }
            | Stmt::Deliver { msg: e, .. }
            | Stmt::Verify { cond: e, .. }
            | Stmt::Assert { cond: e, .. } => {
                self.check_expr_secret_escape(
                    &e.node,
                    e.span,
                    case_name,
                    corrupted_parties,
                    local_bound,
                    has_failure,
                    diags,
                );
            }
            Stmt::Return(Some(e)) => {
                self.check_expr_secret_escape(
                    &e.node,
                    e.span,
                    case_name,
                    corrupted_parties,
                    local_bound,
                    has_failure,
                    diags,
                );
            }
            Stmt::Leak(args) => {
                for a in args {
                    self.check_expr_secret_escape(
                        &a.value.node,
                        a.value.span,
                        case_name,
                        corrupted_parties,
                        local_bound,
                        has_failure,
                        diags,
                    );
                }
            }
            Stmt::For { var, iter, body } => {
                self.check_expr_secret_escape(
                    &iter.node,
                    iter.span,
                    case_name,
                    corrupted_parties,
                    local_bound,
                    has_failure,
                    diags,
                );
                let mut loop_bound = local_bound.clone();
                let mut bound = Vec::new();
                collect_pattern_idents(var, &mut bound);
                loop_bound.extend(bound);
                self.check_stmts_secret_escape(
                    body,
                    case_name,
                    corrupted_parties,
                    &mut loop_bound,
                    has_failure,
                    diags,
                );
            }
            Stmt::While { cond, body, .. } => {
                self.check_expr_secret_escape(
                    &cond.node,
                    cond.span,
                    case_name,
                    corrupted_parties,
                    local_bound,
                    has_failure,
                    diags,
                );
                let mut loop_bound = local_bound.clone();
                self.check_stmts_secret_escape(
                    body,
                    case_name,
                    corrupted_parties,
                    &mut loop_bound,
                    has_failure,
                    diags,
                );
            }
            Stmt::Loop { body } => {
                let mut loop_bound = local_bound.clone();
                self.check_stmts_secret_escape(
                    body,
                    case_name,
                    corrupted_parties,
                    &mut loop_bound,
                    has_failure,
                    diags,
                );
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.check_expr_secret_escape(
                    &cond.node,
                    cond.span,
                    case_name,
                    corrupted_parties,
                    local_bound,
                    has_failure,
                    diags,
                );
                let mut tb = local_bound.clone();
                self.check_stmts_secret_escape(
                    then_branch,
                    case_name,
                    corrupted_parties,
                    &mut tb,
                    has_failure,
                    diags,
                );
                if let Some(eb) = else_branch {
                    let mut elb = local_bound.clone();
                    self.check_stmts_secret_escape(
                        eb,
                        case_name,
                        corrupted_parties,
                        &mut elb,
                        has_failure,
                        diags,
                    );
                }
            }
            Stmt::Match { scrutinee, arms } => {
                self.check_expr_secret_escape(
                    &scrutinee.node,
                    scrutinee.span,
                    case_name,
                    corrupted_parties,
                    local_bound,
                    has_failure,
                    diags,
                );
                for (pat, arm_body) in arms {
                    let mut ab = local_bound.clone();
                    let mut bound = Vec::new();
                    collect_pattern_idents(pat, &mut bound);
                    ab.extend(bound);
                    self.check_stmts_secret_escape(
                        arm_body,
                        case_name,
                        corrupted_parties,
                        &mut ab,
                        has_failure,
                        diags,
                    );
                }
            }
            _ => {
                let _ = span;
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_expr_secret_escape(
        &self,
        expr: &Expr,
        span: Span,
        case_name: &str,
        corrupted_parties: &BTreeSet<String>,
        local_bound: &mut BTreeSet<String>,
        has_failure: &mut bool,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        let honest_secrets = self.secrets.honest_secrets_for(corrupted_parties);
        let honest_parties = self.secrets.honest_parties_for(corrupted_parties);
        let mut findings: Vec<(String, &'static str)> = Vec::new();
        self.scan_expr_for_secret_escapes(
            expr,
            corrupted_parties,
            &honest_secrets,
            &honest_parties,
            local_bound,
            &mut findings,
        );
        for (sym, reason) in findings {
            *has_failure = true;
            diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_SECRET_ESCAPE",
                    OvenVerdict::Burnt,
                    span,
                    format!("secret escape in '{case_name}': '{sym}' {reason}"),
                )
                .with_cause(BurnCause::SecretEscape)
                .with_repair("Restrict simulators and reductions to ideal leakage, public transcript messages, and corrupted-party state."),
            );
        }
    }

    fn scan_expr_for_secret_escapes(
        &self,
        expr: &Expr,
        corrupted_parties: &BTreeSet<String>,
        honest_secrets: &BTreeSet<String>,
        honest_parties: &BTreeSet<String>,
        local_bound: &BTreeSet<String>,
        out: &mut Vec<(String, &'static str)>,
    ) {
        match expr {
            Expr::Ident(name) => {
                if local_bound.contains(name)
                    || self.secrets.public_transcript_vars.contains(name)
                    || self.known_decls.contains(name)
                    || self.secrets.is_corrupted_owned(name, corrupted_parties)
                {
                    return;
                }
                if honest_secrets.contains(name) {
                    out.push((name.clone(), "references honest party private state/coin"));
                } else if is_secret_name(name) {
                    out.push((name.clone(), "references unguarded secret variable"));
                }
            }
            Expr::Field { base, field } => {
                if let Expr::Ident(b) = &base.node {
                    if b.eq_ignore_ascii_case("honest") || honest_parties.contains(b) {
                        out.push((
                            format!("{b}.{field}"),
                            "directly accesses honest party private field",
                        ));
                        return;
                    }
                }
                self.scan_expr_for_secret_escapes(
                    &base.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    local_bound,
                    out,
                );
            }
            // Cardinality `|X|` only exposes input/set size metadata (explicit leakage), not secret values.
            Expr::Card(_) => {}
            Expr::Unary { expr: inner, .. } | Expr::InlineSample(inner) | Expr::Prob(inner) => {
                self.scan_expr_for_secret_escapes(
                    &inner.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    local_bound,
                    out,
                );
            }
            Expr::Binary { lhs, rhs, .. } => {
                self.scan_expr_for_secret_escapes(
                    &lhs.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    local_bound,
                    out,
                );
                self.scan_expr_for_secret_escapes(
                    &rhs.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    local_bound,
                    out,
                );
            }
            Expr::Call { callee, args, .. } => {
                self.scan_expr_for_secret_escapes(
                    &callee.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    local_bound,
                    out,
                );
                for a in args {
                    self.scan_expr_for_secret_escapes(
                        &a.value.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        local_bound,
                        out,
                    );
                }
            }
            Expr::Index { base, index } => {
                self.scan_expr_for_secret_escapes(
                    &base.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    local_bound,
                    out,
                );
                self.scan_expr_for_secret_escapes(
                    &index.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    local_bound,
                    out,
                );
            }
            Expr::Slice { base, start, end } => {
                self.scan_expr_for_secret_escapes(
                    &base.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    local_bound,
                    out,
                );
                if let Some(s) = start {
                    self.scan_expr_for_secret_escapes(
                        &s.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        local_bound,
                        out,
                    );
                }
                if let Some(e) = end {
                    self.scan_expr_for_secret_escapes(
                        &e.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        local_bound,
                        out,
                    );
                }
            }
            Expr::Range { start, end, .. } => {
                self.scan_expr_for_secret_escapes(
                    &start.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    local_bound,
                    out,
                );
                self.scan_expr_for_secret_escapes(
                    &end.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    local_bound,
                    out,
                );
            }
            Expr::Tuple(items) | Expr::List(items) | Expr::Set(items) => {
                for it in items {
                    self.scan_expr_for_secret_escapes(
                        &it.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        local_bound,
                        out,
                    );
                }
            }
            Expr::Map(entries) => {
                for (k, v) in entries {
                    self.scan_expr_for_secret_escapes(
                        &k.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        local_bound,
                        out,
                    );
                    self.scan_expr_for_secret_escapes(
                        &v.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        local_bound,
                        out,
                    );
                }
            }
            Expr::ListComp {
                elem,
                var,
                iter,
                filter,
            }
            | Expr::SetComp {
                elem,
                var,
                iter,
                filter,
            } => {
                self.scan_expr_for_secret_escapes(
                    &iter.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    local_bound,
                    out,
                );
                let mut inner_bound = local_bound.clone();
                let mut bound = Vec::new();
                collect_pattern_idents(var, &mut bound);
                inner_bound.extend(bound);
                self.scan_expr_for_secret_escapes(
                    &elem.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    &inner_bound,
                    out,
                );
                if let Some(f) = filter {
                    self.scan_expr_for_secret_escapes(
                        &f.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        &inner_bound,
                        out,
                    );
                }
            }
            Expr::Lambda { params, body } => {
                let mut inner_bound = local_bound.clone();
                for p in params {
                    inner_bound.insert(p.name.clone());
                }
                match body {
                    LambdaBody::Expr(e) => self.scan_expr_for_secret_escapes(
                        &e.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        &inner_bound,
                        out,
                    ),
                    LambdaBody::Block(stmts) => {
                        for s in stmts {
                            if let Stmt::Return(Some(e)) | Stmt::Expr(e) = &s.node {
                                self.scan_expr_for_secret_escapes(
                                    &e.node,
                                    corrupted_parties,
                                    honest_secrets,
                                    honest_parties,
                                    &inner_bound,
                                    out,
                                );
                            }
                        }
                    }
                }
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                self.scan_expr_for_secret_escapes(
                    &cond.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    local_bound,
                    out,
                );
                self.scan_expr_for_secret_escapes(
                    &then_expr.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    local_bound,
                    out,
                );
                self.scan_expr_for_secret_escapes(
                    &else_expr.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    local_bound,
                    out,
                );
            }
            Expr::Realizes { proto, func } => {
                self.scan_expr_for_secret_escapes(
                    &proto.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    local_bound,
                    out,
                );
                self.scan_expr_for_secret_escapes(
                    &func.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    local_bound,
                    out,
                );
            }
            Expr::Int(_)
            | Expr::BigInt(_)
            | Expr::Float(_)
            | Expr::Bool(_)
            | Expr::Str(_)
            | Expr::Bits { .. }
            | Expr::HexBytes(_) => {}
        }
    }
}

/// Compile high-level algebraic/distributional `.oven` rewrite tactic names into concrete
/// `CryptoLang` s-expression equivalence obligations that MUST be proved & replayed by `proofoven-rewrite`.
fn algebraic_obligation_for_hint(hint: &str) -> Option<(&'static str, &'static str)> {
    match hint {
        "group_exp_comm" => Some(("(gmul (gexp g a) (gexp g b))", "(gexp g (add b a))")),
        "elgamal_hom_correct" => Some(("(gmul (gexp g a) (gexp g b))", "(gexp g (add a b))")),
        "bijective_reparam" => Some(("(sample r Zq (gexp g (add r x)))", "(sample r Zq (gexp g r))")),
        "otp_perfect" => Some(("(sample k U (xor k m))", "(sample k U k)")),
        "shamir_blind" | "shamir_perfect" | "vigenere_otp" => {
            Some(("(sample k Zq (add k m))", "(sample k Zq k)"))
        }
        _ => None,
    }
}

fn mentions_rom_or_fs(text: &str) -> bool {
    let low = text.to_ascii_lowercase();
    low.contains("randomoracle")
        || low.contains("fiatshamir")
        || low.contains("fiat_shamir")
        || low
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .any(|tok| matches!(tok, "rom" | "qrom" | "lazyro" | "eagerro" | "fs"))
}

fn mentions_zkp(text: &str) -> bool {
    let low = text.to_ascii_lowercase();
    low.contains("zkp")
        || low.contains("sigma")
        || low.contains("hvzk")
        || low.contains("knowledgesoundness")
}

fn is_public_coin_challenge(party: &str, var: &str) -> bool {
    let is_verifier = matches!(party, "V" | "Verifier" | "verifier");
    let lower = var.to_ascii_lowercase();
    is_verifier && matches!(lower.as_str(), "c" | "e" | "chal" | "challenge")
}

fn collect_direct_wire_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(name) => {
            out.insert(name.clone());
        }
        Expr::Tuple(elems) | Expr::List(elems) | Expr::Set(elems) => {
            for e in elems {
                collect_direct_wire_idents(&e.node, out);
            }
        }
        _ => {}
    }
}

fn collect_input_pattern_vars(expr: &Expr, out: &mut Vec<String>) {
    match expr {
        Expr::Ident(name) => out.push(name.clone()),
        Expr::Call { args, .. } => {
            for a in args {
                collect_input_pattern_vars(&a.value.node, out);
            }
        }
        Expr::Tuple(elems) | Expr::List(elems) | Expr::Set(elems) => {
            for e in elems {
                collect_input_pattern_vars(&e.node, out);
            }
        }
        _ => {}
    }
}

fn collect_pattern_idents(pat: &Pattern, out: &mut Vec<String>) {
    match pat {
        Pattern::Ident(s) => out.push(s.clone()),
        Pattern::Tuple(ps) => {
            for p in ps {
                collect_pattern_idents(p, out);
            }
        }
        Pattern::Constructor { args, .. } => {
            for p in args {
                collect_pattern_idents(p, out);
            }
        }
        Pattern::Index { base, .. } | Pattern::Field { base, .. } => out.push(base.clone()),
        Pattern::Wildcard | Pattern::Literal(_) => {}
    }
}

fn collect_expr_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner) => collect_expr_idents(&inner.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_idents(&lhs.node, out);
            collect_expr_idents(&rhs.node, out);
        }
        Expr::Call { callee, args, .. } => {
            collect_expr_idents(&callee.node, out);
            for a in args {
                collect_expr_idents(&a.value.node, out);
            }
        }
        Expr::Field { base, .. } => collect_expr_idents(&base.node, out),
        Expr::Index { base, index } => {
            collect_expr_idents(&base.node, out);
            collect_expr_idents(&index.node, out);
        }
        Expr::Slice { base, start, end } => {
            collect_expr_idents(&base.node, out);
            if let Some(s) = start {
                collect_expr_idents(&s.node, out);
            }
            if let Some(e) = end {
                collect_expr_idents(&e.node, out);
            }
        }
        Expr::Range { start, end, .. } => {
            collect_expr_idents(&start.node, out);
            collect_expr_idents(&end.node, out);
        }
        Expr::Tuple(items) | Expr::List(items) | Expr::Set(items) => {
            for it in items {
                collect_expr_idents(&it.node, out);
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                collect_expr_idents(&k.node, out);
                collect_expr_idents(&v.node, out);
            }
        }
        Expr::ListComp { elem, iter, filter, .. } | Expr::SetComp { elem, iter, filter, .. } => {
            collect_expr_idents(&elem.node, out);
            collect_expr_idents(&iter.node, out);
            if let Some(f) = filter {
                collect_expr_idents(&f.node, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_expr_idents(&cond.node, out);
            collect_expr_idents(&then_expr.node, out);
            collect_expr_idents(&else_expr.node, out);
        }
        Expr::Realizes { proto, func } => {
            collect_expr_idents(&proto.node, out);
            collect_expr_idents(&func.node, out);
        }
        _ => {}
    }
}

fn collect_claim_anchors(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Binary { lhs, rhs, .. } => {
            out.insert(format_expr_compact(&lhs.node));
            out.insert(format_expr_compact(&rhs.node));
            collect_claim_anchors(&lhs.node, out);
            collect_claim_anchors(&rhs.node, out);
        }
        Expr::Realizes { proto, func } => {
            out.insert(format_expr_compact(&proto.node));
            out.insert(format_expr_compact(&func.node));
            collect_claim_anchors(&proto.node, out);
            collect_claim_anchors(&func.node, out);
        }
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Call { callee, .. } => {
            out.insert(format_expr_compact(&callee.node));
            out.insert(format_expr_compact(expr));
        }
        _ => {
            out.insert(format_expr_compact(expr));
        }
    }
}

fn collect_decls<'a>(items: &'a [Spanned<TopDecl>], out: &mut Vec<&'a Spanned<TopDecl>>) {
    for item in items {
        out.push(item);
        match &item.node {
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                collect_decls(body, out);
            }
            _ => {}
        }
    }
}

fn assump_matches(a: &str, b: &str) -> bool {
    if a.eq_ignore_ascii_case(b) {
        return true;
    }
    let a_base = a.split('(').next().unwrap_or(a);
    let b_base = b.split('(').next().unwrap_or(b);
    a_base.eq_ignore_ascii_case(b_base)
}

fn assump_in_cone(target: &str, cone: &[String]) -> bool {
    cone.iter().any(|c| assump_matches(c, target))
}

fn expr_string_or_compact(expr: &Expr) -> String {
    match expr {
        Expr::Str(s) => s.clone(),
        other => format_expr_compact(other),
    }
}

fn proof_contains_forking(items: &[Spanned<ProofItem>]) -> bool {
    for item in items {
        match &item.node {
            ProofItem::ByStrategy(s) if s.kind == "forking" => return true,
            ProofItem::HopChain { hops, .. } => {
                if hops.iter().any(|h| h.strategy.kind == "forking") {
                    return true;
                }
            }
            ProofItem::Case { body, .. } => {
                if proof_contains_forking(body) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// Verdict precedence: Burnt > Underbaked > BurntWeak > ParBaked > Proofed > Baked.
fn combine_verdict(a: OvenVerdict, b: OvenVerdict) -> OvenVerdict {
    fn rank(v: OvenVerdict) -> u8 {
        match v {
            OvenVerdict::Baked => 0,
            OvenVerdict::Proofed => 1,
            OvenVerdict::ParBaked => 2,
            OvenVerdict::BurntWeak => 3,
            OvenVerdict::Underbaked => 4,
            OvenVerdict::Burnt => 5,
            OvenVerdict::Raw => 6,
        }
    }
    if rank(b) > rank(a) {
        b
    } else {
        a
    }
}
