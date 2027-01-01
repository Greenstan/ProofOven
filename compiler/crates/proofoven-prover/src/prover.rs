use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::{
    parse_corruption_threshold, BurnCause, DiagnosticEnvelope, OvenVerdict, Severity, TypedIr,
};
use proofoven_rewrite::{EggBudget, EquivOutcome};
use proofoven_syntax::{
    parse_threat_models, BinOp, Expr, GamePatch, HopStrategy, IdealizedModel, LambdaBody, Level,
    Param, Pattern, ProofItem, ProtoStmt, Span, Spanned, Stmt, TheoremHeaders, TopDecl, TypeExpr,
    UnaryOp,
};

use crate::bound_algebra::{
    canonical_assump_name, format_expr_compact, parse_bound_ast_lower_with_consts,
    parse_bound_ast_with_consts, parse_bound_str, try_extract_hybrid_multiplier, AdvKey,
    BoundExpr, BoundMismatch, ExactRat, SymCoeff,
};
use crate::estimator::{
    check_estimator_family_mismatch, curve_order_bits, estimate_theorem_with_issues_forked,
    is_shor_broken_assumption, RefineProfile,
};
use crate::game_lower::{
    check_adjacent_games_equiv_with_file_context, check_reduction_hop_with_file_context,
    collect_file_lower_context, collect_impure_fns, collect_resolved_games, expr_eq_ignore_span,
    extract_assumption_games, resolve_local_game, FileLowerContext, GameEquivResult,
    ReductionCheckResult, ResolvedGame,
};
use crate::infoflow::{check_infoflow, is_secret_name};
use crate::types::{
    ComplexityEstimate, HopStatus, HopVerification, ProverConfig, ProverReport,
    ReductionEndpointTraceIR, SchemeNotionClaimInfo, SecurityRegime, SimClaimInfo,
    TheoremProofReport,
};

/// Embedded real `.oven` stdlib source for `std.notions.IND_CPA` (Spec 15 §3.2–§3.3).
pub const STD_NOTION_IND_CPA_SRC: &str = include_str!("../stdlib/notions/ind_cpa.oven");

/// Embedded real `.oven` stdlib source for `std.assump.DDH` (Spec 15 §3.2–§3.3).
pub const STD_ASSUMP_DDH_SRC: &str = include_str!("../stdlib/assump/ddh.oven");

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
    /// Variables whose cardinality `|v|` is explicitly and unconditionally leaked at top level
    /// of an `OnHandler` in the named functionality (`func_name -> {var}`).
    leaked_card_vars_by_func: BTreeMap<String, BTreeSet<String>>,
}

impl SecretOwnershipContext {
    fn is_card_leaked_for(&self, func_name: Option<&str>, var: &str) -> bool {
        func_name
            .and_then(|f| self.leaked_card_vars_by_func.get(f))
            .is_some_and(|set| set.contains(var))
    }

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
                    name,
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
                    ctx.collect_functionality_inputs(name, body);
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

    /// Only allow direct unconditional `|v|` (unwrapping only `Tuple` and named `CallArg`).
    /// Never recurse into `Binary`, `Unary`, `Call`, `Prob`, `IfExpr`, `InlineSample`, `List`, or `Set`.
    fn collect_direct_leaked_card_vars_expr(expr: &Expr, out: &mut BTreeSet<String>) {
        match expr {
            Expr::Card(inner) => {
                if let Expr::Ident(v) = &inner.node {
                    out.insert(v.clone());
                }
            }
            Expr::Tuple(xs) => {
                for x in xs {
                    Self::collect_direct_leaked_card_vars_expr(&x.node, out);
                }
            }
            _ => {}
        }
    }

    /// Only inspect top-level unconditional `Stmt::Leak` statements; do not descend into
    /// `If` / `For` / `While` / `Loop` / `Match` branches.
    fn collect_unconditional_leaked_card_vars_stmts(
        stmts: &[Spanned<Stmt>],
        out: &mut BTreeSet<String>,
    ) {
        for st in stmts {
            if let Stmt::Leak(args) = &st.node {
                for a in args {
                    Self::collect_direct_leaked_card_vars_expr(&a.value.node, out);
                }
            }
        }
    }

    fn collect_functionality_inputs(&mut self, func_name: &str, body: &[Spanned<ProtoStmt>]) {
        for ps in body {
            match &ps.node {
                ProtoStmt::OnHandler {
                    trigger,
                    args,
                    guard,
                    body: handler_body,
                    ..
                } => {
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
                    let guard_is_false = guard
                        .as_ref()
                        .is_some_and(|g| matches!(g.node, Expr::Bool(false)));
                    if !guard_is_false {
                        let entry = self
                            .leaked_card_vars_by_func
                            .entry(func_name.to_string())
                            .or_default();
                        Self::collect_unconditional_leaked_card_vars_stmts(handler_body, entry);
                    }
                }
                ProtoStmt::ManualRound { body: sub, .. }
                | ProtoStmt::LoopRound { body: sub, .. }
                | ProtoStmt::Phase { body: sub, .. } => {
                    self.collect_functionality_inputs(func_name, sub);
                }
                ProtoStmt::Stmt(st) => {
                    let entry = self
                        .leaked_card_vars_by_func
                        .entry(func_name.to_string())
                        .or_default();
                    Self::collect_unconditional_leaked_card_vars_stmts(
                        std::slice::from_ref(&Spanned::new(st.clone(), ps.span)),
                        entry,
                    );
                }
                _ => {}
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

struct ReductionDecl<'a> {
    params: &'a [Param],
    assumption: Option<&'a Spanned<Expr>>,
    body: &'a [Spanned<Stmt>],
    methods: &'a [Spanned<TopDecl>],
}

struct ProofContext<'a> {
    ir: &'a TypedIr,
    cfg: &'a ProverConfig,
    lemma_bounds: BTreeMap<String, BoundExpr>,
    lemma_claims: BTreeMap<String, (String, String)>,
    lemma_assumptions: BTreeMap<String, Vec<String>>,
    lemma_keys: BTreeSet<String>,
    impure_fns: BTreeSet<String>,
    file_lower_ctx: FileLowerContext,
    known_decls: BTreeSet<String>,
    declared_callables: BTreeSet<String>,
    declared_assumptions: BTreeSet<String>,
    imported_assumptions: BTreeSet<String>,
    imported_notions: BTreeSet<String>,
    qualified_games: BTreeMap<String, ResolvedGame>,
    reductions: BTreeMap<String, ReductionDecl<'a>>,
    assumption_games: BTreeMap<String, (Vec<Spanned<Stmt>>, Vec<Spanned<Stmt>>)>,
    defined_protocols: BTreeSet<String>,
    defined_functionalities: BTreeSet<String>,
    defined_modules: BTreeSet<String>,
    defined_schemes: BTreeSet<String>,
    defined_functor_schemes: BTreeSet<String>,
    declared_scheme_params: BTreeSet<String>,
    defined_stubs: BTreeSet<String>,
    defined_simulators: BTreeSet<String>,
    protocol_threats: BTreeMap<String, String>,
    protocol_realizes: BTreeMap<String, Option<String>>,
    protocol_assumptions: BTreeMap<String, Vec<String>>,
    functionality_parties: BTreeMap<String, Vec<String>>,
    protocol_parties: BTreeMap<String, Vec<String>>,
    simulators: BTreeMap<String, (Span, &'a [Spanned<Stmt>])>,
    simulator_targets: BTreeMap<String, (String, String)>,
    refine_map: BTreeMap<String, RefineProfile>,
    all_decls: Vec<&'a Spanned<TopDecl>>,
    decl_scopes: Vec<String>,
    rewrite_rule_ids: BTreeSet<String>,
    secrets: SecretOwnershipContext,
    has_file_rom_or_fs: bool,
    has_file_zkp: bool,
}

pub fn prove_ir(ir: &TypedIr, cfg: &ProverConfig) -> ProverReport {
    let ctx = ProofContext::build(ir, cfg);
    let mut all_diags = Vec::new();
    let mut overall_verdict = OvenVerdict::Baked;
    let mut checked_simulators = BTreeSet::new();

    // PRF-15: Validate every `TopDecl::Reduction` has a `for <Assumption>` clause and non-empty body/methods.
    for decl in &ctx.all_decls {
        if let TopDecl::Reduction {
            name,
            assumption,
            body,
            methods,
            ..
        } = &decl.node
        {
            let empty_body = body.is_empty() && methods.is_empty();
            if assumption.is_none() || empty_body {
                let reason = if assumption.is_none() && empty_body {
                    "missing `for <Assumption>` target and empty reduction body"
                } else if assumption.is_none() {
                    "missing `for <Assumption>` target"
                } else {
                    "empty reduction body"
                };
                overall_verdict = combine_verdict(overall_verdict, OvenVerdict::Underbaked);
                all_diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_INVALID_REDUCTION",
                        OvenVerdict::Underbaked,
                        decl.span,
                        format!("reduction '{name}' is invalid: {reason}"),
                    )
                    .with_cause(BurnCause::CapabilityGap)
                    .with_repair(format!(
                        "Specify `reduction {name}(ch) for <Assumption>:` with a non-empty body."
                    )),
                );
            }
        }
    }

    // Spec 14 PRF-06: Validate protocol-level `assuming` clauses against declared/imported/std assumptions.
    for decl in &ctx.all_decls {
        if let TopDecl::Protocol {
            name, assuming, ..
        } = &decl.node
        {
            for a in assuming {
                let cname = canonical_assump_name(&format_expr_compact(&a.node));
                if !cname.is_empty() && !ctx.is_resolved_assumption(&cname) {
                    overall_verdict = combine_verdict(overall_verdict, OvenVerdict::Underbaked);
                    all_diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_UNKNOWN_ASSUMPTION",
                            OvenVerdict::Underbaked,
                            a.span,
                            format!(
                                "protocol '{name}' assumes unknown assumption '{cname}' (not declared in scope or registered in std.assump)"
                            ),
                        )
                        .with_cause(BurnCause::CapabilityGap)
                        .with_repair(format!(
                            "Declare `assumption {}:` in scope or use a standard assumption from `std.assump.*`.",
                            split_assump_base_and_params(&cname).0
                        )),
                    );
                }
            }
        }
    }

    // PRF-22: Two-pass verification — verify all `TopDecl::Lemma` declarations first so theorems
    // (in any source order) know whether every cited lemma was actually proved without gaps/admits.
    let mut ordered_reports: Vec<Option<TheoremProofReport>> = vec![None; ctx.all_decls.len()];
    let mut lemma_proved: BTreeMap<String, bool> = BTreeMap::new();
    let mut lemma_verdicts: BTreeMap<String, OvenVerdict> = BTreeMap::new();

    for (idx, decl) in ctx.all_decls.iter().enumerate() {
        if let TopDecl::Lemma {
            name,
            headers,
            proof,
            ..
        } = &decl.node
        {
            let cur_scope = ctx.decl_scopes[idx].as_str();
            let report = ctx.verify_decl(
                name,
                true,
                cur_scope,
                headers,
                proof,
                &[],
                decl.span,
                &lemma_proved,
                &lemma_verdicts,
                &mut checked_simulators,
            );
            let proved_ok = report.verdict == OvenVerdict::Baked && report.admit_count == 0;
            let lkey = scoped_key(cur_scope, name);
            lemma_proved.insert(lkey.clone(), proved_ok);
            lemma_verdicts.insert(lkey, report.verdict);
            overall_verdict = combine_verdict(overall_verdict, report.verdict);
            all_diags.extend(report.diagnostics.clone());
            ordered_reports[idx] = Some(report);
        }
    }

    for (idx, decl) in ctx.all_decls.iter().enumerate() {
        if let TopDecl::Theorem {
            name,
            headers,
            proof,
            refine,
            ..
        } = &decl.node
        {
            let cur_scope = ctx.decl_scopes[idx].as_str();
            let report = ctx.verify_decl(
                name,
                false,
                cur_scope,
                headers,
                proof,
                refine,
                decl.span,
                &lemma_proved,
                &lemma_verdicts,
                &mut checked_simulators,
            );
            overall_verdict = combine_verdict(overall_verdict, report.verdict);
            all_diags.extend(report.diagnostics.clone());
            ordered_reports[idx] = Some(report);
        }
    }

    let theorems: Vec<TheoremProofReport> = ordered_reports.into_iter().flatten().collect();

    // Also inspect any standalone `simulator` declarations not referenced by a `case corrupt(...)`.
    for (sim_name, (sim_span, sim_body)) in &ctx.simulators {
        if checked_simulators.contains(sim_name) {
            continue;
        }
        let corrupted = ctx.infer_corrupted_parties_from_sim_name(sim_name);
        let mut sim_diags = Vec::new();
        let mut sim_fail = false;
        let mut local_bound = BTreeSet::new();
        let target_func = ctx.simulator_targets.get(sim_name).map(|(_, f)| f.as_str());
        ctx.check_stmts_secret_escape(
            sim_body,
            &format!("simulator {sim_name}"),
            &corrupted,
            target_func,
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

    // Pillar 6.1c / L3 rejection-loop termination check (`MUT-REJECT-NONTERM`):
    // At L3 (or strict_l3), `while` / `loop` blocks MUST carry `@ expected_iters(...)`
    // or a `decreases` termination witness on their enclosing `fn`.
    if ir.level == Level::L3 || cfg.strict_l3 {
        ctx.check_l3_loop_termination(&mut overall_verdict, &mut all_diags);
    }

    ProverReport {
        verdict: overall_verdict,
        theorems,
        diagnostics: all_diags,
    }
}

pub fn estimate_ir(ir: &TypedIr, cfg: &ProverConfig) -> Vec<ComplexityEstimate> {
    // Use the exact same verification/estimation path as `oven bake` so the CLI
    // commands always agree on values and `conditional_on` dependencies.
    prove_ir(ir, cfg)
        .theorems
        .into_iter()
        .filter_map(|t| t.complexity)
        .collect()
}

impl<'a> ProofContext<'a> {
    fn build(ir: &'a TypedIr, cfg: &'a ProverConfig) -> Self {
        let mut all_decls = Vec::new();
        let mut decl_scopes = Vec::new();
        collect_decls_with_scope(&ir.ast.items, &[], &mut all_decls, &mut decl_scopes);

        let mut lemma_bounds = BTreeMap::new();
        let mut lemma_claims: BTreeMap<String, (String, String)> = BTreeMap::new();
        let mut lemma_assumptions: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut lemma_keys = BTreeSet::new();
        let impure_fns = collect_impure_fns(&all_decls);
        let file_lower_ctx = collect_file_lower_context(&all_decls);
        let mut known_decls = BTreeSet::new();
        let mut declared_callables = BTreeSet::new();
        let mut declared_assumptions = BTreeSet::new();
        let mut imported_assumptions = BTreeSet::new();
        let mut imported_notions = BTreeSet::new();
        let mut qualified_games: BTreeMap<String, ResolvedGame> = BTreeMap::new();
        collect_qualified_games(&ir.ast.items, &[], &mut qualified_games);
        let mut reductions = BTreeMap::new();
        let mut assumption_games = BTreeMap::new();
        let mut defined_protocols = BTreeSet::new();
        let mut defined_functionalities = BTreeSet::new();
        let mut defined_modules = BTreeSet::new();
        let mut defined_schemes = BTreeSet::new();
        let mut defined_functor_schemes = BTreeSet::new();
        let mut declared_scheme_params = BTreeSet::new();
        let mut defined_stubs = BTreeSet::new();
        let mut defined_simulators = BTreeSet::new();
        let mut protocol_threats = BTreeMap::new();
        let mut protocol_realizes: BTreeMap<String, Option<String>> = BTreeMap::new();
        let mut protocol_assumptions: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut functionality_parties: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut protocol_parties_raw: Vec<(String, Vec<String>, Option<String>)> = Vec::new();
        let mut simulators = BTreeMap::new();
        let mut simulator_targets: BTreeMap<String, (String, String)> = BTreeMap::new();
        let mut refine_map = BTreeMap::new();
        let mut has_file_rom_or_fs = false;
        let mut has_file_zkp = false;

        for (decl_idx, decl) in all_decls.iter().enumerate() {
            let decl_scope = decl_scopes[decl_idx].as_str();
            match &decl.node {
                TopDecl::Module { name, params, .. } => {
                    known_decls.insert(name.clone());
                    declared_callables.insert(name.clone());
                    for p in params {
                        declared_callables.insert(p.name.clone());
                    }
                    defined_modules.insert(name.clone());
                }
                TopDecl::Scheme { name, params, .. } => {
                    known_decls.insert(name.clone());
                    declared_callables.insert(name.clone());
                    for p in params {
                        declared_callables.insert(p.name.clone());
                        declared_scheme_params.insert(p.name.clone());
                    }
                    if !params.is_empty() && params.iter().any(is_scheme_kind_param) {
                        defined_functor_schemes.insert(name.clone());
                    }
                    defined_schemes.insert(name.clone());
                }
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
                        if let Some(alias) = &imp.alias {
                            declared_callables.insert(alias.clone());
                        }
                        if let Some(last) = imp.path.last() {
                            if last != "*" {
                                declared_callables.insert(last.clone());
                            }
                        }
                        for g in &imp.group {
                            if g != "*" {
                                declared_callables.insert(g.clone());
                            }
                        }
                        let is_assump_import = imp.path.len() >= 2
                            && imp.path[0].eq_ignore_ascii_case("std")
                            && imp.path[1].eq_ignore_ascii_case("assump");
                        if is_assump_import {
                            if let Some(alias) = &imp.alias {
                                imported_assumptions.insert(alias.to_ascii_lowercase());
                            }
                            if imp.path.len() >= 3 {
                                if let Some(last) = imp.path.last() {
                                    if last != "*" {
                                        imported_assumptions.insert(last.to_ascii_lowercase());
                                    }
                                }
                            }
                            for g in &imp.group {
                                if g != "*" {
                                    imported_assumptions.insert(g.to_ascii_lowercase());
                                }
                            }
                        }
                        let is_notion_import = imp.path.len() >= 2
                            && imp.path[0].eq_ignore_ascii_case("std")
                            && imp.path[1].eq_ignore_ascii_case("notions");
                        if is_notion_import {
                            if let Some(alias) = &imp.alias {
                                imported_notions.insert(alias.to_ascii_lowercase());
                            }
                            if imp.path.len() >= 3 {
                                if let Some(last) = imp.path.last() {
                                    if last != "*" {
                                        imported_notions.insert(last.to_ascii_lowercase());
                                    }
                                }
                            }
                            for g in &imp.group {
                                if g != "*" {
                                    imported_notions.insert(g.to_ascii_lowercase());
                                }
                            }
                        }
                    }
                }
                TopDecl::Fn { name, .. }
                | TopDecl::Const { name, .. }
                | TopDecl::TypeAlias { name, .. }
                | TopDecl::Struct { name, .. }
                | TopDecl::Algebra { name, .. }
                | TopDecl::SBox { name, .. }
                | TopDecl::SecParam { name, .. }
                | TopDecl::ZkTx { name, .. }
                | TopDecl::Scenario { name, .. }
                | TopDecl::Detector { name, .. }
                | TopDecl::AttackModel { name, .. } => {
                    declared_callables.insert(name.clone());
                }
                TopDecl::Enum { name, variants, .. } => {
                    declared_callables.insert(name.clone());
                    for (vname, _) in variants {
                        declared_callables.insert(vname.clone());
                    }
                }
                TopDecl::Lemma { name, headers, .. } => {
                    known_decls.insert(name.clone());
                    let lkey = scoped_key(decl_scope, name);
                    lemma_keys.insert(lkey.clone());
                    let (lem_decls, _) = scoped_decls_for_theorem(&ir.ast.items, decl.span);
                    let lem_consts = collect_consts_from_decls(&lem_decls);
                    if let Some(b) = &headers.bound {
                        lemma_bounds.insert(
                            lkey.clone(),
                            parse_bound_ast_with_consts(&b.node, &lem_consts),
                        );
                    } else {
                        lemma_bounds.insert(lkey.clone(), BoundExpr::zero());
                    }
                    if let Some(claim) = &headers.claim {
                        if let Some((lhs_g, rhs_g)) = extract_claim_game_endpoints(&claim.node) {
                            lemma_claims.insert(lkey.clone(), (lhs_g, rhs_g));
                        }
                    }
                    let mut lem_assumps = Vec::new();
                    for a in &headers.assuming {
                        let mut branches = Vec::new();
                        flatten_assumption_disjunction(&a.node, &mut branches);
                        for branch in branches {
                            lem_assumps.push(canonical_assump_name(&format_expr_compact(branch)));
                        }
                    }
                    for a in &headers.requires {
                        let mut branches = Vec::new();
                        flatten_assumption_disjunction(&a.node, &mut branches);
                        for branch in branches {
                            if proofoven_ir::assumptions::is_precondition_expr(branch) {
                                continue;
                            }
                            lem_assumps.push(canonical_assump_name(&format_expr_compact(branch)));
                        }
                    }
                    lemma_assumptions.insert(lkey, lem_assumps);
                }
                TopDecl::Theorem { name, .. } => {
                    known_decls.insert(name.clone());
                }
                TopDecl::Game { name, .. } => {
                    known_decls.insert(name.clone());
                }
                TopDecl::Reduction {
                    name,
                    params,
                    assumption,
                    body,
                    methods,
                    ..
                } => {
                    known_decls.insert(name.clone());
                    reductions.insert(
                        name.clone(),
                        ReductionDecl {
                            params: params.as_slice(),
                            assumption: assumption.as_ref(),
                            body: body.as_slice(),
                            methods: methods.as_slice(),
                        },
                    );
                }
                TopDecl::Simulator {
                    name,
                    for_proto,
                    realizing,
                    body,
                    ..
                } => {
                    known_decls.insert(name.clone());
                    defined_simulators.insert(name.clone());
                    simulators.insert(name.clone(), (decl.span, body.as_slice()));
                    simulator_targets.insert(
                        name.clone(),
                        (
                            endpoint_model_name(&for_proto.node),
                            endpoint_model_name(&realizing.node),
                        ),
                    );
                }
                TopDecl::Oracle { name, .. } => {
                    known_decls.insert(name.clone());
                    has_file_rom_or_fs = true;
                }
                TopDecl::Stub { name, as_ideal, .. } => {
                    known_decls.insert(name.clone());
                    defined_stubs.insert(name.clone());
                    if let Some(ideal) = as_ideal {
                        if ideal.node.is_rom_or_fs() {
                            has_file_rom_or_fs = true;
                        }
                    }
                }
                TopDecl::Protocol {
                    name,
                    parties,
                    realizes,
                    oracles,
                    requires,
                    assuming,
                    threat,
                    ..
                } => {
                    known_decls.insert(name.clone());
                    defined_protocols.insert(name.clone());
                    if let Some(t) = threat {
                        protocol_threats.insert(name.clone(), t.clone());
                    }
                    let mut p_assumps = Vec::new();
                    for a in assuming {
                        let mut branches = Vec::new();
                        flatten_assumption_disjunction(&a.node, &mut branches);
                        for branch in branches {
                            p_assumps.push(canonical_assump_name(&format_expr_compact(branch)));
                        }
                    }
                    for a in requires {
                        let mut branches = Vec::new();
                        flatten_assumption_disjunction(&a.node, &mut branches);
                        for branch in branches {
                            if proofoven_ir::assumptions::is_precondition_expr(branch) {
                                continue;
                            }
                            p_assumps.push(canonical_assump_name(&format_expr_compact(branch)));
                        }
                    }
                    protocol_assumptions.insert(name.clone(), p_assumps);
                    let realizes_name = realizes.as_ref().map(|r| endpoint_model_name(&r.node));
                    protocol_realizes.insert(name.clone(), realizes_name.clone());
                    protocol_parties_raw.push((name.clone(), parties.clone(), realizes_name));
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
                TopDecl::Assumption { name, games, .. } => {
                    known_decls.insert(name.clone());
                    declared_callables.insert(name.clone());
                    let base = name
                        .split('(')
                        .next()
                        .unwrap_or(name)
                        .trim()
                        .to_ascii_lowercase();
                    declared_assumptions.insert(base.clone());
                    if let Some(pair) = extract_assumption_games(games) {
                        assumption_games.insert(base, pair);
                    }
                }
                TopDecl::Functionality { name, parties, .. } => {
                    known_decls.insert(name.clone());
                    defined_functionalities.insert(name.clone());
                    functionality_parties.insert(name.clone(), parties.clone());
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

        // Resolve protocol parties (explicit `parties:` or inherited from `realizes F`).
        let mut protocol_parties = BTreeMap::new();
        for (pname, explicit_parties, realizes_func) in protocol_parties_raw {
            let effective = if !explicit_parties.is_empty() {
                explicit_parties
            } else if let Some(fname) = realizes_func {
                functionality_parties
                    .get(&fname)
                    .cloned()
                    .unwrap_or_default()
            } else {
                Vec::new()
            };
            protocol_parties.insert(pname, effective);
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
            lemma_claims,
            lemma_assumptions,
            lemma_keys,
            impure_fns,
            file_lower_ctx,
            known_decls,
            declared_callables,
            declared_assumptions,
            imported_assumptions,
            imported_notions,
            qualified_games,
            reductions,
            assumption_games,
            defined_protocols,
            defined_functionalities,
            defined_modules,
            defined_schemes,
            defined_functor_schemes,
            declared_scheme_params,
            defined_stubs,
            defined_simulators,
            protocol_threats,
            protocol_realizes,
            protocol_assumptions,
            functionality_parties,
            protocol_parties,
            simulators,
            simulator_targets,
            refine_map,
            all_decls,
            decl_scopes,
            rewrite_rule_ids,
            secrets,
            has_file_rom_or_fs,
            has_file_zkp,
        }
    }

    fn check_l3_loop_termination(
        &self,
        overall_verdict: &mut OvenVerdict,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        let src = &self.ir.ast.source;
        for decl in &self.all_decls {
            match &decl.node {
                TopDecl::Fn { name, body, .. } => {
                    let header_end = body
                        .first()
                        .map(|s| s.span.start)
                        .unwrap_or(decl.span.end)
                        .min(src.len());
                    let header_start = decl.span.start.min(header_end);
                    let header_slice = &src[header_start..header_end];
                    let has_decreases = header_slice.contains("decreases");
                    if !has_decreases {
                        self.scan_stmts_unbounded_loops(
                            body,
                            &format!("fn {name}"),
                            overall_verdict,
                            diags,
                        );
                    }
                }
                TopDecl::Game { name, body, .. } => {
                    self.scan_stmts_unbounded_loops(
                        body,
                        &format!("game {name}"),
                        overall_verdict,
                        diags,
                    );
                }
                TopDecl::Simulator { name, body, .. } => {
                    self.scan_stmts_unbounded_loops(
                        body,
                        &format!("simulator {name}"),
                        overall_verdict,
                        diags,
                    );
                }
                TopDecl::Protocol { name, body, .. } => {
                    self.scan_proto_unbounded_loops(
                        body,
                        &format!("protocol {name}"),
                        overall_verdict,
                        diags,
                    );
                }
                _ => {}
            }
        }
    }

    fn scan_proto_unbounded_loops(
        &self,
        stmts: &[Spanned<ProtoStmt>],
        owner: &str,
        overall_verdict: &mut OvenVerdict,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        for ps in stmts {
            match &ps.node {
                ProtoStmt::ManualRound { body, .. }
                | ProtoStmt::LoopRound { body, .. }
                | ProtoStmt::Phase { body, .. } => {
                    self.scan_proto_unbounded_loops(body, owner, overall_verdict, diags);
                }
                ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                    self.scan_stmts_unbounded_loops(body, owner, overall_verdict, diags);
                }
                ProtoStmt::Stmt(s) => {
                    self.scan_stmt_unbounded_loop(s, ps.span, owner, overall_verdict, diags);
                }
                _ => {}
            }
        }
    }

    fn scan_stmts_unbounded_loops(
        &self,
        stmts: &[Spanned<Stmt>],
        owner: &str,
        overall_verdict: &mut OvenVerdict,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        for s in stmts {
            self.scan_stmt_unbounded_loop(&s.node, s.span, owner, overall_verdict, diags);
        }
    }

    fn scan_stmt_unbounded_loop(
        &self,
        stmt: &Stmt,
        span: Span,
        owner: &str,
        overall_verdict: &mut OvenVerdict,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        match stmt {
            Stmt::While {
                expected_iters,
                body,
                ..
            } => {
                if expected_iters.is_none() {
                    *overall_verdict = combine_verdict(*overall_verdict, OvenVerdict::Burnt);
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_REJECT_NONTERM",
                            OvenVerdict::Burnt,
                            span,
                            format!(
                                "unbounded rejection/while loop in '{owner}' lacks termination proof (`@ expected_iters(...)` or `decreases`) at L3"
                            ),
                        )
                        .with_cause(BurnCause::CapabilityGap)
                        .with_repair("Annotate the rejection loop with `(@ expected_iters(k))` or add a `decreases` measure on the enclosing function."),
                    );
                }
                self.scan_stmts_unbounded_loops(body, owner, overall_verdict, diags);
            }
            Stmt::Loop { body } => {
                *overall_verdict = combine_verdict(*overall_verdict, OvenVerdict::Burnt);
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_REJECT_NONTERM",
                        OvenVerdict::Burnt,
                        span,
                        format!(
                            "unbounded `loop` in '{owner}' lacks termination proof (`@ expected_iters(...)` or `decreases`) at L3"
                        ),
                    )
                    .with_cause(BurnCause::CapabilityGap)
                    .with_repair("Replace `loop:` with a bounded `for` loop or a `while ... (@ expected_iters(k)):` rejection loop."),
                );
                self.scan_stmts_unbounded_loops(body, owner, overall_verdict, diags);
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                self.scan_stmts_unbounded_loops(then_branch, owner, overall_verdict, diags);
                if let Some(eb) = else_branch {
                    self.scan_stmts_unbounded_loops(eb, owner, overall_verdict, diags);
                }
            }
            Stmt::For { body, .. } => {
                self.scan_stmts_unbounded_loops(body, owner, overall_verdict, diags);
            }
            Stmt::Match { arms, .. } => {
                for (_, ab) in arms {
                    self.scan_stmts_unbounded_loops(ab, owner, overall_verdict, diags);
                }
            }
            _ => {}
        }
    }

    fn collect_theorem_models(&self, headers: &TheoremHeaders) -> Vec<IdealizedModel> {
        let mut models = Vec::new();
        if let Some(t) = &headers.threat {
            models.extend(parse_threat_models(t));
        }
        if let Some(claim) = &headers.claim {
            let mut idents = BTreeSet::new();
            collect_expr_idents(&claim.node, &mut idents);
            for id in idents {
                if let Some(pt) = self.protocol_threats.get(&id) {
                    models.extend(parse_threat_models(pt));
                }
            }
        }
        models
    }

    fn has_agm_or_ggm_in_scope(&self, headers: &TheoremHeaders) -> bool {
        self.collect_theorem_models(headers)
            .iter()
            .any(|m| matches!(m, IdealizedModel::Agm(_) | IdealizedModel::Ggm(_)))
    }

    fn has_quantum_threat_in_scope(&self, headers: &TheoremHeaders) -> bool {
        if headers
            .threat
            .as_deref()
            .is_some_and(is_quantum_threat_text)
        {
            return true;
        }
        if let Some(claim) = &headers.claim {
            let mut idents = BTreeSet::new();
            collect_expr_idents(&claim.node, &mut idents);
            for id in idents {
                if let Some(pt) = self.protocol_threats.get(&id) {
                    if is_quantum_threat_text(pt) {
                        return true;
                    }
                }
            }
        }
        false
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

    fn resolve_lemma_key(&self, current_scope: &str, raw_name: &str) -> Option<String> {
        let clean = raw_name.trim();
        if clean.is_empty() {
            return None;
        }
        if let Some((mod_path, tail)) = clean.rsplit_once('.') {
            let exact = scoped_key(mod_path, tail);
            if self.lemma_keys.contains(&exact) {
                return Some(exact);
            }
            if !current_scope.is_empty() {
                let rel = scoped_key(&format!("{current_scope}.{mod_path}"), tail);
                if self.lemma_keys.contains(&rel) {
                    return Some(rel);
                }
            }
        }
        let mut parts: Vec<&str> = if current_scope.is_empty() {
            Vec::new()
        } else {
            current_scope.split('.').collect()
        };
        loop {
            let key = scoped_key(&parts.join("."), clean);
            if self.lemma_keys.contains(&key) {
                return Some(key);
            }
            if parts.is_empty() {
                break;
            }
            parts.pop();
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_decl(
        &self,
        name: &str,
        is_lemma: bool,
        current_scope: &str,
        headers: &TheoremHeaders,
        proof: &'a [Spanned<ProofItem>],
        inline_refine: &[Spanned<Stmt>],
        span: Span,
        lemma_proved: &BTreeMap<String, bool>,
        lemma_verdicts: &BTreeMap<String, OvenVerdict>,
        checked_simulators: &mut BTreeSet<String>,
    ) -> TheoremProofReport {
        let (scoped_decl_refs, _) = scoped_decls_for_theorem(&self.ir.ast.items, span);
        let scoped_consts = collect_consts_from_decls(&scoped_decl_refs);
        let mut diags = Vec::new();
        let mut hops = Vec::new();
        let mut hop_is_synthetic: Vec<bool> = Vec::new();
        let mut admit_count = 0usize;
        let mut has_failure = false;
        let mut has_underbaked = false;
        let mut has_weak_hop = false;
        let mut forked_assumptions: BTreeSet<String> = BTreeSet::new();

        // Validate structured `threat` clause on theorems/lemmas (Spec 15 F6 / PRO-01).
        if let Some(threat_str) = headers.threat.as_deref() {
            if let Err(err) = proofoven_ir::threat::parse_structured_threat(threat_str) {
                has_underbaked = true;
                let mut d = DiagnosticEnvelope::error(
                    "E_THREAT_INVALID",
                    OvenVerdict::Underbaked,
                    span,
                    format!(
                        "{} '{name}' has invalid threat specification '{threat_str}': {}",
                        if is_lemma { "lemma" } else { "theorem" },
                        err.message
                    ),
                )
                .with_cause(BurnCause::SyntaxOrTypeError);
                if let Some(sug) = err.suggestion {
                    d = d.with_repair(format!("Did you mean `{sug}`?"));
                }
                diags.push(d);
            }
        }

        // Collect declared assumptions (`assuming`) and required capabilities (`requires`) separately
        // as well as combined `assumption_cone`. Flatten `|` disjunctions so hybrid assumptions like
        // `X25519 | MLWE` validate each branch individually (`AUD-QUANT-01`).
        let mut assuming_only: Vec<String> = Vec::new();
        let mut assumption_cone: Vec<String> = Vec::new();
        let mut flattened_assuming_exprs: Vec<Spanned<Expr>> = Vec::new();
        for a in &headers.assuming {
            let mut branches = Vec::new();
            flatten_assumption_disjunction(&a.node, &mut branches);
            for branch in branches {
                flattened_assuming_exprs.push(Spanned {
                    node: branch.clone(),
                    span: a.span,
                });
                let cname = canonical_assump_name(&format_expr_compact(branch));
                assuming_only.push(cname.clone());
                assumption_cone.push(cname.clone());
                // Spec 14 PRF-06: Resolve assumption name ONLY against declared `assumption`s,
                // `import std.assump.*`, and standard cryptographic assumptions (NEVER `refine estimators:`).
                // Fail closed at both L2 and L3 (`OvenVerdict::Underbaked`).
                if !cname.is_empty() && !self.is_resolved_assumption(&cname) {
                    has_underbaked = true;
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_UNKNOWN_ASSUMPTION",
                            OvenVerdict::Underbaked,
                            a.span,
                            format!(
                                "{} '{name}' assumes unknown assumption '{cname}' (not declared in scope or registered in std.assump)",
                                if is_lemma { "lemma" } else { "theorem" }
                            ),
                        )
                        .with_cause(BurnCause::CapabilityGap)
                        .with_repair(format!(
                            "Declare `assumption {}:` in scope or import a standard assumption from `std.assump.*`.",
                            split_assump_base_and_params(&cname).0
                        )),
                    );
                }
            }
        }
        for r in &headers.requires {
            let mut branches = Vec::new();
            flatten_assumption_disjunction(&r.node, &mut branches);
            for branch in branches {
                if proofoven_ir::assumptions::is_precondition_expr(branch) {
                    continue;
                }
                let cname = canonical_assump_name(&format_expr_compact(branch));
                if cname.is_empty() {
                    continue;
                }
                assumption_cone.push(cname.clone());
                if !self.is_resolved_assumption(&cname) {
                    has_underbaked = true;
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_UNKNOWN_ASSUMPTION",
                            OvenVerdict::Underbaked,
                            r.span,
                            format!(
                                "{} '{name}' requires unknown capability or assumption '{cname}' (not declared in scope or registered in std.assump)",
                                if is_lemma { "lemma" } else { "theorem" }
                            ),
                        )
                        .with_cause(BurnCause::CapabilityGap)
                        .with_repair(format!(
                            "Declare `assumption {}:` in scope, use a standard assumption from `std.assump.*`, or use a declared capability `<Scheme>.<Capability>`.",
                            split_assump_base_and_params(&cname).0
                        )),
                    );
                }
            }
        }

        // Pillar 6.5 — Enforce quantum adequacy for `in AGM(G)` / `in GGM(G)`:
        // AGM/GGM relies on classical discrete-log group hardness broken by Shor's algorithm,
        // so combining AGM(G)/GGM(G) with `--quantum` or `QPT` without a PQ hybrid MUST fail
        // with `E_ADEQ_QUANTUM_BROKEN_ASSUMP`!
        let threat_models = self.collect_theorem_models(headers);
        let has_agm_or_ggm = threat_models
            .iter()
            .any(|m| matches!(m, IdealizedModel::Agm(_) | IdealizedModel::Ggm(_)));
        let refine_is_quantum = (!inline_refine.is_empty()
            && RefineProfile::from_refine_stmts(inline_refine, &self.ir.ast.source).quantum_target)
            || self
                .refine_map
                .get(name)
                .is_some_and(|p| p.quantum_target);
        let is_quantum_context = self.cfg.quantum
            || self.has_quantum_threat_in_scope(headers)
            || refine_is_quantum;
        if has_agm_or_ggm && is_quantum_context && !has_any_pq_hybrid_disjunction(headers) {
            has_failure = true;
            let model_label = threat_models
                .iter()
                .find_map(|m| match m {
                    IdealizedModel::Agm(g) => Some(format!("AGM({g})")),
                    IdealizedModel::Ggm(g) => Some(format!("GGM({g})")),
                    _ => None,
                })
                .unwrap_or_else(|| "AGM(G)".to_string());
            diags.push(
                DiagnosticEnvelope::error(
                    "E_ADEQ_QUANTUM_BROKEN_ASSUMP",
                    OvenVerdict::Burnt,
                    span,
                    format!(
                        "theorem '{name}' uses classical group model `{model_label}` under a quantum / QPT threat model (broken by Shor's algorithm; AGM/GGM provides no post-quantum protection)"
                    ),
                )
                .with_cause(BurnCause::AdequacyCollapse)
                .with_repair("Replace classical AGM/GGM group assumptions with a post-quantum lattice/hash scheme (e.g. ML-KEM / ML-DSA / FRI) or add an explicit PQ hybrid fallback."),
            );
        }

        // Pillar 6.5 — Validate `Expr::Indiff { construction, ideal, simulator }` claims:
        // verify simulator presence & isolation, reject un-chopped Merkle-Damgard length-extension,
        // and reject zero/negative indifferentiability bounds.
        if let Some(claim) = &headers.claim {
            if let Expr::Indiff {
                construction,
                ideal,
                simulator,
            } = &claim.node
            {
                let constr_txt = format_expr_compact(&construction.node);
                let ideal_txt = format_expr_compact(&ideal.node);
                if is_unchopped_merkle_damgard(&constr_txt) && is_ideal_ro_target(&ideal_txt) {
                    has_failure = true;
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_INDIFF_LENGTH_EXTENSION",
                            OvenVerdict::Burnt,
                            claim.span,
                            format!(
                                "plain un-chopped Merkle-Damgard construction '{constr_txt}' is NOT indifferentiable from '{ideal_txt}' due to length-extension attacks"
                            ),
                        )
                        .with_cause(BurnCause::BoundFalsified)
                        .with_repair("Use chop-Merkle-Damgard (`ChopMD`), prefix-free padding, wide-pipe, or a Sponge/Keccak construction."),
                    );
                }

                match simulator {
                    None => {
                        has_failure = true;
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_INDIFF_MISSING_SIMULATOR",
                                OvenVerdict::Burnt,
                                claim.span,
                                format!(
                                    "indifferentiability claim '{constr_txt} indiff {ideal_txt}' is missing an explicit simulator (`using Sim`)"
                                ),
                            )
                            .with_cause(BurnCause::CapabilityGap)
                            .with_repair("Attach an isolated simulator via `claim: Construction indiff IdealRO using Sim`."),
                        );
                    }
                    Some(sim_expr) => {
                        let empty_corr = BTreeSet::new();
                        let mut lb = BTreeSet::new();
                        self.check_expr_secret_escape(
                            &sim_expr.node,
                            sim_expr.span,
                            &format!("indiff claim {name}"),
                            &empty_corr,
                            None,
                            &mut lb,
                            &mut has_failure,
                            &mut diags,
                        );
                        let sim_txt = format_expr_compact(&sim_expr.node);
                        let sim_base = sim_txt.split('(').next().unwrap_or(&sim_txt).trim();
                        if let Some((_, sim_body)) = self.simulators.get(sim_base) {
                            checked_simulators.insert(sim_base.to_string());
                            let mut sim_lb = BTreeSet::new();
                            self.check_stmts_secret_escape(
                                sim_body,
                                &format!("indiff simulator {sim_base}"),
                                &empty_corr,
                                None,
                                &mut sim_lb,
                                &mut has_failure,
                                &mut diags,
                            );
                        }
                    }
                }

                if let Some(b) = &headers.bound {
                    let parsed_b = parse_bound_ast_with_consts(&b.node, &scoped_consts);
                    if parsed_b.is_zero() || parsed_b.has_negative_term() {
                        has_failure = true;
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_INDIFF_INVALID_LOSS",
                                OvenVerdict::Burnt,
                                b.span,
                                format!(
                                    "indifferentiability claim '{name}' cannot have zero or negative loss '{}'",
                                    parsed_b.format_canonical()
                                ),
                            )
                            .with_cause(BurnCause::BoundFalsified),
                        );
                    }
                }
            }
        }

        // Extract claim endpoint anchors (e.g. `Real_OTP`, `Ideal_Uniform`, `Feistel4`, `Forger_Schnorr`).
        let mut claim_anchors = BTreeSet::new();
        if let Some(claim) = &headers.claim {
            collect_claim_anchors(&claim.node, &mut claim_anchors);
        }

        // PRF-27: `Pr[...]` / `|...|` are specification/LaTeX notation only and must not
        // carry proof weight in numeric bound terms. The documented lemma form
        // `bound: Pr[event] <= RHS` keeps the LHS purely as notation; validate the RHS.
        if let Some(bound) = &headers.bound {
            let (weight_expr, weight_span) = match &bound.node {
                Expr::Binary {
                    op: BinOp::Le,
                    rhs,
                    ..
                } => (&rhs.node, rhs.span),
                other => (other, bound.span),
            };
            if let Some((what, sp)) = find_prob_card_weight(weight_expr, weight_span) {
                has_failure = true;
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Burnt,
                        sp,
                        format!(
                            "probability/cardinality expression `{what}` is specification/LaTeX notation only and cannot carry proof weight in `bound:`"
                        ),
                    )
                    .with_cause(BurnCause::BoundFalsified)
                    .with_repair(
                        "Replace the `Pr[...]`/`|...|` proof-weight term with an explicit numeric, asymptotic, or statistical bound expression.",
                    ),
                );
            }
        }

        // Spec 15 Slice 1: Recognize `claim: <Scheme> is <Notion>` (`BinOp::IsNotion`)
        // and verify linkage to a declared `TopDecl::Scheme` in scope.
        let is_l3 = self.ir.level == Level::L3 || self.cfg.strict_l3;
        let scheme_notion_ctx: Option<(String, String, bool)> = headers.claim.as_ref().and_then(|claim| {
            if let Expr::Binary {
                op: BinOp::IsNotion,
                lhs,
                rhs,
            } = &claim.node
            {
                let lhs_compact = format_expr_compact(&lhs.node);
                let scheme_name = lhs_compact
                    .split('(')
                    .next()
                    .unwrap_or(&lhs_compact)
                    .trim()
                    .to_string();
                let notion_name = format_expr_compact(&rhs.node).trim().to_string();
                let scheme_declared = self.defined_schemes.contains(&scheme_name);
                if !scheme_declared {
                    if is_l3 {
                        has_underbaked = true;
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_UNBOUND_GAME",
                                OvenVerdict::Underbaked,
                                lhs.span,
                                format!(
                                    "claim scheme '{scheme_name}' in '{name}' (`{scheme_name} is {notion_name}`) does not resolve to any declared `scheme` in scope"
                                ),
                            )
                            .with_cause(BurnCause::CapabilityGap)
                            .with_repair(format!(
                                "Declare `scheme {scheme_name} is <Kind>:` in scope before stating `claim: {scheme_name} is {notion_name}`."
                            )),
                        );
                    } else {
                        diags.push(
                            DiagnosticEnvelope::warning(
                                "W_PROVER_UNBOUND_GAME",
                                lhs.span,
                                format!(
                                    "claim scheme '{scheme_name}' in '{name}' (`{scheme_name} is {notion_name}`) is not bound to a declared `scheme` in scope"
                                ),
                            )
                            .with_repair(format!(
                                "Declare `scheme {scheme_name} is <Kind>:` so notion security can be linked mechanically."
                            )),
                        );
                    }
                }
                Some((scheme_name, notion_name, scheme_declared))
            } else {
                None
            }
        });
        let scheme_notion_ctx_ref: Option<(&str, &str, bool)> = scheme_notion_ctx
            .as_ref()
            .map(|(s, n, ok)| (s.as_str(), n.as_str(), *ok));
        let mut scheme_notion_claim: Option<SchemeNotionClaimInfo> = None;
        let claimed_expr = headers
            .bound
            .as_ref()
            .map(|b| parse_bound_ast_lower_with_consts(&b.node, &scoped_consts));
        let claimed_bound_str = claimed_expr
            .as_ref()
            .map(BoundExpr::format_canonical)
            .unwrap_or_else(|| "0".to_string());
        let proof_has_reduce = proof_has_reduce_hop(proof);
        let sim_claim_candidate = self.analyze_sim_claim_candidate(headers, proof);
        let is_declared_sim_candidate = sim_claim_candidate.is_some();
        let mut saw_bad_event_hop = false;

        // Spec 15 F4: Linkage label for theorems over free-standing games only.
        // (`claim: S is N` linked to a declared scheme does NOT emit W_PROVER_UNLINKED_GAMES.)
        let mut linkage_note: Option<String> = None;
        if !is_lemma {
            if let Some(claim) = &headers.claim {
                if let Expr::Binary {
                    op: BinOp::Indist | BinOp::IndistComp | BinOp::IndistStat | BinOp::IndistPerf,
                    lhs,
                    rhs,
                } = &claim.node
                {
                    let mut ep_idents = BTreeSet::new();
                    collect_expr_idents(&lhs.node, &mut ep_idents);
                    collect_expr_idents(&rhs.node, &mut ep_idents);
                    let linked_to_artifact = ep_idents.iter().any(|id| {
                        self.defined_schemes.contains(id)
                            || self.defined_protocols.contains(id)
                            || self.defined_functionalities.contains(id)
                    });
                    if !linked_to_artifact {
                        let lhs_s = format_expr_compact(&lhs.node);
                        let rhs_s = format_expr_compact(&rhs.node);
                        let note = format!(
                            "about free-standing games ({lhs_s}, {rhs_s}) only; not linked to any scheme or protocol"
                        );
                        linkage_note = Some(note.clone());
                        diags.push(
                            DiagnosticEnvelope::warning(
                                "W_PROVER_UNLINKED_GAMES",
                                claim.span,
                                format!("theorem '{name}' is {note}"),
                            )
                            .with_repair("Link the theorem to a declared scheme or protocol (`claim: P realizes F` or `claim: S is <Notion>`)."),
                        );
                    }
                }
            }
        }

        let mut case_bounds: Vec<BoundExpr> = Vec::new();
        let mut case_bound_map: BTreeMap<String, BoundExpr> = BTreeMap::new();
        let mut pending_check_bounds: Vec<(Span, &'a Spanned<Expr>, &'a Spanned<Expr>)> = Vec::new();
        let mut covered_corrupt_parties: BTreeSet<String> = BTreeSet::new();
        let mut has_corrupt_case_branch = false;
        let mut top_bound = BoundExpr::zero();
        let mut saw_case = false;
        let mut all_case_labels: Vec<String> = Vec::new();
        let mut defined_games: BTreeSet<String> = BTreeSet::new();
        for d in &scoped_decl_refs {
            if let TopDecl::Game { name: gname, .. } = &d.node {
                defined_games.insert(gname.clone());
            }
        }
        for qname in self.qualified_games.keys() {
            defined_games.insert(qname.clone());
        }
        let mut local_games: BTreeMap<String, ResolvedGame> =
            collect_resolved_games(&scoped_decl_refs);
        for (qname, g) in &self.qualified_games {
            local_games
                .entry(qname.clone())
                .or_insert_with(|| g.clone());
        }
        let mut top_local_bound: BTreeSet<String> = BTreeSet::new();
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
                    all_case_labels.push(case_label.clone());
                    let is_corrupt_case = kind.eq_ignore_ascii_case("corrupt")
                        || kind.eq_ignore_ascii_case("malicious")
                        || kind.eq_ignore_ascii_case("sim");
                    let corrupted_parties: BTreeSet<String> = if is_corrupt_case {
                        has_corrupt_case_branch = true;
                        for p in parties {
                            covered_corrupt_parties.insert(p.trim().to_string());
                        }
                        parties.iter().cloned().collect()
                    } else {
                        BTreeSet::new()
                    };

                    if let Some(sim_expr) = using {
                        let sim_txt = format_expr_compact(&sim_expr.node);
                        let claim_target_func = headers.claim.as_ref().and_then(|c| match &c.node {
                            Expr::Realizes { func, .. } => Some(endpoint_model_name(&func.node)),
                            _ => None,
                        });
                        // Check inline simulator expression for direct secret escapes.
                        let mut local_bound = BTreeSet::new();
                        self.check_expr_secret_escape(
                            &sim_expr.node,
                            sim_expr.span,
                            &case_label,
                            &corrupted_parties,
                            claim_target_func.as_deref(),
                            &mut local_bound,
                            &mut has_failure,
                            &mut diags,
                        );
                        // `using Sim` must refer to a declared simulator (PRF-08).
                        let sim_base = sim_txt.split('(').next().unwrap_or(&sim_txt).trim();
                        if let Some((_, sim_body)) = self.simulators.get(sim_base) {
                            checked_simulators.insert(sim_base.to_string());
                            let mut sim_bound = BTreeSet::new();
                            self.check_stmts_secret_escape(
                                sim_body,
                                &format!("{case_label} / simulator {sim_base}"),
                                &corrupted_parties,
                                claim_target_func.as_deref(),
                                &mut sim_bound,
                                &mut has_failure,
                                &mut diags,
                            );
                            // DS:EXT-GW5-139: Validate `simulator Sim for Proto realizing Func`
                            // matches `claim: P realizes F`.
                            if let Some(claim) = &headers.claim {
                                if let Expr::Realizes { proto, func } = &claim.node {
                                    let claim_p = endpoint_model_name(&proto.node);
                                    let claim_f = endpoint_model_name(&func.node);
                                    if let Some((sim_p, sim_f)) = self.simulator_targets.get(sim_base)
                                    {
                                        if sim_p != &claim_p || sim_f != &claim_f {
                                            has_failure = true;
                                            diags.push(
                                                DiagnosticEnvelope::error(
                                                    "E_PROVER_ENDPOINT_MISMATCH",
                                                    OvenVerdict::Burnt,
                                                    sim_expr.span,
                                                    format!(
                                                        "simulator '{sim_base}' is declared `for {sim_p} realizing {sim_f}`, which does not match theorem claim '{claim_p} realizes {claim_f}'"
                                                    ),
                                                )
                                                .with_cause(BurnCause::BoundFalsified)
                                                .with_repair(format!(
                                                    "Declare `simulator {sim_base} for {claim_p} realizing {claim_f}:` or use a simulator targeting '{claim_p} realizes {claim_f}'."
                                                )),
                                            );
                                        }
                                    }
                                }
                            }
                        } else {
                            has_underbaked = true;
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_NAME_UNDEFINED",
                                    OvenVerdict::Underbaked,
                                    sim_expr.span,
                                    format!(
                                        "case '{case_label}' uses undeclared simulator '{sim_base}'"
                                    ),
                                )
                                .with_cause(BurnCause::CapabilityGap)
                                .with_repair(format!(
                                    "Declare `simulator {sim_base} for ... realizing ...:` in scope, or use a declared simulator."
                                )),
                            );
                        }
                    }

                    let mut case_sum = BoundExpr::zero();
                    let mut case_local_bound = top_local_bound.clone();
                    let case_in_declared_sim = is_declared_sim_candidate
                        && (kind.eq_ignore_ascii_case("honest")
                            || (is_corrupt_case
                                && using.as_ref().is_some_and(|u| {
                                    let st = format_expr_compact(&u.node);
                                    let sb = st.split('(').next().unwrap_or(&st).trim();
                                    self.defined_simulators.contains(sb)
                                })));
                    self.eval_proof_items(
                        &case_label,
                        is_corrupt_case,
                        case_in_declared_sim,
                        &corrupted_parties,
                        current_scope,
                        &scoped_consts,
                        headers,
                        body,
                        &assuming_only,
                        &assumption_cone,
                        &claim_anchors,
                        scheme_notion_ctx_ref,
                        &claimed_bound_str,
                        proof_has_reduce,
                        &mut saw_bad_event_hop,
                        &mut scheme_notion_claim,
                        &mut defined_games,
                        &mut local_games,
                        &mut case_local_bound,
                        &mut case_sum,
                        &mut hops,
                        &mut hop_is_synthetic,
                        &mut pending_check_bounds,
                        &mut covered_corrupt_parties,
                        &mut has_corrupt_case_branch,
                        &mut admit_count,
                        &mut has_failure,
                        &mut has_underbaked,
                        &mut has_weak_hop,
                        &mut forked_assumptions,
                        lemma_proved,
                        lemma_verdicts,
                        checked_simulators,
                        &mut diags,
                    );
                    let case_key = normalize_case_key(kind.as_str(), parties);
                    // R3-PRV-08: Reject duplicate case branches instead of silently overwriting `case_bound_map`.
                    if case_bound_map.contains_key(&case_key) {
                        has_failure = true;
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_DUPLICATE_CASE",
                                OvenVerdict::Burnt,
                                item.span,
                                format!(
                                    "duplicate case branch '{case_label}' in theorem/lemma '{name}'"
                                ),
                            )
                            .with_cause(BurnCause::BoundFalsified)
                            .with_repair("Merge duplicate case branches into a single case block."),
                        );
                        let merged = BoundExpr::max_all(&[
                            case_bound_map.get(&case_key).cloned().unwrap_or_default(),
                            case_sum.clone(),
                        ]);
                        case_bound_map.insert(case_key, merged);
                    } else {
                        case_bound_map.insert(case_key, case_sum.clone());
                    }
                    case_bounds.push(case_sum);
                }
                _ => {
                    self.eval_proof_items(
                        "main",
                        false,
                        false,
                        &empty_corrupted,
                        current_scope,
                        &scoped_consts,
                        headers,
                        std::slice::from_ref(item),
                        &assuming_only,
                        &assumption_cone,
                        &claim_anchors,
                        scheme_notion_ctx_ref,
                        &claimed_bound_str,
                        proof_has_reduce,
                        &mut saw_bad_event_hop,
                        &mut scheme_notion_claim,
                        &mut defined_games,
                        &mut local_games,
                        &mut top_local_bound,
                        &mut top_bound,
                        &mut hops,
                        &mut hop_is_synthetic,
                        &mut pending_check_bounds,
                        &mut covered_corrupt_parties,
                        &mut has_corrupt_case_branch,
                        &mut admit_count,
                        &mut has_failure,
                        &mut has_underbaked,
                        &mut has_weak_hop,
                        &mut forked_assumptions,
                        lemma_proved,
                        lemma_verdicts,
                        checked_simulators,
                        &mut diags,
                    );
                }
            }
        }

        if saw_bad_event_hop {
            if let Some(ref mut info) = scheme_notion_claim {
                info.has_bad_event_hop = true;
            }
        }

        // R3-PRV-08: Top-level hops execute sequentially BEFORE any `case` split,
        // so the total advantage bound is `top_bound + max(case_bounds)`, NEVER `max(top_bound, case_bounds)`!
        let summed_bound = if saw_case {
            top_bound.add(&BoundExpr::max_all(&case_bounds))
        } else {
            top_bound
        };

        // R3-PRV-02 + DS:EXT-GW5-229: Bind hop chains to `claim: LHS <op> RHS` and enforce
        // adjacent continuity without exempting literal user games named `"Start"` or `"Goal"`.
        if let Some(claim) = &headers.claim {
            if let Some((claim_lhs, claim_rhs)) = extract_claim_game_endpoints(&claim.node) {
                let mut by_case: BTreeMap<String, Vec<(usize, &HopVerification)>> =
                    BTreeMap::new();
                for (i, h) in hops.iter().enumerate() {
                    by_case.entry(h.case_name.clone()).or_default().push((i, h));
                }
                let check_chain_continuity =
                    |chain: &[(usize, &HopVerification)],
                     diags: &mut Vec<DiagnosticEnvelope>,
                     has_failure: &mut bool| {
                        for w in chain.windows(2) {
                            let (prev_idx, prev) = w[0];
                            let (next_idx, next) = w[1];
                            if hop_is_synthetic.get(prev_idx).copied().unwrap_or(false)
                                || hop_is_synthetic.get(next_idx).copied().unwrap_or(false)
                            {
                                continue;
                            }
                            if prev.to_game != next.from_game {
                                *has_failure = true;
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_PROVER_HOP_DISCONTINUITY",
                                        OvenVerdict::Burnt,
                                        claim.span,
                                        format!(
                                            "disconnected hop chain in '{name}' ({}): '{}' ends at '{}' but next hop starts at '{}'",
                                            prev.case_name, prev.from_game, prev.to_game, next.from_game
                                        ),
                                    )
                                    .with_cause(BurnCause::BoundFalsified)
                                    .with_repair(format!(
                                        "Ensure adjacent hops connect (`{} ~> {}`).",
                                        prev.to_game, next.from_game
                                    )),
                                );
                            }
                        }
                    };

                if !saw_case {
                    let main_hops: Vec<(usize, &HopVerification)> =
                        by_case.get("main").cloned().unwrap_or_default();
                    let explicit_hops: Vec<(usize, &HopVerification)> = main_hops
                        .iter()
                        .copied()
                        .filter(|(i, _)| !hop_is_synthetic.get(*i).copied().unwrap_or(false))
                        .collect();
                    if !explicit_hops.is_empty() {
                        check_chain_continuity(&explicit_hops, &mut diags, &mut has_failure);
                        let first_from = &explicit_hops[0].1.from_game;
                        let last_to = &explicit_hops[explicit_hops.len() - 1].1.to_game;
                        let endpoints_ok =
                            (*first_from == claim_lhs && *last_to == claim_rhs)
                                || (*first_from == claim_rhs && *last_to == claim_lhs);
                        if !endpoints_ok {
                            has_failure = true;
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_PROVER_ENDPOINT_MISMATCH",
                                    OvenVerdict::Burnt,
                                    claim.span,
                                    format!(
                                        "hop chain in '{name}' connects '{first_from} ~> ... ~> {last_to}', which does not match claimed endpoints '{claim_lhs}' and '{claim_rhs}'"
                                    ),
                                )
                                .with_cause(BurnCause::BoundFalsified)
                                .with_repair(format!(
                                    "Start the hop chain at '{claim_lhs}' and end at '{claim_rhs}'."
                                )),
                            );
                        }
                    }
                } else {
                    let main_hops: Vec<(usize, &HopVerification)> = by_case
                        .get("main")
                        .cloned()
                        .unwrap_or_default()
                        .into_iter()
                        .filter(|(i, _)| !hop_is_synthetic.get(*i).copied().unwrap_or(false))
                        .collect();
                    if !main_hops.is_empty() {
                        check_chain_continuity(&main_hops, &mut diags, &mut has_failure);
                        if main_hops[0].1.from_game != claim_lhs {
                            has_failure = true;
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_PROVER_ENDPOINT_MISMATCH",
                                    OvenVerdict::Burnt,
                                    claim.span,
                                    format!(
                                        "top-level hop chain in '{name}' starts at '{}', expected claim LHS '{claim_lhs}'",
                                        main_hops[0].1.from_game
                                    ),
                                )
                                .with_cause(BurnCause::BoundFalsified),
                            );
                        }
                    }
                    let expected_case_start = main_hops
                        .last()
                        .map(|(_, h)| h.to_game.as_str())
                        .unwrap_or(claim_lhs.as_str());
                    let mut any_case_continues_from_main = false;
                    let mut reported_empty_case_mismatch = false;
                    let mut checked_case_labels: BTreeSet<String> = BTreeSet::new();
                    for cname in &all_case_labels {
                        if !checked_case_labels.insert(cname.clone()) {
                            continue;
                        }
                        let chain_opt = by_case.get(cname);
                        let explicit: Vec<(usize, &HopVerification)> = chain_opt
                            .map(|chain| {
                                chain
                                    .iter()
                                    .copied()
                                    .filter(|(i, _)| {
                                        !hop_is_synthetic.get(*i).copied().unwrap_or(false)
                                    })
                                    .collect()
                            })
                            .unwrap_or_default();
                        if !explicit.is_empty() {
                            check_chain_continuity(&explicit, &mut diags, &mut has_failure);
                            let cf = &explicit[0].1.from_game;
                            let ct = &explicit[explicit.len() - 1].1.to_game;
                            if cf.as_str() == expected_case_start {
                                any_case_continues_from_main = true;
                            }
                            if cf.as_str() != expected_case_start && cf.as_str() != claim_lhs.as_str() {
                                has_failure = true;
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_PROVER_HOP_DISCONTINUITY",
                                        OvenVerdict::Burnt,
                                        claim.span,
                                        format!(
                                            "case '{cname}' in '{name}' starts at '{cf}', expected '{expected_case_start}'"
                                        ),
                                    )
                                    .with_cause(BurnCause::BoundFalsified),
                                );
                            }
                            if ct.as_str() != claim_rhs.as_str() {
                                has_failure = true;
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_PROVER_ENDPOINT_MISMATCH",
                                        OvenVerdict::Burnt,
                                        claim.span,
                                        format!(
                                            "case '{cname}' in '{name}' ends at '{ct}', expected claim RHS '{claim_rhs}'"
                                        ),
                                    )
                                    .with_cause(BurnCause::BoundFalsified),
                                );
                            }
                        } else if chain_opt.is_none_or(|c| c.is_empty())
                            && expected_case_start != claim_rhs.as_str()
                        {
                            // RT3-7-1: An empty `case` block cannot bypass endpoint checking!
                            // Without case hops, this branch stops at `expected_case_start`.
                            has_failure = true;
                            reported_empty_case_mismatch = true;
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_PROVER_ENDPOINT_MISMATCH",
                                    OvenVerdict::Burnt,
                                    claim.span,
                                    format!(
                                        "case '{cname}' in '{name}' ends at '{expected_case_start}' with no hops reaching claim RHS '{claim_rhs}'"
                                    ),
                                )
                                .with_cause(BurnCause::BoundFalsified)
                                .with_repair(format!(
                                    "Add hops in case '{cname}' connecting '{expected_case_start}' to '{claim_rhs}'."
                                )),
                            );
                        }
                    }
                    // RT3-7-1: If top-level `main_hops` is non-empty and NO case continues from
                    // `main_hops.last().to_game`, then `main_hops` itself MUST reach `claim_rhs`!
                    if !main_hops.is_empty()
                        && !any_case_continues_from_main
                        && !reported_empty_case_mismatch
                        && expected_case_start != claim_rhs.as_str()
                    {
                        has_failure = true;
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_ENDPOINT_MISMATCH",
                                OvenVerdict::Burnt,
                                claim.span,
                                format!(
                                    "top-level hop chain in '{name}' ends at '{expected_case_start}', expected claim RHS '{claim_rhs}'"
                                ),
                            )
                            .with_cause(BurnCause::BoundFalsified)
                            .with_repair(format!(
                                "End the top-level hop chain at '{claim_rhs}' or continue from '{expected_case_start}' in each case branch."
                            )),
                        );
                    }
                }
            }
        }

        // Spec 14 PRF-01: Reject unproved theorems/lemmas with empty proof and non-identical endpoints.
        if hops.is_empty() && !claim_is_syntactically_reflexive(headers.claim.as_ref()) {
            if is_l3 {
                has_underbaked = true;
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_EMPTY_PROOF",
                        OvenVerdict::Underbaked,
                        span,
                        format!(
                            "{} '{}' has an empty proof block with non-identical claim endpoints",
                            if is_lemma { "lemma" } else { "theorem" },
                            name
                        ),
                    )
                    .with_cause(BurnCause::CapabilityGap)
                    .with_repair("Provide a complete proof hop chain connecting the claim endpoints, or bake at L2 while drafting."),
                );
            } else {
                // At L2 and below, mark PAR-BAKED (never BAKED for an empty proof).
                admit_count += 1;
            }
        }

        // Spec 15 F5: Corruption-case coverage derived from `threat` for `P realizes F`.
        if let Some(claim) = &headers.claim {
            if let Expr::Realizes { proto, func } = &claim.node {
                let proto_name = endpoint_model_name(&proto.node);
                let func_name = endpoint_model_name(&func.node);

                // DS:EXT-GW5-139: Reject protocol declaring `realizes OtherF` when claiming `P realizes F`.
                if let Some(Some(declared_func)) = self.protocol_realizes.get(&proto_name) {
                    if declared_func != &func_name {
                        has_failure = true;
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_ENDPOINT_MISMATCH",
                                OvenVerdict::Burnt,
                                claim.span,
                                format!(
                                    "protocol '{proto_name}' declares `realizes {declared_func}`, which does not match theorem claim '{proto_name} realizes {func_name}'"
                                ),
                            )
                            .with_cause(BurnCause::BoundFalsified)
                            .with_repair(format!(
                                "Update `protocol {proto_name} realizes {func_name}:` or fix the theorem claim to '{proto_name} realizes {declared_func}'."
                            )),
                        );
                    }
                }

                let parties = self
                    .protocol_parties
                    .get(&proto_name)
                    .filter(|ps| !ps.is_empty())
                    .or_else(|| {
                        self.functionality_parties
                            .get(&func_name)
                            .filter(|ps| !ps.is_empty())
                    });
                let threat_str = headers
                    .threat
                    .as_deref()
                    .or_else(|| self.protocol_threats.get(&proto_name).map(String::as_str));

                if let (Some(party_list), Some(t_str)) = (parties, threat_str) {
                    let requires_corrupt_coverage = match parse_corruption_threshold(t_str) {
                        Some((t, _n)) => t >= 1,
                        None => {
                            let low = t_str.to_ascii_lowercase();
                            low.contains("malicious")
                                || low.contains("semi-honest")
                                || low.contains("semihonest")
                                || low.contains("covert")
                                || low.contains("byzantine")
                                || low.contains("active")
                                || low.contains("adaptive")
                                || low.contains("mobile")
                        }
                    };
                    // R3-PRV-08: Always enforce per-party corruption coverage when threat requires it —
                    // never bypass when `case corrupt(...)` is omitted or uses wildcard `all`/`*`!
                    if requires_corrupt_coverage {
                        let _ = has_corrupt_case_branch;
                        let missing: Vec<&str> = party_list
                            .iter()
                            .map(String::as_str)
                            .filter(|p| !covered_corrupt_parties.contains(*p))
                            .collect();
                        if !missing.is_empty() {
                            let msg = format!(
                                "simulation theorem '{name}' ({proto_name} realizes {func_name}) is missing required `case corrupt(...)` branch(es) for party/parties: {} under threat '{t_str}'",
                                missing.join(", ")
                            );
                            if is_l3 {
                                has_underbaked = true;
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_PROVER_MISSING_CORRUPT_CASE",
                                        OvenVerdict::Underbaked,
                                        claim.span,
                                        msg,
                                    )
                                    .with_cause(BurnCause::CapabilityGap)
                                    .with_repair(format!(
                                        "Add `case corrupt({}) using Sim_{}:` to cover all corruptible parties.",
                                        missing[0], missing[0]
                                    )),
                                );
                            } else {
                                admit_count += 1;
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_PROVER_MISSING_CORRUPT_CASE",
                                        OvenVerdict::ParBaked,
                                        claim.span,
                                        msg,
                                    )
                                    .with_cause(BurnCause::CapabilityGap)
                                    .with_repair(format!(
                                        "Add `case corrupt({}) using Sim_{}:` to cover all corruptible parties.",
                                        missing[0], missing[0]
                                    )),
                                );
                            }
                        }
                    }
                }
            }
        }

        // Spec 15 F3 / PRF-14 & Slice 3: `realizes` claims backed by declared `Protocol`,
        // `Functionality`, and isolated `Simulator` declarations with no F5/F6/secret-escape
        // errors hand off cleanly to Stage 4 `CoreV3Sim` via `sim_claim`. All other `realizes`
        // and `indiff` claims STILL fail closed as an explicit `admit`-equivalent gap!
        let qualify_sim_claim = is_declared_sim_candidate
            && !has_failure
            && !has_underbaked
            && admit_count == 0;
        // DS:EXT-GW5-154 & DS:EXT-GW5-194: Exhaustive claim-shape validation over all `Expr` / `BinOp` forms.
        if let Some(claim) = &headers.claim {
            self.validate_claim_shape_exhaustive(
                name,
                &claim.node,
                claim.span,
                qualify_sim_claim,
                scheme_notion_claim.as_ref(),
                &defined_games,
                &hops,
                &hop_is_synthetic,
                &assumption_cone,
                &claimed_expr,
                &summed_bound,
                &mut admit_count,
                &mut has_failure,
                &mut has_underbaked,
                &mut diags,
            );
        }

        // Step 2 — Typed indistinguishability operator semantic enforcement (`===`, `~=_s`, `~=_c`).
        if let Some(claim) = &headers.claim {
            if let Expr::Binary { op, .. } = &claim.node {
                let has_reduce = proof_has_reduce_hop(proof);
                match op {
                    BinOp::IndistPerf => {
                        let claimed_nonzero = claimed_expr.as_ref().is_some_and(|b| !b.is_zero());
                        let summed_nonzero = !summed_bound.is_zero();
                        let bad_perf_tactics =
                            collect_non_exact_perfect_tactics(proof, claim.span, is_l3);
                        let comp_assumps = self.collect_computational_assumptions_for_claim(
                            &assumption_cone,
                            &claim.node,
                        );
                        if claimed_nonzero
                            || summed_nonzero
                            || has_reduce
                            || !bad_perf_tactics.is_empty()
                            || !comp_assumps.is_empty()
                        {
                            has_failure = true;
                            if !comp_assumps.is_empty() {
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_PROVER_STAT_COMPUTATIONAL_ASSUMP",
                                        OvenVerdict::Burnt,
                                        claim.span,
                                        format!(
                                            "perfect indistinguishability claim (`===`) in '{name}' forbids computational assumption(s): {}",
                                            comp_assumps.join(", ")
                                        ),
                                    )
                                    .with_cause(BurnCause::BoundFalsified)
                                    .with_repair("Remove computational assumptions for `===` (perfect indistinguishability must hold unconditionally against unbounded adversaries), or switch the claim operator to `~=_c`."),
                                );
                            }
                            if has_reduce {
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_PROVER_PERF_NONZERO_BOUND",
                                        OvenVerdict::Burnt,
                                        claim.span,
                                        format!(
                                            "perfect indistinguishability claim (`===`) in '{name}' forbids computational `by reduce` hops"
                                        ),
                                    )
                                    .with_cause(BurnCause::BoundFalsified)
                                    .with_repair("Use `bound: 0` with exact zero-loss rewrites (`by egg` / `by canonicalize`) for `===`, or switch the claim operator to `~=_s` / `~=_c`."),
                                );
                            }
                            if claimed_nonzero || summed_nonzero {
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_PROVER_PERF_NONZERO_BOUND",
                                        OvenVerdict::Burnt,
                                        claim.span,
                                        format!(
                                            "perfect indistinguishability claim (`===`) in '{name}' requires zero bound (got claimed '{claimed_bound_str}', summed '{}')",
                                            summed_bound.format_canonical()
                                        ),
                                    )
                                    .with_cause(BurnCause::BoundFalsified)
                                    .with_repair("Use `bound: 0` with exact zero-loss rewrites (`by egg` / `by canonicalize`) for `===`, or switch the claim operator to `~=_s` / `~=_c`."),
                                );
                            }
                            for (kind_name, tactic_span) in bad_perf_tactics {
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_PROVER_PERF_NONZERO_BOUND",
                                        OvenVerdict::Burnt,
                                        tactic_span,
                                        format!(
                                            "perfect indistinguishability claim (`===`) in '{name}' only accepts AST/rule-replay tactics (`egg` / `canonicalize`); found `{kind_name}`"
                                        ),
                                    )
                                    .with_cause(BurnCause::BoundFalsified)
                                    .with_repair(
                                        "Replace the statistical/computational tactic with `by egg` or `by canonicalize`, or switch the claim operator to `~=_s` / `~=_c`.",
                                    ),
                                );
                            }
                        }
                    }
                    BinOp::IndistStat => {
                        // Spec 14 PRF-03: Check BOTH `headers.assuming` AND `headers.requires`,
                        // plus `requires`/`assuming` of any protocol linked by the claim!
                        let comp_assumps = self.collect_computational_assumptions_for_claim(
                            &assumption_cone,
                            &claim.node,
                        );
                        let claimed_has_adv =
                            claimed_expr.as_ref().is_some_and(|b| !b.adv_terms.is_empty());
                        let summed_has_adv = !summed_bound.adv_terms.is_empty();
                        if !comp_assumps.is_empty()
                            || has_reduce
                            || claimed_has_adv
                            || summed_has_adv
                        {
                            has_failure = true;
                            let detail = if !comp_assumps.is_empty() {
                                format!(
                                    "statistical indistinguishability claim (`~=_s`) in '{name}' forbids computational assumption(s): {}",
                                    comp_assumps.join(", ")
                                )
                            } else if has_reduce {
                                format!(
                                    "statistical indistinguishability claim (`~=_s`) in '{name}' forbids computational `by reduce` hops"
                                )
                            } else {
                                format!(
                                    "statistical indistinguishability claim (`~=_s`) in '{name}' forbids computational `Adv(...)` bound '{claimed_bound_str}'"
                                )
                            };
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_PROVER_STAT_COMPUTATIONAL_ASSUMP",
                                    OvenVerdict::Burnt,
                                    claim.span,
                                    detail,
                                )
                                .with_cause(BurnCause::BoundFalsified)
                                .with_repair("Use `~=_c` for computational reductions, or remove computational assumptions/`reduce` hops and prove `~=_s` via `stat_tvd`/`renyi`/`bad_event`/`h_coeff`/`egg`/`canonicalize`/`indiff`."),
                            );
                        }
                    }
                    BinOp::IndistComp => {
                        if headers
                            .threat
                            .as_deref()
                            .is_some_and(|t| t.to_ascii_lowercase().contains("unbounded"))
                        {
                            diags.push(
                                DiagnosticEnvelope::warning(
                                    "W_PROVER_COMP_UNBOUNDED_THREAT",
                                    claim.span,
                                    format!(
                                        "computational indistinguishability claim (`~=_c`) in '{name}' is paired with an unbounded adversary threat model"
                                    ),
                                )
                                .with_repair("Use `~=_s` or `===` for an unbounded (information-theoretic) adversary, or restrict `threat:` to PPT/QPT."),
                            );
                        }
                    }
                    _ => {}
                }
            }
        }

        // Step 3 — Claim endpoint resolution for `L ~= R` / `~=_c` / `~=_s` / `===`.
        if let Some(claim) = &headers.claim {
            if let Expr::Binary {
                op: BinOp::Indist | BinOp::IndistComp | BinOp::IndistStat | BinOp::IndistPerf,
                lhs,
                rhs,
            } = &claim.node
            {
                for (side, ep) in [("left", lhs.as_ref()), ("right", rhs.as_ref())] {
                    if !self.is_defined_claim_endpoint(&ep.node, &defined_games) {
                        let ep_str = format_expr_compact(&ep.node);
                        if is_l3 {
                            has_underbaked = true;
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_PROVER_UNBOUND_GAME",
                                    OvenVerdict::Underbaked,
                                    ep.span,
                                    format!(
                                        "claim {side} endpoint '{ep_str}' in '{name}' does not resolve to any declared game, protocol, or simulator in scope"
                                    ),
                                )
                                .with_cause(BurnCause::CapabilityGap)
                                .with_repair(format!(
                                    "Declare `game {ep_str}:` (or a matching `protocol` / `simulator`) in scope."
                                )),
                            );
                        } else {
                            diags.push(
                                DiagnosticEnvelope::warning(
                                    "W_PROVER_UNBOUND_GAME",
                                    ep.span,
                                    format!(
                                        "claim {side} endpoint '{ep_str}' in '{name}' is not bound to a declared game, protocol, or simulator"
                                    ),
                                )
                                .with_repair(format!(
                                    "Declare `game {ep_str}:` so endpoint equivalence can be checked mechanically."
                                )),
                            );
                        }
                    }
                }
            }
        }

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

        // Spec 14 PRF-04 + W1-P2-21: Evaluate EVERY `check_bound lhs <= rhs` using exact
        // polarity-sound `BoundExpr` comparison (`LHS` upper-bound, `RHS` lower-bound),
        // including `max(...)`, `sqrt(...)`, `case corrupt(X)`, and `claimed_bound`!
        let claimed_lower_cb = claimed_expr
            .as_ref()
            .cloned()
            .unwrap_or_else(BoundExpr::zero);
        let claimed_upper_cb = headers
            .bound
            .as_ref()
            .map(|b| parse_bound_ast_with_consts(&b.node, &scoped_consts))
            .unwrap_or_else(BoundExpr::zero);
        for (cb_span, cb_lhs, cb_rhs) in pending_check_bounds {
            match eval_check_bound_relation(
                BinOp::Le,
                &cb_lhs.node,
                &cb_rhs.node,
                &case_bound_map,
                &claimed_upper_cb,
                &claimed_lower_cb,
                &summed_bound,
                &scoped_consts,
            ) {
                Ok((lb, rb, mms)) => {
                    if !mms.is_empty() {
                        bound_algebra_valid = false;
                        has_failure = true;
                        for mm in mms {
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_PROVER_CHECK_BOUND_FAILED",
                                    OvenVerdict::Burnt,
                                    cb_span,
                                    format!(
                                        "check_bound `{} <= {}` failed: {}",
                                        lb.format_canonical(),
                                        rb.format_canonical(),
                                        mm.message()
                                    ),
                                )
                                .with_cause(BurnCause::BoundFalsified)
                                .with_repair("Fix the proof hops or theorem `bound:` so the `check_bound` inequality holds."),
                            );
                        }
                    }
                }
                Err(err) => {
                    bound_algebra_valid = false;
                    has_failure = true;
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_CHECK_BOUND_FAILED",
                            OvenVerdict::Burnt,
                            cb_span,
                            format!("check_bound evaluation failed: {err}"),
                        )
                        .with_cause(BurnCause::BoundFalsified),
                    );
                }
            }
        }

        let effective_bound = claimed_expr
            .clone()
            .unwrap_or_else(|| summed_bound.clone());

        // Quantum adequacy enforcement for Shor-broken computational assumptions:
        // Under any quantum context (`--quantum`, `threat: ... QPT/quantum/QROM`, referenced
        // protocol `threat:`, or `refine { target: quantum ... }`), every Shor-broken assumption
        // in `headers.assuming` OR the theorem's bound MUST fail with `E_ADEQ_QUANTUM_BROKEN_ASSUMP`
        // unless structurally guarded by a `|` disjunction containing a PQ-safe, non-broken disjunct
        // (`AUD-QUANT-01`).
        if is_quantum_context {
            let mut reported_shor = BTreeSet::new();
            let candidate_assumps = assuming_only
                .iter()
                .cloned()
                .chain(effective_bound.adv_terms.keys().map(|k| k.name.clone()));
            for assump_name in candidate_assumps {
                let key = assump_name.to_ascii_lowercase();
                if reported_shor.contains(&key) {
                    continue;
                }
                if is_shor_broken_assumption(&assump_name)
                    && !is_assumption_pq_hybrid_guarded(&assump_name, headers)
                {
                    reported_shor.insert(key);
                    has_failure = true;
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ADEQ_QUANTUM_BROKEN_ASSUMP",
                            OvenVerdict::Burnt,
                            span,
                            format!(
                                "theorem '{name}' relies on classical assumption '{assump_name}' under a quantum / QPT threat model (broken in polynomial time by Shor's algorithm: 0.0 b quantum security)"
                            ),
                        )
                        .with_cause(BurnCause::AdequacyCollapse)
                        .with_repair(format!(
                            "Replace Shor-broken assumption '{assump_name}' with a post-quantum lattice/hash primitive (e.g. MLWE / LatticeTLP / ML-KEM / ML-DSA) or combine via an explicit disjunction `{assump_name} | MLWE`."
                        )),
                    );
                }
            }
        }

        let regime = if effective_bound.classify_regime() == SecurityRegime::Computational {
            SecurityRegime::Computational
        } else {
            summed_bound.classify_regime()
        };

        // Concrete complexity estimate (always for theorems; for lemmas only if explicitly refined).
        let has_refine = !inline_refine.is_empty() || self.refine_map.contains_key(name);
        let mut est_has_hard_issue = false;
        let complexity = if !is_lemma || has_refine {
            let mut profile = if !inline_refine.is_empty() {
                RefineProfile::from_refine_stmts(inline_refine, &self.ir.ast.source)
            } else {
                self.refine_map.get(name).cloned().unwrap_or_default()
            };
            let (scoped_decls, scoped_items) = scoped_decls_for_theorem(&self.ir.ast.items, span);
            let scope_mod = scoped_items
                .iter()
                .rev()
                .find_map(|item| match &item.node {
                    TopDecl::Module { name, .. } => Some(name.as_str()),
                    _ => None,
                })
                .unwrap_or("");
            let scoped_num_env =
                crate::assumption_resolve::build_scoped_numeric_env(&scoped_items, scope_mod);
            for (k, v) in scoped_num_env {
                profile.numeric_env.insert(k, v);
            }
            profile.merge_from_decl_defaults(&scoped_decls);
            self.register_resolved_notion_assumptions_in_profile(headers, &mut profile);
            if self.has_quantum_threat_in_scope(headers) {
                profile.quantum_target = true;
            }

            let mut resolve_headers = headers.clone();
            resolve_headers.assuming = flattened_assuming_exprs.clone();
            let resolution = crate::assumption_resolve::resolve_assumptions(
                &scoped_items,
                &resolve_headers,
                &profile,
            );
            let mut seen_issues: BTreeSet<(String, String, String)> = BTreeSet::new();
            for issue in &resolution.issues {
                let kind_key = match issue.kind {
                    crate::assumption_resolve::ResolutionIssueKind::UnresolvedArg => "unresolved",
                    crate::assumption_resolve::ResolutionIssueKind::UserDefinedPrimitive => {
                        "user_defined"
                    }
                };
                if !seen_issues.insert((
                    issue.assumption.clone(),
                    kind_key.to_string(),
                    issue.arg.clone(),
                )) {
                    continue;
                }
                let issue_span = headers
                    .assuming
                    .iter()
                    .find(|a| {
                        canonical_assump_name(&format_expr_compact(&a.node))
                            == issue.assumption
                    })
                    .map(|a| a.span)
                    .unwrap_or(span);
                match issue.kind {
                    crate::assumption_resolve::ResolutionIssueKind::UnresolvedArg => {
                        has_underbaked = true;
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_UNKNOWN_ASSUMPTION_ARG",
                                OvenVerdict::Underbaked,
                                issue_span,
                                format!(
                                    "{} '{name}' assumes '{}' whose argument '{}' does not resolve to a stdlib primitive, declared algebra/curve, or in-scope scheme/fn/stub/parameter",
                                    if is_lemma { "lemma" } else { "theorem" },
                                    issue.assumption,
                                    issue.arg
                                ),
                            )
                            .with_cause(BurnCause::CapabilityGap)
                            .with_repair(
                                "Name a catalogued stdlib primitive (e.g. `AES128`, `Curve.P256`) or declare the primitive/scheme the assumption is about.",
                            ),
                        );
                    }
                    crate::assumption_resolve::ResolutionIssueKind::UserDefinedPrimitive => {
                        let deps_note = if issue.deps.is_empty() {
                            String::new()
                        } else {
                            format!(" (transitively calls: {})", issue.deps.join(", "))
                        };
                        diags.push(
                            DiagnosticEnvelope::warning(
                                "W_ASSUMPTION_ON_USER_DEFINED_PRIMITIVE",
                                issue_span,
                                format!(
                                    "{} '{name}' assumes '{}' about user-defined primitive '{}'{}: its bit-security estimate is generic and conditional, not catalogued",
                                    if is_lemma { "lemma" } else { "theorem" },
                                    issue.assumption,
                                    issue.arg,
                                    deps_note
                                ),
                            )
                            .with_repair(
                                "Base the assumption on a catalogued stdlib primitive, or prove the user primitive secure by reduction.",
                            ),
                        );
                    }
                }
            }
            profile.resolved_assumptions = resolution.resolved;
            profile.scheme_key_bits = resolution.scheme_key_bits;
            profile.scheme_hash_out_bits = resolution.scheme_hash_out_bits;
            let claims_mac_or_int_ctxt = {
                let is_mac_notion = |s: &str| {
                    let base = s.split('(').next().unwrap_or(s).trim();
                    matches!(
                        proofoven_ir::assumptions::normalize_ident_key(base).as_str(),
                        "eufcma" | "sufcma" | "intctxt"
                    )
                };
                scheme_notion_ctx_ref.is_some_and(|(_, notion, _)| is_mac_notion(notion))
                    || assuming_only.iter().any(|a| is_mac_notion(a))
                    || effective_bound
                        .adv_terms
                        .keys()
                        .any(|k| is_mac_notion(&k.name))
            };
            if claims_mac_or_int_ctxt {
                profile.scheme_mac_tag_bits = resolution.scheme_mac_tag_bits;
            }

            // FAM-27 (DS:EXT-GW5-47): Bound algebra assumes all symbolic hybrid/query
            // multipliers satisfy `>= 1`. Reject `delta < 1` (or any referenced multiplier `< 1`)
            // so `0.5 * Adv` can never discharge `1 * Adv`.
            if let Some((bad_var, bad_val)) = crate::estimator::first_sub_unit_bound_multiplier(
                &summed_bound,
                &effective_bound,
                &profile,
            ) {
                bound_algebra_valid = false;
                has_underbaked = true;
                if !profile.invalid_profile_params.iter().any(|(k, _)| {
                    proofoven_ir::assumptions::normalize_ident_key(k)
                        == proofoven_ir::assumptions::normalize_ident_key(&bad_var)
                }) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_REFINE_PARAM_MISMATCH",
                            OvenVerdict::Underbaked,
                            span,
                            format!(
                                "theorem '{name}' sets symbolic multiplier '{bad_var} = {bad_val}' (< 1); bound algebra requires all hybrid/query multipliers >= 1"
                            ),
                        )
                        .with_cause(BurnCause::BoundFalsified)
                        .with_repair(format!(
                            "Set `{bad_var}` in `refine ... profile:` to a finite value >= 1."
                        )),
                    );
                }
            }

            // Step 1 — Warn on ambiguous bare integer `PrimeOrderGroup(N)` parameters.
            for (alg_name, num, alg_span) in &profile.algebra_ambiguous_bare_ints {
                diags.push(
                    DiagnosticEnvelope::warning(
                        "W_ALGEBRA_AMBIGUOUS_PARAM",
                        *alg_span,
                        format!(
                            "algebra '{alg_name}' uses ambiguous bare integer `PrimeOrderGroup({num:.0})`; specify `order_bits = {num:.0}` or `secparam = lambda`"
                        ),
                    )
                    .with_repair(format!(
                        "Replace `PrimeOrderGroup({num:.0})` with `PrimeOrderGroup(order_bits = {num:.0})` or `PrimeOrderGroup(secparam = lambda)`."
                    )),
                );
            }

            // Step 1 — Cross-check `PrimeOrderGroup(order_bits = N)` against `refine params: G = Curve.<X>`,
            // scoped strictly to algebras referenced by this theorem's assumptions/bound.
            if !profile.algebra_order_bits_by_name.is_empty() {
                let mut ref_args: Vec<String> = Vec::new();
                for assump in assuming_only
                    .iter()
                    .map(String::as_str)
                    .chain(effective_bound.adv_terms.keys().map(|k| k.name.as_str()))
                {
                    let (_, parsed_args) = crate::estimator::parse_assumption_parts(assump);
                    for a in parsed_args {
                        let v = a.split_once('=').map(|(_, val)| val.trim()).unwrap_or(a.trim());
                        if !v.is_empty() {
                            ref_args.push(v.to_string());
                        }
                    }
                }
                let mut checked_algs: BTreeSet<String> = BTreeSet::new();
                for arg in &ref_args {
                    let norm_arg = proofoven_ir::assumptions::normalize_ident_key(arg);
                    let suffix = arg.rsplit_once('.').map(|(_, s)| s);
                    let norm_suf = suffix.map(proofoven_ir::assumptions::normalize_ident_key);
                    let matched_alg = profile
                        .algebra_order_bits_by_name
                        .iter()
                        .find(|(k, _)| {
                            k.as_str() == arg.as_str()
                                || proofoven_ir::assumptions::normalize_ident_key(k) == norm_arg
                                || suffix.is_some_and(|s| k.as_str() == s)
                                || norm_suf.as_deref().is_some_and(|ns| {
                                    proofoven_ir::assumptions::normalize_ident_key(k) == ns
                                })
                        });
                    let Some((alg_name, &order_bits)) = matched_alg else {
                        continue;
                    };
                    if !checked_algs.insert(alg_name.clone()) {
                        continue;
                    }
                    let explicit_curve = profile
                        .explicit_algebraic_params
                        .get(&norm_arg)
                        .or_else(|| {
                            norm_suf
                                .as_deref()
                                .and_then(|ns| profile.explicit_algebraic_params.get(ns))
                        })
                        .or_else(|| profile.explicit_algebraic_params.get("g"))
                        .map(String::as_str);
                    let group_param = explicit_curve
                        .filter(|raw| curve_order_bits(raw).is_some())
                        .or_else(|| {
                            let other_alg_bound =
                                profile.explicit_algebraic_params.iter().any(|(k, v)| {
                                    k != &norm_arg
                                        && norm_suf.as_deref() != Some(k.as_str())
                                        && k.as_str() != "g"
                                        && curve_order_bits(v).is_some()
                                });
                            if other_alg_bound {
                                None
                            } else {
                                profile.group_param.as_deref()
                            }
                        });
                    if let Some(gp) = group_param
                        && let Some(curve_bits) = curve_order_bits(gp)
                        && (order_bits - curve_bits).abs() > 8.0
                    {
                        has_underbaked = true;
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_REFINE_PARAM_MISMATCH",
                                OvenVerdict::Underbaked,
                                span,
                                format!(
                                    "theorem '{name}' refines group '{alg_name}' to '{gp}' (~{curve_bits:.0}-bit order) which contradicts algebra `order_bits = {order_bits:.0}`"
                                ),
                            )
                            .with_cause(BurnCause::BoundFalsified)
                            .with_repair(format!(
                                "Align `PrimeOrderGroup(order_bits = {curve_bits:.0})` or `PrimeOrderGroup(secparam = lambda)` with `params: {alg_name} = {gp}`."
                            )),
                        );
                    }
                }
            }

            // Validate every `refine ... estimators:` entry:
            // 1) Reject unknown/undeclared assumption keys (`E_PROVER_UNKNOWN_ASSUMPTION`, Underbaked).
            // 2) Reject mismatched estimator families (`E_REFINE_PARAM_MISMATCH`, Underbaked),
            //    e.g. `DDH(G) = CoreSVP`, `RSA = CoreSVP`, or `MLWE = PollardRho`.
            for (est_key, est_spec) in &profile.estimators {
                let cname = canonical_assump_name(est_key);
                if !cname.is_empty() && !self.is_resolved_assumption(&cname) {
                    has_underbaked = true;
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_UNKNOWN_ASSUMPTION",
                            OvenVerdict::Underbaked,
                            span,
                            format!(
                                "refine estimators for {} '{name}' maps unknown assumption '{cname}' = '{est_spec}' (not declared in scope or registered in std.assump)",
                                if is_lemma { "lemma" } else { "theorem" }
                            ),
                        )
                        .with_cause(BurnCause::CapabilityGap)
                        .with_repair(format!(
                            "Declare `assumption {}:` in scope or use a standard assumption from `std.assump.*`.",
                            split_assump_base_and_params(&cname).0
                        )),
                    );
                } else if let Some(mismatch_msg) = check_estimator_family_mismatch(est_key, est_spec)
                {
                    has_underbaked = true;
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_REFINE_PARAM_MISMATCH",
                            OvenVerdict::Underbaked,
                            span,
                            format!(
                                "refine estimators for {} '{name}': {mismatch_msg}",
                                if is_lemma { "lemma" } else { "theorem" }
                            ),
                        )
                        .with_cause(BurnCause::BoundFalsified)
                        .with_repair(format!(
                            "Assign an estimator matching the cryptographic family of '{est_key}'."
                        )),
                    );
                }
            }

            profile.bound_missing = headers.bound.is_none() && summed_bound.is_zero();
            let had_underbaked_before_est = has_underbaked;
            let (mut est, est_issues) = estimate_theorem_with_issues_forked(
                name,
                &effective_bound,
                &profile,
                self.cfg,
                &forked_assumptions,
            );
            est_has_hard_issue = !est_issues.is_empty();
            let issue_span = headers
                .bound
                .as_ref()
                .map(|b| b.span)
                .unwrap_or(span);
            for issue in est_issues {
                if issue.verdict == OvenVerdict::Burnt {
                    has_failure = true;
                } else if issue.verdict == OvenVerdict::Underbaked {
                    has_underbaked = true;
                }
                diags.push(
                    DiagnosticEnvelope::error(
                        issue.code,
                        issue.verdict,
                        issue_span,
                        issue.message,
                    )
                    .with_cause(BurnCause::CapabilityGap)
                    .with_repair(issue.repair),
                );
            }
            for hop in &hops {
                let label = match hop.status {
                    HopStatus::Admitted => Some(format!(
                        "admitted hop {} ~> {}",
                        hop.from_game, hop.to_game
                    )),
                    HopStatus::Inconclusive => Some(format!(
                        "inconclusive hop {} ~> {}",
                        hop.from_game, hop.to_game
                    )),
                    _ => None,
                };
                if let Some(label) = label
                    && !est.conditional_on.iter().any(|x| x == &label)
                {
                    est.conditional_on.push(label);
                }
            }
            for d in &diags {
                if d.code == "W_PROVER_OPAQUE_REDUCTION" {
                    let label = format!("opaque hop: {}", d.message);
                    if !est.conditional_on.iter().any(|x| x == &label) {
                        est.conditional_on.push(label);
                    }
                }
            }
            if (has_failure || has_underbaked || admit_count > 0)
                && est.conditional_on.is_empty()
            {
                let msg = if !has_failure
                    && !had_underbaked_before_est
                    && admit_count == 0
                    && est_has_hard_issue
                {
                    "invalid or mismatched profile/parameter configuration"
                } else {
                    "unverified proof step(s): admitted or unchecked tactics"
                };
                est.conditional_on.push(msg.to_string());
            }
            Some(est)
        } else {
            None
        };

        let mut has_weak = has_weak_hop;
        if let Some(est) = &complexity {
            let unmodeled_components: Vec<&str> = est
                .components
                .iter()
                .filter(|c| c.estimator == "UnknownTerm(unmodeled)")
                .map(|c| c.assumption.as_str())
                .collect();
            if !unmodeled_components.is_empty() {
                has_underbaked = true;
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_UNCHECKED_TACTIC",
                        OvenVerdict::Underbaked,
                        span,
                        format!(
                            "theorem '{name}' contains unmodeled bound term(s) ({}); cannot determine concrete bit-security",
                            unmodeled_components.join(", ")
                        ),
                    )
                    .with_cause(BurnCause::CapabilityGap)
                    .with_repair(
                        "Rewrite the bound using supported algebraic/polynomial forms (e.g. `q_V^2 / 2^128` or `Adv(ASSUMP)`).",
                    ),
                );
            }
            let has_hard_unestablished_component = est.components.iter().any(|c| {
                c.estimator == "AsymptoticNegligible"
                    || c.estimator.starts_with("Broken(")
                    || c.estimator.starts_with("Inapplicable(")
                    || c.estimator.starts_with("UnrecognizedGroup")
                    || c.estimator == "Unverified(invalid-lattice-params)"
                    || c.estimator == "Unestablished(missing-param)"
            });
            let all_unestablished = !est.components.is_empty()
                && !has_hard_unestablished_component
                && est
                    .components
                    .iter()
                    .all(|c| !c.conditional_on.is_empty());
            // G14 (RT-7-1): A concrete keyspace cap derived from a declared assumption's
            // Real/Ideal games (e.g. `k <-$ Bits(1)`) establishes a genuine attack bound
            // even when the assumption argument is a user-defined primitive.
            let has_concrete_game_key_cap = est.components.iter().any(|c| {
                c.estimator.contains("assumption game keyspace cap") && !c.meets_target
            });
            let only_unmodeled_below_target = !unmodeled_components.is_empty()
                && est.components.iter().all(|c| {
                    c.estimator == "UnknownTerm(unmodeled)" || c.meets_target
                });
            if est.regime != SecurityRegime::PerfectIT
                && !only_unmodeled_below_target
                && (!all_unestablished || has_concrete_game_key_cap)
                && !est.meets_target
                && est.overall_provable_bits + 1e-9 < est.target_bits
            {
                has_weak = true;
                let tightness_collapse = est.components.iter().any(|c| {
                    let direct = if est.quantum_mode {
                        c.direct_quantum_bits.unwrap_or(0.0)
                    } else {
                        c.direct_classical_bits
                    };
                    let prov = if est.quantum_mode {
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
            } else if est.regime != SecurityRegime::PerfectIT
                && !only_unmodeled_below_target
                && (!all_unestablished || has_concrete_game_key_cap)
                && !est.meets_target
                && !est_has_hard_issue
                && !has_underbaked
                && !has_failure
            {
                has_underbaked = true;
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_UNCHECKED_TACTIC",
                        OvenVerdict::Underbaked,
                        span,
                        format!(
                            "theorem '{name}' meets numeric bound ({:.1} b >= target {:.1} b) but contains an unverified/unmodeled assumption component (bottleneck: {})",
                            est.overall_provable_bits, est.target_bits, est.bottleneck
                        ),
                    )
                    .with_cause(BurnCause::CapabilityGap)
                    .with_repair("Replace or properly declare the unmodeled assumption component."),
                );
            }
        }

        // Opus:RT-1-9, DS:EXT-GW5-157, Kimi:RT-1-25, Kimi:RT-1-41:
        // Never allow any theorem with an `Inconclusive` hop to reach `Baked` / `Proofed`
        // unless we are at `Level::L3` AND backed by an active Stage-4 V3 claim.
        let has_inconclusive_hop = hops.iter().any(|h| h.status == HopStatus::Inconclusive);
        let stage4_v3_backed =
            self.ir.level == Level::L3 && (scheme_notion_claim.is_some() || qualify_sim_claim);
        if has_inconclusive_hop && !stage4_v3_backed {
            has_underbaked = true;
            let inc_labels: Vec<String> = hops
                .iter()
                .filter(|h| h.status == HopStatus::Inconclusive)
                .map(|h| format!("{} ~> {} ({})", h.from_game, h.to_game, h.strategy))
                .collect();
            if !diags
                .iter()
                .any(|d| d.code == "E_PROVER_UNCHECKED_TACTIC" && d.severity == Severity::Error)
            {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_UNCHECKED_TACTIC",
                        OvenVerdict::Underbaked,
                        span,
                        format!(
                            "theorem '{name}' has inconclusive/deferred hop(s) [{}] that are not discharged by Stage 4 V3 certification at level {:?}",
                            inc_labels.join(", "),
                            self.ir.level
                        ),
                    )
                    .with_cause(BurnCause::CapabilityGap)
                    .with_repair("Use level L3 with a valid Stage 4 V3 scheme-notion or simulator claim, or replace the deferred hop with a mechanically verified proof step."),
                );
            }
        }

        // Determine final verdict for this theorem/lemma:
        // Raw > Burnt > Underbaked > BurntWeak > ParBaked > Baked
        let has_raw = diags
            .iter()
            .any(|d| d.severity == Severity::Error && d.verdict_impact == OvenVerdict::Raw);
        let verdict = if has_raw {
            OvenVerdict::Raw
        } else if has_failure {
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

        let sim_claim = if qualify_sim_claim && !has_failure && !has_underbaked && admit_count == 0 {
            sim_claim_candidate
        } else {
            None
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
            linkage_note,
            scheme_notion_claim,
            sim_claim,
            diagnostics: diags,
        }
    }

    fn record_unchecked_rewrite_gap(
        &self,
        detail: &str,
        span: Span,
        admit_count: &mut usize,
        has_underbaked: &mut bool,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        // Opus:RT-4-3 & Opus:RT-3-4: Unchecked rewrites (budget exhaustion, parameterized games,
        // unknown widths, or saturated-without-counterexample e-graphs) are NOT explicit user
        // `admit`s; they fail closed as `Underbaked` (`rc=3`) at every level including L2.
        *admit_count += 1;
        *has_underbaked = true;
        let repair = "Annotate explicit sample widths/moduli (e.g. `k <-$ Bits(128)` or `Z_26`), split the hop into smaller steps, or replace the unchecked rewrite with verified `by egg` / `by reduce ... using <DeclaredReduction>` steps.";
        diags.push(
            DiagnosticEnvelope::error(
                "E_PROVER_UNCHECKED_TACTIC",
                OvenVerdict::Underbaked,
                span,
                format!("unchecked rewrite (fail-closed): {detail}"),
            )
            .with_cause(BurnCause::CapabilityGap)
            .with_repair(repair),
        );
    }

    fn record_unchecked_tactic_gap(
        &self,
        tactic_desc: &str,
        span: Span,
        admit_count: &mut usize,
        has_underbaked: &mut bool,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        *admit_count += 1;
        if self.ir.level == Level::L3 || self.cfg.strict_l3 {
            *has_underbaked = true;
            diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_UNCHECKED_TACTIC",
                    OvenVerdict::Underbaked,
                    span,
                    format!(
                        "unchecked tactic/claim '{tactic_desc}' is not mechanically verified against Core game IR at L3 (fail-closed as admit-equivalent gap until Core soundness porting lands)"
                    ),
                )
                .with_cause(BurnCause::CapabilityGap)
                .with_repair("Replace with mechanically verified `by egg` (no unverified hints) or `by reduce <Assump> using <DeclaredReduction>`, or bake at L2 (PAR-BAKED) until Core soundness porting lands."),
            );
        } else {
            diags.push(
                DiagnosticEnvelope::warning(
                    "W_PROVER_UNCHECKED_TACTIC",
                    span,
                    format!(
                        "unchecked tactic/claim '{tactic_desc}' is not mechanically verified against Core game IR (L2 PAR-BAKED gap until Core soundness porting lands)"
                    ),
                )
                .with_repair("Keep at L2 as an explicit gap or replace with a mechanically checked `by egg` / `by reduce ... using <DeclaredReduction>` step."),
            );
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_cited_lemma_proved(
        &self,
        current_scope: &str,
        lem_name: &str,
        span: Span,
        lemma_proved: &BTreeMap<String, bool>,
        lemma_verdicts: &BTreeMap<String, OvenVerdict>,
        status: &mut HopStatus,
        admit_count: &mut usize,
        has_underbaked: &mut bool,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        let Some(lkey) = self.resolve_lemma_key(current_scope, lem_name) else {
            return;
        };
        if lemma_proved.get(&lkey).copied().unwrap_or(false) {
            return;
        }
        let lv = lemma_verdicts
            .get(&lkey)
            .copied()
            .unwrap_or(OvenVerdict::Underbaked);
        if *status == HopStatus::Verified {
            *status = HopStatus::Admitted;
        }
        *admit_count += 1;
        if self.ir.level == Level::L3 || self.cfg.strict_l3 {
            *has_underbaked = true;
            diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_UNPROVED_LEMMA",
                    OvenVerdict::Underbaked,
                    span,
                    format!(
                        "hop references unproved lemma '{lem_name}' (lemma verdict: {lv:?})"
                    ),
                )
                .with_cause(BurnCause::CapabilityGap)
                .with_repair(format!("Complete the proof of `lemma {lem_name}` before citing it at L3.")),
            );
        } else {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_UNPROVED_LEMMA",
                    OvenVerdict::ParBaked,
                    span,
                    format!(
                        "hop references unproved lemma '{lem_name}' (lemma verdict: {lv:?})"
                    ),
                )
                .with_cause(BurnCause::CapabilityGap)
                .with_repair(format!("Complete the proof of `lemma {lem_name}`.")),
            );
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_proof_items(
        &self,
        case_name: &str,
        is_corrupt_case: bool,
        in_declared_sim_case: bool,
        corrupted_parties: &BTreeSet<String>,
        current_scope: &str,
        scoped_consts: &BTreeMap<String, Expr>,
        headers: &TheoremHeaders,
        items: &'a [Spanned<ProofItem>],
        assuming_only: &[String],
        assumption_cone: &[String],
        claim_anchors: &BTreeSet<String>,
        scheme_notion_ctx: Option<(&str, &str, bool)>,
        claimed_bound_str: &str,
        proof_has_reduce: bool,
        saw_bad_event_hop: &mut bool,
        scheme_notion_claim: &mut Option<SchemeNotionClaimInfo>,
        defined_games: &mut BTreeSet<String>,
        local_games: &mut BTreeMap<String, ResolvedGame>,
        local_bound: &mut BTreeSet<String>,
        accum_bound: &mut BoundExpr,
        hops: &mut Vec<HopVerification>,
        hop_is_synthetic: &mut Vec<bool>,
        pending_check_bounds: &mut Vec<(Span, &'a Spanned<Expr>, &'a Spanned<Expr>)>,
        covered_corrupt_parties: &mut BTreeSet<String>,
        has_corrupt_case_branch: &mut bool,
        admit_count: &mut usize,
        has_failure: &mut bool,
        has_underbaked: &mut bool,
        has_weak: &mut bool,
        forked_assumptions: &mut BTreeSet<String>,
        lemma_proved: &BTreeMap<String, bool>,
        lemma_verdicts: &BTreeMap<String, OvenVerdict>,
        checked_simulators: &mut BTreeSet<String>,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        let claim_target_func = headers.claim.as_ref().and_then(|c| match &c.node {
            Expr::Realizes { func, .. } => Some(endpoint_model_name(&func.node)),
            _ => None,
        });
        for item in items {
            match &item.node {
                ProofItem::Game {
                    name,
                    base,
                    patches,
                    body,
                } => {
                    // DS:EXT-GW5-155: Reject proof-local game shadowing an already-declared claim endpoint.
                    if local_games.contains_key(name) && claim_anchors.contains(name) {
                        *has_failure = true;
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_ENDPOINT_MISMATCH",
                                OvenVerdict::Burnt,
                                item.span,
                                format!(
                                    "proof-local game '{name}' shadows enclosing claim endpoint '{name}'"
                                ),
                            )
                            .with_cause(BurnCause::BoundFalsified)
                            .with_repair(format!(
                                "Rename the proof-local intermediate game (do not shadow claim endpoint '{name}')."
                            )),
                        );
                    } else {
                        defined_games.insert(name.clone());
                        // PRF-13: Apply `game H2 = H1 with:` patches for proof-local games too!
                        let resolved = resolve_local_game(base.as_ref(), patches, body, local_games);
                        local_games.insert(name.clone(), resolved);
                    }
                    if is_corrupt_case {
                        for patch in patches {
                            self.check_game_patch_secret_escape(
                                patch,
                                case_name,
                                corrupted_parties,
                                claim_target_func.as_deref(),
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
                            claim_target_func.as_deref(),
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
                        let loss_expr = step.loss.as_ref().or(step.strategy.loss.as_deref());
                        if let Some(loss_expr) = loss_expr
                            && let Some((what, sp)) =
                                find_prob_card_weight(&loss_expr.node, loss_expr.span)
                        {
                            *has_failure = true;
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_TYPE_MISMATCH",
                                    OvenVerdict::Burnt,
                                    sp,
                                    format!(
                                        "probability/cardinality expression `{what}` is specification/LaTeX notation only and cannot carry proof weight in `| loss:`"
                                    ),
                                )
                                .with_cause(BurnCause::BoundFalsified)
                                .with_repair(
                                    "Replace the `Pr[...]`/`|...|` proof-weight term with an explicit numeric, asymptotic, or statistical loss bound.",
                                ),
                            );
                        }
                        let explicit_loss =
                            loss_expr.map(|l| parse_bound_ast_with_consts(&l.node, scoped_consts));
                        let (hop, loss) = self.eval_strategy(
                            case_name,
                            is_corrupt_case,
                            in_declared_sim_case,
                            corrupted_parties,
                            current_scope,
                            scoped_consts,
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
                            scheme_notion_ctx,
                            claimed_bound_str,
                            proof_has_reduce,
                            saw_bad_event_hop,
                            scheme_notion_claim,
                            defined_games,
                            local_games,
                            admit_count,
                            has_failure,
                            has_underbaked,
                            has_weak,
                            forked_assumptions,
                            lemma_proved,
                            lemma_verdicts,
                            checked_simulators,
                            diags,
                        );
                        accum_bound.add_assign(&loss);
                        hops.push(hop);
                        hop_is_synthetic.push(false);
                        cur_game = next_game;
                    }
                }
                ProofItem::ByStrategy(strat) => {
                    if let Some(loss_expr) = strat.loss.as_deref()
                        && let Some((what, sp)) =
                            find_prob_card_weight(&loss_expr.node, loss_expr.span)
                    {
                        *has_failure = true;
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_TYPE_MISMATCH",
                                OvenVerdict::Burnt,
                                sp,
                                format!(
                                    "probability/cardinality expression `{what}` is specification/LaTeX notation only and cannot carry proof weight in `| loss:`"
                                ),
                            )
                            .with_cause(BurnCause::BoundFalsified)
                            .with_repair(
                                "Replace the `Pr[...]`/`|...|` proof-weight term with an explicit numeric, asymptotic, or statistical loss bound.",
                            ),
                        );
                    }
                    let explicit_loss = strat
                        .loss
                        .as_deref()
                        .map(|l| parse_bound_ast_with_consts(&l.node, scoped_consts));
                    let (hop, loss) = self.eval_strategy(
                        case_name,
                        is_corrupt_case,
                        in_declared_sim_case,
                        corrupted_parties,
                        current_scope,
                        scoped_consts,
                        headers,
                        "Start",
                        "Goal",
                        true,
                        strat,
                        explicit_loss,
                        item.span,
                        assuming_only,
                        assumption_cone,
                        claim_anchors,
                        scheme_notion_ctx,
                        claimed_bound_str,
                        proof_has_reduce,
                        saw_bad_event_hop,
                        scheme_notion_claim,
                        defined_games,
                        local_games,
                        admit_count,
                        has_failure,
                        has_underbaked,
                        has_weak,
                        forked_assumptions,
                        lemma_proved,
                        lemma_verdicts,
                        checked_simulators,
                        diags,
                    );
                    accum_bound.add_assign(&loss);
                    hops.push(hop);
                    hop_is_synthetic.push(true);
                }
                ProofItem::CheckBound { lhs, rhs } => {
                    // PRF-27: check_bound expressions are proof-weight positions.
                    for (side, e) in [("lhs", lhs), ("rhs", rhs)] {
                        if let Some((what, sp)) = find_prob_card_weight(&e.node, e.span) {
                            *has_failure = true;
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_TYPE_MISMATCH",
                                    OvenVerdict::Burnt,
                                    sp,
                                    format!(
                                        "probability/cardinality expression `{what}` is specification/LaTeX notation only and cannot carry proof weight in `check_bound` {side}"
                                    ),
                                )
                                .with_cause(BurnCause::BoundFalsified)
                                .with_repair(
                                    "Replace the `Pr[...]`/`|...|` proof-weight term with an explicit numeric, asymptotic, or statistical bound expression.",
                                ),
                            );
                        }
                    }
                    // Defer evaluation until all cases & summed/claimed bounds are computed (PRF-04).
                    pending_check_bounds.push((item.span, lhs, rhs));
                }
                ProofItem::Stmt(stmt) => {
                    // Spec 14 PRF-05: Validate proof statements for constant division/modulo by
                    // zero (`E_TYPE_MISMATCH`) and calls to undefined functions (`E_NAME_UNDEFINED`).
                    self.validate_proof_stmt(stmt, item.span, local_bound, diags);
                    if is_corrupt_case {
                        self.check_stmt_secret_escape(
                            stmt,
                            item.span,
                            case_name,
                            corrupted_parties,
                            claim_target_func.as_deref(),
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
                            claim_target_func.as_deref(),
                            local_bound,
                            has_failure,
                            diags,
                        );
                    }
                }
                ProofItem::Case {
                    kind,
                    parties,
                    using,
                    body,
                } => {
                    let nested_corrupt = kind.eq_ignore_ascii_case("corrupt")
                        || kind.eq_ignore_ascii_case("malicious")
                        || kind.eq_ignore_ascii_case("sim");
                    if nested_corrupt {
                        *has_corrupt_case_branch = true;
                        for p in parties {
                            covered_corrupt_parties.insert(p.trim().to_string());
                        }
                    }
                    if let Some(sim_expr) = using {
                        let sim_txt = format_expr_compact(&sim_expr.node);
                        let sim_base = sim_txt.split('(').next().unwrap_or(&sim_txt).trim();
                        if !self.defined_simulators.contains(sim_base) {
                            let nested_label = format!("{}({})", kind, parties.join(", "));
                            *has_underbaked = true;
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_NAME_UNDEFINED",
                                    OvenVerdict::Underbaked,
                                    sim_expr.span,
                                    format!(
                                        "case '{nested_label}' uses undeclared simulator '{sim_base}'"
                                    ),
                                )
                                .with_cause(BurnCause::CapabilityGap)
                                .with_repair(format!(
                                    "Declare `simulator {sim_base} for ... realizing ...:` in scope, or use a declared simulator."
                                )),
                            );
                        }
                    }
                    let nested_in_declared_sim = in_declared_sim_case
                        && (!nested_corrupt
                            || using.as_ref().is_some_and(|u| {
                                let st = format_expr_compact(&u.node);
                                let sb = st.split('(').next().unwrap_or(&st).trim();
                                self.defined_simulators.contains(sb)
                            }));
                    self.eval_proof_items(
                        case_name,
                        is_corrupt_case || nested_corrupt,
                        nested_in_declared_sim,
                        corrupted_parties,
                        current_scope,
                        scoped_consts,
                        headers,
                        body,
                        assuming_only,
                        assumption_cone,
                        claim_anchors,
                        scheme_notion_ctx,
                        claimed_bound_str,
                        proof_has_reduce,
                        saw_bad_event_hop,
                        scheme_notion_claim,
                        defined_games,
                        local_games,
                        local_bound,
                        accum_bound,
                        hops,
                        hop_is_synthetic,
                        pending_check_bounds,
                        covered_corrupt_parties,
                        has_corrupt_case_branch,
                        admit_count,
                        has_failure,
                        has_underbaked,
                        has_weak,
                        forked_assumptions,
                        lemma_proved,
                        lemma_verdicts,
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
        in_declared_sim_case: bool,
        corrupted_parties: &BTreeSet<String>,
        current_scope: &str,
        scoped_consts: &BTreeMap<String, Expr>,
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
        scheme_notion_ctx: Option<(&str, &str, bool)>,
        claimed_bound_str: &str,
        proof_has_reduce: bool,
        saw_bad_event_hop: &mut bool,
        scheme_notion_claim: &mut Option<SchemeNotionClaimInfo>,
        defined_games: &BTreeSet<String>,
        local_games: &BTreeMap<String, ResolvedGame>,
        admit_count: &mut usize,
        has_failure: &mut bool,
        has_underbaked: &mut bool,
        has_weak: &mut bool,
        forked_assumptions: &mut BTreeSet<String>,
        lemma_proved: &BTreeMap<String, bool>,
        lemma_verdicts: &BTreeMap<String, OvenVerdict>,
        checked_simulators: &mut BTreeSet<String>,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) -> (HopVerification, BoundExpr) {
        let kind = strategy.kind.as_str();
        // PRF-23: one canonical tactic name each; keep legacy aliases working with a deprecation warning.
        if kind == "rewrite" {
            diags.push(
                DiagnosticEnvelope::warning(
                    "W_DEPRECATED_ATTR",
                    span,
                    "proof tactic alias `rewrite` is deprecated; use canonical `egg`",
                )
                .with_repair("Replace `by rewrite` with `by egg`."),
            );
        }
        if matches!(kind, "agm_extract" | "ggm_extract") {
            let canonical = if kind == "agm_extract" { "agm" } else { "ggm" };
            diags.push(
                DiagnosticEnvelope::warning(
                    "W_DEPRECATED_ATTR",
                    span,
                    format!("proof tactic alias `{kind}` is deprecated; use canonical `{canonical}`"),
                )
                .with_repair(format!("Replace `by {kind}` with `by {canonical}`.")),
            );
        }
        if kind == "sim_synth" {
            diags.push(
                DiagnosticEnvelope::warning(
                    "W_DEPRECATED_ATTR",
                    span,
                    "proof tactic `sim_synth` is deprecated; use the `oven bake --synthesize-sim` CLI flag instead",
                )
                .with_repair("Remove `by sim_synth` and pass `--synthesize-sim` when invoking `oven bake`."),
            );
        }
        for arg in &strategy.args {
            let raw_arg = expr_string_or_compact(&arg.node);
            if matches!(raw_arg.as_str(), "auto" | "game_equiv" | "game_lower") {
                diags.push(
                    DiagnosticEnvelope::warning(
                        "W_DEPRECATED_ATTR",
                        arg.span,
                        format!(
                            "proof tactic argument alias `{raw_arg}` is deprecated; use canonical `canonicalize` instead"
                        ),
                    )
                    .with_repair("Use `by canonicalize` instead of passing the legacy alias argument."),
                );
            }
        }
        let mut status = HopStatus::Verified;
        let mut mechanically_verified = false;
        let mut proof_trace = None;
        let mut reduction_real_trace: Option<ReductionEndpointTraceIR> = None;
        let mut reduction_ideal_trace: Option<ReductionEndpointTraceIR> = None;
        let mut detail = String::new();
        let mut hop_loss = explicit_loss.clone().unwrap_or_else(BoundExpr::zero);

        // PRF-22: Check if any strategy argument or detail cites a declared `lemma` that was not proved.
        let mut cited_lemmas_checked: BTreeSet<String> = BTreeSet::new();
        for arg in &strategy.args {
            let txt = expr_string_or_compact(&arg.node);
            let base = txt.split('(').next().unwrap_or(&txt).trim().to_string();
            if let Some(lkey) = self.resolve_lemma_key(current_scope, &base)
                && cited_lemmas_checked.insert(lkey)
            {
                self.check_cited_lemma_proved(
                    current_scope,
                    &base,
                    arg.span,
                    lemma_proved,
                    lemma_verdicts,
                    &mut status,
                    admit_count,
                    has_underbaked,
                    diags,
                );
            }
        }
        let detail_base = canonical_assump_name(&strategy.detail);
        if !detail_base.is_empty()
            && let Some(lkey) = self.resolve_lemma_key(current_scope, &detail_base)
            && cited_lemmas_checked.insert(lkey)
        {
            self.check_cited_lemma_proved(
                current_scope,
                &detail_base,
                span,
                lemma_proved,
                lemma_verdicts,
                &mut status,
                admit_count,
                has_underbaked,
                diags,
            );
        }

        match kind {
            "egg" | "rewrite" | "canonicalize" => {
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
                        if loss.has_negative_term() {
                            hop_loss = BoundExpr::zero();
                        }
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
                    let claim_target_func = headers.claim.as_ref().and_then(|c| match &c.node {
                        Expr::Realizes { func, .. } => Some(endpoint_model_name(&func.node)),
                        _ => None,
                    });
                    for a in &strategy.args {
                        self.check_expr_secret_escape(
                            &a.node,
                            a.span,
                            case_name,
                            corrupted_parties,
                            claim_target_func.as_deref(),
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

                // 3b. Pillar 6.1a — Direct `.oven` game AST canonicalization & lowering:
                // When both `from_game` and `to_game` are concrete `.oven` `game` ASTs in scope
                // and no explicit S-expr rewrite args (or `canonicalize`/`auto`/`game_equiv`) are given,
                // canonicalize and lower directly into `CryptoExpr` + `proofoven-rewrite`!
                let concrete_games_present =
                    local_games.contains_key(from_game) && local_games.contains_key(to_game);
                let wants_direct_game_lower = strategy.args.is_empty()
                    || (strategy.args.len() == 1
                        && matches!(
                            expr_string_or_compact(&strategy.args[0].node).as_str(),
                            "canonicalize" | "auto" | "game_equiv" | "game_lower"
                        ));
                if wants_direct_game_lower {
                    let g_from = local_games.get(from_game);
                    let g_to = local_games.get(to_game);
                    if let (Some(rf), Some(rt)) = (g_from, g_to) {
                        // R3-PRV-09: Reject games with broken `with:` patches, unknown bases, or cycles.
                        if !rf.patch_errors.is_empty() || !rt.patch_errors.is_empty() {
                            let all_errs: Vec<String> = rf
                                .patch_errors
                                .iter()
                                .chain(rt.patch_errors.iter())
                                .cloned()
                                .collect();
                            status = HopStatus::Failed;
                            *has_failure = true;
                            detail = format!(
                                "invalid game patch/inheritance on '{from_game} ~> {to_game}': {}",
                                all_errs.join("; ")
                            );
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_PROVER_INVALID_GAME_PATCH",
                                    OvenVerdict::Burnt,
                                    span,
                                    detail.clone(),
                                )
                                .with_cause(BurnCause::BoundFalsified),
                            );
                            return (
                                HopVerification {
                                    case_name: case_name.to_string(),
                                    from_game: from_game.to_string(),
                                    to_game: to_game.to_string(),
                                    strategy: kind.to_string(),
                                    loss_expr: hop_loss.format_canonical(),
                                    status,
                                    proof_trace: None,
                                    reduction_real_trace: None,
                                    reduction_ideal_trace: None,
                                    detail,
                                },
                                hop_loss,
                            );
                        }
                        let mut p1 = rf.params.clone();
                        p1.extend(self.impure_fns.iter().cloned());
                        let mut p2 = rt.params.clone();
                        p2.extend(self.impure_fns.iter().cloned());
                        match check_adjacent_games_equiv_with_file_context(
                            &rf.body,
                            &p1,
                            &rf.param_types,
                            &rf.group_params,
                            &rf.non_group_params,
                            &rt.body,
                            &p2,
                            &rt.param_types,
                            &rt.group_params,
                            &rt.non_group_params,
                            &self.file_lower_ctx,
                        ) {
                            GameEquivResult::CanonIdentical { lhs_expr, .. } => {
                                if status == HopStatus::Verified {
                                    detail = format!(
                                        "direct game AST canonicalization proved {from_game} == {to_game} ({})",
                                        lhs_expr.to_sexp()
                                    );
                                }
                                return (
                                    HopVerification {
                                        case_name: case_name.to_string(),
                                        from_game: from_game.to_string(),
                                        to_game: to_game.to_string(),
                                        strategy: kind.to_string(),
                                        loss_expr: hop_loss.format_canonical(),
                                        status,
                                        proof_trace: Some(proofoven_rewrite::RewriteProofTrace {
                                            lhs: lhs_expr.to_sexp(),
                                            rhs: lhs_expr.to_sexp(),
                                            steps: Vec::new(),
                                            used_rules: vec!["rw_game_alpha_rename".to_string()],
                                            replayed_valid: true,
                                            reversed: false,
                                        }),
                                        reduction_real_trace: None,
                                        reduction_ideal_trace: None,
                                        detail,
                                    },
                                    hop_loss,
                                );
                            }
                            GameEquivResult::RewriteProved { trace, .. } => {
                                if status == HopStatus::Verified {
                                    detail = format!(
                                        "direct game AST lowering proved {from_game} == {to_game} in {} rewrite step(s)",
                                        trace.steps.len()
                                    );
                                }
                                return (
                                    HopVerification {
                                        case_name: case_name.to_string(),
                                        from_game: from_game.to_string(),
                                        to_game: to_game.to_string(),
                                        strategy: kind.to_string(),
                                        loss_expr: hop_loss.format_canonical(),
                                        status,
                                        proof_trace: Some(trace),
                                        reduction_real_trace: None,
                                        reduction_ideal_trace: None,
                                        detail,
                                    },
                                    hop_loss,
                                );
                            }
                            GameEquivResult::NotEquivalent {
                                reason,
                                unchecked_reason,
                                ..
                            } => {
                                if let Some(unchecked) = unchecked_reason {
                                    status = HopStatus::Admitted;
                                    detail = format!(
                                        "direct game lowering between '{from_game}' and '{to_game}' failed closed as unchecked: {unchecked}"
                                    );
                                    self.record_unchecked_rewrite_gap(
                                        &detail,
                                        span,
                                        admit_count,
                                        has_underbaked,
                                        diags,
                                    );
                                } else if is_egraph_saturation_without_refutation(&reason) {
                                    status = HopStatus::Inconclusive;
                                    detail = format!(
                                        "direct game lowering between '{from_game}' and '{to_game}' incomplete without refutation: {reason}"
                                    );
                                    self.record_unchecked_rewrite_gap(
                                        &detail,
                                        span,
                                        admit_count,
                                        has_underbaked,
                                        diags,
                                    );
                                } else {
                                    status = HopStatus::Failed;
                                    *has_failure = true;
                                    detail = format!(
                                        "direct game lowering failed to equate '{from_game}' and '{to_game}': {reason}"
                                    );
                                    diags.push(DiagnosticEnvelope::error(
                                        "E_PROVER_REWRITE_FAIL",
                                        OvenVerdict::Burnt,
                                        span,
                                        detail.clone(),
                                    ));
                                }
                                return (
                                    HopVerification {
                                        case_name: case_name.to_string(),
                                        from_game: from_game.to_string(),
                                        to_game: to_game.to_string(),
                                        strategy: kind.to_string(),
                                        loss_expr: hop_loss.format_canonical(),
                                        status,
                                        proof_trace: None,
                                        reduction_real_trace: None,
                                        reduction_ideal_trace: None,
                                        detail,
                                    },
                                    hop_loss,
                                );
                            }
                        }
                    }
                }

                // 4. Two S-expression arguments: MUST pass `proofoven_rewrite::prove_equiv` + `replay_trace`
                //    (still falls through to Spec 15 F3 because standalone S-exprs are not bound to the endpoint game ASTs).
                let mut handled_sexpr = false;
                if strategy.args.len() == 2 {
                    let a0 = expr_string_or_compact(&strategy.args[0].node);
                    let a1 = expr_string_or_compact(&strategy.args[1].node);
                    if a0.starts_with('(') || a1.starts_with('(') {
                        handled_sexpr = true;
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
                                if is_egraph_saturation_without_refutation(&reason) {
                                    status = HopStatus::Inconclusive;
                                    detail = format!("rewrite equivalence incomplete without refutation: {reason}");
                                    self.record_unchecked_rewrite_gap(
                                        &detail,
                                        span,
                                        admit_count,
                                        has_underbaked,
                                        diags,
                                    );
                                } else {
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
                            }
                            EquivOutcome::BudgetExhausted { reason, .. } => {
                                status = HopStatus::Inconclusive;
                                *has_underbaked = true;
                                *admit_count += 1;
                                detail = format!("rewrite budget exhausted: {reason}");
                                diags.push(DiagnosticEnvelope::error(
                                    "E_PROVER_REWRITE_BUDGET",
                                    OvenVerdict::Underbaked,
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
                    }
                }

                // 5. High-level `.oven` rewrite hint verification (NO blind whitelist!).
                if handled_sexpr {
                    // Already validated S-expr pair above; S17-A-06: defer V3 simulation hops as Inconclusive.
                    if status == HopStatus::Verified && in_declared_sim_case {
                        status = HopStatus::Inconclusive;
                    }
                } else if strategy.args.is_empty() {
                    if in_declared_sim_case && status == HopStatus::Verified {
                        // Spec 15 Slice 3 / S17-A-06: Inside a declared-simulator `realizes` case,
                        // defer exact simulation equivalence to Stage 4 `CoreV3Sim` (never mark
                        // `mechanically_verified = true` in Stage 3!).
                        status = HopStatus::Inconclusive;
                        detail = format!(
                            "simulation equivalence '{from_game} ~> {to_game}' deferred to CoreV3Sim"
                        );
                    } else {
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
                    }
                } else {
                    // PC-01: distributional/masking rewrite hints must have their
                    // side conditions checked against the actual protocol when the
                    // hop targets a protocol/simulator simulation case.
                    let hint_names: Vec<String> = strategy
                        .args
                        .iter()
                        .map(|a| expr_string_or_compact(&a.node))
                        .collect();
                    let uses_otp_hint = hint_names.iter().any(|h| {
                        matches!(
                            h.as_str(),
                            "otp_perfect"
                                | "rw_otp_mask_elim"
                                | "vigenere_otp"
                                | "rw_add_mask_elim"
                                | "rw_xor_mask_left_elim"
                        )
                    });
                    let distributional_hint = hint_names.iter().any(|h| {
                        matches!(
                            h.as_str(),
                            "otp_perfect"
                                | "rw_otp_mask_elim"
                                | "vigenere_otp"
                                | "shamir_blind"
                                | "shamir_perfect"
                                | "bijective_reparam"
                                | "rw_add_mask_elim"
                                | "rw_xor_mask_left_elim"
                                | "rw_gexp_blind"
                                | "rw_add_mask_left_elim"
                                | "rw_mul_mask_left_elim"
                        )
                    });
                    if concrete_games_present && distributional_hint {
                        if let (Some(rf), Some(rt)) =
                            (local_games.get(from_game), local_games.get(to_game))
                        {
                            let mut p1 = rf.params.clone();
                            p1.extend(self.impure_fns.iter().cloned());
                            let mut p2 = rt.params.clone();
                            p2.extend(self.impure_fns.iter().cloned());
                            match check_adjacent_games_equiv_with_file_context(
                                &rf.body,
                                &p1,
                                &rf.param_types,
                                &rf.group_params,
                                &rf.non_group_params,
                                &rt.body,
                                &p2,
                                &rt.param_types,
                                &rt.group_params,
                                &rt.non_group_params,
                                &self.file_lower_ctx,
                            ) {
                                GameEquivResult::CanonIdentical { .. }
                                | GameEquivResult::RewriteProved { .. } => {}
                                GameEquivResult::NotEquivalent {
                                    reason,
                                    unchecked_reason,
                                    ..
                                } => {
                                    if let Some(unchecked) = unchecked_reason {
                                        status = HopStatus::Admitted;
                                        detail = format!(
                                            "rewrite hint side-condition between '{from_game}' and '{to_game}' failed closed as unchecked: {unchecked}"
                                        );
                                        self.record_unchecked_rewrite_gap(
                                            &detail,
                                            span,
                                            admit_count,
                                            has_underbaked,
                                            diags,
                                        );
                                    } else if is_egraph_saturation_without_refutation(&reason) {
                                        status = HopStatus::Inconclusive;
                                        detail = format!(
                                            "rewrite hint side-condition between '{from_game}' and '{to_game}' incomplete without refutation: {reason}"
                                        );
                                        self.record_unchecked_rewrite_gap(
                                            &detail,
                                            span,
                                            admit_count,
                                            has_underbaked,
                                            diags,
                                        );
                                    } else {
                                        status = HopStatus::Failed;
                                        *has_failure = true;
                                        detail = format!(
                                            "rewrite hint side-condition failed between '{from_game}' and '{to_game}': {reason}"
                                        );
                                        diags.push(
                                            DiagnosticEnvelope::error(
                                                "E_PROVER_REWRITE_FAIL",
                                                OvenVerdict::Burnt,
                                                span,
                                                detail.clone(),
                                            )
                                            .with_repair(
                                                "Make the typed game endpoints satisfy the rewrite rule's width/modulus/independence side conditions, or remove the hint.",
                                            ),
                                        );
                                    }
                                }
                            }
                        }
                    }
                    if uses_otp_hint
                        && in_declared_sim_case
                        && self.ir.level == Level::L3
                        && !self.defined_simulators.is_empty()
                    {
                        if let Some(proto_name) = real_protocol_name(from_game) {
                            if let Some(proto_body) = self.protocol_body(&proto_name) {
                                if let Err(reason) = protocol_otp_mask_precondition(proto_body) {
                                    status = HopStatus::Failed;
                                    detail = format!(
                                        "OTP/mask rewrite hint side-condition failed on protocol '{proto_name}': {reason}"
                                    );
                                    // The hint is not mechanically justified on this protocol;
                                    // fail closed as an unchecked tactic gap (Underbaked) without
                                    // marking the hop verified.
                                    self.record_unchecked_tactic_gap(
                                        &detail,
                                        span,
                                        admit_count,
                                        has_underbaked,
                                        diags,
                                    );
                                }
                            }
                        }
                    }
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
                                EquivOutcome::NotEquivalent { reason }
                                    if is_egraph_saturation_without_refutation(&reason) =>
                                {
                                    status = HopStatus::Inconclusive;
                                    detail = format!(
                                        "rewrite obligation '{h}' incomplete without refutation: {reason}"
                                    );
                                    self.record_unchecked_rewrite_gap(
                                        &detail,
                                        arg.span,
                                        admit_count,
                                        has_underbaked,
                                        diags,
                                    );
                                }
                                EquivOutcome::BudgetExhausted { reason, .. } => {
                                    status = HopStatus::Inconclusive;
                                    *has_underbaked = true;
                                    *admit_count += 1;
                                    detail = format!(
                                        "rewrite obligation '{h}' budget exhausted: {reason}"
                                    );
                                    diags.push(DiagnosticEnvelope::error(
                                        "E_PROVER_REWRITE_BUDGET",
                                        OvenVerdict::Underbaked,
                                        arg.span,
                                        detail.clone(),
                                    ));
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

                        // (d) Declared zero-loss `lemma` in scope (AUD-PRV-02 + DS:EXT-GW5-155: lexical scope).
                        if let Some(lkey) = self.resolve_lemma_key(current_scope, &h) {
                            if lemma_proved.get(&lkey) != Some(&true) {
                                self.check_cited_lemma_proved(
                                    current_scope,
                                    &h,
                                    arg.span,
                                    lemma_proved,
                                    lemma_verdicts,
                                    &mut status,
                                    admit_count,
                                    has_underbaked,
                                    diags,
                                );
                            } else {
                                if let Some(lb) = self.lemma_bounds.get(&lkey) {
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
                                if let Some((lem_lhs, lem_rhs)) = self.lemma_claims.get(&lkey) {
                                    let ep_match = (lem_lhs == from_game && lem_rhs == to_game)
                                        || (lem_lhs == to_game && lem_rhs == from_game);
                                    if !ep_match && !is_standalone_by {
                                        status = HopStatus::Failed;
                                        *has_failure = true;
                                        detail = format!(
                                            "cited lemma '{h}' proves '{lem_lhs} ~ {lem_rhs}', which does not match hop '{from_game} ~> {to_game}'"
                                        );
                                        diags.push(DiagnosticEnvelope::error(
                                            "E_PROVER_LEMMA_ENDPOINT_MISMATCH",
                                            OvenVerdict::Burnt,
                                            arg.span,
                                            detail.clone(),
                                        ));
                                    }
                                }
                                if let Some(lem_assumps) = self.lemma_assumptions.get(&lkey) {
                                    for a in lem_assumps {
                                        if !a.is_empty() && !assump_in_cone(a, assumption_cone) {
                                            status = HopStatus::Failed;
                                            *has_failure = true;
                                            detail = format!(
                                                "cited lemma '{h}' requires undeclared assumption '{a}'"
                                            );
                                            diags.push(DiagnosticEnvelope::error(
                                                "E_PROVER_UNSAT_OBLIGATION",
                                                OvenVerdict::Burnt,
                                                arg.span,
                                                detail.clone(),
                                            ));
                                        }
                                    }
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
                        if in_declared_sim_case {
                            status = HopStatus::Inconclusive;
                        }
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
                let claim_target_func = headers.claim.as_ref().and_then(|c| match &c.node {
                    Expr::Realizes { func, .. } => Some(endpoint_model_name(&func.node)),
                    _ => None,
                });
                for a in &strategy.args {
                    self.check_expr_secret_escape(
                        &a.node,
                        a.span,
                        case_name,
                        corrupted_parties,
                        claim_target_func.as_deref(),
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

                // Spec 14 PRF-06: Check that the target assumption is resolved (if not already
                // flagged on the theorem's `assuming` header). Fail closed at L2 and L3.
                if !target_assump.is_empty()
                    && !assump_in_cone(&target_assump, assuming_only)
                    && !self.is_resolved_assumption(&target_assump)
                {
                    *has_underbaked = true;
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_UNKNOWN_ASSUMPTION",
                            OvenVerdict::Underbaked,
                            span,
                            format!(
                                "hop '{from_game} ~> {to_game}' reduces to unknown assumption '{target_assump}' (not declared in scope or registered in std.assump)"
                            ),
                        )
                        .with_cause(BurnCause::CapabilityGap)
                        .with_repair(format!(
                            "Declare `assumption {}:` in scope or import a standard assumption from `std.assump.*`.",
                            split_assump_base_and_params(&target_assump).0
                        )),
                    );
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
                            } else {
                                // W1-P2-26: Enforce coefficient >= 1 on Adv(target_assump) (reject
                                // fractional reduction losses like `(1 / 10^9) * Adv(DDH(G))`).
                                let linear_target = AdvKey::linear(&target_assump);
                                let mut target_coeff = SymCoeff::default();
                                for (k, c) in &exp_b.adv_terms {
                                    if assump_matches(&k.name, &target_assump)
                                        && k.root_exponent_le(&linear_target)
                                    {
                                        target_coeff.add_assign(c);
                                    }
                                }
                                let one_coeff = SymCoeff::constant_exact(ExactRat::one());
                                if !one_coeff.is_le(&target_coeff) {
                                    status = HopStatus::Failed;
                                    *has_failure = true;
                                    detail = format!(
                                        "reduction to '{target_assump}' cannot claim fractional loss below 1 * Adv({target_assump}), got '{}'",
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
                        } else if !target_assump.is_empty() && !exp_b.adv_terms.is_empty() {
                            // W1-P2-26: Also reject fractional Adv(...) loss (< 1) on capability reductions.
                            let linear_any = AdvKey::linear(&target_assump);
                            let mut total_adv_coeff = SymCoeff::default();
                            for (k, c) in &exp_b.adv_terms {
                                if k.root_exponent_le(&linear_any) {
                                    total_adv_coeff.add_assign(c);
                                }
                            }
                            let one_coeff = SymCoeff::constant_exact(ExactRat::one());
                            if !one_coeff.is_le(&total_adv_coeff) {
                                status = HopStatus::Failed;
                                *has_failure = true;
                                detail = format!(
                                    "reduction to '{target_assump}' cannot claim fractional Adv(...) loss below 1, got '{}'",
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
                        }
                    }
                } else if !target_assump.is_empty() {
                    hop_loss = BoundExpr::adv(&target_assump, SymCoeff::constant(1.0));
                }

                if status == HopStatus::Verified {
                    detail = format!("reduced to declared assumption '{target_assump}'");

                    // Step 4 — Verifiable `reduction` block two-endpoint equivalence checking.
                    let red_name = strategy.args.get(1).map(|a| {
                        let raw = format_expr_compact(&a.node);
                        raw.split('(').next().unwrap_or(&raw).trim().to_string()
                    });
                    let g_from = local_games
                        .get(from_game)
                        .map(|g| g.body.as_slice())
                        .filter(|b| !b.is_empty());
                    let g_to = local_games
                        .get(to_game)
                        .map(|g| g.body.as_slice())
                        .filter(|b| !b.is_empty());
                    let both_endpoints_are_defined_games = g_from.is_some() && g_to.is_some();

                    if let Some((rname, rdecl)) = red_name
                        .as_deref()
                        .and_then(|rn| self.reductions.get(rn).map(|rd| (rn, rd)))
                    {
                        // PRF-15: Reject reductions missing `for <Assumption>` or with empty body/methods!
                        if rdecl.assumption.is_none()
                            || (rdecl.body.is_empty() && rdecl.methods.is_empty())
                        {
                            status = HopStatus::Failed;
                            *has_underbaked = true;
                            detail = format!(
                                "reduction '{rname}' is invalid (missing `for <Assumption>` or empty body)"
                            );
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_PROVER_INVALID_REDUCTION",
                                    OvenVerdict::Underbaked,
                                    span,
                                    detail.clone(),
                                )
                                .with_cause(BurnCause::CapabilityGap)
                                .with_repair(format!(
                                    "Declare `reduction {rname}(ch) for {target_assump}:` with a non-empty body."
                                )),
                            );
                        } else if let Some(red_assump_expr) = rdecl.assumption {
                            let red_assump = canonical_assump_name(&format_expr_compact(
                                &red_assump_expr.node,
                            ));
                            if (!target_assump.is_empty()
                                && !assump_matches(&red_assump, &target_assump))
                                || !assump_in_cone(&red_assump, assumption_cone)
                            {
                                status = HopStatus::Failed;
                                *has_failure = true;
                                detail = format!(
                                    "reduction '{rname}' is declared for '{red_assump}', which does not match target '{target_assump}' / theorem assumptions"
                                );
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_PROVER_REDUCTION_ENDPOINT_MISMATCH",
                                        OvenVerdict::Burnt,
                                        span,
                                        detail.clone(),
                                    )
                                    .with_cause(BurnCause::BoundFalsified)
                                    .with_repair(format!(
                                        "Match the reduction header `reduction {rname}(...) for {target_assump}:` with the declared assumption."
                                    )),
                                );
                            }
                        }

                        if status == HopStatus::Verified {
                            if (is_standalone_by || !both_endpoints_are_defined_games)
                                && matches!(scheme_notion_ctx, Some((_, _, true)))
                            {
                                if let Some((sname, nname, true)) = scheme_notion_ctx {
                                    // Spec 16 VD-06 / D8: a scheme-notion reduction cannot be
                                    // marked mechanically verified at Stage 3: there are no
                                    // concrete game endpoints for `check_reduction_hop` here,
                                    // and Stage 4's V3 semantic certificate is the verifier.
                                    // Kimi:RT-1-25: Reject trivial constant-return methods/bodies
                                    // such as `distinguish(X, Y, Z): return true`.
                                    let has_adversary_method = rdecl.methods.iter().any(|m| {
                                        match &m.node {
                                            TopDecl::Fn { body, .. } => stmts_are_non_trivial(body),
                                            TopDecl::Stmt(s) => {
                                                let sp = Spanned::new(s.clone(), m.span);
                                                stmts_are_non_trivial(std::slice::from_ref(&sp))
                                            }
                                            _ => false,
                                        }
                                    });
                                    let non_trivial_body = stmts_are_non_trivial(rdecl.body);
                                    if !has_adversary_method && !non_trivial_body {
                                        status = HopStatus::Failed;
                                        *has_underbaked = true;
                                        detail = format!(
                                            "unchecked scheme-notion reduction '{rname}' for '{sname} is {nname}' has no adversary method or implementation"
                                        );
                                        diags.push(
                                            DiagnosticEnvelope::error(
                                                "E_PROVER_OPAQUE_REDUCTION",
                                                OvenVerdict::Underbaked,
                                                span,
                                                detail.clone(),
                                            )
                                            .with_cause(BurnCause::CapabilityGap)
                                            .with_repair(format!(
                                                "Implement the reduction's adversary method (e.g. `distinguish(...)`) mapping scheme '{sname}' to assumption '{target_assump}', or remove the unsupported reduction."
                                            )),
                                        );
                                    } else {
                                        *scheme_notion_claim = Some(SchemeNotionClaimInfo {
                                            scheme_name: sname.to_string(),
                                            notion_name: nname.to_string(),
                                            assumption_name: target_assump.clone(),
                                            reduction_name: rname.to_string(),
                                            assumptions: assuming_only.to_vec(),
                                            has_bad_event_hop: *saw_bad_event_hop,
                                            is_hybrid_kem_dem: self
                                                .defined_functor_schemes
                                                .contains(sname),
                                            claimed_bound: claimed_bound_str.to_string(),
                                        });
                                        status = HopStatus::Inconclusive;
                                        detail = format!(
                                            "scheme-notion reduction '{rname}' for '{sname} is {nname}' to '{target_assump}' is structurally linked; endpoint equivalence deferred to Stage 4 V3 semantic certification"
                                        );
                                    }
                                }
                            } else if let (Some(from_stmts), Some(to_stmts)) = (g_from, g_to) {
                                // DS:EXT-GW5-197: Lower declared reduction `methods` (e.g.
                                // `identify(X, Y, Z): return (X, Y, Z)`) consistently with body form.
                                let method_stmt_buf: Vec<Spanned<Stmt>>;
                                let (eff_params, eff_body): (&[Param], &[Spanned<Stmt>]) =
                                    if !rdecl.body.is_empty() {
                                        (rdecl.params, rdecl.body)
                                    } else if let Some((mparams, mbody)) =
                                        extract_primary_reduction_method(rdecl.methods)
                                    {
                                        (
                                            if mparams.is_empty() {
                                                rdecl.params
                                            } else {
                                                mparams
                                            },
                                            mbody,
                                        )
                                    } else {
                                        method_stmt_buf = rdecl
                                            .methods
                                            .iter()
                                            .filter_map(|m| match &m.node {
                                                TopDecl::Stmt(s) => {
                                                    Some(Spanned::new(s.clone(), m.span))
                                                }
                                                _ => None,
                                            })
                                            .collect();
                                        (rdecl.params, method_stmt_buf.as_slice())
                                    };
                                if !eff_body.is_empty() {
                                let assump_base_low = target_assump
                                    .split('(')
                                    .next()
                                    .unwrap_or(&target_assump)
                                    .trim()
                                    .to_ascii_lowercase();
                                let user_games = self
                                    .assumption_games
                                    .get(&assump_base_low)
                                    .map(|(r, i)| (r.as_slice(), i.as_slice()));
                                let empty_params: &[String] = &[];
                                let empty_types = BTreeMap::new();
                                let empty_groups = BTreeSet::new();
                                let (from_params, from_types, from_groups, from_non_groups) =
                                    local_games
                                        .get(from_game)
                                        .map(|g| {
                                            (
                                                g.params.as_slice(),
                                                &g.param_types,
                                                &g.group_params,
                                                &g.non_group_params,
                                            )
                                        })
                                        .unwrap_or((
                                            empty_params,
                                            &empty_types,
                                            &empty_groups,
                                            &empty_groups,
                                        ));
                                let (to_params, to_types, to_groups, to_non_groups) = local_games
                                    .get(to_game)
                                    .map(|g| {
                                        (
                                            g.params.as_slice(),
                                            &g.param_types,
                                            &g.group_params,
                                            &g.non_group_params,
                                        )
                                    })
                                    .unwrap_or((
                                        empty_params,
                                        &empty_types,
                                        &empty_groups,
                                        &empty_groups,
                                    ));
                                match check_reduction_hop_with_file_context(
                                    &target_assump,
                                    user_games,
                                    eff_params,
                                    eff_body,
                                    from_stmts,
                                    from_params,
                                    from_types,
                                    from_groups,
                                    from_non_groups,
                                    to_stmts,
                                    to_params,
                                    to_types,
                                    to_groups,
                                    to_non_groups,
                                    &self.impure_fns,
                                    &self.file_lower_ctx,
                                ) {
                                    ReductionCheckResult::Verified {
                                        real_trace,
                                        ideal_trace,
                                        swapped,
                                    } => {
                                        mechanically_verified = true;
                                        reduction_real_trace = Some(real_trace);
                                        reduction_ideal_trace = Some(ideal_trace);
                                        detail = format!(
                                            "verified reduction '{rname}' to '{target_assump}' (both real & ideal endpoints proved equivalent{})",
                                            if swapped { ", reversed orientation" } else { "" }
                                        );
                                    }
                                    ReductionCheckResult::Mismatch {
                                        endpoint,
                                        detail: mm_detail,
                                    } => {
                                        status = HopStatus::Failed;
                                        *has_failure = true;
                                        detail = format!(
                                            "reduction '{rname}' endpoint mismatch on {endpoint} endpoint for '{from_game} ~> {to_game}': {mm_detail}"
                                        );
                                        diags.push(
                                            DiagnosticEnvelope::error(
                                                "E_PROVER_REDUCTION_ENDPOINT_MISMATCH",
                                                OvenVerdict::Burnt,
                                                span,
                                                detail.clone(),
                                            )
                                            .with_cause(BurnCause::BoundFalsified)
                                            .with_repair(format!(
                                                "Fix `reduction {rname}` so inlining {target_assump}.Real matches '{from_game}' and inlining {target_assump}.Ideal matches '{to_game}'."
                                            )),
                                        );
                                    }
                                    ReductionCheckResult::UnsupportedAssumption { assumption } => {
                                        if self.ir.level == Level::L3 || self.cfg.strict_l3 {
                                            status = HopStatus::Failed;
                                            *has_failure = true;
                                            detail = format!(
                                                "reduction '{rname}' targets assumption '{assumption}' which has no built-in or user-defined `game Real` / `game Ideal` definitions"
                                            );
                                            diags.push(
                                                DiagnosticEnvelope::error(
                                                    "E_PROVER_REDUCTION_ENDPOINT_MISMATCH",
                                                    OvenVerdict::Burnt,
                                                    span,
                                                    detail.clone(),
                                                )
                                                .with_cause(BurnCause::BoundFalsified)
                                                .with_repair(format!(
                                                    "Define `assumption {assumption}:\n  game Real:\n    ...\n  game Ideal:\n    ...`"
                                                )),
                                            );
                                        } else {
                                            diags.push(DiagnosticEnvelope::warning(
                                                "W_PROVER_OPAQUE_REDUCTION",
                                                span,
                                                format!(
                                                    "assumption '{assumption}' has no game definitions; skipping reduction endpoint check at L2"
                                                ),
                                            ));
                                        }
                                    }
                                }
                                }
                            }
                        }
                    } else {
                        let rlabel = red_name.as_deref().unwrap_or("Red");
                        let repair_tpl = format!(
                            "Declare a verifiable reduction block:\nreduction {rlabel}(ch) for {target_assump}:\n  return ch"
                        );
                        if scheme_notion_ctx.is_some()
                            || self.ir.level == Level::L3
                            || self.cfg.strict_l3
                        {
                            if scheme_notion_ctx.is_some()
                                || self.cfg.cli_strict
                                || both_endpoints_are_defined_games
                            {
                                status = HopStatus::Failed;
                                *has_underbaked = true;
                                detail = format!(
                                    "opaque reduction '{rlabel}' in hop '{from_game} ~> {to_game}' has no `reduction` declaration in scope"
                                );
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_PROVER_OPAQUE_REDUCTION",
                                        OvenVerdict::Underbaked,
                                        span,
                                        detail.clone(),
                                    )
                                    .with_cause(BurnCause::CapabilityGap)
                                    .with_repair(repair_tpl),
                                );
                            }
                        } else {
                            diags.push(
                                DiagnosticEnvelope::warning(
                                    "W_PROVER_OPAQUE_REDUCTION",
                                    span,
                                    format!(
                                        "opaque reduction '{rlabel}' in hop '{from_game} ~> {to_game}' has no `reduction` declaration in scope (L2 warning)"
                                    ),
                                )
                                .with_repair(repair_tpl),
                            );
                        }
                    }
                }
            }
            "hybrid" => {
                let is_functor_ind_cpa = matches!(
                    scheme_notion_ctx,
                    Some((sname, "IND_CPA", true)) if self.defined_functor_schemes.contains(sname)
                );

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

                if is_functor_ind_cpa {
                    // Spec 15 Slice 4: Declared functor scheme `claim: S is IND_CPA` proved via `by hybrid`
                    // hands off cleanly to Stage 4 `CoreV3Hybrid` (which verifies the 2-step KEM-DEM
                    // hybrid ASTs in Rust + Lean 4 and fails closed on any error).
                    let using_ref = strategy
                        .args
                        .get(1)
                        .map(|a| canonical_assump_name(&format_expr_compact(&a.node)))
                        .unwrap_or_default();
                    let ref_known = using_ref.is_empty()
                        || using_ref == "Hybrid_KEM_DEM"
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
                    } else if let Some(exp_b) = explicit_loss.clone() {
                        hop_loss = exp_b;
                    } else if let Some(step_b) = self
                        .resolve_lemma_key(current_scope, &using_ref)
                        .and_then(|k| self.lemma_bounds.get(&k))
                    {
                        let range_expr = strategy.args.first().map(|a| &a.node);
                        let mult = match range_expr {
                            Some(re) => match try_extract_hybrid_multiplier(re) {
                                Ok(m) => m,
                                Err(err) => {
                                    status = HopStatus::Failed;
                                    *has_failure = true;
                                    detail = err.clone();
                                    diags.push(DiagnosticEnvelope::error(
                                        "E_PROVER_INVALID_HYBRID_RANGE",
                                        OvenVerdict::Burnt,
                                        span,
                                        err,
                                    ));
                                    SymCoeff::constant_int(0)
                                }
                            },
                            None => SymCoeff::constant(1.0),
                        };
                        hop_loss = step_b.mul_by_coeff(&mult);
                    } else {
                        let mut sum_adv = BoundExpr::zero();
                        for a in assuming_only {
                            if !a.is_empty() {
                                sum_adv.add_assign(&BoundExpr::adv(a, SymCoeff::constant(1.0)));
                            }
                        }
                        hop_loss = sum_adv;
                    }

                    if status == HopStatus::Verified {
                        if let Some((sname, "IND_CPA", true)) = scheme_notion_ctx {
                            let first_assump = assuming_only.first().cloned().unwrap_or_default();
                            *scheme_notion_claim = Some(SchemeNotionClaimInfo {
                                scheme_name: sname.to_string(),
                                notion_name: "IND_CPA".to_string(),
                                assumption_name: first_assump,
                                reduction_name: "Hybrid_KEM_DEM".to_string(),
                                assumptions: assuming_only.to_vec(),
                                has_bad_event_hop: false,
                                is_hybrid_kem_dem: true,
                                claimed_bound: claimed_bound_str.to_string(),
                            });
                            // S17-A-06: Defer Stage 4 CoreV3Hybrid verification as Inconclusive, never Verified!
                            status = HopStatus::Inconclusive;
                            detail = format!(
                                "functor hybrid KEM-DEM proof for '{sname} is IND_CPA' (deferred to CoreV3Hybrid)"
                            );
                        }
                    }
                } else {
                    let range_expr = strategy.args.first().map(|a| &a.node);
                    let mult = match range_expr {
                        Some(re) => match try_extract_hybrid_multiplier(re) {
                            Ok(m) => m,
                            Err(err) => {
                                status = HopStatus::Failed;
                                *has_failure = true;
                                detail = err.clone();
                                diags.push(DiagnosticEnvelope::error(
                                    "E_PROVER_INVALID_HYBRID_RANGE",
                                    OvenVerdict::Burnt,
                                    span,
                                    err,
                                ));
                                SymCoeff::constant_int(0)
                            }
                        },
                        None => SymCoeff::var("delta"),
                    };
                    let using_ref = strategy
                        .args
                        .get(1)
                        .map(|a| canonical_assump_name(&format_expr_compact(&a.node)))
                        .unwrap_or_default();

                    let using_lemma_key = self.resolve_lemma_key(current_scope, &using_ref);
                    let ref_known = using_ref.is_empty()
                        || using_lemma_key.is_some()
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
                        let lemma_step_bound = using_lemma_key
                            .as_deref()
                            .and_then(|k| self.lemma_bounds.get(k))
                            .cloned();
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
                                        detail =
                                            format!("hybrid loss undercounted: {}", first.message());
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
                        // R5-PRV-04: Always enforce that every assumption in `hop_loss` AND in the
                        // cited lemma's own `assuming` header is declared by the citing theorem,
                        // EVEN when `| loss:` is omitted!
                        for k in hop_loss.adv_terms.keys() {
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
                        if let Some(lem_assumps) = using_lemma_key
                            .as_deref()
                            .and_then(|k| self.lemma_assumptions.get(k))
                        {
                            for a in lem_assumps {
                                if !a.is_empty() && !assump_in_cone(a, assumption_cone) {
                                    status = HopStatus::Failed;
                                    *has_failure = true;
                                    detail = format!(
                                        "cited hybrid lemma '{using_ref}' requires undeclared assumption '{a}'"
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
            }
            "bad_event" => {
                // Pillar 6.1c (`MUT-BADEVENT-DIFF-OUTSIDE`): reject any bad_event hop where
                // `identical_outside = false` / `identicalOutside = false` / `diff_outside` is declared.
                let diff_outside = strategy.detail.to_ascii_lowercase().contains("diff_outside")
                    || strategy
                        .detail
                        .to_ascii_lowercase()
                        .replace(' ', "")
                        .contains("identical_outside=false")
                    || strategy
                        .detail
                        .to_ascii_lowercase()
                        .replace(' ', "")
                        .contains("identicaloutside=false")
                    || strategy.args.iter().any(|a| {
                        let s = format_expr_compact(&a.node)
                            .to_ascii_lowercase()
                            .replace(' ', "");
                        s == "false"
                            || s.contains("identical_outside=false")
                            || s.contains("identicaloutside=false")
                            || s.contains("diff_outside")
                            || matches!(
                                &a.node,
                                Expr::Binary {
                                    op: proofoven_syntax::BinOp::Eq,
                                    lhs,
                                    rhs
                                } if matches!(
                                    format_expr_compact(&lhs.node).to_ascii_lowercase().as_str(),
                                    "identical_outside" | "identicaloutside"
                                ) && matches!(&rhs.node, Expr::Bool(false))
                            )
                    });
                if diff_outside {
                    status = HopStatus::Failed;
                    *has_failure = true;
                    detail = format!(
                        "bad_event hop '{from_game} ~> {to_game}' violates identical-until-bad invariant (identicalOutside = false)"
                    );
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_BADEVENT_DIFF_OUTSIDE",
                            OvenVerdict::Burnt,
                            span,
                            detail.clone(),
                        )
                        .with_cause(BurnCause::BoundFalsified)
                        .with_repair("Ensure both games execute identically whenever the bad event flag is false."),
                    );
                }

                let using_lemma = if !strategy.detail.is_empty()
                    && !strategy.detail.contains("identical_outside")
                    && !strategy.detail.contains("identicalOutside")
                {
                    Some(canonical_assump_name(&strategy.detail))
                } else {
                    None
                };

                let is_euf_cma_with_reduce = proof_has_reduce
                    && matches!(scheme_notion_ctx, Some((_, "EUF_CMA", true)));
                let has_claimed_stat_term = headers.bound.as_ref().is_some_and(|b| {
                    let pb = parse_bound_ast_with_consts(&b.node, scoped_consts);
                    !pb.exact_stat_terms.is_empty() || pb.exact_constant.is_pos()
                });
                let slice2_bad_event_form = is_euf_cma_with_reduce && has_claimed_stat_term;
                if using_lemma.is_none() && !slice2_bad_event_form {
                    status = HopStatus::Failed;
                    *has_failure = true;
                    detail = format!(
                        "bad_event hop '{from_game} ~> {to_game}' requires `using <bound_lemma>` justification (or the Slice 2 EUF_CMA guessing-bound form)"
                    );
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_UNSAT_OBLIGATION",
                            OvenVerdict::Burnt,
                            span,
                            detail.clone(),
                        )
                        .with_cause(BurnCause::CapabilityGap)
                        .with_repair(
                            "Attach a declared justification lemma with `by bad_event(flag) using <bound_lemma> | loss: ...`.",
                        ),
                    );
                }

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
                            if let Some(lem_b) = self
                                .resolve_lemma_key(current_scope, lem)
                                .and_then(|k| self.lemma_bounds.get(&k))
                            {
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
                    if let Some(b) = self
                        .resolve_lemma_key(current_scope, lem)
                        .and_then(|k| self.lemma_bounds.get(&k))
                    {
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
                if slice2_bad_event_form {
                    // Spec 15 Slice 2: `by bad_event(...)` without inline `| loss:` on an
                    // `EUF_CMA` theorem with a positive guessing term in `bound:` defers exact
                    // `q_V / 2^tag_bits` verification to Stage 4 `CoreV3Mac`.
                    hop_loss = BoundExpr::zero();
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
                }

                // R5-PRV-04: Always enforce that every assumption in `hop_loss` and in the cited
                // lemma's `assuming` header is declared by the citing theorem even when `| loss:` is omitted!
                for k in hop_loss.adv_terms.keys() {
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
                    if let Some(lem_assumps) = self
                        .resolve_lemma_key(current_scope, lem)
                        .and_then(|k| self.lemma_assumptions.get(&k))
                    {
                        for a in lem_assumps {
                            if !a.is_empty() && !assump_in_cone(a, assumption_cone) {
                                status = HopStatus::Failed;
                                *has_failure = true;
                                detail = format!(
                                    "cited bad_event lemma '{lem}' requires undeclared assumption '{a}'"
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
                }

                if status == HopStatus::Verified {
                    if is_euf_cma_with_reduce {
                        // S17-A-06: Defer Stage 4 CoreV3Mac verification as Inconclusive, never Verified!
                        status = HopStatus::Inconclusive;
                        *saw_bad_event_hop = true;
                    }
                    detail = format!(
                        "identical-until-bad hop{}",
                        using_lemma
                            .as_deref()
                            .map(|l| format!(" using '{l}'"))
                            .unwrap_or_default()
                    );
                }
            }
            "stat_tvd" | "renyi" => {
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
                    let parsed_arg = parse_bound_ast_with_consts(&a.node, scoped_consts);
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
                        let parsed_hb = parse_bound_ast_with_consts(&hb.node, scoped_consts);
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
                    let allow_lossless = is_standalone_by
                        && (in_declared_sim_case || headers.claim.is_none());
                    if !allow_lossless {
                        status = HopStatus::Failed;
                        *has_failure = true;
                        detail = format!(
                            "`{kind}` hop '{from_game} ~> {to_game}' requires an explicit `| loss: ...` bound (missing loss is not zero)"
                        );
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_STAT_TVD_INVALID_LOSS",
                                OvenVerdict::Burnt,
                                span,
                                detail.clone(),
                            )
                            .with_cause(BurnCause::BoundFalsified)
                            .with_repair("Add an explicit non-negative `| loss: <bound>` to the statistical hop."),
                        );
                    }
                    hop_loss = BoundExpr::zero();
                }
                if status == HopStatus::Verified {
                    if in_declared_sim_case && kind == "stat_tvd" {
                        // S17-A-06: Defer Stage 4 CoreV3Sim verification as Inconclusive, never Verified!
                        status = HopStatus::Inconclusive;
                        detail = format!(
                            "statistical TVD simulation hop '{from_game} ~> {to_game}' deferred to CoreV3Sim"
                        );
                    } else {
                        detail = "statistical TVD hop verified".to_string();
                    }
                }
            }
            "forking" => {
                let target_assump = strategy
                    .args
                    .first()
                    .map(|a| canonical_assump_name(&format_expr_compact(&a.node)))
                    .unwrap_or_default();
                if !target_assump.is_empty() {
                    forked_assumptions.insert(target_assump.clone());
                }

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

                // 3. Require a strictly non-zero, non-negative loss term with a root exponent
                //    (`exp_den >= 2`, `exp_num * 2 <= exp_den`, i.e. `sqrt(...)`) specifically
                //    on the forked target assumption (`AUD-PRV-03`, `H6`).
                if let Some(ref exp_b) = explicit_loss {
                    let target_key = proofoven_ir::assumptions::normalize_ident_key(&target_assump);
                    let target_base = split_assump_base_and_params(&target_assump).0;
                    let target_base_key =
                        proofoven_ir::assumptions::normalize_ident_key(target_base);
                    let target_has_parens = target_assump.contains('(');
                    let matches_target = |k: &crate::bound_algebra::AdvKey| {
                        let k_canon = canonical_assump_name(&k.name);
                        let k_key = proofoven_ir::assumptions::normalize_ident_key(&k_canon);
                        if !target_key.is_empty() && k_key == target_key {
                            return true;
                        }
                        let k_base = split_assump_base_and_params(&k_canon).0;
                        let k_base_key = proofoven_ir::assumptions::normalize_ident_key(k_base);
                        let k_has_parens = k_canon.contains('(');
                        !target_base_key.is_empty()
                            && k_base_key == target_base_key
                            && (!target_has_parens || !k_has_parens)
                    };
                    let has_root_exp = exp_b.adv_terms.keys().any(|k| {
                        matches_target(k) && k.exp_den >= 2 && k.exp_num.saturating_mul(2) <= k.exp_den
                    });
                    if exp_b.is_zero() || exp_b.has_negative_term() || !has_root_exp {
                        status = HopStatus::Failed;
                        *has_failure = true;
                        detail = if !has_root_exp && !exp_b.is_zero() && !exp_b.has_negative_term()
                        {
                            format!(
                                "forking hop requires a root loss term (e.g. sqrt(Adv(...))), got linear '{}'",
                                exp_b.format_canonical()
                            )
                        } else {
                            format!(
                                "forking hop requires a non-zero loss term, got '{}'",
                                exp_b.format_canonical()
                            )
                        };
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
                let claim_target_func = headers.claim.as_ref().and_then(|c| match &c.node {
                    Expr::Realizes { func, .. } => Some(endpoint_model_name(&func.node)),
                    _ => None,
                });
                for a in &strategy.args {
                    self.check_expr_secret_escape(
                        &a.node,
                        a.span,
                        case_name,
                        corrupted_parties,
                        claim_target_func.as_deref(),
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
                            claim_target_func.as_deref(),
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
            "h_coeff" => {
                // Pillar 6.5 — Patarin's H-Coefficient Technique (`by h_coeff`):
                // Adv <= Pr[T_ideal in Bad] + eps1 (ratio deficit).
                // Validate bad-transcript bound + ratio bound `eps1`, reject missing/negative bounds,
                // and clamp/flag `eps1 + eps2 >= 1` as weak (`BurntWeak`).
                let parsed_kv = parse_hcoeff_detail(&strategy.detail);
                let has_explicit_named = parsed_kv.has_named_bad || parsed_kv.has_named_ratio;

                // Reject when bad-transcript probability is explicitly omitted (e.g. `by h_coeff (ratio: 0)`
                // or `by h_coeff ()` with no bad-transcript argument and zero/missing loss).
                let bad_omitted = (has_explicit_named && !parsed_kv.has_named_bad)
                    || (strategy.args.is_empty() && explicit_loss.is_none());
                if bad_omitted {
                    status = HopStatus::Failed;
                    *has_failure = true;
                    detail = format!(
                        "h_coeff hop '{from_game} ~> {to_game}' omits bad-transcript probability bound"
                    );
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_HCOEFF_MISSING_BAD_BOUND",
                            OvenVerdict::Burnt,
                            span,
                            detail.clone(),
                        )
                        .with_cause(BurnCause::BoundFalsified)
                        .with_repair("Provide both the bad-transcript event/bound (`bad: ...`) and good-transcript ratio deficit (`ratio: ...`) plus a positive `| loss: ...` bound."),
                    );
                }

                // Check for negative bounds in named args or explicit loss.
                let mut bad_bound_opt: Option<BoundExpr> = parsed_kv
                    .bad_expr
                    .as_deref()
                    .filter(|s| looks_like_bound_expr(s))
                    .map(parse_bound_str);
                let ratio_bound_opt: Option<BoundExpr> = parsed_kv
                    .ratio_expr
                    .as_deref()
                    .filter(|s| looks_like_bound_expr(s))
                    .map(parse_bound_str);

                if let Some(ref bb) = bad_bound_opt {
                    if bb.has_negative_term() {
                        status = HopStatus::Failed;
                        *has_failure = true;
                        detail = format!(
                            "h_coeff bad-transcript bound cannot be negative: '{}'",
                            bb.format_canonical()
                        );
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_HCOEFF_INVALID_BOUND",
                                OvenVerdict::Burnt,
                                span,
                                detail.clone(),
                            )
                            .with_cause(BurnCause::BoundFalsified),
                        );
                    }
                }
                if let Some(ref rb) = ratio_bound_opt {
                    if rb.has_negative_term() {
                        status = HopStatus::Failed;
                        *has_failure = true;
                        detail = format!(
                            "h_coeff good-transcript ratio deficit eps1 cannot be negative: '{}'",
                            rb.format_canonical()
                        );
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_HCOEFF_INVALID_BOUND",
                                OvenVerdict::Burnt,
                                span,
                                detail.clone(),
                            )
                            .with_cause(BurnCause::BoundFalsified),
                        );
                    }
                }

                if let Some(ref exp_b) = explicit_loss {
                    if exp_b.has_negative_term() {
                        status = HopStatus::Failed;
                        *has_failure = true;
                        detail = format!(
                            "h_coeff hop has negative loss '{}'",
                            exp_b.format_canonical()
                        );
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_HCOEFF_INVALID_BOUND",
                                OvenVerdict::Burnt,
                                span,
                                detail.clone(),
                            )
                            .with_cause(BurnCause::BoundFalsified),
                        );
                    } else if exp_b.is_zero() {
                        status = HopStatus::Failed;
                        *has_failure = true;
                        detail = format!(
                            "h_coeff hop '{from_game} ~> {to_game}' cannot claim zero loss without bad-transcript probability"
                        );
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_HCOEFF_MISSING_BAD_BOUND",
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
                                    "h_coeff loss references undeclared assumption 'Adv({})'",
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
                    hop_loss = exp_b.clone();
                } else {
                    // Derive hop_loss from bad + ratio if explicit `| loss:` was omitted.
                    let mut derived = BoundExpr::zero();
                    if let Some(ref bb) = bad_bound_opt {
                        derived.add_assign(bb);
                    }
                    if let Some(ref rb) = ratio_bound_opt {
                        derived.add_assign(rb);
                    }
                    if derived.is_zero() {
                        if !bad_omitted {
                            status = HopStatus::Failed;
                            *has_failure = true;
                            detail = format!(
                                "h_coeff hop '{from_game} ~> {to_game}' requires a positive `| loss: ...` or concrete bad-transcript bound"
                            );
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_HCOEFF_MISSING_BAD_BOUND",
                                    OvenVerdict::Burnt,
                                    span,
                                    detail.clone(),
                                )
                                .with_cause(BurnCause::BoundFalsified),
                            );
                        }
                    } else {
                        hop_loss = derived;
                    }
                }

                // If both bad and ratio bounds are concrete/symbolic, verify (bad + ratio) <= hop_loss.
                if status == HopStatus::Verified {
                    let mut sum_br = BoundExpr::zero();
                    let mut has_br = false;
                    if let Some(ref bb) = bad_bound_opt {
                        sum_br.add_assign(bb);
                        has_br = true;
                    }
                    if let Some(ref rb) = ratio_bound_opt {
                        sum_br.add_assign(rb);
                        has_br = true;
                    }
                    if has_br && !sum_br.is_zero() {
                        let mms = sum_br.check_le(&hop_loss);
                        if !mms.is_empty() {
                            status = HopStatus::Failed;
                            *has_failure = true;
                            detail = format!(
                                "h_coeff bad+ratio bound '{}' exceeds claimed hop loss '{}'",
                                sum_br.format_canonical(),
                                hop_loss.format_canonical()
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

                // Clamp / flag vacuous H-Coefficient bound `eps1 + eps2 >= 1` as weak (`BurntWeak`)
                // using exact arbitrary-precision rational arithmetic (PRF-19).
                let concrete_prob_sum = {
                    let b_part = bad_bound_opt
                        .as_ref()
                        .map(|b| b.exact_constant.clone())
                        .unwrap_or_else(ExactRat::zero);
                    let r_part = ratio_bound_opt
                        .as_ref()
                        .map(|r| r.exact_constant.clone())
                        .unwrap_or_else(ExactRat::zero);
                    let from_parts = b_part.add(&r_part);
                    if hop_loss.exact_constant >= from_parts {
                        hop_loss.exact_constant.clone()
                    } else {
                        from_parts
                    }
                };
                if status == HopStatus::Verified && concrete_prob_sum >= ExactRat::one() {
                    *has_weak = true;
                    hop_loss.clamp_constant_to_one();
                    diags.push(
                        DiagnosticEnvelope::error(
                            "W_HCOEFF_VACUOUS_BOUND",
                            OvenVerdict::BurntWeak,
                            span,
                            format!(
                                "h_coeff bound eps1 + eps2 = {} >= 1 is vacuous (clamped to 1)",
                                concrete_prob_sum.format_exact()
                            ),
                        )
                        .with_cause(BurnCause::WeakBitSecurity)
                        .with_repair("Tighten bad-transcript probability or increase block/key size so Pr[Bad] + eps1 << 1."),
                    );
                }

                if bad_bound_opt.is_none() && !hop_loss.is_zero() {
                    bad_bound_opt = Some(hop_loss.clone());
                }
                if status == HopStatus::Verified {
                    let bad_str = bad_bound_opt
                        .as_ref()
                        .map(BoundExpr::format_canonical)
                        .unwrap_or_else(|| hop_loss.format_canonical());
                    let ratio_str = ratio_bound_opt
                        .as_ref()
                        .map(BoundExpr::format_canonical)
                        .unwrap_or_else(|| "0".to_string());
                    let model_str = if strategy.detail.trim().is_empty() {
                        "h_coeff_transcript".to_string()
                    } else {
                        strategy.detail.trim().to_string()
                    };
                    detail = format!("h_coeff[bad={bad_str}; ratio={ratio_str}; model={model_str}]");
                }
            }
            "indiff" => {
                // Pillar 6.5 — Maurer-Renner-Holenstein Indifferentiability hop (`by indiff`):
                let sim_name = extract_indiff_simulator(strategy, headers);
                let mut lb = BTreeSet::new();
                let mut esc = false;
                for a in &strategy.args {
                    self.check_expr_secret_escape(
                        &a.node,
                        a.span,
                        case_name,
                        corrupted_parties,
                        None,
                        &mut lb,
                        &mut esc,
                        diags,
                    );
                }
                if let Some(ref sname) = sim_name {
                    let sbase = sname.split('(').next().unwrap_or(sname).trim();
                    if let Some((_, sim_body)) = self.simulators.get(sbase) {
                        checked_simulators.insert(sbase.to_string());
                        let mut sim_lb = BTreeSet::new();
                        self.check_stmts_secret_escape(
                            sim_body,
                            &format!("{case_name} / indiff simulator {sbase}"),
                            corrupted_parties,
                            None,
                            &mut sim_lb,
                            &mut esc,
                            diags,
                        );
                    }
                }
                if esc {
                    status = HopStatus::Failed;
                    *has_failure = true;
                    detail = "indifferentiability simulator secret escape detected".to_string();
                }

                if is_unchopped_merkle_damgard(from_game) && is_ideal_ro_target(to_game) {
                    status = HopStatus::Failed;
                    *has_failure = true;
                    detail = format!(
                        "plain un-chopped Merkle-Damgard '{from_game}' is NOT indifferentiable from '{to_game}' (length-extension attack)"
                    );
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_INDIFF_LENGTH_EXTENSION",
                            OvenVerdict::Burnt,
                            span,
                            detail.clone(),
                        )
                        .with_cause(BurnCause::BoundFalsified),
                    );
                }

                if sim_name.is_none() {
                    status = HopStatus::Failed;
                    *has_failure = true;
                    detail = format!(
                        "indiff hop '{from_game} ~> {to_game}' is missing an explicit simulator"
                    );
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_INDIFF_MISSING_SIMULATOR",
                            OvenVerdict::Burnt,
                            span,
                            detail.clone(),
                        )
                        .with_cause(BurnCause::CapabilityGap),
                    );
                }

                if let Some(ref exp_b) = explicit_loss {
                    if exp_b.is_zero() || exp_b.has_negative_term() {
                        status = HopStatus::Failed;
                        *has_failure = true;
                        detail = format!(
                            "indiff hop requires a strictly positive indifferentiability bound, got '{}'",
                            exp_b.format_canonical()
                        );
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_INDIFF_INVALID_LOSS",
                                OvenVerdict::Burnt,
                                span,
                                detail.clone(),
                            )
                            .with_cause(BurnCause::BoundFalsified),
                        );
                    }
                    hop_loss = exp_b.clone();
                } else {
                    status = HopStatus::Failed;
                    *has_failure = true;
                    detail = format!(
                        "indiff hop '{from_game} ~> {to_game}' requires an explicit indifferentiability loss bound"
                    );
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_INDIFF_INVALID_LOSS",
                            OvenVerdict::Burnt,
                            span,
                            detail.clone(),
                        )
                        .with_cause(BurnCause::BoundFalsified),
                    );
                }

                if status == HopStatus::Verified {
                    let sname = sim_name.unwrap_or_else(|| "Sim".to_string());
                    let cap_bits = infer_u64_param_from_strategy(strategy, &["c", "cap", "capacity"], 256);
                    let q_budget = infer_u64_param_from_strategy(strategy, &["q", "queries"], 1);
                    detail = format!("indiff[sim={sname}; q={q_budget}; c={cap_bits}]");
                }
            }
            "agm" | "agm_extract" | "ggm" | "ggm_extract" => {
                // Pillar 6.5 — Algebraic Group Model (`in AGM(G)`) / Generic Group Model (`in GGM(G)`):
                if !self.has_agm_or_ggm_in_scope(headers) {
                    status = HopStatus::Failed;
                    *has_failure = true;
                    detail = format!(
                        "algebraic extraction hop '{from_game} ~> {to_game}' via `{kind}` requires `in AGM(G)` or `in GGM(G)` in theorem threat model"
                    );
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_AGM_REQUIRES_MODEL",
                            OvenVerdict::Burnt,
                            span,
                            detail.clone(),
                        )
                        .with_cause(BurnCause::CapabilityGap)
                        .with_repair("Declare `threat: ... in AGM(G)` (or `in GGM(G)`) on the theorem header."),
                    );
                }

                let cited_assump = strategy
                    .args
                    .first()
                    .map(|a| canonical_assump_name(&format_expr_compact(&a.node)))
                    .filter(|s| !s.is_empty() && !s.contains('=') && s.chars().next().is_some_and(|c| c.is_ascii_alphabetic()))
                    .unwrap_or_default();

                if !cited_assump.is_empty() && !assump_in_cone(&cited_assump, assumption_cone) {
                    // Only enforce if it names a hardness assumption (not a scheme label like `kzg`/`bls`).
                    let low = cited_assump.to_ascii_lowercase();
                    let is_assump_name = matches!(
                        low.split('(').next().unwrap_or(""),
                        "dlog" | "ddh" | "cdh" | "q_sdh" | "qsdh" | "sdh" | "co_cdh" | "bilin_ddh"
                    );
                    if is_assump_name {
                        status = HopStatus::Failed;
                        *has_failure = true;
                        detail = format!(
                            "AGM/GGM hop cites undeclared assumption '{cited_assump}'"
                        );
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
                            "AGM/GGM hop requires a strictly positive extraction/Schwartz-Zippel bound, got '{}'",
                            exp_b.format_canonical()
                        );
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_AGM_INVALID_LOSS",
                                OvenVerdict::Burnt,
                                span,
                                detail.clone(),
                            )
                            .with_cause(BurnCause::BoundFalsified),
                        );
                    }
                    hop_loss = exp_b.clone();
                } else if !cited_assump.is_empty() {
                    hop_loss = BoundExpr::adv(&cited_assump, SymCoeff::constant(1.0));
                } else {
                    hop_loss = parse_bound_str("d / 2^lambda");
                }

                if status == HopStatus::Verified {
                    let bits = infer_u64_param_from_strategy(strategy, &["bits", "order_bits", "group_bits"], 256);
                    let deg = infer_u64_param_from_strategy(strategy, &["deg", "d", "degree"], 1);
                    let inputs = infer_u64_param_from_strategy(strategy, &["inputs", "n"], 1);
                    let scheme = if !cited_assump.is_empty() {
                        cited_assump
                    } else {
                        kind.to_string()
                    };
                    detail = format!("agm[bits={bits}; deg={deg}; inputs={inputs}; scheme={scheme}]");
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
                                hop_loss = parse_bound_ast_with_consts(&rhs.node, scoped_consts);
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
                    // PRF-24: typecheck already emits W_ADMIT_HOP at L2; avoid a duplicate warning here.
                    if self.ir.level != Level::L2 {
                        diags.push(DiagnosticEnvelope::warning(
                            "W_ADMIT_HOP",
                            span,
                            format!(
                                "open admitted hop '{from_game} ~> {to_game}' (PAR-BAKED until discharged)"
                            ),
                        ));
                    }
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

        // RT3-7-1: Universal soundness guard — reject ANY hop (explicit or inferred,
        // including `by hybrid`) whose `hop_loss` contains a negative term, and sanitize
        // the returned loss so a failed negative hop can NEVER cancel another hop's bound!
        if hop_loss.has_negative_term() {
            if status != HopStatus::Failed {
                status = HopStatus::Failed;
                *has_failure = true;
                detail = format!(
                    "hop '{from_game} ~> {to_game}' has negative loss '{}'",
                    hop_loss.format_canonical()
                );
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_LEAN_COST_MISMATCH",
                        OvenVerdict::Burnt,
                        span,
                        detail.clone(),
                    )
                    .with_cause(BurnCause::BoundFalsified),
                );
            }
            hop_loss = BoundExpr::zero();
        }

        // Spec 15 F3 (PRF-11a..j): Any tactic whose precondition was NOT mechanically verified
        // against concrete game IR endpoints (and which did not already trigger a harder error
        // or explicit `admit`) fails closed as an `admit`-equivalent gap!
        if status == HopStatus::Verified && !mechanically_verified {
            status = HopStatus::Admitted;
            let tactic_label = if strategy.args.is_empty() && strategy.detail.trim().is_empty() {
                format!("by {kind} ({from_game} ~> {to_game})")
            } else if !strategy.detail.trim().is_empty() {
                format!("by {kind} ({}) on {from_game} ~> {to_game}", strategy.detail.trim())
            } else {
                let args_s = strategy
                    .args
                    .iter()
                    .map(|a| format_expr_compact(&a.node))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("by {kind} ({args_s}) on {from_game} ~> {to_game}")
            };
            self.record_unchecked_tactic_gap(
                &tactic_label,
                span,
                admit_count,
                has_underbaked,
                diags,
            );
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
                reduction_real_trace,
                reduction_ideal_trace,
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

    fn is_defined_claim_endpoint(&self, expr: &Expr, defined_games: &BTreeSet<String>) -> bool {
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
        target_func: Option<&str>,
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
                    target_func,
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
                        target_func,
                        &mut handler_bound,
                        has_failure,
                        diags,
                    );
                }
                self.check_stmts_secret_escape(
                    body,
                    case_name,
                    corrupted_parties,
                    target_func,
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
                    target_func,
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
        target_func: Option<&str>,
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
                target_func,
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
        target_func: Option<&str>,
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
                    target_func,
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
                    target_func,
                    local_bound,
                    has_failure,
                    diags,
                );
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                local_bound.extend(bound);
            }
            Stmt::Recv { pattern, source, .. } => {
                self.check_expr_secret_escape(
                    &source.node,
                    source.span,
                    case_name,
                    corrupted_parties,
                    target_func,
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
                    target_func,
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
                    target_func,
                    local_bound,
                    has_failure,
                    diags,
                );
            }
            Stmt::Print(exprs) | Stmt::Log(exprs) => {
                for e in exprs {
                    self.check_expr_secret_escape(
                        &e.node,
                        e.span,
                        case_name,
                        corrupted_parties,
                        target_func,
                        local_bound,
                        has_failure,
                        diags,
                    );
                }
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args {
                    self.check_expr_secret_escape(
                        &a.value.node,
                        a.value.span,
                        case_name,
                        corrupted_parties,
                        target_func,
                        local_bound,
                        has_failure,
                        diags,
                    );
                }
            }
            Stmt::Break(Some(e)) => {
                self.check_expr_secret_escape(
                    &e.node,
                    e.span,
                    case_name,
                    corrupted_parties,
                    target_func,
                    local_bound,
                    has_failure,
                    diags,
                );
            }
            Stmt::Return(None) | Stmt::Abort(_) | Stmt::Break(None) | Stmt::Continue => {
                let _ = span;
            }
            Stmt::StepRound { round } => {
                self.check_expr_secret_escape(
                    &round.node,
                    round.span,
                    case_name,
                    corrupted_parties,
                    target_func,
                    local_bound,
                    has_failure,
                    diags,
                );
            }
            Stmt::Time { expr, iters, .. } => {
                self.check_expr_secret_escape(
                    &expr.node,
                    expr.span,
                    case_name,
                    corrupted_parties,
                    target_func,
                    local_bound,
                    has_failure,
                    diags,
                );
                if let Some(it) = iters {
                    self.check_expr_secret_escape(
                        &it.node,
                        it.span,
                        case_name,
                        corrupted_parties,
                        target_func,
                        local_bound,
                        has_failure,
                        diags,
                    );
                }
            }
            Stmt::BigO { target, vary } => {
                self.check_expr_secret_escape(
                    &target.node,
                    target.span,
                    case_name,
                    corrupted_parties,
                    target_func,
                    local_bound,
                    has_failure,
                    diags,
                );
                for (_, v) in vary {
                    self.check_expr_secret_escape(
                        &v.node,
                        v.span,
                        case_name,
                        corrupted_parties,
                        target_func,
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
                    target_func,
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
                    target_func,
                    &mut loop_bound,
                    has_failure,
                    diags,
                );
            }
            Stmt::While {
                cond,
                expected_iters,
                body,
            } => {
                self.check_expr_secret_escape(
                    &cond.node,
                    cond.span,
                    case_name,
                    corrupted_parties,
                    target_func,
                    local_bound,
                    has_failure,
                    diags,
                );
                if let Some(ei) = expected_iters {
                    self.check_expr_secret_escape(
                        &ei.node,
                        ei.span,
                        case_name,
                        corrupted_parties,
                        target_func,
                        local_bound,
                        has_failure,
                        diags,
                    );
                }
                let mut loop_bound = local_bound.clone();
                self.check_stmts_secret_escape(
                    body,
                    case_name,
                    corrupted_parties,
                    target_func,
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
                    target_func,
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
                    target_func,
                    local_bound,
                    has_failure,
                    diags,
                );
                let mut tb = local_bound.clone();
                self.check_stmts_secret_escape(
                    then_branch,
                    case_name,
                    corrupted_parties,
                    target_func,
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
                        target_func,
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
                    target_func,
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
                        target_func,
                        &mut ab,
                        has_failure,
                        diags,
                    );
                }
            }
        }
    }

    fn collect_computational_assumptions_for_claim(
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

    fn is_resolved_assumption(&self, raw: &str) -> bool {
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
    fn register_resolved_notion_assumptions_in_profile(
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

    fn protocol_body(&self, name: &str) -> Option<&'a [Spanned<ProtoStmt>]> {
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
    fn analyze_sim_claim_candidate(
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

    fn collect_sim_claim_cases(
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

    /// Spec 14 PRF-05: Validate a statement inside a `proof:` block for constant
    /// division/remainder by zero (`E_TYPE_MISMATCH`) and calls to undefined functions
    /// (`E_NAME_UNDEFINED`).
    fn validate_proof_stmt(
        &self,
        stmt: &Stmt,
        span: Span,
        local_bound: &BTreeSet<String>,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        match stmt {
            Stmt::Assign { value, .. } => {
                self.validate_proof_expr(&value.node, value.span, local_bound, diags);
            }
            Stmt::Sample { dist, .. } => {
                self.validate_proof_expr(&dist.node, dist.span, local_bound, diags);
            }
            Stmt::Recv { source, .. } => {
                self.validate_proof_expr(&source.node, source.span, local_bound, diags);
            }
            Stmt::Verify { cond, .. }
            | Stmt::Assert { cond, .. }
            | Stmt::Output(cond)
            | Stmt::Yield(cond)
            | Stmt::Expr(cond)
            | Stmt::Send { msg: cond, .. }
            | Stmt::Deliver { msg: cond, .. }
            | Stmt::StepRound { round: cond } => {
                self.validate_proof_expr(&cond.node, cond.span, local_bound, diags);
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                self.validate_proof_expr(&e.node, e.span, local_bound, diags);
            }
            Stmt::Print(exprs) | Stmt::Log(exprs) => {
                for e in exprs {
                    self.validate_proof_expr(&e.node, e.span, local_bound, diags);
                }
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args {
                    self.validate_proof_expr(&a.value.node, a.value.span, local_bound, diags);
                }
            }
            Stmt::For { var, iter, body } => {
                self.validate_proof_expr(&iter.node, iter.span, local_bound, diags);
                let mut loop_bound = local_bound.clone();
                let mut bound = Vec::new();
                collect_pattern_idents(var, &mut bound);
                loop_bound.extend(bound);
                self.validate_proof_stmts(body, &mut loop_bound, diags);
            }
            Stmt::While {
                cond,
                expected_iters,
                body,
            } => {
                self.validate_proof_expr(&cond.node, cond.span, local_bound, diags);
                if let Some(ei) = expected_iters {
                    self.validate_proof_expr(&ei.node, ei.span, local_bound, diags);
                }
                let mut loop_bound = local_bound.clone();
                self.validate_proof_stmts(body, &mut loop_bound, diags);
            }
            Stmt::Loop { body } => {
                let mut loop_bound = local_bound.clone();
                self.validate_proof_stmts(body, &mut loop_bound, diags);
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.validate_proof_expr(&cond.node, cond.span, local_bound, diags);
                let mut tb = local_bound.clone();
                self.validate_proof_stmts(then_branch, &mut tb, diags);
                if let Some(eb) = else_branch {
                    let mut elb = local_bound.clone();
                    self.validate_proof_stmts(eb, &mut elb, diags);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                self.validate_proof_expr(&scrutinee.node, scrutinee.span, local_bound, diags);
                for (pat, arm_body) in arms {
                    let mut ab = local_bound.clone();
                    let mut bound = Vec::new();
                    collect_pattern_idents(pat, &mut bound);
                    ab.extend(bound);
                    self.validate_proof_stmts(arm_body, &mut ab, diags);
                }
            }
            Stmt::Time { expr, iters, .. } => {
                self.validate_proof_expr(&expr.node, expr.span, local_bound, diags);
                if let Some(it) = iters {
                    self.validate_proof_expr(&it.node, it.span, local_bound, diags);
                }
            }
            Stmt::BigO { target, vary } => {
                self.validate_proof_expr(&target.node, target.span, local_bound, diags);
                for (_, v) in vary {
                    self.validate_proof_expr(&v.node, v.span, local_bound, diags);
                }
            }
            Stmt::Return(None) | Stmt::Break(None) | Stmt::Abort(_) | Stmt::Continue => {
                let _ = span;
            }
        }
    }

    fn validate_proof_stmts(
        &self,
        stmts: &[Spanned<Stmt>],
        local_bound: &mut BTreeSet<String>,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        for s in stmts {
            self.validate_proof_stmt(&s.node, s.span, local_bound, diags);
            match &s.node {
                Stmt::Assign { pattern, .. }
                | Stmt::Sample { pattern, .. }
                | Stmt::Recv { pattern, .. } => {
                    let mut bound = Vec::new();
                    collect_pattern_idents(pattern, &mut bound);
                    local_bound.extend(bound);
                }
                _ => {}
            }
        }
    }

    fn validate_proof_expr(
        &self,
        expr: &Expr,
        span: Span,
        local_bound: &BTreeSet<String>,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        match expr {
            Expr::Binary { op, lhs, rhs } => {
                self.validate_proof_expr(&lhs.node, lhs.span, local_bound, diags);
                self.validate_proof_expr(&rhs.node, rhs.span, local_bound, diags);
                if matches!(op, BinOp::Div | BinOp::Mod) && is_const_zero(&rhs.node) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            span,
                            "division or remainder by zero inside proof statement",
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair("Ensure the divisor inside a proof statement is non-zero."),
                    );
                }
            }
            Expr::Call {
                callee,
                using,
                args,
            } => {
                if let Expr::Ident(fn_name) = &callee.node {
                    let resolved = local_bound.contains(fn_name)
                        || self.known_decls.contains(fn_name)
                        || self.declared_callables.contains(fn_name)
                        || is_known_proof_builtin(fn_name);
                    if !resolved {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_NAME_UNDEFINED",
                                OvenVerdict::Raw,
                                callee.span,
                                format!(
                                    "undefined function '{fn_name}' called inside proof statement"
                                ),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair(format!(
                                "Declare '{fn_name}', bind it in scope, or import it from `std.*`."
                            )),
                        );
                    }
                } else {
                    self.validate_proof_expr(&callee.node, callee.span, local_bound, diags);
                }
                for (_, u) in using {
                    self.validate_proof_expr(&u.node, u.span, local_bound, diags);
                }
                for a in args {
                    self.validate_proof_expr(&a.value.node, a.value.span, local_bound, diags);
                }
            }
            Expr::Unary { expr: inner, .. }
            | Expr::InlineSample(inner)
            | Expr::Card(inner)
            | Expr::Prob(inner) => {
                self.validate_proof_expr(&inner.node, inner.span, local_bound, diags);
            }
            Expr::Field { base, .. } => {
                self.validate_proof_expr(&base.node, base.span, local_bound, diags);
            }
            Expr::Index { base, index } => {
                self.validate_proof_expr(&base.node, base.span, local_bound, diags);
                self.validate_proof_expr(&index.node, index.span, local_bound, diags);
            }
            Expr::Slice { base, start, end } => {
                self.validate_proof_expr(&base.node, base.span, local_bound, diags);
                if let Some(s) = start {
                    self.validate_proof_expr(&s.node, s.span, local_bound, diags);
                }
                if let Some(e) = end {
                    self.validate_proof_expr(&e.node, e.span, local_bound, diags);
                }
            }
            Expr::Range { start, end, .. } => {
                self.validate_proof_expr(&start.node, start.span, local_bound, diags);
                self.validate_proof_expr(&end.node, end.span, local_bound, diags);
            }
            Expr::Tuple(items) | Expr::List(items) | Expr::Set(items) => {
                for it in items {
                    self.validate_proof_expr(&it.node, it.span, local_bound, diags);
                }
            }
            Expr::Map(entries) => {
                for (k, v) in entries {
                    self.validate_proof_expr(&k.node, k.span, local_bound, diags);
                    self.validate_proof_expr(&v.node, v.span, local_bound, diags);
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
                self.validate_proof_expr(&iter.node, iter.span, local_bound, diags);
                let mut inner_bound = local_bound.clone();
                let mut bound = Vec::new();
                collect_pattern_idents(var, &mut bound);
                inner_bound.extend(bound);
                self.validate_proof_expr(&elem.node, elem.span, &inner_bound, diags);
                if let Some(f) = filter {
                    self.validate_proof_expr(&f.node, f.span, &inner_bound, diags);
                }
            }
            Expr::Lambda { params, body } => {
                let mut inner_bound = local_bound.clone();
                for p in params {
                    inner_bound.insert(p.name.clone());
                }
                match body {
                    LambdaBody::Expr(e) => {
                        self.validate_proof_expr(&e.node, e.span, &inner_bound, diags);
                    }
                    LambdaBody::Block(stmts) => {
                        self.validate_proof_stmts(stmts, &mut inner_bound, diags);
                    }
                }
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                self.validate_proof_expr(&cond.node, cond.span, local_bound, diags);
                self.validate_proof_expr(&then_expr.node, then_expr.span, local_bound, diags);
                self.validate_proof_expr(&else_expr.node, else_expr.span, local_bound, diags);
            }
            Expr::Realizes { proto, func } => {
                self.validate_proof_expr(&proto.node, proto.span, local_bound, diags);
                self.validate_proof_expr(&func.node, func.span, local_bound, diags);
            }
            Expr::Indiff {
                construction,
                ideal,
                simulator,
            } => {
                self.validate_proof_expr(&construction.node, construction.span, local_bound, diags);
                self.validate_proof_expr(&ideal.node, ideal.span, local_bound, diags);
                if let Some(sim) = simulator {
                    self.validate_proof_expr(&sim.node, sim.span, local_bound, diags);
                }
            }
            _ => {}
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_expr_secret_escape(
        &self,
        expr: &Expr,
        span: Span,
        case_name: &str,
        corrupted_parties: &BTreeSet<String>,
        target_func: Option<&str>,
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
            target_func,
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
        target_func: Option<&str>,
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
                    target_func,
                    local_bound,
                    out,
                );
            }
            // DS:EXT-GW5-120: Allow `|v|` only when the functionality explicitly leaks `|v|`;
            // otherwise recurse into `Card` / `Prob` / `Unary` / `InlineSample`.
            Expr::Card(inner) => {
                if let Expr::Ident(v) = &inner.node {
                    if self.secrets.is_card_leaked_for(target_func, v) {
                        return;
                    }
                }
                self.scan_expr_for_secret_escapes(
                    &inner.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    local_bound,
                    out,
                );
            }
            Expr::Unary { expr: inner, .. }
            | Expr::InlineSample(inner)
            | Expr::Prob(inner) => {
                self.scan_expr_for_secret_escapes(
                    &inner.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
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
                    target_func,
                    local_bound,
                    out,
                );
                self.scan_expr_for_secret_escapes(
                    &rhs.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    local_bound,
                    out,
                );
            }
            Expr::Call { callee, using, args } => {
                self.scan_expr_for_secret_escapes(
                    &callee.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    local_bound,
                    out,
                );
                // DS:EXT-GW5-103: Scan `using` clause expressions for secret escapes.
                for (_, uexpr) in using {
                    self.scan_expr_for_secret_escapes(
                        &uexpr.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                }
                for a in args {
                    self.scan_expr_for_secret_escapes(
                        &a.value.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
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
                    target_func,
                    local_bound,
                    out,
                );
                self.scan_expr_for_secret_escapes(
                    &index.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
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
                    target_func,
                    local_bound,
                    out,
                );
                if let Some(s) = start {
                    self.scan_expr_for_secret_escapes(
                        &s.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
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
                        target_func,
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
                    target_func,
                    local_bound,
                    out,
                );
                self.scan_expr_for_secret_escapes(
                    &end.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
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
                        target_func,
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
                        target_func,
                        local_bound,
                        out,
                    );
                    self.scan_expr_for_secret_escapes(
                        &v.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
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
                    target_func,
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
                    target_func,
                    &inner_bound,
                    out,
                );
                if let Some(f) = filter {
                    self.scan_expr_for_secret_escapes(
                        &f.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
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
                        target_func,
                        &inner_bound,
                        out,
                    ),
                    LambdaBody::Block(stmts) => {
                        // DS:EXT-GW5-96: Exhaustively scan every statement in block-bodied lambdas.
                        self.scan_stmts_for_secret_escapes(
                            stmts,
                            corrupted_parties,
                            honest_secrets,
                            honest_parties,
                            target_func,
                            &mut inner_bound,
                            out,
                        );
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
                    target_func,
                    local_bound,
                    out,
                );
                self.scan_expr_for_secret_escapes(
                    &then_expr.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    local_bound,
                    out,
                );
                self.scan_expr_for_secret_escapes(
                    &else_expr.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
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
                    target_func,
                    local_bound,
                    out,
                );
                self.scan_expr_for_secret_escapes(
                    &func.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    local_bound,
                    out,
                );
            }
            Expr::Indiff {
                construction,
                ideal,
                simulator,
            } => {
                self.scan_expr_for_secret_escapes(
                    &construction.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    local_bound,
                    out,
                );
                self.scan_expr_for_secret_escapes(
                    &ideal.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    local_bound,
                    out,
                );
                if let Some(sim) = simulator {
                    self.scan_expr_for_secret_escapes(
                        &sim.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                }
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

    fn scan_stmts_for_secret_escapes(
        &self,
        stmts: &[Spanned<Stmt>],
        corrupted_parties: &BTreeSet<String>,
        honest_secrets: &BTreeSet<String>,
        honest_parties: &BTreeSet<String>,
        target_func: Option<&str>,
        local_bound: &mut BTreeSet<String>,
        out: &mut Vec<(String, &'static str)>,
    ) {
        for s in stmts {
            match &s.node {
                Stmt::Assign { pattern, value, .. } => {
                    self.scan_expr_for_secret_escapes(
                        &value.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                    let mut bound = Vec::new();
                    collect_pattern_idents(pattern, &mut bound);
                    local_bound.extend(bound);
                }
                Stmt::Sample { pattern, dist } => {
                    self.scan_expr_for_secret_escapes(
                        &dist.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                    let mut bound = Vec::new();
                    collect_pattern_idents(pattern, &mut bound);
                    local_bound.extend(bound);
                }
                Stmt::Recv { pattern, source, .. } => {
                    self.scan_expr_for_secret_escapes(
                        &source.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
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
                | Stmt::Assert { cond: e, .. }
                | Stmt::StepRound { round: e } => {
                    self.scan_expr_for_secret_escapes(
                        &e.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                }
                Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                    self.scan_expr_for_secret_escapes(
                        &e.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                }
                Stmt::Return(None) | Stmt::Abort(_) | Stmt::Break(None) | Stmt::Continue => {}
                Stmt::Print(exprs) | Stmt::Log(exprs) => {
                    for e in exprs {
                        self.scan_expr_for_secret_escapes(
                            &e.node,
                            corrupted_parties,
                            honest_secrets,
                            honest_parties,
                            target_func,
                            local_bound,
                            out,
                        );
                    }
                }
                Stmt::Leak(args) | Stmt::Plot { args } => {
                    for a in args {
                        self.scan_expr_for_secret_escapes(
                            &a.value.node,
                            corrupted_parties,
                            honest_secrets,
                            honest_parties,
                            target_func,
                            local_bound,
                            out,
                        );
                    }
                }
                Stmt::Time { expr, iters, .. } => {
                    self.scan_expr_for_secret_escapes(
                        &expr.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                    if let Some(it) = iters {
                        self.scan_expr_for_secret_escapes(
                            &it.node,
                            corrupted_parties,
                            honest_secrets,
                            honest_parties,
                            target_func,
                            local_bound,
                            out,
                        );
                    }
                }
                Stmt::BigO { target, vary } => {
                    self.scan_expr_for_secret_escapes(
                        &target.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                    for (_, v) in vary {
                        self.scan_expr_for_secret_escapes(
                            &v.node,
                            corrupted_parties,
                            honest_secrets,
                            honest_parties,
                            target_func,
                            local_bound,
                            out,
                        );
                    }
                }
                Stmt::For { var, iter, body } => {
                    self.scan_expr_for_secret_escapes(
                        &iter.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                    let mut loop_bound = local_bound.clone();
                    let mut bound = Vec::new();
                    collect_pattern_idents(var, &mut bound);
                    loop_bound.extend(bound);
                    self.scan_stmts_for_secret_escapes(
                        body,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        &mut loop_bound,
                        out,
                    );
                }
                Stmt::While {
                    cond,
                    expected_iters,
                    body,
                } => {
                    self.scan_expr_for_secret_escapes(
                        &cond.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                    if let Some(ei) = expected_iters {
                        self.scan_expr_for_secret_escapes(
                            &ei.node,
                            corrupted_parties,
                            honest_secrets,
                            honest_parties,
                            target_func,
                            local_bound,
                            out,
                        );
                    }
                    let mut loop_bound = local_bound.clone();
                    self.scan_stmts_for_secret_escapes(
                        body,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        &mut loop_bound,
                        out,
                    );
                }
                Stmt::Loop { body } => {
                    let mut loop_bound = local_bound.clone();
                    self.scan_stmts_for_secret_escapes(
                        body,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        &mut loop_bound,
                        out,
                    );
                }
                Stmt::If {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    self.scan_expr_for_secret_escapes(
                        &cond.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                    let mut tb = local_bound.clone();
                    self.scan_stmts_for_secret_escapes(
                        then_branch,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        &mut tb,
                        out,
                    );
                    if let Some(eb) = else_branch {
                        let mut elb = local_bound.clone();
                        self.scan_stmts_for_secret_escapes(
                            eb,
                            corrupted_parties,
                            honest_secrets,
                            honest_parties,
                            target_func,
                            &mut elb,
                            out,
                        );
                    }
                }
                Stmt::Match { scrutinee, arms } => {
                    self.scan_expr_for_secret_escapes(
                        &scrutinee.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                    for (pat, arm_body) in arms {
                        let mut ab = local_bound.clone();
                        let mut bound = Vec::new();
                        collect_pattern_idents(pat, &mut bound);
                        ab.extend(bound);
                        self.scan_stmts_for_secret_escapes(
                            arm_body,
                            corrupted_parties,
                            honest_secrets,
                            honest_parties,
                            target_func,
                            &mut ab,
                            out,
                        );
                    }
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn validate_claim_shape_exhaustive(
        &self,
        thm_name: &str,
        claim: &Expr,
        span: Span,
        qualify_sim_claim: bool,
        scheme_notion_claim: Option<&SchemeNotionClaimInfo>,
        defined_games: &BTreeSet<String>,
        hops: &[HopVerification],
        hop_is_synthetic: &[bool],
        assumption_cone: &[String],
        claimed_expr: &Option<BoundExpr>,
        summed_bound: &BoundExpr,
        admit_count: &mut usize,
        has_failure: &mut bool,
        has_underbaked: &mut bool,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        match claim {
            Expr::Binary {
                op: BinOp::Indist | BinOp::IndistComp | BinOp::IndistStat | BinOp::IndistPerf,
                ..
            } => {}
            Expr::Binary {
                op: BinOp::IsNotion,
                lhs,
                rhs,
            } => {
                // DS:EXT-GW5-194: Require a verified/deferred scheme-notion claim matching `S is N`.
                let sname = endpoint_model_name(&lhs.node);
                let nname = format_expr_compact(&rhs.node).trim().to_string();
                let matched = scheme_notion_claim.is_some_and(|info| {
                    info.scheme_name == sname && info.notion_name == nname
                });
                if !matched && !*has_failure {
                    *has_underbaked = true;
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_UNCHECKED_CLAIM",
                            OvenVerdict::Underbaked,
                            span,
                            format!(
                                "scheme-notion claim '{sname} is {nname}' in '{thm_name}' is not backed by a matching scheme-notion reduction or hybrid proof"
                            ),
                        )
                        .with_cause(BurnCause::CapabilityGap)
                        .with_repair(format!(
                            "Prove '{sname} is {nname}' using `by reduce <Assump> using <Reduction>` (or functor hybrid proof), not unrelated game hops."
                        )),
                    );
                }
            }
            Expr::Realizes { .. } => {
                if !qualify_sim_claim && !*has_failure {
                    self.record_unchecked_tactic_gap(
                        "claim `realizes`",
                        span,
                        admit_count,
                        has_underbaked,
                        diags,
                    );
                }
            }
            Expr::Indiff { .. } => {
                if !*has_failure {
                    self.record_unchecked_tactic_gap(
                        "claim `indiff`",
                        span,
                        admit_count,
                        has_underbaked,
                        diags,
                    );
                }
            }
            Expr::Binary { op: BinOp::And, .. } => {
                // DS:EXT-GW5-154: Recursively validate every conjunct in a conjunction claim.
                let mut conjuncts = Vec::new();
                collect_claim_conjuncts(claim, &mut conjuncts);
                for conj in conjuncts {
                    match conj {
                        Expr::Binary {
                            op:
                                op @ (BinOp::Indist
                                | BinOp::IndistComp
                                | BinOp::IndistStat
                                | BinOp::IndistPerf),
                            lhs,
                            rhs,
                        } => {
                            let l = format_expr_compact(&lhs.node).trim().to_string();
                            let r = format_expr_compact(&rhs.node).trim().to_string();
                            let endpoints_defined =
                                self.is_defined_claim_endpoint(&lhs.node, defined_games)
                                    && self.is_defined_claim_endpoint(&rhs.node, defined_games);
                            let op_ok = match op {
                                BinOp::IndistPerf => {
                                    claimed_expr.as_ref().is_none_or(BoundExpr::is_zero)
                                        && summed_bound.is_zero()
                                        && self
                                            .collect_computational_assumptions_for_claim(
                                                assumption_cone,
                                                conj,
                                            )
                                            .is_empty()
                                }
                                BinOp::IndistStat => {
                                    claimed_expr
                                        .as_ref()
                                        .is_none_or(|b| b.adv_terms.is_empty())
                                        && summed_bound.adv_terms.is_empty()
                                        && self
                                            .collect_computational_assumptions_for_claim(
                                                assumption_cone,
                                                conj,
                                            )
                                            .is_empty()
                                }
                                _ => true,
                            };
                            let proved_by_chain =
                                hops_connect_endpoints(hops, hop_is_synthetic, &l, &r);
                            if (!endpoints_defined || !op_ok || !proved_by_chain) && !*has_failure {
                                *has_underbaked = true;
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_PROVER_UNCHECKED_CLAIM",
                                        OvenVerdict::Underbaked,
                                        span,
                                        format!(
                                            "conjunct '{}' in compound claim of '{thm_name}' is not proved (endpoints_defined={endpoints_defined}, op_ok={op_ok}, proved_by_chain={proved_by_chain})",
                                            format_expr_compact(conj)
                                        ),
                                    )
                                    .with_cause(BurnCause::CapabilityGap)
                                    .with_repair("Split compound `and` claims into separate theorems, each with its own complete proof chain."),
                                );
                            }
                        }
                        Expr::Binary {
                            op: BinOp::IsNotion,
                            ..
                        }
                        | Expr::Realizes { .. }
                        | Expr::Indiff { .. } => {
                            self.validate_claim_shape_exhaustive(
                                thm_name,
                                conj,
                                span,
                                qualify_sim_claim,
                                scheme_notion_claim,
                                defined_games,
                                hops,
                                hop_is_synthetic,
                                assumption_cone,
                                claimed_expr,
                                summed_bound,
                                admit_count,
                                has_failure,
                                has_underbaked,
                                diags,
                            );
                        }
                        other => {
                            if !*has_failure {
                                *has_underbaked = true;
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_PROVER_UNCHECKED_CLAIM",
                                        OvenVerdict::Underbaked,
                                        span,
                                        format!(
                                            "unsupported conjunct '{}' in compound claim of '{thm_name}'",
                                            format_expr_compact(other)
                                        ),
                                    )
                                    .with_cause(BurnCause::CapabilityGap)
                                    .with_repair("Replace with supported single-relation claims (`===`, `~=_s`, `~=_c`, `S is N`, `P realizes F`)."),
                                );
                            }
                        }
                    }
                }
            }
            Expr::Binary {
                op:
                    BinOp::Pow
                    | BinOp::Mul
                    | BinOp::Div
                    | BinOp::Mod
                    | BinOp::ClMul
                    | BinOp::Add
                    | BinOp::Sub
                    | BinOp::RotL
                    | BinOp::RotR
                    | BinOp::Shl
                    | BinOp::Shr
                    | BinOp::Concat
                    | BinOp::Inter
                    | BinOp::Union
                    | BinOp::BitAnd
                    | BinOp::Xor
                    | BinOp::BitOr
                    | BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
                    | BinOp::In
                    | BinOp::Or
                    | BinOp::Implies
                    | BinOp::Iff
                    | BinOp::Tensor
                    | BinOp::After,
                ..
            }
            | Expr::Int(_)
            | Expr::BigInt(_)
            | Expr::Float(_)
            | Expr::Bool(_)
            | Expr::Str(_)
            | Expr::Bits { .. }
            | Expr::HexBytes(_)
            | Expr::Ident(_)
            | Expr::Unary { .. }
            | Expr::Call { .. }
            | Expr::Field { .. }
            | Expr::Index { .. }
            | Expr::Slice { .. }
            | Expr::Range { .. }
            | Expr::Tuple(_)
            | Expr::List(_)
            | Expr::Set(_)
            | Expr::Map(_)
            | Expr::ListComp { .. }
            | Expr::SetComp { .. }
            | Expr::Lambda { .. }
            | Expr::InlineSample(_)
            | Expr::Card(_)
            | Expr::IfExpr { .. }
            | Expr::Prob(_) => {
                let _ = has_failure;
                *has_underbaked = true;
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_UNCHECKED_CLAIM",
                        OvenVerdict::Underbaked,
                        span,
                        format!(
                            "unsupported claim shape '{}' in '{thm_name}' (fail-closed)",
                            format_expr_compact(claim)
                        ),
                    )
                    .with_cause(BurnCause::CapabilityGap)
                    .with_repair("Use a supported claim form (`L === R`, `L ~=_s R`, `L ~=_c R`, `S is N`, `P realizes F`), or split compound claims into separate theorems."),
                );
            }
        }
    }
}

fn real_protocol_name(game_ref: &str) -> Option<String> {
    let t = game_ref.trim();
    let inner = t
        .strip_prefix("Real(")
        .and_then(|r| r.strip_suffix(')'))
        .unwrap_or(t)
        .trim();
    // Only treat protocol-style references (not local game identifiers with generic names).
    if inner.is_empty() || inner == "Real" || inner == "Start" || inner == "Goal" {
        return None;
    }
    Some(inner.split('(').next().unwrap_or(inner).trim().to_string())
}

fn collect_value_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Unary { expr, .. }
        | Expr::Field { base: expr, .. }
        | Expr::Card(expr)
        | Expr::Prob(expr)
        | Expr::InlineSample(expr) => collect_value_idents(&expr.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_value_idents(&lhs.node, out);
            collect_value_idents(&rhs.node, out);
        }
        Expr::Call { args, .. } => {
            for a in args {
                collect_value_idents(&a.value.node, out);
            }
        }
        Expr::Index { base, index } => {
            collect_value_idents(&base.node, out);
            collect_value_idents(&index.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_value_idents(&x.node, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_value_idents(&cond.node, out);
            collect_value_idents(&then_expr.node, out);
            collect_value_idents(&else_expr.node, out);
        }
        Expr::Range { start, end, .. } => {
            collect_value_idents(&start.node, out);
            collect_value_idents(&end.node, out);
        }
        Expr::Realizes { proto, func } => {
            collect_value_idents(&proto.node, out);
            collect_value_idents(&func.node, out);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            collect_value_idents(&construction.node, out);
            collect_value_idents(&ideal.node, out);
            if let Some(s) = simulator {
                collect_value_idents(&s.node, out);
            }
        }
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_)
        | Expr::Lambda { .. } => {}
        _ => {}
    }
}

fn expr_head_name(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(s) => Some(s.clone()),
        Expr::Field { base, field } => {
            expr_head_name(&base.node).map(|b| format!("{b}.{field}"))
        }
        Expr::Call { callee, .. } => expr_head_name(&callee.node),
        Expr::Index { base, .. } => expr_head_name(&base.node),
        _ => None,
    }
}

fn is_uniform_sample_dist_expr(expr: &Expr) -> bool {
    let Some(head) = expr_head_name(expr) else {
        return false;
    };
    let head = head.rsplit('.').next().unwrap_or(&head);
    head.starts_with("Bits")
        || head.starts_with("BitVec")
        || head.starts_with("Z_")
        || head.starts_with("Zq")
        || head.starts_with("ZMod")
        || head.starts_with("F_")
        || head.starts_with("uniform")
        || head.starts_with("Byte")
        || head.starts_with("Bytes")
        || head.starts_with("Alpha26")
}

fn bits_width_from_dist_expr(expr: &Expr) -> Option<u64> {
    match expr {
        Expr::Call { callee, args, .. } => {
            let name = format_expr_compact(&callee.node);
            if matches!(name.as_str(), "Bits" | "BitVec" | "bits") {
                if let Some(a) = args.first()
                    && let Expr::Int(n) = &a.value.node
                    && *n > 0
                {
                    return u64::try_from(*n).ok();
                }
            }
            if name == "uniform" {
                return args.first().and_then(|a| bits_width_from_dist_expr(&a.value.node));
            }
            None
        }
        _ => None,
    }
}

fn expr_bit_width(expr: &Expr, widths: &BTreeMap<String, Option<u64>>) -> Option<u64> {
    match expr {
        Expr::Bits { width: Some(w), .. } if *w > 0 => Some(*w as u64),
        Expr::Ident(s) => widths.get(s).copied().flatten(),
        Expr::Binary { op, lhs, rhs } if matches!(op, BinOp::Xor | BinOp::BitAnd | BinOp::BitOr) => {
            let l = expr_bit_width(&lhs.node, widths);
            let r = expr_bit_width(&rhs.node, widths);
            match (l, r) {
                (Some(a), Some(b)) if a == b => Some(a),
                (Some(a), None) | (None, Some(a)) => Some(a),
                _ => None,
            }
        }
        Expr::Call { callee, args, .. } => {
            let name = format_expr_compact(&callee.node);
            if matches!(name.as_str(), "xor_bytes" | "xor") {
                let w = args.iter().filter_map(|a| expr_bit_width(&a.value.node, widths)).collect::<Vec<_>>();
                if let Some(first) = w.first().copied() {
                    if w.iter().all(|x| *x == first) { Some(first) } else { None }
                } else { None }
            } else {
                None
            }
        }
        _ => None,
    }
}

fn collect_protocol_mask_facts_stmt(
    stmt: &Stmt,
    samples: &mut Vec<(String, Expr)>,
    assigns: &mut Vec<(String, Expr)>,
    sends: &mut Vec<Expr>,
) {
    match stmt {
        Stmt::Sample { pattern, dist } => {
            if let Pattern::Ident(name) = pattern {
                samples.push((name.clone(), dist.node.clone()));
            }
        }
        Stmt::Assign {
            pattern: Pattern::Ident(name),
            value,
            ..
        } => assigns.push((name.clone(), value.node.clone())),
        Stmt::Send { msg, .. } | Stmt::Output(msg) | Stmt::Deliver { msg, .. } | Stmt::Yield(msg) => {
            sends.push(msg.node.clone());
        }
        Stmt::If {
            then_branch,
            else_branch,
            ..
        } => {
            for s in then_branch {
                collect_protocol_mask_facts_stmt(&s.node, samples, assigns, sends);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_protocol_mask_facts_stmt(&s.node, samples, assigns, sends);
                }
            }
        }
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            for s in body {
                collect_protocol_mask_facts_stmt(&s.node, samples, assigns, sends);
            }
        }
        Stmt::Match { arms, .. } => {
            for (_, body) in arms {
                for s in body {
                    collect_protocol_mask_facts_stmt(&s.node, samples, assigns, sends);
                }
            }
        }
        _ => {}
    }
}

fn collect_protocol_mask_facts_proto(
    stmts: &[Spanned<ProtoStmt>],
    samples: &mut Vec<(String, Expr)>,
    assigns: &mut Vec<(String, Expr)>,
    sends: &mut Vec<Expr>,
) {
    for ps in stmts {
        match &ps.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::Phase { body, .. }
            | ProtoStmt::LoopRound { body, .. } => {
                collect_protocol_mask_facts_proto(body, samples, assigns, sends);
            }
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for st in body {
                    collect_protocol_mask_facts_stmt(&st.node, samples, assigns, sends);
                }
            }
            ProtoStmt::SendArrow { msg, .. } => sends.push(msg.node.clone()),
            ProtoStmt::Stmt(stmt) => {
                collect_protocol_mask_facts_stmt(stmt, samples, assigns, sends)
            }
            ProtoStmt::State(_) => {}
        }
    }
}

fn protocol_otp_mask_precondition(body: &[Spanned<ProtoStmt>]) -> Result<(), String> {
    let mut samples = Vec::new();
    let mut assigns = Vec::new();
    let mut sends = Vec::new();
    collect_protocol_mask_facts_proto(body, &mut samples, &mut assigns, &mut sends);

    let mut widths: BTreeMap<String, Option<u64>> = BTreeMap::new();
    let mut mask_vars: BTreeMap<String, Option<u64>> = BTreeMap::new();
    for (name, dist) in &samples {
        if is_uniform_sample_dist_expr(dist) {
            let w = bits_width_from_dist_expr(dist);
            widths.insert(name.clone(), w);
            mask_vars.insert(name.clone(), w);
        }
    }
    if mask_vars.is_empty() {
        return Err("no uniform sampled mask variable found in protocol".to_string());
    }

    // Propagate widths and mask dependence through pure assignments.
    for _ in 0..assigns.len().max(1) {
        let mut changed = false;
        for (lhs, rhs) in &assigns {
            let w = expr_bit_width(rhs, &widths);
            if widths.get(lhs).copied().flatten().is_none() && w.is_some() {
                widths.insert(lhs.clone(), w);
                changed = true;
            }
            let mut ids = BTreeSet::new();
            collect_value_idents(rhs, &mut ids);
            if ids.iter().any(|id| mask_vars.contains_key(id)) {
                let old = mask_vars.get(lhs).copied();
                if !mask_vars.contains_key(lhs) {
                    // Propagate mask width when the rhs is a mask-derived expression.
                    let mask_width = ids
                        .iter()
                        .find_map(|id| mask_vars.get(id).copied().flatten())
                        .or(w);
                    mask_vars.insert(lhs.clone(), mask_width);
                    changed = true;
                } else if old.is_none() && w.is_some() {
                    mask_vars.insert(lhs.clone(), w);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    let mut mask_reaches_output = false;
    let mut combined_with_message = false;
    let mut width_violation: Option<(u64, u64)> = None;

    let mut inspect_expr = |expr: &Expr, is_sent: bool| {
        let mut ids = BTreeSet::new();
        collect_value_idents(expr, &mut ids);
        let mask_ids: Vec<String> = ids
            .iter()
            .filter(|id| mask_vars.contains_key(*id))
            .cloned()
            .collect();
        if mask_ids.is_empty() {
            return;
        }
        let nonmask_ids: Vec<String> = ids
            .iter()
            .filter(|id| !mask_vars.contains_key(*id))
            .cloned()
            .collect();
        if !nonmask_ids.is_empty() {
            combined_with_message = true;
            let msg_width = nonmask_ids
                .iter()
                .find_map(|id| widths.get(id).copied().flatten())
                .or_else(|| expr_bit_width(expr, &widths));
            let mask_width = mask_ids
                .iter()
                .find_map(|id| mask_vars.get(id).copied().flatten())
                .or_else(|| expr_bit_width(expr, &widths));
            if let (Some(pw), Some(mw)) = (mask_width, msg_width) {
                if pw < mw {
                    width_violation = Some((pw, mw));
                }
            }
        }
        if is_sent {
            mask_reaches_output = true;
        }
    };

    for (_, rhs) in &assigns {
        inspect_expr(rhs, false);
    }
    for msg in &sends {
        inspect_expr(msg, true);
    }

    if let Some((pw, mw)) = width_violation {
        return Err(format!(
            "mask width {pw} is smaller than message width {mw} (OTP requires key width >= message width)"
        ));
    }
    if !mask_reaches_output {
        return Err("sampled mask does not flow into any sent/output ciphertext".to_string());
    }
    if !combined_with_message {
        return Err("sampled mask is never combined with a message value".to_string());
    }
    Ok(())
}

/// Compile high-level algebraic/distributional `.oven` rewrite tactic names into concrete
/// `CryptoLang` s-expression equivalence obligations that MUST be proved & replayed by `proofoven-rewrite`.
fn algebraic_obligation_for_hint(hint: &str) -> Option<(&'static str, &'static str)> {
    match hint {
        "group_exp_comm" => Some(("(gmul (gexp g a) (gexp g b))", "(gexp g (add b a))")),
        "elgamal_hom_correct" => Some(("(gmul (gexp g a) (gexp g b))", "(gexp g (add a b))")),
        "bijective_reparam" => Some((
            "(sample r $zq$17 (gexp g$grp$17 (add r x$t$z$17)))",
            "(sample r $zq$17 (gexp g$grp$17 r))",
        )),
        "otp_perfect" => Some((
            "(sample k $bits$128 (xor k m$t$b$128))",
            "(sample k $bits$128 k)",
        )),
        "shamir_blind" | "shamir_perfect" | "vigenere_otp" => Some((
            "(sample k $zq$17 (add k m$t$z$17))",
            "(sample k $zq$17 k)",
        )),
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

fn find_prob_card_weight(expr: &Expr, span: Span) -> Option<(&'static str, Span)> {
    match expr {
        Expr::Prob(inner) => Some(("Pr[...]", inner.span)),
        Expr::Card(inner) => Some(("|...|", inner.span)),
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) => {
            find_prob_card_weight(&expr.node, expr.span)
        }
        Expr::Binary { lhs, rhs, .. } => {
            find_prob_card_weight(&lhs.node, lhs.span)
                .or_else(|| find_prob_card_weight(&rhs.node, rhs.span))
        }
        Expr::Call { callee, using, args } => find_prob_card_weight(&callee.node, callee.span)
            .or_else(|| {
                using
                    .iter()
                    .find_map(|(_, e)| find_prob_card_weight(&e.node, e.span))
            })
            .or_else(|| {
                args.iter()
                    .find_map(|a| find_prob_card_weight(&a.value.node, a.value.span))
            }),
        Expr::Field { base, .. } => find_prob_card_weight(&base.node, base.span),
        Expr::Index { base, index } => find_prob_card_weight(&base.node, base.span)
            .or_else(|| find_prob_card_weight(&index.node, index.span)),
        Expr::Slice { base, start, end } => find_prob_card_weight(&base.node, base.span)
            .or_else(|| {
                start
                    .as_ref()
                    .and_then(|e| find_prob_card_weight(&e.node, e.span))
            })
            .or_else(|| {
                end.as_ref()
                    .and_then(|e| find_prob_card_weight(&e.node, e.span))
            }),
        Expr::Range { start, end, .. } => find_prob_card_weight(&start.node, start.span)
            .or_else(|| find_prob_card_weight(&end.node, end.span)),
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().find_map(|e| find_prob_card_weight(&e.node, e.span))
        }
        Expr::Map(xs) => xs.iter().find_map(|(k, v)| {
            find_prob_card_weight(&k.node, k.span)
                .or_else(|| find_prob_card_weight(&v.node, v.span))
        }),
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => find_prob_card_weight(&elem.node, elem.span)
            .or_else(|| find_prob_card_weight(&iter.node, iter.span))
            .or_else(|| {
                filter
                    .as_ref()
                    .and_then(|f| find_prob_card_weight(&f.node, f.span))
            }),
        Expr::Lambda { body, .. } => match body {
            LambdaBody::Expr(e) => find_prob_card_weight(&e.node, e.span),
            LambdaBody::Block(stmts) => stmts.iter().find_map(|st| match &st.node {
                Stmt::Assign { value, .. } => find_prob_card_weight(&value.node, value.span),
                Stmt::Sample { dist, .. } => find_prob_card_weight(&dist.node, dist.span),
                Stmt::Return(Some(e)) | Stmt::Expr(e) | Stmt::Yield(e) | Stmt::Output(e) => {
                    find_prob_card_weight(&e.node, e.span)
                }
                _ => None,
            }),
        },
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => find_prob_card_weight(&cond.node, cond.span)
            .or_else(|| find_prob_card_weight(&then_expr.node, then_expr.span))
            .or_else(|| find_prob_card_weight(&else_expr.node, else_expr.span)),
        Expr::Realizes { proto, func } => find_prob_card_weight(&proto.node, proto.span)
            .or_else(|| find_prob_card_weight(&func.node, func.span)),
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => find_prob_card_weight(&construction.node, construction.span)
            .or_else(|| find_prob_card_weight(&ideal.node, ideal.span))
            .or_else(|| {
                simulator
                    .as_ref()
                    .and_then(|s| find_prob_card_weight(&s.node, s.span))
            }),
        _ => {
            let _ = span;
            None
        }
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
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            collect_expr_idents(&construction.node, out);
            collect_expr_idents(&ideal.node, out);
            if let Some(sim) = simulator {
                collect_expr_idents(&sim.node, out);
            }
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
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            out.insert(format_expr_compact(&construction.node));
            out.insert(format_expr_compact(&ideal.node));
            collect_claim_anchors(&construction.node, out);
            collect_claim_anchors(&ideal.node, out);
            if let Some(sim) = simulator {
                out.insert(format_expr_compact(&sim.node));
                collect_claim_anchors(&sim.node, out);
            }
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

fn collect_decls_with_scope<'a>(
    items: &'a [Spanned<TopDecl>],
    scope: &[String],
    out: &mut Vec<&'a Spanned<TopDecl>>,
    scopes: &mut Vec<String>,
) {
    let scope_str = scope.join(".");
    for item in items {
        out.push(item);
        scopes.push(scope_str.clone());
        match &item.node {
            TopDecl::Module { name, body, .. } => {
                let mut next = scope.to_vec();
                next.push(name.clone());
                collect_decls_with_scope(body, &next, out, scopes);
            }
            TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                collect_decls_with_scope(body, scope, out, scopes);
            }
            _ => {}
        }
    }
}

fn collect_qualified_games(
    items: &[Spanned<TopDecl>],
    scope: &[String],
    out: &mut BTreeMap<String, ResolvedGame>,
) {
    for item in items {
        if let TopDecl::Module { name, body, .. } = &item.node {
            let mut next = scope.to_vec();
            next.push(name.clone());
            let mut mod_decls = Vec::new();
            collect_decls(body, &mut mod_decls);
            let resolved = collect_resolved_games(&mod_decls);
            let prefix = next.join(".");
            for (gname, rg) in resolved {
                out.insert(format!("{prefix}.{gname}"), rg);
            }
            collect_qualified_games(body, &next, out);
        }
    }
}

fn collect_consts_from_decls(decls: &[&Spanned<TopDecl>]) -> BTreeMap<String, Expr> {
    let mut out = BTreeMap::new();
    for d in decls {
        if let TopDecl::Const { name, value, .. } = &d.node {
            out.insert(name.clone(), value.node.clone());
        }
    }
    out
}

fn scoped_key(scope: &str, name: &str) -> String {
    if scope.is_empty() {
        name.to_string()
    } else {
        format!("{scope}::{name}")
    }
}

fn endpoint_model_name(expr: &Expr) -> String {
    let s = format_expr_compact(expr);
    s.split('(').next().unwrap_or(&s).trim().to_string()
}

fn is_egraph_saturation_without_refutation(reason: &str) -> bool {
    let low = reason.to_ascii_lowercase();
    !low.contains("side-condition rejected")
        && !low.contains("counterexample")
        && !low.contains("replay failed")
        && ((low.contains("e-graph saturated") && low.contains("without proving equivalence"))
            || low.contains("rewrite budget exhausted"))
}

fn is_trivial_const_expr(expr: &Expr, const_vars: &BTreeSet<String>) -> bool {
    match expr {
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Bits { .. }
        | Expr::Str(_)
        | Expr::HexBytes(_) => true,
        Expr::Ident(id) => const_vars.contains(id),
        Expr::Unary { expr: inner, .. } => is_trivial_const_expr(&inner.node, const_vars),
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().all(|x| is_trivial_const_expr(&x.node, const_vars))
        }
        _ => false,
    }
}

fn stmts_are_non_trivial(stmts: &[Spanned<Stmt>]) -> bool {
    let mut const_vars = BTreeSet::new();
    for st in stmts {
        match &st.node {
            Stmt::Return(None) => {}
            Stmt::Return(Some(e)) => {
                if !is_trivial_const_expr(&e.node, &const_vars) {
                    return true;
                }
            }
            Stmt::Assign {
                pattern: Pattern::Ident(v),
                value,
                ..
            } => {
                if is_trivial_const_expr(&value.node, &const_vars) {
                    const_vars.insert(v.clone());
                } else {
                    return true;
                }
            }
            Stmt::Expr(e) => {
                if !is_trivial_const_expr(&e.node, &const_vars) {
                    return true;
                }
            }
            _ => return true,
        }
    }
    false
}

fn extract_primary_reduction_method<'a>(
    methods: &'a [Spanned<TopDecl>],
) -> Option<(&'a [Param], &'a [Spanned<Stmt>])> {
    let mut fn_methods: Vec<(&'a str, &'a [Param], &'a [Spanned<Stmt>])> = Vec::new();
    for m in methods {
        if let TopDecl::Fn {
            name, params, body, ..
        } = &m.node
        {
            if body.is_empty() {
                continue;
            }
            fn_methods.push((name.as_str(), params.as_slice(), body.as_slice()));
        }
    }
    if let Some((_, params, body)) = fn_methods
        .iter()
        .find(|(n, _, _)| matches!(*n, "distinguish" | "identify" | "solve" | "run"))
    {
        return Some((*params, *body));
    }
    // Only fall back to an arbitrarily named method when it is the sole reduction method;
    // multi-method forwarding reductions (`choose()` + `guess(c)`) are NOT single-body games.
    if fn_methods.len() == 1 {
        let (_, params, body) = fn_methods[0];
        return Some((params, body));
    }
    None
}

fn collect_claim_conjuncts<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Binary {
        op: BinOp::And,
        lhs,
        rhs,
    } = expr
    {
        collect_claim_conjuncts(&lhs.node, out);
        collect_claim_conjuncts(&rhs.node, out);
    } else {
        out.push(expr);
    }
}

fn hops_connect_endpoints(
    hops: &[HopVerification],
    hop_is_synthetic: &[bool],
    lhs: &str,
    rhs: &str,
) -> bool {
    let explicit: Vec<&HopVerification> = hops
        .iter()
        .enumerate()
        .filter(|(i, _)| {
            !hop_is_synthetic.get(*i).copied().unwrap_or(false)
                && matches!(hops[*i].status, HopStatus::Verified | HopStatus::Inconclusive)
        })
        .map(|(_, h)| h)
        .collect();
    if explicit.is_empty() {
        return false;
    }
    // Check reachability across explicit non-failed hops (both directions for symmetric indistinguishability).
    let mut visited = BTreeSet::new();
    let mut stack = vec![lhs.to_string()];
    while let Some(cur) = stack.pop() {
        if cur == rhs {
            return true;
        }
        if !visited.insert(cur.clone()) {
            continue;
        }
        for h in &explicit {
            if h.from_game == cur && !visited.contains(&h.to_game) {
                stack.push(h.to_game.clone());
            } else if h.to_game == cur && !visited.contains(&h.from_game) {
                stack.push(h.from_game.clone());
            }
        }
    }
    false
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

fn is_const_zero(expr: &Expr) -> bool {
    match expr {
        Expr::Int(0) => true,
        Expr::BigInt(s) => s.trim() == "0",
        Expr::Float(x) => *x == 0.0,
        Expr::Unary {
            op: UnaryOp::Neg,
            expr,
        } => is_const_zero(&expr.node),
        _ => false,
    }
}

fn is_known_proof_builtin(name: &str) -> bool {
    matches!(
        name,
        // Proof & game DSL combinators / cryptographic oracles
        "Real"
            | "Ideal"
            | "Sim"
            | "Extract"
            | "Prove"
            | "ZKP"
            | "Adv"
            | "Pr"
            | "LazyRO"
            | "H"
            | "RO"
            | "ROM"
            | "RandomOracle"
            | "Enc"
            | "Dec"
            | "Sign"
            | "Verify"
            | "KeyGen"
            | "Mac"
            | "MAC"
            | "Hash"
            | "KDF"
            | "PRF"
            | "PRP"
            | "PRG"
            | "Commit"
            | "Open"
            | "Gen"
            | "Eval"
            | "Setup"
            | "Sample"
            | "Uniform"
            | "uniform"
            // Standard primitives & algebraic constructors
            | "SHA256"
            | "SHA3_256"
            | "BLAKE3"
            | "HMAC_SHA256"
            | "Poseidon2"
            | "Ascon"
            | "SPECK"
            | "AES128"
            | "AES_GCM"
            | "AES_CTR"
            | "AES_CFB"
            | "AES_OFB"
            | "AES_CMAC"
            | "ChaCha20"
            | "ChaCha20_Poly1305"
            | "ElGamal"
            | "Paillier"
            | "Rabin"
            | "GoldwasserMicali"
            | "RSA_OAEP"
            | "RSA_PSS"
            | "MLKEM"
            | "Shamir"
            | "SigmaBullets"
            | "FROST"
            | "IPFE"
            | "ABE"
            | "PuncturedPRF"
            | "BroadcastEnc"
            | "TraitorTracing"
            | "PathORAM"
            | "AdaptorSig"
            | "VDF"
            | "TLP"
            | "PQ_TLP"
            | "LatticeTLP"
            | "iO"
            | "PrimeOrderGroup"
            | "Curve"
            | "Ristretto255"
            | "P256"
            | "P384"
            | "BLS12_381"
            | "Z_p"
            | "Z_q"
            | "Z_26"
            | "F_p"
            | "GF"
            | "Matrix"
            | "Lattice"
            | "Domain"
            | "Elem"
            | "Set"
            | "Byte"
            | "Bits"
            | "Hex"
            | "Utf8"
            | "Int"
            | "Nat"
            | "Bool"
            // Core stdlib functions & constructors
            | "len"
            | "abs"
            | "min"
            | "max"
            | "xor_bytes"
            | "bytes"
            | "int"
            | "float"
            | "str"
            | "bool"
            | "pow"
            | "mod_pow"
            | "mod_inv"
            | "gcd"
            | "egcd"
            | "crt"
            | "assert"
            | "abort"
            | "print"
            | "log"
            | "push"
            | "append"
            | "range"
            | "set"
            | "list"
            | "map"
            | "keys"
            | "values"
            | "contains"
            | "filter"
            | "fold"
            | "zip"
            | "enumerate"
            | "chunks"
            | "flatten"
            | "count"
            | "sum"
            | "prod"
            | "floor"
            | "ceil"
            | "sqrt"
            | "log2"
            | "exp"
            | "choose"
            | "entropy"
            | "hist"
            | "bernoulli"
            | "cbd"
            | "discrete_gauss"
            | "from_bits"
            | "to_bits"
            | "from_bytes_be"
            | "from_bytes_le"
            | "to_bytes_be"
            | "to_bytes_le"
            | "gf_mul"
            | "det"
            | "find_generator"
            | "goldreich_levin_bit"
            | "batch_ec_mul"
            | "empty_set"
            | "diff"
            | "union"
            | "inter"
            | "Some"
            | "None"
            | "Ok"
            | "Err"
    )
}

/// Canonical registry of standard cryptographic assumptions (`Spec 14 PRF-06`),
/// shared with `proofoven-ir` static protocol header validation (PRO-03).
fn is_known_std_assumption(base: &str) -> bool {
    proofoven_ir::assumptions::is_known_std_assumption(base)
}

fn split_assump_base_and_params(raw: &str) -> (&str, Option<Vec<String>>) {
    let trimmed = raw.trim();
    if let Some(open) = trimmed.find('(') {
        let base = trimmed[..open].trim();
        let rest = trimmed[open + 1..].trim();
        let inner = rest.strip_suffix(')').unwrap_or(rest).trim();
        let mut params = Vec::new();
        if !inner.is_empty() {
            let mut depth = 0usize;
            let mut cur = String::new();
            for ch in inner.chars() {
                match ch {
                    '(' => {
                        depth += 1;
                        cur.push(ch);
                    }
                    ')' => {
                        depth = depth.saturating_sub(1);
                        cur.push(ch);
                    }
                    ',' if depth == 0 => {
                        let norm: String = cur
                            .chars()
                            .filter(|c| !c.is_whitespace())
                            .collect::<String>()
                            .to_ascii_lowercase();
                        if !norm.is_empty() {
                            params.push(norm);
                        }
                        cur.clear();
                    }
                    _ => cur.push(ch),
                }
            }
            let norm: String = cur
                .chars()
                .filter(|c| !c.is_whitespace())
                .collect::<String>()
                .to_ascii_lowercase();
            if !norm.is_empty() {
                params.push(norm);
            }
        }
        (base, Some(params))
    } else {
        (trimmed, None)
    }
}

fn assump_matches(a: &str, b: &str) -> bool {
    if a.eq_ignore_ascii_case(b) {
        return true;
    }
    let (a_base, a_params) = split_assump_base_and_params(a);
    let (b_base, b_params) = split_assump_base_and_params(b);
    if !a_base.eq_ignore_ascii_case(b_base) {
        return false;
    }
    // AUD-PRV-2: When both sides carry parameters, they MUST match (`DDH(H)` != `DDH(G)`).
    // One-side parameterless compatibility (`DDH` vs `DDH(G)`) is preserved for `PRF-06`,
    // while `by reduce` ALSO verifies `assump_in_cone(&red_assump, assumption_cone)` directly
    // so bare `by reduce DDH` can NEVER bridge `for DDH(H)` to `assuming DDH(G)`!
    match (a_params, b_params) {
        (Some(ap), Some(bp)) => ap == bp,
        _ => true,
    }
}

fn extract_claim_game_endpoints(expr: &Expr) -> Option<(String, String)> {
    match expr {
        Expr::Binary {
            op: BinOp::Indist | BinOp::IndistComp | BinOp::IndistStat | BinOp::IndistPerf,
            lhs,
            rhs,
        } => {
            // DS:EXT-GW5-153: Preserve full call arguments and module qualification.
            let l = format_expr_compact(&lhs.node).trim().to_string();
            let r = format_expr_compact(&rhs.node).trim().to_string();
            if l.is_empty() || r.is_empty() {
                None
            } else {
                Some((l, r))
            }
        }
        _ => None,
    }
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

fn proof_has_reduce_hop(items: &[Spanned<ProofItem>]) -> bool {
    for item in items {
        match &item.node {
            ProofItem::ByStrategy(s) if s.kind == "reduce" => return true,
            ProofItem::HopChain { hops, .. } => {
                if hops.iter().any(|h| h.strategy.kind == "reduce") {
                    return true;
                }
            }
            ProofItem::Case { body, .. } => {
                if proof_has_reduce_hop(body) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn is_it_assumption_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    low.starts_with("it_")
        || low.contains("info_theoretic")
        || low.contains("infotheoretic")
        || low == "uniform"
        || low == "perfect"
}

/// Verdict precedence: Raw > Burnt > Underbaked > BurntWeak > ParBaked > NoClaims > Proofed > Baked.
fn combine_verdict(a: OvenVerdict, b: OvenVerdict) -> OvenVerdict {
    fn rank(v: OvenVerdict) -> u8 {
        match v {
            OvenVerdict::Baked => 0,
            OvenVerdict::Proofed => 1,
            OvenVerdict::NoClaims => 2,
            OvenVerdict::ParBaked => 3,
            OvenVerdict::BurntWeak => 4,
            OvenVerdict::Underbaked => 5,
            OvenVerdict::Burnt => 6,
            OvenVerdict::Raw => 7,
        }
    }
    if rank(b) > rank(a) {
        b
    } else {
        a
    }
}

struct ParsedHCoeffArgs {
    has_named_bad: bool,
    has_named_ratio: bool,
    bad_expr: Option<String>,
    ratio_expr: Option<String>,
}

fn parse_hcoeff_detail(detail: &str) -> ParsedHCoeffArgs {
    let mut out = ParsedHCoeffArgs {
        has_named_bad: false,
        has_named_ratio: false,
        bad_expr: None,
        ratio_expr: None,
    };
    for part in detail.split(',').map(str::trim).filter(|s| !s.is_empty()) {
        if let Some((k, v)) = part.split_once('=').or_else(|| part.split_once(':')) {
            let key = k.trim().to_ascii_lowercase();
            let val = v.trim().to_string();
            if key.starts_with("bad") || key == "eps2" || key == "pr_bad" {
                out.has_named_bad = true;
                out.bad_expr = Some(val);
            } else if key.starts_with("ratio") || key == "eps1" || key == "good" {
                out.has_named_ratio = true;
                out.ratio_expr = Some(val);
            }
        } else if out.bad_expr.is_none() {
            out.bad_expr = Some(part.to_string());
        } else if out.ratio_expr.is_none() {
            out.ratio_expr = Some(part.to_string());
        }
    }
    out
}

fn looks_like_bound_expr(s: &str) -> bool {
    let t = s.trim();
    if t.is_empty() {
        return false;
    }
    t.chars().any(|c| c.is_ascii_digit() || matches!(c, '/' | '^' | '+' | '-' | '*'))
        || t.starts_with("Adv")
        || t.starts_with("negl")
}

fn is_unchopped_merkle_damgard(name: &str) -> bool {
    let tokens = proofoven_ir::assumptions::assumption_tokens(name);
    let base_compact = crate::estimator::normalize_ident_key(
        name.split('(').next().unwrap_or(name).trim(),
    );
    let has_tok = |kw: &str| tokens.iter().any(|t| t == kw);
    let is_md = (has_tok("merkle") && has_tok("damgard"))
        || base_compact.starts_with("merkledamgard")
        || base_compact.starts_with("plainmd")
        || base_compact.starts_with("mditer")
        || base_compact == "md";
    if !is_md {
        return false;
    }
    // Exact token/id checks (never substring): HMAC/NMAC are standard defenses against
    // Merkle-Damgard length extension, unlike the plain construction.
    let has_defense = has_tok("chop")
        || base_compact.starts_with("chop")
        || (has_tok("prefix") && has_tok("free"))
        || base_compact.starts_with("prefixfree")
        || (has_tok("wide") && has_tok("pipe"))
        || base_compact.starts_with("widepipe")
        || has_tok("hmac")
        || base_compact.starts_with("hmac")
        || has_tok("nmac")
        || base_compact.starts_with("nmac")
        || has_tok("haifa")
        || has_tok("sponge")
        || has_tok("keccak");
    !has_defense
}

fn is_ideal_ro_target(name: &str) -> bool {
    let tokens = proofoven_ir::assumptions::assumption_tokens(name);
    let base_compact = crate::estimator::normalize_ident_key(
        name.split('(').next().unwrap_or(name).trim(),
    );
    let has_tok = |kw: &str| tokens.iter().any(|t| t == kw);
    has_tok("idealro")
        || base_compact.starts_with("idealro")
        || (has_tok("random") && has_tok("oracle"))
        || base_compact.starts_with("randomoracle")
        || has_tok("xof")
        || base_compact == "ro"
}

fn extract_indiff_simulator(strategy: &HopStrategy, headers: &TheoremHeaders) -> Option<String> {
    if let Some(a0) = strategy.args.first() {
        let txt = format_expr_compact(&a0.node);
        if !txt.trim().is_empty() {
            return Some(txt);
        }
    }
    if let Some(claim) = &headers.claim {
        if let Expr::Indiff {
            simulator: Some(sim),
            ..
        } = &claim.node
        {
            let txt = format_expr_compact(&sim.node);
            if !txt.trim().is_empty() {
                return Some(txt);
            }
        }
    }
    None
}

fn infer_u64_param_from_strategy(strategy: &HopStrategy, keys: &[&str], default: u64) -> u64 {
    // 1. Explicit `k=v` or `k:v` inside `strategy.detail`.
    for part in strategy.detail.split([',', ';']).map(str::trim) {
        if let Some((k, v)) = part.split_once('=').or_else(|| part.split_once(':')) {
            let kl = k.trim().to_ascii_lowercase();
            if keys.iter().any(|cand| kl == *cand) {
                if let Ok(n) = v.trim().parse::<u64>() {
                    if n > 0 {
                        return n;
                    }
                }
            }
        }
    }
    // 2. Named call arguments recorded as comma-separated keys in `strategy.detail`
    //    paired with trailing values in `strategy.args`.
    let detail_keys: Vec<String> = strategy
        .detail
        .split(',')
        .map(|s| s.trim().to_ascii_lowercase())
        .filter(|s| !s.is_empty() && !s.contains('=') && !s.contains(':'))
        .collect();
    if !detail_keys.is_empty() && strategy.args.len() >= detail_keys.len() {
        let offset = strategy.args.len() - detail_keys.len();
        for (idx, dk) in detail_keys.iter().enumerate() {
            if keys.iter().any(|cand| dk == cand) {
                if let Expr::Int(n) = strategy.args[offset + idx].node {
                    if n > 0 {
                        return n as u64;
                    }
                }
            }
        }
    }
    default
}

fn is_quantum_threat_text(text: &str) -> bool {
    let low = text.to_ascii_lowercase();
    low.contains("quantum")
        || low
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .any(|tok| matches!(tok, "qpt" | "qrom" | "pq"))
}

fn flatten_assumption_disjunction<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Binary {
        op: BinOp::BitOr | BinOp::Or,
        lhs,
        rhs,
    } = expr
    {
        flatten_assumption_disjunction(&lhs.node, out);
        flatten_assumption_disjunction(&rhs.node, out);
    } else {
        out.push(expr);
    }
}

fn is_pq_safe_disjunct_expr(expr: &Expr) -> bool {
    proofoven_ir::assumptions::is_pq_safe_disjunct_base(&format_expr_compact(expr))
}

fn disjunct_matches_assumption(expr: &Expr, assump_name: &str) -> bool {
    let cname = canonical_assump_name(&format_expr_compact(expr));
    let target = canonical_assump_name(assump_name);
    if cname.eq_ignore_ascii_case(&target) {
        return true;
    }
    let (cb, _) = split_assump_base_and_params(&cname);
    let (tb, _) = split_assump_base_and_params(&target);
    proofoven_ir::assumptions::normalize_ident_key(cb)
        == proofoven_ir::assumptions::normalize_ident_key(tb)
}

/// Structural PQ hybrid guard (`AUD-QUANT-01`): returns `true` only if `headers.assuming`
/// contains a `|` disjunction that includes `assump_name` together with at least one other
/// disjunct whose catalog metadata is neither Shor-broken nor cryptanalytically broken.
fn is_assumption_pq_hybrid_guarded(assump_name: &str, headers: &TheoremHeaders) -> bool {
    for a in &headers.assuming {
        if !matches!(
            a.node,
            Expr::Binary {
                op: BinOp::BitOr | BinOp::Or,
                ..
            }
        ) {
            continue;
        }
        let mut branches = Vec::new();
        flatten_assumption_disjunction(&a.node, &mut branches);
        if branches.len() < 2 {
            continue;
        }
        let contains_target = branches
            .iter()
            .any(|b| disjunct_matches_assumption(b, assump_name));
        let has_pq_other = branches
            .iter()
            .any(|b| !disjunct_matches_assumption(b, assump_name) && is_pq_safe_disjunct_expr(b));
        if contains_target && has_pq_other {
            return true;
        }
    }
    false
}

fn has_any_pq_hybrid_disjunction(headers: &TheoremHeaders) -> bool {
    for a in &headers.assuming {
        if !matches!(
            a.node,
            Expr::Binary {
                op: BinOp::BitOr | BinOp::Or,
                ..
            }
        ) {
            continue;
        }
        let mut branches = Vec::new();
        flatten_assumption_disjunction(&a.node, &mut branches);
        if branches.len() >= 2 && branches.iter().any(|b| is_pq_safe_disjunct_expr(b)) {
            return true;
        }
    }
    false
}

fn contains_decl_span(items: &[Spanned<TopDecl>], target_span: Span) -> bool {
    for item in items {
        if item.span == target_span {
            return true;
        }
        match &item.node {
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                if contains_decl_span(body, target_span) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// Collect module-scoped declarations for a theorem/lemma (`AUD-EST-7`):
/// top-level non-module items plus only the enclosing module chain (never sibling modules).
fn scoped_decls_for_theorem<'a>(
    items: &'a [Spanned<TopDecl>],
    thm_span: Span,
) -> (Vec<&'a Spanned<TopDecl>>, Vec<Spanned<TopDecl>>) {
    let mut decls = Vec::new();
    let mut scoped_items = Vec::new();
    let mut enclosing_modules = Vec::new();
    for item in items {
        if let TopDecl::Module { body, .. } = &item.node {
            if contains_decl_span(body, thm_span) {
                enclosing_modules.push(item);
            }
        } else {
            scoped_items.push(item.clone());
            decls.push(item);
            match &item.node {
                TopDecl::Algebra { body, .. }
                | TopDecl::Scheme { body, .. }
                | TopDecl::Impl { body, .. } => {
                    collect_decls(body, &mut decls);
                }
                _ => {}
            }
        }
    }
    for m in enclosing_modules {
        scoped_items.push(m.clone());
        collect_decls(std::slice::from_ref(m), &mut decls);
    }
    (decls, scoped_items)
}

fn collect_non_exact_perfect_tactics(
    items: &[Spanned<ProofItem>],
    default_span: Span,
    _is_l3: bool,
) -> Vec<(String, Span)> {
    fn walk(items: &[Spanned<ProofItem>], _default_span: Span, out: &mut Vec<(String, Span)>) {
        for item in items {
            match &item.node {
                ProofItem::Case { body, .. } => walk(body, item.span, out),
                ProofItem::HopChain { hops, .. } => {
                    for step in hops {
                        let k = step.strategy.kind.as_str();
                        // R2-UX-04: Zero-loss `stat_tvd` / `renyi` on `===` is an unverified
                        // gap (ParBaked/Underbaked), NEVER a Burnt `E_PROVER_PERF_NONZERO_BOUND`!
                        let zero_loss_stat = matches!(k, "stat_tvd" | "renyi")
                            && step
                                .loss
                                .as_ref()
                                .or(step.strategy.loss.as_deref())
                                .is_some_and(|l| {
                                    parse_bound_ast_with_consts(&l.node, &BTreeMap::new()).is_zero()
                                });
                        if !matches!(k, "egg" | "rewrite" | "canonicalize" | "reduce")
                            && !zero_loss_stat
                        {
                            out.push((k.to_string(), step.target.span));
                        }
                    }
                }
                ProofItem::ByStrategy(strat) => {
                    let k = strat.kind.as_str();
                    let zero_loss_stat = matches!(k, "stat_tvd" | "renyi")
                        && strat.loss.as_deref().is_some_and(|l| {
                            parse_bound_ast_with_consts(&l.node, &BTreeMap::new()).is_zero()
                        });
                    if !matches!(k, "egg" | "rewrite" | "canonicalize" | "reduce")
                        && !zero_loss_stat
                    {
                        out.push((k.to_string(), item.span));
                    }
                }
                ProofItem::Game { .. } | ProofItem::CheckBound { .. } | ProofItem::Stmt(_) => {}
            }
        }
    }
    let mut out = Vec::new();
    walk(items, default_span, &mut out);
    out
}

fn normalize_case_key(kind: &str, parties: &[String]) -> String {
    let args = parties
        .iter()
        .map(|p| p.trim())
        .collect::<Vec<_>>()
        .join(",");
    format!("case_{}({args})", kind.to_ascii_lowercase())
}

fn claim_is_syntactically_reflexive(claim: Option<&Spanned<Expr>>) -> bool {
    let Some(c) = claim else {
        return false;
    };
    match &c.node {
        Expr::Binary {
            op: BinOp::Indist | BinOp::IndistComp | BinOp::IndistStat | BinOp::IndistPerf,
            lhs,
            rhs,
        } => expr_eq_ignore_span(&lhs.node, &rhs.node),
        _ => false,
    }
}

fn is_scheme_kind_param(param: &Param) -> bool {
    let Some(TypeExpr::Named { path, .. }) = &param.ty else {
        return false;
    };
    let Some(last) = path.last() else {
        return false;
    };
    matches!(
        last.trim().to_ascii_lowercase().as_str(),
        "kem" | "symenc" | "aead" | "pke" | "mac" | "sig" | "hash" | "blockcipher"
    )
}

/// Evaluate a `check_bound` expression recursively using polarity-sound exact `BoundExpr`
/// arithmetic (`W1-P2-21`), resolving `claimed_bound`, `summed_bound`, `max(...)`, and
/// `case <kind>(<parties>)` references.
/// - `upper == true`: sound upper-bound evaluation (for LHS of `<=` / RHS of `>=`).
/// - `upper == false`: sound lower-bound evaluation (for RHS of `<=` / LHS of `>=`).
fn eval_check_bound_expr(
    expr: &Expr,
    case_bounds: &BTreeMap<String, BoundExpr>,
    claimed_upper: &BoundExpr,
    claimed_lower: &BoundExpr,
    summed: &BoundExpr,
    upper: bool,
    scoped_consts: &BTreeMap<String, Expr>,
) -> Result<BoundExpr, String> {
    match expr {
        Expr::Ident(id) if id == "claimed_bound" => Ok(if upper {
            claimed_upper.clone()
        } else {
            claimed_lower.clone()
        }),
        Expr::Ident(id) if id == "summed_bound" => Ok(summed.clone()),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => {
            let v = eval_check_bound_expr(
                &inner.node,
                case_bounds,
                claimed_upper,
                claimed_lower,
                summed,
                !upper,
                scoped_consts,
            )?;
            Ok(v.negate())
        }
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            let l = eval_check_bound_expr(
                &lhs.node,
                case_bounds,
                claimed_upper,
                claimed_lower,
                summed,
                upper,
                scoped_consts,
            )?;
            let r = eval_check_bound_expr(
                &rhs.node,
                case_bounds,
                claimed_upper,
                claimed_lower,
                summed,
                upper,
                scoped_consts,
            )?;
            Ok(l.add(&r))
        }
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => {
            let l = eval_check_bound_expr(
                &lhs.node,
                case_bounds,
                claimed_upper,
                claimed_lower,
                summed,
                upper,
                scoped_consts,
            )?;
            let r = eval_check_bound_expr(
                &rhs.node,
                case_bounds,
                claimed_upper,
                claimed_lower,
                summed,
                !upper,
                scoped_consts,
            )?;
            Ok(l.add(&r.negate()))
        }
        Expr::Call { callee, args, .. } => {
            let cname = format_expr_compact(&callee.node);
            if cname.eq_ignore_ascii_case("max") {
                if args.is_empty() {
                    return Ok(BoundExpr::zero());
                }
                let mut evaluated = Vec::with_capacity(args.len());
                for a in args {
                    evaluated.push(eval_check_bound_expr(
                        &a.value.node,
                        case_bounds,
                        claimed_upper,
                        claimed_lower,
                        summed,
                        upper,
                        scoped_consts,
                    )?);
                }
                return Ok(BoundExpr::max_all_with_polarity(&evaluated, upper));
            }
            if cname.to_ascii_lowercase().starts_with("case_") {
                let party_args = args
                    .iter()
                    .map(|a| format_expr_compact(&a.value.node).trim().to_string())
                    .collect::<Vec<_>>()
                    .join(",");
                let key = format!("{}({party_args})", cname.to_ascii_lowercase());
                if let Some(b) = case_bounds.get(&key) {
                    return Ok(b.clone());
                }
                return Err(format!(
                    "unknown proof case '{key}' referenced in `check_bound` (available: {:?})",
                    case_bounds.keys().collect::<Vec<_>>()
                ));
            }
            Ok(if upper {
                parse_bound_ast_with_consts(expr, scoped_consts)
            } else {
                parse_bound_ast_lower_with_consts(expr, scoped_consts)
            })
        }
        _ => Ok(if upper {
            parse_bound_ast_with_consts(expr, scoped_consts)
        } else {
            parse_bound_ast_lower_with_consts(expr, scoped_consts)
        }),
    }
}

/// Sound polarity-aware checker for `check_bound` relations (`<=`, `>=`, `==`):
/// - `<=`: `eval(lhs, upper=true) <= eval(rhs, upper=false)` (with universal `max` splitting)
/// - `>=`: `eval(rhs, upper=true) <= eval(lhs, upper=false)`
/// - `==`: BOTH `<=` and `>=` directions must hold!
fn eval_check_bound_le(
    lhs: &Expr,
    rhs: &Expr,
    case_bounds: &BTreeMap<String, BoundExpr>,
    claimed_upper: &BoundExpr,
    claimed_lower: &BoundExpr,
    summed: &BoundExpr,
    scoped_consts: &BTreeMap<String, Expr>,
) -> Result<(BoundExpr, BoundExpr, Vec<BoundMismatch>), String> {
    // Universal property of `max` on LHS: `max(a_1, ..., a_m) <= R` iff `forall i: a_i <= R`.
    if let Expr::Call { callee, args, .. } = lhs {
        if format_expr_compact(&callee.node).eq_ignore_ascii_case("max") && !args.is_empty() {
            let lb = eval_check_bound_expr(
                lhs,
                case_bounds,
                claimed_upper,
                claimed_lower,
                summed,
                true,
                scoped_consts,
            )?;
            let rb = eval_check_bound_expr(
                rhs,
                case_bounds,
                claimed_upper,
                claimed_lower,
                summed,
                false,
                scoped_consts,
            )?;
            let mut all_errs = Vec::new();
            for a in args {
                let (_, _, mms) = eval_check_bound_le(
                    &a.value.node,
                    rhs,
                    case_bounds,
                    claimed_upper,
                    claimed_lower,
                    summed,
                    scoped_consts,
                )?;
                all_errs.extend(mms);
            }
            return Ok((lb, rb, all_errs));
        }
    }
    let lb = eval_check_bound_expr(
        lhs,
        case_bounds,
        claimed_upper,
        claimed_lower,
        summed,
        true,
        scoped_consts,
    )?;
    let rb = eval_check_bound_expr(
        rhs,
        case_bounds,
        claimed_upper,
        claimed_lower,
        summed,
        false,
        scoped_consts,
    )?;
    // Sound sufficient check for `L <= max(b_1, ..., b_n)`: if all `b_j` are valid non-negative
    // bounds and there exists `j` such that `L <= b_j`, then `L <= max(b_1, ..., b_n)` holds.
    if let Expr::Call { callee, args, .. } = rhs {
        if format_expr_compact(&callee.node).eq_ignore_ascii_case("max") && !args.is_empty() {
            let mut rhs_evals = Vec::with_capacity(args.len());
            for a in args {
                rhs_evals.push(eval_check_bound_expr(
                    &a.value.node,
                    case_bounds,
                    claimed_upper,
                    claimed_lower,
                    summed,
                    false,
                    scoped_consts,
                )?);
            }
            let all_valid_nonneg = rhs_evals.iter().all(|b| {
                !b.has_negative_term()
                    && !b.exact_stat_terms.keys().any(|st| {
                        matches!(st, crate::bound_algebra::StatTerm::Raw(r) if r.starts_with("invalid_"))
                    })
            });
            if all_valid_nonneg && rhs_evals.iter().any(|b| lb.check_le(b).is_empty()) {
                return Ok((lb, rb, Vec::new()));
            }
        }
    }
    let mms = lb.check_le(&rb);
    Ok((lb, rb, mms))
}

fn eval_check_bound_relation(
    op: BinOp,
    lhs: &Expr,
    rhs: &Expr,
    case_bounds: &BTreeMap<String, BoundExpr>,
    claimed_upper: &BoundExpr,
    claimed_lower: &BoundExpr,
    summed: &BoundExpr,
    scoped_consts: &BTreeMap<String, Expr>,
) -> Result<(BoundExpr, BoundExpr, Vec<BoundMismatch>), String> {
    match op {
        BinOp::Le => eval_check_bound_le(
            lhs,
            rhs,
            case_bounds,
            claimed_upper,
            claimed_lower,
            summed,
            scoped_consts,
        ),
        BinOp::Ge => {
            let (rb, lb, mms) = eval_check_bound_le(
                rhs,
                lhs,
                case_bounds,
                claimed_upper,
                claimed_lower,
                summed,
                scoped_consts,
            )?;
            Ok((lb, rb, mms))
        }
        BinOp::Eq => {
            let (lb1, rb1, mut mms1) = eval_check_bound_le(
                lhs,
                rhs,
                case_bounds,
                claimed_upper,
                claimed_lower,
                summed,
                scoped_consts,
            )?;
            let (_, _, mms2) = eval_check_bound_le(
                rhs,
                lhs,
                case_bounds,
                claimed_upper,
                claimed_lower,
                summed,
                scoped_consts,
            )?;
            mms1.extend(mms2);
            Ok((lb1, rb1, mms1))
        }
        _ => eval_check_bound_le(
            lhs,
            rhs,
            case_bounds,
            claimed_upper,
            claimed_lower,
            summed,
            scoped_consts,
        ),
    }
}

#[cfg(test)]
mod slices_2_4_handoff_tests {
    use super::*;
    use proofoven_ir::lower_and_check;
    use proofoven_syntax::parse;

    fn prove_strict(src: &str) -> ProverReport {
        let ast = parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}\nsrc:\n{src}"));
        let compiled = lower_and_check(ast);
        prove_ir(
            &compiled.ir,
            &ProverConfig {
                strict_l3: true,
                cli_strict: true,
                ..ProverConfig::default()
            },
        )
    }

    fn has_code(rep: &ProverReport, code: &str) -> bool {
        rep.diagnostics.iter().any(|d| d.code == code)
            || rep
                .theorems
                .iter()
                .any(|t| t.diagnostics.iter().any(|d| d.code == code))
    }

    #[test]
    fn slice2_prf_mac_euf_cma_with_reduce_and_bad_event_hands_off_cleanly() {
        let src = r#"
level L3
import std.notions.EUF_CMA
import std.assump.PRF

module PrfMacDemo(secparam lambda = 128):
  stub F : Bits(128) -> Bits(128) -> Bits(128)

  scheme PrfMac is MAC:
    keygen() -> Bits(128):
      k <-$ Bits(128)
      return k
    tag(k: Bits(128), m: Bits(128)) -> Bits(128):
      return F(k, m)
    verify(k: Bits(128), m: Bits(128), t: Bits(128)) -> Bool:
      return t == F(k, m)

  reduction R(A) for PRF(F):
    distinguish(eval):
      m <- A.query()
      t = eval(m)
      (m_star, t_star) <- A.forge(t)
      return t_star == eval(m_star)

  theorem prf_mac_euf_cma
    assuming PRF(F)
    threat chosen-message adversary (PPT)
    claim: PrfMac is EUF_CMA
    bound: Adv(PRF(F)) + q_V / 2^128
  proof:
    by reduce PRF(F) using R
    by bad_event(guess) | loss: q_V / 2^128
  refine prf_mac_euf_cma:
    profile: q_V = 1
    target: classical 127 bits
"#;
        let rep = prove_strict(src);
        assert_eq!(
            rep.verdict,
            OvenVerdict::Baked,
            "Slice 2 PRF-MAC EUF-CMA should hand off cleanly, diags: {:?}",
            rep.diagnostics
        );
        let thm = &rep.theorems[0];
        assert_eq!(
            thm.scheme_notion_claim,
            Some(SchemeNotionClaimInfo {
                scheme_name: "PrfMac".to_string(),
                notion_name: "EUF_CMA".to_string(),
                assumption_name: "PRF(F)".to_string(),
                reduction_name: "R".to_string(),
                assumptions: vec!["PRF(F)".to_string()],
                has_bad_event_hop: true,
                is_hybrid_kem_dem: false,
                claimed_bound: "Adv(PRF(F)) + q_V / 2^128".to_string(),
            })
        );
        assert!(thm.sim_claim.is_none());
    }

    #[test]
    fn slice2_prf_mac_standalone_reduce_and_negative_bad_event_guards() {
        // Standalone `by reduce PRF(F) using R` (no bad_event hop) still hands off cleanly.
        let standalone = r#"
level L3
import std.notions.EUF_CMA
import std.assump.PRF

module PrfMacSolo(secparam lambda = 128):
  stub F : Bits(128) -> Bits(128) -> Bits(128)
  scheme PrfMac is MAC:
    keygen() -> Bits(128):
      k <-$ Bits(128)
      return k
    tag(k: Bits(128), m: Bits(128)) -> Bits(128):
      return F(k, m)
    verify(k: Bits(128), m: Bits(128), t: Bits(128)) -> Bool:
      return t == F(k, m)
  reduction R(A) for PRF(F):
    distinguish(eval):
      m <- A.query()
      return eval(m)
  theorem prf_mac_solo
    assuming PRF(F)
    threat chosen-message adversary (PPT)
    claim: PrfMac is EUF_CMA
    bound: Adv(PRF(F)) + q_V / 2^128
  proof:
    by reduce PRF(F) using R
  refine prf_mac_solo:
    profile: q_V = 1
    target: classical 127 bits
"#;
        let rep_solo = prove_strict(standalone);
        assert_eq!(rep_solo.verdict, OvenVerdict::Baked, "{:?}", rep_solo.diagnostics);
        let info = rep_solo.theorems[0].scheme_notion_claim.as_ref().unwrap();
        assert!(!info.has_bad_event_hop);
        assert_eq!(info.claimed_bound, "Adv(PRF(F)) + q_V / 2^128");

        // Negative: `by bad_event` WITHOUT `by reduce` on EUF_CMA STILL fails closed (F3).
        let no_reduce = r#"
level L3
module BadOnly(secparam lambda = 128):
  scheme PrfMac is MAC:
    keygen() -> Bits(128):
      k <-$ Bits(128)
      return k
  lemma guess_bound
    bound: Pr[guess] <= q_V / 2^128
  proof:
    by stat_tvd (guess_rule)
  theorem no_red
    threat chosen-message adversary (PPT)
    claim: PrfMac is EUF_CMA
    bound: q_V / 2^128
  proof:
    by bad_event(guess) using guess_bound | loss: q_V / 2^128
"#;
        let rep_nr = prove_strict(no_reduce);
        assert_eq!(rep_nr.verdict, OvenVerdict::Underbaked);
        assert!(has_code(&rep_nr, "E_PROVER_UNCHECKED_TACTIC"));
        assert!(rep_nr.theorems[0].scheme_notion_claim.is_none());

        // Negative: `by bad_event` on free-standing games STILL fails closed (F3).
        let free_games = r#"
level L3
module FreeBad:
  game G0:
    return 0
  game G1:
    return 1
  lemma guess_bound
    bound: Pr[guess] <= q_V / 2^128
  proof:
    by stat_tvd (guess_rule)
  theorem free_bad
    claim: G0 ~=_s G1
    bound: q_V / 2^128
  proof:
    G0 ~> G1 by bad_event(guess) using guess_bound | loss: q_V / 2^128
"#;
        let rep_fg = prove_strict(free_games);
        assert_eq!(rep_fg.verdict, OvenVerdict::Underbaked);
        assert!(has_code(&rep_fg, "E_PROVER_UNCHECKED_TACTIC"));
    }

    #[test]
    fn slice3_declared_simulator_hands_off_and_undeclared_or_missing_case_fails_closed() {
        let valid_sim = r#"
level L3
module OtpSimDemo:
  functionality F_OTP:
    parties: Sender, Receiver
    on input(Sender, Send(msg)):
      deliver(Receiver, Recv(msg))

  protocol OneTimePad
    realizes F_OTP
    threat unbounded passive
  :
    parties: [Sender, Receiver]
    pad <-$ Bits(256)
    round 1:
      Sender:
        ct = xor_bytes(msg, pad)
      Sender -> Receiver: ct
    round 2:
      Receiver:
        pt = xor_bytes(ct, pad)
        output Recv(pt)

  simulator Sim_OTP for OneTimePad realizing F_OTP:
    fake_ct <-$ Bits(256)
    output fake_ct

  theorem otp_sim_sec
    threat unbounded passive
    claim: OneTimePad realizes F_OTP
    bound: 0
  proof:
    case honest(Sender, Receiver):
      by egg (otp_perfect)
    case corrupt(Receiver) using Sim_OTP:
      Real(OneTimePad) ~> Ideal(Sim_OTP) by stat_tvd | loss: 0
"#;
        let rep = prove_strict(valid_sim);
        assert_eq!(
            rep.verdict,
            OvenVerdict::Baked,
            "Slice 3 declared simulator should hand off cleanly: {:?}",
            rep.diagnostics
        );
        assert_eq!(
            rep.theorems[0].sim_claim,
            Some(SimClaimInfo {
                protocol_name: "OneTimePad".to_string(),
                functionality_name: "F_OTP".to_string(),
                threat: Some("unbounded passive".to_string()),
                simulator_names: vec!["Sim_OTP".to_string()],
                covered_cases: vec!["corrupt(Receiver)".to_string()],
            })
        );

        // Negative: missing corrupt(Sender) under malicious 1-of-2 threat STILL fails F5!
        let missing_case = valid_sim.replace("unbounded passive", "malicious static (1-of-2, PPT)");
        let rep_mc = prove_strict(&missing_case);
        assert_eq!(rep_mc.verdict, OvenVerdict::Underbaked);
        assert!(has_code(&rep_mc, "E_PROVER_MISSING_CORRUPT_CASE"));
        assert!(rep_mc.theorems[0].sim_claim.is_none());

        // Negative: undeclared simulator STILL fails F3!
        let undeclared_sim = valid_sim.replace(
            "  simulator Sim_OTP for OneTimePad realizing F_OTP:\n    fake_ct <-$ Bits(256)\n    output fake_ct\n",
            "",
        );
        let rep_us = prove_strict(&undeclared_sim);
        assert_eq!(rep_us.verdict, OvenVerdict::Underbaked);
        assert!(has_code(&rep_us, "E_PROVER_UNCHECKED_TACTIC"));
        assert!(rep_us.theorems[0].sim_claim.is_none());
    }

    #[test]
    fn slice4_functor_hybrid_pke_hands_off_and_rejects_unknown_assumptions_or_non_functor() {
        let valid_hybrid = r#"
level L3
import std.notions.{IND_CPA, KEM_IND_CPA}

module HybridDemo(secparam lambda = 128):
  scheme HybridPKE(K: KEM, D: SymEnc) is PKE:
    keygen():
      return K.keygen()
    encrypt(pk, m):
      (c_kem, k_dem) = K.encapsulate(pk)
      c_dem = D.encrypt(k_dem, m)
      return (c_kem, c_dem)
    decrypt(sk, c):
      (c_kem, c_dem) = c
      k_dem = K.decapsulate(sk, c_kem)
      return D.decrypt(k_dem, c_dem)

  theorem hybrid_pke_cpa
    assuming KEM_IND_CPA(K), DEM_OT_IND(D)
    threat chosen-plaintext adversary (PPT)
    claim: HybridPKE is IND_CPA
    bound: Adv(KEM_IND_CPA(K)) + Adv(DEM_OT_IND(D))
  proof:
    by hybrid i in 1..=2

  refine hybrid_pke_cpa:
    target: classical 127 bits
"#;
        let rep = prove_strict(valid_hybrid);
        assert_eq!(
            rep.verdict,
            OvenVerdict::Baked,
            "Slice 4 functor HybridPKE should hand off cleanly: {:?}",
            rep.diagnostics
        );
        assert_eq!(
            rep.theorems[0].scheme_notion_claim,
            Some(SchemeNotionClaimInfo {
                scheme_name: "HybridPKE".to_string(),
                notion_name: "IND_CPA".to_string(),
                assumption_name: "KEM_IND_CPA(K)".to_string(),
                reduction_name: "Hybrid_KEM_DEM".to_string(),
                assumptions: vec!["KEM_IND_CPA(K)".to_string(), "DEM_OT_IND(D)".to_string()],
                has_bad_event_hop: false,
                is_hybrid_kem_dem: true,
                claimed_bound: "Adv(DEM_OT_IND(D)) + Adv(KEM_IND_CPA(K))".to_string(),
            })
        );

        // Dotted parameter syntax `K.IND_CPA, D.OT_IND` also resolves cleanly.
        let dotted = valid_hybrid
            .replace("KEM_IND_CPA(K), DEM_OT_IND(D)", "K.IND_CPA, D.OT_IND")
            .replace(
                "Adv(KEM_IND_CPA(K)) + Adv(DEM_OT_IND(D))",
                "Adv(K.IND_CPA) + Adv(D.OT_IND)",
            );
        let rep_dot = prove_strict(&dotted);
        assert_eq!(
            rep_dot.verdict,
            OvenVerdict::Baked,
            "K.IND_CPA, D.OT_IND should hand off cleanly: {:?}",
            rep_dot.diagnostics
        );

        // Negative: unknown assumption `FAKE_ASSUMP(K)` STILL fails PRF-06!
        let fake_assump = valid_hybrid
            .replace("KEM_IND_CPA(K)", "FAKE_ASSUMP(K)");
        let rep_fake = prove_strict(&fake_assump);
        assert_eq!(rep_fake.verdict, OvenVerdict::Underbaked);
        assert!(has_code(&rep_fake, "E_PROVER_UNKNOWN_ASSUMPTION"));

        // Negative: dropped DEM assumption in bound STILL fails bound algebra!
        let dropped_bound = valid_hybrid.replace(
            "bound: Adv(KEM_IND_CPA(K)) + Adv(DEM_OT_IND(D))",
            "bound: Adv(KEM_IND_CPA(K))",
        );
        let rep_drop = prove_strict(&dropped_bound);
        assert_eq!(rep_drop.verdict, OvenVerdict::Burnt);
        assert!(has_code(&rep_drop, "E_LEAN_BOUND_MISMATCH"));

        // Negative: `by hybrid` on non-functor scheme STILL fails closed (F3)!
        let non_functor = r#"
level L3
module NonFunctor(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)
  scheme PlainPKE is PKE:
    keygen():
      return 0
  theorem non_functor_hybrid
    assuming DDH(G)
    threat chosen-plaintext adversary (PPT)
    claim: PlainPKE is IND_CPA
    bound: 2 * Adv(DDH(G))
  proof:
    by hybrid i in 1..=2 using DDH(G)
"#;
        let rep_nf = prove_strict(non_functor);
        assert_eq!(rep_nf.verdict, OvenVerdict::Underbaked);
        assert!(has_code(&rep_nf, "E_PROVER_UNCHECKED_TACTIC"));
        assert!(rep_nf.theorems[0].scheme_notion_claim.is_none());
    }

    #[test]
    fn scheme_notion_claim_info_serde_backwards_compat() {
        let legacy_json = r#"{
            "scheme_name": "MyElGamal",
            "notion_name": "IND_CPA",
            "assumption_name": "DDH(G)",
            "reduction_name": "R"
        }"#;
        let parsed: SchemeNotionClaimInfo =
            serde_json::from_str(legacy_json).expect("legacy 4-field JSON must deserialize");
        assert_eq!(parsed.scheme_name, "MyElGamal");
        assert!(parsed.assumptions.is_empty());
        assert!(!parsed.has_bad_event_hop);
        assert!(!parsed.is_hybrid_kem_dem);
        assert!(parsed.claimed_bound.is_empty());
    }
}
