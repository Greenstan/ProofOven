//! Open-world `.oven` `detector` / `attack_model` & `AttackStrategy` plugin registry.

use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict, TypedIr};
use proofoven_syntax::*;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

use crate::proto_falsify;
use crate::AttackOptions;
use crate::symmetric_trails::{analyze_sbox, certify_aes_4round_active_sboxes};
use crate::witness::{
    EpistemicHorizonReceipt, ATTACK_FOUND_VERDICT_LABEL, NO_ATTACK_VERDICT_LABEL,
};
use crate::zk_detectors::{
    collect_top_decls, ConcurrentRosDetector, UnderConstrainedCircuitDetector,
};

/// Honest verdict label when only static policy/pattern plugin findings (not concretely
/// re-executed attacks) were detected.
pub const STATIC_FINDING_VERDICT_LABEL: &str =
    "STATIC POLICY / PATTERN FINDING(S) DETECTED (NOT RE-EXECUTED)";

/// Unified finding emitted by any built-in or user-defined `AttackStrategy`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PluginFinding {
    pub strategy_id: String,
    pub pillar: String,
    pub code: String,
    pub severity: String,
    pub target: String,
    pub message: String,
    pub witness: Option<String>,
    pub repair_hint: Option<String>,
    /// `true` ONLY when an attack or counterexample was concretely re-executed /
    /// solver-verified; static AST/config/substring pattern checks MUST set `false`.
    #[serde(default)]
    pub reexecuted_verified: bool,
}

/// Complete audit report returned by `DetectorRegistry::run_filtered`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct PluginAuditReport {
    pub findings: Vec<PluginFinding>,
    pub executed_strategies: Vec<String>,
    pub epistemic_horizon: EpistemicHorizonReceipt,
}

/// Extensible cryptanalysis strategy trait implemented by built-in detectors and
/// dynamically loaded `.oven` `detector` / `attack_model` plugins.
pub trait AttackStrategy: Send + Sync {
    fn id(&self) -> &str;
    fn pillar(&self) -> &str;
    fn description(&self) -> &str;
    fn run(&self, source: &SourceFile, ir: &TypedIr) -> Vec<PluginFinding>;
    /// Seed-aware entry point used by `oven attack` for reproducible `--seed`.
    fn run_with_attack_options(
        &self,
        source: &SourceFile,
        ir: &TypedIr,
        _opts: Option<AttackOptions>,
    ) -> Vec<PluginFinding> {
        self.run(source, ir)
    }
}

/// Reserved built-in strategy IDs that user `.oven` plugins may never overwrite or disable.
const BUILTIN_STRATEGY_IDS: &[&str] = &[
    "under_constrained_zk",
    "concurrent_ros",
    "wide_trail_aes",
    "protocol_falsifier",
];

fn is_builtin_strategy_id(id: &str) -> bool {
    BUILTIN_STRATEGY_IDS
        .iter()
        .any(|b| b.eq_ignore_ascii_case(id.trim()))
}

/// Registry managing built-in and dynamically loaded `.oven` attack/detector strategies.
pub struct DetectorRegistry {
    strategies: Vec<Box<dyn AttackStrategy>>,
    builtin_ids: BTreeSet<String>,
}

impl Default for DetectorRegistry {
    fn default() -> Self {
        Self::new()
    }
}

impl DetectorRegistry {
    /// Create an empty `DetectorRegistry`.
    pub fn new() -> Self {
        Self {
            strategies: Vec::new(),
            builtin_ids: BTreeSet::new(),
        }
    }

    fn register_builtin(&mut self, strategy: Box<dyn AttackStrategy>) {
        self.builtin_ids.insert(strategy.id().to_ascii_lowercase());
        self.register_strategy(strategy);
    }

    /// Create a `DetectorRegistry` pre-populated with built-in strategies:
    /// `under_constrained_zk`, `concurrent_ros`, `wide_trail_aes`, and `protocol_falsifier`.
    pub fn with_builtins() -> Self {
        let mut reg = Self::new();
        reg.register_builtin(Box::new(UnderConstrainedZkStrategy));
        reg.register_builtin(Box::new(ConcurrentRosStrategy));
        reg.register_builtin(Box::new(WideTrailAesStrategy));
        reg.register_builtin(Box::new(ProtocolFalsifierStrategy));
        reg
    }

    /// Register a custom `AttackStrategy` plugin.
    pub fn register_strategy(&mut self, strategy: Box<dyn AttackStrategy>) {
        // Replace if an identical ID is re-registered so plugin reloads are idempotent.
        if let Some(pos) = self
            .strategies
            .iter()
            .position(|s| s.id() == strategy.id())
        {
            self.strategies[pos] = strategy;
        } else {
            self.strategies.push(strategy);
        }
    }

    /// Return the IDs of all currently registered strategies.
    pub fn registered_ids(&self) -> Vec<&str> {
        self.strategies.iter().map(|s| s.id()).collect()
    }

    /// Validate all `TopDecl::Detector` and `TopDecl::AttackModel` declarations in a parsed
    /// `.oven` `SourceFile` against the closed plugin schema.
    /// Emits `E_PLUGIN_INVALID_SCHEMA` (`OvenVerdict::Raw`) on any unknown key, invalid value
    /// type, invalid severity, or missing/unknown `on <ir_layer>` target.
    pub fn validate_oven_plugins(source: &SourceFile) -> Vec<DiagnosticEnvelope> {
        let decls = collect_top_decls(&source.items);
        let mut diags = Vec::new();

        for decl in decls {
            match &decl.node {
                TopDecl::Detector {
                    name,
                    ir_layer,
                    body,
                    ..
                } => {
                    if let Err(errs) =
                        compile_oven_plugin_checked(name, ir_layer, body, decl.span, false)
                    {
                        diags.extend(errs);
                    }
                }
                TopDecl::AttackModel {
                    name,
                    ir_layer,
                    body,
                    ..
                } => {
                    if let Err(errs) =
                        compile_oven_plugin_checked(name, ir_layer, body, decl.span, true)
                    {
                        diags.extend(errs);
                    }
                }
                _ => {}
            }
        }

        diags
    }

    /// Scan `TopDecl::Detector` and `TopDecl::AttackModel` declarations in a parsed `.oven`
    /// `SourceFile`, validate them against the closed plugin schema, and dynamically register
    /// all valid plugins. Returns `(loaded_count, schema_diagnostics)`.
    pub fn load_oven_plugins_checked(
        &mut self,
        source: &SourceFile,
    ) -> (usize, Vec<DiagnosticEnvelope>) {
        let decls = collect_top_decls(&source.items);
        let mut loaded = 0usize;
        let mut diags = Vec::new();

        for decl in decls {
            match &decl.node {
                TopDecl::Detector {
                    name,
                    ir_layer,
                    body,
                    ..
                } => match compile_oven_plugin_checked(name, ir_layer, body, decl.span, false) {
                    Ok(plugin) => {
                        if self.builtin_ids.contains(&plugin.id().to_ascii_lowercase())
                            || is_builtin_strategy_id(plugin.id())
                        {
                            diags.push(schema_error(
                                decl.span,
                                format!(
                                    "detector `{name}` cannot override built-in strategy id `{}`",
                                    plugin.id()
                                ),
                            ));
                        } else {
                            self.register_strategy(Box::new(plugin));
                            loaded += 1;
                        }
                    }
                    Err(errs) => diags.extend(errs),
                },
                TopDecl::AttackModel {
                    name,
                    ir_layer,
                    body,
                    ..
                } => match compile_oven_plugin_checked(name, ir_layer, body, decl.span, true) {
                    Ok(plugin) => {
                        if self.builtin_ids.contains(&plugin.id().to_ascii_lowercase())
                            || is_builtin_strategy_id(plugin.id())
                        {
                            diags.push(schema_error(
                                decl.span,
                                format!(
                                    "attack_model `{name}` cannot override built-in strategy id `{}`",
                                    plugin.id()
                                ),
                            ));
                        } else {
                            self.register_strategy(Box::new(plugin));
                            loaded += 1;
                        }
                    }
                    Err(errs) => diags.extend(errs),
                },
                _ => {}
            }
        }

        (loaded, diags)
    }

    /// Scan `TopDecl::Detector` and `TopDecl::AttackModel` declarations in a parsed `.oven`
    /// `SourceFile` and dynamically register all schema-valid plugins.
    /// Returns the number of `.oven` plugins loaded.
    pub fn load_oven_plugins(&mut self, source: &SourceFile) -> usize {
        self.load_oven_plugins_checked(source).0
    }

    /// Execute registered strategies filtered optionally by `pillar` and/or a single `plugin_id`,
    /// returning all findings, executed strategy IDs, and an `EpistemicHorizonReceipt`.
    pub fn run_filtered(
        &self,
        source: &SourceFile,
        ir: &TypedIr,
        pillar: Option<&str>,
        plugin_id: Option<&str>,
    ) -> PluginAuditReport {
        let ids: Vec<String> = plugin_id.map(|s| vec![s.to_string()]).unwrap_or_default();
        self.run_filtered_many(source, ir, pillar, &ids)
    }

    /// Execute registered strategies filtered optionally by `pillar` and/or a repeatable list
    /// of `plugin_ids`, returning all findings, executed strategy IDs, and an
    /// `EpistemicHorizonReceipt`.
    pub fn run_filtered_many(
        &self,
        source: &SourceFile,
        ir: &TypedIr,
        pillar: Option<&str>,
        plugin_ids: &[String],
    ) -> PluginAuditReport {
        self.run_filtered_many_with_options(source, ir, pillar, plugin_ids, None)
    }

    /// Seed-aware plugin audit runner: `Some(AttackOptions::with_seed(n))` makes
    /// all static-detector re-executions reproducible under CLI `--seed`.
    pub fn run_filtered_many_with_options(
        &self,
        source: &SourceFile,
        ir: &TypedIr,
        pillar: Option<&str>,
        plugin_ids: &[String],
        attack_opts: Option<AttackOptions>,
    ) -> PluginAuditReport {
        let mut findings = Vec::new();
        let mut executed_strategies = Vec::new();
        let mut searched_attacks = Vec::new();

        for strategy in &self.strategies {
            if let Some(p) = pillar {
                let p_canon = validate_plugin_layer(p).unwrap_or(p);
                if !strategy.pillar().eq_ignore_ascii_case("all")
                    && !strategy.pillar().eq_ignore_ascii_case(p)
                    && !strategy.pillar().eq_ignore_ascii_case(p_canon)
                {
                    continue;
                }
            }
            if !plugin_ids.is_empty()
                && !plugin_ids
                    .iter()
                    .any(|id| strategy.id().eq_ignore_ascii_case(id))
            {
                continue;
            }
            executed_strategies.push(strategy.id().to_string());
            searched_attacks.push(format!(
                "{} [{}]: {}",
                strategy.id(),
                strategy.pillar(),
                strategy.description()
            ));
            findings.extend(strategy.run_with_attack_options(source, ir, attack_opts));
        }

        let has_reexecuted = findings.iter().any(|f| f.reexecuted_verified);
        let has_findings = !findings.is_empty();
        let verdict_label = if has_reexecuted {
            ATTACK_FOUND_VERDICT_LABEL.to_string()
        } else if has_findings {
            STATIC_FINDING_VERDICT_LABEL.to_string()
        } else {
            NO_ATTACK_VERDICT_LABEL.to_string()
        };

        let plugin_desc = if plugin_ids.is_empty() {
            "*".to_string()
        } else {
            plugin_ids.join(",")
        };
        let filter_desc = format!(
            "pillar={}, plugin_id={}",
            pillar.unwrap_or("*"),
            plugin_desc
        );
        let cipher_count = ir.bitword_items.len() + ir.alglatq_items.len();
        let horizon_bounds = format!(
            "Plugin registry audit ({filter_desc}): executed {} strategy(ies) over {} protocol(s), \
             {} zk_tx(s), {} cipher/algebra item(s)",
            executed_strategies.len(),
            ir.proto_items.len(),
            ir.zktx_items.len(),
            cipher_count
        );

        let mut unmodeled_classes = vec![
            "Full symbolic SMT/QF_FF equivalence checking for arbitrary nonlinear R1CS/PLONKish circuits"
                .to_string(),
            "Lattice, number-theoretic & algebraic-geometry attacks (HNP, Coppersmith, Groebner)"
                .to_string(),
            "Quantum QROM/O2H attacks and physical side-channel / fault injection".to_string(),
        ];
        if !executed_strategies.iter().any(|s| s == "concurrent_ros") {
            unmodeled_classes.push(
                "Concurrent session interleavings (ROS / Wagner k-sum) [not in active filter]"
                    .to_string(),
            );
        }

        let epistemic_horizon = EpistemicHorizonReceipt {
            verdict_label,
            searched_attacks,
            horizon_bounds,
            unmodeled_classes,
        };

        PluginAuditReport {
            findings,
            executed_strategies,
            epistemic_horizon,
        }
    }
}

// ---------------------------------------------------------------------------
// Built-in AttackStrategy implementations
// ---------------------------------------------------------------------------

struct UnderConstrainedZkStrategy;

impl AttackStrategy for UnderConstrainedZkStrategy {
    fn id(&self) -> &str {
        "under_constrained_zk"
    }

    fn pillar(&self) -> &str {
        "zk"
    }

    fn description(&self) -> &str {
        "Picus-style under-constrained ZK circuit detector (unconstrained witnesses, DOF, range checks, unbound public inputs)"
    }

    fn run(&self, source: &SourceFile, ir: &TypedIr) -> Vec<PluginFinding> {
        UnderConstrainedCircuitDetector::new()
            .analyze(source, ir)
            .into_iter()
            .map(|f| {
                let verified = f.severity.eq_ignore_ascii_case("error")
                    && f.counterexample.is_some();
                PluginFinding {
                    strategy_id: self.id().to_string(),
                    pillar: self.pillar().to_string(),
                    code: f.code,
                    severity: f.severity,
                    target: f.target,
                    message: f.message,
                    witness: f.counterexample,
                    repair_hint: Some(f.repair_hint),
                    reexecuted_verified: verified,
                }
            })
            .collect()
    }
}

struct ConcurrentRosStrategy;

impl AttackStrategy for ConcurrentRosStrategy {
    fn id(&self) -> &str {
        "concurrent_ros"
    }

    fn pillar(&self) -> &str {
        "protocol"
    }

    fn description(&self) -> &str {
        "Concurrent ROS attack detector for interactive 3-move linear Schnorr-like protocols"
    }

    fn run(&self, source: &SourceFile, ir: &TypedIr) -> Vec<PluginFinding> {
        ConcurrentRosDetector::new()
            .analyze(source, ir)
            .into_iter()
            .map(|f| PluginFinding {
                strategy_id: self.id().to_string(),
                pillar: self.pillar().to_string(),
                code: f.code,
                severity: f.severity,
                target: f.target,
                message: f.message,
                witness: Some(f.concurrency_evidence),
                repair_hint: Some(f.repair_hint),
                reexecuted_verified: false,
            })
            .collect()
    }
}

struct WideTrailAesStrategy;

impl AttackStrategy for WideTrailAesStrategy {
    fn id(&self) -> &str {
        "wide_trail_aes"
    }

    fn pillar(&self) -> &str {
        "symmetric"
    }

    fn description(&self) -> &str {
        "Wide Trail Strategy S-box DDT/LAT/BCT analyzer and AES 4-round active S-box lower-bound certifier"
    }

    fn run(&self, source: &SourceFile, ir: &TypedIr) -> Vec<PluginFinding> {
        let mut findings = Vec::new();
        let items = if source.items.is_empty() {
            &ir.ast.items
        } else {
            &source.items
        };

        for decl in collect_top_decls(items) {
            if let TopDecl::SBox {
                name,
                table: Some(entries),
                ..
            } = &decl.node
            {
                let mut table = Vec::with_capacity(entries.len());
                let mut valid = true;
                for e in entries {
                    if let Expr::Int(v) = e.node {
                        if (0..=255).contains(&v) {
                            table.push(v as u8);
                        } else {
                            valid = false;
                            break;
                        }
                    } else {
                        valid = false;
                        break;
                    }
                }
                if valid && table.len().is_power_of_two() && table.len() >= 4 {
                    let rep = analyze_sbox(name, &table);
                    if !rep.is_bijective || rep.max_ddt > 8 || (rep.bits >= 4 && rep.algebraic_degree_est < 2) {
                        let cert = certify_aes_4round_active_sboxes();
                        findings.push(PluginFinding {
                            strategy_id: self.id().to_string(),
                            pillar: self.pillar().to_string(),
                            code: "W_SYM_WEAK_SBOX".to_string(),
                            severity: "warning".to_string(),
                            target: name.clone(),
                            message: format!(
                                "S-box `{name}` ({}-bit) has weak cryptographic properties: \
                                 bijective={}, max_ddt={}, max_lat={}, deg={}.",
                                rep.bits,
                                rep.is_bijective,
                                rep.max_ddt,
                                rep.max_lat,
                                rep.algebraic_degree_est
                            ),
                            witness: Some(format!(
                                "Reference AES Wide-Trail benchmark: {} active S-boxes over {} rounds (branch_number={})",
                                cert.min_active_sboxes, cert.rounds, cert.branch_number
                            )),
                            repair_hint: Some(
                                "Use a bijective S-box with low differential uniformity (e.g., AES max_ddt=4, PRESENT/SKINNY max_ddt=4) and algebraic degree >= 2."
                                    .to_string(),
                            ),
                            reexecuted_verified: false,
                        });
                    }
                }
            }
        }

        findings
    }
}

struct ProtocolFalsifierStrategy;

impl AttackStrategy for ProtocolFalsifierStrategy {
    fn id(&self) -> &str {
        "protocol_falsifier"
    }

    fn pillar(&self) -> &str {
        "protocol"
    }

    fn description(&self) -> &str {
        "L1 protocol & ZKP falsifier (replay, missing zkpVfy, Frozen Heart Fiat-Shamir, nonce reuse)"
    }

    fn run(&self, source: &SourceFile, ir: &TypedIr) -> Vec<PluginFinding> {
        self.run_with_attack_options(source, ir, None)
    }

    fn run_with_attack_options(
        &self,
        _source: &SourceFile,
        ir: &TypedIr,
        attack_opts: Option<AttackOptions>,
    ) -> Vec<PluginFinding> {
        let res = proto_falsify::falsify_protocols_with_options(
            ir,
            attack_opts.unwrap_or_default(),
        );
        res.witnesses
            .into_iter()
            .filter(|w| {
                w.reexecuted_verified
                    || w.attack_id.starts_with("PROTO-")
                    || w.attack_id == "NONCE-REUSE"
            })
            .map(|w| {
                let severity = if w.reexecuted_verified {
                    "error"
                } else {
                    "warning"
                };
                let code = if w.reexecuted_verified {
                    w.diagnostic.code.clone()
                } else {
                    "W_HEURISTIC_FINDING".to_string()
                };
                PluginFinding {
                    strategy_id: self.id().to_string(),
                    pillar: self.pillar().to_string(),
                    code,
                    severity: severity.to_string(),
                    target: w.target_name,
                    message: format!("[{}] {}", w.attack_id, w.summary),
                    witness: if w.trace_steps.is_empty() {
                        w.recovered_secret
                    } else {
                        Some(w.trace_steps.join(" | "))
                    },
                    repair_hint: if w.repair_recipe.is_empty() {
                        None
                    } else {
                        Some(w.repair_recipe.join("; "))
                    },
                    reexecuted_verified: w.reexecuted_verified,
                }
            })
            .collect()
    }
}

// ---------------------------------------------------------------------------
// Dynamic `.oven` `detector` / `attack_model` plugin compiler & executor
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum DeclarativeRule {
    RequireVerify,
    RequireReplayGuard,
    MinSecParam { min: i128, strict: bool },
    ForbidPatterns(Vec<String>),
    ForbidAdmit,
}

#[derive(Debug, Clone)]
struct OvenDeclarativeStrategy {
    id: String,
    pillar: String,
    description: String,
    code: String,
    severity: String,
    custom_message: Option<String>,
    repair_hint: Option<String>,
    target_filter: Option<String>,
    enabled: bool,
    rules: Vec<DeclarativeRule>,
}

/// Validate a plugin `on <ir_layer>` or `pillar` string against the closed layer enum.
/// Returns the canonical pillar name if valid, or `None` if empty or unknown.
pub fn validate_plugin_layer(ir_layer: &str) -> Option<&'static str> {
    match ir_layer.trim().to_ascii_lowercase().as_str() {
        "proto" | "protocol" | "protoir" => Some("protocol"),
        "sym" | "symmetric" | "symir" | "bitwordir" => Some("symmetric"),
        "nt" | "number_theory" | "number-theory" => Some("nt"),
        "alglatqir" | "lattice" => Some("lattice"),
        "zk" | "zkir" | "circuit" | "circuitir" => Some("zk"),
        "bv" | "bitvec" | "bitvector" => Some("bv"),
        "ros" => Some("ros"),
        "reduction" => Some("reduction"),
        "all" => Some("all"),
        _ => None,
    }
}

fn validate_plugin_severity(sev: &str) -> Option<&'static str> {
    match sev.trim().to_ascii_lowercase().as_str() {
        "error" => Some("error"),
        "warning" => Some("warning"),
        "info" => Some("info"),
        _ => None,
    }
}

fn schema_error(span: Span, msg: impl Into<String>) -> DiagnosticEnvelope {
    DiagnosticEnvelope::error(
        "E_PLUGIN_INVALID_SCHEMA",
        OvenVerdict::Raw,
        span,
        msg,
    )
    .with_cause(BurnCause::SyntaxOrTypeError)
    .with_repair(
        "Use valid plugin schema keys (`code`, `severity`, `repair_hint`, `require_verify`, \
         `require_replay_guard`, `min_secparam`, `forbid_admit`, `forbid`, `message`, `id`, \
         `name`, `description`, `strategy`, `target`, `enabled`), closed severity \
         (`error` | `warning` | `info`), and a valid `on <layer>` target (`proto`, `sym`, `nt`, \
         `zk`, `bv`, `ros`, `reduction`, `all`, `ProtoIR`, `SymIR`, `ZkIR`, etc.).",
    )
}

fn compile_oven_plugin_checked(
    name: &str,
    ir_layer: &str,
    body: &[Spanned<Stmt>],
    decl_span: Span,
    is_attack_model: bool,
) -> Result<OvenDeclarativeStrategy, Vec<DiagnosticEnvelope>> {
    let kind_label = if is_attack_model {
        "attack_model"
    } else {
        "detector"
    };
    let mut errors: Vec<DiagnosticEnvelope> = Vec::new();

    let mut pillar = match validate_plugin_layer(ir_layer) {
        Some(canon) => canon.to_string(),
        None => {
            let layer_desc = if ir_layer.trim().is_empty() {
                "missing `on <ir_layer>` target (empty layer)".to_string()
            } else {
                format!("unknown `on <ir_layer>` target `{ir_layer}`")
            };
            errors.push(schema_error(
                decl_span,
                format!(
                    "{kind_label} `{name}` has {layer_desc}; expected one of: \
                     proto, protocol, sym, symmetric, nt, number_theory, zk, circuit, bv, bitvec, \
                     ros, reduction, all (or ProtoIR, SymIR, BitWordIR, AlgLatQIR, ZkIR, CircuitIR)"
                ),
            ));
            String::new()
        }
    };

    let mut id = name.to_string();
    let mut description = format!("User-defined `.oven` {kind_label} `{name}` on {ir_layer}");
    let mut code = format!(
        "{}_{}",
        if is_attack_model { "E_ATK" } else { "E_DET" },
        name.to_ascii_uppercase()
    );
    let mut severity = if is_attack_model {
        "error".to_string()
    } else {
        "warning".to_string()
    };
    let mut custom_message: Option<String> = None;
    let mut repair_hint: Option<String> = None;
    let mut target_filter: Option<String> = None;
    let mut enabled = true;
    let mut rules: Vec<DeclarativeRule> = Vec::new();
    let mut forbid_patterns: Vec<String> = Vec::new();

    for stmt in body {
        match &stmt.node {
            Stmt::Assign {
                pattern: Pattern::Ident(key),
                value,
                ..
            } => {
                let k = key.to_ascii_lowercase();
                match k.as_str() {
                    "id" => match &value.node {
                        Expr::Str(s) if !s.trim().is_empty() => id = s.clone(),
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!(
                                "{kind_label} `{name}`: key `id` must be a non-empty string"
                            ),
                        )),
                    },
                    "name" => match &value.node {
                        Expr::Str(s) if !s.trim().is_empty() => {
                            if id == name {
                                id = s.clone();
                            }
                        }
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!(
                                "{kind_label} `{name}`: key `name` must be a non-empty string"
                            ),
                        )),
                    },
                    "description" => match &value.node {
                        Expr::Str(s) => description = s.clone(),
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!(
                                "{kind_label} `{name}`: key `description` must be a string"
                            ),
                        )),
                    },
                    "code" => match &value.node {
                        Expr::Str(s) if !s.trim().is_empty() => code = s.clone(),
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!(
                                "{kind_label} `{name}`: key `code` must be a non-empty string"
                            ),
                        )),
                    },
                    "severity" => match &value.node {
                        Expr::Str(s) => match validate_plugin_severity(s) {
                            Some(canon) => severity = canon.to_string(),
                            None => errors.push(schema_error(
                                stmt.span,
                                format!(
                                    "{kind_label} `{name}`: invalid `severity` value `{s}`; \
                                     expected one of \"error\", \"warning\", \"info\""
                                ),
                            )),
                        },
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!(
                                "{kind_label} `{name}`: key `severity` must be a string in \
                                 {{\"error\", \"warning\", \"info\"}}"
                            ),
                        )),
                    },
                    "pillar" => match &value.node {
                        Expr::Str(s) => match validate_plugin_layer(s) {
                            Some(canon) => pillar = canon.to_string(),
                            None => errors.push(schema_error(
                                stmt.span,
                                format!(
                                    "{kind_label} `{name}`: invalid `pillar` value `{s}`"
                                ),
                            )),
                        },
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!(
                                "{kind_label} `{name}`: key `pillar` must be a valid layer string"
                            ),
                        )),
                    },
                    "message" => match &value.node {
                        Expr::Str(s) => custom_message = Some(s.clone()),
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!("{kind_label} `{name}`: key `message` must be a string"),
                        )),
                    },
                    "repair" | "repair_hint" => match &value.node {
                        Expr::Str(s) => repair_hint = Some(s.clone()),
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!("{kind_label} `{name}`: key `{key}` must be a string"),
                        )),
                    },
                    "strategy" => match &value.node {
                        Expr::Str(_) => {}
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!("{kind_label} `{name}`: key `strategy` must be a string"),
                        )),
                    },
                    "target" => match &value.node {
                        Expr::Str(s) if !s.trim().is_empty() => target_filter = Some(s.clone()),
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!(
                                "{kind_label} `{name}`: key `target` must be a non-empty string"
                            ),
                        )),
                    },
                    "enabled" => match value.node {
                        Expr::Bool(b) => enabled = b,
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!("{kind_label} `{name}`: key `enabled` must be a boolean"),
                        )),
                    },
                    "require_verify" | "forbid_missing_verify" => match value.node {
                        Expr::Bool(true) => rules.push(DeclarativeRule::RequireVerify),
                        Expr::Bool(false) => {}
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!("{kind_label} `{name}`: key `{key}` must be a boolean"),
                        )),
                    },
                    "require_replay_guard" => match value.node {
                        Expr::Bool(true) => rules.push(DeclarativeRule::RequireReplayGuard),
                        Expr::Bool(false) => {}
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!(
                                "{kind_label} `{name}`: key `require_replay_guard` must be a boolean"
                            ),
                        )),
                    },
                    "forbid_admit" => match value.node {
                        Expr::Bool(true) => rules.push(DeclarativeRule::ForbidAdmit),
                        Expr::Bool(false) => {}
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!(
                                "{kind_label} `{name}`: key `forbid_admit` must be a boolean"
                            ),
                        )),
                    },
                    "min_secparam" => match value.node {
                        Expr::Int(n) if n >= 0 => {
                            rules.push(DeclarativeRule::MinSecParam { min: n, strict: false })
                        }
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!(
                                "{kind_label} `{name}`: key `min_secparam` must be a non-negative integer"
                            ),
                        )),
                    },
                    "forbid" | "disallow" | "pattern" | "match_pattern" | "disallowed_mode" => {
                        if let Err(msg) = extract_string_list_strict(&value.node, &mut forbid_patterns) {
                            errors.push(schema_error(
                                stmt.span,
                                format!("{kind_label} `{name}`: key `{key}` {msg}"),
                            ));
                        }
                    }
                    "match_rule" | "rule" => match &value.node {
                        Expr::Str(r) => match r.to_ascii_lowercase().as_str() {
                            "missing_verify" => rules.push(DeclarativeRule::RequireVerify),
                            "missing_replay_guard" => {
                                rules.push(DeclarativeRule::RequireReplayGuard)
                            }
                            "admit" => rules.push(DeclarativeRule::ForbidAdmit),
                            other => forbid_patterns.push(other.to_string()),
                        },
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!("{kind_label} `{name}`: key `{key}` must be a string"),
                        )),
                    },
                    _ => {
                        errors.push(schema_error(
                            stmt.span,
                            format!(
                                "{kind_label} `{name}`: unknown schema key `{key}`"
                            ),
                        ));
                    }
                }
            }
            Stmt::Assert { cond, .. } | Stmt::Verify { cond, .. } | Stmt::Expr(cond) => {
                if !parse_declarative_cond(&cond.node, &mut rules, &mut forbid_patterns) {
                    errors.push(schema_error(
                        stmt.span,
                        format!(
                            "{kind_label} `{name}`: unsupported statement in plugin body"
                        ),
                    ));
                }
            }
            _ => {
                errors.push(schema_error(
                    stmt.span,
                    format!(
                        "{kind_label} `{name}`: unsupported statement in plugin body"
                    ),
                ));
            }
        }
    }

    if is_builtin_strategy_id(&id) {
        errors.push(schema_error(
            decl_span,
            format!(
                "{kind_label} `{name}` cannot override built-in strategy id `{id}`"
            ),
        ));
    }

    if !errors.is_empty() {
        return Err(errors);
    }

    if !forbid_patterns.is_empty() {
        rules.push(DeclarativeRule::ForbidPatterns(forbid_patterns));
    }

    Ok(OvenDeclarativeStrategy {
        id,
        pillar,
        description,
        code,
        severity,
        custom_message,
        repair_hint,
        target_filter,
        enabled,
        rules,
    })
}

fn extract_string_list_strict(expr: &Expr, out: &mut Vec<String>) -> Result<(), &'static str> {
    match expr {
        Expr::Str(s) => {
            out.push(s.clone());
            Ok(())
        }
        Expr::List(es) | Expr::Tuple(es) | Expr::Set(es) => {
            for e in es {
                match &e.node {
                    Expr::Str(s) => out.push(s.clone()),
                    _ => return Err("must be a string or list of strings"),
                }
            }
            Ok(())
        }
        _ => Err("must be a string or list of strings"),
    }
}

fn parse_declarative_cond(
    expr: &Expr,
    rules: &mut Vec<DeclarativeRule>,
    forbid_patterns: &mut Vec<String>,
) -> bool {
    match expr {
        Expr::Binary {
            op,
            lhs,
            rhs,
        } if matches!(op, BinOp::Ge | BinOp::Gt) => {
            if let (Expr::Ident(id), Expr::Int(n)) = (&lhs.node, &rhs.node)
                && (id.eq_ignore_ascii_case("secparam") || id.eq_ignore_ascii_case("lambda"))
                && *n >= 0
            {
                let strict = matches!(op, BinOp::Gt);
                rules.push(DeclarativeRule::MinSecParam { min: *n, strict });
                return true;
            }
            false
        }
        Expr::Ident(id) if id.eq_ignore_ascii_case("has_verify") => {
            rules.push(DeclarativeRule::RequireVerify);
            true
        }
        Expr::Ident(id) if id.eq_ignore_ascii_case("has_replay_guard") => {
            rules.push(DeclarativeRule::RequireReplayGuard);
            true
        }
        Expr::Call { callee, args, .. } => {
            let cname = match &callee.node {
                Expr::Ident(s) => s.to_ascii_lowercase(),
                _ => String::new(),
            };
            if matches!(cname.as_str(), "forbid" | "disallow" | "flag_pattern") {
                for a in args {
                    if extract_string_list_strict(&a.value.node, forbid_patterns).is_err() {
                        return false;
                    }
                }
                !args.is_empty()
            } else if cname == "require_verify" {
                rules.push(DeclarativeRule::RequireVerify);
                true
            } else {
                false
            }
        }
        _ => false,
    }
}

impl AttackStrategy for OvenDeclarativeStrategy {
    fn id(&self) -> &str {
        &self.id
    }

    fn pillar(&self) -> &str {
        &self.pillar
    }

    fn description(&self) -> &str {
        &self.description
    }

    fn run(&self, source: &SourceFile, ir: &TypedIr) -> Vec<PluginFinding> {
        if !self.enabled {
            return Vec::new();
        }
        let mut findings = Vec::new();
        let items = if source.items.is_empty() {
            &ir.ast.items
        } else {
            &source.items
        };
        let decls = collect_top_decls(items);

        for rule in &self.rules {
            match rule {
                DeclarativeRule::RequireVerify => {
                    for proto in &ir.proto_items {
                        if !proto.has_verify {
                            findings.push(PluginFinding {
                                strategy_id: self.id.clone(),
                                pillar: self.pillar.clone(),
                                code: self.code.clone(),
                                severity: self.severity.clone(),
                                target: proto.name.clone(),
                                message: self.custom_message.clone().unwrap_or_else(|| {
                                    format!(
                                        "Plugin `{}`: protocol `{}` is missing a `verify` check.",
                                        self.id, proto.name
                                    )
                                }),
                                witness: Some(format!("proto `{}` has_verify=false", proto.name)),
                                repair_hint: self.repair_hint.clone().or_else(|| {
                                    Some("Add a dominating `verify ... else abort(...)` check.".to_string())
                                }),
                                reexecuted_verified: false,
                            });
                        }
                    }
                }
                DeclarativeRule::RequireReplayGuard => {
                    for proto in &ir.proto_items {
                        if !proto.has_replay_guard {
                            findings.push(PluginFinding {
                                strategy_id: self.id.clone(),
                                pillar: self.pillar.clone(),
                                code: self.code.clone(),
                                severity: self.severity.clone(),
                                target: proto.name.clone(),
                                message: self.custom_message.clone().unwrap_or_else(|| {
                                    format!(
                                        "Plugin `{}`: protocol `{}` is missing a replay guard.",
                                        self.id, proto.name
                                    )
                                }),
                                witness: Some(format!(
                                    "proto `{}` has_replay_guard=false",
                                    proto.name
                                )),
                                repair_hint: self.repair_hint.clone().or_else(|| {
                                    Some("Track monotonic round/session state and verify freshness.".to_string())
                                }),
                                reexecuted_verified: false,
                            });
                        }
                    }
                }
                DeclarativeRule::MinSecParam { min: min_bits, strict } => {
                    for decl in &decls {
                        if let TopDecl::SecParam {
                            name,
                            default: Some(def),
                        } = &decl.node
                        {
                            if let Expr::Int(val) = def.node {
                                let violated = if *strict {
                                    val <= *min_bits
                                } else {
                                    val < *min_bits
                                };
                                if violated {
                                    let cmp_op = if *strict { "<=" } else { "<" };
                                    let req_desc = if *strict {
                                        format!("strictly above {min_bits} bits")
                                    } else {
                                        format!("at least {min_bits} bits")
                                    };
                                    findings.push(PluginFinding {
                                        strategy_id: self.id.clone(),
                                        pillar: self.pillar.clone(),
                                        code: self.code.clone(),
                                        severity: self.severity.clone(),
                                        target: name.clone(),
                                        message: self.custom_message.clone().unwrap_or_else(|| {
                                            format!(
                                                "Plugin `{}`: secparam `{name}` = {val} must be {req_desc}.",
                                                self.id
                                            )
                                        }),
                                        witness: Some(format!(
                                            "secparam {name} = {val} {cmp_op} {min_bits}"
                                        )),
                                        repair_hint: self.repair_hint.clone().or_else(|| {
                                            let target_bits = if *strict {
                                                min_bits.saturating_add(1)
                                            } else {
                                                *min_bits
                                            };
                                            Some(format!(
                                                "Increase `{name}` to at least {target_bits} bits."
                                            ))
                                        }),
                                        reexecuted_verified: false,
                                    });
                                }
                            }
                        }
                    }
                }
                DeclarativeRule::ForbidAdmit => {
                    for thm in &ir.theorem_items {
                        if thm.admit_count > 0 {
                            findings.push(PluginFinding {
                                strategy_id: self.id.clone(),
                                pillar: self.pillar.clone(),
                                code: self.code.clone(),
                                severity: self.severity.clone(),
                                target: thm.name.clone(),
                                message: self.custom_message.clone().unwrap_or_else(|| {
                                    format!(
                                        "Plugin `{}`: theorem `{}` contains {} unadmitted/admit placeholder(s).",
                                        self.id, thm.name, thm.admit_count
                                    )
                                }),
                                witness: Some(format!("admit_count={}", thm.admit_count)),
                                repair_hint: self.repair_hint.clone().or_else(|| {
                                    Some("Replace `admit` with a completed proof hop or reduction.".to_string())
                                }),
                                reexecuted_verified: false,
                            });
                        }
                    }
                }
                DeclarativeRule::ForbidPatterns(patterns) => {
                    let mut matched_targets: BTreeSet<(String, String)> = BTreeSet::new();
                    for decl in &decls {
                        // Never match inside Detector / AttackModel plugin definitions themselves!
                        if matches!(
                            decl.node,
                            TopDecl::Detector { .. } | TopDecl::AttackModel { .. }
                        ) {
                            continue;
                        }
                        if let Some((target_name, serialized)) = decl_name_and_text(&decl.node) {
                            let lower_text = serialized.to_ascii_lowercase();
                            for pat in patterns {
                                if !pat.is_empty()
                                    && lower_text.contains(&pat.to_ascii_lowercase())
                                    && matched_targets.insert((target_name.clone(), pat.clone()))
                                {
                                    findings.push(PluginFinding {
                                        strategy_id: self.id.clone(),
                                        pillar: self.pillar.clone(),
                                        code: self.code.clone(),
                                        severity: self.severity.clone(),
                                        target: target_name.clone(),
                                        message: self.custom_message.clone().unwrap_or_else(|| {
                                            format!(
                                                "Plugin `{}`: disallowed primitive/mode/pattern `{pat}` detected in `{target_name}`.",
                                                self.id
                                            )
                                        }),
                                        witness: Some(format!("matched pattern `{pat}` in `{target_name}`")),
                                        repair_hint: self.repair_hint.clone().or_else(|| {
                                            Some(format!("Replace `{pat}` with an approved IND-CPA/AEAD or collision-resistant primitive."))
                                        }),
                                        reexecuted_verified: false,
                                    });
                                }
                            }
                        }
                    }
                }
            }
        }

        if let Some(ref tf) = self.target_filter {
            findings.retain(|f| f.target.eq_ignore_ascii_case(tf));
        }

        findings
    }
}

fn decl_name_and_text(decl: &TopDecl) -> Option<(String, String)> {
    let name = match decl {
        TopDecl::Protocol { name, .. }
        | TopDecl::Fn { name, .. }
        | TopDecl::Scheme { name, .. }
        | TopDecl::SchemeAlias { name, .. }
        | TopDecl::ZkTx { name, .. }
        | TopDecl::Stub { name, .. }
        | TopDecl::SBox { name, .. }
        | TopDecl::Functionality { name, .. }
        | TopDecl::Game { name, .. }
        | TopDecl::Reduction { name, .. }
        | TopDecl::Simulator { name, .. }
        | TopDecl::Oracle { name, .. }
        | TopDecl::Assumption { name, .. }
        | TopDecl::Scenario { name, .. }
        | TopDecl::Test { name, .. }
        | TopDecl::Property { name, .. }
        | TopDecl::Theorem { name, .. }
        | TopDecl::Lemma { name, .. }
        | TopDecl::Const { name, .. } => name.clone(),
        TopDecl::Bench { name, .. } => name.clone().unwrap_or_else(|| "<bench>".to_string()),
        TopDecl::Impl { path, .. } => {
            if path.is_empty() {
                "<impl>".to_string()
            } else {
                path.join(".")
            }
        }
        TopDecl::Refine { target, .. } => target.clone(),
        _ => return None,
    };
    let mut tokens = Vec::new();
    collect_top_decl_tokens(decl, &mut tokens);
    Some((name, tokens.join(" ")))
}

fn push_token(out: &mut Vec<String>, s: &str) {
    if !s.is_empty() {
        out.push(s.to_string());
    }
}

fn collect_attrs_tokens(attrs: &[Attr], out: &mut Vec<String>) {
    for a in attrs {
        push_token(out, &a.name);
        for arg in &a.args {
            if let Some(n) = &arg.name {
                push_token(out, n);
            }
            collect_expr_tokens(&arg.value.node, out);
        }
    }
}

fn collect_type_tokens(ty: &TypeExpr, out: &mut Vec<String>) {
    match ty {
        TypeExpr::Named { path, args } => {
            for p in path {
                push_token(out, p);
            }
            if path.len() > 1 {
                push_token(out, &path.join("."));
            }
            for a in args {
                collect_type_arg_tokens(a, out);
            }
        }
        TypeExpr::Bits(Some(e)) | TypeExpr::Word(e) => collect_expr_tokens(&e.node, out),
        TypeExpr::Bits(None) => {}
        TypeExpr::Array { elem, len } => {
            collect_type_tokens(elem, out);
            if let Some(l) = len {
                collect_expr_tokens(&l.node, out);
            }
        }
        TypeExpr::Tuple(ts) => {
            for t in ts {
                collect_type_tokens(t, out);
            }
        }
        TypeExpr::Fn { params, ret } => {
            for p in params {
                collect_type_tokens(p, out);
            }
            collect_type_tokens(ret, out);
        }
        TypeExpr::Circuit { input, output } => {
            collect_type_tokens(input, out);
            collect_type_tokens(output, out);
        }
        TypeExpr::Share { inner, threshold } => {
            collect_type_tokens(inner, out);
            collect_expr_tokens(&threshold.node, out);
        }
    }
}

fn collect_type_arg_tokens(arg: &TypeArg, out: &mut Vec<String>) {
    match arg {
        TypeArg::Type(t) => collect_type_tokens(t, out),
        TypeArg::Expr(e) => collect_expr_tokens(&e.node, out),
        TypeArg::Named { name, value } => {
            push_token(out, name);
            collect_type_arg_tokens(value, out);
        }
        TypeArg::Star => {}
    }
}

fn collect_params_tokens(params: &[Param], out: &mut Vec<String>) {
    for p in params {
        push_token(out, &p.name);
        if let Some(ty) = &p.ty {
            collect_type_tokens(ty, out);
        }
        if let Some(def) = &p.default {
            collect_expr_tokens(&def.node, out);
        }
    }
}

fn collect_pattern_tokens(pat: &Pattern, out: &mut Vec<String>) {
    match pat {
        Pattern::Ident(s) => push_token(out, s),
        Pattern::Wildcard => {}
        Pattern::Tuple(ps) => {
            for p in ps {
                collect_pattern_tokens(p, out);
            }
        }
        Pattern::Index { base, index } => {
            push_token(out, base);
            collect_expr_tokens(&index.node, out);
        }
        Pattern::Field { base, field } => {
            push_token(out, base);
            push_token(out, field);
            push_token(out, &format!("{base}.{field}"));
        }
        Pattern::Literal(e) => collect_expr_tokens(&e.node, out),
        Pattern::Constructor { name, args } => {
            push_token(out, name);
            for a in args {
                collect_pattern_tokens(a, out);
            }
        }
    }
}

fn field_chain(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(s) => Some(s.clone()),
        Expr::Field { base, field } => Some(format!("{}.{field}", field_chain(&base.node)?)),
        _ => None,
    }
}

fn collect_expr_tokens(expr: &Expr, out: &mut Vec<String>) {
    match expr {
        Expr::Int(n) => push_token(out, &n.to_string()),
        Expr::BigInt(s) => push_token(out, s),
        Expr::Float(f) => push_token(out, &f.to_string()),
        Expr::Bool(b) => push_token(out, if *b { "true" } else { "false" }),
        Expr::Str(s) => push_token(out, s),
        Expr::Bits { raw, .. } => push_token(out, raw),
        Expr::HexBytes(_) => {}
        Expr::Ident(s) => push_token(out, s),
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => collect_expr_tokens(&expr.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_tokens(&lhs.node, out);
            collect_expr_tokens(&rhs.node, out);
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            collect_expr_tokens(&callee.node, out);
            for (k, v) in using {
                push_token(out, k);
                collect_expr_tokens(&v.node, out);
            }
            for a in args {
                if let Some(n) = &a.name {
                    push_token(out, n);
                }
                collect_expr_tokens(&a.value.node, out);
            }
        }
        Expr::Field { base, field } => {
            if let Some(chain) = field_chain(expr) {
                push_token(out, &chain);
            }
            collect_expr_tokens(&base.node, out);
            push_token(out, field);
        }
        Expr::Index { base, index } => {
            collect_expr_tokens(&base.node, out);
            collect_expr_tokens(&index.node, out);
        }
        Expr::Slice { base, start, end } => {
            collect_expr_tokens(&base.node, out);
            if let Some(s) = start {
                collect_expr_tokens(&s.node, out);
            }
            if let Some(e) = end {
                collect_expr_tokens(&e.node, out);
            }
        }
        Expr::Range { start, end, .. } => {
            collect_expr_tokens(&start.node, out);
            collect_expr_tokens(&end.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_expr_tokens(&x.node, out);
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                collect_expr_tokens(&k.node, out);
                collect_expr_tokens(&v.node, out);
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
            collect_expr_tokens(&elem.node, out);
            collect_pattern_tokens(var, out);
            collect_expr_tokens(&iter.node, out);
            if let Some(f) = filter {
                collect_expr_tokens(&f.node, out);
            }
        }
        Expr::Lambda { params, body } => {
            collect_params_tokens(params, out);
            match body {
                LambdaBody::Expr(e) => collect_expr_tokens(&e.node, out),
                LambdaBody::Block(ss) => collect_stmts_tokens(ss, out),
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_expr_tokens(&cond.node, out);
            collect_expr_tokens(&then_expr.node, out);
            collect_expr_tokens(&else_expr.node, out);
        }
        Expr::Realizes { proto, func } => {
            collect_expr_tokens(&proto.node, out);
            collect_expr_tokens(&func.node, out);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            collect_expr_tokens(&construction.node, out);
            collect_expr_tokens(&ideal.node, out);
            if let Some(sim) = simulator {
                collect_expr_tokens(&sim.node, out);
            }
        }
    }
}

fn collect_stmts_tokens(stmts: &[Spanned<Stmt>], out: &mut Vec<String>) {
    for st in stmts {
        collect_stmt_tokens(&st.node, out);
    }
}

fn collect_stmt_tokens(stmt: &Stmt, out: &mut Vec<String>) {
    match stmt {
        Stmt::Assign { pattern, ty, value } => {
            collect_pattern_tokens(pattern, out);
            if let Some(t) = ty {
                collect_type_tokens(t, out);
            }
            collect_expr_tokens(&value.node, out);
        }
        Stmt::Sample { pattern, dist } => {
            collect_pattern_tokens(pattern, out);
            collect_expr_tokens(&dist.node, out);
        }
        Stmt::Recv { pattern, source, .. } => {
            collect_pattern_tokens(pattern, out);
            collect_expr_tokens(&source.node, out);
        }
        Stmt::Verify { cond, abort_msg } => {
            collect_expr_tokens(&cond.node, out);
            if let Some(m) = abort_msg {
                push_token(out, m);
            }
        }
        Stmt::Assert { cond, msg } => {
            collect_expr_tokens(&cond.node, out);
            if let Some(m) = msg {
                push_token(out, m);
            }
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for x in xs {
                collect_expr_tokens(&x.node, out);
            }
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) | Stmt::StepRound { round: e } => {
            collect_expr_tokens(&e.node, out);
        }
        Stmt::Deliver { party, msg } => {
            push_token(out, party);
            collect_expr_tokens(&msg.node, out);
        }
        Stmt::Leak(args) | Stmt::Plot { args } => {
            for a in args {
                if let Some(n) = &a.name {
                    push_token(out, n);
                }
                collect_expr_tokens(&a.value.node, out);
            }
        }
        Stmt::Send { msg, to } => {
            collect_expr_tokens(&msg.node, out);
            push_token(out, to);
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => collect_expr_tokens(&e.node, out),
        Stmt::Return(None) | Stmt::Break(None) | Stmt::Continue => {}
        Stmt::Abort(Some(m)) => push_token(out, m),
        Stmt::Abort(None) => {}
        Stmt::For { var, iter, body } => {
            collect_pattern_tokens(var, out);
            collect_expr_tokens(&iter.node, out);
            collect_stmts_tokens(body, out);
        }
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => {
            collect_expr_tokens(&cond.node, out);
            if let Some(ei) = expected_iters {
                collect_expr_tokens(&ei.node, out);
            }
            collect_stmts_tokens(body, out);
        }
        Stmt::Loop { body } => collect_stmts_tokens(body, out),
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_expr_tokens(&cond.node, out);
            collect_stmts_tokens(then_branch, out);
            if let Some(eb) = else_branch {
                collect_stmts_tokens(eb, out);
            }
        }
        Stmt::Match { scrutinee, arms } => {
            collect_expr_tokens(&scrutinee.node, out);
            for (pat, body) in arms {
                collect_pattern_tokens(pat, out);
                collect_stmts_tokens(body, out);
            }
        }
        Stmt::Time {
            expr,
            iters,
            device,
        } => {
            collect_expr_tokens(&expr.node, out);
            if let Some(it) = iters {
                collect_expr_tokens(&it.node, out);
            }
            if let Some(d) = device {
                push_token(out, d);
            }
        }
        Stmt::BigO { target, vary } => {
            collect_expr_tokens(&target.node, out);
            for (k, v) in vary {
                push_token(out, k);
                collect_expr_tokens(&v.node, out);
            }
        }
    }
}

fn collect_proto_stmts_tokens(stmts: &[Spanned<ProtoStmt>], out: &mut Vec<String>) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(fields) => {
                for (k, v) in fields {
                    push_token(out, k);
                    collect_expr_tokens(&v.node, out);
                }
            }
            ProtoStmt::ManualRound { body, .. } => collect_proto_stmts_tokens(body, out),
            ProtoStmt::LoopRound { var, range, body } => {
                push_token(out, var);
                collect_expr_tokens(&range.node, out);
                collect_proto_stmts_tokens(body, out);
            }
            ProtoStmt::Phase { name, body } => {
                push_token(out, name);
                collect_proto_stmts_tokens(body, out);
            }
            ProtoStmt::PartyBlock { party, body } => {
                push_token(out, party);
                collect_stmts_tokens(body, out);
            }
            ProtoStmt::SendArrow { from, to, msg } => {
                push_token(out, from);
                push_token(out, to);
                collect_expr_tokens(&msg.node, out);
            }
            ProtoStmt::OnHandler {
                trigger,
                args,
                guard,
                body,
            } => {
                push_token(out, trigger);
                for a in args {
                    collect_expr_tokens(&a.node, out);
                }
                if let Some(g) = guard {
                    collect_expr_tokens(&g.node, out);
                }
                collect_stmts_tokens(body, out);
            }
            ProtoStmt::Stmt(s) => collect_stmt_tokens(s, out),
        }
    }
}

fn collect_game_patches_tokens(patches: &[Spanned<GamePatch>], out: &mut Vec<String>) {
    for p in patches {
        match &p.node {
            GamePatch::Replace {
                target,
                replacement,
            } => {
                collect_expr_tokens(&target.node, out);
                collect_expr_tokens(&replacement.node, out);
            }
            GamePatch::OnHandler {
                trigger,
                args,
                guard,
                body,
            } => {
                push_token(out, trigger);
                for a in args {
                    collect_expr_tokens(&a.node, out);
                }
                if let Some(g) = guard {
                    collect_expr_tokens(&g.node, out);
                }
                collect_stmts_tokens(body, out);
            }
            GamePatch::Stmt(s) => collect_stmt_tokens(s, out),
        }
    }
}

fn collect_proof_items_tokens(items: &[Spanned<ProofItem>], out: &mut Vec<String>) {
    for item in items {
        match &item.node {
            ProofItem::Case {
                parties,
                using,
                body,
                ..
            } => {
                for p in parties {
                    push_token(out, p);
                }
                if let Some(u) = using {
                    collect_expr_tokens(&u.node, out);
                }
                collect_proof_items_tokens(body, out);
            }
            ProofItem::Game {
                name,
                base,
                patches,
                body,
            } => {
                push_token(out, name);
                if let Some(b) = base {
                    collect_expr_tokens(&b.node, out);
                }
                collect_game_patches_tokens(patches, out);
                collect_stmts_tokens(body, out);
            }
            ProofItem::HopChain { start, hops } => {
                collect_expr_tokens(&start.node, out);
                for h in hops {
                    collect_expr_tokens(&h.target.node, out);
                    push_token(out, &h.strategy.kind);
                    push_token(out, &h.strategy.detail);
                    for a in &h.strategy.args {
                        collect_expr_tokens(&a.node, out);
                    }
                    if let Some(l) = &h.loss {
                        collect_expr_tokens(&l.node, out);
                    }
                    if let Some(l) = &h.strategy.loss {
                        collect_expr_tokens(&l.node, out);
                    }
                }
            }
            ProofItem::ByStrategy(s) => {
                push_token(out, &s.kind);
                push_token(out, &s.detail);
                for a in &s.args {
                    collect_expr_tokens(&a.node, out);
                }
                if let Some(l) = &s.loss {
                    collect_expr_tokens(&l.node, out);
                }
            }
            ProofItem::CheckBound { lhs, rhs } => {
                collect_expr_tokens(&lhs.node, out);
                collect_expr_tokens(&rhs.node, out);
            }
            ProofItem::Stmt(s) => collect_stmt_tokens(s, out),
        }
    }
}

fn collect_theorem_headers_tokens(headers: &TheoremHeaders, out: &mut Vec<String>) {
    for e in &headers.requires {
        collect_expr_tokens(&e.node, out);
    }
    for e in &headers.assuming {
        collect_expr_tokens(&e.node, out);
    }
    if let Some(t) = &headers.threat {
        push_token(out, t);
    }
    if let Some(c) = &headers.claim {
        collect_expr_tokens(&c.node, out);
    }
    if let Some(b) = &headers.bound {
        collect_expr_tokens(&b.node, out);
    }
}

fn collect_top_decl_tokens(decl: &TopDecl, out: &mut Vec<String>) {
    match decl {
        TopDecl::Fn {
            attrs,
            name,
            params,
            ret,
            decreases,
            body,
            ..
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_params_tokens(params, out);
            if let Some(r) = ret {
                collect_type_tokens(r, out);
            }
            if let Some(d) = decreases {
                collect_expr_tokens(&d.node, out);
            }
            collect_stmts_tokens(body, out);
        }
        TopDecl::Protocol {
            attrs,
            name,
            params,
            parties,
            realizes,
            requires,
            assuming,
            threat,
            oracles,
            channels,
            body,
            ..
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_params_tokens(params, out);
            for p in parties {
                push_token(out, p);
            }
            if let Some(r) = realizes {
                collect_expr_tokens(&r.node, out);
            }
            for e in requires.iter().chain(assuming.iter()) {
                collect_expr_tokens(&e.node, out);
            }
            if let Some(t) = threat {
                push_token(out, t);
            }
            for (k, v) in oracles {
                push_token(out, k);
                collect_expr_tokens(&v.node, out);
            }
            for c in channels {
                push_token(out, &c.node);
            }
            collect_proto_stmts_tokens(body, out);
        }
        TopDecl::Functionality {
            attrs,
            name,
            params,
            parties,
            state,
            leakage,
            body,
            ..
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_params_tokens(params, out);
            for p in parties {
                push_token(out, p);
            }
            for (k, v) in state {
                push_token(out, k);
                collect_expr_tokens(&v.node, out);
            }
            for (k, ty) in leakage {
                push_token(out, k);
                if let Some(t) = ty {
                    collect_type_tokens(t, out);
                }
            }
            collect_proto_stmts_tokens(body, out);
        }
        TopDecl::Scheme {
            attrs,
            name,
            params,
            kinds,
            bounds,
            body,
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_params_tokens(params, out);
            for k in kinds.iter().chain(bounds.iter()) {
                push_token(out, k);
            }
            for item in body {
                collect_top_decl_tokens(&item.node, out);
            }
        }
        TopDecl::SchemeAlias { attrs, name, value } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_expr_tokens(&value.node, out);
        }
        TopDecl::Impl {
            attrs,
            path,
            for_ty,
            where_clause,
            body,
        } => {
            collect_attrs_tokens(attrs, out);
            for p in path {
                push_token(out, p);
            }
            if path.len() > 1 {
                push_token(out, &path.join("."));
            }
            if let Some(t) = for_ty {
                collect_type_tokens(t, out);
            }
            if let Some(w) = where_clause {
                collect_expr_tokens(&w.node, out);
            }
            for item in body {
                collect_top_decl_tokens(&item.node, out);
            }
        }
        TopDecl::ZkTx {
            attrs,
            name,
            public_params,
            private_params,
            state,
            requires,
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_params_tokens(public_params, out);
            collect_params_tokens(private_params, out);
            for (k, v) in state {
                push_token(out, k);
                collect_expr_tokens(&v.node, out);
            }
            collect_stmts_tokens(requires, out);
        }
        TopDecl::Stub {
            attrs,
            name,
            params,
            ty,
            as_ideal,
            body,
            ..
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_params_tokens(params, out);
            if let Some(t) = ty {
                collect_type_tokens(t, out);
            }
            if let Some(id) = as_ideal {
                push_token(out, &id.node.name);
                for a in &id.node.args {
                    push_token(out, a);
                }
            }
            collect_stmts_tokens(body, out);
        }
        TopDecl::SBox {
            attrs,
            name,
            param,
            ret,
            where_binds,
            table,
            body,
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_params_tokens(std::slice::from_ref(param), out);
            if let Some(r) = ret {
                collect_type_tokens(r, out);
            }
            for (k, v) in where_binds {
                push_token(out, k);
                collect_expr_tokens(&v.node, out);
            }
            if let Some(tbl) = table {
                for e in tbl {
                    collect_expr_tokens(&e.node, out);
                }
            }
            collect_stmts_tokens(body, out);
        }
        TopDecl::Game {
            attrs,
            name,
            params,
            base,
            patches,
            body,
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_params_tokens(params, out);
            if let Some(b) = base {
                collect_expr_tokens(&b.node, out);
            }
            collect_game_patches_tokens(patches, out);
            collect_stmts_tokens(body, out);
        }
        TopDecl::Reduction {
            attrs,
            name,
            params,
            assumption,
            body,
            methods,
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_params_tokens(params, out);
            if let Some(a) = assumption {
                collect_expr_tokens(&a.node, out);
            }
            collect_stmts_tokens(body, out);
            for m in methods {
                collect_top_decl_tokens(&m.node, out);
            }
        }
        TopDecl::Simulator {
            attrs,
            name,
            for_proto,
            realizing,
            body,
            ..
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_expr_tokens(&for_proto.node, out);
            collect_expr_tokens(&realizing.node, out);
            collect_stmts_tokens(body, out);
        }
        TopDecl::Oracle {
            attrs,
            name,
            params,
            ty,
            body,
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_params_tokens(params, out);
            if let Some(t) = ty {
                collect_type_tokens(t, out);
            }
            collect_stmts_tokens(body, out);
        }
        TopDecl::Assumption {
            attrs,
            name,
            params,
            body,
            games,
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_params_tokens(params, out);
            collect_stmts_tokens(body, out);
            for g in games {
                collect_top_decl_tokens(&g.node, out);
            }
        }
        TopDecl::Scenario {
            attrs,
            name,
            target,
            inputs,
            parties,
            attacks,
            steps,
            expects,
            ..
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_expr_tokens(&target.node, out);
            for p in parties {
                push_token(out, p);
            }
            for inp in inputs {
                for t in &inp.node.target {
                    push_token(out, t);
                }
                match &inp.node.kind {
                    InputBindKind::Exact(e) | InputBindKind::Generator(e) => {
                        collect_expr_tokens(&e.node, out);
                    }
                    InputBindKind::Random { dist, constraint } => {
                        collect_expr_tokens(&dist.node, out);
                        if let Some(c) = constraint {
                            collect_expr_tokens(&c.node, out);
                        }
                    }
                    InputBindKind::Coins {
                        label,
                        round,
                        value,
                    } => {
                        push_token(out, label);
                        if let Some(r) = round {
                            collect_expr_tokens(&r.node, out);
                        }
                        collect_expr_tokens(&value.node, out);
                    }
                }
            }
            for atk in attacks {
                push_token(out, &atk.node.name);
                collect_stmts_tokens(&atk.node.body, out);
            }
            collect_stmts_tokens(steps, out);
            for e in expects {
                collect_expr_tokens(&e.node, out);
            }
        }
        TopDecl::Test { attrs, name, body }
        | TopDecl::Property {
            attrs, name, body, ..
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_stmts_tokens(body, out);
        }
        TopDecl::Bench { attrs, name, body } => {
            collect_attrs_tokens(attrs, out);
            if let Some(n) = name {
                push_token(out, n);
            }
            collect_stmts_tokens(body, out);
        }
        TopDecl::Theorem {
            attrs,
            name,
            params,
            headers,
            proof,
            refine,
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_params_tokens(params, out);
            collect_theorem_headers_tokens(headers, out);
            collect_proof_items_tokens(proof, out);
            collect_stmts_tokens(refine, out);
        }
        TopDecl::Lemma {
            attrs,
            name,
            params,
            headers,
            proof,
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_params_tokens(params, out);
            collect_theorem_headers_tokens(headers, out);
            collect_proof_items_tokens(proof, out);
        }
        TopDecl::Const { name, ty, value } => {
            push_token(out, name);
            if let Some(t) = ty {
                collect_type_tokens(t, out);
            }
            collect_expr_tokens(&value.node, out);
        }
        TopDecl::Refine { target, body } => {
            push_token(out, target);
            collect_stmts_tokens(body, out);
        }
        TopDecl::Stmt(s) => collect_stmt_tokens(s, out),
        _ => {}
    }
}
