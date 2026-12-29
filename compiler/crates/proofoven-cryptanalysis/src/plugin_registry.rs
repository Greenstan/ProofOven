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

/// Registry managing built-in and dynamically loaded `.oven` attack/detector strategies.
pub struct DetectorRegistry {
    strategies: Vec<Box<dyn AttackStrategy>>,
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
        }
    }

    /// Create a `DetectorRegistry` pre-populated with built-in strategies:
    /// `under_constrained_zk`, `concurrent_ros`, `wide_trail_aes`, and `protocol_falsifier`.
    pub fn with_builtins() -> Self {
        let mut reg = Self::new();
        reg.register_strategy(Box::new(UnderConstrainedZkStrategy));
        reg.register_strategy(Box::new(ConcurrentRosStrategy));
        reg.register_strategy(Box::new(WideTrailAesStrategy));
        reg.register_strategy(Box::new(ProtocolFalsifierStrategy));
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
                        self.register_strategy(Box::new(plugin));
                        loaded += 1;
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
                        self.register_strategy(Box::new(plugin));
                        loaded += 1;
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
    MinSecParam(i128),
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
                        Expr::Int(n) if n >= 0 => rules.push(DeclarativeRule::MinSecParam(n)),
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
            op: BinOp::Ge | BinOp::Gt,
            lhs,
            rhs,
        } => {
            if let (Expr::Ident(id), Expr::Int(n)) = (&lhs.node, &rhs.node)
                && (id.eq_ignore_ascii_case("secparam") || id.eq_ignore_ascii_case("lambda"))
                && *n >= 0
            {
                rules.push(DeclarativeRule::MinSecParam(*n));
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
                DeclarativeRule::MinSecParam(min_bits) => {
                    for decl in &decls {
                        if let TopDecl::SecParam {
                            name,
                            default: Some(def),
                        } = &decl.node
                        {
                            if let Expr::Int(val) = def.node {
                                if val < *min_bits {
                                    findings.push(PluginFinding {
                                        strategy_id: self.id.clone(),
                                        pillar: self.pillar.clone(),
                                        code: self.code.clone(),
                                        severity: self.severity.clone(),
                                        target: name.clone(),
                                        message: self.custom_message.clone().unwrap_or_else(|| {
                                            format!(
                                                "Plugin `{}`: secparam `{name}` = {val} is below minimum {min_bits} bits.",
                                                self.id
                                            )
                                        }),
                                        witness: Some(format!("secparam {name} = {val} < {min_bits}")),
                                        repair_hint: self.repair_hint.clone().or_else(|| {
                                            Some(format!("Increase `{name}` to at least {min_bits} bits."))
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
        | TopDecl::ZkTx { name, .. }
        | TopDecl::Stub { name, .. }
        | TopDecl::SBox { name, .. }
        | TopDecl::Functionality { name, .. }
        | TopDecl::Game { name, .. }
        | TopDecl::Reduction { name, .. } => name.clone(),
        _ => return None,
    };
    let text = serde_json::to_string(decl).unwrap_or_default();
    Some((name, text))
}
