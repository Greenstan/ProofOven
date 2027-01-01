use proofoven_ir::{DiagnosticEnvelope, TypedIr};
use proofoven_syntax::*;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

use super::builtins::{
    ConcurrentRosStrategy, ProtocolFalsifierStrategy, UnderConstrainedZkStrategy,
    WideTrailAesStrategy,
};
use super::declarative::{compile_oven_plugin_checked, schema_error, validate_plugin_layer};
use crate::AttackOptions;
use crate::witness::{
    ATTACK_FOUND_VERDICT_LABEL, EpistemicHorizonReceipt, NO_ATTACK_VERDICT_LABEL,
};
use crate::zk_detectors::collect_top_decls;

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

pub(super) fn is_builtin_strategy_id(id: &str) -> bool {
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

