//! Open-world `.oven` `detector` / `attack_model` & `AttackStrategy` plugin registry.

mod builtins;
mod decl_tokens;
mod declarative;
mod declarative_eval;
mod registry;
mod tokens;

pub use declarative::validate_plugin_layer;
pub use registry::{
    AttackStrategy, DetectorRegistry, PluginAuditReport, PluginFinding,
    STATIC_FINDING_VERDICT_LABEL,
};
