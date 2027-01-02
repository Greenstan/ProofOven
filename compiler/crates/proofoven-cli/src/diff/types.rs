use serde::Serialize;
use std::collections::BTreeSet;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct DeclEntry {
    pub kind: String,
    pub name: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct BodyDiff {
    pub kind: String,
    pub name: String,
    pub summary: String,
}

#[derive(Debug, Clone, Default)]
pub(super) struct ProtoMeta {
    pub(super) threat: Option<String>,
    pub(super) assuming: BTreeSet<String>,
    pub(super) requires: BTreeSet<String>,
    pub(super) oracles: BTreeSet<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ProtoDiff {
    pub name: String,
    pub status: String, // "changed" | "added" | "removed"
    pub threat_v1: Option<String>,
    pub threat_v2: Option<String>,
    pub assuming_added: Vec<String>,
    pub assuming_removed: Vec<String>,
    pub requires_added: Vec<String>,
    pub requires_removed: Vec<String>,
    pub oracles_added: Vec<String>,
    pub oracles_removed: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct BigOShift {
    pub target: String,
    pub field: String,
    pub v1: String,
    pub v2: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct SecurityDelta {
    pub metric: String,
    pub target: String,
    pub v1_bits: Option<f64>,
    pub v2_bits: Option<f64>,
    pub delta_bits: Option<f64>,
    pub v1_bottleneck: Option<String>,
    pub v2_bottleneck: Option<String>,
    pub changed: bool,
    pub regressed: bool,
}
