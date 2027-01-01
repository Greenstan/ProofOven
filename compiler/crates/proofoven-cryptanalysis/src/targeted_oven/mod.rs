//! Extraction of concrete Mode-B cryptanalysis targets from `target.json`,
//! `.oven` programs (constants, scenarios, S-box declarations), and execution
//! traces (`.oventrace.jsonl` v1 legacy events and v2 structured records).

mod oven_extract;
mod params_io;
mod trace_scan;
mod trace_targets;
mod value_conv;

pub use oven_extract::extract_targets_from_oven;
pub use params_io::{apply_params_multi, load_target_document, OvenExtraction, TargetDocument};
pub use trace_scan::{parse_trace_jsonl, TraceMetaV2};
pub use trace_targets::{broadcast_target, extract_targets_from_trace, targets_from_views_and_trace};
pub use value_conv::{target_from_value, value_to_json};
