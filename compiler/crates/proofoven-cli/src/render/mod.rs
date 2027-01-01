#![forbid(unsafe_code)]

mod attack_report;
mod config;
mod dedup;
mod diagnostics;
mod layout;
mod tables;

pub use attack_report::{
    reconcile_horizon_label, render_attack_report_card, render_horizon_section,
    FINDINGS_DETECTED_VERDICT_LABEL,
};
pub use config::{render_logo_banner, ColorMode, OutputFormat, RenderConfig};
pub use dedup::{deduplicate_witnesses, DeduplicatedAttackView, DeduplicatedWitness};
pub use diagnostics::{
    offset_to_line_col, render_diagnostics, render_parse_errors, render_source_snippet,
};
pub use layout::{display_width, render_card, strip_ansi};
pub use tables::{
    make_table, render_bench_table, render_bigo_table, render_party_views, render_test_table,
    render_trace_table, truncate,
};
