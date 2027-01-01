#![forbid(unsafe_code)]

//! Conference artifact verification, `ArtifactBadgeV1` receipts, and SVG badge rendering.

mod badge;
mod runner;
mod stage4;
mod strict_audit;
mod verify_file;

pub use badge::{
    render_verification_badge_svg, ArtifactBadgeV1, ArtifactFileReport, StrictAuditSummary,
    VerifyArtifactOptions,
};
pub use runner::cmd_verify_artifact;
