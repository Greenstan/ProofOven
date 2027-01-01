#![forbid(unsafe_code)]
//! ProofOven Reference Symbolic Engines & Registry (Spec 17 Wave W5).
//!
//! Provides:
//! - Unified `EngineRegistry` (`registry.rs`) covering all 11 backends.
//! - Fail-closed external engine status parsers (`status.rs`).
//! - Audited `.oven` -> `SymbolicProtocolModel` lowering with identifier
//!   sanitization and obligation derivation (`ir_model.rs`).
//! - Audited Tamarin `1.12.0` (`.spthy`) and ProVerif `2.05` (`.pv`) translators
//!   and subprocess runners with defect guards `#917` and `P4` (`tamarin.rs`,
//!   `proverif.rs`).
//! - Independent deterministic Dolev–Yao attack-trace replay (`replay.rs`).
//! - Multi-engine agreement combiner, bug-bundle writer, and O12
//!   self-consistency suite (`combine.rs`).

pub mod combine;
pub mod ir_model;
pub mod proverif;
pub mod registry;
pub mod replay;
pub mod status;
pub mod tamarin;

pub use combine::{
    combine_reports, run_o12_self_consistency, verify_symbolic_protocol,
    CombinedVerificationResult, EngineSelection, EngineVerdictKind, O12Report, VerifyOptions,
};
pub use ir_model::{
    escape_string_tag, lower_named_protocol, lower_to_symbolic_model, resolve_call_args,
    sanitize_ident, ModelError, ProtocolRole, RecvExpect, RecvPatternItem, RoleStep,
    SecurityObligation, SymTerm, SymbolicFragment, SymbolicProtocolModel, ThreatModel,
};
pub use proverif::{
    run_proverif, translate_to_proverif, translate_to_proverif_with_mode, validate_proverif_model,
    ProVerifExecError, ProVerifRunOptions, TranslatedProVerif,
};
pub use registry::{
    augmented_path_env, availability_to_toolchain_record, find_executable_in_dirs,
    parse_proverif_version, parse_tamarin_version, EngineAvailability, EngineDescriptor,
    EngineModel, EngineRegistry, InvocationMode, TrustLevel,
};
pub use replay::{replay_symbolic_attack, ReplayVerification};
pub use status::{
    parse_cryptoverif_status, parse_lean4_status, parse_proverif_status, parse_smtlib2_status,
    parse_tamarin_status, parse_tamarin_status_for_file, ObligationKind, ObligationStatus,
    OverallEngineStatus, ParsedAttackWitness, ParsedEngineReport, WitnessKind,
};
pub use tamarin::{
    run_tamarin, swap_diff_in_model, translate_to_tamarin, translate_to_tamarin_with_mode,
    validate_tamarin_model, TamarinExecError, TamarinRunOptions, TranslatedTamarin,
};
