#![forbid(unsafe_code)]

pub mod artifact;
pub mod audit;
pub mod bake;
pub mod bigo;
pub mod cli_docs;
pub mod common;
pub mod compile;
pub mod cook;
pub mod diff;
pub mod doctor;
pub mod estimate;
pub mod exotic;
pub mod kernel;
pub mod kitchen;
pub mod lsp;
pub mod mutate;
pub mod pantry;
pub mod render;
pub mod repl;
pub mod resolve;
pub mod roast;
pub mod rust_codegen;
pub mod sarif;
pub mod scheme_correct;
pub mod studio;
pub mod tui;
pub mod tui_attack;
pub mod workers;

use clap::builder::styling::{AnsiColor, Effects, Styles};
use clap::{CommandFactory, Parser, Subcommand, ValueEnum};
use clap_complete::Shell;
use render::{ColorMode, OutputFormat, RenderConfig};
use std::path::PathBuf;

#[derive(Debug, Clone, Copy, ValueEnum)]
enum FormatArg {
    Rich,
    Plain,
    Json,
    Sarif,
}

impl From<FormatArg> for OutputFormat {
    fn from(value: FormatArg) -> Self {
        match value {
            FormatArg::Rich => OutputFormat::Rich,
            FormatArg::Plain => OutputFormat::Plain,
            FormatArg::Json => OutputFormat::Json,
            FormatArg::Sarif => OutputFormat::Sarif,
        }
    }
}

#[derive(Debug, Clone, Copy, ValueEnum)]
enum ColorArg {
    Auto,
    Always,
    Never,
}

impl From<ColorArg> for ColorMode {
    fn from(value: ColorArg) -> Self {
        match value {
            ColorArg::Auto => ColorMode::Auto,
            ColorArg::Always => ColorMode::Always,
            ColorArg::Never => ColorMode::Never,
        }
    }
}

fn cli_styles() -> Styles {
    Styles::styled()
        .header(AnsiColor::BrightYellow.on_default() | Effects::BOLD)
        .usage(AnsiColor::Yellow.on_default() | Effects::BOLD)
        .literal(AnsiColor::Cyan.on_default() | Effects::BOLD)
        .placeholder(AnsiColor::BrightBlack.on_default())
        .valid(AnsiColor::Green.on_default() | Effects::BOLD)
        .invalid(AnsiColor::Red.on_default() | Effects::BOLD)
        .error(AnsiColor::BrightRed.on_default() | Effects::BOLD)
}

#[derive(Debug, Parser)]
#[command(
    name = "oven",
    version,
    styles = cli_styles(),
    about = "ProofOven — Executable Cryptographic Specification, Falsification & Proof Workbench",
    long_about = None
)]
pub(crate) struct Cli {
    /// Output format (defaults to rich)
    #[arg(long, value_enum, default_value_t = FormatArg::Rich, global = true)]
    format: FormatArg,

    /// Color mode (strictly honors NO_COLOR environment variable)
    #[arg(long, value_enum, default_value_t = ColorArg::Auto, global = true)]
    color: ColorArg,

    /// Reduce non-essential output
    #[arg(short, long, global = true)]
    quiet: bool,

    /// Print extra diagnostic/log details
    #[arg(short, long, global = true)]
    verbose: bool,

    /// RNG seed (decimal u64, 0x-prefixed hex, or `os`/`random` for 256-bit OS entropy)
    #[arg(long, global = true)]
    seed: Option<String>,

    /// Execution backend hint (auto|cpu|gpu)
    #[arg(long, global = true)]
    device: Option<String>,

    /// Fail instead of falling back from VM bytecode compilation to the tree-walker
    #[arg(long = "vm-strict", global = true)]
    vm_strict: bool,

    /// Override path to `ProofOven.kitchen` manifest
    #[arg(long, global = true)]
    manifest: Option<PathBuf>,

    /// Apply `[profile.<name>]` overrides from `ProofOven.kitchen`
    #[arg(long, global = true)]
    profile: Option<String>,

    #[command(subcommand)]
    command: Commands,
}

#[derive(Debug, Subcommand)]
enum Commands {
    /// Scaffold a new ProofOven project
    Init {
        /// Project name and directory
        name: String,
        /// Starter template (protocol|cipher|pqc|zkp)
        #[arg(long, default_value = "protocol")]
        template: String,
    },
    /// Unified `.oven` package & Tier 2 `@pack/*` solver pack manager
    Pantry {
        #[command(subcommand)]
        command: pantry::PantryCommand,
    },
    /// Generate deterministic `proofoven.lock` with BLAKE3 workspace digests
    Lock {
        /// Override lockfile output path (defaults to `<manifest_dir>/proofoven.lock`)
        #[arg(long)]
        out: Option<PathBuf>,
    },
    /// Parse, lower, typecheck, and summarize a `.oven` file's TypedIR
    Compile {
        /// Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`)
        file: Option<PathBuf>,
        /// Optional artifact emission (ir|lean|all)
        #[arg(long)]
        emit: Option<String>,
        /// Output directory for emitted artifacts
        #[arg(long)]
        out: Option<PathBuf>,
        /// Print Tier C statically derived inverse function source
        #[arg(long = "show-derived")]
        show_derived: bool,
    },
    /// Fast static syntax, type/effect, and Model Adequacy Gate check
    Check {
        /// Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`)
        file: Option<PathBuf>,
        /// Watch file for modifications and re-check automatically
        #[arg(long)]
        watch: bool,
        /// Stop watching cleanly after N poll cycles
        #[arg(long)]
        watch_cycles: Option<usize>,
    },
    /// Losslessly format one or more `.oven` source files
    Fmt {
        /// Paths to `.oven` source files
        #[arg(required = true)]
        files: Vec<PathBuf>,
        /// Check formatting without modifying the file
        #[arg(long)]
        check: bool,
        /// Write formatted output back in place
        #[arg(long)]
        write: bool,
    },
    /// Run static type, adequacy, and Big-O lints
    Lint {
        /// Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`)
        file: Option<PathBuf>,
        /// Treat warnings as errors
        #[arg(long)]
        deny_warnings: bool,
    },
    /// Execute a `.oven` file and display prints, logs, and PartyViews
    Roast {
        /// Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`)
        file: Option<PathBuf>,
        /// Override concrete/stub binding (`NAME=IMPL`)
        #[arg(long = "using")]
        using_overrides: Vec<String>,
        /// Save execution trace as JSONL
        #[arg(long)]
        save_trace: Option<PathBuf>,
        /// Filter execution to a named scenario
        #[arg(long)]
        scenario: Option<String>,
        /// Override a party input (`Party.port=val`, repeatable)
        #[arg(long = "input")]
        input_overrides: Vec<String>,
        /// Override input generator function
        #[arg(long = "gen")]
        gen_override: Option<String>,
        /// Randomize protocol inputs using seed
        #[arg(long)]
        random_inputs: bool,
        /// Redact secret values in displayed output/traces
        #[arg(long)]
        redact_secrets: bool,
        /// Optional VM/evaluator execution step cap (`0` = unlimited, default)
        #[arg(long)]
        max_steps: Option<usize>,
        /// Auto-resolve constrained `stub` declarations to top-ranked concrete primitives
        #[arg(long = "auto-resolve")]
        auto_resolve: bool,
    },
    /// Resolve property-directed L0 `stub` declarations to ranked concrete primitives
    Resolve {
        /// Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`)
        file: Option<PathBuf>,
        /// Emit ready-to-paste `--using Stub=Primitive` flags only
        #[arg(long = "emit-using")]
        emit_using: bool,
        /// Materialize rank-#1 concrete primitive imports/bindings cleanly into the `.oven` file
        #[arg(long)]
        write: bool,
        /// Include legacy/broken primitives in candidate pool (educational/cryptanalysis only)
        #[arg(long = "allow-legacy")]
        allow_legacy: bool,
        /// Enforce post-quantum (`QPT`) security across all stub queries
        #[arg(long)]
        quantum: bool,
    },
    /// Evaluate a single `.oven` expression (with optional loaded `.oven` file)
    Eval {
        /// Either `<expr>` or `<file.oven> <expr>`
        #[arg(required = true, num_args = 1..=2)]
        args: Vec<String>,
        /// Override concrete/stub binding (`NAME=IMPL`)
        #[arg(long = "using")]
        using_overrides: Vec<String>,
    },
    /// Launch interactive stateful ProofOven REPL
    Repl {
        /// Optional initial `.oven` files to load
        files: Vec<PathBuf>,
    },
    /// Run a parallel Rayon Monte Carlo sweep
    Sweep {
        /// Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`)
        file: Option<PathBuf>,
        /// Optional expression to evaluate on each trial
        #[arg(long)]
        expr: Option<String>,
        /// Number of seeded trials
        #[arg(long, default_value_t = 100)]
        runs: usize,
        /// Override a party input (`Party.port=val`, repeatable)
        #[arg(long = "input")]
        input_overrides: Vec<String>,
        /// Override input generator function
        #[arg(long = "gen")]
        gen_override: Option<String>,
        /// Randomize protocol inputs using seed
        #[arg(long)]
        random_inputs: bool,
    },
    /// Compute semantic cryptographic diff between two `.oven` specifications
    Diff {
        /// Baseline `.oven` file (v1)
        v1: PathBuf,
        /// Updated `.oven` file (v2)
        v2: PathBuf,
    },
    /// Execute a `.oven` file and display the chronological trace and PartyViews
    Trace {
        /// Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`)
        file: Option<PathBuf>,
        /// Override concrete/stub binding (`NAME=IMPL`)
        #[arg(long = "using")]
        using_overrides: Vec<String>,
        /// Save execution trace as JSONL
        #[arg(long)]
        save_trace: Option<PathBuf>,
        /// Launch interactive ratatui Time-Travel Trace Debugger
        #[arg(long)]
        tui: bool,
        /// Highlight/filter trace events matching breakpoint (abort | oracle:<name> | nonce_reuse | round:<r>)
        #[arg(long = "break-on")]
        break_on: Option<String>,
        /// Emit step-by-step subcomponent traces for built-in SHA256 and AES128 calls
        #[arg(long = "into-primitives")]
        into_primitives: bool,
    },
    /// Run the flagship 5-stage security prover, falsifier & Lean 4 certifier pipeline
    Bake {
        /// Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`)
        file: Option<PathBuf>,
        /// Target rigor level override (L0|L1|L2|L3)
        #[arg(long)]
        level: Option<String>,
        /// Exit with code 2 on PAR-BAKED (open admits)
        #[arg(long)]
        strict: bool,
        /// Target bit-security level (defaults to `security.target_bits` or 128)
        #[arg(long, allow_hyphen_values = true)]
        target_bits: Option<f64>,
        /// Concrete security metric (br-fixed|mw-workfactor)
        #[arg(long)]
        metric: Option<String>,
        /// Evaluate quantum / post-quantum bit security
        #[arg(long)]
        quantum: bool,
        /// Export emitted Lean 4 ProofCertificateV1 into this directory
        #[arg(long)]
        export_lean: Option<PathBuf>,
        /// Skip live Lean 4 invocation (still runs pure-Rust `proofoven-certcheck` certification); conflicts with --certify-lean/--certify-both
        #[arg(long)]
        no_lean: bool,
        /// Skip Stage 4 certification entirely (both Rust and Lean; fast uncertified mode, reports ◌ PROOFED at best); conflicts with explicit certification flags
        #[arg(long = "no-certify", conflicts_with_all = ["certify_rust", "certify_lean", "certify_both"])]
        no_certify: bool,
        /// Synthesize candidate UC/ideal-world simulator skeletons via CEGIS
        #[arg(long = "synthesize-sim")]
        synthesize_sim: bool,
        /// Auto-resolve constrained `stub` declarations at L0/L1/L2 (rejected at L3 --strict with E_L3_UNPINNED_AUTO_RESOLVE)
        #[arg(long = "auto-resolve")]
        auto_resolve: bool,
        /// Display ranked primitive suggestions for constrained `stub` declarations
        #[arg(long = "suggest-primitives")]
        suggest_primitives: bool,
        /// Verify L3 certificates using pure-Rust `proofoven-certcheck` (default; sub-millisecond, no Lean required)
        #[arg(long = "certify-rust")]
        certify_rust: bool,
        /// Verify L3 certificates using live Lean 4 kernel (`lake env lean`); conflicts with --no-lean
        #[arg(long = "certify-lean", conflicts_with = "no_lean")]
        certify_lean: bool,
        /// Run BOTH `proofoven-certcheck` AND live `lake env lean`, asserting 100% differential agreement; conflicts with --no-lean
        #[arg(long = "certify-both", conflicts_with = "no_lean")]
        certify_both: bool,
        /// Emit canonical `ProofCertificateV1` (or `ProofCertificateV2` with `--cert-v2`) JSON certificate to this path
        #[arg(long = "emit-cert")]
        emit_cert: Option<PathBuf>,
        /// Use Phase 10 `ProofCertificateV2` (`schema_version = 2`, GameIr + pRHL kernel) for L3 certification and `--emit-cert`
        #[arg(long = "cert-v2")]
        cert_v2: bool,
        /// Symbolic protocol engine (auto|tamarin|proverif|both|native)
        #[arg(long = "engine")]
        engine: Option<String>,
        /// Run experimental native symbolic engine in shadow mode alongside reference engine(s)
        #[arg(long = "shadow")]
        shadow: bool,
    },
    /// Verify a standalone canonical `ProofCertificateV1` or `ProofCertificateV2` JSON file (auto-detected; pure-Rust + optional live Lean 4 parity)
    VerifyCert {
        /// Path to canonical `ProofCertificateV1` / `ProofCertificateV2` JSON file
        cert: PathBuf,
        /// Independently parse & lower `<FILE>` and enforce pre-checker header binding (`E_CERT_SOURCE_MISMATCH`)
        #[arg(long)]
        source: Option<PathBuf>,
        /// Override path to `lean/` Lake workspace directory
        #[arg(long)]
        lean_root: Option<PathBuf>,
        /// Verify using pure-Rust `proofoven-certcheck` (default; sub-millisecond, no Lean required)
        #[arg(long)]
        rust: bool,
        /// Verify using live Lean 4 kernel (`lake env lean`)
        #[arg(long)]
        lean: bool,
        /// Cross-check with BOTH `proofoven-certcheck` AND live `lake env lean`
        #[arg(long)]
        both: bool,
    },
    /// Estimate concrete classical/quantum bit-security & tightness loss
    Estimate {
        /// Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`)
        file: Option<PathBuf>,
        /// Estimate a named PQC or classical scheme directly (e.g. ml-kem-768, ml-dsa-65, rsa-2048, p256)
        #[arg(long)]
        scheme: Option<String>,
        /// Estimate and plot a cryptographic family security curve directly (e.g. ml-kem, ml-dsa, slh-dsa, mceliece, mq, lpn)
        #[arg(long)]
        family: Option<String>,
        /// Target bit-security level (defaults to `security.target_bits` or 128)
        #[arg(long, allow_hyphen_values = true)]
        target_bits: Option<f64>,
        /// Concrete security metric (br-fixed|mw-workfactor)
        #[arg(long)]
        metric: Option<String>,
        /// Evaluate quantum / post-quantum bit security
        #[arg(long)]
        quantum: bool,
        /// Synthesize recommended MLWE parameters for the target bit-security level
        #[arg(long = "synthesize-params")]
        synthesize_params: bool,
        /// Render a terminal Unicode Braille bit-security curve plot
        #[arg(long)]
        plot: bool,
        /// Export the security curve plot as a self-contained SVG file
        #[arg(long = "export-svg")]
        export_svg: Option<PathBuf>,
        /// Export the security curve plot as a publication-ready LaTeX PGFPlots `.tex` file
        #[arg(long = "export-pgfplots")]
        export_pgfplots: Option<PathBuf>,
    },
    /// Run the L1 cryptanalysis & falsifier engine directly
    #[command(alias = "burn")]
    Attack {
        /// Path to `.oven` source file or `target.json` (defaults to `project.entry` in `ProofOven.kitchen`)
        file: Option<PathBuf>,
        /// Cryptanalysis pillar (all|sym|nt|proto|equiv|reduction|zk|ros|bv)
        #[arg(long)]
        pillar: Option<String>,
        /// Pillar 6.4c symmetric engine mode (impossible|boomerang|rot-xor|division|all)
        #[arg(long = "sym-mode")]
        sym_mode: Option<String>,
        /// Execute specific built-in or `.oven` `detector`/`attack_model` plugin(s) by ID (repeatable)
        #[arg(long = "plugin")]
        plugin: Vec<String>,
        /// Certify AES 4-round Wide Trail active S-box lower bound with LRAT UNSAT proof
        #[arg(long = "certify-lrat")]
        certify_lrat: bool,
        /// Launch interactive Ratatui attack heatmap & witness explorer
        #[arg(long)]
        tui: bool,
        /// Mode-B concrete target: path to target JSON / `.oven` file, or a `.oven` symbol/scenario/S-box selector
        #[arg(long)]
        target: Option<String>,
        /// Extract concrete targets from a saved `.oventrace.jsonl` trace (v1/v2)
        #[arg(long = "from-trace")]
        from_trace: Option<PathBuf>,
        /// Override a Mode-B target parameter (`KEY=VALUE`), repeatable
        #[arg(long = "param", value_name = "KEY=VALUE")]
        params: Vec<String>,
        /// Deterministically select an eligible key from target candidates using policy + CRT/attack checks
        #[arg(long = "select-key")]
        select_key: bool,
        /// Symbolic protocol engine (auto|tamarin|proverif|both|native)
        #[arg(long = "engine")]
        engine: Option<String>,
        /// Run experimental native symbolic engine in shadow mode alongside reference engine(s)
        #[arg(long = "shadow")]
        shadow: bool,
    },
    /// Run mandatory soundness mutation operators and verify kill rate
    Mutate {
        /// Mutation suite name (soundness|v2-soundness|all)
        #[arg(long, default_value = "soundness")]
        suite: String,
        /// Run source-level cryptographic mutation operators against a `.oven` file (Spec 15 §2)
        #[arg(long)]
        source: Option<PathBuf>,
        /// Minimum required kill rate percentage (0.0–100.0)
        #[arg(long, default_value_t = 100.0)]
        require_kill_rate: f64,
        /// Override path to `lean/` Lake workspace directory
        #[arg(long)]
        lean_root: Option<PathBuf>,
    },
    /// Audit live Lean 4 `#print axioms` hygiene and 1-to-1 Rust <-> Lean rewrite rule bijection
    AuditAxioms {
        /// Override path to `lean/` Lake workspace directory
        #[arg(long)]
        lean_root: Option<PathBuf>,
    },
    /// Export synchronized publication artifacts (LaTeX, Lean, IR, native binary)
    Cook {
        /// Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`)
        file: Option<PathBuf>,
        /// Export target (latex|lean|ir|rust|bin)
        #[arg(long)]
        to: String,
        /// Entry function or protocol for `--to bin`
        #[arg(long)]
        entry: Option<String>,
        /// Verify emitted Lean 4 certificate live with `lake env lean`
        #[arg(long)]
        verify: bool,
        /// Emit Tier 0 translation-validation `<stem>.cert.lean` alongside `--to rust`
        #[arg(long)]
        certify: bool,
        /// Verify generated Rust via Tier 2 `@pack/verify-rust` (`charon` + `aeneas`)
        #[arg(long = "verify-aeneas")]
        verify_aeneas: bool,
        /// LaTeX style (cryptocode|algorithm2e|alg2e|algpseudocode|tikz)
        #[arg(long)]
        style: Option<String>,
        /// Include BibTeX references (`oven_refs.bib`)
        #[arg(long)]
        bib: bool,
        /// Output directory (or executable file path for `--to bin`)
        #[arg(long)]
        out: Option<PathBuf>,
        /// Verify provenance hash against existing generated `.tex` file
        #[arg(long)]
        check: bool,
        /// Reject L0 drafts and open admits
        #[arg(long)]
        strict_camera_ready: bool,
    },
    /// Shortcut for `oven cook <file> --to latex`
    Latex {
        /// Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`)
        file: Option<PathBuf>,
        /// LaTeX style (cryptocode|algorithm2e|alg2e|algpseudocode|tikz)
        #[arg(long)]
        style: Option<String>,
        /// Include BibTeX references (`oven_refs.bib`)
        #[arg(long)]
        bib: bool,
        /// Output directory for exported files
        #[arg(long)]
        out: Option<PathBuf>,
        /// Verify provenance hash against existing generated `.tex` file
        #[arg(long)]
        check: bool,
        /// Reject L0 drafts and open admits
        #[arg(long)]
        strict_camera_ready: bool,
    },
    /// Analyze static (and optional empirical) asymptotic Big-O complexity
    #[command(alias = "complexity")]
    Bigo {
        /// Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`)
        file: Option<PathBuf>,
        /// Also execute declared `bench` blocks for empirical data
        #[arg(long)]
        empirical: bool,
    },
    /// Run declared inline `bench` blocks
    Bench {
        /// Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`)
        file: Option<PathBuf>,
    },
    /// Run inline `test` and `property` blocks across `.oven` files
    Test {
        /// One or more `.oven` source files (defaults to `project.entry` in `ProofOven.kitchen`)
        files: Vec<PathBuf>,
    },
    /// Inspect ProofOven environment, project config, Lean kernel, CPU, GPU, and solvers
    Doctor,
    /// Inspect in-process pure-Rust engines, external toolchains, and Tier 2 `@pack/*` workers
    Workers {
        /// Action (default: status)
        #[arg(default_value = "status")]
        action: String,
    },
    /// Generate shell completions (bash, zsh, fish, powershell)
    Completions {
        /// Target shell
        shell: Shell,
    },
    /// Run the lightweight JSON-RPC 2.0 stdio LSP server
    Lsp {
        /// Communicate over stdio (default; pass `--stdio=false` to request disabling, which is rejected because stdio is the only transport)
        #[arg(
            long,
            default_value_t = true,
            action = clap::ArgAction::Set,
            num_args = 0..=1,
            default_missing_value = "true"
        )]
        stdio: bool,
    },
    /// Run a literate `.oven.md` notebook, install a Jupyter kernelspec, or serve stdio JSON-RPC
    Kernel {
        /// Path to literate `.oven.md` notebook
        notebook: Option<PathBuf>,
        /// Write executed Markdown with rendered cell outputs to this path
        #[arg(long)]
        out: Option<PathBuf>,
        /// Install ProofOven Jupyter kernelspec (`kernel.json`)
        #[arg(long = "install-jupyter")]
        install_jupyter: bool,
        /// Target directory for `--install-jupyter` (defaults to `~/.local/share/jupyter/kernels/proofoven`)
        #[arg(long = "kernelspec-dir")]
        kernelspec_dir: Option<PathBuf>,
        /// Run line-delimited JSON-RPC Jupyter-bridge over stdio
        #[arg(long)]
        stdio: bool,
    },
    /// Launch or inspect the ProofOven Tauri 2 Studio desktop workbench
    Studio {
        /// Optional `.oven` file to open in Studio
        file: Option<PathBuf>,
        /// Probe Studio workspace, oven binary, bun/npm, and Lean 4 readiness
        #[arg(long)]
        check: bool,
        /// Dev server port when launching Studio
        #[arg(long, default_value_t = 4173)]
        port: u16,
    },
    /// Evaluate the 24-protocol Exotic Completeness Matrix (EX-01..EX-24) against the 5-Axis Rubric
    ExoticScorecard {
        /// Directory containing exotic `.oven` protocols (defaults to `tests/phase05`)
        #[arg(long)]
        dir: Option<PathBuf>,
    },
    /// Verify a `.oven` conference artifact end-to-end and emit an `ArtifactBadgeV1` receipt & SVG badge
    VerifyArtifact {
        /// Path to a `.oven` file or project directory
        path: PathBuf,
        /// Output path for an editorial SVG verification badge
        #[arg(long = "out-badge")]
        out_badge: Option<PathBuf>,
        /// Enforce soundness mutation suite, Lean 4 axiom hygiene audit, and dual Rust+Lean certification
        #[arg(long)]
        strict: bool,
        /// Override path to `lean/` Lake workspace directory for `--strict`, `--certify-lean`, or `--certify-both`
        #[arg(long)]
        lean_root: Option<PathBuf>,
        /// Certify L3 theorems via live Lean 4 kernel (`lake env lean`); conflicts with --no-lean
        #[arg(long = "certify-lean", conflicts_with = "no_lean")]
        certify_lean: bool,
        /// Certify L3 theorems via BOTH `proofoven-certcheck` and live Lean 4 (differential parity); conflicts with --no-lean
        #[arg(long = "certify-both", conflicts_with = "no_lean")]
        certify_both: bool,
        /// Skip Lean 4 invocation (uses pure-Rust `proofoven-certcheck` and pure-Rust mutant suite)
        #[arg(long = "no-lean")]
        no_lean: bool,
        /// Emit canonical `ProofCertificateV1` (or `ProofCertificateV2` with `--cert-v2`) JSON certificates into this directory
        #[arg(long = "emit-certs")]
        emit_certs: Option<PathBuf>,
        /// Use Phase 10 `ProofCertificateV2` (`schema_version = 2`, GameIr + pRHL kernel) for L3 certification
        #[arg(long = "cert-v2")]
        cert_v2: bool,
    },
}

fn resolve_file_or_err(
    explicit: Option<&std::path::Path>,
    loaded_kitchen: Option<&kitchen::LoadedKitchen>,
    cfg: &RenderConfig,
) -> Result<PathBuf, i32> {
    match kitchen::resolve_entry_file(explicit, loaded_kitchen) {
        Ok(p) => Ok(p),
        Err(msg) => {
            common::emit_io_error("manifest", &msg, cfg);
            Err(1)
        }
    }
}

pub fn execute_cli<I, T>(args: I) -> i32
where
    I: IntoIterator<Item = T>,
    T: Into<std::ffi::OsString> + Clone,
{
    let raw_args: Vec<std::ffi::OsString> = args.into_iter().map(Into::into).collect();
    let show_root_banner = raw_args.len() == 1
        || (raw_args.len() == 2 && matches!(raw_args[1].to_str(), Some("-h" | "--help")));
    if show_root_banner {
        let banner_cfg = RenderConfig::new(OutputFormat::Rich, ColorMode::Auto, false, false);
        print!(
            "{}",
            render::render_logo_banner(
                &banner_cfg,
                "Executable specs, attacks & Lean 4 proofs",
                Some("Run `oven repl` or `oven roast <file.oven>` to start"),
            )
        );
    }
    let cli = Cli::parse_from(raw_args);
    common::set_vm_strict_override(cli.vm_strict);
    let cfg = RenderConfig::new(cli.format.into(), cli.color.into(), cli.quiet, cli.verbose);

    let skip_manifest = matches!(
        cli.command,
        Commands::Init { .. } | Commands::Completions { .. }
    ) && cli.manifest.is_none()
        && cli.profile.is_none();
    let loaded_kitchen = if skip_manifest {
        None
    } else {
        match kitchen::discover_kitchen(cli.manifest.as_deref(), cli.profile.as_deref()) {
            Ok(k) => k,
            Err(msg) => {
                common::emit_io_error("manifest", &msg, &cfg);
                return 1;
            }
        }
    };

    let default_resolved = kitchen::ResolvedConfig::default();
    let resolved = loaded_kitchen
        .as_ref()
        .map(|k| &k.resolved)
        .unwrap_or(&default_resolved);
    let manifest_dir = loaded_kitchen.as_ref().map(|k| k.dir.as_path());

    // Precedence: CLI flags > --profile > ProofOven.kitchen > built-in defaults
    let seed = cli.seed.as_deref().or(resolved.seed.as_deref());
    let device = cli
        .device
        .as_deref()
        .or(resolved.device.as_deref())
        .unwrap_or("auto");
    let kitchen_latex_out = resolved
        .latex_out_dir
        .as_deref()
        .map(|d| kitchen::resolve_dir_against_manifest(d, manifest_dir));
    let kitchen_bin_out = loaded_kitchen
        .as_ref()
        .and_then(|k| k.manifest.cook.bin.as_ref())
        .and_then(|b| b.out_dir.as_deref())
        .map(|d| kitchen::resolve_dir_against_manifest(d, manifest_dir));

    match cli.command {
        Commands::Init { name, template } => compile::cmd_init(&name, &template, &cfg),
        Commands::Pantry { command } => {
            pantry::cmd_pantry(&command, loaded_kitchen.as_ref(), &cfg)
        }
        Commands::Lock { out } => {
            kitchen::cmd_lock(loaded_kitchen.as_ref(), out.as_deref(), &cfg)
        }
        Commands::Compile { file, emit, out, show_derived } => {
            let path = match resolve_file_or_err(file.as_deref(), loaded_kitchen.as_ref(), &cfg) {
                Ok(p) => p,
                Err(code) => return code,
            };
            compile::cmd_compile(&path, emit.as_deref(), out.as_deref(), show_derived, &cfg)
        }
        Commands::Check {
            file,
            watch,
            watch_cycles,
        } => {
            let path = match resolve_file_or_err(file.as_deref(), loaded_kitchen.as_ref(), &cfg) {
                Ok(p) => p,
                Err(code) => return code,
            };
            if watch {
                compile::cmd_check_watch(&path, watch_cycles, &cfg)
            } else {
                compile::cmd_check(&path, &cfg)
            }
        }
        Commands::Fmt { files, check, write } => compile::cmd_fmt(&files, check, write, &cfg),
        Commands::Lint {
            file,
            deny_warnings,
        } => {
            let path = match resolve_file_or_err(file.as_deref(), loaded_kitchen.as_ref(), &cfg) {
                Ok(p) => p,
                Err(code) => return code,
            };
            compile::cmd_lint(&path, deny_warnings || resolved.deny_warnings, &cfg)
        }
        Commands::Roast {
            file,
            using_overrides,
            save_trace,
            scenario,
            input_overrides,
            gen_override,
            random_inputs,
            redact_secrets,
            max_steps,
            auto_resolve,
        } => {
            let path = match resolve_file_or_err(file.as_deref(), loaded_kitchen.as_ref(), &cfg) {
                Ok(p) => p,
                Err(code) => return code,
            };
            let ov = roast::EvalOverrides {
                scenario: scenario.as_deref(),
                inputs: &input_overrides,
                gen_override: gen_override.as_deref(),
                random_inputs,
                redact_secrets,
                max_steps,
                auto_resolve,
                resolved,
                manifest_dir,
            };
            roast::cmd_roast(
                &path,
                &using_overrides,
                device,
                seed,
                save_trace.as_deref(),
                &ov,
                &cfg,
            )
        }
        Commands::Resolve {
            file,
            emit_using,
            write,
            allow_legacy,
            quantum,
        } => {
            let path = match resolve_file_or_err(file.as_deref(), loaded_kitchen.as_ref(), &cfg) {
                Ok(p) => p,
                Err(code) => return code,
            };
            resolve::cmd_resolve(
                &path,
                emit_using,
                write,
                allow_legacy,
                quantum || resolved.quantum,
                &cfg,
            )
        }
        Commands::Eval {
            args,
            using_overrides,
        } => roast::cmd_eval(&args, &using_overrides, seed, device, &cfg),
        Commands::Repl { files } => repl::cmd_repl(&files, seed, device, &cfg),
        Commands::Sweep {
            file,
            expr,
            runs,
            input_overrides,
            gen_override,
            random_inputs,
        } => {
            let path = match resolve_file_or_err(file.as_deref(), loaded_kitchen.as_ref(), &cfg) {
                Ok(p) => p,
                Err(code) => return code,
            };
            let ov = roast::EvalOverrides {
                scenario: None,
                inputs: &input_overrides,
                gen_override: gen_override.as_deref(),
                random_inputs,
                redact_secrets: false,
                max_steps: None,
                auto_resolve: false,
                resolved,
                manifest_dir,
            };
            roast::cmd_sweep(&path, expr.as_deref(), runs, seed, device, &ov, &cfg)
        }
        Commands::Diff { v1, v2 } => diff::cmd_diff(&v1, &v2, &cfg),
        Commands::Trace {
            file,
            using_overrides,
            save_trace,
            tui,
            break_on,
            into_primitives,
        } => {
            let path = match resolve_file_or_err(file.as_deref(), loaded_kitchen.as_ref(), &cfg) {
                Ok(p) => p,
                Err(code) => return code,
            };
            roast::cmd_trace(
                &path,
                &using_overrides,
                device,
                seed,
                save_trace.as_deref(),
                tui,
                break_on.as_deref(),
                into_primitives,
                resolved,
                manifest_dir,
                &cfg,
            )
        }
        Commands::Bake {
            file,
            level,
            strict,
            target_bits,
            metric,
            quantum,
            export_lean,
            no_lean,
            no_certify,
            synthesize_sim,
            auto_resolve,
            suggest_primitives,
            certify_rust,
            certify_lean,
            certify_both,
            emit_cert,
            cert_v2,
            engine,
            shadow,
        } => {
            let path = match resolve_file_or_err(file.as_deref(), loaded_kitchen.as_ref(), &cfg) {
                Ok(p) => p,
                Err(code) => return code,
            };
            let eff_level = level.as_deref().or_else(|| {
                if resolved.profile_name.is_some() {
                    resolved.level.as_deref()
                } else {
                    None
                }
            });
            let eff_metric_raw = metric
                .as_deref()
                .or(resolved.metric.as_deref())
                .unwrap_or("br-fixed");
            let eff_metric = match common::parse_metric(eff_metric_raw) {
                Ok(m) => m,
                Err(e) => {
                    common::emit_io_error("bake", &e, &cfg);
                    return 1;
                }
            };
            let eff_target_bits = target_bits.unwrap_or(resolved.target_bits as f64);
            let manifest_property_trials = loaded_kitchen.as_ref().and_then(|k| {
                let prof_trials = resolved
                    .profile_name
                    .as_deref()
                    .and_then(|p| k.manifest.profile.get(p))
                    .and_then(|p| p.property_trials);
                prof_trials.or(k.manifest.exec.property_trials)
            });
            let bake_opts = bake::BakeOptions {
                level: eff_level,
                seed,
                strict: strict || resolved.strict,
                target_bits: eff_target_bits,
                target_bits_explicit: target_bits.is_some(),
                property_trials: manifest_property_trials,
                metric: eff_metric,
                quantum: quantum || resolved.quantum,
                export_lean: export_lean.as_deref(),
                no_lean,
                no_certify,
                synthesize_sim,
                auto_resolve,
                suggest_primitives,
                certify_rust,
                certify_lean,
                certify_both,
                emit_cert: emit_cert.as_deref(),
                cert_v2,
                engine: engine.as_deref(),
                shadow,
            };
            bake::cmd_bake(&path, &bake_opts, &cfg)
        }
        Commands::VerifyCert {
            cert,
            source,
            lean_root,
            rust,
            lean,
            both,
        } => bake::cmd_verify_cert(
            &cert,
            source.as_deref(),
            lean_root.as_deref(),
            rust,
            lean,
            both,
            &cfg,
        ),
        Commands::Estimate {
            file,
            scheme,
            family,
            target_bits,
            metric,
            quantum,
            synthesize_params,
            plot,
            export_svg,
            export_pgfplots,
        } => {
            let eff_metric_raw = metric
                .as_deref()
                .or(resolved.metric.as_deref())
                .unwrap_or("br-fixed");
            let eff_metric = match common::parse_metric(eff_metric_raw) {
                Ok(m) => m,
                Err(e) => {
                    common::emit_io_error("estimate", &e, &cfg);
                    return 1;
                }
            };
            let eff_target_bits = target_bits.unwrap_or(resolved.target_bits as f64);
            let eff_quantum = quantum || resolved.quantum;
            let plot_opts = estimate::EstimatePlotOptions {
                plot,
                export_svg: export_svg.as_deref(),
                export_pgfplots: export_pgfplots.as_deref(),
            };
            if let Some(ref fam_name) = family {
                estimate::cmd_estimate_family(
                    fam_name,
                    eff_target_bits,
                    eff_metric,
                    eff_quantum,
                    synthesize_params,
                    &plot_opts,
                    &cfg,
                )
            } else if let Some(ref scheme_name) = scheme {
                estimate::cmd_estimate_scheme(
                    scheme_name,
                    eff_target_bits,
                    eff_metric,
                    eff_quantum,
                    synthesize_params,
                    &plot_opts,
                    &cfg,
                )
            } else {
                let path =
                    match resolve_file_or_err(file.as_deref(), loaded_kitchen.as_ref(), &cfg) {
                        Ok(p) => p,
                        Err(code) => return code,
                    };
                estimate::cmd_estimate_explicit(
                    &path,
                    eff_target_bits,
                    target_bits.is_some(),
                    eff_metric,
                    eff_quantum,
                    synthesize_params,
                    &plot_opts,
                    &cfg,
                )
            }
        }
        Commands::Attack {
            file,
            pillar,
            sym_mode,
            plugin,
            certify_lrat,
            tui,
            target,
            from_trace,
            params,
            select_key,
            engine,
            shadow,
        } => {
            let positional_is_concrete_file = file.as_deref().is_some_and(|p| {
                matches!(
                    p.extension().and_then(|e| e.to_str()).map(|e| e.to_ascii_lowercase()),
                    Some(ref e) if e == "json" || e == "jsonl"
                )
            });
            let standalone_ok = certify_lrat
                || sym_mode.is_some()
                || target.is_some()
                || from_trace.is_some()
                || select_key
                || !plugin.is_empty()
                || positional_is_concrete_file
                || pillar.as_deref().is_some_and(|p| {
                    matches!(
                        p.trim().to_ascii_lowercase().as_str(),
                        "sym" | "symmetric" | "nt" | "number-theory" | "bv" | "bitvector"
                    )
                });
            let resolved_path = match kitchen::resolve_entry_file(file.as_deref(), loaded_kitchen.as_ref()) {
                Ok(p) => Some(p),
                Err(_) if standalone_ok && file.is_none() => None,
                Err(msg) => {
                    common::emit_io_error("manifest", &msg, &cfg);
                    return 1;
                }
            };
            bake::cmd_attack(
                resolved_path.as_deref(),
                pillar.as_deref(),
                sym_mode.as_deref(),
                &plugin,
                certify_lrat,
                tui,
                target.as_deref(),
                from_trace.as_deref(),
                &params,
                select_key,
                seed,
                engine.as_deref(),
                shadow,
                &cfg,
            )
        }
        Commands::Mutate {
            suite,
            source,
            require_kill_rate,
            lean_root,
        } => {
            if let Some(src_path) = source {
                mutate::cmd_mutate_source(
                    &src_path,
                    require_kill_rate,
                    lean_root.as_deref(),
                    &cfg,
                )
            } else {
                mutate::cmd_mutate(&suite, require_kill_rate, lean_root.as_deref(), &cfg)
            }
        }
        Commands::AuditAxioms { lean_root } => {
            audit::cmd_audit_axioms(lean_root.as_deref(), &cfg)
        }
        Commands::Cook {
            file,
            to,
            entry,
            verify,
            certify,
            verify_aeneas,
            style,
            bib,
            out,
            check,
            strict_camera_ready,
        } => {
            if let Err(msg) = cook::validate_cook_options(
                &to,
                entry.is_some(),
                verify,
                certify,
                verify_aeneas,
                style.is_some(),
                bib,
                check,
                strict_camera_ready,
            ) {
                common::emit_io_error("cook", &msg, &cfg);
                return 1;
            }
            let path = match resolve_file_or_err(file.as_deref(), loaded_kitchen.as_ref(), &cfg) {
                Ok(p) => p,
                Err(code) => return code,
            };
            let eff_style = style
                .as_deref()
                .or(resolved.latex_style.as_deref())
                .unwrap_or("cryptocode");
            cook::cmd_cook(
                &path,
                &to,
                eff_style,
                bib || resolved.latex_bib,
                out.as_deref(),
                kitchen_latex_out.as_deref(),
                kitchen_bin_out.as_deref(),
                entry.as_deref(),
                verify,
                certify,
                verify_aeneas,
                check,
                strict_camera_ready || resolved.latex_strict_camera_ready,
                &cfg,
            )
        }
        Commands::Latex {
            file,
            style,
            bib,
            out,
            check,
            strict_camera_ready,
        } => {
            let path = match resolve_file_or_err(file.as_deref(), loaded_kitchen.as_ref(), &cfg) {
                Ok(p) => p,
                Err(code) => return code,
            };
            let eff_style = style
                .as_deref()
                .or(resolved.latex_style.as_deref())
                .unwrap_or("cryptocode");
            cook::cmd_cook(
                &path,
                "latex",
                eff_style,
                bib || resolved.latex_bib,
                out.as_deref(),
                kitchen_latex_out.as_deref(),
                kitchen_bin_out.as_deref(),
                None,
                false,
                false,
                false,
                check,
                strict_camera_ready || resolved.latex_strict_camera_ready,
                &cfg,
            )
        }
        Commands::Bigo { file, empirical } => {
            let path = match resolve_file_or_err(file.as_deref(), loaded_kitchen.as_ref(), &cfg) {
                Ok(p) => p,
                Err(code) => return code,
            };
            bigo::cmd_bigo(&path, empirical, device, seed, resolved, manifest_dir, &cfg)
        }
        Commands::Bench { file } => {
            let path = match resolve_file_or_err(file.as_deref(), loaded_kitchen.as_ref(), &cfg) {
                Ok(p) => p,
                Err(code) => return code,
            };
            roast::cmd_bench(&path, device, seed, resolved, manifest_dir, &cfg)
        }
        Commands::Test { files } => {
            let files = if files.is_empty() {
                match resolve_file_or_err(None, loaded_kitchen.as_ref(), &cfg) {
                    Ok(p) => vec![p],
                    Err(code) => return code,
                }
            } else {
                files
            };
            roast::cmd_test(&files, seed, device, resolved, manifest_dir, &cfg)
        }
        Commands::Doctor => doctor::cmd_doctor(&cfg),
        Commands::Workers { action } => workers::cmd_workers(&action, &cfg),
        Commands::Completions { shell } => {
            let mut cmd = Cli::command();
            clap_complete::generate(shell, &mut cmd, "oven", &mut std::io::stdout());
            0
        }
        Commands::Lsp { stdio } => lsp::cmd_lsp(stdio),
        Commands::Kernel {
            notebook,
            out,
            install_jupyter,
            kernelspec_dir,
            stdio,
        } => kernel::cmd_kernel(
            notebook.as_deref(),
            out.as_deref(),
            install_jupyter,
            kernelspec_dir.as_deref(),
            stdio,
            seed,
            device,
            &cfg,
        ),
        Commands::Studio { file, check, port } => {
            studio::cmd_studio(file.as_deref(), check, port, &cfg)
        }
        Commands::ExoticScorecard { dir } => {
            exotic::cmd_exotic_scorecard(dir.as_deref(), &cfg)
        }
        Commands::VerifyArtifact {
            path,
            out_badge,
            strict,
            lean_root,
            certify_lean,
            certify_both,
            no_lean,
            emit_certs,
            cert_v2,
        } => {
            let verify_opts = artifact::VerifyArtifactOptions {
                out_badge: out_badge.as_deref(),
                strict,
                lean_root: lean_root.as_deref(),
                certify_lean,
                certify_both,
                no_lean,
                emit_certs: emit_certs.as_deref(),
                cert_v2,
                seed,
            };
            artifact::cmd_verify_artifact(&path, &verify_opts, &cfg)
        }
    }
}

/// Render the clap-generated CLI reference section embedded in `docs/cli/commands.md`.
pub fn cli_reference_markdown() -> String {
    cli_docs::render_cli_reference_markdown(&Cli::command())
}

pub fn run_cli() {
    let code = execute_cli(std::env::args_os());
    if code != 0 {
        std::process::exit(code);
    }
}
