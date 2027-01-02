use crate::cli_commands::{
    AttackArgs, BakeArgs, CookArgs, EstimateArgs, KernelArgs, LatexArgs, RoastArgs, TraceArgs,
    VerifyArtifactArgs, VerifyCertArgs,
};
use crate::pantry;
use crate::render::{ColorMode, OutputFormat};
use clap::builder::styling::{AnsiColor, Effects, Styles};
use clap::{Parser, Subcommand, ValueEnum};
use clap_complete::Shell;
use std::path::PathBuf;

#[derive(Debug, Clone, Copy, ValueEnum)]
pub(crate) enum FormatArg {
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
pub(crate) enum ColorArg {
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
    pub(crate) format: FormatArg,

    /// Color mode (strictly honors NO_COLOR environment variable)
    #[arg(long, value_enum, default_value_t = ColorArg::Auto, global = true)]
    pub(crate) color: ColorArg,

    /// Reduce non-essential output
    #[arg(short, long, global = true)]
    pub(crate) quiet: bool,

    /// Print extra diagnostic/log details
    #[arg(short, long, global = true)]
    pub(crate) verbose: bool,

    /// RNG seed (decimal u64, 0x-prefixed hex, or `os`/`random` for 256-bit OS entropy)
    #[arg(long, global = true)]
    pub(crate) seed: Option<String>,

    /// Execution backend hint (auto|cpu|gpu)
    #[arg(long, global = true)]
    pub(crate) device: Option<String>,

    /// Fail instead of falling back from VM bytecode compilation to the tree-walker
    #[arg(long = "vm-strict", global = true)]
    pub(crate) vm_strict: bool,

    /// Override path to `ProofOven.kitchen` manifest
    #[arg(long, global = true)]
    pub(crate) manifest: Option<PathBuf>,

    /// Apply `[profile.<name>]` overrides from `ProofOven.kitchen`
    #[arg(long, global = true)]
    pub(crate) profile: Option<String>,

    #[command(subcommand)]
    pub(crate) command: Commands,
}

#[derive(Debug, Subcommand)]
pub(crate) enum Commands {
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
    Roast(RoastArgs),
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
        /// Filter sweep execution to a named scenario
        #[arg(long)]
        scenario: Option<String>,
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
    Trace(TraceArgs),
    /// Run the flagship 5-stage security prover, falsifier & Lean 4 certifier pipeline
    Bake(BakeArgs),
    /// Verify a standalone canonical `ProofCertificateV1`, `ProofCertificateV2`, or `ProofCertificateV3` JSON file (auto-detected; pure-Rust + optional live Lean 4 parity)
    VerifyCert(VerifyCertArgs),
    /// Estimate concrete classical/quantum bit-security & tightness loss
    Estimate(EstimateArgs),
    /// Run the L1 cryptanalysis & falsifier engine directly
    #[command(alias = "burn")]
    Attack(AttackArgs),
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
    Cook(CookArgs),
    /// Shortcut for `oven cook <file> --to latex`
    Latex(LatexArgs),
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
    Kernel(KernelArgs),
    /// Launch or inspect the ProofOven Tauri 2 Studio desktop workbench
    Studio {
        /// Optional `.oven` file to open in Studio
        file: Option<PathBuf>,
        /// Probe Studio workspace, oven binary, bun/npm, and Lean 4 readiness
        #[arg(long)]
        check: bool,
        /// Dev server port when launching Studio
        #[arg(long, default_value_t = 1420)]
        port: u16,
    },
    /// Evaluate the 24-protocol Exotic Completeness Matrix (EX-01..EX-24) against the 5-Axis Rubric
    ExoticScorecard {
        /// Directory containing exotic `.oven` protocols (defaults to `tests/phase05`)
        #[arg(long)]
        dir: Option<PathBuf>,
    },
    /// Verify a `.oven` conference artifact end-to-end and emit an `ArtifactBadgeV1` receipt & SVG badge
    VerifyArtifact(VerifyArtifactArgs),
}
