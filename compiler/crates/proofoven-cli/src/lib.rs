pub mod bake;
pub mod bigo;
pub mod common;
pub mod compile;
pub mod cook;
pub mod doctor;
pub mod lsp;
pub mod render;
pub mod repl;
pub mod roast;

use clap::{Parser, Subcommand, ValueEnum};
use render::{ColorMode, OutputFormat, RenderConfig};
use std::path::PathBuf;

#[derive(Debug, Clone, Copy, ValueEnum)]
enum FormatArg {
    Rich,
    Plain,
    Json,
}

impl From<FormatArg> for OutputFormat {
    fn from(value: FormatArg) -> Self {
        match value {
            FormatArg::Rich => OutputFormat::Rich,
            FormatArg::Plain => OutputFormat::Plain,
            FormatArg::Json => OutputFormat::Json,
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

#[derive(Debug, Parser)]
#[command(
    name = "oven",
    version,
    about = "ProofOven — Executable Cryptographic Specification, Falsification & Proof Workbench",
    long_about = None
)]
struct Cli {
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

    /// Deterministic RNG seed (decimal u64 or 0x-prefixed hex)
    #[arg(long, global = true)]
    seed: Option<String>,

    /// Execution backend hint (auto|cpu|gpu)
    #[arg(long, default_value = "auto", global = true)]
    device: String,

    #[command(subcommand)]
    command: Commands,
}

#[derive(Debug, Subcommand)]
enum Commands {
    /// Scaffold a new ProofOven project
    Init {
        /// Project name and directory
        name: String,
        /// Starter template (protocol|cipher|zkp)
        #[arg(long, default_value = "protocol")]
        template: String,
    },
    /// Parse, lower, typecheck, and summarize a `.oven` file's TypedIR
    Compile {
        /// Path to `.oven` source file
        file: PathBuf,
        /// Optional artifact emission (ir|lean|all)
        #[arg(long)]
        emit: Option<String>,
        /// Output directory for emitted artifacts
        #[arg(long)]
        out: Option<PathBuf>,
    },
    /// Fast static syntax, type/effect, and Model Adequacy Gate check
    Check {
        /// Path to `.oven` source file
        file: PathBuf,
    },
    /// Losslessly format a `.oven` source file
    Fmt {
        /// Path to `.oven` source file
        file: PathBuf,
        /// Check formatting without modifying the file
        #[arg(long)]
        check: bool,
        /// Write formatted output back in place
        #[arg(long)]
        write: bool,
    },
    /// Run static type, adequacy, and Big-O lints
    Lint {
        /// Path to `.oven` source file
        file: PathBuf,
        /// Treat warnings as errors
        #[arg(long)]
        deny_warnings: bool,
    },
    /// Execute a `.oven` file and display prints, logs, and PartyViews
    Roast {
        /// Path to `.oven` source file
        file: PathBuf,
        /// Override concrete/stub binding (`NAME=IMPL`)
        #[arg(long = "using")]
        using_overrides: Vec<String>,
        /// Save execution trace as JSONL
        #[arg(long)]
        save_trace: Option<PathBuf>,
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
        /// Path to `.oven` source file
        file: PathBuf,
        /// Optional expression to evaluate on each trial
        #[arg(long)]
        expr: Option<String>,
        /// Number of seeded trials
        #[arg(long, default_value_t = 100)]
        runs: usize,
    },
    /// Execute a `.oven` file and display the chronological trace and PartyViews
    Trace {
        /// Path to `.oven` source file
        file: PathBuf,
        /// Override concrete/stub binding (`NAME=IMPL`)
        #[arg(long = "using")]
        using_overrides: Vec<String>,
        /// Save execution trace as JSONL
        #[arg(long)]
        save_trace: Option<PathBuf>,
    },
    /// Run the flagship multi-stage security prover & falsifier pipeline
    Bake {
        /// Path to `.oven` source file
        file: PathBuf,
        /// Target rigor level override (L0|L1|L2|L3)
        #[arg(long)]
        level: Option<String>,
        /// Exit with code 2 on PAR-BAKED (open admits)
        #[arg(long)]
        strict: bool,
    },
    /// Run the L1 cryptanalysis & falsifier engine directly
    #[command(alias = "burn")]
    Attack {
        /// Path to `.oven` source file
        file: PathBuf,
    },
    /// Export synchronized publication artifacts (LaTeX, Lean, IR)
    Cook {
        /// Path to `.oven` source file
        file: PathBuf,
        /// Export target (latex|lean|ir)
        #[arg(long)]
        to: String,
        /// LaTeX style (cryptocode|algorithm2e|tikz)
        #[arg(long, default_value = "cryptocode")]
        style: String,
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
    /// Shortcut for `oven cook <file> --to latex`
    Latex {
        /// Path to `.oven` source file
        file: PathBuf,
        /// LaTeX style (cryptocode|algorithm2e|tikz)
        #[arg(long, default_value = "cryptocode")]
        style: String,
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
        /// Path to `.oven` source file
        file: PathBuf,
        /// Also execute declared `bench` blocks for empirical data
        #[arg(long)]
        empirical: bool,
    },
    /// Run declared inline `bench` blocks
    Bench {
        /// Path to `.oven` source file
        file: PathBuf,
    },
    /// Run inline `test` and `property` blocks across `.oven` files
    Test {
        /// One or more `.oven` source files
        #[arg(required = true)]
        files: Vec<PathBuf>,
    },
    /// Inspect ProofOven environment, project config, Lean kernel, CPU, GPU, and solvers
    Doctor,
    /// Run the lightweight JSON-RPC 2.0 stdio LSP server
    Lsp {
        /// Communicate over stdio (default)
        #[arg(long, default_value_t = true)]
        stdio: bool,
    },
}

pub fn execute_cli<I, T>(args: I) -> i32
where
    I: IntoIterator<Item = T>,
    T: Into<std::ffi::OsString> + Clone,
{
    let cli = Cli::parse_from(args);
    let cfg = RenderConfig::new(cli.format.into(), cli.color.into(), cli.quiet, cli.verbose);
    let seed = cli.seed.as_deref();
    let device = cli.device.as_str();

    match cli.command {
        Commands::Init { name, template } => compile::cmd_init(&name, &template, &cfg),
        Commands::Compile { file, emit, out } => {
            compile::cmd_compile(&file, emit.as_deref(), out.as_deref(), &cfg)
        }
        Commands::Check { file } => compile::cmd_check(&file, &cfg),
        Commands::Fmt { file, check, write } => compile::cmd_fmt(&file, check, write, &cfg),
        Commands::Lint {
            file,
            deny_warnings,
        } => compile::cmd_lint(&file, deny_warnings, &cfg),
        Commands::Roast {
            file,
            using_overrides,
            save_trace,
        } => roast::cmd_roast(
            &file,
            &using_overrides,
            device,
            seed,
            save_trace.as_deref(),
            &cfg,
        ),
        Commands::Eval {
            args,
            using_overrides,
        } => roast::cmd_eval(&args, &using_overrides, seed, device, &cfg),
        Commands::Repl { files } => repl::cmd_repl(&files, seed, device, &cfg),
        Commands::Sweep { file, expr, runs } => {
            roast::cmd_sweep(&file, expr.as_deref(), runs, seed, device, &cfg)
        }
        Commands::Trace {
            file,
            using_overrides,
            save_trace,
        } => roast::cmd_trace(
            &file,
            &using_overrides,
            device,
            seed,
            save_trace.as_deref(),
            &cfg,
        ),
        Commands::Bake {
            file,
            level,
            strict,
        } => bake::cmd_bake(&file, level.as_deref(), strict, &cfg),
        Commands::Attack { file } => bake::cmd_attack(&file, &cfg),
        Commands::Cook {
            file,
            to,
            style,
            bib,
            out,
            check,
            strict_camera_ready,
        } => cook::cmd_cook(
            &file,
            &to,
            &style,
            bib,
            out.as_deref(),
            check,
            strict_camera_ready,
            &cfg,
        ),
        Commands::Latex {
            file,
            style,
            bib,
            out,
            check,
            strict_camera_ready,
        } => cook::cmd_cook(
            &file,
            "latex",
            &style,
            bib,
            out.as_deref(),
            check,
            strict_camera_ready,
            &cfg,
        ),
        Commands::Bigo { file, empirical } => bigo::cmd_bigo(&file, empirical, device, seed, &cfg),
        Commands::Bench { file } => roast::cmd_bench(&file, device, seed, &cfg),
        Commands::Test { files } => roast::cmd_test(&files, seed, device, &cfg),
        Commands::Doctor => doctor::cmd_doctor(&cfg),
        Commands::Lsp { stdio } => lsp::cmd_lsp(stdio),
    }
}

pub fn run_cli() {
    let code = execute_cli(std::env::args_os());
    if code != 0 {
        std::process::exit(code);
    }
}
