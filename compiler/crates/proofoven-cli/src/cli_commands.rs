use clap::Args;
use std::path::PathBuf;

#[derive(Debug, Args)]
pub(crate) struct RoastArgs {
    /// Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`)
    pub(crate) file: Option<PathBuf>,
    /// Override concrete/stub binding (`NAME=IMPL`)
    #[arg(long = "using")]
    pub(crate) using_overrides: Vec<String>,
    /// Save execution trace as JSONL
    #[arg(long)]
    pub(crate) save_trace: Option<PathBuf>,
    /// Filter execution to a named scenario
    #[arg(long)]
    pub(crate) scenario: Option<String>,
    /// Override a party input (`Party.port=val`, repeatable)
    #[arg(long = "input")]
    pub(crate) input_overrides: Vec<String>,
    /// Override input generator function
    #[arg(long = "gen")]
    pub(crate) gen_override: Option<String>,
    /// Randomize protocol inputs using seed
    #[arg(long)]
    pub(crate) random_inputs: bool,
    /// Redact secret values in displayed output/traces
    #[arg(long)]
    pub(crate) redact_secrets: bool,
    /// Optional VM/evaluator execution step cap (`0` = unlimited, default)
    #[arg(long)]
    pub(crate) max_steps: Option<usize>,
    /// Auto-resolve constrained `stub` declarations to top-ranked concrete primitives
    #[arg(long = "auto-resolve")]
    pub(crate) auto_resolve: bool,
}

#[derive(Debug, Args)]
pub(crate) struct TraceArgs {
    /// Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`)
    pub(crate) file: Option<PathBuf>,
    /// Override concrete/stub binding (`NAME=IMPL`)
    #[arg(long = "using")]
    pub(crate) using_overrides: Vec<String>,
    /// Save execution trace as JSONL
    #[arg(long)]
    pub(crate) save_trace: Option<PathBuf>,
    /// Launch interactive ratatui Time-Travel Trace Debugger
    #[arg(long)]
    pub(crate) tui: bool,
    /// Highlight/filter trace events matching breakpoint (abort | oracle:<name> | nonce_reuse | round:<r>)
    #[arg(long = "break-on")]
    pub(crate) break_on: Option<String>,
    /// Emit step-by-step subcomponent traces for built-in SHA256 and AES128 calls
    #[arg(long = "into-primitives")]
    pub(crate) into_primitives: bool,
    /// Redact secret values in displayed output/traces
    #[arg(long)]
    pub(crate) redact_secrets: bool,
}

#[derive(Debug, Args)]
pub(crate) struct BakeArgs {
    /// Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`)
    pub(crate) file: Option<PathBuf>,
    /// Target rigor level override (L0|L1|L2|L3)
    #[arg(long)]
    pub(crate) level: Option<String>,
    /// Exit with code 2 on PAR-BAKED (open admits)
    #[arg(long)]
    pub(crate) strict: bool,
    /// Target bit-security level (defaults to `security.target_bits` or 128)
    #[arg(long, allow_hyphen_values = true)]
    pub(crate) target_bits: Option<f64>,
    /// Concrete security metric (br-fixed|mw-workfactor)
    #[arg(long)]
    pub(crate) metric: Option<String>,
    /// Evaluate quantum / post-quantum bit security
    #[arg(long)]
    pub(crate) quantum: bool,
    /// Export emitted Lean 4 ProofCertificateV1 into this directory
    #[arg(long)]
    pub(crate) export_lean: Option<PathBuf>,
    /// Skip live Lean 4 invocation (still runs pure-Rust `proofoven-certcheck` certification); conflicts with --certify-lean/--certify-both
    #[arg(long)]
    pub(crate) no_lean: bool,
    /// Skip Stage 4 certification entirely (both Rust and Lean; fast uncertified mode, reports ◌ PROOFED at best); conflicts with explicit certification flags
    #[arg(long = "no-certify", conflicts_with_all = ["certify_rust", "certify_lean", "certify_both"])]
    pub(crate) no_certify: bool,
    /// Synthesize candidate UC/ideal-world simulator skeletons via CEGIS
    #[arg(long = "synthesize-sim")]
    pub(crate) synthesize_sim: bool,
    /// Auto-resolve constrained `stub` declarations at L0/L1/L2 (rejected at L3 --strict with E_L3_UNPINNED_AUTO_RESOLVE)
    #[arg(long = "auto-resolve")]
    pub(crate) auto_resolve: bool,
    /// Display ranked primitive suggestions for constrained `stub` declarations
    #[arg(long = "suggest-primitives")]
    pub(crate) suggest_primitives: bool,
    /// Verify L3 certificates using pure-Rust `proofoven-certcheck` (default; sub-millisecond, no Lean required)
    #[arg(long = "certify-rust")]
    pub(crate) certify_rust: bool,
    /// Verify L3 certificates using live Lean 4 kernel (`lake env lean`); conflicts with --no-lean
    #[arg(long = "certify-lean", conflicts_with = "no_lean")]
    pub(crate) certify_lean: bool,
    /// Run BOTH `proofoven-certcheck` AND live `lake env lean`, asserting 100% differential agreement; conflicts with --no-lean
    #[arg(long = "certify-both", conflicts_with = "no_lean")]
    pub(crate) certify_both: bool,
    /// Emit canonical `ProofCertificateV1` (or `ProofCertificateV2` with `--cert-v2`) JSON certificate to this path
    #[arg(long = "emit-cert")]
    pub(crate) emit_cert: Option<PathBuf>,
    /// Use Phase 10 `ProofCertificateV2` (`schema_version = 2`, GameIr + pRHL kernel) for L3 certification and `--emit-cert`
    #[arg(long = "cert-v2")]
    pub(crate) cert_v2: bool,
    /// Symbolic protocol engine (auto|tamarin|proverif|both|native)
    #[arg(long = "engine")]
    pub(crate) engine: Option<String>,
    /// Run experimental native symbolic engine in shadow mode alongside reference engine(s)
    #[arg(long = "shadow")]
    pub(crate) shadow: bool,
}

#[derive(Debug, Args)]
pub(crate) struct VerifyCertArgs {
    /// Path to canonical `ProofCertificateV1` / `ProofCertificateV2` JSON file
    pub(crate) cert: PathBuf,
    /// Independently parse & lower `<FILE>` and enforce pre-checker header binding (`E_CERT_SOURCE_MISMATCH`)
    #[arg(long)]
    pub(crate) source: Option<PathBuf>,
    /// Override path to `lean/` Lake workspace directory
    #[arg(long)]
    pub(crate) lean_root: Option<PathBuf>,
    /// Verify using pure-Rust `proofoven-certcheck` (default; sub-millisecond, no Lean required)
    #[arg(long)]
    pub(crate) rust: bool,
    /// Verify using live Lean 4 kernel (`lake env lean`)
    #[arg(long)]
    pub(crate) lean: bool,
    /// Cross-check with BOTH `proofoven-certcheck` AND live `lake env lean`
    #[arg(long)]
    pub(crate) both: bool,
}

#[derive(Debug, Args)]
pub(crate) struct EstimateArgs {
    /// Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`)
    pub(crate) file: Option<PathBuf>,
    /// Estimate a named PQC or classical scheme directly (e.g. ml-kem-768, ml-dsa-65, rsa-2048, p256)
    #[arg(long)]
    pub(crate) scheme: Option<String>,
    /// Estimate and plot a cryptographic family security curve directly (e.g. ml-kem, ml-dsa, slh-dsa, mceliece, mq, lpn)
    #[arg(long)]
    pub(crate) family: Option<String>,
    /// Target bit-security level (defaults to `security.target_bits` or 128)
    #[arg(long, allow_hyphen_values = true)]
    pub(crate) target_bits: Option<f64>,
    /// Concrete security metric (br-fixed|mw-workfactor)
    #[arg(long)]
    pub(crate) metric: Option<String>,
    /// Evaluate quantum / post-quantum bit security
    #[arg(long)]
    pub(crate) quantum: bool,
    /// Synthesize recommended MLWE parameters for the target bit-security level
    #[arg(long = "synthesize-params")]
    pub(crate) synthesize_params: bool,
    /// Render a terminal Unicode Braille bit-security curve plot
    #[arg(long)]
    pub(crate) plot: bool,
    /// Export the security curve plot as a self-contained SVG file
    #[arg(long = "export-svg")]
    pub(crate) export_svg: Option<PathBuf>,
    /// Export the security curve plot as a publication-ready LaTeX PGFPlots `.tex` file
    #[arg(long = "export-pgfplots")]
    pub(crate) export_pgfplots: Option<PathBuf>,
}

#[derive(Debug, Args)]
pub(crate) struct AttackArgs {
    /// Path to `.oven` source file or `target.json` (defaults to `project.entry` in `ProofOven.kitchen`)
    pub(crate) file: Option<PathBuf>,
    /// Cryptanalysis pillar (all|sym|nt|proto|equiv|reduction|zk|ros|bv)
    #[arg(long)]
    pub(crate) pillar: Option<String>,
    /// Pillar 6.4c symmetric engine mode (impossible|boomerang|rot-xor|division|all)
    #[arg(long = "sym-mode")]
    pub(crate) sym_mode: Option<String>,
    /// Execute specific built-in or `.oven` `detector`/`attack_model` plugin(s) by ID (repeatable)
    #[arg(long = "plugin")]
    pub(crate) plugin: Vec<String>,
    /// Certify AES 4-round Wide Trail active S-box lower bound with LRAT UNSAT proof
    #[arg(long = "certify-lrat")]
    pub(crate) certify_lrat: bool,
    /// Launch interactive Ratatui attack heatmap & witness explorer
    #[arg(long)]
    pub(crate) tui: bool,
    /// Mode-B concrete target: path to target JSON / `.oven` file, or a `.oven` symbol/scenario/S-box selector
    #[arg(long)]
    pub(crate) target: Option<String>,
    /// Extract concrete targets from a saved `.oventrace.jsonl` trace (v1/v2)
    #[arg(long = "from-trace")]
    pub(crate) from_trace: Option<PathBuf>,
    /// Override a Mode-B target parameter (`KEY=VALUE`), repeatable
    #[arg(long = "param", value_name = "KEY=VALUE")]
    pub(crate) params: Vec<String>,
    /// Deterministically select an eligible key from target candidates using policy + CRT/attack checks
    #[arg(long = "select-key")]
    pub(crate) select_key: bool,
    /// Symbolic protocol engine (auto|tamarin|proverif|both|native)
    #[arg(long = "engine")]
    pub(crate) engine: Option<String>,
    /// Run experimental native symbolic engine in shadow mode alongside reference engine(s)
    #[arg(long = "shadow")]
    pub(crate) shadow: bool,
}

#[derive(Debug, Args)]
pub(crate) struct CookArgs {
    /// Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`)
    pub(crate) file: Option<PathBuf>,
    /// Export target (latex|lean|ir|rust|bin)
    #[arg(long)]
    pub(crate) to: String,
    /// Entry function or protocol for `--to bin`
    #[arg(long)]
    pub(crate) entry: Option<String>,
    /// Verify emitted Lean 4 certificate live with `lake env lean`
    #[arg(long)]
    pub(crate) verify: bool,
    /// Emit Tier 0 translation-validation `<stem>.cert.lean` alongside `--to rust`
    #[arg(long)]
    pub(crate) certify: bool,
    /// Verify generated Rust via Tier 2 `@pack/verify-rust` (`charon` + `aeneas`)
    #[arg(long = "verify-aeneas")]
    pub(crate) verify_aeneas: bool,
    /// LaTeX style (cryptocode|algorithm2e|alg2e|algpseudocode|tikz)
    #[arg(long)]
    pub(crate) style: Option<String>,
    /// Include BibTeX references (`oven_refs.bib`)
    #[arg(long)]
    pub(crate) bib: bool,
    /// Output directory (or executable file path for `--to bin`)
    #[arg(long)]
    pub(crate) out: Option<PathBuf>,
    /// Verify provenance hash against existing generated `.tex` file
    #[arg(long)]
    pub(crate) check: bool,
    /// Reject L0 drafts and open admits
    #[arg(long)]
    pub(crate) strict_camera_ready: bool,
}

#[derive(Debug, Args)]
pub(crate) struct LatexArgs {
    /// Path to `.oven` source file (defaults to `project.entry` in `ProofOven.kitchen`)
    pub(crate) file: Option<PathBuf>,
    /// LaTeX style (cryptocode|algorithm2e|alg2e|algpseudocode|tikz)
    #[arg(long)]
    pub(crate) style: Option<String>,
    /// Include BibTeX references (`oven_refs.bib`)
    #[arg(long)]
    pub(crate) bib: bool,
    /// Output directory for exported files
    #[arg(long)]
    pub(crate) out: Option<PathBuf>,
    /// Verify provenance hash against existing generated `.tex` file
    #[arg(long)]
    pub(crate) check: bool,
    /// Reject L0 drafts and open admits
    #[arg(long)]
    pub(crate) strict_camera_ready: bool,
}

#[derive(Debug, Args)]
pub(crate) struct KernelArgs {
    /// Path to literate `.oven.md` notebook
    pub(crate) notebook: Option<PathBuf>,
    /// Write executed Markdown with rendered cell outputs to this path
    #[arg(long)]
    pub(crate) out: Option<PathBuf>,
    /// Install ProofOven Jupyter kernelspec (`kernel.json`)
    #[arg(long = "install-jupyter")]
    pub(crate) install_jupyter: bool,
    /// Target directory for `--install-jupyter` (defaults to `~/.local/share/jupyter/kernels/proofoven`)
    #[arg(long = "kernelspec-dir")]
    pub(crate) kernelspec_dir: Option<PathBuf>,
    /// Run line-delimited JSON-RPC Jupyter-bridge over stdio
    #[arg(long)]
    pub(crate) stdio: bool,
}

#[derive(Debug, Args)]
pub(crate) struct VerifyArtifactArgs {
    /// Path to a `.oven` file or project directory
    pub(crate) path: PathBuf,
    /// Output path for an editorial SVG verification badge
    #[arg(long = "out-badge")]
    pub(crate) out_badge: Option<PathBuf>,
    /// Enforce soundness mutation suite, Lean 4 axiom hygiene audit, and dual Rust+Lean certification
    #[arg(long)]
    pub(crate) strict: bool,
    /// Override path to `lean/` Lake workspace directory for `--strict`, `--certify-lean`, or `--certify-both`
    #[arg(long)]
    pub(crate) lean_root: Option<PathBuf>,
    /// Certify L3 theorems via live Lean 4 kernel (`lake env lean`); conflicts with --no-lean
    #[arg(long = "certify-lean", conflicts_with = "no_lean")]
    pub(crate) certify_lean: bool,
    /// Certify L3 theorems via BOTH `proofoven-certcheck` and live Lean 4 (differential parity); conflicts with --no-lean
    #[arg(long = "certify-both", conflicts_with = "no_lean")]
    pub(crate) certify_both: bool,
    /// Skip Lean 4 invocation (uses pure-Rust `proofoven-certcheck` and pure-Rust mutant suite)
    #[arg(long = "no-lean")]
    pub(crate) no_lean: bool,
    /// Emit canonical `ProofCertificateV1` (or `ProofCertificateV2` with `--cert-v2`) JSON certificates into this directory
    #[arg(long = "emit-certs")]
    pub(crate) emit_certs: Option<PathBuf>,
    /// Use Phase 10 `ProofCertificateV2` (`schema_version = 2`, GameIr + pRHL kernel) for L3 certification
    #[arg(long = "cert-v2")]
    pub(crate) cert_v2: bool,
}
