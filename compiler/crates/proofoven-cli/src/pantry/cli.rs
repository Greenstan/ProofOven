use super::audit::cmd_audit;
use super::install::cmd_install;
use super::list::cmd_list;
use super::manage::{cmd_remove, cmd_search, cmd_update};
use super::publish::cmd_publish;
use super::vendor::cmd_vendor;
use crate::kitchen::LoadedKitchen;
use crate::render::RenderConfig;
use clap::Subcommand;
use std::path::PathBuf;

#[derive(Debug, Subcommand)]
pub enum PantryCommand {
    /// Install a `.oven` package or Tier 2 `@pack/*` solver pack
    #[command(alias = "i")]
    Install {
        /// Package name (e.g. `oven-aead`) or Tier 2 pack (e.g. `@pack/smt`)
        target: String,
        /// SecSemVer version constraint (e.g. `^0.2.0` or `0.1.0`)
        #[arg(long)]
        version: Option<String>,
        /// Local directory path containing `.oven` package sources
        #[arg(long)]
        path: Option<PathBuf>,
        /// Local mirror directory or file:// URL for offline `@pack/*` download & SHA-256 verification
        #[arg(long)]
        mirror: Option<String>,
    },
    /// Remove a `.oven` package or `@pack/*` from `ProofOven.kitchen` and `proofoven.lock`
    #[command(alias = "rm")]
    Remove {
        /// Package name or `@pack/*` identifier to remove
        target: String,
    },
    /// List installed `.oven` dependencies, bundled Tier 1 engines, and Tier 2 `@pack/*` packs
    #[command(alias = "ls")]
    List,
    /// Refresh `proofoven.lock` hashes and versions within SecSemVer bounds
    #[command(alias = "up")]
    Update {
        /// Optional specific package or `@pack/*` to update (updates all if omitted)
        target: Option<String>,
    },
    /// Search built-in catalog of `.oven` packages, stdlib modules, assumptions, detectors, and packs
    Search {
        /// Case-insensitive search query
        query: String,
    },
    /// Verify `proofoven.lock` BLAKE3 digests, check for revoked/broken entries, and inspect license hygiene
    Audit,
    /// Vendor local/path `.oven` dependencies and `proofoven.lock` snapshot for air-gapped builds
    Vendor {
        /// Output directory (defaults to `<manifest_dir>/.proofoven/pantry`)
        #[arg(long)]
        out: Option<PathBuf>,
    },
    /// Validate `ProofOven.kitchen`, hash `.oven` sources with BLAKE3, and emit a signed-ready release receipt
    Publish {
        /// Validate and emit receipt without writing release files to disk
        #[arg(long)]
        dry_run: bool,
    },
}

pub fn cmd_pantry(
    subcmd: &PantryCommand,
    loaded_kitchen: Option<&LoadedKitchen>,
    cfg: &RenderConfig,
) -> i32 {
    match subcmd {
        PantryCommand::Install {
            target,
            version,
            path,
            mirror,
        } => cmd_install(
            target,
            version.as_deref(),
            path.as_deref(),
            mirror.as_deref(),
            loaded_kitchen,
            cfg,
        ),
        PantryCommand::Remove { target } => cmd_remove(target, loaded_kitchen, cfg),
        PantryCommand::List => cmd_list(loaded_kitchen, cfg),
        PantryCommand::Update { target } => cmd_update(target.as_deref(), loaded_kitchen, cfg),
        PantryCommand::Search { query } => cmd_search(query, cfg),
        PantryCommand::Audit => cmd_audit(loaded_kitchen, cfg),
        PantryCommand::Vendor { out } => cmd_vendor(out.as_deref(), loaded_kitchen, cfg),
        PantryCommand::Publish { dry_run } => cmd_publish(*dry_run, loaded_kitchen, cfg),
    }
}
