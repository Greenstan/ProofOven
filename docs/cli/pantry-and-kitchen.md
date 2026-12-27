# Pantry & Kitchen Manifests (`oven pantry`, `ProofOven.kitchen`, `proofoven.lock`)

ProofOven projects are configured via a single TOML-syntax **`ProofOven.kitchen`** manifest, pinned deterministically with **`proofoven.lock`**, and managed via **`oven pantry`**.

---

## 1. `ProofOven.kitchen` Manifest Schema

Scaffold a new project with `oven init <name> [--template protocol|cipher|pqc|zkp]`. Below is a complete `ProofOven.kitchen` configuration:

```toml
# ProofOven Kitchen Manifest (.kitchen — TOML syntax)

[project]
name = "my-protocol"
version = "0.1.0"
edition = "2026"
license = "MIT"
level = "L2"
src_dirs = ["src"]
test_dirs = ["tests"]

[security]
target_bits = 128
metric = "br-fixed"           # br-fixed | mw-workfactor
quantum = false
strict = false
falsify_budget_secs = 15

[exec]
seed = "0x50524F4F46303031"   # Fixed default for reproducible roast/test/sweep; pass `--seed os` for OsRng
device = "auto"               # auto | cpu | gpu
threads = 0                   # 0 = all logical cores
max_steps = 0                 # 0 = unlimited (native CLI); set e.g. 20_000_000 for CI sandboxing (WASM always caps at 5_000_000)
property_trials = 1_000
allow_io_dirs = ["tests/", "benchmarks/"]

[cook.latex]
out_dir = "target/oven/latex"
style = "cryptocode"          # cryptocode | algorithm2e | algpseudocode | tikz
bib = true
strict_camera_ready = false

[cook.lean]
out_dir = "target/oven/lean"
kernel_version = "0.1.0"

[lint]
deny_warnings = false
ascii_only = true
require_domain_sep = true
warn_bigo_mismatch = true

[solvers]
timeout_secs = 30
max_memory_mib = 4096
cache = true
tier2_packs = []

[dependencies]
# Cryptographic packages resolved via `oven pantry`
# "zk-poseidon2" = "^1.2.0"

[profile.camera-ready]
level = "L3"
strict = true
deny_warnings = true
strict_camera_ready = true
falsify_budget_secs = 120
```

Activate named profiles (such as `camera-ready`) on CI or before paper submission so `L3` certification, strict `admit` denial, and zero-drift LaTeX checks run automatically.

---

## 2. Deterministic Lockfile (`proofoven.lock`)

Every `oven pantry install`, `update`, or `vendor` operation updates **`proofoven.lock`**, recording:
- Exact resolved package versions (`SecSemVer`),
- Content-addressed **BLAKE3** integrity digests for every `.oven` package tarball and Tier-2 pack binary,
- Transitive security-assumption fingerprints so a dependency upgrade cannot silently weaken an assumption or introduce a broken primitive without triggering a diff in `oven pantry audit`.

Commit `proofoven.lock` to version control for bit-for-bit reproducible builds, CI runs, and artifact evaluations.

---

## 3. `oven pantry` Commands

| Command | Alias | Purpose |
| :--- | :---: | :--- |
| `oven pantry install [<pkg\|@pack/*>]` | `i` | Installs dependencies from `ProofOven.kitchen`, adds a package, or installs an optional Tier-2 solver/toolchain pack |
| `oven pantry remove <pkg>` | `rm` | Removes a dependency from `ProofOven.kitchen` and prunes `proofoven.lock` |
| `oven pantry list` | `ls` | Lists installed project packages, pinned versions, and installed Tier-2 `@pack/*` packs |
| `oven pantry update [<pkg>]` | `up` | Updates compatible dependencies and refreshes `proofoven.lock` |
| `oven pantry search <query>` | — | Searches the package index for protocols, primitives, or custom detectors |
| `oven pantry audit` | — | Audits dependencies against cryptographic security advisories, deprecated/broken primitives, and quantum-safety policies |
| `oven pantry vendor [--out vendor/]` | — | Downloads and checksum-verifies all packages locally for air-gapped / offline artifact evaluation |
| `oven pantry publish` | — | Runs `oven check`, `oven test`, `oven audit-axioms`, and packages a signed `SecSemVer` release |

---

## 4. Optional Tier-2 `@pack/*` Subprocess Packs

ProofOven's core compiler, pure-Rust `proofoven-solver` (CDCL/LRAT/`QF_BV`), `proofoven-estimators`, and `proofoven-lattice` work out of the box with zero external dependencies (Tier 0, `MIT`). Optional heavy or LGPL/GPL-licensed backends are isolated strictly behind subprocess/IPC boundaries as opt-in Tier-2 packs:

| Pack | What It Provides | Typical Use Case |
| :--- | :--- | :--- |
| **`@pack/lean`** | Prebuilt Lean 4 toolchain + cached `.olean` artifacts for `ProofOven.Kernel` | Zero-compile-wait `oven bake --level L3` certification |
| **`@pack/smt`** | External SMT solvers (`Z3`, `cvc5` with `QF_FF`) over SMT-LIB2 IPC | Heavy protocol bounded model checking & finite-field ZK circuit SMT |
| **`@pack/verify-rust`** | `Charon` + `Aeneas` bridge for `oven cook --to rust --verify-aeneas` | Auditing external or hand-written Rust crates in Lean 4 |
| **`@pack/groebner`** | Algebraic Grobner basis solver (`msolve`) | Algebraic attacks on low-degree arithmetic hashes (e.g., Poseidon/MiMC) |
| **`@pack/sieving`** | External lattice reduction / sieving (`flatter` / `fplll` / `G6K`) | High-dimension BKZ / HNP / LWE cryptanalysis |

```bash
oven pantry install @pack/lean
oven pantry install @pack/smt
oven doctor                  # Verify all installed Tier-0 & Tier-2 engines
```

### Offline / Local Mirror Pack Installation (`--mirror` / `PROOFOVEN_PANTRY_MIRROR`)

For air-gapped CI runners, artifact evaluations, or reproducible institutional mirrors, `oven pantry install @pack/<name>` supports local and `file://` mirror directories via **`--mirror <PATH|file://...>`** or the **`PROOFOVEN_PANTRY_MIRROR`** environment variable:

```bash
oven pantry install @pack/lean --mirror /opt/proofoven-mirror
# Or via environment variable:
PROOFOVEN_PANTRY_MIRROR=file:///opt/proofoven-mirror oven pantry install @pack/smt
```

- **Mirror manifest format:** Place a `manifest.json` (or `<name>.manifest.json` / `<name>/manifest.json`) in the mirror directory mapping the pack name to its archive filename and expected SHA-256 digest (alternatively, provide `<name>.tar` or `<name>.bundle` alongside a `<name>.tar.sha256` / `<name>.sha256` sidecar file):
  ```json
  {
    "packs": {
      "@pack/lean": {
        "file": "lean.tar",
        "sha256": "<64-hex-sha256-digest>"
      }
    }
  }
  ```
- **Verification & extraction:** `oven pantry` stages the payload, verifies its **SHA-256** digest against the manifest, computes its **BLAKE3** content digest for `proofoven.lock`, and extracts the verified archive into `.proofoven/pantry/packs/<name>/`.
- **Atomic rollback on mismatch:** If the payload digest does not match the manifest, installation aborts with **`E_PANTRY_SHA256_MISMATCH`**, deletes all temporary staging files, and leaves both `ProofOven.kitchen` and `proofoven.lock` completely untouched.

## Further Reading

- [TOML Specification v1.0.0](https://toml.io/en/)
- [Aeneas — Rust-to-Lean Functional Verification Bridge](https://github.com/AeneasVerif/aeneas)
- [Z3 Theorem Prover](https://github.com/Z3Prover/z3) · [cvc5 SMT Solver](https://cvc5.github.io/) · [msolve Gröbner Basis Solver](https://msolve.lip6.fr/) · [flatter Lattice Reduction](https://github.com/keeganryan/flatter)

Next: [Editors & LSP](editors-and-lsp.md).
