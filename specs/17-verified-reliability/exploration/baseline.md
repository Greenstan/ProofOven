# ProofOven Phase A1 Codebase Baseline (`HEAD 488acf9` / `oven 0.5.1`)

> **Spec 17 Deliverable:** `exploration/baseline.md` (Phase A1).
> **Codebase commit audited:** `488acf9` (branch `spec17-verified-reliability` created off `main`; zero changes outside `specs/17-verified-reliability/`).
> **Date:** 2026-12-29.
> **Machine / resource footprint:** 63 GB free disk before builds → 57 GB free disk after full workspace release build & tests (well above the 15 GB floor); 18 GB available RAM; `CARGO_BUILD_JOBS=4`, `--test-threads=4`.

---

## 1. Release Build & Toolchain Baseline

- **Command:** `cargo build --release --manifest-path compiler/Cargo.toml -p proofoven-cli`
  - **Exit code:** `0` (`Finished release profile [optimized] target(s) in 3m 47s`)
  - **Binary:** `compiler/target/release/oven` → `oven 0.5.1`
- **Available local toolchains:**
  - `cargo` / `rustc` (installed under user cargo bin)
  - `lean` / `lake` / `elan` (`leanprover/lean4:v4.16.0`, pinned in `lean/lean-toolchain`; no Mathlib dependency)
  - `bun` (installed under user bun bin)
- **External reference tools NOT yet installed locally (planned for Phase B `plan/toolchain.md` / Phase C):**
  - `tamarin-prover`, `maude`, `opam`, `proverif`, `cryptoverif`, `easycrypt`, `z3`, `cvc5`
- **Tracking:** No `.beads` database exists; work will be tracked in `specs/17-verified-reliability/plan/tracker.md` per §3 (no `bd init` run).

---

## 2. Exact Baseline Test & Verification Outputs

### 2.1 Spec 16 Soundness Manifest (`run_fixtures.py`)
- **Command:** `python3 specs/16-soundness-remediation/tools/run_fixtures.py compiler/target/release/oven`
- **Exit code:** `0`
- **Output summary:** `0 of 62 fixtures still reproduce a soundness bug.`
- **Runner integrity check (Spec 16 §I):** Verified all 62 rows against `E_PARSE_|E_SYNTAX_|E_AMBIGUOUS_ARG_ORDER`: **`0` of `62` hit early parse or arg-order errors.**
- **Note:** As documented in `exploration/gaps.md`, passing all 62 manifest rows does *not* close all underlying root-cause families (`S17-A-01`..`S17-A-12`, `KI-01`, `KI-02`, and unmanifested Spec 16 items remain open).

### 2.2 Spec 15 Must-Fail Regression Suite (`run_must_fail.sh`)
- **Command:** `bash specs/15-semantic-core-and-security-notions/tools/run_must_fail.sh compiler/target/release/oven`
- **Exit code:** `0`
- **Output summary:** **0 of 9 baked** (all 9 rows `ok`: `mf01_one_equals_zero.oven` through `mf09_threat_nonsense.oven`).

### 2.3 Lean 4 Kernel Build & Axiom Audit
- **Command:** `cd lean && lake build`
  - **Exit code:** `0`
  - **Output:** `Build completed successfully.` (2 `unnecessarySimpa` linter warnings in `ProofOven/Kernel/CoreV3Correct.lean:3737, 3862`).
- **Command:** `compiler/target/release/oven --format plain audit-axioms`
  - **Exit code:** `0`
  - **Output:**
    ```text
    == ProofOven Axiom & Bijection Audit [✓ AUDIT CLEAN] ==
    1-to-1 Rust ↔ Lean Rewrite Rule Bijection
      Status  : MATCHED  (152/152 matched, missing = 0, extra = 0)
    Live Lean 4 `#print axioms` Verification
      Status  : CLEAN  (0 forbidden axiom(s), 783 theorem(s) checked)
      Allowed : propext, Classical.choice, Quot.sound
    ```
- **Direct scan of all 36 `.lean` files** (`30` under `lean/ProofOven/**`, `6` under `lean/Tests/**`): `0` custom `axiom`, `0` `sorry`, `0` `admit`, `0` `unsafe`/`implemented_by`/`extern`/`native_decide`/`partial`/`opaque` outside comments (`exploration/current_tcb.md` §2).

### 2.4 Rust Workspace Test Suite (All 14 Crates, Release Profile)
- **Primary workspace command:** `cargo test --release --manifest-path compiler/Cargo.toml --workspace -- --test-threads=4`
  - **Exit code:** `101` (stopped after `proofoven-cli::verify_artifact_soundness_tests::gate6_performance_budgets`)
  - **Failure detail (known issue Spec 16 `KI-02`):**
    ```text
    ---- gate6_performance_budgets stdout ----
    [Gate 6] Single L3 file: inner=222.93 ms, wall=236.55 ms
    [Gate 6] Full stdlib (13 files, 18 theorems, 4 certified, tier="Failed"): inner=2967.46 ms, wall=2979.48 ms
    thread 'gate6_performance_budgets' panicked at crates/proofoven-cli/tests/verify_artifact_soundness_tests.rs:1112:5:
    full stdlib directory exceeded 1000 ms wall budget: 2979.48 ms
    ```
- **Complete 14-crate breakdown** (running remaining test binaries after the early stop):

| Run Scope | Test Binaries | Passed | Failed | Ignored | Exit |
|---|---:|---:|---:|---:|---:|
| `proofoven-certcheck` + `proofoven-cli` (through `verify_artifact_soundness_tests`) | 43 | 356 | 1 (`KI-02`) | 0 | `101` |
| `proofoven-cli` remaining `wave1_*`..`wave9_*` suites | 11 | 63 | 0 | 0 | `0` |
| `proofoven-wasm` | 2 | 4 | 0 | 0 | `0` |
| Remaining 11 crates (`cryptanalysis`, `estimators`, `eval`, `ir`, `latex`, `lattice`, `lean-bridge`, `prover`, `rewrite`, `solver`, `syntax`) | 124 | 927 | 0 | 0 | `0` |
| **Total (all 14 workspace crates)** | **180** | **1,350** | **1** | **0** | **`101`** |

### 2.5 Committed Corpus Sweep Baseline (`corpus_sweep.py`)
- **Command:** `python3 scripts/corpus_sweep.py --check-baseline`
- **Exit code:** `0` (`Corpus baseline OK (tests/corpus/baseline.json)`)
- **Counts:** `932` total (`910` checked: `741 OK`, `169 Fail`; `22 Planned`) across `tests` (177), `audit_repros` (320), `benchmarks` (79), `examples` (22), `stdlib` (13), `docs` (137), `specs` (22), `website` (161), `editors` (1).

---

## 3. Full `.oven` & Docs Code-Block Verdict Snapshot (`exploration/baseline_verdicts.tsv`)

Every `.oven` file under `tests/`, `benchmarks/`, `examples/` and every fenced ```` ```oven ```` code block under `docs/**/*.md` and `README.md` (**735 targets total**) was executed with `compiler/target/release/oven --format plain bake --no-lean <file>` (30 s per-file timeout; `0` timeouts, `0` crashes). Full per-file output (file, command, verdict, exit code, key diagnostics) is stored in `specs/17-verified-reliability/exploration/baseline_verdicts.tsv`.

| Group | Total | `BAKED` | `PROOFED` | `NO_CLAIMS` | `PAR_BAKED` | `UNDERBAKED` | `BURNT_WEAK` | `BURNT` | `RAW` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `tests/` | 497 | 5 | 26 | 232 | 4 | 65 | 5 | 34 | 126 |
| `benchmarks/` | 79 | 0 | 11 | 16 | 2 | 23 | 4 | 22 | 1 |
| `examples/` | 22 | 1 | 7 | 10 | 2 | 0 | 1 | 1 | 0 |
| `docs/` + `README.md` code blocks | 137 | 3 | 8 | 98 | 1 | 10 | 2 | 3 | 12 |
| **Total** | **735** | **9** | **52** | **356** | **9** | **98** | **12** | **60** | **139** |

Key observations from the snapshot:
- Only **9 of 735** targets achieve `✓ BAKED` (all on V3 Slice 1–4 programs, and without invoking Lean 4 when `--no-lean` or default flags are used).
- **0 of 79** `benchmarks/` achieve `✓ BAKED` (consistent with `benchmarks/v2/correctness_suite/CORRECTNESS_REPORT.md`, where `A01`–`A14` are `Underbaked` or `Burnt` via `KI-01` / `E_PROVER_UNCHECKED_TACTIC`).
- **12 of 137** `docs/` code blocks fail with `RAW`, **10** `UNDERBAKED`, **3** `BURNT`, and **2** `BURNT_WEAK`.

---

## 4. Accompanying Phase A1/A4 Artifacts

- `specs/17-verified-reliability/exploration/baseline_verdicts.tsv` — 735-row verdict snapshot (`tests/`, `benchmarks/`, `examples/`, `docs/`).
- `specs/17-verified-reliability/exploration/claims_inventory.md` — full audit of verdicts, 299+7 diagnostic codes, primitive/assumption/notion catalogs, docs, website, and CLI `--help`.
- `specs/17-verified-reliability/exploration/current_tcb.md` — complete 3-tier TCB map across Lean (36 files), Rust certcheck (14.5k LOC), Lean bridge (15.1k LOC), prover, rewrite, solver, CLI, and WASM.
- `specs/17-verified-reliability/exploration/gaps.md` — feature gap matrix + 12 new Phase A findings (`S17-A-01`..`S17-A-12`) in §6 rubric format.
