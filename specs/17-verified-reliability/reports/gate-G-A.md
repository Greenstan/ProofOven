# External Review Gate Report: `G-A` (End of Phase A — Exploration)

- **Gate ID:** `G-A`
- **Phase / Gate Label for Findings Filenames:** `G-A`
  - External auditors write to: `specs/17-verified-reliability/auditor/<LLM_MODELNAME>_Findings_G-A.md`
  - (Red team is optional at `G-A`; primary prompt for `G-A` is `specs/17-verified-reliability/audit_prompt.md`. If run, red-team files go to `specs/17-verified-reliability/red_team/<LLM_MODELNAME>_Findings_G-A.md`.)
- **Audited Codebase Commit (Base):** `488acf9` (`main` at `oven 0.5.1`)
- **Gate Branch:** `spec17-verified-reliability` (zero changes outside `specs/17-verified-reliability/` relative to `488acf9`)
- **Date:** 2026-12-29

---

## 1. What Was Done in Phase A (Read-Only Exploration)

No compiler, Lean kernel, runtime, test, or documentation files outside `specs/17-verified-reliability/` were modified. All Phase A artifacts were produced under `specs/17-verified-reliability/`:

- **A1 Codebase Baseline (`exploration/`):**
  - `exploration/baseline.md` — fresh release build, full 14-crate workspace test suite, Spec 15 & Spec 16 harnesses, Lean 4.16.0 build, `oven audit-axioms`, `corpus_sweep.py`, and summary of the 735-target verdict snapshot.
  - `exploration/baseline_verdicts.tsv` — 735-row verdict snapshot covering every `.oven` file in `tests/` (497), `benchmarks/` (79), `examples/` (22), and every fenced ```` ```oven ```` block in `docs/` and `README.md` (137).
  - `exploration/claims_inventory.md` — audit of all verdict labels, 299 registered + 7 unregistered diagnostic codes, primitive/assumption/notion catalogs, docs, website, and CLI `--help`.
  - `exploration/current_tcb.md` — complete 3-tier TCB map across all 36 `.lean` files, `proofoven-certcheck`, `proofoven-lean-bridge`, `proofoven-prover`, `proofoven-rewrite`, `proofoven-solver`, `proofoven-cli`, and `proofoven-wasm`.
- **A2 Reference-Tool Study (`models/`):**
  - Individual tool studies for Tamarin/SAPIC+ (`tamarin.md`), ProVerif (`proverif.md`), Squirrel & DY\* (`squirrel_dystar.md`), Lean 4 (`lean4.md`), EasyCrypt (`easycrypt.md`), CertiCrypt/SSProve/FCF/CryptHOL (`certicrypt_ssprove_fcf_crypthol.md`), CryptoVerif (`cryptoverif.md`), hax & `research/` papers (`hax.md`), Why3/Dafny/Kani/SV-COMP/SMT-LIB2 (`why3_dafny_kani_svcomp.md`), and `lattice-estimator` & NIST PQC (`lattice_estimator_nist.md`).
  - Syntheses: `models/status_vocabulary.md`, `models/comparison.md`, `models/benchmark_comparison.md`.
- **A3 Literature Study (`literature/`):**
  - `literature/catalog.tsv` — 67 verified entries (40 `STANDING` + 27 `BROKEN`/`FLAWED-PROOF`/`ASSUMPTION-BROKEN`/`CRITIQUED`; `0` unverified references) with 67 individual notes under `literature/notes/`.
  - `literature/flaw_taxonomy.md` — 12 flaw classes (`F1`–`F11` mandatory + `F12` ROM-to-standard-model concrete hash instantiation) mapped to checks, §7 oracles, and 40 Phase C corpus cases.
- **A4 Gap Analysis (`exploration/gaps.md`):**
  - Feature-by-feature gap matrix across 16 ProofOven capabilities + 12 newly catalogued Phase A findings (`S17-A-01`..`S17-A-12`).
- Created `auditor/` and `red_team/` directories ready for multi-model external findings files.

---

## 2. Empirical Baseline & Manifest Numbers (Fresh Build on `488acf9`)

| Check / Suite | Result | Numbers |
|---|---|---|
| `cargo build --release -p proofoven-cli` | PASS (`exit 0`) | `oven 0.5.1` |
| `cargo test --release --workspace` (all 14 crates) | **FAIL (`exit 101`)** | **1,350 passed, 1 failed, 0 ignored** across 180 test binaries (only failure: `gate6_performance_budgets`, `KI-02`: `2979.48 ms > 1000 ms`) |
| `specs/16-soundness-remediation/tools/run_fixtures.py` | PASS (`exit 0`) | **0 of 62** fixtures reproduce a bug (`0/62` early parse/arg-order errors) |
| `specs/15-semantic-core-and-security-notions/tools/run_must_fail.sh` | PASS (`exit 0`) | **0 of 9** baked (`9/9 ok`) |
| `cd lean && lake build` | PASS (`exit 0`) | Clean build (2 `unnecessarySimpa` warnings in `CoreV3Correct.lean`) |
| `oven --format plain audit-axioms` | PASS (`exit 0`) | `CLEAN`: 152/152 rewrite bijection, 783 theorems checked, 0 forbidden axioms; 0 `sorry`/custom `axiom`/`native_decide` across all 36 `.lean` files |
| `python3 scripts/corpus_sweep.py --check-baseline` | PASS (`exit 0`) | 932 total (910 checked: 741 OK, 169 Fail; 22 Planned) |
| Phase A1 735-target verdict snapshot (`bake --no-lean`) | Complete (`0` timeouts) | `BAKED=9`, `PROOFED=52`, `NO_CLAIMS=356`, `PAR_BAKED=9`, `UNDERBAKED=98`, `BURNT_WEAK=12`, `BURNT=60`, `RAW=139` |

---

## 3. Focus Areas for External Auditors (`audit_prompt.md`)

External auditors should cover all 14 workspace crates and `lean/` as directed in `audit_prompt.md`, with particular attention to areas **least covered** by Spec 16's 62 fixtures and Phase A1's TCB sweep:

1. **Syntax, lexer/parser & IR lowering (`proofoven-syntax`, `proofoven-ir`):** contextual keywords, operator precedence, dropped clauses, duplicate declarations, type erasure in lowering (`Bits(n)`, `Z(q)`, groups), alpha-renaming / desugaring divergence.
2. **Solvers (`proofoven-solver`):** CDCL/SAT + LRAT checker soundness and bounds, `QF_BV` bit-blasting, `QF_FF` AC4/Gröbner solver (`solve_ac4_linear_first` / `UniquelyDetermined`), `QF_LRA`/`QF_UFLIA`, bundled `CaDiCaL`/`HiGHS` adapters, timeout/unknown handling.
3. **Lattice algorithms & sampling (`proofoven-lattice`, `proofoven-estimators`):** LLL/BKZ reduction, HNF, SVP/CVP enumeration, q-ary/NTRU/HNP builders, Klein/GPV/CBD/discrete-Gaussian sampling bias, overflow/precision, estimator formulas (GNFS, Pollard rho, Core-SVP, ISD, BKW, Grover) vs. published literature.
4. **Evaluator, algebra & stdlib runtime (`proofoven-eval`):** `GF(2^n)`, `Z(n)`, polynomials, matrices, elliptic curves/pairings, coercions, sampling bias, RNG seeding, KAT compliance of runtime primitives.
5. **V3 semantic core lowering & certificate binding (`proofoven-lean-bridge`, `proofoven-certcheck`, `lean/ProofOven/Kernel/CoreV3*.lean`):** whether `.oven → CoreV3` lowering can silently misrepresent a user program, drop side conditions, or miss edge cases in Slices 1–4 and `CoreV3Correct`.
6. **Cryptanalysis probes & replay (`proofoven-cryptanalysis`):** whether remaining detectors, brute-force/linear/substitution probes, ZK detectors, ROS detector, or `trace_equiv` can be bypassed, spoofed, or triggered as false positives/negatives.
7. **Auxiliary surfaces & docs drift (`proofoven-latex`, `proofoven-wasm`, `docs/`, `website/`, CLI `--help`).**

---

## 4. Known Open Issues (Do Not Re-Report Unless Changed, Regressed, or Broader)

External auditors should consult these lists first and only re-report an item if it was fixed incorrectly, regressed, or is materially broader than documented:

1. **Spec 14 open items** (`specs/14-language-audit-remediation/plan.md`): unchecked items (`PRF-20`, `PRF-26`, `PRO-02`, `PRO-08`, `PRO-09`, `PRO-10`, `PRO-14`, `PRO-16`, `PRO-17`, `PRO-18`, `PRO-22`..`25`, `DCL-05`, `DCL-06`, etc.).
2. **Spec 15 open items** (`specs/15-semantic-core-and-security-notions/plan.md`): V2 `GameIr.lean` (`gexp = a + b`, `sampleSize <= 16`, unisolated `evalAdv`); unported tactics beyond Slices 1–4 (`CoreV3`, `CoreV3Mac`, `CoreV3Sim`, `CoreV3Hybrid`).
3. **Spec 16 open read-only items & v0.5.1 known issues** (`specs/16-soundness-remediation/plan.md`):
   - `KI-01` (`HIGH`): false `🔥 BURNT` (`E_PROVER_REDUCTION_ENDPOINT_MISMATCH`) on alpha-equivalent games (`game_lower.rs` binder numbering before inlining).
   - `KI-02` (`MED`): `gate6_performance_budgets` fails (`2979.48 ms > 1000 ms` on full stdlib `verify-artifact`).
   - Open unmanifested Spec 16 items: `PC-05` (Lean `LeanWitnessV2` checks `env.contains` without statement equality), `ES-12`, `ES-13`/`ES-15`, `ES-14`, `AT-07`, `SC-05` (35/38 unverified `constant_time: true`, 8 `runtime_backed: false`), `EV-03`, `EV-04`, `EV-05`, and residual `VD-03`/`VD-04` code paths (`bake.rs:4219-4220, 4299, 4558-4566`).
4. **New Phase A findings already logged in `exploration/gaps.md`:**
   - `S17-A-01`: Default `oven bake` awards `✓ BAKED` and prints `Trusted base: Lean 4 kernel` on pure-Rust V3 without invoking Lean 4.
   - `S17-A-02`: Forged V2 certificates using `TreeForkingV2` (and arithmetic-only `QromO2hV2`, `IndiffV2`, `AgmV2`) pass `verify-cert --both` (Rust + live Lean 4) for unrelated games (`Bits(1)` vs `Bits(128)`).
   - `S17-A-03`: `E_INFOFLOW_SECRET_LEAK` from `Owl` pre-pass is wrapped in `DiagnosticEnvelope::warning` (`bake.rs:4262-4274`), allowing `◌ PROOFED` (`exit 0`).
   - `S17-A-04`: Advertised `symbolic_msr` Tier-0 symbolic protocol engine is completely unwired from `proofoven-cli` and `proofoven-wasm`; no Tamarin/ProVerif adapters exist yet.
   - `S17-A-05`: Browser WASM `bake_l2` skips Stage 2 attacks and ignores all Stage 1 errors (`"Proofed"`, `ok: true`); `bake_and_certify_rust` skips legacy/roundtrip/notion checks and returns `ok: true` on `BurntWeak`.
   - `S17-A-06`: Deferred-to-V3 hops set `mechanically_verified = true` in Stage 3, printing `✓ verified` under `--no-certify` or L2.
   - `S17-A-07`: `W_ATTACK_INCONCLUSIVE` exits `0` with `○ NO CLAIMS` / `◌ PROOFED`.
   - `S17-A-08`: `keyspace.rs:107-115` uses identifier-name matching (`is_key_param_name`); renaming `k: Bits(16)` → `material: Bits(16)` bypasses the 16-bit keyspace cap.
   - `S17-A-09`: `apply_l3_cert_conditional_estimates` (`bake.rs:3971-3977`) does not exclude `v3_failed_theorems` when Rust accepts and Lean rejects.
   - `S17-A-10`: `assumptions.rs:146-153` rates `GGH(3072)` as `132.0 b ✓ OK (GNFS)` and marks `LowOrder` as `shor_broken: false`; `primitives.rs` gives `TripleDES` `quantum_bits_num: 56 > classical_bits_num: 32`.
   - `S17-A-11`: 35/38 `constant_time: true` catalog flags unverified; `E_ADEQ_QROM_CLASSICAL_INSPECT` documented as active but never emitted.
   - `S17-A-12`: `verify_lean_source` (`runner.rs:274-277`) vacuously sets `axiom_audit_clean = true` if `#print axioms` output is absent; `audit.rs:212` skips `private` theorems; `AxiomAudit.lean` omits `CoreV3*`.
   - Additional minor drifts in `claims_inventory.md`: `bake.rs:4293` ignores `--seed os` on scheme auto-properties; `verify-artifact` skips scheme auto-correctness & notion resolution; 7 unregistered emitted codes & 21 dead registered codes; 11/14 `std.notions` entries have no Core lowering; Lean `v4.16.0` predates upstream kernel bugs `#14576`/`#14806`.

---

## 5. Gate Resolution (To Be Filled After External Audits Return)

- **Status:** **PAUSED AT GATE `G-A`** — awaiting external audit findings files in `specs/17-verified-reliability/auditor/*_Findings_G-A.md` and explicit user approval to enter Phase B (Planning).
- **External findings files processed:** *(pending)*
- **Consolidated confirmed findings & fixtures added:** *(pending)*
- **Open confirmed `CRITICAL` findings:** *(pending)*
