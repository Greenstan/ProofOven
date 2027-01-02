# Engines, Trust Levels & Cross-Check Policy

ProofOven defaults to pinned, battle-tested reference engines wherever their fragment applies. Native engines start `EXPERIMENTAL` or `SHADOW` and earn promotion only through measured corpus evidence, red-team review, and mutation-kill thresholds.

> **Companion references:** See [Scope & Guarantees](scope-and-guarantees.md) for the 5-component TCB and [Verdicts & Output Format](verdicts-and-output.md) for fail-closed status parsing and provenance tags.

---

## 1. Trust Levels

Defined in `compiler/crates/proofoven-engines/src/registry.rs` (`TrustLevel`):

| Trust Level | Meaning |
| :--- | :--- |
| **`KERNEL`** | Small external type-checking kernel (`leanprover/lean4:v4.16.0`) certifying ProofOven's V3 semantic core and LRAT proofs |
| **`REFERENCE`** | Pinned external verification tool, standard-library estimator table, or SMT backend treated as fallible and guarded by O12 checks |
| **`EXPERIMENTAL`** | Built-in native engine or browser WASM subset; never silently substituted for a `REFERENCE` engine; outputs are explicitly badged `EXPERIMENTAL` |
| **`SHADOW`** | Built-in native engine used only for opt-in (`--engine native`) and CI `--shadow` differential telemetry |

---

## 2. Unified Engine Registry & Pinned Versions

All 11 entries registered in `EngineRegistry` (`compiler/crates/proofoven-engines/src/registry.rs`):

| Engine ID | Version Pin | Model | Supported Fragment | Trust Level | License / Mode | Role |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `kernel-v3-lean` | `Lean v4.16.0` | Computational | V3 Semantic Core (`IND_CPA`, `EUF_CMA`, `Sim`, `HybridPKE`, `Correct`, bound algebra, guarded rewrites, LRAT) | **`KERNEL`** | Apache-2.0 / subprocess | **Default** for computational proofs |
| `tamarin` | `1.12.0` (`Maude <= 3.5.1`) | Symbolic (Dolev–Yao) | Unbounded sessions, mutable linear state, loops, DH, AC XOR, pairings, `--diff` equivalence | **`REFERENCE`** | GPL-3.0 / subprocess | **Primary default** for symbolic protocols |
| `proverif` | `2.05` | Symbolic (Dolev–Yao) | Unbounded sessions, subterm-convergent equational theories, tables/cells, `choice` equivalence | **`REFERENCE`** | GPL-2.0+ / subprocess | **Secondary default** on shared symbolic fragment (O4/O12 cross-check) |
| `cryptoverif` | `>= 2.10` | Computational (PPT) | Automatic game-hopping fragment (EtM, Signed DH, PFDH, KEM-DEM, bounded indexed sessions) | **`REFERENCE`** | CeCILL-B / subprocess | Optional cross-check (`--crosscheck cryptoverif`) |
| `easycrypt` | `r2026.05+` | Computational (PPT) | Exported `.ec` pRHL modules | **`REFERENCE`** *(interactive)* | MIT (Why3 LGPL-2.1) / export | Optional interactive export only (never push-button default) |
| `estimator-tables` | Pinned `lattice-estimator` SHA + NIST SP 800-57 / FIPS 203–205 | Concrete Bit-Security | LWE/MLWE, SIS/MSIS, NTRU, RSA/GNFS, DLP/EC, ISD, MQ, symmetric/Grover | **`REFERENCE`** *(tables)* | Clean-room data / data tables | **Default** for `oven estimate` (optional live cross-check) |
| `z3-smt2` | `5.5.0` | VC / Constraint | `QF_BV`, `QF_LRA`, `QF_UFLIA` (context-consistency check + replay on `sat`) | **`REFERENCE`** *(VC only)* | MIT / subprocess | Default external SMT backend |
| `native-symbolic-msr` | `proofoven-cryptanalysis` | Symbolic (Dolev–Yao) | Bounded Horn + Stateful MSR (fail-closed on budget hit) | **`EXPERIMENTAL`** | MIT / in-process | Opt-in (`--engine native`) & CI `--shadow` telemetry only |
| `native-trace-equiv` | `proofoven-cryptanalysis` | Symbolic (`diff`) | Bounded biprocess equivalence (control-flow & opacity fail-closed) | **`SHADOW`** | MIT / in-process | Opt-in (`--engine native`) & CI `--shadow` telemetry only |
| `native-ac4-ff` | `proofoven-solver` | ZK Circuit (`F_p`) | Linear-first + Gröbner uniqueness over prime `F_p` (BN254/BLS12-381 `BigInt`) | **`EXPERIMENTAL`** | MIT / in-process | Default for ZK counterexample replay; uniqueness labelled `EXPERIMENTAL` |
| `wasm-playground` | `proofoven-wasm` | Browser subset | Shared CLI verdict pipeline without Tamarin/ProVerif/Lean | **`EXPERIMENTAL`** | MIT / WASM | Browser playground (every output badged `EXPERIMENTAL`) |

### Version-Pin Probing

- Tested host baseline versions: **`Lean 4.16.0`** (`lean/lean-toolchain`), **`Tamarin 1.12.0`**, **`Maude 3.5.1`** (target `<= 3.5.1`), **`ProVerif 2.05`**, and **`Z3 5.5.0`**.
- `EngineRegistry::probe_tool` checks `$PATH` plus standard user-local toolchain bins (`~/.local/bin`, `~/.opam/proverif-205/bin`, `~/.elan/bin`, `~/.cargo/bin`) derived dynamically from `$HOME`.
- **Fail-closed version checks:** Live `EngineRegistry::probe_tool` enforces minimum version floors for **`tamarin` (`>= 1.12.0`)** and **`proverif` (`>= 2.05`)**, and rejects missing, empty, timed-out, or unparseable (`"unknown"`) version banners as `VersionMismatch` for `tamarin`, `proverif`, `kernel-v3-lean`, and `z3-smt2`. (`maude` is invoked indirectly by `tamarin-prover` and is not registered as a standalone entry in `EngineRegistry::new()`; exact-pin enforcement and standalone `maude <= 3.5.1` probing are tracked as a post-Spec-17 follow-up.)

---

## 3. Subprocess-Only GPL Isolation

GPL-licensed external tools — **`tamarin-prover` (GPL-3.0)**, **`proverif` (GPL-2.0+)**, and **`maude` (GPL-2.0+)** — are invoked **strictly as isolated external subprocesses** over temporary model files (`.spthy`, `.pv`) with bounded timeouts and captured stdout/stderr. ProofOven does **not** vendor, embed, statically link, or dynamically link any GPL code into the MIT-licensed compiler, crates, or WASM bundle.

---

## 4. Multi-Engine Combination & Replay Rules

Implemented in `compiler/crates/proofoven-engines/src/combine/merge.rs` (`plan/engines.md` §2):

1. **Mandatory Independent Replay for `BURNT` (Evaluated First):**
   All `CandidateBurnt` witnesses from Tamarin, ProVerif, SMT `sat`, or native cryptanalysis undergo independent Dolev–Yao / concrete replay **before** `ModelIllformed`, `Unsupported`, `Admitted`, sanity-failure, or `EngineDisagreement` checks so real verified attacks are never masked and unverified traces never trigger false disagreements.
   - If at least one witness verifies (`reexecuted_verified == true`) and no other engine proved the protocol → **`BURNT` (exit `5`)**. Failed sibling witnesses are still recorded in `notes`.
   - If **no** candidate witness replays → **`REPLAY-FAILED` (exit `6`, `E_ENGINE_REPLAY_FAILED`)** + automatic bug bundle.
2. **`ENGINE-DISAGREEMENT`:**
   If a candidate witness **passes independent replay** while the other reference engine reported `PROVED` → **`ENGINE-DISAGREEMENT` (exit `6`, `E_ENGINE_DISAGREEMENT`)** + automatic bug bundle (`<dir>/disagreement_<hash>/` containing the `.oven` source, generated `.spthy`/`.pv` models, raw stdout/stderr, replay results, and engine versions).
3. **Hard Blockers Against `PROVED`:**
   When no verified attack witness exists, ProofOven refuses to emit `PROVED` if either engine reports:
   - `ModelIllformed` → `MODEL-ILLFORMED` (exit `1`)
   - O12 sanity failure (`SanityFail`) → `MODEL-ILLFORMED` (exit `1`)
   - Admitted axioms → `UNKNOWN` (exit `3`)
   - Zero security obligations → `UNKNOWN` (exit `3`)
   - Unframed variable-length concatenation (`||`) lowered as injective tuple pairing → `UNKNOWN` (exit `3`)
4. **Agreement & Uncertain Companion:**
   - `PROVED` + `PROVED` → `PROVED` (citing both engines, versions, and model `BLAKE3` digest).
   - `PROVED` + `UNKNOWN(NO-PROOF | INCONCLUSIVE | UNSUPPORTED)` → `PROVED` citing **only** the proving engine(s) with an advisory note for the uncertain engine (never implying the uncertain engine proved the protocol).
   - Neither definite → `UNKNOWN`.
5. **No Silent Fallback (`ENGINE-UNAVAILABLE`):**
   If a required `REFERENCE` engine (`tamarin-prover` or `proverif`) is missing or fails its version pin, ProofOven emits **`ENGINE-UNAVAILABLE` (exit `3`, `E_ENGINE_UNAVAILABLE`)** with an install hint and **never** falls back silently to `native-symbolic-msr`. Users must opt into `--engine native` explicitly (every line is stamped `EXPERIMENTAL`).

---

## 5. O12 Self-Consistency & Defect Guards

Every generated `.spthy` / `.pv` model is validated by `compiler/crates/proofoven-engines/src/combine/o12.rs` and per-engine guards (`plan/engines.md` §3):

| Guard / Check | What It Enforces | Fail-Closed Behavior |
| :--- | :--- | :--- |
| **Tamarin `#917` Guard** | Statically rejects any `last(...)` call inside any `restriction` block (comment- and escape-aware scanner) | Translator refuses to emit the model |
| **Tamarin Strict Flags** | Always invokes `tamarin-prover --prove --quit-on-warning --derivcheck-timeout=60` (never `0`) | Warnings abort and fail closed as `MODEL-ILLFORMED` |
| **ProVerif `axiom` Guard** | Rejects standalone `axiom` tokens in `.pv` models unless explicitly permitted (`opts.allow_axioms`) | Guard rejects model; admitted axioms block `PROVED` |
| **Vacuity / Reachability Lemmas** | Tamarin auto-emits `exists-trace` executability and premise-fact reachability lemmas; ProVerif auto-emits `query event(E)` (must return `is false.`); SMT runs `(check-sat)` on context `Γ` alone before `Γ ∧ ¬φ` | Any unreachable premise or `unsat` context fails closed as `MODEL-ILLFORMED` |
| **Duality Oracle** | For the first `all-traces` secrecy lemma, checks `all-traces φ` against `exists-trace ¬φ` (they must disagree); returns typed `CheckOutcome<String>` (`Skipped` if no secrecy lemma exists) | Agreement or malformed lemma header fails closed (`CheckedFail`) |
| **Configuration / Heuristic Invariance** | `o12.rs` runs Tamarin across built-in non-oracle rankings `--heuristic=S`, `s`, `C` (note: `--heuristic=O` requires an external `./oracle` executable) and requires homogeneous definite verdicts (`PROVED` or `BURNT`) | Any flip, error, or inconclusive heuristic run fails invariance |
| **Equivalence Symmetry** | Swaps `diff(L, R) ↔ diff(R, L)` (Tamarin `--diff`) and `choice[L, R] ↔ choice[R, L]` (ProVerif) | Asymmetric definite verdicts fail `diff_symmetry_passed` |

---

## 6. Native Engine Promotion Criteria

Per `specs/17-verified-reliability/plan/engines.md` §4, a native engine (`native-symbolic-msr`, `native-trace-equiv`, `native-ac4-ff`) remains `EXPERIMENTAL` / `SHADOW` and may be promoted for a specific fragment only when **all four** conditions hold:

1. **Zero definite-wrong answers** against reference engines across 100% of the labelled corpus and upstream regression subsets.
2. **Clean internal red-team round** finding zero soundness or translation breaks.
3. **`O6` mutation kill rate ≥ 95%** across all security-relevant decision paths in that engine.
4. **Shadow agreement across `N` consecutive releases** *(proposed default awaiting user sign-off: **`N = 3`** consecutive releases with `0` definite disagreements)*.

Any single definite-wrong answer immediately demotes a promoted engine back to `EXPERIMENTAL`.

---

## 7. Browser WASM `EXPERIMENTAL` Policy

The browser target (`compiler/crates/proofoven-wasm/`) executes the shared, filesystem-free **`proofoven-pipeline`** crate directly in WebAssembly without live Lean 4, Tamarin, ProVerif, or Z3 subprocesses:

- Every WASM bake/protocol result carries an explicit `EXPERIMENTAL` trust badge (`trust_level: "EXPERIMENTAL"`).
- `proofoven-wasm` never emits `✓ BAKED` / Lean-kernel-certified claims; live certification and reference symbolic verification require the local `oven` CLI with pinned toolchains.
- Native bounded MSR execution in WASM fails closed as `BudgetExhausted` on state/depth limits rather than claiming bounded verification is unbounded.
