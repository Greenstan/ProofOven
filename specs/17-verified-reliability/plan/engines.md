# Engine Registry, Reference Adapters & Promotion Criteria (`plan/engines.md`)

> **Spec 17 Phase B Deliverable:** `plan/engines.md` (§5 item 4, §5.4).
> **Principle:** Battle-tested reference engines are the defaults wherever their fragment applies; ProofOven's native engines start `EXPERIMENTAL` / `SHADOW` and earn promotion through measured evidence. GPL tools are invoked strictly as external subprocesses (never vendored or linked into MIT ProofOven).

---

## 1. Unified Engine Registry (`compiler/crates/proofoven-engines/`)

One central `EngineRegistry` describes every backend with `(id, version, model, fragment, trust_level, license, invocation_mode)`:

| Engine ID | Version Pin | Model | Supported Fragment | Trust Level | License / Mode | Role |
|---|---|---|---|---|---|---|
| `kernel-v3-lean` | Lean `v4.16.0` | Computational | V3 Semantic Core (`IND_CPA`, `EUF_CMA`, `Sim`, `HybridPKE`, `Correct`, bound algebra, guarded rewrites, LRAT) | **`KERNEL`** | Apache-2.0 / subprocess | **Default** for computational proofs |
| `tamarin` | `1.12.0` (Maude `<= 3.5.1`) | Symbolic (Dolev–Yao) | Unbounded sessions, mutable linear state, loops, DH, AC XOR, pairings, `--diff` equivalence | **`REFERENCE`** | GPL-3.0 / subprocess | **Primary default** for symbolic protocols |
| `proverif` | `2.05` | Symbolic (Dolev–Yao) | Unbounded sessions, subterm-convergent equational theories, tables/cells, `choice` equivalence | **`REFERENCE`** | GPL-2.0+ / subprocess | **Secondary default** on shared symbolic fragment (O4/O12 cross-check) |
| `cryptoverif` | `>= 2.10` | Computational (PPT) | Automatic game-hopping fragment (EtM, Signed DH, PFDH, KEM-DEM, bounded indexed sessions) | **`REFERENCE`** | CeCILL-B / subprocess | **Optional cross-check** (`--crosscheck cryptoverif`) |
| `easycrypt` | `r2026.05+` | Computational (PPT) | Exported `.ec` pRHL modules | **`REFERENCE`** *(interactive)* | MIT (Why3 LGPL-2.1) / export | **Optional interactive export only** (never push-button default) |
| `estimator-tables` | Pinned `lattice-estimator` SHA + NIST SP 800-57 / FIPS 203–205 | Concrete Bit-Security | LWE/MLWE, SIS/MSIS, NTRU, RSA/GNFS, DLP/EC, ISD, MQ, symmetric/Grover | **`REFERENCE`** *(tables)* | Clean-room data + provenance | **Default** for `oven estimate` (optional Docker/Sage live O4 cross-check) |
| `z3-smt2` | `5.5.0` (installed) | VC / Constraint | `QF_BV`, `QF_LRA`, `QF_UFLIA` (with context-consistency check + replay on `sat`) | **`REFERENCE`** *(VC only)* | MIT / subprocess | Default external SMT backend (fixed stdin/stdout deadlock `AUD-SLV-67` & exit-status check `AUD-SLV-66`) |
| `native-symbolic-msr` | `proofoven-cryptanalysis` | Symbolic | Bounded Horn + Stateful MSR (`symbolic_msr.rs`, fixed fail-closed on budget hit) | **`EXPERIMENTAL` / `SHADOW`** | MIT / in-process | Opt-in (`--engine native`) & CI `--shadow` telemetry only |
| `native-trace-equiv` | `proofoven-cryptanalysis` | Symbolic (`diff`) | Bounded biprocess equivalence (`trace_equiv.rs`, fixed control-flow & opacity fail-closed) | **`EXPERIMENTAL` / `SHADOW`** | MIT / in-process | Opt-in (`--engine native`) & CI `--shadow` telemetry only |
| `native-ac4-ff` | `proofoven-solver` | ZK Circuit ($\mathbb{F}_p$) | Linear-first + Gröbner uniqueness over prime $\mathbb{F}_p$ (multi-point, SSA, BN254/BLS12-381 `BigInt`) | **`EXPERIMENTAL`** *(refutation `BURNT` via replay is `CERTAIN`)* | MIT / in-process | Default for ZK counterexample replay; `UniquelyDetermined` labelled `EXPERIMENTAL` until proof-carrying |
| `wasm-playground` | `proofoven-wasm` | Browser subset | Runs shared CLI verdict pipeline without Tamarin/ProVerif/Lean | **`EXPERIMENTAL`** | MIT / WASM | Every browser output explicitly badged `EXPERIMENTAL` |

---

## 2. Combining Results Across Engines (§5.4)

1. **Agreement Rule:** On the shared symbolic fragment (subterm-convergent protocols without AC XOR), run both `tamarin` and `proverif`.
   - `PROVED` + `PROVED` → `PROVED` (citing both engines, versions, and model digests).
   - `PROVED` + `UNKNOWN(NO-PROOF | INCONCLUSIVE)` → `PROVED` (from the definite engine) with advisory note on the uncertain engine, provided all O12 sanity lemmas pass.
   - `BURNT` (replayed) + `PROVED` (or any two conflicting definite answers) → **`ENGINE-DISAGREEMENT` (exit `6`)** + automatic bug-bundle dump (`<dir>/disagreement_<hash>/` containing `.oven`, generated `.spthy`/`.pv`, raw stdout/stderr, engine versions).
2. **Mandatory Native Replay for `BURNT`:** Any attack trace from Tamarin, ProVerif, SMT `sat`, or native cryptanalysis MUST be replayed by ProofOven's independent replay verifier on fresh random inputs. Replay success → `BURNT`; replay failure → **`REPLAY-FAILED` (exit `6`)** + bug bundle.
3. **No Silent Fallback:** If a default `REFERENCE` engine (`tamarin-prover` or `proverif`) is missing from `$PATH`, emit **`UNKNOWN(ENGINE-UNAVAILABLE(tamarin, install hint))`** (exit `3`). **Never** silently fall back to `native-symbolic-msr` or AST heuristics; users must explicitly opt into `--engine native` (which stamps `EXPERIMENTAL` on every line).

---

## 3. Audited Translator & O12 Self-Consistency Guards

Every generated `.spthy` / `.pv` / `.cv` model passes through the audited translator (`proofoven-engines`) with mandatory O12 guards:
1. **Translation Spec & Golden Tests:** Written IR-to-Tamarin and IR-to-ProVerif semantics tables with golden `.oven → .spthy/.pv` tests and round-trip syntax validation.
2. **Mandatory Sanity & Reachability Lemmas (Vacuity Defense):**
   - Tamarin: auto-emit `exists-trace` executability lemma for full protocol completion AND one `exists-trace` per action fact referenced in any security lemma's premise. If ANY sanity lemma returns `falsified - no trace found`, fail closed as **`MODEL-ILLFORMED`**.
   - ProVerif: auto-emit `query event(E)` for every premise event `E`; if ProVerif proves `is true.` (meaning `E` is unreachable / vacuous), fail closed as **`MODEL-ILLFORMED`**.
   - SMT: run `(check-sat)` on context `Γ` alone before checking `Γ ∧ ¬φ`; if `Γ` is `unsat`, fail closed as **`MODEL-ILLFORMED`**.
3. **Known Reference-Tool Defect Guards (`models/*.md`):**
   - **Tamarin `#917`:** Translator statically forbids `last()` inside `restriction` blocks and never relies solely on Tamarin's built-in wellformedness check; invokes `--quit-on-warning --derivcheck-timeout=60` (never `0`).
   - **ProVerif:** Never emits user-trusted `axiom` without surfacing `ADMITTED`; maps `cannot be proved.` strictly to `UNKNOWN(NO-PROOF)` (never `BURNT`).
   - **Lean 4:** Always invokes `-DwarningAsError=true`, checks `#print axioms` with strict exact-name matching, and runs O8 elaborated-statement comparison.
4. **O12 Consistency, Invariance & Symmetry Checks:**
   - Duality oracle: `all-traces φ` and `exists-trace ¬φ` must disagree whenever both terminate.
   - Configuration invariance: Tamarin `--heuristic=S/s/O/C` flags must never flip a definite verdict.
   - Equivalence symmetry: swapping `diff(L, R)` ↔ `diff(R, L)` (Tamarin `--diff`) and `choice[L, R]` ↔ `choice[R, L]` (ProVerif) must produce identical definite verdicts.

---

## 4. Native Engine Promotion Criteria (§5.4 — User Approval Needed for `N`)

A native engine (`native-symbolic-msr`, `native-trace-equiv`, `native-ac4-ff`) stays `EXPERIMENTAL` / `SHADOW` and may only be promoted for a specific fragment when **ALL FOUR** hold:
1. **Zero definite-wrong answers** against reference engines across 100% of the labelled corpus and upstream regression subsets;
2. **Clean internal red-team round** finding zero soundness/translation breaks;
3. **O6 mutation kill rate ≥ 95%** on all security-relevant decision paths in that engine;
4. **Shadow agreement maintained across `N` consecutive releases** *(proposed default for user approval: **`N = 3`** consecutive releases with `0` definite disagreements)*. Any single definite-wrong answer demotes the engine immediately back to `EXPERIMENTAL`.
