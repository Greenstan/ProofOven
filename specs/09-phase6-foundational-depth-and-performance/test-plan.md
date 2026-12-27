# Phase 6 — Verification, Robustness & Performance Test Plan

> **Scope:** Comprehensive correctness, soundness, robustness, and performance verification strategy for all six pillars of **Phase 6** ([`plan.md`](plan.md)):
> - **Pillar 6.1:** Zero-TCB `CryptoExpr` Replay, Semantic Game Lowering, Presampling Tapes & `ITree`
> - **Pillar 6.2:** Unbounded Observational/Trace Equivalence & CCSA Shared Protocol IR
> - **Pillar 6.3:** Assembly-Level Constant-Time Audit, Certified Codegen & Zero-Seam Parity
> - **Pillar 6.4:** Relational `egglog` (150+ Rules), Linear-First `AC4` ZK & CLAASP-Parity Symmetric Trails
> - **Pillar 6.5:** Expanded Proof Paradigms (`H-Coefficient`, `Indifferentiability`, `AGM`/`GGM`)
> - **Pillar 6.6:** L0 → L1 Property-Directed Primitive Resolution, Safe Auto-Wiring & Impossibility Diagnostics

---

## 1. Cross-Cutting Non-Negotiable Invariants (Every Pillar)

Every Phase 6 PR and release must pass four global gates before pillar-specific suites count:

1. **Memory & Thread Safety:** `#![forbid(unsafe_code)]` across all core Rust crates, `RUSTFLAGS="-D warnings"`, zero cyclic `Rc<RefCell<_>>` graphs, explicit `max_nodes` / `max_mem_mb` / `timeout_ms` budgets on every solver/rewriter, and ASAN/LSAN leak checks on 10k-iteration stress loops.
2. **Kernel Soundness:** `0` `sorry`, `0` custom axioms (`oven audit-axioms` clean: only `propext`, `Classical.choice`, `Quot.sound`), and 1-to-1 bijection lock between Rust rewrite rules and Lean 4 soundness lemmas.
3. **WASM & Browser Parity:** `proofoven-wasm` compiles cleanly for `wasm32-unknown-unknown` and emits byte-identical JSON output against native CLI across all pure-Rust engines (resolver, symbolic trace-equiv, `egglog`, ZK/symmetric checkers).
4. **Zero-Regression Floor:** Existing 483+ workspace tests, 24/24 Exotic Completeness Matrix (`tests/phase05/`), 50/50 Correctness & Perturbation Suite (`benchmarks/v2/correctness_suite/`), and all soundness mutants remain 100% green.

---

## 2. Pillar-by-Pillar Test Matrix

### 2.1 Pillar 6.1 — Zero-TCB `CryptoExpr` Replay, Semantic Game Lowering, Presampling & `ITree`
*(Directory: `tests/phase06/p61_kernel_lowering/` + `lean/ProofOven/Kernel/`)*

| Dimension | Concrete Tests & Fixtures | Pass Criteria |
| :--- | :--- | :--- |
| **Correctness (Positive)** | End-to-end `.oven` game-AST lowering (zero manual S-expr rewrite strings) for 5 canonical protocols: `OTP`, `ElGamal/DDH`, `Encrypt-then-MAC IND-CCA`, `Schnorr/FS`, and `Multi-Round PSI-CA`. Presampling-tape lazy-vs-eager RO equivalence theorem; `SampleNTT` rejection-sampling almost-sure termination lemma in Lean; upstream bridge smoke checks (`VCVio`, `ArkLib`, `CompPoly`). | All 5 lower to `StatePkg`/`PRHL` and pass live `lake env lean` with `0` `sorry`, `0` custom axioms. |
| **Soundness (Negative / Tamper)** | **20-operator Soundness Mutant Suite** (`oven mutate --suite soundness`): forge a fake rewrite step in `proofoven-rewrite` (commute non-commuting ops, drop a side condition, swap variable capture, alter `beforeExp`/`afterExp` AST mismatch), tamper with `BadEventEvidence.identicalOutside` on games differing outside the bad event, drop a `ReductionEvidence` term, tamper with presampling independence, inject a non-terminating rejection loop. | **20 / 20 KILLED** by Lean `HopProof.lean` `CryptoExpr` replay (proving a buggy Rust rewriter cannot forge an L3 cert). |
| **Robustness** | Property-based fuzzing (`proptest`) generating random nested `CryptoExpr` ASTs (depth 1..30) and alpha-renamed / reordered / dead-code-padded adjacent `game` ASTs; verify canonicalizer idempotence and panic-freedom on malformed ASTs. | `0` panics over 10k fuzzed ASTs; `canon(canon(G)) == canon(G)`. |
| **Performance** | Warm `lake env lean` verification time & peak RSS on all 5 lowered protocols vs. EasyCrypt / ProofFrog baselines. | Warm Lean check `< 2.0 s` per protocol; `CryptoExpr` replay overhead `< 150 ms`; peak RSS `< 512 MiB`. |

---

### 2.2 Pillar 6.2 — Unbounded Observational/Trace Equivalence & CCSA Shared IR
*(Directory: `tests/phase06/p62_trace_equiv/`)*

| Dimension | Concrete Tests & Fixtures | Pass Criteria |
| :--- | :--- | :--- |
| **Correctness (Positive & Negative Pairs)** | Paired **secure vs. broken** unlinkability/privacy protocols: RFID/Private Auth (fixed vs. linkable tag), Helios/Mixnet vote privacy (shuffled vs. ordered), PSI-CA privacy (size-only vs. leaked element), Needham–Schroeder–Lowe, TLS 1.3 handshake secrecy, Signal Double Ratchet PCS, strong secrecy of ephemeral keys. Plus CCSA test verifying one `.oven` protocol lowers identically to both symbolic trace-equiv and computational game-hopping IR. | 100% of secure specs verified equivalent; 100% of broken privacy/linkability mutants emit concrete distinguishing traces re-executed in `proofoven-eval`. |
| **Differential Accuracy** | Head-to-head CI differential corpus against pinned Tamarin `diff`-mode (`.spthy`), ProVerif (`diff[a,b]` `.pv`), and DeepSec benchmark specs (dev/CI oracle only). | 100% verdict agreement (equivalent vs. distinguishing trace found). |
| **Robustness** | Cyclic equational unification stress (nested DH + XOR + pairings), deep 10+-step 4+-role protocols, POR soundness check (POR-on vs. POR-off on bounded sessions never misses an attack), and tight `max_nodes` / `max_mem_mb` / `timeout_ms` budget ceilings. | `0` missed attacks with POR enabled; graceful `Inconclusive` under tight budgets; `0` panics/OOMs/leaks. |
| **Performance** | `rayon` multi-core scaling sweep (`1`, `2`, `4`, `8` threads) on privacy corpus vs. Tamarin `diff`-mode and DeepSec. | **5×–30× faster** than Haskell+Maude / OCaml baselines on median wall time with lower RSS. |

---

### 2.3 Pillar 6.3 — Assembly-Level Constant-Time Audit, Certified Codegen & Zero-Seam Parity
*(Directory: `tests/phase06/p63_ct_codegen/` + `scripts/check_binary_ct.sh`)*

| Dimension | Concrete Tests & Fixtures | Pass Criteria |
| :--- | :--- | :--- |
| **Correctness (CT & Translation Validation)** | `#[inline(never)]` assembly audit entrypoints covering all secret-handling ops in `P256`, `Ristretto255`, `BLS12_381`, `MLKEM` (KeyGen/Encaps/Decaps), `AES128`/`AES_GCM`, `ChaCha20_Poly1305`, `RSA_OAEP`/`RSA_PSS`, `SPECK`, and `Ascon`. Certified codegen (`oven cook --to rust --certify`) translation-validation certs checked in Lean 4 (plus optional `@pack/verify-rust` Aeneas fixture). | **`0`** secret `div`/`idiv`, **`0`** secret-dependent branches (`jcc`/`cbz`/`cbnz`), **`0`** secret-indexed table loads in release disassembly; Lean translation-validation certs pass with `0` `sorry`. |
| **Statistical CT (`dudect`)** | Welch's *t*-test (`dudect_ct_tests.rs`) across core EC, PQC, symmetric, and RSA unpadding kernels + mandatory **negative leaky control** (deliberately secret-branching baseline). | All real primitives `|t| < 4.5`; leaky control MUST fail (`|t| > 20`). |
| **Robustness (Zero-Seam Parity)** | Differential fuzzing (`proptest`, 50k inputs including `0`, `1`, `p-1`, `p`, point at infinity, malformed/non-canonical encodings, truncated ciphertexts, invalid padding, high-bit scalars) across all 5 backends: **`AST == Bytecode VM == cook --to rust == pulp SIMD == wgpu GPU`**. | `0` bit-level discrepancies across all 5 backends; all malformed encodings rejected identically. |
| **Performance** | Compare `cook --to rust --certify` binaries against uncertified `cook --to rust` and hand-written Rust/C across Benchmarks v2 (`B1`–`B10`). | `<= 1.02×` runtime vs. uncertified AOT; `./scripts/check_binary_ct.sh` completes in `< 30 s`. |

---

### 2.4 Pillar 6.4 — Relational `egglog` (150+ Rules), Linear-First `AC4` ZK & CLAASP-Parity Symmetric Trails
*(Directory: `tests/phase06/p64_egglog_zk_sym/`)*

| Dimension | Concrete Tests & Fixtures | Pass Criteria |
| :--- | :--- | :--- |
| **Correctness (`egglog` 150+)** | 1-to-1 Lean bijection lock (`150+/150+` rules in `RewriteSoundness.lean`, `0` `sorry`); stateful frame rules (`fresh(r)`, `disjoint(dom(T1), dom(T2))`, `indep(x, y)`); MBA simplification verified by `proofoven-solver::qf_bv` bitvector equivalence. Negative tests: non-fresh/reused keys and overlapping domains MUST NOT trigger rules. | 100% bijection match; 100% negative side-condition guards rejected; `0` unsound MBA rewrites. |
| **Correctness (`AC4` ZK)** | `zkbugs` benchmark corpus + linear-dominant Circom/Halo2-scale circuits (100 → 5,000 constraints): safe uniquely-determined, under-constrained (missing range check, quadratic multi-root, unconstrained witness), and over-constrained (unsatisfiable). | **≥ 95% solved rate**; 100% of under-constrained reports emit re-executed dual witnesses `(w1 != w2)`; 100% of over-constrained emit UNSAT certs; `0` false positives on safe circuits. |
| **Correctness (Symmetric Trails)** | Differential KATs against published bounds for **impossible-differential** (AES-4r, Feistel), **boomerang/BCT MILP** (AES, SPECK, SPN), **rotational-XOR** (ARX/SPECK/ChaCha), and **division-property** (PRESENT, Ascon, AES-3r/4r). | Every found trail re-executes concretely in `proofoven-eval`; every lower bound emits a Lean-verified LRAT cert (`ProofOven.Kernel.Lrat`). |
| **Robustness** | `egglog` memory-ceiling stress (deep AC + distributive + MBA terms under strict `max_nodes`/`max_mem_mb`); degenerate sparse $\mathbb{F}_p$ systems (zero rows, rank-deficient, 256-bit primes); malformed/non-bijective S-box tables. | Strict bounded memory (`< 256 MiB`), `0` OOMs/panics, deterministic ordering. |
| **Performance** | `egglog` scaling curve (`33 → 65 → 120 → 150+` rules); `AC4` solve latency vs. pure Buchberger & Picus on 1k–5k constraint circuits; symmetric trails vs. Python/SageMath CLAASP. | `egglog` saturation `< 25 ms` at 150+ rules; `AC4` `< 1 s` median; symmetric trails **50×–200× faster** than CLAASP. |

---

### 2.5 Pillar 6.5 — Expanded Proof Paradigms (`H-Coefficient`, `Indifferentiability`, `AGM`/`GGM`)
*(Directory: `tests/phase06/p65_paradigms/`)*

| Dimension | Concrete Tests & Fixtures | Pass Criteria |
| :--- | :--- | :--- |
| **Correctness (Positive L3 Proofs)** | Canonical L3 theorems for each paradigm: (1) **`by h_coeff`:** 1r/2r Even–Mansour & `AES-GCM`/CBC-MAC mode bound (`HCoeff.lean`); (2) **`indiff`:** Sponge/Keccak capacity bound & Merkle–Damgård + chop (`Indiff.lean`); (3) **`in AGM(G)` / `in GGM(G)`:** KZG evaluation binding, Groth16 knowledge soundness, and BLS multi-signature tightness (`Agm.lean`). | All certify **`✓ BAKED`** with `0` `sorry`, `0` custom axioms; `refine` reproduces exact textbook bounds (`D*T / 2^n`, `q^2 / 2^(c+1)`). |
| **Soundness (Paired Broken Mutants)** | Paired broken mutants: (1) `h_coeff` omitting a bad transcript case or undercounting `1 - eps1`; (2) `indiff` on **plain un-chopped Merkle–Damgård** (length-extension vulnerable) or simulator peeking at distinguisher state; (3) `AGM` omitting a group element from the algebraic combination or using a non-invertible relation. | **100% of broken mutants rejected** (`🔥 BURNT` or `◔ UNDERBAKED`) with clear diagnostic & Lean rejection. |
| **Robustness** | Boundary checks: `q = 2^(c/2)` sponge birthday saturation (`⚠ BURNT (WEAK)`), `h_coeff` with `eps1 + eps2 >= 1`, `in AGM(G)` combined with `--quantum` (MUST still fail with `E_ADEQ_QUANTUM_BROKEN_ASSUMP`). | All boundary & cross-paradigm interactions handled soundly. |
| **Performance** | Warm Lean certification + prover check latency on all 3 paradigm fixtures. | Warm Lean check `< 2.0 s` per fixture; prover check `< 50 ms`. |

---

### 2.6 Pillar 6.6 — L0 → L1 Property-Directed Primitive Resolution & Safe Auto-Wiring
*(Directory: `tests/phase06/p66_resolve/`; see also `specs/08-verification-and-test-suite/plan.md` §6.1)*

| Dimension | Concrete Tests & Fixtures | Pass Criteria |
| :--- | :--- | :--- |
| **Correctness (Registry & Positive)** | Exhaustive `STDLIB_PRIMITIVES` anti-drift (`runtime_backed == true` ↔ `stdlib/mod.rs`), `PQ_SAFE` consistency (`quantum_bits_num >= 128`, 0 Q-broken assumptions), per-`kind` interface conformance (consistent method names & arg order across `AEAD`/`KEM`/`Hash`/`PKE`/`Signature`/`TDP`/`SS`), monotonic implication lattice (`IND_CCA2 ==> IND_CPA`, rejecting reverse edges), **25+ positive domain scenarios**, and **curated combinators** (`Encrypt-then-MAC`, `HybridKEM`, `FiatShamir`, never `MAC-then-Encrypt`). | 100% metadata/runtime sync; 100% positive scenarios return exact expected candidate sets and deterministic rankings. |
| **Completeness & Honesty (15+ Negative Cases)** | **Theoretical impossibilities** (`DETERMINISTIC + IND_CPA`, `PUBLIC_KEY + UNCONDITIONAL_IT`, `PERFECT_SECRECY + SHORT_KEY`, `TWO_TIME_PAD_SAFE + STREAM_OTP`, `PUBLIC_VERIFIABLE_SIG + UNCONDITIONAL_IT`) → `E_RESOLVE_IMPOSSIBLE_SPEC` (0 candidates). **Catalog gaps** (`ADDITIVE_HOMOMORPHIC + PQ_SAFE`, `AEAD + quantum 256 b`, `properties: [AEAD] + forbid: [AEAD]`) → `E_RESOLVE_NO_MATCH` + exact MUS + labeled rejected near-misses. **Legacy-only** (`BLOCK_64BIT` without `--allow-legacy`) → `E_RESOLVE_LEGACY_ONLY`. | `0` false-positive matches; 100% accurate 3-way classification & minimal conflict core. |
| **Behavioral `law` & End-to-End Soundness** | Positive `law` checks (`roundtrip`, `hom_add`) pass; failing `law` (e.g., multiplicative homomorphism tested against `Paillier`) rejected with concrete counterexample `(a, b)`. Every positive match bound via `--using Stub=Candidate` passes `oven check` + `oven bake` (`--quantum` when `QPT`) with `0` Gate 3/4/legacy violations. `oven bake --level L3 --strict --auto-resolve` MUST fail with **`E_L3_UNPINNED_AUTO_RESOLVE`**, while `--write` + `bake --level L3 --strict` passes. | 100% Gate consistency; 100% L3 pinning enforcement. |
| **Robustness & Performance** | Monotonicity property test (`proptest`: adding any constraint never expands the candidate set); byte-identical `native == proofoven-wasm` JSON parity; 100-stub stress benchmark. | `< 1 ms` per stub resolution; `0` monotonicity violations over 5k random constraint queries. |

---

## 3. Three-Tier CI Execution & Benchmark Schedule

- **Tier 1 — PR Gate (`< 8 min`):** Unit/integration suites for 6.1–6.6, 20/20 soundness mutants, `150+/150+` Lean bijection + `oven audit-axioms`, full 7-family `p66` suite, fast slice of `p62`/`p64`/`p65`, `wasm32` build + parity, `./scripts/check_binary_ct.sh` (disassembly + fast `dudect`).
- **Tier 2 — Nightly Stress & Fuzz (`< 45 min`):** 50k-input zero-seam 5-backend differential fuzzing (6.3), `proptest` AST/POR/monotonicity suites (6.1/6.2/6.6), full `zkbugs` + 5k-constraint `AC4` suite (6.4), `egglog` memory-ceiling & ASAN/LSAN leak loops, full symmetric trail LRAT battery (6.4).
- **Tier 3 — Weekly Cross-Tool Benchmarks (`benchmarks/v2/` + Phase 6 extension):** Reproducible head-to-head sweeps vs. EasyCrypt, ProofFrog, Tamarin `diff`-mode, DeepSec, Picus/AC4, CLAASP, native Rust, and Python — enforcing `<= 10%` wall-clock and `<= 15%` RSS regression limits.
