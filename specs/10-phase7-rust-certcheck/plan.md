# Phase 7 — Independent Pure-Rust Certificate Verifier (`proofoven-certcheck`, Experimental Branch)

> **Objective:** Build an independent, tiny, zero-TCB-bloat pure-Rust certificate checker crate (`compiler/crates/proofoven-certcheck/`) that mirrors Lean 4's `ProofOven.Kernel` (`HopProof.lean`, `CryptoExpr.lean`, `HCoeff.lean`, `Indiff.lean`, `Agm.lean`, `Lrat.lean`) **1-to-1** with **zero shared code** from `proofoven-prover` or `proofoven-rewrite`, delivering **sub-millisecond (`< 1 ms`)** deterministic L3 verification natively and inside `wasm32` `/playground` — while keeping live Lean 4 (`--certify-lean` / `--certify-both`) as the independent mathematical oracle.

---

## 1. Non-Negotiable Architecture & Independence Rules

1. **Zero Shared Proof-Search Code:** `proofoven-certcheck/Cargo.toml` MUST NOT depend on `proofoven-prover`, `proofoven-rewrite`, `proofoven-eval`, `proofoven-cryptanalysis`, or `proofoven-solver`. Its ONLY dependencies are `serde`, `serde_json`, `num-bigint`, `num-integer`, `num-traits`, and `blake3`.
2. **Strict Safety & Portability:** `#![forbid(unsafe_code)]`, `RUSTFLAGS="-D warnings"`, `wasm32-unknown-unknown`-clean, deterministic resource limits (`max_hops`, `max_expr_depth`, `max_expr_nodes`, `max_rat_bits`, `max_lrat_clauses`) preventing OOM or exponential-blowup DoS on untrusted certificates.
3. **Exact Semantic Mirror of Lean 4 `ProofOven.Kernel`:**
   - **Exact Rational Arithmetic (`rat.rs`):** Arbitrary-precision `NonNegRat` (`num: BigUint`, `den: BigUint`, invariant `den > 0`, reduced via `gcd`) and `RatBound` (`const_part: NonNegRat`, `terms: BTreeMap<String, NonNegRat>`). Rejects zero/negative denominators, NaN/Inf, or oversized exponents (`max_rat_bits`). Checks exact point-wise dominance `summed <= claimed` (`summed.const_part <= claimed.const_part` AND for every symbolic key `k`, `summed.coeff(k) <= claimed.coeff(k)`).
   - **Deep-Embedded `CryptoExpr` 152-Rule Replayer (`crypto_expr.rs`):** Independent Rust mirror of `lean/ProofOven/Kernel/CryptoExpr.lean`: `CryptoExpr` AST (`Var`, `Const`, `UnOp`, `BinOp`, `LetBind`, `Sample`, `App`), capture-avoiding `subst_expr`, verified `match_pat`, subexpression path navigation `apply_rule_at`, exact 152-rule canonical table (locked 1-to-1 against `CryptoExpr.lean` and `RewriteSoundness.lean`), and `replay_crypto_expr_steps`. Rejects legacy raw-string `RewriteEquiv` at L3!
   - **All Structured `HopEvidence` Variants (`hop.rs`):**
     1. `CryptoExprEquiv { steps }` — full AST replay verified against 152-rule table, `loss == 0`.
     2. `BadEvent { bad_flag, identical_outside, pr_bad_bound }` — requires non-empty `bad_flag`, `identical_outside == true`, and `pr_bad_bound <= hop_loss`.
     3. `Statistical { method, detail, distance_max }` — requires valid `StatMethod`, non-empty `detail`, and `distance_max <= hop_loss`.
     4. `Reduction { assumption_name, adversary_name, advantage_factor, reduction_loss_term }` — requires `assumption_name` in declared `assumptions`, non-empty `adversary_name`, `advantage_factor > 0`, and `reduction_loss_term <= hop_loss`.
     5. `QromO2h { variant, query_count, detail, extract_bound }` — requires `query_count > 0`, non-empty `detail`, and `extract_bound <= hop_loss`.
     6. `HCoeff { bad_flag, bad_prob_bound, ratio_deficit_bound }` — requires non-empty `bad_flag`, `bad_prob_bound + ratio_deficit_bound <= hop_loss`, and warns/rejects vacuous `>= 1` bounds.
     7. `Indiff { construction, ideal_primitive, simulator, sim_isolated, dist_bound }` — requires non-empty `construction`/`ideal_primitive`/`simulator`, `sim_isolated == true`, rejects un-chopped plain `MerkleDamgard`, and `dist_bound <= hop_loss`.
     8. `Agm { group_name, assumption_name, poly_degree, field_bits, extract_bound, quantum_threat }` — requires non-empty `group_name`/`assumption_name`, `poly_degree > 0`, `field_bits >= 128`, rejects `quantum_threat == true` without hybrid PQ assumption, and `extract_bound <= hop_loss`.
     9. `LeanWitness { theorem_name, axioms }` — requires non-empty `theorem_name` and zero forbidden axioms (only `propext`, `Classical.choice`, `Quot.sound`).
     10. `Admit { reason }` — **UNCONDITIONALLY REJECTED at L3** (`RejectReason::AdmitForbiddenAtL3`).
   - **Chain Continuity, Digest & LRAT Checks (`cert.rs`, `lrat.rs`):**
     - Verifies contiguous hop chain `h[0].from == claim_start`, `h[i].to == h[i+1].from`, `h[last].to == claim_end`.
     - Verifies non-empty `64`-hex-char `typed_ir_blake3` digest and `proof_pure_digest` consistency.
     - Independent **LRAT UNSAT proof verifier** (`lrat.rs`, mirroring `lean/ProofOven/Kernel/Lrat.lean`): verifies unit-propagation RUP clauses and empty-clause derivation against the original CNF formula, rejecting invalid hint IDs, non-unit steps, or missing empty clause.

---

## 2. CLI & WASM Integration

- **Certificate IR Export (`proofoven-lean-bridge`):** Emit canonical `ProofCertificateV1` JSON (consumed identically by `proofoven-certcheck` and converted to Lean 4 `.lean` by `proofoven-lean-bridge`).
- **CLI Flags on `oven bake` (`proofoven-cli`):**
  - `--certify-rust` — run `proofoven-certcheck` (sub-millisecond, zero Lean install needed).
  - `--certify-lean` — run live `lake env lean` (independent theorem-prover kernel).
  - `--certify-both` — run BOTH and assert **exact verdict agreement** (any divergence is a hard P0 error `E_CERTCHECK_LEAN_DIVERGENCE`!).
  - New subcommand `oven verify-cert <cert.json> [--lean-root <dir>] [--both]` to verify standalone `ProofCertificateV1` JSON files directly.
- **Browser `/playground` (`proofoven-wasm`):** Expose `verify_cert(cert_json: &str) -> String` so the web playground runs real L3 certificate checking instantaneously in WebAssembly!

---

## 3. Extensive Verification & Robustness Test Plan (Mandatory Merge Gate)

1. **1-to-1 Differential Oracle vs. Live Lean 4 (`tests/phase7_lean_differential_tests.rs`):**
   - Run **both** `proofoven-certcheck` and live `lake env lean` on:
     - All canonical valid L3 protocols (`OTP`, `ElGamal/DDH`, `EtM IND-CCA`, `Schnorr/FS`, `PSI-CA`, `ML-KEM-768 QROM`, `Even-Mansour H-Coeff`, `Sponge Indiff`, `KZG AGM`, `FROST`, `PathORAM`, `BB84 QKD`),
     - Every valid case in `benchmarks/v2/correctness_suite/` and `tests/phase05/` & `tests/phase06/`,
     - **35+ deliberately tampered / adversarial certificates** (every single one must be rejected by BOTH Lean 4 and `proofoven-certcheck`!).
   - **Hard Invariant:** `0` discrepancies (`rust_accept == lean_accept` on **100%** of valid + tampered certificates).
2. **35-Vector Adversarial Tamper Suite (`proofoven-certcheck/tests/adversarial_tamper_tests.rs`):**
   - Forged `CryptoExpr` rule step, wrong `ExprPath`, non-existent rule ID, variable-capture substitution trick, legacy raw-string `RewriteEquiv` at L3, swapped hop endpoints (`H1 -> H3` skipping `H2`), empty hop chain when `start != end`, 1-ulp rational bound dominance violation (`1/1000001` over budget), zero denominator, negative coefficient, missing declared assumption in `Reduction`, zero `advantage_factor`, `identicalOutside: false`, missing `bad_flag`, `QromO2h` `query_count == 0`, vacuous `HCoeff >= 1`, un-chopped `MerkleDamgard` in `Indiff`, `sim_isolated: false`, `AGM` under `quantum_threat: true`, `AGM` `poly_degree == 0`, hidden `Admit` in multi-case branch, forbidden Lean axiom (`sorryAx`, `custom_ax`), bad/short `typed_ir_blake3`, malformed JSON / DoS depth > `max_expr_depth` / DoS `max_rat_bits`, forged LRAT hint ID, non-RUP LRAT clause, LRAT missing empty clause, LRAT empty-clause forgery on SAT CNF.
3. **10,000-Case Randomized Fuzzing & Property Tests (`proofoven-certcheck/tests/fuzz_and_property_tests.rs`):**
   - 5,000 random `NonNegRat`/`RatBound` identities (commutativity, associativity, transitivity of `<=`, exact reduction, zero overflow/panic across 512-bit numerators/denominators).
   - 5,000 random deep `CryptoExpr` ASTs + rule applications confirming `apply_rule_at` determinism, valid replay acceptance, and single-node mutation rejection.
   - 152-rule bijection lock asserting `proofoven-certcheck::canonical_rule_ids()` == `proofoven-rewrite::rule_manifest()` == `CryptoExpr.lean`.
4. **Performance & WASM Parity Benchmark:**
   - Measure median/p95 latency of `proofoven-certcheck` vs. warm `lake env lean` across all valid L3 certificates (target: **`< 1 ms`** median — **> 1,000× faster** than Lean 4) + byte-identical `native == proofoven-wasm` JSON verification output.
