# Phase 8 — Self-Hosted Certified `.oven` Standard Library (V4.5+, Experimental Branch)

> **Core Principle (2-Layer Hybrid Architecture):** Keep low-level cryptographic arithmetic and constant-time hardware/SIMD kernels in `#![forbid(unsafe_code)]` Rust (**Layer 0**: `P256`, `Ristretto255`, `ark-bls12-381`, `MLKEM` NTT/SampleNTT, `AES128` block, `ChaCha20` core, `SHA256`/`SHA3_256`/`BLAKE3`/`Poseidon2`/`Ascon` permutation, `SPECK` rounds, `pulp` SIMD, `wgpu` GPU). Migrate **higher-level composite schemes, modes, padding layers, and interactive protocols** into **embedded, self-hosted `.oven` standard-library modules (`stdlib/*.oven`, Layer 1)** so ProofOven formally certifies, attacks, traces, typesets, and auto-indexes **its own standard library** with verified 1-to-1 parity against the prior Rust baselines.

---

## 1. Strict Layer-0 (Rust) vs. Layer-1 (`.oven`) Boundary

| Layer | Language | Components | Invariant |
| :--- | :--- | :--- | :--- |
| **Layer 0 — Audited Rust Kernels** | `#![forbid(unsafe_code)]` Rust (`proofoven-eval/src/stdlib/`) | `P256`, `Ristretto255`, `BLS12_381` pairings, `MLKEM` NTT/SampleNTT, `AES128` block, `ChaCha20` block, `SHA256`/`SHA3_256`/`BLAKE3`/`Poseidon2`/`Ascon` perm, `SPECK`, `mod_pow`/`egcd`/`crt`, `pulp` SIMD, `wgpu` GPU | Zero-alloc fixed-limb performance, `0` `div`/`idiv`, `0` secret branches/LUTs, `dudect` `\|t\| < 4.5` |
| **Layer 1 — Self-Hosted `.oven` Stdlib** | Pure `.oven` (`compiler/crates/proofoven-eval/stdlib/*.oven`, embedded via `include_str!` + lazy `OnceLock` VM bytecode) | **Wave 8.2a (Symmetric Modes & MACs):** `HMAC_SHA256`, `AES_CTR`, `AES_OFB`, `AES_CFB`, `AES_CMAC`<br>**Wave 8.2b (Public-Key & Secret Sharing):** `ElGamal`, `Shamir`, `Rabin`, `GoldwasserMicali`, `Paillier`, `RSA_OAEP`, `RSA_PSS`<br>**Wave 8.2c (Frontier & Protocols):** `FROST`, `AdaptorSig`, `VDF`, `TLP`, `TraitorTracing`, `BroadcastEnc`, `PathORAM`, plus self-hosted protocol templates `std.proto.{PSI, PSI_CA, PSI_SUM, OT, NSL, TLS13}` | **1-to-1 bit-exact parity** with prior Rust baselines (both outputs AND errors!), L3-certified under BOTH `proofoven-certcheck` & Lean 4, `wasm32`-clean, `<= 1.15×` composite overhead |

---

## 2. Embedded Self-Hosted Loader Architecture (`proofoven-eval/src/stdlib/self_hosted.rs`)

1. **Zero Filesystem Dependency (`include_str!`):** Every `stdlib/*.oven` source is compiled directly into `proofoven-eval` so `oven` binaries and `wasm32` `/playground` work identically offline and in browsers.
2. **Lazy Per-Module `OnceLock` Compilation:** Each `.oven` stdlib module is parsed and compiled to bytecode **only on first use** (`OnceLock<CompiledStdModule>`), keeping cold CLI startup time unchanged (`~5 ms`).
3. **Dual-Path Verification Toggle (`SelfHostedMode`):**
   - `SelfHosted` (default on `experimental` for migrated Layer-1 modules)
   - `RustReference` (keeps the exact original Layer-0 Rust implementation callable under `#[cfg(test)]` / `--stdlib-backend rust-ref` so the parity harness can execute **both** on identical inputs and seeds and assert bit-for-bit equality!).
4. **Resolver Auto-Indexing (Pillar 6.6 Stage 2):** Every L3-certified `stdlib/*.oven` module exposes its verified `theorem` & `refine` metadata to `proofoven-ir::resolve`.

---

## 3. Exhaustive 6-Axis Per-Module 1-to-1 Parity & Self-Verification Test Matrix

Every single migrated `.oven` stdlib module MUST pass ALL 6 verification axes in `compiler/crates/proofoven-eval/tests/phase8_self_hosted_parity_tests.rs` before `experimental` can be considered ready for review:

1. **Axis 1 — Official KAT Parity (Bit-for-Bit Identical):**
   - `HMAC_SHA256` (RFC 4231 Test Cases 1–7), `AES_CTR` / `AES_OFB` / `AES_CFB` (NIST SP 800-38A), `AES_CMAC` (RFC 4493), `RSA_OAEP` / `RSA_PSS` (RFC 8017 / Wycheproof edge cases), `ElGamal`, `Shamir` (t, n), `Rabin`, `GoldwasserMicali`, `Paillier`, `FROST` (RFC 9591), `AdaptorSig`, `VDF`, `TLP`, `TraitorTracing`, `BroadcastEnc`, `PathORAM`.
2. **Axis 2 — Randomized & Edge-Case Differential Fuzzing (1,000+ Cases per Migrated Module):**
   - Execute **Layer-1 `.oven` (VM)** vs. **Layer-1 `.oven` (AST)** vs. **Prior Rust Reference** on identical keys, nonces, plaintexts, seeds, and parameters covering:
     - Empty (`0`-byte), `1`-byte, block-boundary (`15`/`16`/`17`/`32`/`63`/`64`/`65` bytes), multi-block (`1024` bytes), long keys (`> 64` bytes for HMAC),
     - Scalar/numeric boundaries (`0`, `1`, `2`, `p-1`, `q-1`, negative/large values),
     - Threshold boundaries (`t = 1`, `t = n`, `t - 1` shares, duplicate share indices, out-of-order subsets),
     - **Adversarial & Error-Handling Parity:** wrong key, tampered ciphertext/tag/signature, invalid padding, truncated IV/nonce, mismatched lengths — asserting **both return `Err` / `false` identically** (zero silent acceptances!).
3. **Axis 3 — 3-Way Backend & WASM Parity:**
   - Assert bit-exact agreement across `AST == Bytecode VM == Rust Reference == proofoven-wasm (wasm32-unknown-unknown)`.
4. **Axis 4 — Self-Certification Under BOTH Verifiers (`proofoven-certcheck` + Lean 4):**
   - Every `stdlib/*.oven` module includes its own inline L3 security `theorem` + `refine` block and passes `oven bake --level L3 --certify-both` (`0` `sorry`, `0` custom axioms, `0` open admits, 100% agreement between `proofoven-certcheck` and Lean 4).
5. **Axis 5 — Paired Broken Stdlib Mutants (100% Kill Rate):**
   - Every self-hosted module has a paired broken mutant (e.g., HMAC inner/outer pad swap, AES-CTR zero/reused nonce, unpadded Textbook RSA, Shamir `t-1` leak, FROST missing binding factor) verified to be caught by `oven bake` / `oven attack` / `oven test`.
6. **Axis 6 — Performance Regression Benchmark (`experimental` vs. `main`):**
   - Run Benchmarks v2 (`B3`–`B9` + dedicated Phase 7/8 micro-benchmarks) comparing `experimental` against `main`:
     - Layer-1 `.oven` composite calls stay within **`<= 1.15×`** of prior Rust wrappers (or clearly document any hot-path wrapper kept in Layer 0 if a workload shows `> 1.15×` regression!).
     - `proofoven-certcheck` runs **`< 1 ms`** median (**> 1,000× faster** than warm Lean 4).
     - `./scripts/check_binary_ct.sh` stays **4/4 PASS** (zero CT regressions in Layer 0 kernels).
