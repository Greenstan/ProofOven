# ProofOven Formal Verifier Correctness & Assumption-Perturbation Report

- **Generated:** 2026-12-28 08:06:48 UTC
- **Binary:** `./compiler/target/release/oven` (live Lean 4.16.0 kernel + Z3 5.5.0)
- **Suite Scope:** 50 `.oven` specifications (82 CLI verification checks) + 12 Symbolic MSR protocol tests
- **Overall `.oven` Pass Rate:** **50/50** cases (**82/82** individual CLI checks)
- **Symbolic MSR Pass Rate:** **12/12** tests
- **Total Wall Time:** 9.20 s

## Executive Summary by Category

| Category | Cases Passed | CLI Sub-Checks Passed | Avg Case Wall Time (ms) | Status |
| :--- | :---: | :---: | :---: | :---: |
| A: Proven Strong | 14/14 | 29/29 | 36.1 | **PASS** |
| B: Broken & Rejected | 14/14 | 19/19 | 8.5 | **PASS** |
| C: Weak & Tightness Collapse | 4/4 | 4/4 | 7.0 | **PASS** |
| D: Exotic & Mutants | 6/6 | 10/10 | 16.3 | **PASS** |
| E: Assumption Perturbations | 12/12 | 20/20 | 671.8 | **PASS** |
| E+: Symbolic MSR Protocol Suite | 12/12 | 12/12 | 30.7 | **PASS** |

## A: Proven Strong

| ID | Protocol / Primitive | Expected | Actual Verdict(s) | Exit | Diagnostics / Attacks | Security / Lean | Time (ms) | Result |
| :--- | :--- | :--- | :--- | :---: | :--- | :--- | ---: | :---: |
| `A01` | OTP Perfect IT | test PASS + bake BAKED | test: `Pass` / bake: `Baked` | `0/0` | `E_INFOFLOW_SECRET_LEAK` | inf (PerfectIT) | 39.4 | **PASS** |
| `A02` | Shamir (3,5) Perfect IT | test PASS + bake BAKED | test: `Pass` / bake: `Baked` | `0/0` | `E_INFOFLOW_SECRET_LEAK` | inf (PerfectIT) | 41.3 | **PASS** |
| `A03` | Vigenere One-Time (m >= n) IT | test PASS + bake BAKED | test: `Pass` / bake: `Baked` | `0/0` | `E_INFOFLOW_SECRET_LEAK` | inf (PerfectIT) | 56.1 | **PASS** |
| `A04` | 4-Round Feistel Luby-Rackoff (PRF) | test PASS + bake BAKED | test: `Pass` / bake: `Baked` | `0/0` | — | 153.0 b | 31.5 | **PASS** |
| `A05` | PRF -> IND-CPA Encryption | test PASS + bake BAKED | test: `Pass` / bake: `Baked` | `0/0` | `E_INFOFLOW_SECRET_LEAK` | 128.0 b | 36.7 | **PASS** |
| `A06` | ElGamal under DDH (P-256) | test PASS + bake BAKED | test: `Pass` / bake: `Baked` | `0/0` | — | 128.0 b | 46.3 | **PASS** |
| `A07` | Schnorr + Strong Domain-Separated FS | test PASS + bake BAKED | test: `Pass` / bake: `Baked` | `0/0` | — | 192.0 b | 29.4 | **PASS** |
| `A08` | Reactive PSI-CA (DDH + KnowledgeSoundness) | test PASS + bake BAKED | test: `Pass` / bake: `Baked` | `0/0` | — | 176.0 b | 49.8 | **PASS** |
| `A09` | ML-KEM-768 FO QROM (MLWE, PQ-Safe) | test PASS + bake BAKED + bake --quantum BAKED | test: `Pass` / bake: `Baked` / bake --quantum: `Baked` | `0/0/0` | — | 164.0 b | 41.0 | **PASS** |
| `A10` | FROST 2-Round Threshold Schnorr | test PASS + bake BAKED | test: `Pass` / bake: `Baked` | `0/0` | — | 128.0 b | 27.9 | **PASS** |
| `A11` | PLBE Traitor Tracing + NNL01 BroadcastEnc | test PASS + bake BAKED | test: `Pass` / bake: `Baked` | `0/0` | — | 128.0 b | 47.5 | **PASS** |
| `A12` | Signal Double Ratchet (Mobile + on_heal) | test PASS + bake BAKED | test: `Pass` / bake: `Baked` | `0/0` | — | 128.0 b | 20.2 | **PASS** |
| `A13` | MLS TreeKEM Group (cohort + on_heal) | test PASS + bake BAKED | test: `Pass` / bake: `Baked` | `0/0` | — | 128.0 b | 19.4 | **PASS** |
| `A14` | CGKS 2-Server Information-Theoretic PIR | test PASS + bake BAKED | test: `Pass` / bake: `Baked` | `0/0` | `E_INFOFLOW_SECRET_LEAK` | inf (PerfectIT) | 18.4 | **PASS** |

## B: Broken & Rejected

| ID | Protocol / Primitive | Expected | Actual Verdict(s) | Exit | Diagnostics / Attacks | Security / Lean | Time (ms) | Result |
| :--- | :--- | :--- | :--- | :---: | :--- | :--- | ---: | :---: |
| `B01` | Caesar Cipher (BRK-19) | BURNT (BRK-19) | bake: `Burnt` | `5` | `BRK-19`, `E_CA_ATTACK_VERIFIED` | — | 6.8 | **PASS** |
| `B02` | Repeating-Key Vigenere (BRK-20) | BURNT (BRK-20) | bake: `Burnt` | `5` | `BRK-20`, `E_CA_ATTACK_VERIFIED` | — | 6.5 | **PASS** |
| `B03` | 2-Round Feistel CPA (BRK-21) | BURNT (BRK-21) | bake: `Burnt` | `5` | `BRK-21`, `E_CA_ATTACK_VERIFIED` | — | 6.2 | **PASS** |
| `B04` | AES-ECB Protocol (W_BROKEN_PRIMITIVE / BURNT) | check W_BROKEN_PRIMITIVE + bake BURNT (E_BROKEN_PRIMITIVE) | check: `Warnings` / bake: `Burnt` | `0/5` | `E_BROKEN_PRIMITIVE`, `LEG-AES-ECB`, `W_BROKEN_PRIMITIVE` | — | 12.6 | **PASS** |
| `B05` | MD5 Hash Protocol (W_BROKEN_PRIMITIVE / BURNT) | check W_BROKEN_PRIMITIVE + bake BURNT (E_BROKEN_PRIMITIVE) | check: `Warnings` / bake: `Burnt` | `0/5` | `E_BROKEN_PRIMITIVE`, `LEG-MD5`, `W_BROKEN_PRIMITIVE` | — | 12.8 | **PASS** |
| `B06` | SHA-1 Hash Protocol (W_BROKEN_PRIMITIVE / BURNT) | check W_BROKEN_PRIMITIVE + bake BURNT (E_BROKEN_PRIMITIVE) | check: `Warnings` / bake: `Burnt` | `0/5` | `E_BROKEN_PRIMITIVE`, `LEG-SHA1`, `W_BROKEN_PRIMITIVE` | — | 12.6 | **PASS** |
| `B07` | DES & RC4 Legacy Tunnel (W_BROKEN_PRIMITIVE / BURNT) | check W_BROKEN_PRIMITIVE + bake BURNT (E_BROKEN_PRIMITIVE) | check: `Warnings` / bake: `Burnt` | `0/5` | `E_BROKEN_PRIMITIVE`, `LEG-DES`, `LEG-RC4`, `W_BROKEN_PRIMITIVE` | — | 12.7 | **PASS** |
| `B08` | Textbook RSA Malleable (W_BROKEN_PRIMITIVE / BURNT) | check W_BROKEN_PRIMITIVE + bake BURNT (E_BROKEN_PRIMITIVE) | check: `Warnings` / bake: `Burnt` | `0/5` | `E_BROKEN_PRIMITIVE`, `LEG-TEXTBOOKRSA`, `W_BROKEN_PRIMITIVE` | — | 12.9 | **PASS** |
| `B09` | Frozen Heart Weak Fiat-Shamir Schnorr | BURNT (E_FS_WEAK_TRANSCRIPT) | bake: `Burnt` | `5` | `E_FS_WEAK_TRANSCRIPT`, `PROTO-FROZEN-HEART` | — | 6.2 | **PASS** |
| `B10` | ECDSA Nonce Reuse | BURNT (E_NONCE_REUSE) | bake: `Burnt` | `5` | `E_NONCE_REUSE`, `NONCE-REUSE`, `W_KEY_OR_AUTH_BROKEN` | — | 6.2 | **PASS** |
| `B11` | Under-Constrained ZK Circuit (`zk_tx`) | BURNT (E_ZK_UNCONSTRAINED_WITNESS) | attack --pillar zk: `Burnt` | `5` | `E_ZK_UNCONSTRAINED_WITNESS`, `E_ZK_UNDERDETERMINED_SYSTEM`, `W_ZK_MISSING_RANGE_CHECK`, `W_ZK_UNBOUND_PUBLIC` | — | 6.1 | **PASS** |
| `B12` | Concurrent ROS Interactive Schnorr | BURNT (E_PROTO_CONCURRENT_ROS) | attack --pillar ros: `Burnt` | `5` | `E_PROTO_CONCURRENT_ROS`, `concurrent_ros` | — | 6.2 | **PASS** |
| `B13` | PSI-CA 1-Round Stateful Collapse | UNDERBAKED (E_ADEQ_STATEFUL_COLLAPSE) | bake: `Underbaked` | `3` | `E_ADEQ_STATEFUL_COLLAPSE` | — | 5.8 | **PASS** |
| `B14` | PSI-CA Broken 1/4 Guessing Bound | BURNT (E_REDUCTION_FALSIFIED) | bake: `Burnt` | `5` | `E_REDUCTION_FALSIFIED`, `RED-PSI-QUARTER` | — | 6.0 | **PASS** |

## C: Weak & Tightness Collapse

| ID | Protocol / Primitive | Expected | Actual Verdict(s) | Exit | Diagnostics / Attacks | Security / Lean | Time (ms) | Result |
| :--- | :--- | :--- | :--- | :---: | :--- | :--- | ---: | :---: |
| `C01` | RSA-1024 Weak (< 128 b GNFS) | BurntWeak (E_COMPLEX_BELOW_TARGET) | bake: `BurntWeak` | `4` | `E_COMPLEX_BELOW_TARGET`, `W_PROVER_OPAQUE_REDUCTION`, `W_PROVER_UNBOUND_GAME` | 80.0 b | 7.0 | **PASS** |
| `C02` | NIST P-192 Weak (< 128 b Pollard-Rho) | BurntWeak (E_COMPLEX_BELOW_TARGET) | bake: `BurntWeak` | `4` | `E_COMPLEX_BELOW_TARGET`, `W_PROVER_OPAQUE_REDUCTION`, `W_PROVER_UNBOUND_GAME` | 96.0 b | 6.9 | **PASS** |
| `C03` | Schnorr Forking Tightness Collapse (q_H=2^40) | BurntWeak (E_COMPLEX_TIGHTNESS_COLLAPSE) | bake: `BurntWeak` | `4` | `E_COMPLEX_TIGHTNESS_COLLAPSE`, `W_PROVER_UNBOUND_GAME` | 56.0 b | 6.9 | **PASS** |
| `C04` | Multi-User Hybrid Loss (U=delta=2^30 on P-256) | BurntWeak (E_COMPLEX_TIGHTNESS_COLLAPSE) | bake: `BurntWeak` | `4` | `E_COMPLEX_TIGHTNESS_COLLAPSE`, `W_PROVER_OPAQUE_REDUCTION`, `W_PROVER_UNBOUND_GAME` | 98.0 b | 7.1 | **PASS** |

## D: Exotic & Mutants

| ID | Protocol / Primitive | Expected | Actual Verdict(s) | Exit | Diagnostics / Attacks | Security / Lean | Time (ms) | Result |
| :--- | :--- | :--- | :--- | :---: | :--- | :--- | ---: | :---: |
| `D01` | BB84 QKD Valid (Linear QReg) | test PASS + bake BAKED | test: `Pass` / bake: `Baked` | `0/0` | `E_INFOFLOW_SECRET_LEAK` | 128.0 b | 18.2 | **PASS** |
| `D02` | BB84 QReg Clone Mutant (No-Cloning Violation) | RAW (E_TYPE_LINEAR_USE_AFTER_MOVE) | bake: `Raw` | `1` | `E_TYPE_LINEAR_USE_AFTER_MOVE` | — | 6.5 | **PASS** |
| `D03` | Signal Mobile Valid (with on_heal) | test PASS + bake BAKED | test: `Pass` / bake: `Baked` | `0/0` | — | 128.0 b | 18.8 | **PASS** |
| `D04` | Signal Missing on_heal Mutant | UNDERBAKED (E_ADEQ_MOBILE_MISSING_ON_HEAL) | bake: `Underbaked` | `3` | `E_ADEQ_MOBILE_MISSING_ON_HEAL` | — | 6.6 | **PASS** |
| `D05` | Wesolowski (2019) VDF Valid | test PASS + bake BAKED | test: `Pass` / bake: `Baked` | `0/0` | `E_INFOFLOW_SECRET_LEAK` | 132.0 b | 23.6 | **PASS** |
| `D06` | Sahai-Waters (2014) iO -> PKE Valid | test PASS + bake BAKED | test: `Pass` / bake: `Baked` | `0/0` | — | 128.0 b | 23.9 | **PASS** |

## E: Assumption Perturbations

| ID | Protocol / Primitive | Expected | Actual Verdict(s) | Exit | Diagnostics / Attacks | Security / Lean | Time (ms) | Result |
| :--- | :--- | :--- | :--- | :---: | :--- | :--- | ---: | :---: |
| `E01` | ElGamal Drop DDH from `assuming` | FAIL (E_ADEQ_UNDECLARED_ASSUMPTION / E_PROVER_UNSAT_OBLIGATION) | bake: `Underbaked` | `3` | `E_ADEQ_UNDECLARED_ASSUMPTION` | — | 7.1 | **PASS** |
| `E02` | PSI-CA Weaken KnowledgeSoundness -> Soundness | UNDERBAKED (E_ADEQ_WEAK_PRIMITIVE) | bake: `Underbaked` | `3` | `E_ADEQ_WEAK_PRIMITIVE` | — | 17.9 | **PASS** |
| `E03` | Secure Channel Baseline (AES-GCM + SHA-256) | test PASS + bake BAKED | test: `Pass` / bake: `Baked` | `0/0` | `E_INFOFLOW_SECRET_LEAK` | 128.0 b | 36.5 | **PASS** |
| `E04` | Channel Swap: AES-GCM -> AES-ECB | check W_BROKEN_PRIMITIVE + bake BURNT (E_BROKEN_PRIMITIVE) | check: `Warnings` / bake: `Burnt` | `0/5` | `BRK-ECB`, `E_BROKEN_PRIMITIVE`, `E_CA_ATTACK_VERIFIED`, `LEG-AES-ECB` | — | 18.3 | **PASS** |
| `E05` | Channel Swap: SHA-256 -> MD5 | check W_BROKEN_PRIMITIVE + bake BURNT (E_BROKEN_PRIMITIVE) | check: `Warnings` / bake: `Burnt` | `0/5` | `E_BROKEN_PRIMITIVE`, `LEG-MD5`, `W_BROKEN_PRIMITIVE` | — | 24.9 | **PASS** |
| `E06` | ElGamal Classical vs Quantum (Shor Breaks DDH) | classical BAKED + --quantum BURNT (E_ADEQ_QUANTUM_BROKEN_ASSUMP, 0.0 b) | bake: `Baked` / bake --quantum: `Burnt` | `0/5` | `E_ADEQ_QUANTUM_BROKEN_ASSUMP`, `E_COMPLEX_BELOW_TARGET` | 0.0 b | 41.3 | **PASS** |
| `E07` | ML-KEM-768 Classical vs Quantum (MLWE Resists) | classical BAKED + --quantum BAKED (164.0 b) | bake: `Baked` / bake --quantum: `Baked` | `0/0` | — | 164.0 b | 28.7 | **PASS** |
| `E08` | OTP Classical vs Quantum (Perfect IT Resists) | classical BAKED + --quantum BAKED (inf b) | bake: `Baked` / bake --quantum: `Baked` | `0/0` | `E_INFOFLOW_SECRET_LEAK` | inf (PerfectIT) | 35.2 | **PASS** |
| `E09` | ElGamal with `by admit("gap")` + Strict Artifact | bake ParBaked + verify-artifact --strict FAIL | bake: `ParBaked` / bake --strict: `ParBaked` / verify-artifact --strict: `ParBaked` | `0/2/1` | `W_ADMIT_HOP`, `W_PROVER_OPAQUE_REDUCTION`, `W_PROVER_UNBOUND_GAME` | 128.0 b | 7779.9 | **PASS** |
| `E10` | ElGamal False `bound: 0` on DDH Hop | BURNT (E_REDUCTION_FALSIFIED / bound mismatch) | bake: `Burnt` | `5` | `E_REDUCTION_FALSIFIED`, `RED-FINITE-TVD` | — | 10.4 | **PASS** |
| `E11` | PSI-CA Missing Replay Guard | BURNT (E_PROTO_REPLAY_FOUND) | bake: `Burnt` | `5` | `E_PROTO_REPLAY_FOUND`, `PROTO-REPLAY` | — | 48.8 | **PASS** |
| `E12` | Abadi-Needham Principle 5: Enc without MAC | check emits W_AN_ENC_WITHOUT_MAC | check: `Warnings` | `0` | `W_AN_ENC_WITHOUT_MAC` | — | 12.8 | **PASS** |

## Controlled A/B Assumption-Perturbation & Regime Matrix

| Perturbation Axis | Baseline Case & Verdict | Perturbed / Alternate Case & Verdict | Enforcing Gate / Code |
| :--- | :--- | :--- | :--- |
| Drop `DDH(G)` from `assuming` | `A06` → `Baked` (128.0 b) | `E01` → `Underbaked` | `E_ADEQ_UNDECLARED_ASSUMPTION` |
| Weaken `KnowledgeSoundness` → `Soundness` | `A08` → `Baked` (176.0 b) | `E02` → `Underbaked` | `E_ADEQ_WEAK_PRIMITIVE` |
| Swap AEAD `AES_GCM` → `AES_ECB` | `E03` → `Baked` (128.0 b) | `E04` → `Burnt` | `W_BROKEN_PRIMITIVE, E_CA_ATTACK_VERIFIED, E_BROKEN_PRIMITIVE` |
| Swap Hash `SHA256` → `MD5` | `E03` → `Baked` (128.0 b) | `E05` → `Burnt` | `W_BROKEN_PRIMITIVE, E_BROKEN_PRIMITIVE` |
| Classical vs Quantum: ElGamal (`DDH`) | `E06` → `Baked` (128.0 b) | `E06` → `Burnt` (0.0 b) | `E_ADEQ_QUANTUM_BROKEN_ASSUMP, E_COMPLEX_BELOW_TARGET` (Shor breaks DDH) |
| Classical vs Quantum: ML-KEM-768 (`MLWE`) | `E07` → `Baked` (164.0 b) | `E07` → `Baked` (164.0 b) | Core-SVP 181 b / 164 b ≥ 128 b |
| Classical vs Quantum: OTP (Perfect IT) | `E08` → `Baked` (inf (PerfectIT)) | `E08` → `Baked` (inf (PerfectIT)) | Unconditional `PerfectIT` (∞ b) |
| Inject `by admit("gap")` + `--strict` | `A06` → `Baked` (128.0 b) | `E09` bake:`ParBaked`, strict:`exit=2`, artifact:`exit=1` | `ParBaked` gated by `--strict` & `verify-artifact` |
| Claim false `bound: 0` on DDH hop | `A06` → `Baked` (128.0 b) | `E10` → `Burnt` | `E_REDUCTION_FALSIFIED` |
| Remove stateful replay guard | `A08` → `Baked` (176.0 b) | `E11` → `Burnt` | `E_PROTO_REPLAY_FOUND` |
| Quantum No-Cloning (`copy(q_reg)`) | `D01` → `Baked` (128.0 b) | `D02` → `Raw` | `E_TYPE_LINEAR_USE_AFTER_MOVE` |
| Mobile threat without `on_heal` | `D03` → `Baked` (128.0 b) | `D04` → `Underbaked` | `E_ADEQ_MOBILE_MISSING_ON_HEAL` |
| Abadi-Needham Principle 5 (`AES_CTR` no MAC) | `E03` → `Baked` (128.0 b) | `E12` → `Warnings` | `W_AN_ENC_WITHOUT_MAC` |

## Live Symbolic MSR Protocol Verification (`symbolic_msr_tests`, 12 Cases)

Command: `cargo test --manifest-path compiler/Cargo.toml --release -p proofoven-cryptanalysis --test symbolic_msr_tests` (total wall time: 368.3 ms)

| # | Test Name | Status |
| :---: | :--- | :---: |
| 01 | `test_01_nspk_1978_catches_lowes_mitm_attack` | **PASS** |
| 02 | `test_02_nsl_1995_verified_secrecy_and_injective_agreement` | **PASS** |
| 03 | `test_03_symmetric_needham_schroeder_catches_denning_sacco_replay` | **PASS** |
| 04 | `test_04_unauthenticated_dh_catches_active_mitm` | **PASS** |
| 05 | `test_05_authenticated_dh_tls13_verified_secrecy_and_forward_secrecy` | **PASS** |
| 06 | `test_06_signal_double_ratchet_with_dh_healing_verified_pcs` | **PASS** |
| 07 | `test_07_signal_double_ratchet_without_dh_healing_violates_pcs` | **PASS** |
| 08 | `test_08_mls_treekem_remove_without_vs_with_direct_path_blanking` | **PASS** |
| 09 | `test_09_horn_unbounded_secrecy_and_equational_unification` | **PASS** |
| 10 | `test_10_end_to_end_oven_ir_lowering_and_sub_50ms_speed` | **PASS** |
| 11 | `test_11_denning_sacco_1981_timestamp_fix_blocks_stale_replay` | **PASS** |
| 12 | `test_12_static_rsa_key_transport_violates_forward_secrecy` | **PASS** |

## Honest Verifier Findings & Documented Nuances

During adversarial testing of ProofOven's live verifier pipeline, we deliberately probed boundary conditions and uncovered several real verifier nuances worth documenting transparently:

1. **Diagnostic Code Escalation & Naming (`check` vs `bake`):**
   - Broken primitives (`AES_ECB`, `MD5`, `SHA1`, `DES`, `RC4`, `TextbookRSA`) emit `W_BROKEN_PRIMITIVE` under `oven check` and are escalated to error **`E_BROKEN_PRIMITIVE`** (`Burnt`, exit 5) with witness tags (`LEG-MD5`, `LEG-AES-ECB`, `BRK-ECB`, etc.) under `oven bake`.
   - Dropping a required assumption (`DDH(G)`) from `assuming` (`E01`) is caught at Stage 1 (Adequacy Gate 4) with **`E_ADEQ_UNDECLARED_ASSUMPTION`** (`Underbaked`), before Stage 3 (`E_PROVER_UNSAT_OBLIGATION`).
   - Weakening `ZKP.KnowledgeSoundness` → `ZKP.Soundness` while calling `ZKP.extract` (`E02`) is caught by Adequacy Gate 3 with **`E_ADEQ_WEAK_PRIMITIVE`** (`Underbaked`).
   - Claiming `bound: 0` on a computational `DDH(G)` reduction hop (`E10`) is caught immediately at Stage 2 (L1 reduction falsifier) with **`E_REDUCTION_FALSIFIED`** (`RED-FINITE-TVD`, `Burnt`) before Stage 3 bound algebra.
2. **Classical Structural Heuristic Nuance on One-Time Mod-26 Pad (`A03`):**
   - In `proofoven-cryptanalysis/src/proto_falsify.rs::analyze_cipher_structure`, writing `[ (pt[i] + key[i]) % 26 | i in 0..|pt| ]` (indexing `key[i]` without `% m`) triggers `expr_has_mod26_add` with `struct_vigenere == false`, causing a **false-positive `BRK-19` Caesar classification** despite `verify |key| >= |pt|`. Using the canonical one-time Vigenere form `vigenere_onetime_enc` with `key[i % m]` and `verify m >= |pt|` avoids the false positive and proves `Baked (PerfectIT)`.
3. **Frozen Heart Detector Scope (`B09`):**
   - `scan_frozen_heart_stmts` reliably catches classic weak Fiat-Shamir where the challenge hashes only the commitment (`c = H(A)`, omitting `pk`/`stmt` → `E_FS_WEAK_TRANSCRIPT`). However, a variant that hashes only the message (`c = H(m)`, omitting the commitment `R`) is currently skipped because `m` matches `is_public_stmt_ident` without also checking `hashes_comm`.
4. **Nonce-Reuse Detector Scope (`B10`):**
   - `proto_falsify.rs` reliably catches nonces sampled outside round/`for` loops (`k <-$ Z_q` hoisted above `round i in 1..=delta`, emitting `E_NONCE_REUSE` + `W_KEY_OR_AUTH_BROKEN`) and duplicate pinned `coins(...)` in scenarios, whereas a straight-line hardcoded constant `k = 42` reused across two scalar expressions in a single non-looping `fn` is only caught by `oven mutate`, not general `oven bake`/`attack`.
5. **Hybrid Multiplier Parameter Names in `refine` Profiles (`C04`):**
   - `proofoven-prover/src/estimator.rs` evaluates `delta`, `q_H`/`qH`/`q`, and `lambda` from `refine` `profile:` blocks; arbitrary custom identifier names (e.g., `U = 2^30`) default to `1.0` unless bound via `delta` (e.g., `delta = 2^30` representing $U = 2^{30}$ users).
6. **Epistemic Honesty (Concrete Re-Execution vs Static AST Heuristics):**
   - Classical cipher breaks (`B01` BRK-19, `B02` BRK-20, `B03` BRK-21) and under-constrained ZK dual witnesses (`B11` over $\mathbb{F}_{65537}$) are concretely re-executed (`reexecuted_verified: true`); AST-level protocol falsifiers (`B09`, `B10`, `E11`) explicitly report `reexecuted_verified: false` in JSON.
7. **Failed Cases (if any):**
   - None — 100% of test cases and symbolic MSR protocol checks matched their exact formal verdicts.
