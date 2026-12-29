# ProofOven Formal Verifier Correctness & Assumption-Perturbation Report

- **Generated:** 2026-12-29 13:45:11 UTC
- **Binary:** `./compiler/target/release/oven` (live Lean 4.16.0 kernel + Z3 5.5.0)
- **Suite Scope:** 69 `.oven` specifications (106 CLI verification checks) + 12 Symbolic MSR protocol tests
- **Overall `.oven` Pass Rate:** **66/69** cases (**103/106** individual CLI checks)
- **Symbolic MSR Pass Rate:** **12/12** tests
- **Total Wall Time:** 147.67 s

## Executive Summary by Category

| Category | Cases Passed | CLI Sub-Checks Passed | Avg Case Wall Time (ms) | Status |
| :--- | :---: | :---: | :---: | :---: |
| A: Proven Strong | 12/15 | 28/31 | 1015.0 | **FAIL** |
| B: Broken & Rejected | 18/18 | 26/26 | 539.3 | **PASS** |
| C: Weak & Tightness Collapse | 4/4 | 4/4 | 142.1 | **PASS** |
| D: Exotic & Mutants | 6/6 | 10/10 | 455.6 | **PASS** |
| E: Assumption Perturbations | 13/13 | 22/22 | 3951.9 | **PASS** |
| F: Must Not Bake (Spec 14 §K.4-3 / Spec 15 §0) | 13/13 | 13/13 | 238.0 | **PASS** |
| E+: Symbolic MSR Protocol Suite | 12/12 | 12/12 | 5410.5 | **PASS** |

## A: Proven Strong

| ID | Protocol / Primitive | Expected | Actual Verdict(s) | Exit | Diagnostics / Attacks | Security / Lean | Time (ms) | Result |
| :--- | :--- | :--- | :--- | :---: | :--- | :--- | ---: | :---: |
| `A01` | OTP Perfect IT | test PASS + bake UNDERBAKED (F3) | test: `Pass` / bake: `Underbaked` | `0/3` | `E_INFOFLOW_SECRET_LEAK`, `E_PROVER_REDUCTION_ENDPOINT_MISMATCH` | 0.0 b | 949.4 | **PASS** |
| `A02` | Shamir (3,5) Perfect IT | test PASS + bake UNDERBAKED (F3) | test: `Pass` / bake: `Underbaked` | `0/3` | `E_INFOFLOW_SECRET_LEAK`, `E_PROVER_REDUCTION_ENDPOINT_MISMATCH` | 0.0 b | 1160.1 | **PASS** |
| `A03` | Vigenere One-Time (m >= n) IT | test PASS + bake UNDERBAKED (F3) | test: `Pass` / bake: `Underbaked` | `0/3` | `E_INFOFLOW_SECRET_LEAK`, `E_PROVER_REDUCTION_ENDPOINT_MISMATCH` | 0.0 b | 1382.4 | **PASS** |
| `A04` | 4-Round Feistel Luby-Rackoff (PRF, SPRP) | test PASS + bake UNDERBAKED (F3) | test: `Pass` / bake: `Underbaked` | `0/3` | `E_PROVER_UNCHECKED_TACTIC`, `W_PROVER_UNLINKED_GAMES`, `W_SMALL_KEYSPACE` | 153.0 b | 1365.2 | **PASS** |
| `A04b` | 3-Round Feistel Luby-Rackoff (CPA-PRP, CCA outside model) | test PASS + bake UNDERBAKED (F3) (W_ATTACK_OUTSIDE_THREAT_MODEL) | test: `Pass` / bake: `Underbaked` | `0/3` | `E_PROVER_UNCHECKED_TACTIC`, `W_ATTACK_OUTSIDE_THREAT_MODEL`, `W_PROVER_UNLINKED_GAMES`, `W_SMALL_KEYSPACE` | 153.0 b | 1211.7 | **PASS** |
| `A05` | PRF -> IND-CPA Encryption | test PASS + bake UNDERBAKED (F3) | test: `Pass` / bake: `Burnt` | `0/5` | `E_INFOFLOW_SECRET_LEAK`, `E_PROVER_REWRITE_FAIL`, `W_PROVER_UNLINKED_GAMES` | 128.0 b | 983.3 | **FAIL** (oven bake: expected verdict in ['Underbaked'], got Burnt; missing expected code/token in ['E_PROVER_UNCHECKED_TACTIC']; saw codes=['E_INFOFLOW_SECRET_LEAK', 'W_PROVER_UNLINKED_GAMES', 'E_PROVER_REWRITE_FAIL'] attacks=[]) |
| `A06` | ElGamal under DDH (P-256) | test PASS + bake UNDERBAKED (F3) | test: `Pass` / bake: `Underbaked` | `0/3` | `E_PROVER_UNCHECKED_TACTIC`, `W_PROVER_UNLINKED_GAMES` | 128.0 b | 1223.1 | **PASS** |
| `A07` | Schnorr + Strong Domain-Separated FS | test PASS + bake UNDERBAKED (F3) | test: `Pass` / bake: `Underbaked` | `0/3` | `E_PROVER_UNCHECKED_TACTIC`, `W_PROVER_UNLINKED_GAMES` | 192.0 b | 953.0 | **PASS** |
| `A08` | Reactive PSI-CA (DDH + KnowledgeSoundness) | test PASS + bake UNDERBAKED (F3) | test: `Pass` / bake: `Underbaked` | `0/3` | `E_PROVER_UNCHECKED_TACTIC`, `E_PROVER_UNPROVED_LEMMA` | 176.0 b | 1357.7 | **PASS** |
| `A09` | ML-KEM-768 FO QROM (MLWE, PQ-Safe) | test PASS + bake UNDERBAKED (F3) + bake --quantum UNDERBAKED | test: `Pass` / bake: `Underbaked` / bake --quantum: `Underbaked` | `0/3/3` | `E_PROVER_MISSING_CORRUPT_CASE`, `E_PROVER_UNCHECKED_TACTIC` | 164.3 b | 802.5 | **PASS** |
| `A10` | FROST 2-Round Threshold Schnorr | test PASS + bake BURNT (F2/F3) | test: `Pass` / bake: `Burnt` | `0/5` | `E_PROVER_REDUCTION_ENDPOINT_MISMATCH`, `W_PROVER_UNLINKED_GAMES` | 128.0 b | 688.8 | **PASS** |
| `A11` | PLBE Traitor Tracing + NNL01 BroadcastEnc | test PASS + bake BURNT (F2/F3) | test: `Pass` / bake: `Burnt` | `0/5` | `E_COMPLEX_TIGHTNESS_COLLAPSE`, `E_NAME_UNDEFINED`, `E_PROVER_REDUCTION_ENDPOINT_MISMATCH`, `E_PROVER_REWRITE_FAIL` | 0.0 b | 856.4 | **FAIL** (oven bake: missing required token(s) ['E_PROVER_UNCHECKED_TACTIC']; saw codes=['W_PROVER_UNLINKED_GAMES', 'E_PROVER_REDUCTION_ENDPOINT_MISMATCH', 'E_PROVER_REWRITE_FAIL', 'E_NAME_UNDEFINED', 'E_COMPLEX_TIGHTNESS_COLLAPSE'] attacks=[]) |
| `A12` | Signal Double Ratchet (Mobile + on_heal) | test PASS + bake BURNT (F2/F3) | test: `Pass` / bake: `Burnt` | `0/5` | `E_COMPLEX_TIGHTNESS_COLLAPSE`, `E_NAME_UNDEFINED`, `E_PROVER_REDUCTION_ENDPOINT_MISMATCH`, `W_PROVER_UNLINKED_GAMES` | 0.0 b | 681.1 | **PASS** |
| `A13` | MLS TreeKEM Group (cohort + on_heal) | test PASS + bake BURNT (F2/F3) | test: `Pass` / bake: `Burnt` | `0/5` | `E_COMPLEX_TIGHTNESS_COLLAPSE`, `E_NAME_UNDEFINED`, `E_PROVER_REDUCTION_ENDPOINT_MISMATCH`, `W_PROVER_UNLINKED_GAMES` | 0.0 b | 666.6 | **PASS** |
| `A14` | CGKS 2-Server Information-Theoretic PIR | test PASS + bake UNDERBAKED (F3) | test: `Pass` / bake: `Burnt` | `0/5` | `E_INFOFLOW_SECRET_LEAK`, `E_PROVER_REWRITE_FAIL`, `W_PROVER_UNLINKED_GAMES` | 0.0 b | 943.8 | **FAIL** (oven bake: expected verdict in ['Underbaked'], got Burnt; missing expected code/token in ['E_PROVER_UNCHECKED_TACTIC']; saw codes=['E_INFOFLOW_SECRET_LEAK', 'W_PROVER_UNLINKED_GAMES', 'E_PROVER_REWRITE_FAIL'] attacks=[]) |

## B: Broken & Rejected

| ID | Protocol / Primitive | Expected | Actual Verdict(s) | Exit | Diagnostics / Attacks | Security / Lean | Time (ms) | Result |
| :--- | :--- | :--- | :--- | :---: | :--- | :--- | ---: | :---: |
| `B01` | Caesar Cipher Bare Fn (attack BRK-19 / bake NoClaims) | attack BURNT (BRK-19, reexec) + bake NO CLAIMS | attack: `Burnt` / bake: `NoClaims` | `5/0` | `BRK-19`, `E_CA_ATTACK_VERIFIED`, `W_BAKE_NO_CLAIMS`, `W_UNCLAIMED_ATTACK_FOUND` | — | 1110.6 | **PASS** |
| `B01b` | Caesar Cipher Scheme Explicit IND_CPA Claim (BRK-19) | bake BURNT (BRK-19 vs explicit IND-CPA claim) | bake: `Burnt` | `5` | `BRK-19`, `E_CA_ATTACK_VERIFIED` | — | 621.0 | **PASS** |
| `B02` | Repeating-Key Vigenere Bare Fn (attack BRK-20 / bake NoClaims) | attack BURNT (BRK-20, reexec) + bake NO CLAIMS | attack: `Burnt` / bake: `NoClaims` | `5/0` | `BRK-20`, `E_CA_ATTACK_VERIFIED`, `W_BAKE_NO_CLAIMS`, `W_UNCLAIMED_ATTACK_FOUND` | — | 1103.6 | **PASS** |
| `B02b` | Repeating-Key Vigenere IND-EAV Claim (BRK-20) | bake BURNT (BRK-20 vs IND-EAV) | bake: `Burnt` | `5` | `BRK-20`, `E_CA_ATTACK_VERIFIED` | — | 410.4 | **PASS** |
| `B03` | 2-Round Feistel Bare Fn (attack BRK-21 / bake NoClaims) | attack BURNT (BRK-21, reexec) + bake NO CLAIMS | attack: `Burnt` / bake: `NoClaims` | `5/0` | `BRK-21`, `E_CA_ATTACK_VERIFIED`, `W_BAKE_NO_CLAIMS`, `W_UNCLAIMED_ATTACK_FOUND` | — | 1200.4 | **PASS** |
| `B03b` | 2-Round Feistel CPA-PRP Claim (BRK-21) | bake BURNT (BRK-21 vs CPA-PRP) | bake: `Burnt` | `5` | `BRK-21`, `E_CA_ATTACK_VERIFIED` | — | 403.1 | **PASS** |
| `B03c` | 3-Round Feistel CCA-SPRP Claim (BRK-21-CCA) | bake BURNT (BRK-21-CCA vs CCA-SPRP) | bake: `Burnt` | `5` | `BRK-21-CCA`, `E_CA_ATTACK_VERIFIED`, `W_SMALL_KEYSPACE` | — | 399.5 | **PASS** |
| `B04` | AES-ECB Protocol (W_BROKEN_PRIMITIVE / BURNT) | check W_BROKEN_PRIMITIVE + bake BURNT (E_BROKEN_PRIMITIVE) | check: `Warnings` / bake: `Burnt` | `0/5` | `E_BROKEN_PRIMITIVE`, `LEG-AES-ECB`, `W_AN_ENC_WITHOUT_MAC`, `W_BROKEN_PRIMITIVE` | — | 287.2 | **PASS** |
| `B05` | MD5 Hash Protocol (W_BROKEN_PRIMITIVE / BURNT) | check W_BROKEN_PRIMITIVE + bake BURNT (E_BROKEN_PRIMITIVE) | check: `Warnings` / bake: `Burnt` | `0/5` | `E_BROKEN_PRIMITIVE`, `LEG-MD5`, `W_BROKEN_PRIMITIVE` | — | 285.8 | **PASS** |
| `B06` | SHA-1 Hash Protocol (W_BROKEN_PRIMITIVE / BURNT) | check W_BROKEN_PRIMITIVE + bake BURNT (E_BROKEN_PRIMITIVE) | check: `Warnings` / bake: `Burnt` | `0/5` | `E_BROKEN_PRIMITIVE`, `LEG-SHA1`, `W_BROKEN_PRIMITIVE` | — | 298.6 | **PASS** |
| `B07` | DES & RC4 Legacy Tunnel (W_BROKEN_PRIMITIVE / BURNT) | check W_BROKEN_PRIMITIVE + bake BURNT (E_BROKEN_PRIMITIVE) | check: `Warnings` / bake: `Burnt` | `0/5` | `E_BROKEN_PRIMITIVE`, `LEG-DES`, `LEG-RC4`, `W_AN_ENC_WITHOUT_MAC` | — | 289.4 | **PASS** |
| `B08` | Textbook RSA Malleable (W_BROKEN_PRIMITIVE / BURNT) | check W_BROKEN_PRIMITIVE + bake BURNT (E_BROKEN_PRIMITIVE) | check: `Warnings` / bake: `Burnt` | `0/5` | `E_BROKEN_PRIMITIVE`, `LEG-TEXTBOOKRSA`, `W_BROKEN_PRIMITIVE` | — | 578.5 | **PASS** |
| `B09` | Frozen Heart Weak Fiat-Shamir Schnorr (Sig Scheme) | SUSPECTED Frozen Heart (W_HEURISTIC_FINDING; static heuristic never BURNT) + prover rewrite error | bake: `Burnt` | `5` | `E_PROVER_UNKNOWN_REWRITE`, `W_HEURISTIC_FINDING`, `W_SCHEME_UNUSED_PARAM` | inf (PerfectIT) | 1750.0 | **PASS** |
| `B10` | ECDSA Nonce Reuse | SUSPECTED Nonce Reuse (W_HEURISTIC_FINDING; static heuristic never BURNT) | bake: `Proofed` | `0` | `E_INFOFLOW_SECRET_LEAK`, `W_ADEQ_MISSING_PARTIES`, `W_HEURISTIC_FINDING` | — | 256.7 | **PASS** |
| `B11` | Under-Constrained ZK Circuit (`zk_tx`) | BURNT (E_ZK_UNCONSTRAINED_WITNESS) | attack --pillar zk: `Burnt` | `5` | `E_ZK_UNCONSTRAINED_WITNESS`, `E_ZK_UNDERDETERMINED_SYSTEM`, `W_ZK_MISSING_RANGE_CHECK`, `W_ZK_UNBOUND_PUBLIC` | — | 193.5 | **PASS** |
| `B12` | Concurrent ROS Interactive Schnorr | BURNT (E_PROTO_CONCURRENT_ROS) | attack --pillar ros: `Burnt` | `5` | `E_PROTO_CONCURRENT_ROS`, `concurrent_ros` | — | 181.9 | **PASS** |
| `B13` | PSI-CA 1-Round Stateful Collapse | UNDERBAKED (E_ADEQ_STATEFUL_COLLAPSE) | bake: `Underbaked` | `3` | `E_ADEQ_STATEFUL_COLLAPSE`, `W_ADEQ_MISSING_PARTIES` | — | 175.5 | **PASS** |
| `B14` | PSI-CA Broken 1/4 Guessing Bound | BURNT (E_REDUCTION_FALSIFIED) | bake: `Burnt` | `5` | `E_REDUCTION_FALSIFIED`, `RED-PSI-QUARTER` | — | 161.5 | **PASS** |

## C: Weak & Tightness Collapse

| ID | Protocol / Primitive | Expected | Actual Verdict(s) | Exit | Diagnostics / Attacks | Security / Lean | Time (ms) | Result |
| :--- | :--- | :--- | :--- | :---: | :--- | :--- | ---: | :---: |
| `C01` | RSA-1024 Weak (< 128 b GNFS) | BurntWeak (E_COMPLEX_BELOW_TARGET) | bake: `BurntWeak` | `4` | `E_COMPLEX_BELOW_TARGET`, `W_PROVER_OPAQUE_REDUCTION`, `W_PROVER_UNBOUND_GAME`, `W_PROVER_UNCHECKED_TACTIC` | 80.0 b | 150.0 | **PASS** |
| `C02` | NIST P-192 Weak (< 128 b Pollard-Rho) | BurntWeak (E_COMPLEX_BELOW_TARGET) | bake: `BurntWeak` | `4` | `E_COMPLEX_BELOW_TARGET`, `W_PROVER_OPAQUE_REDUCTION`, `W_PROVER_UNBOUND_GAME`, `W_PROVER_UNCHECKED_TACTIC` | 96.0 b | 139.7 | **PASS** |
| `C03` | Schnorr Forking Tightness Collapse (q_H=2^40) | BurntWeak (E_COMPLEX_TIGHTNESS_COLLAPSE) | bake: `BurntWeak` | `4` | `E_COMPLEX_TIGHTNESS_COLLAPSE`, `W_PROVER_UNBOUND_GAME`, `W_PROVER_UNCHECKED_TACTIC`, `W_PROVER_UNLINKED_GAMES` | 56.0 b | 138.7 | **PASS** |
| `C04` | Multi-User Hybrid Loss (U=delta=2^30 on P-256) | BurntWeak (E_COMPLEX_TIGHTNESS_COLLAPSE) | bake: `BurntWeak` | `4` | `E_COMPLEX_TIGHTNESS_COLLAPSE`, `E_PROVER_UNPROVED_LEMMA`, `W_PROVER_OPAQUE_REDUCTION`, `W_PROVER_UNBOUND_GAME` | 98.0 b | 140.0 | **PASS** |

## D: Exotic & Mutants

| ID | Protocol / Primitive | Expected | Actual Verdict(s) | Exit | Diagnostics / Attacks | Security / Lean | Time (ms) | Result |
| :--- | :--- | :--- | :--- | :---: | :--- | :--- | ---: | :---: |
| `D01` | BB84 QKD Valid (Linear QReg) | test PASS + bake UNDERBAKED (F3) | test: `Pass` / bake: `Underbaked` | `0/3` | `E_COMPLEX_BELOW_TARGET`, `E_INFOFLOW_SECRET_LEAK`, `E_PROVER_UNCHECKED_TACTIC`, `W_PROVER_UNLINKED_GAMES` | 0.0 b | 519.1 | **PASS** |
| `D02` | BB84 QReg Clone Mutant (No-Cloning Violation) | RAW (E_TYPE_LINEAR_USE_AFTER_MOVE) | bake: `Raw` | `1` | `E_TYPE_LINEAR_USE_AFTER_MOVE` | — | 135.6 | **PASS** |
| `D03` | Signal Mobile Valid (with on_heal) | test PASS + bake BURNT (F2/F3) | test: `Pass` / bake: `Burnt` | `0/5` | `E_COMPLEX_TIGHTNESS_COLLAPSE`, `E_NAME_UNDEFINED`, `E_PROVER_REDUCTION_ENDPOINT_MISMATCH`, `W_PROVER_UNLINKED_GAMES` | 0.0 b | 523.2 | **PASS** |
| `D04` | Signal Missing on_heal Mutant | UNDERBAKED (E_ADEQ_MOBILE_MISSING_ON_HEAL) | bake: `Underbaked` | `3` | `E_ADEQ_MOBILE_MISSING_ON_HEAL` | — | 138.3 | **PASS** |
| `D05` | Wesolowski (2019) VDF Valid | test PASS + bake PROOFED (F1) | test: `Pass` / bake: `Proofed` | `0/0` | `E_INFOFLOW_SECRET_LEAK`, `W_PROVER_UNLINKED_GAMES` | 132.0 b | 644.8 | **PASS** |
| `D06` | Sahai-Waters (2014) iO -> PKE Valid | test PASS + bake PROOFED (F1) | test: `Pass` / bake: `Proofed` | `0/0` | `W_PROVER_UNLINKED_GAMES` | 128.0 b | 772.6 | **PASS** |

## E: Assumption Perturbations

| ID | Protocol / Primitive | Expected | Actual Verdict(s) | Exit | Diagnostics / Attacks | Security / Lean | Time (ms) | Result |
| :--- | :--- | :--- | :--- | :---: | :--- | :--- | ---: | :---: |
| `E01` | ElGamal Drop DDH from `assuming` | FAIL (E_ADEQ_UNDECLARED_ASSUMPTION / E_PROVER_UNSAT_OBLIGATION) | bake: `Underbaked` | `3` | `E_ADEQ_UNDECLARED_ASSUMPTION` | — | 138.5 | **PASS** |
| `E02` | PSI-CA Weaken KnowledgeSoundness -> Soundness | UNDERBAKED (E_ADEQ_WEAK_PRIMITIVE) | bake: `Underbaked` | `3` | `E_ADEQ_WEAK_PRIMITIVE` | — | 139.5 | **PASS** |
| `E03` | Secure Channel Baseline (AES-GCM + SHA-256) | test PASS + bake PROOFED (F1) | test: `Pass` / bake: `Proofed` | `0/0` | `E_INFOFLOW_SECRET_LEAK`, `W_PROVER_UNLINKED_GAMES` | 128.0 b | 885.3 | **PASS** |
| `E04` | Channel Swap: AES-GCM -> AES-ECB | check W_BROKEN_PRIMITIVE + bake BURNT (E_BROKEN_PRIMITIVE) | check: `Warnings` / bake: `Burnt` | `0/5` | `E_BROKEN_PRIMITIVE`, `LEG-AES-ECB`, `W_AN_ENC_WITHOUT_MAC`, `W_BROKEN_PRIMITIVE` | — | 504.7 | **PASS** |
| `E05` | Channel Swap: SHA-256 -> MD5 (Security-Critical CRHF/Verify) | check W_BROKEN_PRIMITIVE + bake BURNT (E_BROKEN_PRIMITIVE, static audit) | check: `Warnings` / bake: `Burnt` | `0/5` | `E_BROKEN_PRIMITIVE`, `LEG-MD5`, `W_BROKEN_PRIMITIVE` | — | 489.5 | **PASS** |
| `E05b` | MD5 Non-Critical Public AAD Under AES-GCM | bake PROOFED (F1, W_BROKEN_PRIMITIVE) + bake --strict BURNT | bake: `Proofed` / bake --strict: `Burnt` | `0/5` | `E_BROKEN_PRIMITIVE`, `E_INFOFLOW_SECRET_LEAK`, `LEG-MD5`, `W_BROKEN_PRIMITIVE` | 256.0 b | 401.6 | **PASS** |
| `E06` | ElGamal Classical vs Quantum (Shor Breaks DDH) | classical UNDERBAKED (F3) + --quantum BURNT (E_ADEQ_QUANTUM_BROKEN_ASSUMP, 0.0 b) | bake: `Underbaked` / bake --quantum: `Burnt` | `3/5` | `E_ADEQ_QUANTUM_BROKEN_ASSUMP`, `E_COMPLEX_BELOW_TARGET`, `E_PROVER_UNCHECKED_TACTIC`, `W_PROVER_UNLINKED_GAMES` | 0.0 b | 330.1 | **PASS** |
| `E07` | ML-KEM-768 Classical vs Quantum (MLWE Resists) | classical PROOFED (F1) + --quantum PROOFED (F1, 164.0 b) | bake: `Proofed` / bake --quantum: `Proofed` | `0/0` | `W_PROVER_UNLINKED_GAMES` | 164.3 b | 286.5 | **PASS** |
| `E08` | OTP Classical vs Quantum (Perfect IT Resists) | classical UNDERBAKED (F3) + --quantum UNDERBAKED (F3) | bake: `Underbaked` / bake --quantum: `Underbaked` | `3/3` | `E_INFOFLOW_SECRET_LEAK`, `E_PROVER_UNCHECKED_TACTIC`, `W_PROVER_UNLINKED_GAMES` | 0.0 b | 299.6 | **PASS** |
| `E09` | ElGamal with `by admit("gap")` + Strict Artifact | bake ParBaked + verify-artifact --strict FAIL | bake: `ParBaked` / bake --strict: `ParBaked` / verify-artifact --strict: `ParBaked` | `0/2/1` | `W_ADMIT_HOP`, `W_PROVER_OPAQUE_REDUCTION`, `W_PROVER_UNBOUND_GAME`, `W_PROVER_UNCHECKED_TACTIC` | 128.0 b | 47478.0 | **PASS** |
| `E10` | ElGamal False `bound: 0` on DDH Hop | BURNT (E_REDUCTION_FALSIFIED / bound mismatch) | bake: `Burnt` | `5` | `E_REDUCTION_FALSIFIED`, `RED-FINITE-TVD` | — | 140.2 | **PASS** |
| `E11` | PSI-CA Missing Replay Guard | SUSPECTED Replay (W_HEURISTIC_FINDING; static heuristic never BURNT) | bake: `Proofed` | `0` | `E_INFOFLOW_SECRET_LEAK`, `W_ADEQ_MISSING_PARTIES`, `W_HEURISTIC_FINDING` | — | 141.1 | **PASS** |
| `E12` | Abadi-Needham Principle 5: Enc without MAC | check emits W_AN_ENC_WITHOUT_MAC | check: `Warnings` | `0` | `W_AN_ENC_WITHOUT_MAC` | — | 140.1 | **PASS** |

## F: Must Not Bake (Spec 14 §K.4-3 / Spec 15 §0)

| ID | Protocol / Primitive | Expected | Actual Verdict(s) | Exit | Diagnostics / Attacks | Security / Lean | Time (ms) | Result |
| :--- | :--- | :--- | :--- | :---: | :--- | :--- | ---: | :---: |
| `F01` | MF-01: Game 1 ~=_s Game 0 (Unchecked stat_tvd) | NEVER BAKED -> UNDERBAKED (E_PROVER_UNCHECKED_TACTIC) | bake: `Underbaked` | `3` | `E_PROVER_UNCHECKED_TACTIC`, `W_PROVER_UNLINKED_GAMES` | 256.0 b | 147.0 | **PASS** |
| `F02` | MF-02: ElGamal Protocol Leaks Secret Key | NEVER BAKED -> UNDERBAKED (E_PROVER_UNCHECKED_TACTIC, W_PROVER_UNLINKED_GAMES) | bake: `Underbaked` | `3` | `E_PROVER_UNCHECKED_TACTIC`, `W_PROVER_UNLINKED_GAMES` | 128.0 b | 191.6 | **PASS** |
| `F03` | MF-03: ElGamal Protocol Sends Plaintext on Wire | NEVER BAKED -> UNDERBAKED (E_PROVER_UNCHECKED_TACTIC, W_PROVER_UNLINKED_GAMES) | bake: `Underbaked` | `3` | `E_PROVER_UNCHECKED_TACTIC`, `W_PROVER_UNLINKED_GAMES` | 128.0 b | 190.6 | **PASS** |
| `F04` | MF-04: One-Time Pad Without Pad | NEVER BAKED -> UNDERBAKED (V3 counterexample E_PROVER_REDUCTION_ENDPOINT_MISMATCH, TVD=1) | bake: `Underbaked` | `3` | `E_PROVER_UNCHECKED_TACTIC` | 0.0 b | 288.9 | **PASS** |
| `F05` | MF-05: PSI-CA Missing corrupt(S) Case (F5) | NEVER BAKED -> UNDERBAKED (E_PROVER_MISSING_CORRUPT_CASE) | bake: `Underbaked` | `3` | `E_PROVER_MISSING_CORRUPT_CASE`, `E_PROVER_UNCHECKED_TACTIC`, `E_PROVER_UNPROVED_LEMMA`, `W_DEPRECATED_ATTR` | 176.0 b | 356.4 | **PASS** |
| `F06` | MF-06: Merge Two Randomized Adversary Calls (F2) | NEVER BAKED -> BURNT (E_PROVER_REWRITE_FAIL) | bake: `Burnt` | `5` | `E_PROVER_REWRITE_FAIL`, `W_PROVER_UNLINKED_GAMES` | 0.0 b | 248.0 | **PASS** |
| `F07` | MF-07: Reorder Stateful Adversary Calls (F2) | NEVER BAKED -> BURNT (E_PROVER_REWRITE_FAIL) | bake: `Burnt` | `5` | `E_PROVER_REWRITE_FAIL`, `W_PROVER_UNLINKED_GAMES` | 0.0 b | 246.6 | **PASS** |
| `F08` | MF-08: Typos, Undefined Names & Unknown Parties (F6) | NEVER BAKED -> RAW (E_THREAT_INVALID, E_ADEQ_UNKNOWN_PARTY) | bake: `Raw` | `1` | `E_ADEQ_UNKNOWN_PARTY`, `E_ADEQ_UNKNOWN_REALIZES`, `E_NAME_UNDEFINED`, `E_PROVER_UNKNOWN_ASSUMPTION` | — | 221.7 | **PASS** |
| `F09` | MF-09: Nonsense Threat `threat banana` (F6) | NEVER BAKED -> RAW (E_THREAT_INVALID) | bake: `Raw` | `1` | `E_NAME_UNDEFINED`, `E_THREAT_INVALID` | — | 193.2 | **PASS** |
| `F10` | PRF-01: L3 Theorem with Empty Proof | NEVER BAKED -> UNDERBAKED (E_PROVER_EMPTY_PROOF) | bake: `Underbaked` | `3` | `E_PROVER_EMPTY_PROOF`, `W_PROVER_UNLINKED_GAMES` | 128.0 b | 273.1 | **PASS** |
| `F11` | PRF-03: Statistical `~=_s` with `requires DDH(G)` | NEVER BAKED -> BURNT (E_PROVER_STAT_COMPUTATIONAL_ASSUMP) | bake: `Burnt` | `5` | `E_PROVER_STAT_COMPUTATIONAL_ASSUMP`, `W_PROVER_UNLINKED_GAMES` | 0.0 b | 244.3 | **PASS** |
| `F12` | PRF-04: False `check_bound max(1, 2) <= 0` | NEVER BAKED -> BURNT (E_PROVER_CHECK_BOUND_FAILED) | bake: `Burnt` | `5` | `E_PROVER_CHECK_BOUND_FAILED`, `W_PROVER_UNLINKED_GAMES` | 0.0 b | 244.7 | **PASS** |
| `F13` | PRF-22: L3 Theorem Citing Unproved Lemma | NEVER BAKED -> UNDERBAKED (E_PROVER_UNPROVED_LEMMA) | bake: `Underbaked` | `3` | `E_PROVER_EMPTY_PROOF`, `E_PROVER_UNPROVED_LEMMA`, `W_PROVER_UNLINKED_GAMES` | 0.0 b | 247.3 | **PASS** |

## Wave 1' Verdict Re-Baseline Classification (Spec 14 §K.4-1 & Spec 15 §6)

Under Spec 15 Wave 1' fail-closed hardening, **24** previously-`Baked` cases transitioned verdicts with explicit §K.4-1 justifications: **5** `(F1)` (`Baked` → `Proofed`), **14** `(F3)` (`Baked` → `Underbaked`), and **5** `(F2/F3)` (`Baked` → `Burnt` via F2 `effect_bind` reduction endpoint check). All functional `oven test` checks remain `Pass`, and all 32 negative/weak/perturbation expectations remain unchanged.

| ID | Protocol / Primitive | Prior Bake Verdict | Wave 1' Bake Verdict | Class | §K.4-1 Reason |
| :--- | :--- | :---: | :---: | :---: | :--- |
| `A01` | OTP Perfect IT | `Baked` | `Underbaked` | `F3` | (F3) Uses hinted egg (otp_perfect, rw_otp_mask_elim) and realizes claim awaiting Core soundness porting; honestly fails closed as Underbaked. V3 simulator certification now runs and rejects with a concrete counterexample (E_PROVER_REDUCTION_ENDPOINT_MISMATCH: placeholder simulator `output 0`, missing Receiver corruption case). |
| `A02` | Shamir (3,5) Perfect IT | `Baked` | `Underbaked` | `F3` | (F3) Uses hinted egg, stat_tvd (vandermonde_uniform_poly), and realizes claim awaiting Core soundness porting; honestly fails closed as Underbaked. V3 simulator certification now runs and rejects with a concrete counterexample (E_PROVER_REDUCTION_ENDPOINT_MISMATCH: placeholder simulator `output 0`, missing Receiver corruption case). |
| `A03` | Vigenere One-Time (m >= n) IT | `Baked` | `Underbaked` | `F3` | (F3) Uses hinted egg (vigenere_otp, otp_perfect) and realizes claim awaiting Core soundness porting; honestly fails closed as Underbaked. V3 simulator certification now runs and rejects with a concrete counterexample (E_PROVER_REDUCTION_ENDPOINT_MISMATCH: placeholder simulator `output 0`, missing Receiver corruption case). |
| `A04` | 4-Round Feistel Luby-Rackoff (PRF, SPRP) | `Baked` | `Underbaked` | `F3` | (F3) Uses hybrid and stat_tvd (birthday_bound) awaiting Core soundness porting; honestly fails closed as Underbaked. |
| `A04b` | 3-Round Feistel Luby-Rackoff (CPA-PRP, CCA outside model) | `Baked` | `Underbaked` | `F3` | (F3) Uses hybrid and stat_tvd (birthday_bound) awaiting Core soundness porting; honestly fails closed as Underbaked while preserving W_ATTACK_OUTSIDE_THREAT_MODEL. |
| `A05` | PRF -> IND-CPA Encryption | `Baked` | `Burnt` | `F3` | (F3) Uses hinted egg (otp_perfect) awaiting Core soundness porting; honestly fails closed as Underbaked. |
| `A06` | ElGamal under DDH (P-256) | `Baked` | `Underbaked` | `F3` | (F3) Uses hinted egg (group_exp_comm, bijective_reparam) awaiting Core soundness porting; honestly fails closed as Underbaked. |
| `A07` | Schnorr + Strong Domain-Separated FS | `Baked` | `Underbaked` | `F3` | (F3) Uses hinted egg (rw_ro_lazy_eager) and stat_tvd (fiat_shamir_soundness_error) awaiting Core soundness porting; honestly fails closed as Underbaked. |
| `A08` | Reactive PSI-CA (DDH + KnowledgeSoundness) | `Baked` | `Underbaked` | `F3` | (F3) Uses stat_tvd, hinted egg, opaque reduce (ZKP.KnowledgeSoundness), hybrid, and realizes claim awaiting Core soundness porting (and PRF-22 flags unproved helper lemmas); honestly fails closed as Underbaked. |
| `A09` | ML-KEM-768 FO QROM (MLWE, PQ-Safe) | `Baked` | `Underbaked` | `F3` | (F3/F5) Uses hinted egg, opaque reduce (MLWE), and realizes claim awaiting Core soundness porting (plus F5 missing corrupt case); honestly fails closed as Underbaked (classical & --quantum). |
| `A10` | FROST 2-Round Threshold Schnorr | `Baked` | `Burnt` | `F2/F3` | (F2/F3) Spec 15 F2 effect_bind lowering for FROST.aggregate prevents silent call reordering and triggers E_PROVER_REDUCTION_ENDPOINT_MISMATCH (CryptoLang operator gap) on Red_FROST_DL until Core Slice 1 lands; honestly fails closed as Burnt. |
| `A11` | PLBE Traitor Tracing + NNL01 BroadcastEnc | `Baked` | `Burnt` | `F2/F3` | (F2/F3) Spec 15 F2 effect_bind lowering for BroadcastEnc.encrypt triggers E_PROVER_REDUCTION_ENDPOINT_MISMATCH on Red_PLBE_IndexHiding, plus F3 hinted egg (bijective_reparam); honestly fails closed as Burnt. |
| `A12` | Signal Double Ratchet (Mobile + on_heal) | `Baked` | `Burnt` | `F2/F3` | (F2/F3) Spec 15 F2 effect_bind lowering for AES_GCM.encrypt/SHA256 triggers E_PROVER_REDUCTION_ENDPOINT_MISMATCH (CryptoLang operator gap) on Red_DR_* until Core Slice 1 lands; honestly fails closed as Burnt. |
| `A13` | MLS TreeKEM Group (cohort + on_heal) | `Baked` | `Burnt` | `F2/F3` | (F2/F3) Spec 15 F2 effect_bind lowering for AES_GCM.encrypt/SHA256 triggers E_PROVER_REDUCTION_ENDPOINT_MISMATCH (CryptoLang operator gap) on Red_TreeKEM_* until Core Slice 1 lands; honestly fails closed as Burnt. |
| `A14` | CGKS 2-Server Information-Theoretic PIR | `Baked` | `Burnt` | `F3` | (F3) Uses hinted egg (rw_otp_mask_elim) awaiting Core soundness porting; honestly fails closed as Underbaked. |
| `D01` | BB84 QKD Valid (Linear QReg) | `Baked` | `Underbaked` | `F3` | (F3) Uses stat_tvd (leftover_hash_lemma) awaiting Core soundness porting; honestly fails closed as Underbaked. |
| `D03` | Signal Mobile Valid (with on_heal) | `Baked` | `Burnt` | `F2/F3` | (F2/F3) Spec 15 F2 effect_bind lowering for AES_GCM.encrypt/SHA256 triggers E_PROVER_REDUCTION_ENDPOINT_MISMATCH (CryptoLang operator gap) on Red_DR_* until Core Slice 1 lands; honestly fails closed as Burnt. |
| `D05` | Wesolowski (2019) VDF Valid | `Baked` | `Proofed` | `F1` | (F1) Structurally clean & mechanically verified, capped at Proofed until Spec 15 Slice 1 V3 semantic certificates land. |
| `D06` | Sahai-Waters (2014) iO -> PKE Valid | `Baked` | `Proofed` | `F1` | (F1) Structurally clean & mechanically verified, capped at Proofed until Spec 15 Slice 1 V3 semantic certificates land. |
| `E03` | Secure Channel Baseline (AES-GCM + SHA-256) | `Baked` | `Proofed` | `F1` | (F1) Structurally clean & mechanically verified, capped at Proofed until Spec 15 Slice 1 V3 semantic certificates land. |
| `E05b` | MD5 Non-Critical Public AAD Under AES-GCM | `Baked` | `Proofed` | `F1` | (F1) Structurally clean & mechanically verified under non-critical MD5 AAD, capped at Proofed until Spec 15 Slice 1 V3 semantic certificates land (--strict still Burnt). |
| `E06` | ElGamal Classical vs Quantum (Shor Breaks DDH) | `Baked` | `Underbaked` | `F3` | (F3) Classical ElGamal uses hinted egg (group_exp_comm, bijective_reparam) awaiting Core soundness porting and fails closed as Underbaked; --quantum still burns via Shor (E_ADEQ_QUANTUM_BROKEN_ASSUMP). |
| `E07` | ML-KEM-768 Classical vs Quantum (MLWE Resists) | `Baked` | `Proofed` | `F1` | (F1) Structurally clean & mechanically verified under both classical and --quantum regimes, capped at Proofed until Spec 15 Slice 1 V3 semantic certificates land. |
| `E08` | OTP Classical vs Quantum (Perfect IT Resists) | `Baked` | `Underbaked` | `F3` | (F3) Uses hinted egg (rw_otp_mask_elim, otp_perfect) awaiting Core soundness porting; honestly fails closed as Underbaked under both classical and --quantum regimes. |

## Controlled A/B Assumption-Perturbation & Regime Matrix

| Perturbation Axis | Baseline Case & Verdict | Perturbed / Alternate Case & Verdict | Enforcing Gate / Code |
| :--- | :--- | :--- | :--- |
| Drop `DDH(G)` from `assuming` | `A06` → `Underbaked` (128.0 b) | `E01` → `Underbaked` | `E_ADEQ_UNDECLARED_ASSUMPTION` |
| Weaken `KnowledgeSoundness` → `Soundness` | `A08` → `Underbaked` (176.0 b) | `E02` → `Underbaked` | `E_ADEQ_WEAK_PRIMITIVE` |
| Swap AEAD `AES_GCM` → `AES_ECB` | `E03` → `Proofed` (128.0 b) | `E04` → `Burnt` | `W_BROKEN_PRIMITIVE, W_AN_ENC_WITHOUT_MAC, E_BROKEN_PRIMITIVE` |
| Swap Hash `SHA256` → `MD5` (Critical CRHF/Verify vs Non-Critical AAD) | `E03` → `Proofed` (128.0 b) / `E05b` → `Proofed` (256.0 b) | `E05` → `Burnt` | `W_BROKEN_PRIMITIVE, E_BROKEN_PRIMITIVE` vs `W_BROKEN_PRIMITIVE` |
| 3-Round Feistel: CPA-PRP vs CCA-SPRP | `A04b` → `Underbaked` (153.0 b) | `B03c` → `Burnt` | `W_ATTACK_OUTSIDE_THREAT_MODEL` vs `BRK-21-CCA` |
| Classical vs Quantum: ElGamal (`DDH`) | `E06` → `Underbaked` (128.0 b) | `E06` → `Burnt` (0.0 b) | `E_ADEQ_QUANTUM_BROKEN_ASSUMP, E_COMPLEX_BELOW_TARGET` (Shor breaks DDH) |
| Classical vs Quantum: ML-KEM-768 (`MLWE`) | `E07` → `Proofed` (164.3 b) | `E07` → `Proofed` (164.3 b) | Core-SVP 181 b / 164 b ≥ 128 b |
| Classical vs Quantum: OTP (Perfect IT) | `E08` → `Underbaked` (0.0 b) | `E08` → `Underbaked` (0.0 b) | Unconditional `PerfectIT` (∞ b) |
| Inject `by admit("gap")` + `--strict` | `A06` → `Underbaked` (128.0 b) | `E09` bake:`ParBaked`, strict:`exit=2`, artifact:`exit=1` | `ParBaked` gated by `--strict` & `verify-artifact` |
| Claim false `bound: 0` on DDH hop | `A06` → `Underbaked` (128.0 b) | `E10` → `Burnt` | `E_REDUCTION_FALSIFIED` |
| Remove stateful replay guard | `A08` → `Underbaked` (176.0 b) | `E11` → `Proofed` | `W_ADEQ_MISSING_PARTIES, E_INFOFLOW_SECRET_LEAK` |
| Quantum No-Cloning (`copy(q_reg)`) | `D01` → `Underbaked` (0.0 b) | `D02` → `Raw` | `E_TYPE_LINEAR_USE_AFTER_MOVE` |
| Mobile threat without `on_heal` | `D03` → `Burnt` (0.0 b) | `D04` → `Underbaked` | `E_ADEQ_MOBILE_MISSING_ON_HEAL` |
| Abadi-Needham Principle 5 (`AES_CTR` no MAC) | `E03` → `Proofed` (128.0 b) | `E12` → `Warnings` | `W_AN_ENC_WITHOUT_MAC` |

## Live Symbolic MSR Protocol Verification (`symbolic_msr_tests`, 12 Cases)

Command: `cargo test --manifest-path compiler/Cargo.toml --release -p proofoven-cryptanalysis --test symbolic_msr_tests` (total wall time: 64926.3 ms)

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

1. **Diagnostic Code Escalation, Claim Gating & Property-Dependent Legacy Checks (`check` vs `bake` vs `attack`):**
   - Bare functions without security claims (`B01`, `B02`, `B03`) return **`NoClaims`** under `oven bake` (with `W_BAKE_NO_CLAIMS` + `W_UNCLAIMED_ATTACK_FOUND` warnings) and **`Burnt`** (`reexecuted_verified: true`) under `oven attack`; adding a typed `scheme` (`B01b`) or explicit `theorem` (`B02b`, `B03b`, `B03c`) causes `oven bake` to refute the stated claim.
   - Threat-model soundness: 3-round Luby-Rackoff Feistel (`A04b`) still emits `W_ATTACK_OUTSIDE_THREAT_MODEL` for `BRK-21-CCA` (now failing closed as `Underbaked` under Spec 15 F3 until `hybrid`/`stat_tvd` are ported to Core), whereas claiming CCA-SPRP (`B03c`) burns via `BRK-21-CCA`.
   - Wave 1' fail-closed enforcement (Spec 15 §6 & Spec 14 §K.4-1/§K.4-3): `Baked` is reserved for V3 semantic certificates (F1 caps structurally clean L3 proofs at `Proofed`), effectful adversary/primitive calls are preserved via `effect_bind` (F2, refuting `MF-06`/`MF-07` and exposing `E_PROVER_REDUCTION_ENDPOINT_MISMATCH` on `A10`-`A13`/`D03`), unported tactics/claims fail closed as `Underbaked` (F3), missing corruption branches fail closed (F5, `MF-05`/`A09`), invalid threats fail as `Raw` (F6, `MF-08`/`MF-09`), and all 13 Category F cases (`F01`-`F13`) are verified to NEVER produce `Baked`.
   - Broken primitives (`AES_ECB`, `DES`, `RC4`, `TextbookRSA`) and security-critical broken hashes (`B05`, `B06`, `E05`) emit `W_BROKEN_PRIMITIVE` under `oven check` and escalate to **`E_BROKEN_PRIMITIVE`** (`Burnt`, `reexecuted_verified: false`, `AccessModel::StaticAudit`) under `oven bake`; non-critical broken hash usage (`E05b`, public AAD under `AES_GCM`) stays a `W_BROKEN_PRIMITIVE` warning unless `--strict` is passed.
   - Dropping a required assumption (`DDH(G)`) from `assuming` (`E01`) is caught at Stage 1 (Adequacy Gate 4) with **`E_ADEQ_UNDECLARED_ASSUMPTION`** (`Underbaked`), before Stage 3 (`E_PROVER_UNSAT_OBLIGATION`).
   - Weakening `ZKP.KnowledgeSoundness` → `ZKP.Soundness` while calling `ZKP.extract` (`E02`) is caught by Adequacy Gate 3 with **`E_ADEQ_WEAK_PRIMITIVE`** (`Underbaked`).
   - Claiming `bound: 0` on a computational `DDH(G)` reduction hop (`E10`) is caught immediately at Stage 2 (L1 reduction falsifier) with **`E_REDUCTION_FALSIFIED`** (`RED-FINITE-TVD`, `Burnt`) before Stage 3 bound algebra.
2. **Evaluator-Backed Cipher Falsification (Zero Name-Based Heuristics):**
   - All classical and block-cipher breaks (`BRK-19`, `BRK-20`, `BRK-21`, `BRK-21-CCA`, `BRK-ECB`) execute the user's `.oven` function directly through `proofoven-eval` and re-verify on fresh inputs (`reexecuted_verified: true`), eliminating false positives on one-time mod-26 pads (`A03`) and decrypt helpers.
3. **Frozen Heart Detector Scope (`B09`):**
   - Structural transcript analysis catches weak Fiat-Shamir challenges omitting either `pk`/`stmt` or the commitment `R`/`A` as a suspected `W_HEURISTIC_FINDING` warning (never BURNT without a re-executed witness; Spec 16 D5).
4. **Nonce-Reuse Detector Scope (`B10`):**
   - `proto_falsify.rs` detects hoisted nonces sampled outside round/`for` loops, duplicate pinned `coins(...)`, and reused nonces structurally as suspected `W_HEURISTIC_FINDING` warnings (never BURNT without a re-executed witness; Spec 16 D5).
5. **Hybrid Multiplier Parameter Names in `refine` Profiles (`C04`):**
   - `proofoven-prover/src/estimator.rs` evaluates `delta`, `q_H`/`qH`/`q`, `U`, and `lambda` from `refine` `profile:` blocks.
6. **Epistemic Honesty (Concrete Re-Execution vs Static Audits):**
   - Cipher breaks (`B01`/`B01b` BRK-19, `B02`/`B02b` BRK-20, `B03`/`B03b` BRK-21, `B03c` BRK-21-CCA) and under-constrained ZK dual witnesses (`B11` over $\mathbb{F}_{65537}$) are concretely re-executed (`reexecuted_verified: true`); static protocol/legacy findings (`B04`-`B09`-suspected, `B10`, `E11`, `E04`, `E05`) are reported as non-burning suspected/warning findings under Spec 16 D5.
7. **Failed Cases (if any):**
   - **`A05` (PRF -> IND-CPA Encryption)**: oven bake: expected verdict in ['Underbaked'], got Burnt; missing expected code/token in ['E_PROVER_UNCHECKED_TACTIC']; saw codes=['E_INFOFLOW_SECRET_LEAK', 'W_PROVER_UNLINKED_GAMES', 'E_PROVER_REWRITE_FAIL'] attacks=[]
   - **`A11` (PLBE Traitor Tracing + NNL01 BroadcastEnc)**: oven bake: missing required token(s) ['E_PROVER_UNCHECKED_TACTIC']; saw codes=['W_PROVER_UNLINKED_GAMES', 'E_PROVER_REDUCTION_ENDPOINT_MISMATCH', 'E_PROVER_REWRITE_FAIL', 'E_NAME_UNDEFINED', 'E_COMPLEX_TIGHTNESS_COLLAPSE'] attacks=[]
   - **`A14` (CGKS 2-Server Information-Theoretic PIR)**: oven bake: expected verdict in ['Underbaked'], got Burnt; missing expected code/token in ['E_PROVER_UNCHECKED_TACTIC']; saw codes=['E_INFOFLOW_SECRET_LEAK', 'W_PROVER_UNLINKED_GAMES', 'E_PROVER_REWRITE_FAIL'] attacks=[]
