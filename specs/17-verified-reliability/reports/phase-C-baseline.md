# Phase C Baseline Report — Oracles (`O1`–`O12`) & Labelled Corpus (`A`–`I`)

- **Binary Tested:** Fresh release build of `spec17-verified-reliability` (merged with `main` `94fbba8`, `oven 0.5.2`)
- **Zero Compiler/Lean Code Modified:** Phase C strictly builds independent verification infrastructure under `specs/17-verified-reliability/{oracles,corpus}/` and demonstrates every new test failing before any fix (§7.4).

---

## 1. Empirical Pre-Fix Baseline Summary (`oven 0.5.2` + Lean `4.16.0` + Z3 `5.5.0`)

| Oracle / Suite | Command | Exit | Baseline Result |
|---|---|---:|---|
| **O1 — Regression Manifests** (`121` rows) | `python3 specs/17-verified-reliability/oracles/run_o1.py --expect-baseline-bugs -j 4` | `0` *(baseline)* / `1` *(normal)* | **121 / 121 `BUG`, `0 OK`, `0 ERR`** (`W1: 28`, `W2: 14`, `W3: 16`, `W4: 13`, `W5: 6`, `W6: 18`, `W7: 19`, `W8: 7`) — 100% §7.4 failing-first |
| **O2 — Exact Small-Instance Semantics** | `python3 specs/17-verified-reliability/oracles/o2_small_semantics.py --self-test` | `0` | **29 / 29 PASS** (17 exact `Fraction` analytical checks + 12 `oven roast` differential checks) |
| **O3 — Statistical Advantage / Bias** | `python3 specs/17-verified-reliability/oracles/o3_statistical.py --self-test --check-oven` | `1` | **7 / 7 self-tests PASS**, **2 / 2 live FAILs** catching `DEEP-LAT-11` (`discrete_gauss(0.5)` `TVD = 0.11145`) |
| **O4 — Reference Estimator Differential** | `python3 specs/17-verified-reliability/oracles/o4_differential.py` | `1` | **11 PASS / 11 FAIL** (22 NIST/FIPS/Pollard-rho/broken/edge entries; catches `GNFS`, `ML-DSA`, `GGH`, `LowOrder`, `q`-wrap, `eta`-clamp, `RSA(512,65537)`, `--scheme aes-foo`) |
| **O5 — Metamorphic Invariance & Monotonicity** | `python3 specs/17-verified-reliability/oracles/o5_metamorphic.py` | `1` | **3 / 3 clean controls PASS**, **7 / 7 live violations caught** (`S17-A-08`, `R4-CA-05`, `AUD-QUANT-01`, `R5-SYN-01`, `DEEP-SYN-01`, + 2 monotonicity breaks) |
| **O6 — Verifier Mutation Harness** | `python3 specs/17-verified-reliability/oracles/o6_mutate_verifier.py --self-test` | `0` | **6 / 6 PASS** (isolated temp-workspace mutant apply/verify/revert across 5 Rust/Lean security mutants) |
| **O7 — Property-Based Certificate Fuzzer** | `python3 specs/17-verified-reliability/oracles/o7_cert_fuzzer.py` | `1` | **19 PASS / 8 live FAILs** (BLAKE3 match + 18/18 seeded mutations rejected; catches `S17-A-02`, `DEEP-SLV-01`, `R3-BRG-06/07`, `AUD-COR-42/44`, `R4-PRV-05`, `AUD-CRT-1`) |
| **O8 — Independent Lean 4 Metatheory & Axiom Audit** | `python3 specs/17-verified-reliability/oracles/o8_lean_audit.py` | `1` | **3 PASS / 6 live FAILs** (0 `sorry` in 30 files; catches `S17-A-12`, `R2-LEAN-01`, `R2-LEAN-02`, `R2-LEAN-03`, `AUD-LEAN-01`, `AUD-LEAN-02`) |
| **O9 — Runtime Cryptographic KAT Suite** (`32` KATs) | `python3 specs/17-verified-reliability/oracles/o9_kats.py` | `1` | **12 / 12 positive KATs PASS**, **20 / 20 broken-primitive KATs FAIL** (`ZKP`, `SigmaBullets`, `VDF`, `BLS12_381`, `FROST`, `AdaptorSig`, `ABE`, `IPFE`, `Shamir`, `merkle_root`, `Poseidon2`, `H(-x)==H(x)`, `Ristretto255`, `ElGamal`, `ntt`, `Matrix(GF(2^8))`, `discrete_gauss`, `is_on_curve`) |
| **O12 — Engine Status-Parser & Z3 Sanity** | `python3 specs/17-verified-reliability/oracles/o12_engine_sanity.py` | `0` | **41 / 41 PASS** (36 fail-closed status-parser unit tests across 6 engines + 5 live Z3 5.5.0 sanity checks) |
| **Labelled Corpus (`A`–`I`, 103 cases)** | `python3 specs/17-verified-reliability/corpus/run.py` | `1` | **58 `CERTAIN-ok`**, **20 `CERTAIN-wrong`** (`19` false `PROVED`, `1` false `BURNT`), **25 `UNKNOWN` (`24.3%`)**, **SV-COMP score: `−549`** (100% of Category G + all 103 `.expect.toml` label provenances audited by orchestrator) |

---

## 2. Corpus Category Baseline Breakdown (`103` Clean-Room Cases)

| Category | Cases | `CERTAIN-ok` | `CERTAIN-wrong` | `UNKNOWN` | `UNK %` | SV-COMP Score |
|---|---:|---:|---:|---:|---:|---:|
| **A — Rebranded Clones** | 10 | 8 | 0 | 2 | 20.0% | `+10` |
| **B — Parameter Perturbations** | 14 | 11 | 1 | 2 | 14.3% | `−17` |
| **C — Structural Breaks** | 16 | 4 | 5 | 7 | 43.8% | `−156` |
| **D — Security-Preserving** | 10 | 6 | 1 | 3 | 30.0% | `−4` |
| **E — Proof Perturbations** | 14 | 8 | 4 | 2 | 14.3% | `−120` |
| **F — Assumption Perturbations** | 10 | 7 | 3 | 0 | 0.0% | `−89` |
| **G — Literature Ground Truth** | 17 | 11 | 2 | 4 | 23.5% | `−50` |
| **H — Novel Designs** | 6 | 1 | 2 | 3 | 50.0% | `−62` |
| **I — Engine Stress & Edge** | 6 | 2 | 2 | 2 | 33.3% | `−61` |
| **TOTAL** | **103** | **58** | **20** | **25** | **24.3%** | **`−549`** |
