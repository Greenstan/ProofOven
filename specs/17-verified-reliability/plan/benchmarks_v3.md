# Benchmarking Suite v3 Design (`plan/benchmarks_v3.md`)

> **Schedule:** Built and executed in **Phase F (after Waves W1–W7 land)** per user instruction, before External Gate `G-END`.
> **Goal:** Verify that after all Spec 17 soundness, typing, kernel, and runtime-crypto fixes, ProofOven remains ahead of competing languages and verification tools in **LOC/conciseness, runtime & verification performance, beauty/readability, AND verified soundness** (updating `benchmarks/v2/`, which was last measured on `oven 0.1.0`).

---

## 1. Benchmark Dimensions (Four Honest Axes)

1. **Code Size (Conciseness):** Normalized LOC, raw LOC, normalized chars, and token/boilerplate ratio vs. Python 3 (PyCA `cryptography`), Rust (`--release`), C (`gcc -O3`), Bun/JS, Cryptol, EasyCrypt, Tamarin, ProVerif, CryptoVerif, and Lean 4.
2. **Performance & Memory:** Wall median, wall p95, CPU ms, and peak RSS (MiB) via 1 warmup + 5 measured runs on quiet cores across:
   - Execution: ProofOven VM (`roast`), AOT (`cook --to bin` once hardened or flagged), Python, Rust, C, Bun;
   - Verification: `check`, `test`, `attack`, `estimate`, `bake --certify-lean` (live Lean 4), Tamarin `1.12.0`, ProVerif `2.05`, CryptoVerif.
3. **Beauty & Ergonomics:** Idiomatic readability audit (zero syntactic workarounds, clean mathematical notation, concise scheme/protocol/theorem declarations, and actionable error messages on deliberately perturbed variants).
4. **Soundness-Adjusted Integrity Gate:** Every `v3` workload MUST pass O9 KATs, strict `oven check`, `oven test`, and `oven bake` (zero `i64` silent-wrap shortcuts, zero skipped verification checks).

---

## 2. Planned `benchmarks/v3/` Workload Matrix

- **B1–B9 (Updated Execution & Crypto Workloads from `benchmarks/v2/`):** Classical ciphers, from-scratch FIPS 197 AES-128, AEAD+Hash (AES-GCM + ChaCha20-Poly1305 + SHA-256), Math/P-256/Shamir, Reactive PSI-CA (Ristretto255 RFC 9496!), FIPS 203 ML-KEM-768 (negacyclic NTT!), BLS12-381 (RFC 9380 `_NUL_` DST!) + FROST, PLBE/BroadcastEnc/IPFE, Wesolowski VDF + RSW TLP + Path ORAM — updated to post-Wave-W6/W7 strict types and verified KATs.
- **B10 (Formal Computational Proofs — ProofOven CoreV3/Lean 4 vs. EasyCrypt / CryptoVerif / Lean 4):** ElGamal IND-CPA, PRF-MAC EUF-CMA, Hybrid KEM-DEM, Shamir passive simulation, scheme correctness (`CoreV3Correct`) — comparing LOC, proof-check time, and TCB size.
- **B11 (Symbolic Protocol Verification — ProofOven vs. Raw Tamarin `.spthy` & Raw ProVerif `.pv`):** NSLPK, Unauthenticated DH MitM, Signed DH, TLS 1.3 core, Signal core, Basic Hash unlinkability (`diff`/`choice`) — demonstrating that a single concise `.oven` specification drives BOTH Tamarin & ProVerif with less LOC than writing either tool manually, plus native trace replay.
- **B12 (Compiler & Verifier Throughput Gate):** Full stdlib `verify-artifact` (`KI-02` regression gate, target `< 1000 ms`) and 215-case corpus sweep timing.

**Deliverables (Phase F):** `benchmarks/v3/run_benchmarks_v3.py`, `benchmarks/v3/results.json`, and `benchmarks/v3/RESULTS.md`.
