# ProofOven Benchmarks v3 — Post-Spec-17 Cross-Tool, Soundness & Live Formal Report

> **Generated:** `2027-01-02T06:49:51.759804+00:00`  
> **Git HEAD:** `75b71e8` (`oven 0.5.2`)  
> **Host:** `AMD EPYC 7282 16-Core Processor` (6 vCPUs) · `Linux-6.8.0-163-generic-x86_64-with-glibc2.39`  
> **Live Toolchains:** `oven 0.5.2` · `rustc 1.101.0 (4fe83d837 2026-12-22)` · `gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0` · `Python 3.12.3` (+ PyCA `cryptography`) · `bun 1.5.0` · `Lean (version 4.16.0, x86_64-unknown-linux-gnu, commit 128a1e6b0a82, Release)` · `tamarin-prover 1.12.0` · `Maude 3.5.1` · `Proverif 2.05. Cryptographic protocol verifier, by Bruno Blanchet, Vincent Cheval, and Marc Sylvestre` · `Z3 version 5.5.0 - 64 bit - build hashcode b79f20fc61d045371c3130208c5599d36b771be7`  
> **Soundness-Adjusted Integrity Gate:** **`20/20` `.oven` workloads passed `oven check` + KAT/expected-verdict assertions.**  
> **Methodology:** Executed sequentially on quiet cores via `/usr/bin/time` (`%U`, `%S`, `%M`) + `time.perf_counter()` (1 warmup + 5 measured trials for fast workloads; 3 trials explicitly listed for slow multi-second Lean/Tamarin/ProVerif/audit/mutate gates; 1 trial for the full 1,263-case corpus). Reference C/Python/Rust/JS/Cryptol/EasyCrypt/ProofFrog files are reused from `benchmarks/v2/` directly. All paths are repo-relative.

## Executive Summary (Largest Sweep Point per Workload + v2 vs. v3)

| ID | Workload | Max Sweep | ProofOven LOC (Chars) | v3 Wall (ms) | v2 Wall (ms) | Python Wall (ms) | Rust Wall (ms) | v3 vs Python |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| **B1** | Classical Ciphers (Caesar + Vigenere + 4r Feistel) | `N=5000` | 51 (1757) | 4.81 *(AOT)* | 6.92 | 141.54 | 5.17 | **29.4x faster** |
| **B2** | From-Scratch AES-128 (Full FIPS 197) | `N=500` | 98 (2309) | 4.36 *(AOT)* | 3.53 | 3205.11 | 15.18 | **735.1x faster** |
| **B3** | Modern AEAD + Hash (AES-128-GCM + ChaCha20-Poly1305 + SHA-256) | `N=5000` | 20 (1024) | 573.06 | 133.27 | 614.34 | 55.07 | **1.1x faster** |
| **B4** | Math (CRT/egcd/inv/prime) + P-256 ECC + Shamir (3,5) SS | `N=500` | 16 (528) | 1525.11 | 200.43 | 2280.24 | 1930.56 | **1.5x faster** |
| **B5** | Multi-Round Reactive PSI-CA (Ristretto255 RFC 9496) | `|X|=128, delta=4` | 108 (4140) | 579.86 | 215.57 | 183.31 | 103.90 | 3.16x slower |
| **B6** | NIST FIPS 203 ML-KEM-768 (Negacyclic NTT) | `N=250` | 8 (185) | 150.26 | 184.95 | 3933.21 | 112.92 | **26.2x faster** |
| **B7** | BLS12-381 (RFC 9380 _NUL_ DST) + FROST (t, N) | `signers=20` | 36 (1131) | 150.61 | 113.65 | 11240.41 | 115.13 | **74.6x faster** |
| **B8** | Traitor Tracing (PLBE) + BroadcastEnc (NNL01) + IPFE (ABDP15) | `users=64` | 46 (1871) | 428.32 | 135.60 | 648.66 | 98.61 | **1.5x faster** |
| **B9** | Wesolowski VDF + RSW TLP + Stefanov Path ORAM | `T=4096` | 24 (857) | 77.99 | 20.66 | 38.92 | 8.52 | 2.00x slower |
| **B10** | Formal Computational Proofs (5 V3 Kernels + Live Lean 4) | `6 proofs (rust vs dual Lean 4)` | 31 (765) | 90.35 *(rust pre-filter)* | 243.17 | — | — | — |
| **B11** | Live Symbolic Protocol Verification (Tamarin 1.12.0 & ProVerif 2.05) | `5 .oven (3 engine modes) vs 6 raw specs` | 25 (432) | 2543.49 | — | — | — | — |
| **B12** | Compiler & Verifier Throughput Gates (KI-02 / Audit / Mutate / Corpus) | `Live Verification Gates` | — | 364.19 | — | — | — | — |

## Four-Axis Assessment

1. **Code Size:** Single `.oven` specs drive execution, KATs, formal `CoreV3` Lean 4 proofs, AND both Tamarin `1.12.0` and ProVerif `2.05` models without duplicating protocol code per backend.
2. **Performance & Memory:** Measured directly below with median, p95, CPU ms, peak RSS (MiB), and trial counts. Compared to `v2` (`oven 0.1.0`), VM latency and RSS rose because Spec 17 embeds the 13-module self-hosted `.oven` stdlib and performs stricter runtime validation (`B5` now executes real `enc.keygen()` and domain-bound DLEQ `partial_dec_with_proof` / `verify_partial_dec`).
3. **Beauty & Ergonomics:** Zero `i64` silent-wrap workarounds; `B5` updated to explicit `enc.keygen()` under W7 strict runtime isolation (`benchmarks/v3/b05_psi_ca/b05.oven`); plain ASCII syntax across all workloads.
4. **Soundness-Adjusted Integrity Gate:** `20/20` `.oven` workloads pass strict `oven check` and runtime KATs / expected verification verdicts (no skipped checks, no weakened expectations).

---

## B1: Classical Ciphers (Caesar + Vigenere + 4r Feistel) *(Starter)*

### Code Size (LOC & Characters)

| Tool / Language | Norm LOC | Raw LOC | Norm Chars | Raw Chars |
| :--- | ---: | ---: | ---: | ---: |
| **ProofOven VM (roast)** | 51 | 63 | 1757 | 1983 |
| **ProofOven AOT (cook --to bin)** | 51 | 63 | 1757 | 1983 |
| **Python 3 (pure)** | 51 | 73 | 1856 | 2238 |
| **Rust (release)** | 72 | 86 | 1962 | 2448 |
| **C (gcc -O3)** | 81 | 96 | 2702 | 3218 |
| **Bun (JS)** | 73 | 86 | 2020 | 2294 |
| Cryptol (spec ref) | 41 | 55 | 1653 | 1838 |

### Measurements (`N encryptions`)

| Sweep | Tool | Trials | Wall Med (ms) | Wall p95 (ms) | CPU (ms) | Peak RSS (MiB) | Status |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :---: |
| `N=50` | **ProofOven VM (roast)** | 5 | 80.65 | 81.63 | 70.00 | 30.66 | OK |
| `N=50` | **ProofOven AOT (cook --to bin)** | 5 | 3.59 | 3.79 | 0.00 | 1.88 | OK |
| `N=50` | **Python 3 (pure)** | 5 | 40.49 | 51.88 | 30.00 | 10.62 | OK |
| `N=50` | **Rust (release)** | 5 | 4.10 | 5.15 | 0.00 | 1.88 | OK |
| `N=50` | **C (gcc -O3)** | 5 | 3.18 | 5.14 | 0.00 | 1.25 | OK |
| `N=50` | **Bun (JS)** | 5 | 15.81 | 16.04 | 10.00 | 20.50 | OK |
| `N=250` | **ProofOven VM (roast)** | 5 | 105.29 | 110.32 | 90.00 | 31.04 | OK |
| `N=250` | **ProofOven AOT (cook --to bin)** | 5 | 3.76 | 3.81 | 0.00 | 1.88 | OK |
| `N=250` | **Python 3 (pure)** | 5 | 45.84 | 46.36 | 40.00 | 10.50 | OK |
| `N=250` | **Rust (release)** | 5 | 3.64 | 3.68 | 0.00 | 1.88 | OK |
| `N=250` | **C (gcc -O3)** | 5 | 3.20 | 3.23 | 0.00 | 1.25 | OK |
| `N=250` | **Bun (JS)** | 5 | 18.88 | 19.66 | 20.00 | 23.12 | OK |
| `N=1000` | **ProofOven VM (roast)** | 5 | 193.72 | 197.53 | 180.00 | 30.79 | OK |
| `N=1000` | **ProofOven AOT (cook --to bin)** | 5 | 4.27 | 4.38 | 0.00 | 1.88 | OK |
| `N=1000` | **Python 3 (pure)** | 5 | 69.07 | 69.40 | 60.00 | 10.50 | OK |
| `N=1000` | **Rust (release)** | 5 | 3.83 | 3.88 | 0.00 | 1.88 | OK |
| `N=1000` | **C (gcc -O3)** | 5 | 3.44 | 3.49 | 0.00 | 1.25 | OK |
| `N=1000` | **Bun (JS)** | 5 | 25.11 | 25.92 | 30.00 | 25.75 | OK |
| `N=5000` | **ProofOven VM (roast)** | 5 | 385.66 | 628.77 | 380.00 | 30.79 | OK |
| `N=5000` | **ProofOven AOT (cook --to bin)** | 5 | 4.81 | 7.00 | 0.00 | 1.88 | OK |
| `N=5000` | **Python 3 (pure)** | 5 | 141.54 | 143.10 | 120.00 | 10.62 | OK |
| `N=5000` | **Rust (release)** | 5 | 5.17 | 5.75 | 0.00 | 1.88 | OK |
| `N=5000` | **C (gcc -O3)** | 5 | 3.98 | 4.74 | 0.00 | 1.25 | OK |
| `N=5000` | **Bun (JS)** | 5 | 43.04 | 43.79 | 60.00 | 33.75 | OK |

## B2: From-Scratch AES-128 (Full FIPS 197) *(Symmetric)*

### Code Size (LOC & Characters)

| Tool / Language | Norm LOC | Raw LOC | Norm Chars | Raw Chars |
| :--- | ---: | ---: | ---: | ---: |
| **ProofOven VM (roast)** | 98 | 112 | 2309 | 2778 |
| **ProofOven AOT (cook --to bin)** | 98 | 112 | 2309 | 2778 |
| **Python 3 (pure)** | 87 | 112 | 2332 | 2989 |
| **Rust (release)** | 123 | 135 | 2534 | 3433 |
| **C (gcc -O3)** | 104 | 117 | 3152 | 3837 |
| **Bun (JS)** | 108 | 122 | 2970 | 3404 |
| Cryptol (spec ref) | 57 | 71 | 1960 | 2247 |

### Measurements (`N blocks`)

| Sweep | Tool | Trials | Wall Med (ms) | Wall p95 (ms) | CPU (ms) | Peak RSS (MiB) | Status |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :---: |
| `N=5` | **ProofOven VM (roast)** | 5 | 131.02 | 174.62 | 120.00 | 30.75 | OK |
| `N=5` | **ProofOven AOT (cook --to bin)** | 5 | 3.62 | 3.78 | 0.00 | 2.00 | OK |
| `N=5` | **Python 3 (pure)** | 5 | 80.55 | 83.31 | 70.00 | 10.75 | OK |
| `N=5` | **Rust (release)** | 5 | 3.83 | 3.88 | 0.00 | 1.88 | OK |
| `N=5` | **C (gcc -O3)** | 5 | 3.31 | 3.42 | 0.00 | 1.25 | OK |
| `N=5` | **Bun (JS)** | 5 | 17.42 | 18.18 | 10.00 | 21.88 | OK |
| `N=25` | **ProofOven VM (roast)** | 5 | 276.27 | 294.46 | 270.00 | 30.75 | OK |
| `N=25` | **ProofOven AOT (cook --to bin)** | 5 | 3.78 | 3.81 | 0.00 | 2.00 | OK |
| `N=25` | **Python 3 (pure)** | 5 | 242.73 | 243.91 | 230.00 | 10.75 | OK |
| `N=25` | **Rust (release)** | 5 | 5.00 | 5.18 | 0.00 | 1.88 | OK |
| `N=25` | **C (gcc -O3)** | 5 | 4.29 | 4.34 | 0.00 | 1.25 | OK |
| `N=25` | **Bun (JS)** | 5 | 20.58 | 27.74 | 20.00 | 23.00 | OK |
| `N=100` | **ProofOven VM (roast)** | 5 | 869.97 | 875.72 | 860.00 | 30.78 | OK |
| `N=100` | **ProofOven AOT (cook --to bin)** | 5 | 3.82 | 3.88 | 0.00 | 2.00 | OK |
| `N=100` | **Python 3 (pure)** | 5 | 864.47 | 870.25 | 850.00 | 10.75 | OK |
| `N=100` | **Rust (release)** | 5 | 8.05 | 8.24 | 0.00 | 1.88 | OK |
| `N=100` | **C (gcc -O3)** | 5 | 6.44 | 6.56 | 0.00 | 1.25 | OK |
| `N=100` | **Bun (JS)** | 5 | 49.04 | 53.30 | 60.00 | 24.50 | OK |
| `N=500` | **ProofOven VM (roast)** | 5 | 3072.04 | 3102.61 | 3060.00 | 30.63 | OK |
| `N=500` | **ProofOven AOT (cook --to bin)** | 5 | 4.36 | 4.95 | 0.00 | 1.88 | OK |
| `N=500` | **Python 3 (pure)** | 5 | 3205.11 | 3287.95 | 3190.00 | 10.75 | OK |
| `N=500` | **Rust (release)** | 5 | 15.18 | 29.00 | 10.00 | 1.88 | OK |
| `N=500` | **C (gcc -O3)** | 5 | 21.15 | 23.59 | 10.00 | 1.25 | OK |
| `N=500` | **Bun (JS)** | 5 | 160.69 | 165.18 | 170.00 | 26.25 | OK |

## B3: Modern AEAD + Hash (AES-128-GCM + ChaCha20-Poly1305 + SHA-256) *(Modern Stdlib)*

### Code Size (LOC & Characters)

| Tool / Language | Norm LOC | Raw LOC | Norm Chars | Raw Chars |
| :--- | ---: | ---: | ---: | ---: |
| **ProofOven VM (stdlib)** | 20 | 25 | 1024 | 1154 |
| **Python 3 (PyCA cryptography)** | 29 | 39 | 1203 | 1472 |
| **Rust (release)** | 285 | 322 | 10359 | 12190 |
| **Bun (node:crypto + JS)** | 117 | 138 | 4733 | 5166 |

### Measurements (`N rounds`)

| Sweep | Tool | Trials | Wall Med (ms) | Wall p95 (ms) | CPU (ms) | Peak RSS (MiB) | Status |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :---: |
| `N=100` | **ProofOven VM (stdlib)** | 5 | 86.05 | 88.95 | 70.00 | 31.89 | OK |
| `N=100` | **Python 3 (PyCA cryptography)** | 5 | 172.06 | 180.78 | 160.00 | 23.62 | OK |
| `N=100` | **Rust (release)** | 5 | 4.70 | 4.83 | 0.00 | 2.00 | OK |
| `N=100` | **Bun (node:crypto + JS)** | 5 | 38.57 | 39.03 | 50.00 | 31.62 | OK |
| `N=500` | **ProofOven VM (stdlib)** | 5 | 125.77 | 128.23 | 110.00 | 32.14 | OK |
| `N=500` | **Python 3 (PyCA cryptography)** | 5 | 211.39 | 214.44 | 200.00 | 23.62 | OK |
| `N=500` | **Rust (release)** | 5 | 9.07 | 9.35 | 0.00 | 2.00 | OK |
| `N=500` | **Bun (node:crypto + JS)** | 5 | 70.27 | 73.26 | 100.00 | 37.88 | OK |
| `N=2000` | **ProofOven VM (stdlib)** | 5 | 276.30 | 276.59 | 270.00 | 32.02 | OK |
| `N=2000` | **Python 3 (PyCA cryptography)** | 5 | 294.90 | 348.11 | 280.00 | 23.62 | OK |
| `N=2000` | **Rust (release)** | 5 | 14.29 | 14.33 | 10.00 | 2.00 | OK |
| `N=2000` | **Bun (node:crypto + JS)** | 5 | 103.97 | 154.46 | 160.00 | 40.88 | OK |
| `N=5000` | **ProofOven VM (stdlib)** | 5 | 573.06 | 573.98 | 560.00 | 31.89 | OK |
| `N=5000` | **Python 3 (PyCA cryptography)** | 5 | 614.34 | 659.03 | 600.00 | 23.62 | OK |
| `N=5000` | **Rust (release)** | 5 | 55.07 | 63.04 | 50.00 | 2.00 | OK |
| `N=5000` | **Bun (node:crypto + JS)** | 5 | 321.70 | 327.22 | 410.00 | 41.62 | OK |

## B4: Math (CRT/egcd/inv/prime) + P-256 ECC + Shamir (3,5) SS *(Math & ECC)*

### Code Size (LOC & Characters)

| Tool / Language | Norm LOC | Raw LOC | Norm Chars | Raw Chars |
| :--- | ---: | ---: | ---: | ---: |
| **ProofOven VM (stdlib)** | 16 | 19 | 528 | 651 |
| **Python 3 (pure)** | 112 | 134 | 2873 | 3733 |
| **Rust (num-bigint release)** | 145 | 157 | 4751 | 5777 |
| **Bun (BigInt JS)** | 161 | 177 | 3973 | 4613 |

### Measurements (`N iterations`)

| Sweep | Tool | Trials | Wall Med (ms) | Wall p95 (ms) | CPU (ms) | Peak RSS (MiB) | Status |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :---: |
| `N=10` | **ProofOven VM (stdlib)** | 5 | 112.35 | 113.47 | 100.00 | 33.27 | OK |
| `N=10` | **Python 3 (pure)** | 5 | 118.52 | 121.40 | 110.00 | 15.12 | OK |
| `N=10` | **Rust (num-bigint release)** | 5 | 62.87 | 78.16 | 50.00 | 2.50 | OK |
| `N=10` | **Bun (BigInt JS)** | 5 | 69.42 | 73.54 | 80.00 | 32.50 | OK |
| `N=50` | **ProofOven VM (stdlib)** | 5 | 263.29 | 294.57 | 250.00 | 33.14 | OK |
| `N=50` | **Python 3 (pure)** | 5 | 367.17 | 400.96 | 350.00 | 15.25 | OK |
| `N=50` | **Rust (num-bigint release)** | 5 | 262.33 | 274.04 | 250.00 | 2.50 | OK |
| `N=50` | **Bun (BigInt JS)** | 5 | 201.76 | 210.09 | 230.00 | 36.25 | OK |
| `N=200` | **ProofOven VM (stdlib)** | 5 | 766.92 | 808.60 | 760.00 | 33.39 | OK |
| `N=200` | **Python 3 (pure)** | 5 | 739.25 | 1316.26 | 720.00 | 15.12 | OK |
| `N=200` | **Rust (num-bigint release)** | 5 | 654.22 | 1147.25 | 640.00 | 2.62 | OK |
| `N=200` | **Bun (BigInt JS)** | 5 | 425.52 | 638.72 | 470.00 | 37.62 | OK |
| `N=500` | **ProofOven VM (stdlib)** | 5 | 1525.11 | 1648.24 | 1510.00 | 33.39 | OK |
| `N=500` | **Python 3 (pure)** | 5 | 2280.24 | 2615.90 | 2270.00 | 15.12 | OK |
| `N=500` | **Rust (num-bigint release)** | 5 | 1930.56 | 2363.11 | 1920.00 | 2.62 | OK |
| `N=500` | **Bun (BigInt JS)** | 5 | 1443.13 | 1445.56 | 1590.00 | 41.45 | OK |

## B5: Multi-Round Reactive PSI-CA (Ristretto255 RFC 9496) *(Reactive MPC)*

### Code Size (LOC & Characters)

| Tool / Language | Norm LOC | Raw LOC | Norm Chars | Raw Chars |
| :--- | ---: | ---: | ---: | ---: |
| **ProofOven (roast)** | 108 | 127 | 4140 | 4730 |
| **Python 3 (PyCA X25519)** | 38 | 52 | 1725 | 2037 |
| **Rust (X25519 release)** | 236 | 271 | 6769 | 9065 |
| EasyCrypt (spec ref) | 90 | 101 | 2235 | 2658 |
| ProVerif (spec ref) | 53 | 63 | 1927 | 2141 |
| ProofFrog (spec ref) | 100 | 117 | 2258 | 2957 |

### Measurements (`(|X|, delta)`)

| Sweep | Tool | Trials | Wall Med (ms) | Wall p95 (ms) | CPU (ms) | Peak RSS (MiB) | Status |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :---: |
| `|X|=8, delta=1` | **ProofOven (roast)** | 5 | 106.75 | 107.43 | 90.00 | 36.03 | OK |
| `|X|=8, delta=1` | **Python 3 (PyCA X25519)** | 5 | 165.11 | 167.40 | 150.00 | 23.50 | OK |
| `|X|=8, delta=1` | **Rust (X25519 release)** | 5 | 7.81 | 7.95 | 0.00 | 2.00 | OK |
| `|X|=32, delta=2` | **ProofOven (roast)** | 5 | 173.60 | 174.52 | 160.00 | 39.66 | OK |
| `|X|=32, delta=2` | **Python 3 (PyCA X25519)** | 5 | 177.38 | 182.08 | 160.00 | 23.61 | OK |
| `|X|=32, delta=2` | **Rust (X25519 release)** | 5 | 28.12 | 28.36 | 20.00 | 2.12 | OK |
| `|X|=64, delta=2` | **ProofOven (roast)** | 5 | 243.05 | 246.21 | 230.00 | 43.72 | OK |
| `|X|=64, delta=2` | **Python 3 (PyCA X25519)** | 5 | 204.05 | 205.18 | 190.00 | 23.62 | OK |
| `|X|=64, delta=2` | **Rust (X25519 release)** | 5 | 60.69 | 63.46 | 50.00 | 2.12 | OK |
| `|X|=128, delta=4` | **ProofOven (roast)** | 5 | 579.86 | 772.06 | 570.00 | 59.28 | OK |
| `|X|=128, delta=4` | **Python 3 (PyCA X25519)** | 5 | 183.31 | 244.22 | 170.00 | 23.69 | OK |
| `|X|=128, delta=4` | **Rust (X25519 release)** | 5 | 103.90 | 115.26 | 90.00 | 2.12 | OK |

## B6: NIST FIPS 203 ML-KEM-768 (Negacyclic NTT) *(Post-Quantum)*

### Code Size (LOC & Characters)

| Tool / Language | Norm LOC | Raw LOC | Norm Chars | Raw Chars |
| :--- | ---: | ---: | ---: | ---: |
| **ProofOven VM (MLKEM-768)** | 8 | 13 | 185 | 339 |
| **Python 3 (pure FIPS 203)** | 200 | 249 | 6118 | 7349 |
| **Rust (release FIPS 203)** | 456 | 503 | 11378 | 14923 |
| EasyCrypt/Jasmin (spec ref) | 117 | 130 | 2980 | 3481 |

### Measurements (`N KEM round-trips`)

| Sweep | Tool | Trials | Wall Med (ms) | Wall p95 (ms) | CPU (ms) | Peak RSS (MiB) | Status |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :---: |
| `N=5` | **ProofOven VM (MLKEM-768)** | 5 | 50.59 | 55.44 | 40.00 | 31.72 | OK |
| `N=5` | **Python 3 (pure FIPS 203)** | 5 | 105.10 | 126.89 | 100.00 | 15.12 | OK |
| `N=5` | **Rust (release FIPS 203)** | 5 | 5.52 | 6.55 | 0.00 | 2.12 | OK |
| `N=25` | **ProofOven VM (MLKEM-768)** | 5 | 74.03 | 94.86 | 50.00 | 31.47 | OK |
| `N=25` | **Python 3 (pure FIPS 203)** | 5 | 528.43 | 612.35 | 520.00 | 15.12 | OK |
| `N=25` | **Rust (release FIPS 203)** | 5 | 14.09 | 18.13 | 10.00 | 2.12 | OK |
| `N=100` | **ProofOven VM (MLKEM-768)** | 5 | 89.88 | 91.74 | 80.00 | 31.81 | OK |
| `N=100` | **Python 3 (pure FIPS 203)** | 5 | 1612.37 | 2160.40 | 1600.00 | 15.25 | OK |
| `N=100` | **Rust (release FIPS 203)** | 5 | 48.09 | 48.31 | 40.00 | 2.12 | OK |
| `N=250` | **ProofOven VM (MLKEM-768)** | 5 | 150.26 | 209.14 | 140.00 | 31.59 | OK |
| `N=250` | **Python 3 (pure FIPS 203)** | 5 | 3933.21 | 4854.78 | 3920.00 | 15.12 | OK |
| `N=250` | **Rust (release FIPS 203)** | 5 | 112.92 | 228.67 | 100.00 | 2.12 | OK |

## B7: BLS12-381 (RFC 9380 _NUL_ DST) + FROST (t, N) *(Pairings & Threshold)*

### Code Size (LOC & Characters)

| Tool / Language | Norm LOC | Raw LOC | Norm Chars | Raw Chars |
| :--- | ---: | ---: | ---: | ---: |
| **ProofOven VM (BLS+FROST)** | 36 | 48 | 1131 | 1507 |
| **Python 3 (ref)** | 160 | 217 | 5483 | 7505 |
| **Rust (ark-bls12-381 release)** | 134 | 152 | 3683 | 4876 |
| EasyCrypt (spec ref) | 75 | 87 | 1971 | 2328 |

### Measurements (`N signers`)

| Sweep | Tool | Trials | Wall Med (ms) | Wall p95 (ms) | CPU (ms) | Peak RSS (MiB) | Status |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :---: |
| `signers=3` | **ProofOven VM (BLS+FROST)** | 5 | 77.03 | 78.35 | 60.00 | 36.33 | OK |
| `signers=3` | **Python 3 (ref)** | 5 | 1323.07 | 1984.87 | 1310.00 | 14.75 | OK |
| `signers=3` | **Rust (ark-bls12-381 release)** | 5 | 26.56 | 51.58 | 20.00 | 2.75 | OK |
| `signers=5` | **ProofOven VM (BLS+FROST)** | 5 | 84.38 | 143.20 | 80.00 | 36.33 | OK |
| `signers=5` | **Python 3 (ref)** | 5 | 2384.02 | 2776.49 | 2370.00 | 14.75 | OK |
| `signers=5` | **Rust (ark-bls12-381 release)** | 5 | 62.98 | 72.93 | 50.00 | 2.75 | OK |
| `signers=10` | **ProofOven VM (BLS+FROST)** | 5 | 118.79 | 141.85 | 100.00 | 36.33 | OK |
| `signers=10` | **Python 3 (ref)** | 5 | 3505.42 | 4456.74 | 3490.00 | 14.75 | OK |
| `signers=10` | **Rust (ark-bls12-381 release)** | 5 | 51.71 | 52.19 | 40.00 | 2.75 | OK |
| `signers=20` | **ProofOven VM (BLS+FROST)** | 5 | 150.61 | 153.59 | 140.00 | 36.46 | OK |
| `signers=20` | **Python 3 (ref)** | 5 | 11240.41 | 11940.39 | 11220.00 | 14.75 | OK |
| `signers=20` | **Rust (ark-bls12-381 release)** | 5 | 115.13 | 128.92 | 110.00 | 2.75 | OK |

## B8: Traitor Tracing (PLBE) + BroadcastEnc (NNL01) + IPFE (ABDP15) *(Frontier Research)*

### Code Size (LOC & Characters)

| Tool / Language | Norm LOC | Raw LOC | Norm Chars | Raw Chars |
| :--- | ---: | ---: | ---: | ---: |
| **ProofOven VM (std.adv)** | 46 | 61 | 1871 | 2318 |
| **Python 3 (pure ref)** | 209 | 278 | 7905 | 10218 |
| **Rust (arkworks release)** | 255 | 284 | 7827 | 10067 |
| ProofFrog (spec ref) | 84 | 105 | 1541 | 2171 |

### Measurements (`N users`)

| Sweep | Tool | Trials | Wall Med (ms) | Wall p95 (ms) | CPU (ms) | Peak RSS (MiB) | Status |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :---: |
| `users=8` | **ProofOven VM (std.adv)** | 5 | 143.98 | 146.87 | 120.00 | 39.66 | OK |
| `users=8` | **Python 3 (pure ref)** | 5 | 153.38 | 170.15 | 140.00 | 15.25 | OK |
| `users=8` | **Rust (arkworks release)** | 5 | 29.31 | 30.75 | 20.00 | 2.75 | OK |
| `users=16` | **ProofOven VM (std.adv)** | 5 | 159.05 | 181.29 | 140.00 | 39.78 | OK |
| `users=16` | **Python 3 (pure ref)** | 5 | 257.38 | 260.62 | 240.00 | 15.25 | OK |
| `users=16` | **Rust (arkworks release)** | 5 | 45.05 | 45.98 | 40.00 | 2.75 | OK |
| `users=32` | **ProofOven VM (std.adv)** | 5 | 244.12 | 253.54 | 230.00 | 40.41 | OK |
| `users=32` | **Python 3 (pure ref)** | 5 | 349.92 | 425.73 | 340.00 | 15.25 | OK |
| `users=32` | **Rust (arkworks release)** | 5 | 72.26 | 76.25 | 60.00 | 2.75 | OK |
| `users=64` | **ProofOven VM (std.adv)** | 5 | 428.32 | 459.32 | 410.00 | 43.03 | OK |
| `users=64` | **Python 3 (pure ref)** | 5 | 648.66 | 709.63 | 640.00 | 15.25 | OK |
| `users=64` | **Rust (arkworks release)** | 5 | 98.61 | 140.46 | 90.00 | 2.75 | OK |

## B9: Wesolowski VDF + RSW TLP + Stefanov Path ORAM *(Exotic Timed & ORAM)*

### Code Size (LOC & Characters)

| Tool / Language | Norm LOC | Raw LOC | Norm Chars | Raw Chars |
| :--- | ---: | ---: | ---: | ---: |
| **ProofOven VM (std.adv)** | 24 | 36 | 857 | 1300 |
| **Python 3 (pure)** | 162 | 201 | 4802 | 6222 |
| **Rust (num-bigint release)** | 231 | 256 | 5764 | 7828 |
| **C (gcc -O3)** | 225 | 264 | 5895 | 7755 |

### Measurements (`Delay T squarings`)

| Sweep | Tool | Trials | Wall Med (ms) | Wall p95 (ms) | CPU (ms) | Peak RSS (MiB) | Status |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :---: |
| `T=64` | **ProofOven VM (std.adv)** | 5 | 103.80 | 110.67 | 90.00 | 38.17 | OK |
| `T=64` | **Python 3 (pure)** | 5 | 52.07 | 57.39 | 40.00 | 15.00 | OK |
| `T=64` | **Rust (num-bigint release)** | 5 | 3.91 | 4.37 | 0.00 | 2.62 | OK |
| `T=64` | **C (gcc -O3)** | 5 | 6.91 | 7.14 | 0.00 | 1.25 | OK |
| `T=256` | **ProofOven VM (std.adv)** | 5 | 103.74 | 113.11 | 70.00 | 38.30 | OK |
| `T=256` | **Python 3 (pure)** | 5 | 38.22 | 43.72 | 20.00 | 15.00 | OK |
| `T=256` | **Rust (num-bigint release)** | 5 | 3.33 | 5.23 | 0.00 | 2.62 | OK |
| `T=256` | **C (gcc -O3)** | 5 | 7.21 | 8.11 | 0.00 | 1.25 | OK |
| `T=1024` | **ProofOven VM (std.adv)** | 5 | 81.25 | 82.47 | 70.00 | 37.92 | OK |
| `T=1024` | **Python 3 (pure)** | 5 | 34.45 | 40.81 | 20.00 | 15.12 | OK |
| `T=1024` | **Rust (num-bigint release)** | 5 | 4.62 | 4.68 | 0.00 | 2.62 | OK |
| `T=1024` | **C (gcc -O3)** | 5 | 13.49 | 13.52 | 10.00 | 1.25 | OK |
| `T=4096` | **ProofOven VM (std.adv)** | 5 | 77.99 | 92.22 | 60.00 | 38.04 | OK |
| `T=4096` | **Python 3 (pure)** | 5 | 38.92 | 41.72 | 20.00 | 15.12 | OK |
| `T=4096` | **Rust (num-bigint release)** | 5 | 8.52 | 9.11 | 0.00 | 2.62 | OK |
| `T=4096` | **C (gcc -O3)** | 5 | 48.02 | 48.31 | 40.00 | 1.25 | OK |

## B10: Formal Computational Proofs (5 V3 Kernels + Live Lean 4) *(Formal Computational)*

### Code Size (LOC & Characters)

| Tool / Language | Norm LOC | Raw LOC | Norm Chars | Raw Chars |
| :--- | ---: | ---: | ---: | ---: |
| **ElGamal IND-CPA (CoreV3) [--certify-rust]** | 31 | 37 | 765 | 996 |
| **ElGamal IND-CPA (CoreV3) [--certify-both, live Lean 4]** | 31 | 37 | 765 | 996 |
| **PRF-MAC EUF-CMA (CoreV3Mac) [--certify-rust]** | 32 | 38 | 765 | 990 |
| **PRF-MAC EUF-CMA (CoreV3Mac) [--certify-both, live Lean 4]** | 32 | 38 | 765 | 990 |
| **OTP Simulation (CoreV3Sim) [--certify-rust]** | 34 | 43 | 728 | 994 |
| **OTP Simulation (CoreV3Sim) [--certify-both, live Lean 4]** | 34 | 43 | 728 | 994 |
| **Shamir 2-of-3 Sim (CoreV3Sim) [--certify-rust]** | 42 | 52 | 878 | 1223 |
| **Shamir 2-of-3 Sim (CoreV3Sim) [--certify-both, live Lean 4]** | 42 | 52 | 878 | 1223 |
| **Hybrid KEM-DEM (CoreV3Hybrid) [--certify-rust]** | 52 | 62 | 1276 | 1713 |
| **Hybrid KEM-DEM (CoreV3Hybrid) [--certify-both, live Lean 4]** | 52 | 62 | 1276 | 1713 |
| **XorOtp Correctness (CoreV3Correct) [--certify-rust]** | 9 | 13 | 289 | 398 |
| **XorOtp Correctness (CoreV3Correct) [--certify-both, live Lean 4]** | 9 | 13 | 289 | 398 |
| **Lean 4.16.0 Direct (exported CoreV3 .v3.lean)** | 79 | 85 | 2760 | 3071 |
| EasyCrypt (spec ref) | 88 | 102 | 2095 | 2516 |
| Lean 4 direct v2 (ref, rejected under Spec 17) | 162 | 186 | 5681 | 6249 |

### Measurements (`V3 Cert Suite`)

| Sweep | Tool | Trials | Wall Med (ms) | Wall p95 (ms) | CPU (ms) | Peak RSS (MiB) | Status |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :---: |
| `6 proofs (rust vs dual Lean 4)` | **ElGamal IND-CPA (CoreV3) [--certify-rust]** | 5 | 90.35 | 92.00 | 80.00 | 43.93 | OK |
| `6 proofs (rust vs dual Lean 4)` | **ElGamal IND-CPA (CoreV3) [--certify-both, live Lean 4]** | 3 | 1961.75 | 1967.35 | 1970.00 | 270.48 | OK |
| `6 proofs (rust vs dual Lean 4)` | **PRF-MAC EUF-CMA (CoreV3Mac) [--certify-rust]** | 5 | 210.26 | 211.51 | 200.00 | 44.43 | OK |
| `6 proofs (rust vs dual Lean 4)` | **PRF-MAC EUF-CMA (CoreV3Mac) [--certify-both, live Lean 4]** | 3 | 762.96 | 765.78 | 780.00 | 221.54 | OK |
| `6 proofs (rust vs dual Lean 4)` | **OTP Simulation (CoreV3Sim) [--certify-rust]** | 5 | 75.62 | 76.76 | 70.00 | 37.64 | OK |
| `6 proofs (rust vs dual Lean 4)` | **OTP Simulation (CoreV3Sim) [--certify-both, live Lean 4]** | 3 | 677.83 | 679.23 | 680.00 | 220.48 | OK |
| `6 proofs (rust vs dual Lean 4)` | **Shamir 2-of-3 Sim (CoreV3Sim) [--certify-rust]** | 5 | 75.81 | 76.66 | 70.00 | 37.65 | OK |
| `6 proofs (rust vs dual Lean 4)` | **Shamir 2-of-3 Sim (CoreV3Sim) [--certify-both, live Lean 4]** | 3 | 730.71 | 735.24 | 730.00 | 221.54 | OK |
| `6 proofs (rust vs dual Lean 4)` | **Hybrid KEM-DEM (CoreV3Hybrid) [--certify-rust]** | 5 | 91.25 | 92.41 | 80.00 | 43.66 | OK |
| `6 proofs (rust vs dual Lean 4)` | **Hybrid KEM-DEM (CoreV3Hybrid) [--certify-both, live Lean 4]** | 3 | 652.22 | 654.68 | 660.00 | 210.88 | OK |
| `6 proofs (rust vs dual Lean 4)` | **XorOtp Correctness (CoreV3Correct) [--certify-rust]** | 5 | 207.77 | 210.47 | 200.00 | 41.61 | OK |
| `6 proofs (rust vs dual Lean 4)` | **XorOtp Correctness (CoreV3Correct) [--certify-both, live Lean 4]** | 3 | 1167.94 | 1171.97 | 1180.00 | 248.30 | OK |
| `6 proofs (rust vs dual Lean 4)` | **Lean 4.16.0 Direct (exported CoreV3 .v3.lean)** | 3 | 1558.42 | 1871.64 | 1560.00 | 270.45 | OK |

> **Note:** The Executive Summary reports the `--certify-rust` pre-filter median (`90.35 ms`); live Lean 4 `--certify-both` spans `652.22–1,961.75 ms`. Historical `v2`'s unlinked V1 `b10_lean_cert.lean` is now rejected as false by Spec 17's hardened Lean kernel.

## B11: Live Symbolic Protocol Verification (Tamarin 1.12.0 & ProVerif 2.05) *(Symbolic Live)*

### Code Size (LOC & Characters)

| Tool / Language | Norm LOC | Raw LOC | Norm Chars | Raw Chars |
| :--- | ---: | ---: | ---: | ---: |
| **ProofOven NSLPK fixed (tamarin)** | 25 | 31 | 432 | 865 |
| **ProofOven NSLPK fixed (proverif)** | 25 | 31 | 432 | 865 |
| **ProofOven NSLPK fixed (both+shadow)** | 25 | 31 | 432 | 865 |
| **ProofOven NSPK no Lowe (tamarin)** | 25 | 31 | 427 | 823 |
| **ProofOven NSPK no Lowe (proverif)** | 25 | 31 | 427 | 823 |
| **ProofOven NSPK no Lowe (both+shadow)** | 25 | 31 | 427 | 823 |
| **ProofOven Unauth DH MitM (tamarin)** | 23 | 28 | 293 | 625 |
| **ProofOven Unauth DH MitM (proverif)** | 23 | 28 | 293 | 625 |
| **ProofOven Unauth DH MitM (both+shadow)** | 23 | 28 | 293 | 625 |
| **ProofOven Missing replay guard (tamarin)** | 14 | 19 | 272 | 614 |
| **ProofOven Missing replay guard (proverif)** | 14 | 19 | 272 | 614 |
| **ProofOven Missing replay guard (both+shadow)** | 14 | 19 | 272 | 614 |
| **ProofOven KRACK WPA2 nonce reset (tamarin)** | 28 | 36 | 530 | 1057 |
| **ProofOven KRACK WPA2 nonce reset (proverif)** | 28 | 36 | 530 | 1057 |
| **ProofOven KRACK WPA2 nonce reset (both+shadow)** | 28 | 36 | 530 | 1057 |
| **Standalone Tamarin NSLPK fixed (.spthy)** | 34 | 42 | 1093 | 1181 |
| **Standalone Tamarin NSPK no Lowe (.spthy)** | 31 | 38 | 943 | 1023 |
| **Standalone Tamarin Unauth DH (.spthy)** | 18 | 22 | 323 | 365 |
| **Standalone ProVerif NSLPK fixed (.pv)** | 33 | 36 | 1151 | 1221 |
| **Standalone ProVerif NSPK no Lowe (.pv)** | 26 | 29 | 904 | 963 |
| **Standalone ProVerif Unauth DH (.pv)** | 20 | 23 | 510 | 547 |
| Tamarin multi-proto ref (v2) | 61 | 85 | 2283 | 2765 |
| ProVerif multi-proto ref (v2) | 83 | 98 | 2695 | 2975 |

### Measurements (`Protocol Suite`)

| Sweep | Tool | Trials | Wall Med (ms) | Wall p95 (ms) | CPU (ms) | Peak RSS (MiB) | Status |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :---: |
| `5 .oven (3 engine modes) vs 6 raw specs` | **ProofOven NSLPK fixed (tamarin)** | 3 | 2543.49 | 2607.14 | 6330.00 | 93.21 | OK |
| `5 .oven (3 engine modes) vs 6 raw specs` | **ProofOven NSLPK fixed (proverif)** | 3 | 216.85 | 217.00 | 160.00 | 31.88 | OK |
| `5 .oven (3 engine modes) vs 6 raw specs` | **ProofOven NSLPK fixed (both+shadow)** | 3 | 2654.58 | 2655.17 | 6340.00 | 92.83 | OK |
| `5 .oven (3 engine modes) vs 6 raw specs` | **ProofOven NSPK no Lowe (tamarin)** | 3 | 3143.32 | 3248.54 | 8200.00 | 100.08 | OK |
| `5 .oven (3 engine modes) vs 6 raw specs` | **ProofOven NSPK no Lowe (proverif)** | 3 | 221.17 | 225.87 | 180.00 | 32.38 | OK |
| `5 .oven (3 engine modes) vs 6 raw specs` | **ProofOven NSPK no Lowe (both+shadow)** | 3 | 3426.23 | 3547.34 | 8310.00 | 100.38 | OK |
| `5 .oven (3 engine modes) vs 6 raw specs` | **ProofOven Unauth DH MitM (tamarin)** | 3 | 842.90 | 843.36 | 1200.00 | 55.00 | OK |
| `5 .oven (3 engine modes) vs 6 raw specs` | **ProofOven Unauth DH MitM (proverif)** | 3 | 156.14 | 156.71 | 100.00 | 32.50 | OK |
| `5 .oven (3 engine modes) vs 6 raw specs` | **ProofOven Unauth DH MitM (both+shadow)** | 3 | 924.84 | 928.31 | 1260.00 | 55.50 | OK |
| `5 .oven (3 engine modes) vs 6 raw specs` | **ProofOven Missing replay guard (tamarin)** | 3 | 782.17 | 802.09 | 1210.00 | 56.38 | OK |
| `5 .oven (3 engine modes) vs 6 raw specs` | **ProofOven Missing replay guard (proverif)** | 3 | 156.96 | 157.40 | 100.00 | 32.11 | OK |
| `5 .oven (3 engine modes) vs 6 raw specs` | **ProofOven Missing replay guard (both+shadow)** | 3 | 868.74 | 889.28 | 1260.00 | 56.50 | OK |
| `5 .oven (3 engine modes) vs 6 raw specs` | **ProofOven KRACK WPA2 nonce reset (tamarin)** | 3 | 1169.68 | 1170.98 | 1910.00 | 57.38 | OK |
| `5 .oven (3 engine modes) vs 6 raw specs` | **ProofOven KRACK WPA2 nonce reset (proverif)** | 3 | 94.09 | 95.17 | 70.00 | 32.02 | OK |
| `5 .oven (3 engine modes) vs 6 raw specs` | **ProofOven KRACK WPA2 nonce reset (both+shadow)** | 3 | 1209.60 | 1228.40 | 1940.00 | 57.25 | OK |
| `5 .oven (3 engine modes) vs 6 raw specs` | **Standalone Tamarin NSLPK fixed (.spthy)** | 3 | 2574.71 | 2582.21 | 6200.00 | 84.18 | OK |
| `5 .oven (3 engine modes) vs 6 raw specs` | **Standalone Tamarin NSPK no Lowe (.spthy)** | 3 | 3139.43 | 3142.95 | 7170.00 | 87.97 | OK |
| `5 .oven (3 engine modes) vs 6 raw specs` | **Standalone Tamarin Unauth DH (.spthy)** | 3 | 1735.44 | 1745.23 | 820.00 | 55.38 | OK |
| `5 .oven (3 engine modes) vs 6 raw specs` | **Standalone ProVerif NSLPK fixed (.pv)** | 3 | 17.81 | 17.96 | 0.00 | 9.50 | OK |
| `5 .oven (3 engine modes) vs 6 raw specs` | **Standalone ProVerif NSPK no Lowe (.pv)** | 3 | 14.86 | 14.95 | 0.00 | 9.50 | OK |
| `5 .oven (3 engine modes) vs 6 raw specs` | **Standalone ProVerif Unauth DH (.pv)** | 3 | 12.80 | 12.85 | 0.00 | 9.12 | OK |

> **Note:** `OK` in `B11` indicates the engine matched its expected verdict/exit code. Under ProVerif alone, `KRACK WPA2 nonce reset` returned `rc=2 INCONCLUSIVE` (while `tamarin` and `both+shadow` returned `rc=5 BURNT`).

## B12: Compiler & Verifier Throughput Gates (KI-02 / Audit / Mutate / Corpus) *(Throughput Gates)*

### Measurements (`Gate`)

| Sweep | Tool | Trials | Wall Med (ms) | Wall p95 (ms) | CPU (ms) | Peak RSS (MiB) | Status |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :---: |
| `Live Verification Gates` | **KI-02 verify-artifact (stdlib, <1000ms gate; fail-closed rc=3)** | 5 | 364.19 | 418.62 | 1390.00 | 101.28 | OK |
| `Live Verification Gates` | **Lean axiom audit (153/153, 878 thms)** | 3 | 70256.66 | 71887.81 | 70150.00 | 2511.12 | OK |
| `Live Verification Gates` | **Soundness mutant suite (22/22 KILLED)** | 3 | 367.28 | 370.50 | 350.00 | 41.86 | OK |
| `Live Verification Gates` | **Spec 17 full corpus (1,263 cases, run.py)** | 1 | 23289.46 | 23289.46 | 128550.00 | 102.32 | OK |

---

## Reproducibility

```bash
python3 benchmarks/v3/run_benchmarks_v3.py --trials 5 --slow-trials 3
```

