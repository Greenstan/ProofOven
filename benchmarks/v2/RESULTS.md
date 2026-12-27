# ProofOven Benchmarks v2 — Expanded Cross-Tool Scaling & Formal Suite Report

> **Generated:** `2026-12-27T18:39:42.637595+00:00`  
> **Host:** `AMD EPYC 7282 16-Core Processor` (6 vCPUs) · `Linux-6.8.0-155-generic-x86_64-with-glibc2.39`  
> **Live Toolchains:** `oven 0.1.0` · `rustc 1.101.0 (4fe83d837 2026-12-22)` · `gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0` · `Python 3.12.3` (+ PyCA `cryptography`) · `bun 1.5.0` · `Lean (version 4.16.0, x86_64-unknown-linux-gnu, commit 128a1e6b0a82, Release)` · `Z3 version 5.5.0 - 64 bit - build hashcode b79f20fc61d045371c3130208c5599d36b771be7`  
> **Methodology:** Executed sequentially on quiet cores (1 warmup + 3 measured runs per sweep point) via `/usr/bin/time` (`%U`, `%S`, `%M`) + `time.perf_counter()`. Spec-reference formal tools not installed locally (`Cryptol`, `EasyCrypt`, `ProVerif`, `Tamarin`, `ProofFrog`) are measured on semantically equivalent canonical specs saved in `benchmarks/v2/` for **Normalized LOC** and **Character Count** (`*N/A*` for runtime).  
> **Paired Verifier Audit:** See [`correctness_suite/CORRECTNESS_REPORT.md`](correctness_suite/CORRECTNESS_REPORT.md) (**50/50 `.oven` specs + 12/12 Symbolic MSR**).

## Executive Summary (Largest Sweep Point per Workload)

| ID | Workload | Max Sweep | ProofOven LOC (Chars) | ProofOven Wall (ms) | Python Wall (ms) | Rust Wall (ms) | ProofOven vs Python |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| **B1** | Classical Ciphers (Caesar + Vigenere + 4r Feistel) | `N=5000` | 51 (1757) | 31.51 *(AOT)* | 188.14 | 5.20 | **6.0x faster** |
| **B2** | From-Scratch AES-128 (Full FIPS 197) | `N=500` | 98 (2309) | 61.32 *(AOT)* | 3162.99 | 15.25 | **51.6x faster** |
| **B3** | Modern AEAD + Hash (AES-128-GCM + ChaCha20-Poly1305 + SHA-256) | `N=5000` | 20 (1032) | 240.65 | 632.53 | 55.12 | **2.6x faster** |
| **B4** | Math (CRT/egcd/inv/prime) + P-256 ECC + Shamir (3,5) SS | `N=500` | 17 (546) | 213.10 | 2507.21 | 2321.66 | **11.8x faster** |
| **B5** | Multi-Round Reactive PSI-CA (ECDH / Ristretto255) | `|X|=128, delta=4` | 104 (3995) | 249.56 | 274.46 | 168.92 | **1.1x faster** |
| **B6** | NIST FIPS 203 ML-KEM-768 (KeyGen + Encaps + Decaps) | `N=250` | 8 (185) | 194.37 | 4287.00 | 210.91 | **22.1x faster** |
| **B7** | BLS12-381 Type-3 Pairings + FROST (t, N) Threshold Schnorr | `signers=20` | 37 (1154) | 289.48 | 9334.24 | 108.11 | **32.2x faster** |
| **B8** | Traitor Tracing (PLBE) + BroadcastEnc (NNL01) + IPFE (ABDP15) | `users=64` | 46 (1871) | 184.57 | 574.45 | 91.04 | **3.1x faster** |
| **B9** | Wesolowski VDF + RSW TLP + Stefanov Path ORAM | `T=4096` | 24 (857) | 29.51 | 60.61 | 14.44 | **2.1x faster** |
| **B10** | Formal Verification & Symbolic Protocol Suite | `Live Formal Suite` | 130 (4397) | 2327.81 | — | — | — |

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

### Scaling Sweep (`N encryptions`)

| Sweep | Tool | Wall Med (ms) | Wall p95 (ms) | CPU (ms) | Peak RSS (MiB) | Status |
| :--- | :--- | ---: | ---: | ---: | ---: | :---: |
| `N=50` | **ProofOven VM (roast)** | 14.59 | 14.59 | 0.00 | 11.12 | OK |
| `N=50` | **ProofOven AOT (cook --to bin)** | 3.82 | 3.82 | 0.00 | 2.00 | OK |
| `N=50` | **Python 3 (pure)** | 39.22 | 39.22 | 30.00 | 10.50 | OK |
| `N=50` | **Rust (release)** | 3.57 | 3.57 | 0.00 | 1.88 | OK |
| `N=50` | **C (gcc -O3)** | 3.18 | 3.18 | 0.00 | 1.25 | OK |
| `N=50` | **Bun (JS)** | 15.34 | 15.34 | 10.00 | 20.12 | OK |
| `N=250` | **ProofOven VM (roast)** | 31.22 | 31.22 | 20.00 | 11.38 | OK |
| `N=250` | **ProofOven AOT (cook --to bin)** | 5.02 | 5.02 | 0.00 | 1.88 | OK |
| `N=250` | **Python 3 (pure)** | 44.87 | 44.87 | 30.00 | 10.50 | OK |
| `N=250` | **Rust (release)** | 3.66 | 3.66 | 0.00 | 1.88 | OK |
| `N=250` | **C (gcc -O3)** | 3.10 | 3.10 | 0.00 | 1.25 | OK |
| `N=250` | **Bun (JS)** | 18.82 | 18.82 | 20.00 | 23.00 | OK |
| `N=1000` | **ProofOven VM (roast)** | 93.34 | 93.34 | 80.00 | 11.12 | OK |
| `N=1000` | **ProofOven AOT (cook --to bin)** | 9.16 | 9.16 | 0.00 | 2.00 | OK |
| `N=1000` | **Python 3 (pure)** | 67.24 | 67.24 | 50.00 | 10.50 | OK |
| `N=1000` | **Rust (release)** | 3.92 | 3.92 | 0.00 | 1.88 | OK |
| `N=1000` | **C (gcc -O3)** | 3.40 | 3.40 | 0.00 | 1.25 | OK |
| `N=1000` | **Bun (JS)** | 24.68 | 24.68 | 30.00 | 25.88 | OK |
| `N=5000` | **ProofOven VM (roast)** | 424.07 | 424.07 | 410.00 | 11.50 | OK |
| `N=5000` | **ProofOven AOT (cook --to bin)** | 31.51 | 31.51 | 20.00 | 2.00 | OK |
| `N=5000` | **Python 3 (pure)** | 188.14 | 188.14 | 180.00 | 10.50 | OK |
| `N=5000` | **Rust (release)** | 5.20 | 5.20 | 0.00 | 1.88 | OK |
| `N=5000` | **C (gcc -O3)** | 4.67 | 4.67 | 0.00 | 1.25 | OK |
| `N=5000` | **Bun (JS)** | 43.10 | 43.10 | 60.00 | 33.62 | OK |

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

### Scaling Sweep (`N blocks`)

| Sweep | Tool | Wall Med (ms) | Wall p95 (ms) | CPU (ms) | Peak RSS (MiB) | Status |
| :--- | :--- | ---: | ---: | ---: | ---: | :---: |
| `N=5` | **ProofOven VM (roast)** | 41.22 | 41.22 | 30.00 | 11.38 | OK |
| `N=5` | **ProofOven AOT (cook --to bin)** | 4.16 | 4.16 | 0.00 | 2.00 | OK |
| `N=5` | **Python 3 (pure)** | 80.71 | 80.71 | 70.00 | 10.62 | OK |
| `N=5` | **Rust (release)** | 3.85 | 3.85 | 0.00 | 1.88 | OK |
| `N=5` | **C (gcc -O3)** | 3.19 | 3.19 | 0.00 | 1.25 | OK |
| `N=5` | **Bun (JS)** | 17.91 | 17.91 | 10.00 | 21.62 | OK |
| `N=25` | **ProofOven VM (roast)** | 158.76 | 158.76 | 140.00 | 11.25 | OK |
| `N=25` | **ProofOven AOT (cook --to bin)** | 6.36 | 6.36 | 0.00 | 2.00 | OK |
| `N=25` | **Python 3 (pure)** | 229.74 | 229.74 | 220.00 | 10.75 | OK |
| `N=25` | **Rust (release)** | 4.31 | 4.31 | 0.00 | 1.88 | OK |
| `N=25` | **C (gcc -O3)** | 3.71 | 3.71 | 0.00 | 1.25 | OK |
| `N=25` | **Bun (JS)** | 25.76 | 25.76 | 30.00 | 22.75 | OK |
| `N=100` | **ProofOven VM (roast)** | 338.69 | 338.69 | 330.00 | 11.25 | OK |
| `N=100` | **ProofOven AOT (cook --to bin)** | 16.07 | 16.07 | 10.00 | 2.00 | OK |
| `N=100` | **Python 3 (pure)** | 479.00 | 479.00 | 470.00 | 10.62 | OK |
| `N=100` | **Rust (release)** | 8.82 | 8.82 | 0.00 | 1.88 | OK |
| `N=100` | **C (gcc -O3)** | 7.03 | 7.03 | 0.00 | 1.25 | OK |
| `N=100` | **Bun (JS)** | 51.17 | 51.17 | 60.00 | 24.62 | OK |
| `N=500` | **ProofOven VM (roast)** | 2523.11 | 2529.06 | 2510.00 | 11.12 | OK |
| `N=500` | **ProofOven AOT (cook --to bin)** | 61.32 | 61.32 | 50.00 | 2.00 | OK |
| `N=500` | **Python 3 (pure)** | 3162.99 | 3162.99 | 3150.00 | 10.62 | OK |
| `N=500` | **Rust (release)** | 15.25 | 15.25 | 10.00 | 1.88 | OK |
| `N=500` | **C (gcc -O3)** | 11.93 | 11.93 | 10.00 | 1.25 | OK |
| `N=500` | **Bun (JS)** | 147.11 | 147.11 | 160.00 | 26.12 | OK |

## B3: Modern AEAD + Hash (AES-128-GCM + ChaCha20-Poly1305 + SHA-256) *(Modern Stdlib)*

### Code Size (LOC & Characters)

| Tool / Language | Norm LOC | Raw LOC | Norm Chars | Raw Chars |
| :--- | ---: | ---: | ---: | ---: |
| **ProofOven VM (stdlib)** | 20 | 25 | 1032 | 1162 |
| **Python 3 (PyCA cryptography)** | 29 | 39 | 1203 | 1472 |
| **Rust (release)** | 285 | 322 | 10359 | 12190 |
| **Bun (node:crypto + JS)** | 117 | 138 | 4733 | 5166 |

### Scaling Sweep (`N rounds`)

| Sweep | Tool | Wall Med (ms) | Wall p95 (ms) | CPU (ms) | Peak RSS (MiB) | Status |
| :--- | :--- | ---: | ---: | ---: | ---: | :---: |
| `N=100` | **ProofOven VM (stdlib)** | 16.27 | 16.27 | 0.00 | 12.25 | OK |
| `N=100` | **Python 3 (PyCA cryptography)** | 151.14 | 151.14 | 140.00 | 23.56 | OK |
| `N=100` | **Rust (release)** | 4.75 | 4.75 | 0.00 | 2.00 | OK |
| `N=100` | **Bun (node:crypto + JS)** | 39.19 | 39.19 | 50.00 | 31.25 | OK |
| `N=500` | **ProofOven VM (stdlib)** | 34.07 | 34.07 | 20.00 | 12.62 | OK |
| `N=500` | **Python 3 (PyCA cryptography)** | 209.35 | 209.35 | 190.00 | 23.56 | OK |
| `N=500` | **Rust (release)** | 8.52 | 8.52 | 0.00 | 2.00 | OK |
| `N=500` | **Bun (node:crypto + JS)** | 68.00 | 68.00 | 90.00 | 37.62 | OK |
| `N=2000` | **ProofOven VM (stdlib)** | 85.42 | 85.42 | 70.00 | 12.41 | OK |
| `N=2000` | **Python 3 (PyCA cryptography)** | 195.44 | 195.44 | 180.00 | 23.56 | OK |
| `N=2000` | **Rust (release)** | 14.40 | 14.40 | 10.00 | 2.00 | OK |
| `N=2000` | **Bun (node:crypto + JS)** | 154.16 | 154.16 | 200.00 | 40.62 | OK |
| `N=5000` | **ProofOven VM (stdlib)** | 240.65 | 240.65 | 230.00 | 13.00 | OK |
| `N=5000` | **Python 3 (PyCA cryptography)** | 632.53 | 632.53 | 620.00 | 23.56 | OK |
| `N=5000` | **Rust (release)** | 55.12 | 55.12 | 50.00 | 2.00 | OK |
| `N=5000` | **Bun (node:crypto + JS)** | 323.41 | 323.41 | 420.00 | 41.46 | OK |

## B4: Math (CRT/egcd/inv/prime) + P-256 ECC + Shamir (3,5) SS *(Math & ECC)*

### Code Size (LOC & Characters)

| Tool / Language | Norm LOC | Raw LOC | Norm Chars | Raw Chars |
| :--- | ---: | ---: | ---: | ---: |
| **ProofOven VM (stdlib)** | 17 | 20 | 546 | 670 |
| **Python 3 (pure)** | 112 | 134 | 2873 | 3733 |
| **Rust (num-bigint release)** | 145 | 157 | 4751 | 5777 |
| **Bun (BigInt JS)** | 161 | 177 | 3973 | 4613 |

### Scaling Sweep (`N iterations`)

| Sweep | Tool | Wall Med (ms) | Wall p95 (ms) | CPU (ms) | Peak RSS (MiB) | Status |
| :--- | :--- | ---: | ---: | ---: | ---: | :---: |
| `N=10` | **ProofOven VM (stdlib)** | 20.18 | 20.18 | 10.00 | 12.50 | OK |
| `N=10` | **Python 3 (pure)** | 117.49 | 117.49 | 110.00 | 15.12 | OK |
| `N=10` | **Rust (num-bigint release)** | 61.92 | 61.92 | 50.00 | 2.50 | OK |
| `N=10` | **Bun (BigInt JS)** | 76.05 | 76.05 | 80.00 | 32.50 | OK |
| `N=50` | **ProofOven VM (stdlib)** | 40.37 | 40.37 | 30.00 | 12.62 | OK |
| `N=50` | **Python 3 (pure)** | 307.78 | 307.78 | 290.00 | 15.12 | OK |
| `N=50` | **Rust (num-bigint release)** | 157.13 | 157.13 | 150.00 | 2.50 | OK |
| `N=50` | **Bun (BigInt JS)** | 150.76 | 150.76 | 170.00 | 36.25 | OK |
| `N=200` | **ProofOven VM (stdlib)** | 95.05 | 95.05 | 80.00 | 12.62 | OK |
| `N=200` | **Python 3 (pure)** | 1197.00 | 1197.00 | 1180.00 | 15.12 | OK |
| `N=200` | **Rust (num-bigint release)** | 1022.51 | 1022.51 | 1010.00 | 2.62 | OK |
| `N=200` | **Bun (BigInt JS)** | 637.05 | 637.05 | 700.00 | 37.25 | OK |
| `N=500` | **ProofOven VM (stdlib)** | 213.10 | 213.10 | 200.00 | 12.62 | OK |
| `N=500` | **Python 3 (pure)** | 2507.21 | 2507.21 | 2490.00 | 15.12 | OK |
| `N=500` | **Rust (num-bigint release)** | 2321.66 | 2321.66 | 2310.00 | 2.50 | OK |
| `N=500` | **Bun (BigInt JS)** | 1623.74 | 1623.74 | 1770.00 | 41.38 | OK |

## B5: Multi-Round Reactive PSI-CA (ECDH / Ristretto255) *(Reactive MPC)*

### Code Size (LOC & Characters)

| Tool / Language | Norm LOC | Raw LOC | Norm Chars | Raw Chars |
| :--- | ---: | ---: | ---: | ---: |
| **ProofOven (roast)** | 104 | 121 | 3995 | 4561 |
| **Python 3 (PyCA X25519)** | 38 | 52 | 1725 | 2037 |
| **Rust (X25519 release)** | 236 | 271 | 6769 | 9065 |
| EasyCrypt (spec ref) | 90 | 101 | 2235 | 2658 |
| ProVerif (spec ref) | 53 | 63 | 1927 | 2141 |
| ProofFrog (spec ref) | 100 | 117 | 2258 | 2957 |

### Scaling Sweep (`(|X|, delta)`)

| Sweep | Tool | Wall Med (ms) | Wall p95 (ms) | CPU (ms) | Peak RSS (MiB) | Status |
| :--- | :--- | ---: | ---: | ---: | ---: | :---: |
| `|X|=8, delta=1` | **ProofOven (roast)** | 23.82 | 23.82 | 10.00 | 13.50 | OK |
| `|X|=8, delta=1` | **Python 3 (PyCA X25519)** | 164.67 | 164.67 | 150.00 | 23.50 | OK |
| `|X|=8, delta=1` | **Rust (X25519 release)** | 7.70 | 7.70 | 0.00 | 2.12 | OK |
| `|X|=32, delta=2` | **ProofOven (roast)** | 54.04 | 54.04 | 40.00 | 14.50 | OK |
| `|X|=32, delta=2` | **Python 3 (PyCA X25519)** | 177.86 | 177.86 | 160.00 | 23.61 | OK |
| `|X|=32, delta=2` | **Rust (X25519 release)** | 28.28 | 28.28 | 20.00 | 2.12 | OK |
| `|X|=32, delta=2` | **ProofOven (bake L1-L3)** | 28.33 | 28.33 | 10.00 | 13.88 | OK |
| `|X|=64, delta=2` | **ProofOven (roast)** | 87.20 | 87.20 | 70.00 | 15.17 | OK |
| `|X|=64, delta=2` | **Python 3 (PyCA X25519)** | 194.67 | 194.67 | 180.00 | 23.50 | OK |
| `|X|=64, delta=2` | **Rust (X25519 release)** | 52.38 | 52.38 | 40.00 | 2.12 | OK |
| `|X|=128, delta=4` | **ProofOven (roast)** | 249.56 | 249.56 | 240.00 | 17.75 | OK |
| `|X|=128, delta=4` | **Python 3 (PyCA X25519)** | 274.46 | 274.46 | 260.00 | 23.70 | OK |
| `|X|=128, delta=4` | **Rust (X25519 release)** | 168.92 | 168.92 | 160.00 | 2.12 | OK |

## B6: NIST FIPS 203 ML-KEM-768 (KeyGen + Encaps + Decaps) *(Post-Quantum)*

### Code Size (LOC & Characters)

| Tool / Language | Norm LOC | Raw LOC | Norm Chars | Raw Chars |
| :--- | ---: | ---: | ---: | ---: |
| **ProofOven VM (MLKEM-768)** | 8 | 13 | 185 | 339 |
| **Python 3 (pure FIPS 203)** | 200 | 249 | 6118 | 7349 |
| **Rust (release FIPS 203)** | 456 | 503 | 11378 | 14923 |
| EasyCrypt/Jasmin (spec ref) | 117 | 130 | 2980 | 3481 |

### Scaling Sweep (`N KEM round-trips`)

| Sweep | Tool | Wall Med (ms) | Wall p95 (ms) | CPU (ms) | Peak RSS (MiB) | Status |
| :--- | :--- | ---: | ---: | ---: | ---: | :---: |
| `N=5` | **ProofOven VM (MLKEM-768)** | 18.03 | 18.03 | 0.00 | 12.25 | OK |
| `N=5` | **Python 3 (pure FIPS 203)** | 169.80 | 169.80 | 160.00 | 15.12 | OK |
| `N=5` | **Rust (release FIPS 203)** | 7.77 | 7.77 | 0.00 | 2.12 | OK |
| `N=25` | **ProofOven VM (MLKEM-768)** | 31.51 | 31.51 | 20.00 | 12.12 | OK |
| `N=25` | **Python 3 (pure FIPS 203)** | 649.99 | 649.99 | 630.00 | 15.12 | OK |
| `N=25` | **Rust (release FIPS 203)** | 23.35 | 23.35 | 20.00 | 2.12 | OK |
| `N=100` | **ProofOven VM (MLKEM-768)** | 83.30 | 83.30 | 70.00 | 12.38 | OK |
| `N=100` | **Python 3 (pure FIPS 203)** | 1387.15 | 1387.15 | 1370.00 | 15.25 | OK |
| `N=100` | **Rust (release FIPS 203)** | 46.60 | 46.60 | 40.00 | 2.12 | OK |
| `N=250` | **ProofOven VM (MLKEM-768)** | 194.37 | 194.37 | 180.00 | 12.12 | OK |
| `N=250` | **Python 3 (pure FIPS 203)** | 4287.00 | 4287.00 | 4270.00 | 15.25 | OK |
| `N=250` | **Rust (release FIPS 203)** | 210.91 | 210.91 | 200.00 | 2.12 | OK |

## B7: BLS12-381 Type-3 Pairings + FROST (t, N) Threshold Schnorr *(Pairings & Threshold)*

### Code Size (LOC & Characters)

| Tool / Language | Norm LOC | Raw LOC | Norm Chars | Raw Chars |
| :--- | ---: | ---: | ---: | ---: |
| **ProofOven VM (BLS+FROST)** | 37 | 49 | 1154 | 1531 |
| **Python 3 (ref)** | 160 | 217 | 5483 | 7505 |
| **Rust (ark-bls12-381 release)** | 134 | 152 | 3683 | 4876 |
| EasyCrypt (spec ref) | 75 | 87 | 1971 | 2328 |

### Scaling Sweep (`N signers`)

| Sweep | Tool | Wall Med (ms) | Wall p95 (ms) | CPU (ms) | Peak RSS (MiB) | Status |
| :--- | :--- | ---: | ---: | ---: | ---: | :---: |
| `signers=3` | **ProofOven VM (BLS+FROST)** | 71.97 | 71.97 | 60.00 | 12.88 | OK |
| `signers=3` | **Python 3 (ref)** | 1956.24 | 1956.24 | 1930.00 | 14.62 | OK |
| `signers=3` | **Rust (ark-bls12-381 release)** | 25.79 | 25.79 | 20.00 | 2.75 | OK |
| `signers=5` | **ProofOven VM (BLS+FROST)** | 98.49 | 98.49 | 90.00 | 12.88 | OK |
| `signers=5` | **Python 3 (ref)** | 1893.00 | 1893.00 | 1880.00 | 14.88 | OK |
| `signers=5` | **Rust (ark-bls12-381 release)** | 58.51 | 58.51 | 50.00 | 2.75 | OK |
| `signers=10` | **ProofOven VM (BLS+FROST)** | 146.68 | 146.68 | 140.00 | 13.00 | OK |
| `signers=10` | **Python 3 (ref)** | 3490.22 | 3490.22 | 3470.00 | 14.75 | OK |
| `signers=10` | **Rust (ark-bls12-381 release)** | 53.62 | 53.62 | 50.00 | 2.75 | OK |
| `signers=20` | **ProofOven VM (BLS+FROST)** | 289.48 | 289.48 | 270.00 | 13.12 | OK |
| `signers=20` | **Python 3 (ref)** | 9334.24 | 9334.24 | 9310.00 | 14.88 | OK |
| `signers=20` | **Rust (ark-bls12-381 release)** | 108.11 | 108.11 | 100.00 | 2.75 | OK |

## B8: Traitor Tracing (PLBE) + BroadcastEnc (NNL01) + IPFE (ABDP15) *(Frontier Research)*

### Code Size (LOC & Characters)

| Tool / Language | Norm LOC | Raw LOC | Norm Chars | Raw Chars |
| :--- | ---: | ---: | ---: | ---: |
| **ProofOven VM (std.adv)** | 46 | 61 | 1871 | 2318 |
| **Python 3 (pure ref)** | 209 | 278 | 7905 | 10218 |
| **Rust (arkworks release)** | 255 | 284 | 7827 | 10067 |
| ProofFrog (spec ref) | 84 | 105 | 1541 | 2171 |

### Scaling Sweep (`N users`)

| Sweep | Tool | Wall Med (ms) | Wall p95 (ms) | CPU (ms) | Peak RSS (MiB) | Status |
| :--- | :--- | ---: | ---: | ---: | ---: | :---: |
| `users=8` | **ProofOven VM (std.adv)** | 30.39 | 30.39 | 20.00 | 13.11 | OK |
| `users=8` | **Python 3 (pure ref)** | 225.86 | 225.86 | 210.00 | 15.25 | OK |
| `users=8` | **Rust (arkworks release)** | 35.73 | 35.73 | 30.00 | 2.75 | OK |
| `users=16` | **ProofOven VM (std.adv)** | 59.40 | 59.40 | 40.00 | 13.49 | OK |
| `users=16` | **Python 3 (pure ref)** | 349.62 | 349.62 | 340.00 | 15.12 | OK |
| `users=16` | **Rust (arkworks release)** | 54.41 | 54.41 | 40.00 | 2.75 | OK |
| `users=32` | **ProofOven VM (std.adv)** | 97.23 | 97.23 | 80.00 | 14.36 | OK |
| `users=32` | **Python 3 (pure ref)** | 525.24 | 525.24 | 520.00 | 15.12 | OK |
| `users=32` | **Rust (arkworks release)** | 92.26 | 92.26 | 80.00 | 2.75 | OK |
| `users=64` | **ProofOven VM (std.adv)** | 184.57 | 184.57 | 170.00 | 15.99 | OK |
| `users=64` | **Python 3 (pure ref)** | 574.45 | 574.45 | 560.00 | 15.12 | OK |
| `users=64` | **Rust (arkworks release)** | 91.04 | 91.04 | 80.00 | 2.75 | OK |

## B9: Wesolowski VDF + RSW TLP + Stefanov Path ORAM *(Exotic Timed & ORAM)*

### Code Size (LOC & Characters)

| Tool / Language | Norm LOC | Raw LOC | Norm Chars | Raw Chars |
| :--- | ---: | ---: | ---: | ---: |
| **ProofOven VM (std.adv)** | 24 | 36 | 857 | 1300 |
| **Python 3 (pure)** | 162 | 201 | 4802 | 6222 |
| **Rust (num-bigint release)** | 231 | 256 | 5764 | 7828 |
| **C (gcc -O3)** | 225 | 264 | 5895 | 7755 |

### Scaling Sweep (`Delay T squarings`)

| Sweep | Tool | Wall Med (ms) | Wall p95 (ms) | CPU (ms) | Peak RSS (MiB) | Status |
| :--- | :--- | ---: | ---: | ---: | ---: | :---: |
| `T=64` | **ProofOven VM (std.adv)** | 11.80 | 11.80 | 0.00 | 12.38 | OK |
| `T=64` | **Python 3 (pure)** | 33.49 | 33.49 | 20.00 | 15.12 | OK |
| `T=64` | **Rust (num-bigint release)** | 4.90 | 4.90 | 0.00 | 2.62 | OK |
| `T=64` | **C (gcc -O3)** | 9.67 | 9.67 | 0.00 | 1.25 | OK |
| `T=256` | **ProofOven VM (std.adv)** | 20.62 | 20.62 | 10.00 | 12.50 | OK |
| `T=256` | **Python 3 (pure)** | 52.65 | 52.65 | 40.00 | 15.00 | OK |
| `T=256` | **Rust (num-bigint release)** | 5.78 | 5.78 | 0.00 | 2.62 | OK |
| `T=256` | **C (gcc -O3)** | 11.94 | 11.94 | 0.00 | 1.25 | OK |
| `T=1024` | **ProofOven VM (std.adv)** | 17.91 | 17.91 | 10.00 | 12.50 | OK |
| `T=1024` | **Python 3 (pure)** | 55.36 | 55.36 | 40.00 | 15.00 | OK |
| `T=1024` | **Rust (num-bigint release)** | 7.93 | 7.93 | 0.00 | 2.62 | OK |
| `T=1024` | **C (gcc -O3)** | 23.61 | 23.61 | 20.00 | 1.25 | OK |
| `T=4096` | **ProofOven VM (std.adv)** | 29.51 | 29.51 | 20.00 | 12.25 | OK |
| `T=4096` | **Python 3 (pure)** | 60.61 | 60.61 | 50.00 | 15.12 | OK |
| `T=4096` | **Rust (num-bigint release)** | 14.44 | 14.44 | 10.00 | 2.62 | OK |
| `T=4096` | **C (gcc -O3)** | 65.03 | 65.03 | 60.00 | 1.25 | OK |

## B10: Formal Verification & Symbolic Protocol Suite *(Formal & Symbolic)*

### Code Size (LOC & Characters)

| Tool / Language | Norm LOC | Raw LOC | Norm Chars | Raw Chars |
| :--- | ---: | ---: | ---: | ---: |
| **ProofOven L3 Bake (3 protocols, live Lean 4)** | 130 | 158 | 4397 | 5698 |
| **ProofOven Exotic Scorecard (24 protocols)** | 73 | 97 | 2464 | 3466 |
| **ProofOven Symbolic MSR (12-protocol suite)** | 1127 | 1321 | 30619 | 49048 |
| **Lean 4.16.0 Direct (`lake env lean`)** | 162 | 186 | 5681 | 6249 |
| **Z3 SMT-LIB2 Bounded NSPK/NSL/TLS** | 63 | 105 | 2086 | 4772 |
| Tamarin (spec ref) | 61 | 85 | 2283 | 2765 |
| ProVerif (spec ref) | 83 | 98 | 2695 | 2975 |
| EasyCrypt (spec ref) | 88 | 102 | 2095 | 2516 |

### Scaling Sweep (`Suite`)

| Sweep | Tool | Wall Med (ms) | Wall p95 (ms) | CPU (ms) | Peak RSS (MiB) | Status |
| :--- | :--- | ---: | ---: | ---: | ---: | :---: |
| `Live Formal Suite` | **ProofOven L3 Bake (3 protocols, live Lean 4)** | 2327.81 | 2352.19 | 2360.00 | 696.58 | OK |
| `Live Formal Suite` | **ProofOven Exotic Scorecard (24 protocols)** | 296.40 | 335.76 | 280.00 | 17.05 | OK |
| `Live Formal Suite` | **ProofOven Symbolic MSR (12-protocol suite)** | 279.84 | 280.42 | 320.00 | 55.62 | OK |
| `Live Formal Suite` | **Lean 4.16.0 Direct (`lake env lean`)** | 1488.70 | 1500.58 | 1510.00 | 260.74 | OK |
| `Live Formal Suite` | **Z3 SMT-LIB2 Bounded NSPK/NSL/TLS** | 37.04 | 38.76 | 20.00 | 33.12 | OK |

---

## Reproducibility

```bash
# Re-run the full cross-tool scaling benchmark suite:
python3 benchmarks/v2/run_benchmarks_v2.py --trials 3

# Re-run the 50+ case formal verifier correctness & assumption-perturbation suite:
python3 benchmarks/v2/correctness_suite/run_correctness_suite.py
```

