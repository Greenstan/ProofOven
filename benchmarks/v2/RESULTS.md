# ProofOven Benchmarks v2 — Expanded Cross-Tool Scaling & Formal Suite Report

> **Generated:** `2026-12-27T19:51:05.712488+00:00`  
> **Host:** `AMD EPYC 7282 16-Core Processor` (6 vCPUs) · `Linux-6.8.0-155-generic-x86_64-with-glibc2.39`  
> **Live Toolchains:** `oven 0.1.0` · `rustc 1.101.0 (4fe83d837 2026-12-22)` · `gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0` · `Python 3.12.3` (+ PyCA `cryptography`) · `bun 1.5.0` · `Lean (version 4.16.0, x86_64-unknown-linux-gnu, commit 128a1e6b0a82, Release)` · `Z3 version 5.5.0 - 64 bit - build hashcode b79f20fc61d045371c3130208c5599d36b771be7`  
> **Methodology:** Executed sequentially on quiet cores (1 warmup + 3 measured runs per sweep point) via `/usr/bin/time` (`%U`, `%S`, `%M`) + `time.perf_counter()`. Spec-reference formal tools not installed locally (`Cryptol`, `EasyCrypt`, `ProVerif`, `Tamarin`, `ProofFrog`) are measured on semantically equivalent canonical specs saved in `benchmarks/v2/` for **Normalized LOC** and **Character Count** (`*N/A*` for runtime).  
> **Paired Verifier Audit:** See [`correctness_suite/CORRECTNESS_REPORT.md`](correctness_suite/CORRECTNESS_REPORT.md) (**50/50 `.oven` specs + 12/12 Symbolic MSR**).

## Executive Summary (Largest Sweep Point per Workload)

| ID | Workload | Max Sweep | ProofOven LOC (Chars) | ProofOven Wall (ms) | Python Wall (ms) | Rust Wall (ms) | ProofOven vs Python |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| **B1** | Classical Ciphers (Caesar + Vigenere + 4r Feistel) | `N=5000` | 51 (1757) | 6.92 *(AOT)* | 188.50 | 5.07 | **27.2x faster** |
| **B2** | From-Scratch AES-128 (Full FIPS 197) | `N=500` | 98 (2309) | 3.53 *(AOT)* | 3163.30 | 28.27 | **896.1x faster** |
| **B3** | Modern AEAD + Hash (AES-128-GCM + ChaCha20-Poly1305 + SHA-256) | `N=5000` | 20 (1032) | 133.27 | 604.08 | 55.04 | **4.5x faster** |
| **B4** | Math (CRT/egcd/inv/prime) + P-256 ECC + Shamir (3,5) SS | `N=500` | 17 (546) | 200.43 | 2588.11 | 2369.95 | **12.9x faster** |
| **B5** | Multi-Round Reactive PSI-CA (ECDH / Ristretto255) | `|X|=128, delta=4` | 104 (3995) | 215.57 | 270.60 | 151.67 | **1.3x faster** |
| **B6** | NIST FIPS 203 ML-KEM-768 (KeyGen + Encaps + Decaps) | `N=250` | 8 (185) | 184.95 | 4274.01 | 148.68 | **23.1x faster** |
| **B7** | BLS12-381 Type-3 Pairings + FROST (t, N) Threshold Schnorr | `signers=20` | 37 (1154) | 113.65 | 9340.49 | 165.50 | **82.2x faster** |
| **B8** | Traitor Tracing (PLBE) + BroadcastEnc (NNL01) + IPFE (ABDP15) | `users=64` | 46 (1871) | 135.60 | 878.24 | 98.43 | **6.5x faster** |
| **B9** | Wesolowski VDF + RSW TLP + Stefanov Path ORAM | `T=4096` | 24 (857) | 20.66 | 59.60 | 14.36 | **2.9x faster** |
| **B10** | Formal Verification & Symbolic Protocol Suite | `Live Formal Suite` | 130 (4397) | 1986.15 | — | — | — |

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
| `N=50` | **ProofOven VM (roast)** | 14.83 | 14.98 | 0.00 | 11.25 | OK |
| `N=50` | **ProofOven AOT (cook --to bin)** | 3.66 | 3.74 | 0.00 | 1.88 | OK |
| `N=50` | **Python 3 (pure)** | 39.72 | 39.89 | 20.00 | 10.50 | OK |
| `N=50` | **Rust (release)** | 3.61 | 3.67 | 0.00 | 1.88 | OK |
| `N=50` | **C (gcc -O3)** | 3.11 | 3.33 | 0.00 | 1.25 | OK |
| `N=50` | **Bun (JS)** | 15.29 | 15.95 | 0.00 | 19.88 | OK |
| `N=250` | **ProofOven VM (roast)** | 31.47 | 32.26 | 20.00 | 11.25 | OK |
| `N=250` | **ProofOven AOT (cook --to bin)** | 3.75 | 3.76 | 0.00 | 1.88 | OK |
| `N=250` | **Python 3 (pure)** | 45.00 | 45.63 | 30.00 | 10.50 | OK |
| `N=250` | **Rust (release)** | 3.70 | 3.74 | 0.00 | 1.88 | OK |
| `N=250` | **C (gcc -O3)** | 3.19 | 3.22 | 0.00 | 1.25 | OK |
| `N=250` | **Bun (JS)** | 18.68 | 18.70 | 20.00 | 23.12 | OK |
| `N=1000` | **ProofOven VM (roast)** | 95.24 | 95.27 | 80.00 | 11.17 | OK |
| `N=1000` | **ProofOven AOT (cook --to bin)** | 4.29 | 4.32 | 0.00 | 1.88 | OK |
| `N=1000` | **Python 3 (pure)** | 67.76 | 68.79 | 60.00 | 10.62 | OK |
| `N=1000` | **Rust (release)** | 3.91 | 3.93 | 0.00 | 1.88 | OK |
| `N=1000` | **C (gcc -O3)** | 3.39 | 3.49 | 0.00 | 1.25 | OK |
| `N=1000` | **Bun (JS)** | 25.13 | 25.46 | 40.00 | 25.62 | OK |
| `N=5000` | **ProofOven VM (roast)** | 424.00 | 427.32 | 410.00 | 11.75 | OK |
| `N=5000` | **ProofOven AOT (cook --to bin)** | 6.92 | 7.01 | 0.00 | 1.88 | OK |
| `N=5000` | **Python 3 (pure)** | 188.50 | 188.66 | 170.00 | 10.50 | OK |
| `N=5000` | **Rust (release)** | 5.07 | 5.12 | 0.00 | 1.88 | OK |
| `N=5000` | **C (gcc -O3)** | 4.72 | 4.75 | 0.00 | 1.25 | OK |
| `N=5000` | **Bun (JS)** | 43.01 | 43.58 | 70.00 | 33.25 | OK |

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
| `N=5` | **ProofOven VM (roast)** | 42.05 | 42.31 | 30.00 | 11.25 | OK |
| `N=5` | **ProofOven AOT (cook --to bin)** | 3.60 | 3.61 | 0.00 | 1.88 | OK |
| `N=5` | **Python 3 (pure)** | 79.60 | 81.83 | 60.00 | 10.62 | OK |
| `N=5` | **Rust (release)** | 3.77 | 4.00 | 0.00 | 1.88 | OK |
| `N=5` | **C (gcc -O3)** | 3.31 | 3.33 | 0.00 | 1.25 | OK |
| `N=5` | **Bun (JS)** | 17.72 | 18.03 | 20.00 | 21.62 | OK |
| `N=25` | **ProofOven VM (roast)** | 164.40 | 168.39 | 150.00 | 11.12 | OK |
| `N=25` | **ProofOven AOT (cook --to bin)** | 3.62 | 3.65 | 0.00 | 1.88 | OK |
| `N=25` | **Python 3 (pure)** | 242.86 | 243.34 | 230.00 | 10.62 | OK |
| `N=25` | **Rust (release)** | 4.74 | 4.83 | 0.00 | 1.88 | OK |
| `N=25` | **C (gcc -O3)** | 3.95 | 4.02 | 0.00 | 1.25 | OK |
| `N=25` | **Bun (JS)** | 26.38 | 26.68 | 30.00 | 22.75 | OK |
| `N=100` | **ProofOven VM (roast)** | 628.92 | 629.40 | 610.00 | 11.25 | OK |
| `N=100` | **ProofOven AOT (cook --to bin)** | 3.84 | 3.84 | 0.00 | 1.88 | OK |
| `N=100` | **Python 3 (pure)** | 829.40 | 888.53 | 820.00 | 10.62 | OK |
| `N=100` | **Rust (release)** | 7.21 | 7.23 | 0.00 | 1.88 | OK |
| `N=100` | **C (gcc -O3)** | 5.80 | 5.82 | 0.00 | 1.25 | OK |
| `N=100` | **Bun (JS)** | 40.21 | 40.66 | 50.00 | 24.75 | OK |
| `N=500` | **ProofOven VM (roast)** | 2582.69 | 2589.29 | 2570.00 | 11.25 | OK |
| `N=500` | **ProofOven AOT (cook --to bin)** | 3.53 | 4.99 | 0.00 | 1.88 | OK |
| `N=500` | **Python 3 (pure)** | 3163.30 | 3534.01 | 3150.00 | 10.62 | OK |
| `N=500` | **Rust (release)** | 28.27 | 28.45 | 20.00 | 1.88 | OK |
| `N=500` | **C (gcc -O3)** | 19.87 | 20.24 | 10.00 | 1.25 | OK |
| `N=500` | **Bun (JS)** | 151.09 | 166.97 | 170.00 | 26.25 | OK |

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
| `N=100` | **ProofOven VM (stdlib)** | 17.43 | 17.49 | 10.00 | 12.38 | OK |
| `N=100` | **Python 3 (PyCA cryptography)** | 169.22 | 173.85 | 160.00 | 23.56 | OK |
| `N=100` | **Rust (release)** | 4.62 | 4.71 | 0.00 | 1.88 | OK |
| `N=100` | **Bun (node:crypto + JS)** | 37.68 | 37.91 | 40.00 | 31.25 | OK |
| `N=500` | **ProofOven VM (stdlib)** | 27.12 | 27.35 | 10.00 | 12.38 | OK |
| `N=500` | **Python 3 (PyCA cryptography)** | 208.37 | 212.81 | 190.00 | 23.62 | OK |
| `N=500` | **Rust (release)** | 8.75 | 8.80 | 0.00 | 2.00 | OK |
| `N=500` | **Bun (node:crypto + JS)** | 67.57 | 69.43 | 90.00 | 37.62 | OK |
| `N=2000` | **ProofOven VM (stdlib)** | 62.21 | 63.26 | 50.00 | 12.50 | OK |
| `N=2000` | **Python 3 (PyCA cryptography)** | 350.93 | 358.84 | 340.00 | 23.50 | OK |
| `N=2000` | **Rust (release)** | 24.36 | 24.37 | 20.00 | 2.00 | OK |
| `N=2000` | **Bun (node:crypto + JS)** | 156.57 | 159.61 | 220.00 | 40.75 | OK |
| `N=5000` | **ProofOven VM (stdlib)** | 133.27 | 136.52 | 120.00 | 13.00 | OK |
| `N=5000` | **Python 3 (PyCA cryptography)** | 604.08 | 645.95 | 590.00 | 23.50 | OK |
| `N=5000` | **Rust (release)** | 55.04 | 55.37 | 50.00 | 2.12 | OK |
| `N=5000` | **Bun (node:crypto + JS)** | 316.31 | 326.11 | 420.00 | 41.75 | OK |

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
| `N=10` | **ProofOven VM (stdlib)** | 19.45 | 19.77 | 10.00 | 12.62 | OK |
| `N=10` | **Python 3 (pure)** | 114.63 | 115.76 | 110.00 | 15.12 | OK |
| `N=10` | **Rust (num-bigint release)** | 59.39 | 59.94 | 50.00 | 2.50 | OK |
| `N=10` | **Bun (BigInt JS)** | 71.34 | 71.79 | 80.00 | 32.38 | OK |
| `N=50` | **ProofOven VM (stdlib)** | 34.35 | 34.62 | 20.00 | 12.75 | OK |
| `N=50` | **Python 3 (pure)** | 352.78 | 357.22 | 340.00 | 15.12 | OK |
| `N=50` | **Rust (num-bigint release)** | 271.50 | 271.69 | 260.00 | 2.50 | OK |
| `N=50` | **Bun (BigInt JS)** | 202.28 | 202.78 | 230.00 | 36.00 | OK |
| `N=200` | **ProofOven VM (stdlib)** | 90.44 | 90.88 | 80.00 | 12.75 | OK |
| `N=200` | **Python 3 (pure)** | 746.23 | 1206.47 | 730.00 | 15.12 | OK |
| `N=200` | **Rust (num-bigint release)** | 1022.53 | 1033.98 | 1010.00 | 2.62 | OK |
| `N=200` | **Bun (BigInt JS)** | 632.34 | 649.16 | 700.00 | 37.15 | OK |
| `N=500` | **ProofOven VM (stdlib)** | 200.43 | 202.33 | 190.00 | 12.62 | OK |
| `N=500` | **Python 3 (pure)** | 2588.11 | 2605.62 | 2570.00 | 15.25 | OK |
| `N=500` | **Rust (num-bigint release)** | 2369.95 | 2635.10 | 2360.00 | 2.62 | OK |
| `N=500` | **Bun (BigInt JS)** | 1604.56 | 1631.45 | 1750.00 | 41.34 | OK |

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
| `|X|=8, delta=1` | **ProofOven (roast)** | 23.18 | 23.23 | 10.00 | 13.62 | OK |
| `|X|=8, delta=1` | **Python 3 (PyCA X25519)** | 162.15 | 162.16 | 150.00 | 23.60 | OK |
| `|X|=8, delta=1` | **Rust (X25519 release)** | 7.81 | 8.60 | 0.00 | 2.00 | OK |
| `|X|=32, delta=2` | **ProofOven (roast)** | 48.75 | 48.81 | 30.00 | 14.38 | OK |
| `|X|=32, delta=2` | **Python 3 (PyCA X25519)** | 178.15 | 179.12 | 170.00 | 23.61 | OK |
| `|X|=32, delta=2` | **Rust (X25519 release)** | 28.43 | 28.51 | 20.00 | 2.12 | OK |
| `|X|=32, delta=2` | **ProofOven (bake L1-L3)** | 28.25 | 28.25 | 10.00 | 14.12 | OK |
| `|X|=64, delta=2` | **ProofOven (roast)** | 77.10 | 77.12 | 60.00 | 15.33 | OK |
| `|X|=64, delta=2` | **Python 3 (PyCA X25519)** | 192.93 | 194.57 | 180.00 | 23.50 | OK |
| `|X|=64, delta=2` | **Rust (X25519 release)** | 52.69 | 54.65 | 40.00 | 2.12 | OK |
| `|X|=128, delta=4` | **ProofOven (roast)** | 215.57 | 216.15 | 200.00 | 18.00 | OK |
| `|X|=128, delta=4` | **Python 3 (PyCA X25519)** | 270.60 | 272.59 | 260.00 | 23.62 | OK |
| `|X|=128, delta=4` | **Rust (X25519 release)** | 151.67 | 162.47 | 140.00 | 2.12 | OK |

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
| `N=5` | **ProofOven VM (MLKEM-768)** | 17.96 | 18.26 | 0.00 | 12.38 | OK |
| `N=5` | **Python 3 (pure FIPS 203)** | 167.87 | 169.71 | 160.00 | 15.12 | OK |
| `N=5` | **Rust (release FIPS 203)** | 7.69 | 7.74 | 0.00 | 2.12 | OK |
| `N=25` | **ProofOven VM (MLKEM-768)** | 31.47 | 31.70 | 20.00 | 12.38 | OK |
| `N=25` | **Python 3 (pure FIPS 203)** | 651.42 | 652.22 | 640.00 | 15.12 | OK |
| `N=25` | **Rust (release FIPS 203)** | 23.42 | 23.52 | 20.00 | 2.12 | OK |
| `N=100` | **ProofOven VM (MLKEM-768)** | 82.76 | 83.04 | 70.00 | 12.50 | OK |
| `N=100` | **Python 3 (pure FIPS 203)** | 2250.11 | 2261.10 | 2230.00 | 15.12 | OK |
| `N=100` | **Rust (release FIPS 203)** | 86.53 | 88.69 | 80.00 | 2.12 | OK |
| `N=250` | **ProofOven VM (MLKEM-768)** | 184.95 | 185.95 | 170.00 | 12.38 | OK |
| `N=250` | **Python 3 (pure FIPS 203)** | 4274.01 | 4293.06 | 4260.00 | 15.25 | OK |
| `N=250` | **Rust (release FIPS 203)** | 148.68 | 211.18 | 140.00 | 2.12 | OK |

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
| `signers=3` | **ProofOven VM (BLS+FROST)** | 46.06 | 48.67 | 30.00 | 12.88 | OK |
| `signers=3` | **Python 3 (ref)** | 2143.69 | 2311.35 | 2130.00 | 14.75 | OK |
| `signers=3` | **Rust (ark-bls12-381 release)** | 45.10 | 47.38 | 40.00 | 2.75 | OK |
| `signers=5` | **ProofOven VM (BLS+FROST)** | 54.14 | 56.79 | 40.00 | 13.12 | OK |
| `signers=5` | **Python 3 (ref)** | 1871.50 | 1872.10 | 1860.00 | 14.75 | OK |
| `signers=5` | **Rust (ark-bls12-381 release)** | 32.82 | 32.83 | 30.00 | 2.75 | OK |
| `signers=10` | **ProofOven VM (BLS+FROST)** | 73.85 | 80.09 | 60.00 | 13.12 | OK |
| `signers=10` | **Python 3 (ref)** | 4375.46 | 4403.63 | 4360.00 | 14.75 | OK |
| `signers=10` | **Rust (ark-bls12-381 release)** | 91.89 | 97.17 | 80.00 | 2.75 | OK |
| `signers=20` | **ProofOven VM (BLS+FROST)** | 113.65 | 117.92 | 100.00 | 13.50 | OK |
| `signers=20` | **Python 3 (ref)** | 9340.49 | 10307.68 | 9320.00 | 14.62 | OK |
| `signers=20` | **Rust (ark-bls12-381 release)** | 165.50 | 166.79 | 160.00 | 2.75 | OK |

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
| `users=8` | **ProofOven VM (std.adv)** | 29.64 | 31.94 | 20.00 | 13.25 | OK |
| `users=8` | **Python 3 (pure ref)** | 225.40 | 229.10 | 210.00 | 15.12 | OK |
| `users=8` | **Rust (arkworks release)** | 36.03 | 36.11 | 30.00 | 2.75 | OK |
| `users=16` | **ProofOven VM (std.adv)** | 40.84 | 40.90 | 30.00 | 13.75 | OK |
| `users=16` | **Python 3 (pure ref)** | 345.77 | 348.68 | 340.00 | 15.25 | OK |
| `users=16` | **Rust (arkworks release)** | 54.71 | 56.14 | 50.00 | 2.75 | OK |
| `users=32` | **ProofOven VM (std.adv)** | 66.78 | 67.20 | 50.00 | 14.38 | OK |
| `users=32` | **Python 3 (pure ref)** | 572.90 | 576.93 | 560.00 | 15.25 | OK |
| `users=32` | **Rust (arkworks release)** | 90.84 | 91.37 | 80.00 | 2.75 | OK |
| `users=64` | **ProofOven VM (std.adv)** | 135.60 | 138.35 | 130.00 | 16.04 | OK |
| `users=64` | **Python 3 (pure ref)** | 878.24 | 1025.46 | 870.00 | 15.25 | OK |
| `users=64` | **Rust (arkworks release)** | 98.43 | 172.43 | 90.00 | 2.75 | OK |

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
| `T=64` | **ProofOven VM (std.adv)** | 13.11 | 20.41 | 0.00 | 12.62 | OK |
| `T=64` | **Python 3 (pure)** | 36.02 | 61.22 | 20.00 | 15.00 | OK |
| `T=64` | **Rust (num-bigint release)** | 3.73 | 5.19 | 0.00 | 2.62 | OK |
| `T=64` | **C (gcc -O3)** | 10.14 | 10.41 | 0.00 | 1.25 | OK |
| `T=256` | **ProofOven VM (std.adv)** | 13.59 | 13.70 | 0.00 | 12.62 | OK |
| `T=256` | **Python 3 (pure)** | 50.53 | 54.62 | 40.00 | 15.12 | OK |
| `T=256` | **Rust (num-bigint release)** | 4.65 | 4.67 | 0.00 | 2.62 | OK |
| `T=256` | **C (gcc -O3)** | 11.90 | 12.90 | 0.00 | 1.25 | OK |
| `T=1024` | **ProofOven VM (std.adv)** | 23.90 | 25.64 | 10.00 | 12.50 | OK |
| `T=1024` | **Python 3 (pure)** | 52.53 | 52.68 | 40.00 | 15.12 | OK |
| `T=1024` | **Rust (num-bigint release)** | 7.84 | 7.96 | 0.00 | 2.62 | OK |
| `T=1024` | **C (gcc -O3)** | 23.81 | 23.97 | 20.00 | 1.25 | OK |
| `T=4096` | **ProofOven VM (std.adv)** | 20.66 | 21.02 | 10.00 | 12.62 | OK |
| `T=4096` | **Python 3 (pure)** | 59.60 | 62.26 | 50.00 | 15.12 | OK |
| `T=4096` | **Rust (num-bigint release)** | 14.36 | 14.61 | 0.00 | 2.62 | OK |
| `T=4096` | **C (gcc -O3)** | 64.51 | 64.62 | 60.00 | 1.25 | OK |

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
| `Live Formal Suite` | **ProofOven L3 Bake (3 protocols, live Lean 4)** | 1986.15 | 2520.17 | 2020.00 | 694.26 | OK |
| `Live Formal Suite` | **ProofOven Exotic Scorecard (24 protocols)** | 243.17 | 261.15 | 230.00 | 17.72 | OK |
| `Live Formal Suite` | **ProofOven Symbolic MSR (12-protocol suite)** | 291.71 | 291.97 | 320.00 | 55.74 | OK |
| `Live Formal Suite` | **Lean 4.16.0 Direct (`lake env lean`)** | 1485.61 | 1500.71 | 1510.00 | 261.06 | OK |
| `Live Formal Suite` | **Z3 SMT-LIB2 Bounded NSPK/NSL/TLS** | 34.99 | 35.53 | 30.00 | 33.50 | OK |

---

## Reproducibility

```bash
# Re-run the full cross-tool scaling benchmark suite:
python3 benchmarks/v2/run_benchmarks_v2.py --trials 3

# Re-run the 50+ case formal verifier correctness & assumption-perturbation suite:
python3 benchmarks/v2/correctness_suite/run_correctness_suite.py
```

