# ProofOven Phase 4 Reproducible Benchmark Results (W1–W7)

> **Generated:** `2026-12-27T14:11:08.299428+00:00`  
> **Host:** `AMD EPYC 7282 16-Core Processor` (6 vCPUs) · `Linux-6.8.0-155-generic-x86_64-with-glibc2.39`  
> **Binary:** `oven 0.1.0` (`compiler/target/release/oven`) · **Trials:** 1 warmup + 5 measured runs via `/usr/bin/time` + `time.perf_counter()`

## M1–M8 Summary Table

| ID | Benchmark Workload | M1 Norm LOC | M2 Raw LOC (Chars) | M3 Wall Med (ms) | M4 Wall p95 (ms) | M5 CPU Med (ms) | M6 Peak RSS (MiB) | M7 Throughput (runs/s) | M8 Lean Cert (ms) |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **W1** | Classics (Caesar+Vigenere+Feistel) · roast | 31 | 40 (1302) | 31.68 | 31.87 | 0.00 | 11.75 | 31.56 | — |
| **W1** | Classics (Caesar+Vigenere+Feistel) · bake L1 (falsifier) | 31 | 40 (1302) | 22.41 | 24.15 | 0.00 | 11.75 | 44.62 | — |
| **W2** | From-Scratch AES-128 (FIPS 197) · roast | 32 | 40 (1139) | 28.06 | 28.39 | 0.00 | 12.00 | 35.63 | — |
| **W2** | From-Scratch AES-128 · trace --into-primitives | 32 | 40 (1139) | 27.82 | 28.18 | 0.00 | 12.38 | 35.94 | — |
| **W3** | Constant-Time P-256 + Math + Shamir · roast | 16 | 18 (559) | 37.03 | 37.73 | 10.00 | 11.75 | 27.01 | — |
| **W4** | Reactive Protocols (Schnorr + PSI-CA) · roast | 54 | 60 (1721) | 19.52 | 23.89 | 0.00 | 12.62 | 51.23 | — |
| **W4** | Reactive Protocols (Schnorr + PSI-CA) · bake L1 | 54 | 60 (1721) | 26.00 | 26.42 | 0.00 | 11.98 | 38.46 | — |
| **W5** | Stdlib Batch (500x AES+SHA256+CRT) · roast | 12 | 15 (356) | 30.00 | 32.94 | 0.00 | 11.62 | 33.34 | — |
| **W6** | Phase 4 Course: X.509 & OpenPGP · bake L1 | 146 | 181 (5756) | 30.34 | 31.70 | 0.00 | 12.75 | 32.96 | — |
| **W6** | Phase 4 Course: TLS 1.2 vs TLS 1.3 · bake L1 | 85 | 115 (3941) | 25.56 | 26.18 | 0.00 | 12.25 | 39.12 | — |
| **W6** | Phase 4 Course: Needham-Schroeder / Denning-Sacco · bake L1 | 67 | 97 (3872) | 26.39 | 26.91 | 0.00 | 12.12 | 37.89 | — |
| **W7** | L3 Live Lean 4 Bake (psi_ca.oven) | 113 | 141 (4338) | 3128.21 | 3165.07 | 2500.00 | 692.54 | 0.32 | 2756.0 |
| **W7** | Live Lean 4 Axiom Hygiene (`oven audit-axioms`) | — | — | 4852.62 | 5094.34 | 3970.00 | 668.39 | 0.21 | 4787.0 |

## W7 Live Lean 4 Certification & Axiom Audit Notes

- **L3 Live Lean 4 Bake (psi_ca.oven)**: `verdict=Baked`, `axiom_audit_clean=True`, `axioms_used=['propext']` (wall median `3128.21 ms`, Lean kernel `2756.0 ms`).
- **Live Lean 4 Axiom Hygiene (`oven audit-axioms`)**: `matched_rewrite_rules=65`, `bijection_ok=True`, `checked_theorems_count=175` (wall median `4852.62 ms`, Lean kernel `4787.03 ms`).

## Reproduce

```bash
python3 benchmarks/phase04_cross_tool/run_phase4_benchmarks.py --trials 5
```

Structured JSON baseline: [`baselines/phase4_baseline.json`](baselines/phase4_baseline.json)
