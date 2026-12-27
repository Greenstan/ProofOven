# ProofOven Phase 4 Reproducible Cross-Tool Benchmark Suite

This directory contains the reproducible Phase 4 benchmark harness covering workloads **W1–W7** and metrics **M1–M8**, plus a containerized Dockerfile for clean-room reproduction.

## Metrics (M1–M8)

| Metric | Definition |
| :--- | :--- |
| **M1** | Normalized LOC (non-empty, non-comment lines) |
| **M2** | Raw LOC & Normalized Character Count |
| **M3** | Wall-Clock Median (ms) over `N` trials (after 1 warmup run) |
| **M4** | Wall-Clock p95 (ms) |
| **M5** | CPU Time Median (user + sys ms via `/usr/bin/time`) |
| **M6** | Peak RSS (MiB via `/usr/bin/time`) |
| **M7** | Throughput (`runs/s = 1000 / wall_median_ms`) |
| **M8** | Live Lean 4 Kernel Certification / Axiom Audit Time (ms) |

## Workloads (W1–W7)

- **W1 (`w1_classics.oven`)**: Classical Ciphers (Caesar + Vigenère + 4-round Feistel) — `roast` & `bake L1`
- **W2 (`w2_aes128_scratch.oven`)**: From-Scratch FIPS 197 AES-128 — `roast` & `trace --into-primitives`
- **W3 (`w3_math_ec_shamir.oven`)**: Constant-Time P-256 + Number Theory (CRT/egcd/inv/prime) + Shamir
- **W4 (`w4_protocols.oven`)**: Reactive Multi-Party Protocols (Schnorr 3-Round + PSI-CA) — `roast` & `bake L1`
- **W5 (`w5_stdlib_batch.oven`)**: Stdlib Batch (500× AES-128 + 500× SHA-256 + 500× CRT)
- **W6 (`tests/phase04/*.oven`)**: Phase 4 Course Specs — X.509/OpenPGP, TLS 1.2 vs TLS 1.3, and Needham–Schroeder / Denning–Sacco
- **W7 (`benchmarks/psi/psi_ca.oven` + `audit-axioms`)**: Live L3 Lean 4 kernel certification & `#print axioms` hygiene / 1-to-1 Rust ↔ Lean rewrite rule bijection audit

## Running Locally

```bash
# Ensure release binary is built
cd compiler && cargo build --release && cd ..

# Run benchmark suite (writes RESULTS.md and baselines/phase4_baseline.json)
python3 benchmarks/phase04_cross_tool/run_phase4_benchmarks.py --trials 5
```

## Running in Docker

```bash
docker build -f benchmarks/phase04_cross_tool/Dockerfile.proofoven -t proofoven-bench:phase4 .
docker run --rm proofoven-bench:phase4 --trials 5 --skip-lean
```

Pass `--build-arg INSTALL_LEAN=1` when building the Docker image to include Lean 4.16.0 for live W7 runs.
