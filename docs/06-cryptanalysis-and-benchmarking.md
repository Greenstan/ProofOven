# 06 — Cryptanalysis, Testing & Benchmarking

ProofOven pairs formal proof checking with an integrated, extensible cryptanalysis engine, built-in unit/property testing, wall-clock & Big-$O$ benchmarking, and optional GPU acceleration.

---

## 1. Automated Cryptanalysis (`oven attack` / `oven burn`)

`oven attack` (alias `oven burn`) runs three built-in cryptanalysis pillars plus user-defined detectors against `.oven` specs:

| Pillar | Flag | Built-In Attack Capabilities | Output / Certification |
| :--- | :--- | :--- | :--- |
| **Pillar 1: Number-Theoretic & Algebraic** | `--pillar nt` | CRT / Håstad broadcast, Coppersmith (`cuso`), Wiener / Boneh–Durfee, Pohlig–Hellman / BSGS / Pollard-$\rho$, lattice LLL/BKZ (`flatter`/`fplll`) for ECDSA HNP & small LWE, Gröbner bases (`msolve`) | Re-executed key/plaintext recovery witness (`🔥 BURNT`) |
| **Pillar 2: Symmetric Trail Search** | `--pillar sym` | Compiles `BitWordIR` to MILP (`HiGHS`), SAT (`CaDiCaL`/`Kissat`), and SMT (`Bitwuzla`/`Z3`) for differential, linear, boomerang, impossible-differential, and ARX/RX trails + classical Caesar/Vigenère/Feistel breaks | Re-executed distinguisher/key-recovery witness, Active S-box heatmap, or **Lean 4 LRAT-certified `MinTrailActiveSBoxes`** lower bound (`--certify-lrat`) |
| **Pillar 3: Protocol & ZK Falsification** | `--pillar proto` | Bounded SMT & Horn/MSR search for replay, reflection, missing `zkpVfy`, nonce reuse, Frozen Heart (`E_FS_WEAK_TRANSCRIPT`), concurrent ROS linearity (`E_PROTO_ROS_CONCURRENT_LINEAR`), `Picus`-style under-constrained ZK (`E_ZK_UNDERCONSTRAINED`), and `ReductionFalsifier` | Independently re-executed `.oventrace.jsonl` witness (`🔥 BURNT`) |

```bash
oven attack caesar.oven --pillar sym
oven attack aes_4r.oven --pillar sym --certify-lrat --tui
oven attack ipsica_draft.oven --pillar proto --budget 30
```

### Zero-False-Positive Guarantee & Epistemic Horizon Receipts

- **When an attack is found:** Every `AttackWitness` is re-executed against `proofoven-eval` before reporting `🔥 BURNT`.
- **When NO attack is found:** ProofOven **never** prints `"Secure"` from an attack search. Instead, it emits a strict **Epistemic Horizon Receipt** (`NO ATTACK FOUND WITHIN MODEL`) detailing:
  1. Exact attack families searched (e.g., differential up to 4 rounds, bounded SMT depth `k = 6`, LLL dimension `d <= 80`),
  2. Solver budgets and seeds consumed,
  3. Explicitly **unmodeled attack classes** outside the horizon (e.g., algebraic/cube attacks, side-channel power traces, quantum sieving).

Only `oven bake --level L3` with a Lean 4 certificate can issue `✓ BAKED`.

---

## 2. User-Defined `detector` & `attack_model` Blocks

ProofOven's cryptanalysis engine is open-world extensible in user-space `.oven` without forking the compiler. Authors can define custom static/SMT detectors (`detector`) and custom attack templates (`attack_model`) targeting `BitWordIR`, `AlgLatQIR`, or `ProtoIR`:

```oven
detector MissingSubgroupCheck on AlgLatQIR:
  for op in ir.group_inputs():
    if not op.has_dominating_check("is_in_prime_subgroup"):
      emit_finding("W_MISSING_SUBGROUP_CHECK", op.span, "Untrusted group element lacks subgroup check")

attack_model WeakShiftBias on BitWordIR:
  target: cipher(pt, k) -> ct
  strategy:
    for k_cand in 0..26:
      score = chi_squared_english(dec(sample_ct, k_cand))
      if score < 20.0:
        yield witness(key = k_cand, score = score)
```

Run custom detectors alongside built-in pillars via `oven attack target.oven --plugin WeakShiftBias`.

---

## 3. Inline `test` & `property` Blocks (`oven test`)

Write unit tests (KATs) and randomized property tests (with automatic counterexample shrinking) right beside your code. Both `test` and `property` blocks are stripped cleanly during `oven bake`:

```oven
import std.text.{Alpha26, Hex}

test "Caesar known-answer vectors":
  assert(Alpha26.decode(caesar_enc(Alpha26("HELLO"), 3)) == "KHOOR")
  assert(Alpha26.decode(caesar_enc(Alpha26("XYZ"), 3)) == "ABC")

property "Caesar decrypt inverts encrypt" (trials = 10_000):
  len <-$ uniform(0..64)
  pt  <-$ uniform(Z_26[len])
  k   <-$ uniform(Z_26)
  assert(caesar_dec(caesar_enc(pt, k), k) == pt, "round-trip mismatch")
```

```bash
oven test caesar.oven --seed 0x50524F4F46
```

---

## 4. In-Code `bench` (`time`, `bigo`, `plot`) & `oven bigo`

Measure both **concrete wall-clock latency** on your local device and **asymptotic Big-$O$ / $\Theta$ scaling** directly inside `.oven`:

```oven
bench "Cipher & Protocol Scaling":
  // Local device timing: reports ns/op, p50, p95, throughput (MB/s or ops/s)
  time(caesar_enc(Alpha26("THEQUICKBROWNFOX"), 7), iters = 10_000)

  // Static IR recurrence inference + empirical op-count curve fit
  bigo(I_PSI_CA_E, vary = (delta: 1..16, n: 16..256))

  // Terminal Braille curve + optional PGFPlots / SVG export
  plot(xs = [16, 32, 64, 128, 256], ys = sweep_times, title = "I-PSI-CA-E ms vs |X|")
```

Run benchmarks or standalone complexity analysis from the CLI:

```bash
oven bench aes128.oven
oven bigo  ipsica_e.oven --target I_PSI_CA_E --axes all --empirical --latex
```

- **`oven bigo`** analyzes multi-axis complexity: `time`, `depth` (sequential depth for VDFs/TLPs), `comm` (communication bits), `rounds`, `queries` (per-oracle), `space`, and `qubits`.
- **`W_BIGO_MISMATCH`:** If a function or protocol declares `@ Cost { time: O(n) }` but static recurrence analysis or `--empirical` sweeps observe `O(n^2)`, ProofOven emits `W_BIGO_MISMATCH` with the fitted exponent.

---

## 5. Optional GPU Acceleration (`--device` & `@device(gpu)`)

For data-parallel cryptographic workloads—such as batched group exponentiations, multi-scalar multiplications (MSM), NTTs, Merkle trees, and large-scale symmetric sweeps—ProofOven supports optional GPU acceleration (`wgpu` Metal/Vulkan/DX12 and optional CUDA) without changing program semantics or proofs:

```oven
@device(gpu)
fn batch_blind(xs: Bits(256)[*], a: Z_q) -> G[*]:
  [ H(x)^a | x in xs ]

bench "Batch Blinding CPU vs GPU":
  time(batch_blind(dataset, a), iters = 100, device = cpu)
  time(batch_blind(dataset, a), iters = 100, device = gpu)
```

Control device placement globally on the CLI:

```bash
oven sweep aes128.oven --runs 1000000 --device auto   # auto | cpu | gpu
oven bench ipsica_e.oven --device gpu
```

- **Zero Proof Impact:** `@device(gpu)` is purely an execution placement hint and is a complete no-op during `oven bake` / Lean 4 lowering.
- **Bit-Exact CPU Fallback (`W_GPU_FALLBACK_CPU`):** If no compatible GPU adapter is available or a routine is inherently sequential/stateful, ProofOven falls back cleanly to multi-threaded CPU (`rayon` + `pulp` SIMD) and emits warning `W_GPU_FALLBACK_CPU`.

---

## 6. Recorded Phase 0–1 Cross-Tool Benchmarks

Reproducible head-to-head benchmarks comparing ProofOven against **Python 3 (pure + PyCA `cryptography`)**, **Rust (pure + `RustCrypto`)**, **Cryptol**, **EasyCrypt**, and **ProVerif** across **Normalized LOC**, **Characters**, **Wall-Clock Time**, **CPU Time**, and **Peak RSS** are recorded in [`benchmarks/phase01_cross_tool/RESULTS.md`](../benchmarks/phase01_cross_tool/RESULTS.md) (machine-readable [`results.json`](../benchmarks/phase01_cross_tool/results.json), reproducible via `python3 benchmarks/phase01_cross_tool/run_benchmarks.py`).

Next: [07 — CLI & Cooking Deliverables](07-cli-and-cooking.md).
