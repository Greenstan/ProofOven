# Phase 8 — Self-Hosted Certified `.oven` Standard Library (V4.5+)

> **Core Principle (2-Layer Hybrid Architecture):** Keep low-level cryptographic arithmetic and constant-time hardware/SIMD kernels in `#![forbid(unsafe_code)]` Rust (`P256`, `Ristretto255`, `ark-bls12-381`, `MLKEM` NTT, `AES128`, `ChaCha20`, `SHA256`/`SHA3_256`/`BLAKE3`, `Poseidon2`, `Ascon` permutation, `SPECK`, `pulp` SIMD, `wgpu` GPU). Migrate **higher-level composite schemes, modes, padding layers, and interactive protocols** into **self-hosted `.oven` standard-library modules (`stdlib/*.oven`)** so ProofOven formally verifies, attacks, traces, and exports LaTeX for its own standard library!

---

## 1. Strict Rust-vs.-`.oven` Boundary

| Layer | Language | Components | Why |
| :--- | :--- | :--- | :--- |
| **Layer 0 — Audited Rust Kernels** | `#![forbid(unsafe_code)]` Rust (`proofoven-eval/src/stdlib/`) | Montgomery `P256`, radix-$2^{51}$ `Ristretto255`, `ark-bls12-381` Type-3 pairings, `MLKEM` NTT/SampleNTT, `AES128` block, `ChaCha20` core, `SHA256`/`SHA3_256`/`BLAKE3`/`Poseidon2`/`Ascon` permutation, `SPECK` rounds, `pulp` SIMD, `wgpu` GPU | Zero-alloc fixed-limb performance (11×–32× faster than Python), assembly-level constant-time guarantees, and `dudect` (`\|t\| < 4.5`) |
| **Layer 1 — Self-Hosted `.oven` Stdlib** | Pure `.oven` (`stdlib/*.oven`, embedded in `oven` + distributable via `oven pantry`) | Modes & Padding (`AES-CBC`, `AES-CTR`, `HMAC`, `HKDF`, `EtM`, `RSA-OAEP`, `RSA-PSS`), Composite Crypto (`ElGamal`, `Schnorr`, `Shamir`, `FROST`, `AdaptorSig`, `TraitorTracing` PLBE loop, `BroadcastEnc`, `IPFE`, `ABE`, `PathORAM`, `VDF`/`TLP`), Interactive Protocols (`PSI`/`PSI-CA`/`PSI-SUM`, `OT`, `TLS 1.3`, `Needham–Schroeder–Lowe`, `Signal Double Ratchet`, `MLS TreeKEM`, `Helios Mixnet`) | Removes black-box opacity: `oven bake`, `oven attack`, `symbolic_msr`, `oven trace --into-primitives`, and `oven cook --to latex` inspect, prove, falsify, and typeset ProofOven's own stdlib with near-zero runtime penalty (expensive math still runs in Layer 0 Rust) |

---

## 2. Phased Migration Waves

### Wave 8.1 — Embedded `.oven` Stdlib Loader & Differential Equivalence Harness
- Embed `stdlib/*.oven` directly into the `oven` binary (`include_str!`) with lazy `OnceLock` compilation into bytecode chunks (zero external filesystem dependency, full `wasm32` `/playground` support).
- Enforce a mandatory **differential parity gate**: every migrated `.oven` module must match its prior Rust implementation bit-for-bit on all NIST/RFC/Wycheproof KATs and randomized fuzz inputs, with `< 1.15×` wall-time overhead on composite calls.

### Wave 8.2 — Modes, Padding & Composite Primitives in `.oven`
- Migrate `HMAC`, `HKDF`, `AES-CBC`/`CTR`/`CFB`/`OFB`/`EtM`, `RSA_OAEP` / `RSA_PSS` padding layers (on top of Layer 0 `mod_pow` + `SHA256`), `ElGamal`, `Schnorr`, `Shamir`, `FROST`, `AdaptorSig`, `TraitorTracing` (PLBE binary-search tracer), `BroadcastEnc` (NNL01 cover), `PathORAM`, and `VDF`/`TLP` orchestration into `stdlib/*.oven`.
- Pair every migrated module with an inline `theorem` certified at **L3 (`✓ BAKED`, 0 admits, 0 `sorry`)** via Phase 6's semantic game lowering!

### Wave 8.3 — Self-Hosted Protocol Library & Continuous Self-Verification
- Ship audited, L3-certified interactive protocol modules (`std.proto.{PSI, PSI_CA, PSI_SUM, OT, TLS13, NSL, SignalDoubleRatchet, MLSTreeKEM, HeliosMixnet, ZKCP}`) directly in `.oven`, complete with paired broken educational mutants (`std.proto.broken.*`) and auto-generated `oven cook --to latex` reference figures.
- Wire **`oven verify-artifact stdlib/ --strict`** into CI so every commit proves ProofOven's entire self-hosted standard library from scratch (`0` admits, `0` custom axioms, 100% mutant kill rate).
- **Resolver Auto-Indexing (Pillar 6.6 Stage 2):** Automatically index every L3-certified `stdlib/*.oven` primitive and combinator into `proofoven-ir::resolve`, deriving its capability tags, assumptions, and concrete classical/quantum bit-security directly from its verified `theorem` + `refine` blocks.

---

## 3. Phase 8 Go/No-Go Exit Gates

1. **Zero-Regression Performance & KAT Gate:** All migrated `stdlib/*.oven` modules pass 100% of NIST/RFC/Wycheproof KATs, `wasm32` `/playground` execution, and stay within `≤ 1.15×` of the previous monolithic Rust wrappers on composite benchmarks (since Layer 0 kernels stay in Rust).
2. **Self-Certification Gate:** `oven verify-artifact stdlib/ --strict` achieves **`Gold / Certified`** across all shipped `stdlib/*.oven` modules (`0` `sorry`, `0` custom axioms, `0` open `admit_hop`s, and 100% kill rate on paired stdlib mutants).
3. **Full Transparency Gate:** `oven trace --into-primitives`, `oven attack`, `symbolic_msr`, and `oven cook --to latex` operate natively on every self-hosted stdlib protocol with zero black-box opacity.
