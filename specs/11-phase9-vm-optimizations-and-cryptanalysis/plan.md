# Phase 9 — Safe VM / AOT Performance Optimizations, Benchmarks v2 Modernization & Advanced Cryptanalysis (V5.0+)

> **Scope:** Consolidates two post-experimental workstreams once **Phase 7 (`proofoven-certcheck`)** and **Phase 8 (Self-Hosted `.oven` Stdlib)** stabilize on `experimental`:
> 1. **Workstream 9.1 — Safe VM (`oven roast`) & AOT Optimizations + Benchmarks v2 Rewrite:** Beat Python on **100% of workloads** (including pure scalar tight loops like `B1`) while preserving `#![forbid(unsafe_code)]`, `wasm32`, zero leaks, and constant-time hygiene.
> 2. **Workstream 9.2 — Advanced Cryptanalysis Tracks (moved from former Phase 7):** Generic Multivariate Coppersmith, Bounded Spec Symbolic Checker, Generic Symmetric Cipher Front-End, and SIQS/GNFS boundary.

---

## 1. Workstream 9.1 — Safe VM (`oven roast`) & AOT Optimizations (`O1`–`O6`)

| ID | Optimization (`#![forbid(unsafe_code)]`) | Target Bottleneck | Expected Speedup | Safety Contract |
| :---: | :--- | :--- | :--- | :--- |
| **O1** | **Pure Small-Function Bytecode Inlining** (`vm.rs`) | Eliminates frame push/pop overhead on 80k+ tiny helper calls (`f_round`, `rotl32`, `gf_mul`) | **2.5×–4× on `B1` VM** (`424 ms → ~120 ms`) | Non-recursive pure functions (`<= 25` AST nodes, no `log`/`print`/`abort`/protocol calls, disabled on `@constant_time`). |
| **O2** | **Unboxed `VmVal::IntList(Arc<Vec<i64>>)` & `ByteList(Arc<Vec<u8>>)`** | Removes 24-byte `Value` enum boxing inside hot list comprehensions (`caesar_enc`, `vigenere_enc`, `sub_bytes`) | **2×–3× on `B1` & `B2` VM** (`B1` → `~50–70 ms`, ~3× faster than Python!) | Acyclic `Arc` + copy-on-write `Arc::make_mut` (zero cycles/leaks); auto-promotes to generic `Value::List` on heterogeneous writes. |
| **O3** | **Broadened Pure LUT Synthesis (`fn(Byte\|Nat) -> Byte` + 1-const-arg `gf_mul(2, x)`)** | Enables automatic 256-byte LUT lookup even when `sbox` accepts `Nat` or `gf_mul` takes a constant multiplier | **20×–40× on `B2` VM** (`2,583 ms → ~60–100 ms`) | Strictly disabled on `@constant_time` or impure functions; guarded by `0 <= x < 256` bounds check. |
| **O4** | **Width-Aware `VmVal::Word32(u32)` / `Word64(u64)` + Native `RotL32`/`RotR32` Ops** | Eliminates `& 0xFFFFFFFF` masking & 3-op software rotates in Feistel/ARX ciphers (`b01.oven`, SPECK, ChaCha) | **1.3×–1.5× on `B1` / ARX** + cleaner syntax (`v <<< 7`) | Zero-allocation copy variants fitting inside the 16-byte `VmVal` enum (`const assert size_of <= 16`). |
| **O5** | **Fused Comprehension Peephole Opcodes (`MapIntListMod`, `MapByteLut`, `ZipXorBytes`)** | Collapses 10+ bytecodes/element down to one tight safe Rust loop on hot list transforms | **1.5×–2.5× on `B1` / `B2`** | Compiler peephole with generic fallback; verified bit-exact against AST interpreter. |
| **O6** | **`rust_codegen.rs` AOT Lowering for `GF(2^8)` / `Matrix` / `Word32` / `Byte` LUTs** | Compiles the 30-LOC idiomatic `b02.oven` directly to native stack-array Rust via `oven cook --to bin` | Keeps **`~3.5 ms` AOT** on 30-LOC `b02.oven` | `#![forbid(unsafe_code)]`, stack arrays `[u8; 4]` / `u8` LUTs, verified against AST & VM. |

### Benchmarks v2 Modernization & Expansion
- Rewrite `benchmarks/v2/b02_aes128/b02.oven` from 98 LOC (raw `Int` + `& 0xFF`) to ~30 LOC idiomatic `GF(2^8)` / `Matrix` / `Byte` / `<<<` / `|>` syntax.
- Rewrite `benchmarks/v2/b01_classics/b01.oven` using width-aware `Word32` + `<<<` (zero `& 0xFFFFFFFF` masks).
- Add Phase 6–8 workloads: **`B11`** (Observational/Trace Equivalence vs. Tamarin/DeepSec), **`B12`** (`AC4` linear-first ZK + CLAASP symmetric trails), **`B13`** (152-rule `egglog` + `proofoven-certcheck` vs. Lean 4 + `oven resolve`), and **`B14`** (Self-Hosted Layer-1 `.oven` Stdlib overhead check).

---

## 2. Workstream 9.2 — Advanced Cryptanalysis Tracks *(Moved from Former Phase 7)*

- **Generic Multivariate Coppersmith Engine (`proofoven-lattice`):** Parameterized multivariate small-root lattice driver (monomial shifts, deterministic budget, resultant/linear-algebra root extraction) covering Ernst/Blomer–May partial-`d`/`dp`/`dq` families, higher-degree affine linear-padded Håstad (`e > 9`), and structured-prime Coppersmith variants. Every candidate root is independently re-verified (`reexecuted_verified: true`), with positive/negative fixture matrices and honest skipped-bound horizons.
- **Bounded Protocol/Spec Symbolic Checker (`proofoven-cryptanalysis::proto_falsify`):** Finite-session Dolev–Yao reachability over existing `.oven` protocol/scenario semantics and traces for secrecy, injective agreement, replay, and correspondence — zero new syntax; emits concrete replayable counterexample traces and bounded horizons (distinct from Phase 5's unbounded Horn/MSR and Phase 6's `trace_equiv` engine).
- **Generic Symmetric Cipher Front-End:** Generic SPN/Feistel/ARX/Sponge model loader (stdlib/JSON/`.oven` maps) lowering directly into existing `BitWordIR` and MILP/SAT/`QF_BV`/LRAT paths without grammar changes, with model-translation differential tests and LRAT optimality certs.
- **Moderate Factoring & GNFS Boundary:** Pure-Rust SIQS with deterministic caps and `BRK-RSA-SIQS` independent re-verification; GNFS kept strictly out of core as an explicit `unmodeled_attack_classes` entry or optional isolated pantry pack.

---

## 3. Phase 9 Go/No-Go Exit Gates

1. **Performance Gate:** `oven roast` (VM) beats Python 3 on **100%** of `B1`–`B9` workloads (including `B1 N=5000` `< 100 ms` vs. Python `188.5 ms`, and `B2 N=500` `< 120 ms` vs. Python `3,163 ms`); `oven cook --to bin` on 30-LOC `b02.oven` stays `< 5 ms`.
2. **Safety & Zero-Seam Parity Gate:** `#![forbid(unsafe_code)]`, `size_of::<VmVal>() <= 16`, `size_of::<Op>() <= 16`, 100k-iteration flat-RSS leak check (`<= +2 MiB`), 100% `AST == VM == AOT == SIMD` parity, `O1`/`O3` bypassed on `@constant_time`, and `./scripts/check_binary_ct.sh` 4/4 green.
3. **Cryptanalysis Verification Gate:** Every Workstream 9.2 engine is `#![forbid(unsafe_code)]`, `wasm32`-clean, deterministically budgeted, independently re-verified (`reexecuted_verified: true`), and backed by positive/negative fixture matrices.
