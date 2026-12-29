# Round-3 Deep Exploration #3: GPU/Parallel Kernels (`gpu_kernels.rs`), Math Library (`math.rs`) & Bytecode VM (`vm.rs`)

- **Scope:**
  - `compiler/crates/proofoven-eval/src/gpu_kernels.rs` (2,185 LOC) and its callers in `stdlib/math.rs`, `stdlib/self_hosted.rs`, `stdlib/trace_primitives.rs`, and `stdlib/zk_and_helpers.oven`.
  - `compiler/crates/proofoven-eval/src/stdlib/math.rs` (2,645 LOC) and `compiler/crates/proofoven-eval/src/stdlib/mod.rs` (1,960 LOC).
  - `compiler/crates/proofoven-eval/src/vm.rs` (6,005 LOC) — systematic differential parity audit against the AST tree-walker (`compiler/crates/proofoven-eval/src/eval.rs`).
- **Binary Under Test:** `compiler/target/release/oven --format plain` (`oven 0.5.1`, commit `488acf9`; no rebuilds performed). All VM reproducers verified to execute on the bytecode VM via `--vm-strict` (exit `0` on non-failing controls) and differentially compared against AST-walker fallback functions (`if false: _ <-$ uniform(0..2)`).
- **Independent Ground Truth:** Python 3 exact arbitrary-precision arithmetic, direct $O(n^2)$ DFT mod 3329, exact Lagrange interpolation, Baillie-PSW/exact primality & Euler totient, and exact `eval.rs` tree-walker semantics.
- **Deduplication:** Strictly filtered against `specs/17-verified-reliability/reports/gate-G-A.md` §4, `specs/17-verified-reliability/exploration/deep_eval_stdlib.md` (`DEEP-EVAL-01`..`21`, incl. `DEEP-EVAL-09`, `DEEP-EVAL-13`, `DEEP-EVAL-16`, `DEEP-EVAL-18`), `specs/17-verified-reliability/exploration/r2_advanced_stdlib_kats.md` (`R2-STD-01`..`13`, incl. `R2-STD-06`, `R2-STD-07`, `R2-STD-12`), and `specs/17-verified-reliability/exploration/r2_cryptographer_workflows.md` (`R2-UX-01`..`12`, incl. `R2-UX-03`).

---

## 1. Summary Table of New Findings (`R3-VM-01`..`R3-VM-15`)

Counts: **1 CRITICAL · 9 HIGH · 5 MED** (`15` new distinct findings: `14` empirically confirmed live, `1` hybrid confirmed + `(read-only)` shader inspection).

| ID | Class (§6) | Severity | One-Line Summary | Status |
|---|---|---|---|---|
| `R3-VM-01` | `SOUND-FP` / `FAIL-OPEN` | **CRITICAL** | `value_to_bytes_compact` (`stdlib/mod.rs:175-190`) drops `Sign::Minus` on all negative `Int`/`BigInt`, causing universal collision pairs `H(-x) == H(x)` across `SHA256`, `SHA3_256`, `BLAKE3`, `merkle_root` (both Layer-1 `n <= 512` and parallel Layer-0 `n > 512`), and `transcript_encode`. | **CONFIRMED** |
| `R3-VM-02` | `TRANSLATION-UNSOUND` | **HIGH** | VM vs AST-walker divergence on bare-identifier map keys (`vm.rs:1851-1860` vs `eval.rs:3950-3961`): AST resolves bare keys against globals and stdlib (`{ min: 0, keys: "pk" }` → `{<fn keys>: "pk", <fn min>: 0}`; `{ k: 42 }` → `{secret_key: 42}`), whereas VM only checks locals (`{keys: "pk", min: 0}`, `{k: 42}`). | **CONFIRMED** |
| `R3-VM-03` | `TRANSLATION-UNSOUND` | **HIGH** | VM silently scrambles argument order on locally shadowed stdlib-named calls (`vm.rs:1935-1940`): `lower_named_stdlib_args("AES_GCM.encrypt", args)` runs *before* `lookup_local("AES_GCM")`, permuting `(pt=1, key=2, nonce=3, aad=4)` into `(2, 3, 4, 1)` (`vm: 2341` vs `ast: 1234`). | **CONFIRMED** |
| `R3-VM-04` | `TRANSLATION-UNSOUND` | **HIGH** | Four VM call-dispatch divergences in `Op::CallDirect` (`vm.rs:5167-5188`) and `Op::CallGlobal` sbox fast path (`vm.rs:5585-5625`): (a) `CallDirect` rejects calls omitting default parameters; (b) `CallDirect` & sbox fast path reject wrapping `Bits(8)` args (`256`); (c) sbox fast path silently truncates out-of-range `: Byte` table returns (`300` → `0x2c`); (d) sbox fast path ignores global shadowing (`S = fake_s`). | **CONFIRMED** |
| `R3-VM-05` | `TRANSLATION-UNSOUND` / `FAIL-OPEN` | **HIGH** | VM `pure_byte_lut_eligible` cache (`vm.rs:2324-2404`, `5146-5166`) omits stdlib names (`gf_mul`, `X`) from `vm_lut_watched_globals` (serving stale cached `0x06`/`0x03` after shadowing while AST returns `0x63`/`0x62`) and charges only 1 step per LUT hit, bypassing `--max-steps 200` (`410` vs AST step-limit abort). | **CONFIRMED** |
| `R3-VM-06` | `TRANSLATION-UNSOUND` / `TYPE-ERASURE` | **HIGH** | VM short-circuit `and`/`or` (`vm.rs:1615-1628`, `4100-4120`) skips `as_bool()` validation on the RHS: `true and x` (`x=42`) and `false or x` (`x=99`) return raw `Int` `42`/`99` (`rc=0`) in VM while erroring (`expected Bool, got Int`, `rc=1`) in AST-walker. | **CONFIRMED** |
| `R3-VM-07` | `TRANSLATION-UNSOUND` | **HIGH** | VM `Stmt::Loop` (`vm.rs:1428-1455`) omits `restore_init_after_optional`: conditionally breaking before assigning a global-shadowing local emits `Op::LoadLocal` instead of `Op::LoadLocalOrGlobal`, crashing with `undefined local variable at slot 1` (`rc=1`) when AST returns the global (`100`). | **CONFIRMED** |
| `R3-VM-08` | `ROBUSTNESS` | **HIGH** | Live Rust panics (`rc=101`, `index out of bounds`) in `math.rs` linear algebra on ragged 2D lists: `mat_mul([[1,2],[3]], [[1],[2]])`, `mat_mul([[1,2]], [[1,2],[3]])`, `rref([[1,2],[3]], 5)`, and `det([[1,2],[3]], 5)` crash the binary without rectangularity checks. | **CONFIRMED** |
| `R3-VM-09` | `SOUND-FP` / `SOUND-FN` | **HIGH** | 2-arg `det(M, p)` (`math.rs:2102-2107`) never checks `rows == cols` before calling `rref_mod`, silently computing bogus determinants for non-square matrices (`det([[1,2,3],[4,5,6]], 5) == 2`, `det([[1,2],[3,4],[5,6]], 5) == 0`), contradicting 1-arg `det(M)`. | **CONFIRMED** |
| `R3-VM-10` | `ROBUSTNESS` / `SOUND-FN` | **HIGH** | 64-bit `idx as usize` truncation and 128-bit shift wrap in indexing (`vm.rs:2567-2613`, `5605`; `eval.rs:4274-4335`): `xs[2^64]`, `xs[-(2^64)-3]`, and `sbox S(2^64)` wrap to index `0` (`10`) instead of out-of-bounds; `5[128]` wraps shift mod 128 (`1`) and `5[-1]` clamps to `0` (`1`). | **CONFIRMED** |
| `R3-VM-11` | `TRANSLATION-UNSOUND` | **MED** | VM `m.len()` shortcut (`vm.rs:1945-1951`) compiles to `Op::FieldGet("len")`, diverging from AST-walker on maps containing a `"len"` key (`{ len: 999 }.len()` → `999` in VM vs `1` in AST; `{ len: mylen }.len()` → `<fn fn:mylen>` in VM vs `1` in AST). | **CONFIRMED** |
| `R3-VM-12` | `SOUND-FN` / `FAIL-OPEN` | **MED** | Numeric precision & equality/set invariant bugs in `math.rs` & `stdlib/mod.rs`: `max([2^60, 2^60+1, 0.0])` returns `2^60`; `2^53 == float(2^53)` and `2^53+1 == float(2^53)` are both `true` while `2^53 == 2^53+1` is `false`; `(2^128) == 1.0` errors while `(2^126) == 1.0` returns `false`; `len(set([1, 1.0])) == 2` and `len(set([Z(5)(1), 6])) == 2` despite `==` being `true`. | **CONFIRMED** |
| `R3-VM-13` | `SOUND-FN` / `ROBUSTNESS` | **MED** | 3-arg `range(2^127-2, 2^127-1, 2)` wraps `i128` `cur += step` past `i128::MAX` to `i128::MIN` (`math.rs:1955-1970`), looping 1,000,000× and failing instead of returning `[2^127-2]`; `totient((2^61-1)*(2^89-1))` runs unbounded Pollard-rho (>20 s CPU stall), bypassing `--max-steps 50`. | **CONFIRMED** |
| `R3-VM-14` | `FAIL-OPEN` / `TYPE-ERASURE` | **MED** | Typed `Matrix(Z(q), ...)` / `Matrix(GF(2^n), ...)` row and cell assignments (`vm.rs:4706, 4877`; `eval.rs:3650, 9047`) use `.unwrap_or(...)`, silently swallowing field-coercion errors and storing `"bad"` inside a `Z(7)` matrix. | **CONFIRMED** |
| `R3-VM-15` | `ROBUSTNESS` / `DRIFT` | **MED** | GPU/parallel kernel gaps (`gpu_kernels.rs`, `math.rs:2306-2435`, `self_hosted.rs:2974`): `ntt`/`intt`/`NTT_trace` reject `BigInt` (`2^130`) via `as_i128()?`; `merkle_root` & `batch_ec_mul` silently ignore invalid `device="banana"` unlike `ntt`; `(read-only)` `MERKLE_PAIR_HASH_WGSL` (`gpu_kernels.rs:256-361`) is unwired and omits the `0x01` domain byte used by `merkle_root_blake3`. | **CONFIRMED** + `(read-only)` |

---

## 2. Detailed Findings (§6 Format)

### `R3-VM-01` — `value_to_bytes_compact` Drops Minus Sign on Negative `Int`/`BigInt`, Creating Universal Hash & Merkle Collisions `H(-x) == H(x)`
- **Class:** `SOUND-FP` / `FAIL-OPEN` · **Severity:** **CRITICAL**
- **Location:** `compiler/crates/proofoven-eval/src/stdlib/mod.rs:175-190` (invoked by `SHA256`, `SHA3_256`, `BLAKE3`, `merkle_root` Layer-1 `__l0_to_bytes_compact`, `merkle_root_blake3` parallel Layer-0, and `transcript_encode`).
- **Code Snippet (`compiler/crates/proofoven-eval/src/stdlib/mod.rs:175-190`):**
  ```rust
  Value::Int(n) => {
      if *n == 0 {
          Ok(vec![0])
      } else if *n >= 0 && *n <= 0xff {
          Ok(vec![*n as u8])
      } else {
          let (_, bs) = BigInt::from(*n).to_bytes_be();
          Ok(bs)
      }
  }
  Value::BigInt(b) => {
      if b.is_zero() {
          Ok(vec![0])
      } else {
          let (_, bs) = b.abs().to_bytes_be();
          Ok(bs)
      }
  }
  ```
- **Observed vs. Expected:**
  - `BigInt::to_bytes_be()` returns `(Sign, Vec<u8>)` where the byte vector encodes only the magnitude $|n|$. Discarding the `Sign` tuple element causes every negative integer `-x` (both `Int` and `BigInt`) to serialize to the exact same byte string as `+x`.
  - Consequently, `SHA256(-1) == SHA256(1)`, `BLAKE3(-5) == BLAKE3(5)`, `SHA3_256(-42) == SHA3_256(42)`, `merkle_root([-1, -2]) == merkle_root([1, 2])`, `merkle_root([-(2^200)]) == merkle_root([2^200])`, and `transcript_encode([-1]) == transcript_encode([1])` all evaluate to `true` — trivially breaking collision resistance (`CRHF`) on signed integers (e.g., lattice signatures, Fiat–Shamir transcripts over centered residues, or signed secret shares).
  - Expected: Either reject raw signed integers in byte-oriented hash/Merkle functions (requiring explicit encoding) or encode the sign bit/tag canonically so `-x` and `+x` have disjoint encodings.
- **Minimal Repro & Command:**
  ```oven
  // repro_neg_hash.oven
  print("sha256_neg_eq:", SHA256(-1) == SHA256(1))
  print("blake3_neg_eq:", BLAKE3(-5) == BLAKE3(5))
  print("sha3_neg_eq:", SHA3_256(-42) == SHA3_256(42))
  print("merkle_neg_eq:", merkle_root([-1, -2]) == merkle_root([1, 2]))
  print("merkle_bigint_neg_eq:", merkle_root([-(2^200)]) == merkle_root([2^200]))
  print("te_neg:", transcript_encode([-1]) == transcript_encode([1]))
  ```
  - Command: `compiler/target/release/oven --format plain roast repro_neg_hash.oven`
  - Real Output (`rc = 0`):
    ```text
    sha256_neg_eq: true
    blake3_neg_eq: true
    sha3_neg_eq: true
    merkle_neg_eq: true
    merkle_bigint_neg_eq: true
    te_neg: true
    ```
  - Independent Python Ground Truth: For any collision-resistant hash $H$ over $\mathbb{Z}$, $H(-1) \ne H(1)$ (e.g. Python `hashlib.sha256((-1).to_bytes(2, 'big', signed=True)).digest() != hashlib.sha256((1).to_bytes(2, 'big', signed=True)).digest()`).
- **Control:** `RandomOracle(-7) == RandomOracle(7)` returns `false` because `RandomOracle` formats via `to_display_string()` (which preserves `'-'`). Positive distinct integers `SHA256(1) == SHA256(2)` return `false`.
- **Family Search:** Affects every consumer of `value_to_bytes_compact` (`SHA256`, `SHA3_256`, `BLAKE3`, `merkle_root` both `n <= 512` and `n > 512`, `transcript_encode`, `HMAC_SHA256` message/key coercion where compact bytes are used).
- **Proposed Fix:** Prefix signed integers in `value_to_bytes_compact` with an explicit sign/type byte (e.g., `0x00` for non-negative, `0x01` for negative) or reject negative integers in byte-serialization contexts unless explicitly encoded via two's-complement/signed codecs.

---

### `R3-VM-02` — VM vs AST-Walker Divergence on Bare-Identifier Map Keys (Globals & Stdlib Names)
- **Class:** `TRANSLATION-UNSOUND` · **Severity:** **HIGH**
- **Location:**
  - `compiler/crates/proofoven-eval/src/vm.rs:1851-1860` (`Compiler::compile_expr`, `Expr::Map`)
  - `compiler/crates/proofoven-eval/src/eval.rs:3946-3965` (`EvalSession::eval_expr_map`)
- **Code Snippet:**
  ```rust
  // vm.rs:1851-1860 — checks ONLY locals!
  Expr::Ident(s) => {
      if self.lookup_local(s).is_some() {
          self.compile_expr(k)?;
      } else {
          let c = self.intern_const(Value::Str(s.clone()))?;
          self.emit(Op::LoadConst(c));
      }
  }
  // eval.rs:3950-3960 — checks locals, globals, AND stdlib!
  Expr::Ident(s) => {
      if let Some(bound) = self.lookup_var(s) {
          match bound { Value::Str(st) => st, other => other.to_display_string() }
      } else { s.clone() }
  }
  ```
- **Observed vs. Expected:**
  - In the AST-walker (`eval.rs`), any bare identifier key in `{ k: v }` is evaluated if `k` matches *any* local, top-level global, or stdlib symbol (`X`, `min`, `max`, `len`, `keys`, `map`, `set`, `list`, `int`, `str`, `bytes`, `bits`, etc.). Thus `{ min: 0, max: 10, len: 5, keys: "pk" }` becomes `{<fn keys>: "pk", <fn len>: 5, <fn max>: 10, <fn min>: 0}`, and with global `k = "secret_key"`, `{ k: 42, X: 7 }` becomes `{2: 7, secret_key: 42}`.
  - In the Bytecode VM (`vm.rs`), `compile_expr` checks only `self.lookup_local(s)` and emits literal strings for all non-local identifiers, returning `{keys: "pk", len: 5, max: 10, min: 0}` and `{X: 7, k: 42}`.
  - Expected: AST-walker and Bytecode VM must agree 100% on map literal key semantics (ideally bare identifier keys should always be literal field names like JSON/JS/Rust structs, with explicit `[expr]: val` or string keys for dynamic keys).
- **Minimal Repro & Command:**
  ```oven
  // repro_map_keys.oven
  k = "secret_key"
  fn f_vm() -> Map:
    return { k: 42, X: 7, min: 0, keys: "pk" }

  fn f_ast() -> Map:
    if false:
      _ <-$ uniform(0..2)
    return { k: 42, X: 7, min: 0, keys: "pk" }

  print("vm:", f_vm())
  print("ast:", f_ast())
  ```
  - Command: `compiler/target/release/oven --format plain roast repro_map_keys.oven`
  - Real Output (`rc = 0`):
    ```text
    vm: {X: 7, k: 42, keys: "pk", min: 0}
    ast: {2: 7, <fn keys>: "pk", <fn min>: 0, secret_key: 42}
    ```
  - Ground truth / `--vm-strict`: Verified `f_vm` executes on VM under `--vm-strict` (`rc = 0`). Both implementations of identical ProofOven code must produce equal `Map` values.
- **Control:** Using explicit quoted keys `{ "k": 42, "min": 0 }` produces identical maps `{k: 42, min: 0}` in both VM and AST-walker.
- **Family Search:** Affects every bare-key map literal referencing a top-level constant or any of ~100 stdlib identifiers (`len`, `min`, `max`, `keys`, `values`, `map`, `set`, `list`, `int`, `str`, `bytes`, `bits`, `X`, `Z`, `inv`, `det`, `sort`, etc.), including `{ map: mymap }.map(5)` which succeeds in VM (`105`) and crashes in AST (`field 'map' not found on map`).
- **Proposed Fix:** Align `eval_expr_map` and `vm.rs` to one consistent rule: either always treat bare `Expr::Ident(s)` map keys as literal string keys `s` (recommended, matching struct/record expectations and eliminating stdlib-name collisions), or have VM check globals dynamically if dynamic resolution is intended.

---

### `R3-VM-03` — VM Silently Permutes Arguments When Calling a Locally Shadowed Variable with Stdlib-Matching Named Arguments
- **Class:** `TRANSLATION-UNSOUND` · **Severity:** **HIGH**
- **Location:** `compiler/crates/proofoven-eval/src/vm.rs:1935-1940` (`Compiler::compile_call`)
- **Code Snippet (`compiler/crates/proofoven-eval/src/vm.rs:1935-1940`):**
  ```rust
  let lowered_args;
  let args = if args.iter().any(|a| a.name.is_some()) {
      let full = callee_path?;
      lowered_args = lower_named_stdlib_args(&full, args)?;
      &lowered_args[..]
  } else {
      args
  };
  ```
- **Observed vs. Expected:**
  - `compile_call` checks `lower_named_stdlib_args(&full, args)` *before* checking whether the root identifier (`AES_GCM`) is shadowed by a local variable or function parameter (`self.lookup_local(root).is_some()`).
  - When a local variable named `AES_GCM` holds a map `{ encrypt: custom_enc }` where `custom_enc(pt, key, nonce, aad)` has parameters in a different order than stdlib `AES_GCM.encrypt(key, nonce, aad, pt)`, the VM silently strips the argument names and reorders `(pt=1, key=2, nonce=3, aad=4)` into positional `(2, 3, 4, 1)`!
  - Expected: Named-argument lowering for stdlib signatures must NEVER fire when the callee root is shadowed by a local variable (or bail out to AST-walker / check shadowing at runtime).
- **Minimal Repro & Command:**
  ```oven
  // repro_shadow_named.oven
  fn custom_enc(pt: Int, key: Int, nonce: Int, aad: Int) -> Int:
    return pt * 1000 + key * 100 + nonce * 10 + aad

  fn f_vm(AES_GCM):
    return AES_GCM.encrypt(pt = 1, key = 2, nonce = 3, aad = 4)

  fn f_ast(AES_GCM):
    if false:
      _ <-$ uniform(0..2)
    return AES_GCM.encrypt(pt = 1, key = 2, nonce = 3, aad = 4)

  obj = { encrypt: custom_enc }
  print("vm:", f_vm(obj), "ast:", f_ast(obj))
  ```
  - Command: `compiler/target/release/oven --format plain roast repro_shadow_named.oven`
  - Real Output (`rc = 0`):
    ```text
    vm: 2341 ast: 1234
    ```
  - Ground truth: Named binding `pt=1, key=2, nonce=3, aad=4` must evaluate `1*1000 + 2*100 + 3*10 + 4 = 1234` (as AST-walker computes).
- **Control:** Renaming parameter `AES_GCM` to `scheme_obj` causes `lower_named_stdlib_args` to return `None`, falling back cleanly and printing `1234` in both functions.
- **Family Search:** Affects every stdlib path registered in `proofoven_ir::stdlib_api::lookup_arg_order` (`AES_GCM.*`, `ChaCha20_Poly1305.*`, `AES_CTR.*`, `AES_CMAC.*`, `HMAC_SHA256`, etc.) whenever locally shadowed or overridden via global/using bindings.
- **Proposed Fix:** Guard `lower_named_stdlib_args` behind `self.lookup_local(root).is_none()` and a runtime check that `root` has not been shadowed in `scopes[0]` or `using_stack` (or pass named-argument metadata through `Op::CallValue`).

---

### `R3-VM-04` — Four VM Call-Dispatch Divergences in `Op::CallDirect` and `Op::CallGlobal` S-Box Fast Path
- **Class:** `TRANSLATION-UNSOUND` · **Severity:** **HIGH**
- **Location:**
  - `compiler/crates/proofoven-eval/src/vm.rs:5167-5188` (`Op::CallDirect`)
  - `compiler/crates/proofoven-eval/src/vm.rs:5582-5625` (`Op::CallGlobal` sbox fast path)
- **Code Snippet (`vm.rs:5167-5188` & `5585-5620`):**
  ```rust
  // CallDirect: misses omitted default params AND misses callee.param_is_bits8!
  if argc != callee.params { bail_err!(format!("missing required argument(s)...")); }
  ...
  if callee.param_is_byte.get(i).copied().unwrap_or(false) {
      match v.as_u8() { ... } // should use as_u8_wrapping() when callee.param_is_bits8[i]!
  }
  // CallGlobal sbox fast path: checks session.sboxes BEFORE scopes[0], misses Bits(8)
  // input wrapping, and silently masks `: Byte` return values with `(v & 0xFF) as u8`!
  if let Some(sbox) = session.sboxes.get(name.as_str()) { ... }
  ```
- **Observed vs. Expected:**
  1. **Default parameters (`CallDirect`):** `fn g(x: Int, y: Int = 10) -> Int: return x + y` succeeds as `g(5) == 15` at top-level and inside AST-walker functions (`eval.rs:5095`), but fails inside VM functions with `error: missing required argument(s) in call to 'g': expected 2, got 1`.
  2. **`Bits(8)` parameter wrapping (`CallDirect` & sbox fast path):** `fn g(x: Bits(8)) -> Int: return int(x)` called with `256` wraps to `0` at top-level (`exec_vm_inner` entry checks `param_is_bits8`) and in AST-walker, but fails in VM `CallDirect` with `Byte value out of range: 256 is not in 0..=255`. Identically, `sbox S(x: Bits(8)) -> Bits(8)` called with `256` returns `255` at top-level and AST-walker, but errors in VM (`Byte value out of range: 256`).
  3. **S-box `: Byte` return truncation:** `sbox S(x: Byte) -> Byte = [300, 1, 2, 3]` returns `0x2c` (44) silently in VM (`(v & 0xFF) as u8`) while AST-walker (`eval.rs:5215`) rejects it with `Byte value out of range: 300 is not in 0..=255`.
  4. **S-box global shadowing:** After `S = fake_s` (returning `Byte(99)`), AST-walker returns `99`, whereas VM `Op::CallGlobal` checks `session.sboxes` *before* `session.scopes[0]` and keeps returning `1` from the original table.
- **Minimal Repro & Command:**
  ```oven
  // repro_call_dispatch.oven (4 sub-cases tested individually)
  // (a) Default arg:
  fn g_def(x: Int, y: Int = 10) -> Int:
    return x + y
  fn f_vm_def() -> Int:
    return g_def(5)
  // (b) Bits(8) CallDirect:
  fn g_b8(x: Bits(8)) -> Int:
    return int(x)
  fn f_vm_b8() -> Int:
    return g_b8(256)
  // (c) S-box ret Byte overflow:
  sbox S_over(x: Byte) -> Byte = [300, 1, 2, 3]
  fn f_vm_over() -> Byte:
    return S_over(Byte(0))
  // (d) S-box global shadow:
  sbox S_sh(x: Byte) -> Byte = [0, 1, 2, 3]
  fn fake_s(x: Byte) -> Byte:
    return Byte(99)
  fn f_vm_sh() -> Int:
    return int(S_sh(Byte(1)))
  fn f_ast_sh() -> Int:
    if false:
      _ <-$ uniform(0..2)
    return int(S_sh(Byte(1)))
  a = (f_vm_sh(), f_ast_sh())
  S_sh = fake_s
  b = (f_vm_sh(), f_ast_sh())
  print("shadow_before:", a, "shadow_after:", b)
  ```
  - Commands & Real Outputs:
    - `(a)` `f_ast_def()` → `15` (`rc=0`); `f_vm_def()` → `rc=1`: `error: missing required argument(s) in call to 'g': expected 2, got 1`
    - `(b)` `g_b8(256)` & `f_ast_b8()` → `0` (`rc=0`); `f_vm_b8()` → `rc=1`: `error: Byte value out of range: 256 is not in 0..=255` (and for `sbox S(x: Bits(8))`: `ast: 255`, `vm: error: Byte value out of range: 256 is not in 0..=255`)
    - `(c)` `f_vm_over()` → `0x2c` (`rc=0`); `f_ast_over()` → `rc=1`: `error: Byte value out of range: 300 is not in 0..=255`
    - `(d)` `before: (1, 1) after: (1, 99)` (`rc=0`)
- **Control:** Passing both args `g_def(5, 6) == 11`, passing in-range `g_b8(10) == 10`, and table values in `0..=255` agree between VM (`--vm-strict`) and AST-walker.
- **Proposed Fix:** (a) In `Op::CallDirect`, if `argc < callee.params`, fall back to `exec_user_fn` when `omitted_defaults` holds (or bail out of `CallDirect` at compile time when `argc != target.params`). (b) Use `as_u8_wrapping()` whenever `param_is_bits8[i]` / `is_bits8_type_with_aliases` is true. (c) Validate `0..=255` for non-`Bits(8)` `: Byte` sbox returns. (d) Check `session.scopes[0]` before `session.sboxes` in `Op::CallGlobal`.

---

### `R3-VM-05` — VM `pure_byte_lut_eligible` Cache Serves Stale Values After Stdlib Shadowing & Bypasses `--max-steps`
- **Class:** `TRANSLATION-UNSOUND` / `FAIL-OPEN` · **Severity:** **HIGH**
- **Location:**
  - `compiler/crates/proofoven-eval/src/vm.rs:2324-2404` (`analyze_purity_and_luts`)
  - `compiler/crates/proofoven-eval/src/vm.rs:2913-2940, 5146-5166` (LUT fast path)
- **Code Snippet (`vm.rs:2331-2333`, `2378-2380`):**
  ```rust
  if root_scope.contains_key(&site.root) {
      gdeps.insert(site.root.clone()); // NEVER watches stdlib names not yet in root_scope!
  }
  ```
- **Observed vs. Expected:**
  - (a) `analyze_purity_and_luts` records a dependency in `vm_lut_watched_globals` ONLY if `root_scope.contains_key(name)` is already true when the function is compiled. Stdlib functions (`gf_mul`, `Byte`, `abs`, ...) and stdlib constants (`X`) live in `STDLIB_GLOBALS`, NOT `root_scope`, so they are never watched. When top-level code later shadows `gf_mul = fake_gf` or `X = 99`, `set_var` (`eval.rs:852, 872`) does not invalidate `vm_byte_luts`, causing the VM to keep returning stale cached results (`0x06`, `0x03`) while the AST-walker returns the updated values (`0x63`, `0x62`).
  - (b) Because a LUT hit skips execution and increments `step_budget_used` by only `1`, calling a pure 40-iteration `fn(Byte) -> Byte` 10 times under `--max-steps 200` succeeds in the VM (`410`, `rc=0`) while aborting with `step limit exceeded (200 steps)` (`rc=1`) in the AST-walker.
- **Minimal Repro & Command:**
  ```oven
  // repro_lut_stale.oven
  fn f_vm(x: Byte) -> Byte:
    return Byte(gf_mul(x, 2))
  fn f_ast(x: Byte) -> Byte:
    if false:
      _ <-$ uniform(0..2)
    return Byte(gf_mul(x, 2))

  a_vm = f_vm(Byte(3))
  a_ast = f_ast(Byte(3))
  fn fake_gf(a, b):
    return 99
  gf_mul = fake_gf
  print("before:", a_vm, a_ast)
  print("after:", f_vm(Byte(3)), f_ast(Byte(3)))
  ```
  - Command 1: `compiler/target/release/oven --format plain roast repro_lut_stale.oven`
    ```text
    before: 0x06 0x06
    after: 0x06 0x63
    ```
  - Command 2 (`--max-steps 200` on 10 calls to 40-iter `slow(Byte(1))`):
    - VM (`repro_lut_steps_vm.oven`): `rc = 0`, Output: `410`
    - AST (`repro_lut_steps_ast.oven`): `rc = 1`, `error: step limit exceeded (200 steps)`
- **Control:** Redefining a user-defined global `helper` already in `root_scope` *does* invalidate `vm_byte_luts` (`before: (0x06, 0x06) after: (0x37, 0x37)`).
- **Family Search:** Affects all `fn(Byte) -> Byte` pure functions referencing any stdlib function (`gf_mul`, `rotl`, `abs`, `gcd`, ...) or stdlib global (`X`) via `CallBuiltinDirect`, `CallGlobal`, `LoadGlobal`, or `LoadLocalOrGlobal`.
- **Proposed Fix:** Always insert every referenced global/builtin name (whether currently in `root_scope` or `STDLIB_GLOBALS`) into `gdeps`/`vm_lut_watched_globals`, and disable the byte LUT (or charge cached step counts per LUT entry) when `session.opts.max_steps > 0`.

---

### `R3-VM-06` — VM Short-Circuit `and`/`or` Fails to Validate Non-`Bool` RHS
- **Class:** `TRANSLATION-UNSOUND` / `TYPE-ERASURE` · **Severity:** **HIGH**
- **Location:** `compiler/crates/proofoven-eval/src/vm.rs:1615-1628, 4100-4120` (`JumpIfFalseKeep`, `JumpIfTrueKeep`)
- **Code Snippet (`vm.rs:1615-1628`):**
  ```rust
  if matches!(op, BinOp::And) {
      self.compile_expr(lhs)?;
      let jf = self.emit(Op::JumpIfFalseKeep(0));
      self.compile_expr(rhs)?; // missing Bool type validation!
      let end = self.cur_pc()?;
      self.patch_jump(jf, end);
      return Some(());
  }
  ```
- **Observed vs. Expected:**
  - When `lhs` does not short-circuit (`true and x` or `false or x`) and `x` is dynamically untyped (e.g. a function parameter without type annotation receiving `42`), `eval.rs` validates `rhs.as_bool()?` and raises `error: expected Bool, got Int`.
  - The VM simply leaves `rhs` on the stack without checking `as_bool()`, silently returning `42` (or `99`) from a boolean operator!
- **Minimal Repro & Command:**
  ```oven
  // repro_and_vm.oven vs repro_and_ast.oven
  fn f_vm(x):
    return true and x
  print(f_vm(42))
  ```
  - Command (VM): `compiler/target/release/oven --format plain roast --vm-strict repro_and_vm.oven` → `rc = 0`, Output: `42`
  - Command (AST): `compiler/target/release/oven --format plain roast repro_and_ast.oven` → `rc = 1`, `error: expected Bool, got Int`
  - Same for `false or x` with `x = 99`: VM returns `99` (`rc = 0`), AST errors `expected Bool, got Int` (`rc = 1`).
- **Control:** `false and (1 / 0 == 0)` and `true or (1 / 0 == 0)` short-circuit identically (`(false, true)`) in both VM and AST; statically typed literals `true and 42` are caught by the typechecker (`E_TYPE_MISMATCH`).
- **Proposed Fix:** Emit a `CheckBool` opcode (or validate `as_bool()`) on the RHS path of `BinOp::And` and `BinOp::Or` in `vm.rs`.

---

### `R3-VM-07` — VM `Stmt::Loop` Omits `local_always_init` Restoration, Crashing on Conditionally-Assigned Globals
- **Class:** `TRANSLATION-UNSOUND` · **Severity:** **HIGH**
- **Location:** `compiler/crates/proofoven-eval/src/vm.rs:1428-1455` (`Compiler::compile_stmt`, `Stmt::Loop`)
- **Code Snippet (`vm.rs:1443-1445`):**
  ```rust
  self.compile_block(body, false)?;
  self.emit(Op::Jump(loop_head));
  // Missing: let saved_init = self.local_always_init.clone(); ... self.restore_init_after_optional(&saved_init);
  ```
- **Observed vs. Expected:**
  - Unlike `Stmt::For` (`vm.rs:1357`) and `Stmt::While` (`vm.rs:1407`), `Stmt::Loop` never saves and restores `self.local_always_init` around the loop body.
  - If a `loop` has an early `if c: break` before assigning `x = 1` (where `x = 100` is a global), `x` is wrongly marked `local_always_init = true` after the loop, so `return x` compiles to `Op::LoadLocal(slot)` instead of `Op::LoadLocalOrGlobal`. When `c == true`, `locals[slot]` is `VmVal::Uninit`, crashing the VM with `undefined local variable at slot 1` while the AST-walker returns `100`.
- **Minimal Repro & Command:**
  ```oven
  // repro_loop_init.oven
  x = 100
  fn f_vm(c: Bool) -> Int:
    loop:
      if c:
        break
      x = 1
      break
    return x

  fn f_ast(c: Bool) -> Int:
    if false:
      _ <-$ uniform(0..2)
    loop:
      if c:
        break
      x = 1
      break
    return x

  print("ast_true:", f_ast(true))
  print("vm_false:", f_vm(false))
  print("vm_true:", f_vm(true))
  ```
  - Command: `compiler/target/release/oven --format plain roast repro_loop_init.oven`
  - Real Output (`rc = 1`): `f_ast(true)` succeeds (`100`), `f_vm(false)` succeeds (`1`), `f_vm(true)` crashes with `error: undefined local variable at slot 1`.
- **Control:** Replacing `loop:` with `while true:` restores `local_always_init` and returns `100` in both VM and AST-walker.
- **Proposed Fix:** Save `let saved_init = self.local_always_init.clone();` before `self.compile_block(body, false)?` in `Stmt::Loop` and call `self.restore_init_after_optional(&saved_init);` afterward (unless no `break` precedes the assignment, conservatively restoring `saved_init` whenever `break_patches` is non-empty).

---

### `R3-VM-08` — Live Rust Panics (`rc=101`) in `math.rs` Matrix Operations on Ragged 2D Lists
- **Class:** `ROBUSTNESS` · **Severity:** **HIGH**
- **Location:**
  - `compiler/crates/proofoven-eval/src/stdlib/math.rs:1104-1129` (`mat_mul_big` — panics at line 1139 in compiled binary due to line offset / indexing `a[i][k]` and `b[k][j]`)
  - `compiler/crates/proofoven-eval/src/stdlib/math.rs:1131-1182` (`rref_mod` — panics indexing `m[r][c]`)
- **Code Snippet (`math.rs:1137-1142`):**
  ```rust
  let cols = m[0].len();
  for r in 0..rows {
      for c in 0..cols {
          m[r][c] = mod_norm(&m[r][c], p); // PANICS if m[r].len() < m[0].len()!
      }
  }
  ```
- **Observed vs. Expected:**
  - `read_matrix_big` (`math.rs:804-832`) converts a `List` of `List`s without verifying that all rows have identical length. `mat_mul_big`, `rref_mod`, `det(M, p)`, and `rref(M, p)` then index `a[i][k]`, `b[k][j]`, and `m[r][c]` using row 0's length, triggering an unhandled Rust panic (`exit code 101`).
  - Expected: Return a clean `Err("matrix rows must have uniform length")` (just as `Matrix(...)` and `transpose(...)` do).
- **Minimal Repro & Command:**
  - `mat_mul([[1, 2], [3]], [[1], [2]])` → `rc = 101`: `thread 'main' panicked at crates/proofoven-eval/src/stdlib/math.rs:1139:35: index out of bounds: the len is 1 but the index is 1`
  - `mat_mul([[1, 2]], [[1, 2], [3]])` → `rc = 101`: `index out of bounds: the len is 1 but the index is 1`
  - `rref([[1, 2], [3]], 5)` → `rc = 101`: `panicked at crates/proofoven-eval/src/stdlib/math.rs:1158:37: index out of bounds: the len is 1 but the index is 1`
  - `det([[1, 2], [3]], 5)` → `rc = 101`: `panicked at crates/proofoven-eval/src/stdlib/math.rs:1158:37: index out of bounds: the len is 1 but the index is 1`
- **Control:** `transpose([[1, 2], [3]])` and `det([[1, 2], [3]])` (1-arg) return clean `rc = 1` errors (`requires rectangular matrix`).
- **Proposed Fix:** Enforce rectangularity (`rows.iter().all(|r| r.len() == first_len)`) directly inside `read_matrix_big` (`math.rs:804`).

---

### `R3-VM-09` — 2-Arg `det(M, p)` Silently Computes Bogus Determinants for Non-Square Matrices
- **Class:** `SOUND-FP` / `SOUND-FN` · **Severity:** **HIGH**
- **Location:** `compiler/crates/proofoven-eval/src/stdlib/math.rs:2102-2107` (`"det"`) and `1131-1182` (`rref_mod`)
- **Code Snippet (`math.rs:2102-2107`):**
  ```rust
  if let Some(p_arg) = pos_args.get(1) {
      let p = value_to_bigint(p_arg)?;
      require_positive_modulus(&p)?;
      let m = read_matrix_big(target)?;
      let (_, d) = rref_mod(m, &p)?; // NEVER checks m.len() == m[0].len()!
      return Ok(bigint_to_value(d));
  }
  ```
- **Observed vs. Expected:**
  - The determinant is mathematically undefined for non-square ($r \ne c$) matrices. 1-arg `det(M)` enforces `if rows != cols { return Err(...) }` (`math.rs:2140`), but 2-arg `det(M, p)` short-circuits before that check and returns the product of pivots of the non-square RREF!
  - `det([[1, 2, 3], [4, 5, 6]], 5)` silently returns **`2`** (`rc = 0`); `det([[1, 2], [3, 4], [5, 6]], 5)` returns **`0`** (`rc = 0`).
- **Minimal Repro & Command:**
  ```oven
  // repro_det_nonsquare.oven
  print("2x3:", det([[1, 2, 3], [4, 5, 6]], 5))
  print("3x2:", det([[1, 2], [3, 4], [5, 6]], 5))
  ```
  - Command: `compiler/target/release/oven --format plain roast repro_det_nonsquare.oven`
  - Real Output (`rc = 0`): `2x3: 2`, `3x2: 0`.
  - Independent Python Ground Truth: `numpy.linalg.det` / linear algebra requires `rows == cols`; non-square matrices have no determinant.
- **Control:** 1-arg `det([[1, 2, 3], [4, 5, 6]])` returns `rc = 1`: `error: det requires a square matrix, got 2x3`.
- **Proposed Fix:** Validate `m.iter().all(|r| r.len() == m.len())` in the 2-arg `det(M, p)` branch before calling `rref_mod`.

---

### `R3-VM-10` — 64-Bit `idx as usize` Index Truncation & 128-Bit Shift Wrap in VM and AST Indexing
- **Class:** `ROBUSTNESS` / `SOUND-FN` · **Severity:** **HIGH**
- **Location:**
  - `compiler/crates/proofoven-eval/src/vm.rs:2567-2613` (`val_from_index`), `4505-4700` (`IndexLocalGet2`, `IndexSetLocal`, `IndexSet2Local`), `5605` (`CallGlobal` sbox fast path)
  - `compiler/crates/proofoven-eval/src/eval.rs:4274-4335` (`eval_index`), `5211` (`exec_sbox`)
- **Code Snippet (`vm.rs:2567-2613` & `eval.rs:4274-4335`):**
  ```rust
  let i = if idx < 0 { (xs.len() as i128 + idx) as usize } else { idx as usize };
  ...
  Value::Int(n) => Ok(VmVal::from_i128((n >> (idx.max(0) as u32)) & 1)),
  ```
- **Observed vs. Expected:**
  - Casting an out-of-bounds `i128` index directly `as usize` truncates modulo $2^{64}$ on 64-bit hosts: on `xs = [10, 20, 30]`, `xs[2^64]` and `xs[-(2^64) - 3]` wrap to index `0` and silently return `10` instead of an out-of-bounds error. Likewise, `sbox S(x: Int) -> Int = [10, 20, 30, 40]; S(2^64)` returns `10`.
  - For integer bit-indexing (`Value::Int(n)`), `n >> (idx.max(0) as u32)` wraps shift counts $\ge 128$ modulo `128` in release builds (`5[128] == 1`) and clamps negative indices to `0` (`5[-1] == 1`).
- **Minimal Repro & Command:**
  ```oven
  // repro_idx_wrap.oven
  xs = [10, 20, 30]
  print("list_wrap:", xs[2^64], xs[-(2^64) - 3])
  sbox S(x: Int) -> Int = [10, 20, 30, 40]
  print("sbox_wrap:", S(2^64))
  x = 5
  print("int_bit_wrap:", x[0], x[128], x[-1])
  ```
  - Command: `compiler/target/release/oven --format plain roast repro_idx_wrap.oven`
  - Real Output (`rc = 0`):
    ```text
    list_wrap: 10 10
    sbox_wrap: 10
    int_bit_wrap: 1 1 1
    ```
  - Independent Python Ground Truth: Indexing a length-3 list at $2^{64}$ or $-2^{64}-3$ must raise `IndexError`; bit 128 of `5` is `0` (`(5 >> 128) & 1 == 0`) and negative bit index `-1` is invalid.
- **Control:** `xs[3]` and `xs[-4]` properly fail with `index out of bounds (len 3)`.
- **Proposed Fix:** Use `usize::try_from(resolved_i128)` (returning out-of-bounds `Err` on negative or `> usize::MAX` values) across all indexing and sbox lookup sites; reject `idx < 0` on `Int` bit-indexing and return `0` (or `-1` for negative `n`) when `idx >= 128`.

---

### `R3-VM-11` — VM `m.len()` Shortcut Diverges from AST-Walker on Maps Containing a `"len"` Key
- **Class:** `TRANSLATION-UNSOUND` · **Severity:** **MED**
- **Location:** `compiler/crates/proofoven-eval/src/vm.rs:1945-1951` (`Compiler::compile_call`) vs `eval.rs` method call dispatch.
- **Code Snippet (`vm.rs:1945-1951`):**
  ```rust
  if args.is_empty() && matches!(field.as_str(), "len" | "to_hex") {
      self.compile_expr(base)?;
      let field_idx = self.intern_name(field)?;
      self.emit(Op::FieldGet(field_idx));
      return Some(());
  }
  ```
- **Observed vs. Expected:**
  - In `vm.rs`, `m.len()` is compiled to `Op::FieldGet("len")`, which checks `m.get("len")` *first* (`vm.rs:2828`) before computing map length. Thus for `m = { len: 999, to_hex: "custom" }`, `m.len()` returns `999` in the VM (and for `{ len: mylen }`, returns the uncalled function value `<fn fn:mylen>`!).
  - In the AST-walker, `m.len()` returns the map's entry count (`2` and `1` respectively).
- **Minimal Repro & Command:**
  ```oven
  // repro_map_len_vm.oven
  fn mylen() -> Int:
    return 42
  fn f_vm():
    m = { len: 999, to_hex: "custom" }
    m2 = { len: mylen }
    return (m.len(), m2.len())
  fn f_ast():
    if false:
      _ <-$ uniform(0..2)
    m = { len: 999, to_hex: "custom" }
    m2 = { len: mylen }
    return (m.len(), m2.len())
  print("vm:", f_vm(), "ast:", f_ast())
  ```
  - Command: `compiler/target/release/oven --format plain roast repro_map_len_vm.oven`
  - Real Output (`rc = 0`): `vm: (999, <fn fn:mylen>) ast: (2, 1)`
- **Control:** On a map without a `"len"` key (`{ a: 1, b: 2 }.len()`), both VM and AST-walker return `2`.
- **Proposed Fix:** Emit `Op::Len` for `.len()` when matching `eval.rs`'s `.len()` method shortcut (or invoke the field if callable, consistently in both `vm.rs` and `eval.rs`).

---

### `R3-VM-12` — Numeric Precision Loss in `max`/`min`, Broken `Int`/`Float` Equality Transitivity, Missing `(BigInt, Float)` Comparison, and `Set` Key Mismatch
- **Class:** `SOUND-FN` / `FAIL-OPEN` · **Severity:** **MED**
- **Location:**
  - `compiler/crates/proofoven-eval/src/stdlib/math.rs:1986-2035` (`min`/`max`)
  - `compiler/crates/proofoven-eval/src/stdlib/mod.rs:344-354, 724-825` (`try_values_equal`, `format_key_string`)
- **Observed vs. Expected:**
  1. `max([2^60, 2^60 + 1, 0.0])` falls back to `f64` for *all* elements because `0.0` is a `Float`, silently rounding both `2^60` and `2^60 + 1` to `1152921504606846976.0` and returning **`2^60`** instead of **`2^60 + 1`**.
  2. `try_values_equal` compares `Int` and `Float` via `(*x as f64) == *y`, violating transitivity: `2^53 == float(2^53)` is `true` and `(2^53 + 1) == float(2^53)` is `true`, yet `2^53 == (2^53 + 1)` is `false`.
  3. `try_values_equal` handles `(Int, Float)` and `(Byte, Float)` but omits `(BigInt, Float)`: `(2^128) == 1.0` fails with `cannot compare BigInt and Float` while `(2^126) == 1.0` returns `false`.
  4. `format_key_string` hashes `Int(1)` as `"i:1"`, `Float(1.0)` as `"f:3ff0000000000000"`, and `ModInt(1, 5)` as `"zm:5:1"`, violating the invariant `a == b => hash(a) == hash(b)`: `len(set([1, 1.0])) == 2` and `len(set([Z(5)(1), 6])) == 2` even though `1 == 1.0` and `Z(5)(1) == 6` are both `true`.
- **Minimal Repro & Command:**
  ```oven
  // repro_num_eq.oven
  print("max_mixed:", max([2^60, 2^60 + 1, 0.0]))
  a = 2^53
  b = 2^53 + 1
  f = float(a)
  print("trans:", a == f, b == f, a == b)
  print("set_if:", len(set([1, 1.0])), 1 == 1.0)
  print("set_zm:", len(set([Z(5)(1), 6])), Z(5)(1) == 6)
  ```
  - Command: `compiler/target/release/oven --format plain roast repro_num_eq.oven`
  - Real Output (`rc = 0`):
    ```text
    max_mixed: 1152921504606846976
    trans: true true false
    set_if: 2 true
    set_zm: 2 true
    ```
  - Separate command for `(2^128) == 1.0`: `rc = 1`, `error: cannot compare BigInt and Float`.
  - Independent Python Ground Truth: `max([2**60, 2**60 + 1, 0.0]) == 1152921504606846977`; `(2**53 + 1) == float(2**53)` is `False`; `(2**128) == 1.0` is `False`; `len({1, 1.0}) == 1`.
- **Control:** `max([2^60, 2^60 + 1, 0])` (all exact integers) returns `1152921504606846977`.
- **Proposed Fix:** Implement exact integer-vs-finite-`f64` comparison (decomposing `f64` into exact mantissa $\times 2^{\text{exp}}$ for both `Int` and `BigInt`) and reuse it in `min`/`max` and `try_values_equal`; align `format_key_string` with `values_equal` (or make `==` strict across `Int`/`Float`/`ModInt` as in `values_strict_equal`).

---

### `R3-VM-13` — 3-Arg `range` Signed `i128` Overflow Wraparound & Unbounded `totient` Pollard-Rho Bypassing `--max-steps`
- **Class:** `SOUND-FN` / `ROBUSTNESS` · **Severity:** **MED**
- **Location:**
  - `compiler/crates/proofoven-eval/src/stdlib/math.rs:1955-1970` (`"range"`)
  - `compiler/crates/proofoven-eval/src/stdlib/math.rs:212-269` (`pollard_rho_step`, `factor_distinct_primes_big`, `totient_big`)
- **Code Snippet (`math.rs:1956-1962`):**
  ```rust
  while cur < end {
      if (out.len() as i128) >= max_len { return Err(...); }
      out.push(Value::Int(cur));
      cur += step; // wraps past i128::MAX to i128::MIN in release builds!
  }
  ```
- **Observed vs. Expected:**
  - (a) `range(2^127 - 2, 2^127 - 1, 2)` mathematically has 1 element: `[2^127 - 2]`. Because `cur += 2` wraps `i128::MAX - 1 + 2` to `i128::MIN` in release mode, `cur < end` remains `true` and the loop appends 1,000,000 bogus negative values before failing with `range length exceeds limit (1000000)`.
  - (b) `totient(1427247692705959880439315947500961989719490561)` (product of Mersenne primes $(2^{61}-1)(2^{89}-1)$) runs up to `32 * 200,000` BigInt Pollard-rho steps inside Rust without checking `session.opts.max_steps`, stalling for >20 s even under `--max-steps 50`.
- **Minimal Repro & Command:**
  - Command 1: `compiler/target/release/oven --format plain roast` on `print(len(range(2^127 - 2, 2^127 - 1, 2)))`
    - Real Output (`rc = 1`): `error: range length exceeds limit (1000000)`
    - Python Ground Truth: `len(range(2**127 - 2, 2**127 - 1, 2)) == 1`.
  - Command 2: `compiler/target/release/oven --format plain roast --max-steps 50` on `print(totient(1427247692705959880439315947500961989719490561))`
    - Real Output: timed out (>5 s; >20 s without timeout) completely bypassing `--max-steps 50`.
- **Control:** `range(0, 1, 2)` returns `[0]` (len `1`); `totient(100003 * 100019)` returns `100002 * 100018` instantaneously.
- **Proposed Fix:** Use `cur.checked_add(step)` (breaking on `None`) in 3-arg `range`; thread `session.step_budget_used`/`max_steps` (and a strict iteration cap) into `pollard_rho_step`.

---

### `R3-VM-14` — Typed `Matrix(Z(q))`/`Matrix(GF(2^n))` Row & Cell Assignment Silently Swallows Field Coercion Errors
- **Class:** `FAIL-OPEN` / `TYPE-ERASURE` · **Severity:** **MED**
- **Location:**
  - `compiler/crates/proofoven-eval/src/vm.rs:4706, 4877` (`Op::IndexSetLocal`, `Op::IndexSet2Local`)
  - `compiler/crates/proofoven-eval/src/eval.rs:3650, 9047`
- **Code Snippet (`vm.rs:4706`):**
  ```rust
  let v = match field {
      Some(fd) => math::coerce_into_field_desc(fd, &cell).unwrap_or(cell),
      None => cell,
  };
  ```
- **Observed vs. Expected:**
  - Constructing `Matrix(Z(7), [["bad", 2], [3, 4]])` properly fails because `math.rs:1713` propagates `coerce_into_field_desc(fd, &cell)?`.
  - Mutating a row via `M[0] = ["bad", 2]` uses `.unwrap_or(cell)`, silently discarding the coercion error and corrupting the `Matrix(Z(7))` with a `Str` entry `[["bad", 2 (mod 7)], [3 (mod 7), 4 (mod 7)]]`.
- **Minimal Repro & Command:**
  ```oven
  // repro_mat_coerce.oven
  fn f_vm():
    M = Matrix(Z(7), [[1, 2], [3, 4]])
    M[0] = ["bad", 2]
    return M
  print(f_vm())
  ```
  - Command: `compiler/target/release/oven --format plain roast --vm-strict repro_mat_coerce.oven`
  - Real Output (`rc = 0`): `[["bad", 2 (mod 7)], [3 (mod 7), 4 (mod 7)]]` (identical in AST-walker).
- **Control:** `Matrix(Z(7), [["bad", 2], [3, 4]])` rejects with `error: expected integer/bytes, got Str`.
- **Proposed Fix:** Propagate `math::coerce_into_field_desc(fd, &cell)?` (via `bail_err!` in `vm.rs` and `map_err(ControlFlow::Error)?` in `eval.rs`) instead of `.unwrap_or(...)`.

---

### `R3-VM-15` — GPU/Parallel Kernel Input & Device Validation Gaps (`ntt` BigInt, Unvalidated `device`, Unwired/Divergent `MERKLE_PAIR_HASH_WGSL`)
- **Class:** `ROBUSTNESS` / `DRIFT` · **Severity:** **MED**
- **Location:**
  - `compiler/crates/proofoven-eval/src/stdlib/math.rs:2306-2314, 2360, 2415-2418`
  - `compiler/crates/proofoven-eval/src/stdlib/trace_primitives.rs:614-617`
  - `compiler/crates/proofoven-eval/src/stdlib/self_hosted.rs:2974`
  - `compiler/crates/proofoven-eval/src/gpu_kernels.rs:256-361, 2137-2185`
- **Observed vs. Expected:**
  1. **(CONFIRMED)** `ntt([2^130, 1])`, `intt([2^130, 1])`, and `NTT_trace([2^130, 1])` call `item.as_i128()?` instead of `value_to_bigint(item)? % 3329`, rejecting valid mathematical integer coefficients with `error: BigInt 1361129467683753853853498429727072845824 does not fit in i128`.
  2. **(CONFIRMED)** `merkle_root(["a", "b"], device = "banana")` and `batch_ec_mul(P256, [1], device = "banana")` succeed silently (`rc = 0`) because `merkle_root_blake3_with_device` and `batch_ec_mul_*_with_device` call `device_fallback_warning` instead of `DeviceMode::parse(&device)?`, unlike `ntt([1, 2], device = "banana")` which rejects with `error: invalid device 'banana' (expected auto|cpu|gpu)`.
  3. **`(read-only)`** `MERKLE_PAIR_HASH_WGSL` (`gpu_kernels.rs:256-361`) is never compiled into `WgpuDeviceContext` (dead code), and its parent compression computes raw 64-byte BLAKE3 parent chaining (`FLAG_PARENT = 4u`, `block_len = 64u`) *without* the `0x01` domain-separation prefix byte used by CPU `merkle_root_blake3` (`blake3(0x01 || left || right)`, 65 bytes). Wiring it as written would silently produce different Merkle roots on GPU vs CPU.
- **Minimal Repro & Command:**
  - `ntt([2^130, 1])` → `rc = 1`: `error: BigInt 1361129467683753853853498429727072845824 does not fit in i128`
  - `ntt([1, 2], device = "banana")` → `rc = 1`: `error: invalid device 'banana' (expected auto|cpu|gpu)`
  - `merkle_root(["a", "b"], device = "banana")` → `rc = 0`: `0x6564e87d8619ea09c801c567c641d47fe817ae3b2cf80685cde2eb6557247eca`
  - `batch_ec_mul(P256, [1], device = "banana")` → `rc = 0`: returns `[P256.G]`
- **Control:** `ntt([Z(3329)(5), Z(3329)(10)])` and `ntt([Byte(5), Byte(10)])` both succeed (`[15, 3324]`); `ntt([1, 2], device = "gpu")` emits `W_GPU_FALLBACK_CPU` cleanly.
- **Proposed Fix:** Reduce `ntt`/`intt`/`NTT_trace` elements via `mod_norm(&value_to_bigint(item)?, &BigInt::from(3329))`; validate `device` via `DeviceMode::parse(&device)?` in `merkle_root` and `batch_ec_mul`; either align `MERKLE_PAIR_HASH_WGSL` with `blake3(0x01 || left || right)` or remove the dead shader constant.

---

## 3. Math / GPU / VM Differential Test Matrix (Including Clean Passes)

| Area | Test / Property Checked | Ground Truth / Oracle | Verdict | Notes |
|---|---|---|---|---|
| **GPU/Parallel: `ntt` / `intt` / `NTT_trace`** | Lengths $n \in \{2, 4, 8, 16, 256\}$, negative inputs, `ModInt`, `Byte`, `intt(ntt(a)) == a mod 3329`, `NTT_trace(a).result == ntt(a)` | Python exact DFT mod 3329 ($\zeta_{256} = 17^{13} \bmod 3329 = 939$) | **PASS** (except `BigInt` coeff) | `0, 1, 3, 512` cleanly rejected; `BigInt` coeff fails (`R3-VM-15`). |
| **GPU/Parallel: `batch_ec_mul`** | P-256 & Ristretto255 on `[]`, `0`, `1`, `-1`, `±2`, `order ± {0,1}`, `-order`, `2^300`, and 600-scalar parallel Rayon batch | Individual `k * G` + group identities (`0*G == O`, `(-1)*G == (n-1)*G`, `n*G == O`) | **PASS** (except `device="banana"`) | Exact parity across empty, edge, negative, huge, and parallel batches; invalid `device` ignored (`R3-VM-15`). |
| **GPU/Parallel: `merkle_root` threshold** | Layer-1 `.oven` (`n <= 512`) vs Layer-0 parallel Rust (`n > 512`): `[]`, `["a"]`, `512` vs `1024`, `513`, mixed types, VM vs AST | Exact BLAKE3 tree recurrence (`H(01 \|\| r512 \|\| r512)`) | **PASS** on threshold parity; **FAIL** on negative ints | `n <= 512` and `n > 512` agree bit-for-bit; both share `R3-VM-01` (`-x` collides with `x`) and `R2-STD-06` (odd-leaf dup). |
| **SIMD: `xor_bytes`** | Boundary lengths `0, 1, 7, 15, 16, 31, 32, 33, 63, 64, 65, 513` (`pulp` SIMD head + scalar tail) | Python bytewise `a ^ b` | **PASS** | 12/12 lengths exact match. |
| **Math: `egcd`, `gcd`, `lcm`** | Zero, negative, mixed-sign, and 150-bit `BigInt` pairs; $g \ge 0$, $ax+by=g$, $g=\gcd(a,b)$ | Python `math.gcd`/`lcm` + Bézout check | **PASS** | All edge cases exact. |
| **Math: `mod_inv`, `mod_pow`, `crt`** | `m <= 0`, `m = 1`, negative bases/exps/rems, non-coprime compatible (`[(1,4),(3,6)] == 9`) & incompatible (`[(1,4),(2,6)]`), empty list, `2^(2^100) mod 10^9+7` | Python `pow` & exact CRT | **PASS** | All valid & invalid cases handled cleanly. |
| **Math: `is_prime` (Baillie-PSW)** | Negatives, `0, 1`, Carmichael numbers (`561..341550071728321`), strong-2 & Lucas pseudoprimes (`323..10877`), prime squares, Mersenne & Curve25519 primes, `(2^61-1)(2^89-1)` | Known primality ground truth | **PASS** | 0 false positives, 0 false negatives across 48 test values. |
| **Math: `totient`, `is_primitive_root`, `find_generator`** | `n <= 0`, `1`, prime powers (`100003^2`), semiprimes (`100003*100019`), `2^127-1`; composite/prime moduli `2..101`; non-cyclic `8, 12, 15` | Exact number-theoretic ground truth | **PASS** (except large-semiprime stall) | Exact values on all tested inputs; large semiprimes bypass `--max-steps` (`R3-VM-13`). |
| **Math: `GF(2^n)` & `Z(q)`** | `GF(2,2)`, `GF(2,3)`, `GF(2^8)`, `GF(2^64, 0x1000000000000001b)` (`a * a^-1 == 1`, `a^(2^64-1) == 1`), unary `-`, cross-poly/cross-modulus `+`/`*` | Exact polynomial & modular arithmetic | **PASS** | Cross-poly & cross-modulus arithmetic cleanly rejected (`GF(2^64)` arithmetic exact; note `F64.poly` prints low 64 bits `27`). |
| **Math: `poly_eval`, `lagrange_interp`** | Multi-point interpolation mod 101, duplicate `x` (direct & mod `p`), empty `[]`, `p = 0`, `p = 1` | Exact polynomial evaluation in Python | **PASS** | Duplicate `x` cleanly rejected; empty/valid cases match. |
| **Math: `mat_mul`, `rref`, `det`** | Ragged 2D lists, non-square `det(M, p)`, `Matrix(Z(7))` row mutation | Linear algebra spec | **FAIL** | Ragged panics (`R3-VM-08`), non-square `det(M, p)` (`R3-VM-09`), matrix coercion swallow (`R3-VM-14`). |
| **Math/Mod: `max`, `range`, `==`, `set`, indexing** | Mixed `Int`/`Float` `max`, `2^53` transitivity, `(2^128) == 1.0`, `set([1, 1.0])`, 3-arg `range` near `i128::MAX`, `xs[2^64]`, `5[128]` | Exact Python math & indexing | **FAIL** | Confirmed in `R3-VM-10`, `R3-VM-12`, `R3-VM-13`. |
| **VM vs AST: Loops, Control Flow & Recursion** | `for`/`while`/`loop` `break val` & `continue`, nested loops, tuple unpack in `for`, `reversed(0..5)`/`reversed(0..=3)`, UTF-8 string iter, `Matrix`/`Bytes` iter, mutual recursion, recursion limits (`16384` VM vs `512` AST) | AST-walker (`eval.rs`) | **PASS** (except `loop` init) | `Stmt::Loop` `local_always_init` crash (`R3-VM-07`); all other loop/recursion constructs match. |
| **VM vs AST: Arithmetic, Slicing, Comprehensions, CoW, Closures, Sets, BigInt, EC** | `i64`/`i128` boundary arithmetic, `Byte` arith/shifts/rotates, `Z(q)`/`GF(2^8)`/`BigInt`/`EC` ops, slicing (`xs[1..3]` etc.), list comprehensions with shadowing/filters/tuples, CoW aliasing on lists/maps/bytes, curried closures, `union`/`inter`/`diff`/`sym_diff`/`in`, `==>`/`<==>`, `match` | AST-walker (`eval.rs`) | **PASS** | Full VM/AST parity confirmed across all these constructs. |
| **VM vs AST: Maps, Calls, S-Boxes, LUTs, Short-Circuit, `.len()`** | Bare map keys, local-shadowed named args, default args, `Bits(8)` calls/sboxes, sbox `: Byte` ret overflow, sbox global shadow, LUT stdlib shadow & `--max-steps`, untyped `and`/`or` RHS, `m.len()` | AST-walker (`eval.rs`) | **FAIL** | **7 distinct VM divergence classes confirmed** (`R3-VM-02`..`R3-VM-07`, `R3-VM-11`). |
