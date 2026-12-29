# Round-3 Deep Exploration Report: Auto-Inverter (`invert.rs`), Attribute Registry (`attrs.rs`) & IR Lowering (`lower.rs`) (`R3-INV`)

- **Phase / Track:** Spec 17 Phase A — Round-3 Deep Exploration Subagent #1 (`invert.rs`, `attrs.rs`, `lower.rs`)
- **Audited Binary:** `compiler/target/release/oven` (`oven 0.5.1`, commit `488acf9`)
- **Audited Sources (~8,516 LOC):**
  - `compiler/crates/proofoven-ir/src/invert.rs` (4,014 LOC)
  - `compiler/crates/proofoven-ir/src/attrs.rs` (1,840 LOC)
  - `compiler/crates/proofoven-ir/src/lower.rs` (2,662 LOC)
  - Plus direct consumer boundaries (`freshness.rs`, `schemes.rs`, `typecheck.rs`, `runner.rs`, `bake.rs`)
- **Date:** 2026-12-29
- **Deduplication:** Excludes all items already catalogued in `specs/17-verified-reliability/reports/gate-G-A.md` §4 (`S17-A-01..12`, `DEEP-SYN-01..15`, `DEEP-EVAL-01..21`, `DEEP-AUX-01..16`, `DEEP-KRN-01..15`, `DEEP-SLV-01..15`, `DEEP-LAT-01..15`) and `specs/17-verified-reliability/exploration/r2_compiler_lsp_kitchen.md` (`R2-CMP-01..14`).
- **Scope:** Read-only across the repository; this report is the sole written file. All scratch reproductions were executed in a temporary directory and deleted afterward.

---

## 1. Summary Table of New Findings (`R3-INV-01`..`R3-INV-11`)

| ID | Class (§6) | Severity | One-line summary | Status |
|---|---|---|---|---|
| `R3-INV-01` | `SOUND-FP` / `FAIL-OPEN` | **CRITICAL** | Native `oven bake` ignores Stage 1 `OvenVerdict::Burnt` errors (`E_TYPE_NONCE_REUSE`), awarding `◌ PROOFED` (`rc=0`) at L2 and L3 on AES-GCM nonce-reusing protocols — while adding `@allow(two_time_pad)` ironically flips it to `◔ UNDERBAKED` (`rc=3`) | **Confirmed** |
| `R3-INV-02` | `SOUND-FP` / `FAIL-OPEN` | **CRITICAL** | `@correctness(delta = ...)` allows probabilities `delta >= 1` (`delta = 1`, `delta = 100`), clamping to `1.0` in `runner.rs` so 100%-broken `decrypt` schemes pass `oven check`, `oven test` (`✓ PASS`, 1000/1000), and `oven bake` (`rc=0`) | **Confirmed** |
| `R3-INV-03` | `SOUND-FP` / `WRONG-CODEGEN` | **CRITICAL** | Tier C auto-inverter (`invert.rs`) generates silently wrong inverses across 5 control-flow/state patterns: `SwapPair` emits identity `(l, r) = (l, r)`, `Stmt::If` with non-data cond drops both branches (accepting `x = 0`), dead data assignments corrupt the output, reassigned context vars & stateful loop keys replay forward, and Feistel temp folding emits undefined `t1` | **Confirmed** |
| `R3-INV-04` | `SOUND-FP` / `WRONG-CODEGEN` | **HIGH** | Tier C auto-inverter (`invert.rs`) silently accepts 8 non-bijective / mis-inverted algebraic constructs as invertible: `% 2` on `Byte`/`Z(q)`, `x^e` on non-squarefree `Z(256)`/`Word(w)`, right-multiplication `m * M` on matrices, truncating `[m[i] \| i in 0..4]` on `Byte[8]`, non-bijective S-boxes, constant small-domain helpers, `dup(m) = (m, m)`, local non-coprime multipliers `a = 2` on `Z(6)`, and `Bits(8) \|\| Bits(8)` `__bit_slice` type mismatch | **Confirmed** |
| `R3-INV-05` | `ROBUSTNESS` | **HIGH** | Unbounded nested exponentiation in `@correctness(delta = (2^4096)^512)` triggers CPU hang / OOM DoS in `attrs.rs` and `schemes.rs` (`MAX_RATIONAL_EXP` caps each `^` locally, not total limb size) | **Confirmed** |
| `R3-INV-06` | `INCOMPLETE-SILENT` / `FAIL-OPEN` | **HIGH** | `lower.rs` omits `TopDecl::Reduction.methods` from `collect_all_top_decls`, `strip_top_decls`, and `visit_top_decl`, bypassing `@constant_time` (`E_TYPE_SECRET_BRANCH`), attribute validation (`E_UNKNOWN_ATTR`), and breaking `proof_pure_digest` purity on `print(...)` | **Confirmed** |
| `R3-INV-07` | `FAIL-OPEN` / `SOUND-FP` | **HIGH** | `lower.rs` `is_replay_guard_cond` and `stmt_refreshes_state` accept trivial decoys (`assert(a == 2 - 1)` and `dummy = 42`), bypassing `require_replay_guard` plugins (`rc=5` → `rc=0`) and Gate 6 mobile `on_heal` refresh warnings | **Confirmed** |
| `R3-INV-08` | `FAIL-OPEN` / `SOUND-FP` | **HIGH** | `@allow(...)` scanning bugs: a `// two_time_pad` comment on `@allow(legacy_primitive)` suppresses `E_TYPE_NONCE_REUSE` file-wide (`rc=5` → `rc=0`), and `@allow(scheme_missing_inverse)` on one scheme leaks to every other scheme in the file | **Confirmed** |
| `R3-INV-09` | `INCOMPLETE-SILENT` / `SOUND-FN` | **MED** | Static `oven check`/`compile` never runs `derive_inverse` on scheme-member `decrypt = encrypt^-1` aliases (`return 0:64` passes with 0 errors), while `invert.rs` fails to resolve `const` moduli in `Z(Q)` (`SOUND-FN`) | **Confirmed** |
| `R3-INV-10` | `DRIFT` / `INCOMPLETE-SILENT` | **MED** | `attrs.rs` permits duplicate/contradictory attributes (`@no_auto_test` + `@auto_test`, `@concurrent` + `@sequential`, duplicate `@correctness`, `@one_way` + `@inverse`), advertises unparseable `@secret` on `const`, and does not validate `@roles` parameter names | **Confirmed** |
| `R3-INV-11` | `MAPPING-WRONG` / `SOUND-FN` | **MED** | `lower.rs` drops module qualification on `TopDecl::Protocol` (causing false `E_ADEQ_PROTOCOL_IDENTITY_MISMATCH` on distinct `M1.P`/`M2.P`) and `TopDecl::Theorem`/`Lemma`, and overwrites `ir.level` on invalid nested `level L0` directives | **Confirmed** |

**Totals:** `11` new confirmed findings (**`3 CRITICAL`**, **`5 HIGH`**, **`3 MED`**, **`0 (read-only)`**).

---

## 2. Detailed Findings (§6 Rubric)

---

### `R3-INV-01` — Native `oven bake` ignores Stage 1 `OvenVerdict::Burnt` errors (`E_TYPE_NONCE_REUSE`), awarding `◌ PROOFED` (`rc=0`) at L2 and L3 while `@allow(two_time_pad)` ironically blocks with `◔ UNDERBAKED` (`rc=3`)

- **Class:** `SOUND-FP` / `FAIL-OPEN`
- **Severity:** **CRITICAL**
- **Locations:**
  - `compiler/crates/proofoven-cli/src/bake.rs:4170-4176` (`bake_file` Stage 1 early-exit check)
  - `compiler/crates/proofoven-ir/src/freshness.rs:1083-1108` (`@allow(two_time_pad)` downgrading `E_TYPE_NONCE_REUSE` to `W_TYPE_KEY_REUSE_ALLOWED`)

```rust
// compiler/crates/proofoven-cli/src/bake.rs:4170-4176
let worst_loaded = worst_diagnostic_verdict(&loaded.diagnostics).or_else(|| {
    allowed_key_reuse.then_some(OvenVerdict::Underbaked)
});
if let Some(worst) = worst_loaded
    && (worst == OvenVerdict::Raw || worst == OvenVerdict::Underbaked)
{
    // Stage 1 fail-closed return — OvenVerdict::Burnt is OMITTED!
```

- **Observed vs. Expected:**
  - When a protocol reuses an `AES_GCM` nonce (`n <-$ Bits(96)` passed to two `AES_GCM.encrypt` calls), Stage 1 freshness analysis emits `[E_TYPE_NONCE_REUSE] (error · 🔥 BURNT)`.
  - `worst_diagnostic_verdict(&loaded.diagnostics)` returns `Some(OvenVerdict::Burnt)`. Because `bake.rs:4174` only short-circuits on `Raw` or `Underbaked`, Stage 1 prints `Stage 1 (Pre-Heat): Syntax, Typecheck & Model Adequacy Gate (1–5) passed`, continues through Stage 2–5, and exits **`rc=0` with `== ProofOven Bake [◌ PROOFED] ==`** at both `L2` and `L3` — while simultaneously displaying `[E_TYPE_NONCE_REUSE] (error · 🔥 BURNT)` under `Diagnostics`.
  - Ironically, adding `@allow(two_time_pad)` suppresses `E_TYPE_NONCE_REUSE` (so `worst_diagnostic_verdict` is `None`), triggers `.or_else(|| allowed_key_reuse.then_some(OvenVerdict::Underbaked))`, and causes `oven bake` to **block** with `◔ UNDERBAKED` (`rc=3`).
  - **Expected:** Any `Severity::Error` with `OvenVerdict::Burnt` from Stage 1 must immediately fail closed with verdict `🔥 BURNT` and exit code `5`.

- **Minimal Repro, Command, Real Output & Control:**
  ```oven
  // bake_nonce_l3.oven
  level L3
  import std.crypto.AES_GCM

  protocol NonceReuseL3:
    parties: A, B
    threat: malicious (1-of-2, PPT)
    A:
      k <-$ Bits(128)
      n <-$ Bits(96)
      (c1, t1) = AES_GCM.encrypt(k, n, "aad", "msg1")
      (c2, t2) = AES_GCM.encrypt(k, n, "aad", "msg2")
    A -> B: (c1, t1, c2, t2)
  ```
  - Command: `compiler/target/release/oven --format plain bake --no-lean bake_nonce_l3.oven`
  - Real output (`rc=0`!):
    ```
    == ProofOven Bake [◌ PROOFED [156ms]] ==
    5-Stage Pipeline Receipt
      • Stage 1 (Pre-Heat): Syntax, Typecheck & Model Adequacy Gate (1–5) passed
      • Stage 2 (L1 Falsifier): 0 verified attack witnesses found
      • Stage 3 (Game-Hop Prover): 0 theorem(s)/lemma(s) → ◌ PROOFED
    ...
    [E_TYPE_NONCE_REUSE] (error · 🔥 BURNT) one-time key/nonce reused on 'n': UniqueNonce policy violated: randomness sampled via `<-$` is reused in 'AES_GCM.encrypt' (already consumed by 'AES_GCM.encrypt')
    ```
  - Control (prepending `@allow(two_time_pad)` at `L2`): `compiler/target/release/oven --format plain bake --no-lean attr_ttp_crypto.oven` → `== ProofOven Bake [◔ UNDERBAKED] ==`, `rc=3`.

- **Family Search:** Checked `bake.rs:4170-4210`. Any Stage 1 diagnostic with `OvenVerdict::Burnt` (not only `E_TYPE_NONCE_REUSE`) bypasses the Stage 1 early-return gate whenever Stage 2 does not independently synthesize an `AttackWitness`.

- **Proposed Fix:** Include `OvenVerdict::Burnt` and `OvenVerdict::BurntWeak` in the Stage 1 fail-closed check (`worst != OvenVerdict::Baked`), or propagate Stage 1 `Burnt` errors into the final verdict latch unconditionally so no `Severity::Error` can ever yield `PROOFED` / `BAKED` / `rc=0`.

---

### `R3-INV-02` — `@correctness(delta = ...)` allows probabilities `delta >= 1` (`delta = 1`, `delta = 100`), causing 100%-broken `decrypt` schemes to pass `oven check`, `oven test`, and `oven bake` (`rc=0`)

- **Class:** `SOUND-FP` / `FAIL-OPEN`
- **Severity:** **CRITICAL**
- **Locations:**
  - `compiler/crates/proofoven-ir/src/attrs.rs:956-984, 1721-1728` (`eval_positive_rational` checks only `val.is_positive()`, never `< 1`)
  - `compiler/crates/proofoven-ir/src/schemes.rs:3946-3960` (`extract_correctness_delta` checks only `rat.is_positive()`)
  - `compiler/crates/proofoven-eval/src/runner.rs:629-684` (`d.clamp(0.0, 1.0)` + `if rate > threshold`)

```rust
// compiler/crates/proofoven-ir/src/attrs.rs:1721-1728
pub fn eval_positive_rational(expr: &Expr) -> Result<PositiveRational, String> {
    let val = eval_exact_rational(expr)?;
    if !val.is_positive() {
        return Err("expected a strictly positive rational (> 0)".to_string());
    }
    Ok(PositiveRational { _inner: val })
}

// compiler/crates/proofoven-eval/src/runner.rs:629-632, 679-683
let delta_opt = scheme
    .correctness_delta_f64()
    .map(|d| if d.is_finite() { d.clamp(0.0, 1.0) } else { 0.0 });
...
let rate = (failures as f64) / n;
let threshold = delta + 3.0 * (delta * (1.0 - delta) / n).sqrt();
if rate > threshold { ... } // when delta = 1.0, rate = 1.0 <= 1.0 -> PASS!
```

- **Observed vs. Expected:**
  - A decryption failure probability `delta` must satisfy `0 < delta < 1` (probability cannot be `>= 1`, and `delta = 1` means "100% failure is acceptable").
  - `attrs.rs` accepts `@correctness(delta = 1)` and `@correctness(delta = 100)` with 0 errors and 0 warnings. `runner.rs` clamps `100.0` to `1.0`, yielding `threshold = 1.0`. Even when `decrypt` returns `0:128` and fails all 1000/1000 trials (`rate = 1.0`), `rate > threshold` is `false`, so `oven test` reports `✓ 1 PASSED` (`rc=0`) and `oven bake --no-lean` exits `0`.
  - **Expected:** `attrs.rs` (and `schemes.rs`) must reject `delta >= 1` (or `>= 1/2`) with `E_ATTR_INVALID_ARG`, rather than accepting invalid probabilities and clamping them to `1.0`.

- **Minimal Repro, Command, Real Output & Control:**
  ```oven
  // attr_delta_100.oven
  level L2
  @correctness(delta = 100)
  scheme BrokenDecrypt is BlockCipher:
    fn keygen() -> Bits(128):
      k <-$ Bits(128)
      return k
    fn encrypt(k: Bits(128), m: Bits(128)) -> Bits(128):
      return m xor k
    fn decrypt(k: Bits(128), c: Bits(128)) -> Bits(128):
      return 0:128
  ```
  - Command: `compiler/target/release/oven --format plain check attr_delta_100.oven && compiler/target/release/oven --format plain test attr_delta_100.oven`
  - Real output:
    - `check`: `rc=0` (`0 error(s), 1 warning(s)` — only `W_SCHEME_UNUSED_PARAM` on `k`).
    - `test`: `rc=0`, `== ProofOven Test [✓ 1 PASSED] ==` (`BrokenDecrypt: BlockCipher correctness (auto)`, `1000` trials, `✓ PASS`).
    - `bake --no-lean`: `rc=0` (`0` correctness errors).
  - Control (same file without `@correctness(delta = 100)`): `oven --format plain test` → `rc=1`, `✗ 1 FAILED` (`E_SCHEME_ROUNDTRIP_FAILED` on trial 1).

- **Family Search:** Checked both `attrs.rs:1721` and `schemes.rs:3953` (which duplicate `ExactRational` / `BigNat`). Neither enforces `num < den`. Note also that `2^2000` overflows `f64` to `inf` and is silently mapped to `0.0` in `runner.rs:631`.

- **Proposed Fix:** Enforce strict inequality `val.num.cmp_mag(&val.den) == Ordering::Less` (`0 < delta < 1`) in `eval_positive_rational` (`attrs.rs`) and `extract_correctness_delta` (`schemes.rs`); deduplicate `ExactRational` so `schemes.rs` reuses `attrs.rs`.

---

### `R3-INV-03` — Tier C Auto-Inverter (`invert.rs`) generates silently wrong inverses across 5 control-flow / state patterns (`SwapPair`, `Stmt::If`, dead data assignments, reassigned context vars & stateful loop keys, Feistel temp folding)

- **Class:** `SOUND-FP` / `WRONG-CODEGEN`
- **Severity:** **CRITICAL**
- **Locations:**
  1. `compiler/crates/proofoven-ir/src/invert.rs:3013-3029` (`feistel_inverse_tuple` `SwapPair` emits `(a, b)` instead of `(b, a)`!)
  2. `compiler/crates/proofoven-ir/src/invert.rs:2979-3011` (`try_fold_feistel_temps` folds `t1 = r; t2 = l xor (t1 + k); (l, r) = (t1, t2)` without substituting `t1 -> r`, emitting undefined `t1`)
  3. `compiler/crates/proofoven-ir/src/invert.rs:3003-3011` (`Stmt::If` with non-data condition returns `Ok(())` without inverting either branch — silently dropping conditional transforms and accepting non-injective `if true: x = 0:8`)
  4. `compiler/crates/proofoven-ir/src/invert.rs:2747-2780` (`Stmt::Assign` never checks `active.contains(v)`, so a dead assignment `dead = a xor 0xFF:8` is inverted directly into the active state `a`)
  5. `compiler/crates/proofoven-ir/src/invert.rs:303-310, 2924-2967` (all non-data statements are hoisted to `context_stmts` before all inverse steps, and loop-body context statements run forward inside `reversed(...)`, corrupting any reassigned context variable or stateful round key schedule)

```rust
// 1. invert.rs:3019-3029 (SwapPair bug: forward is `(a, b) = (b, a)`, inverse emits `(a, b) = (a, b)`!)
if matches!(&p_expr.node, Expr::Ident(x) if x == &b)
    && matches!(&q_expr.node, Expr::Ident(x) if x == &a)
{
    return Ok((
        sp(Expr::Tuple(vec![
            sp(Expr::Ident(a)), // BUG: should be `b`
            sp(Expr::Ident(b)), // BUG: should be `a`
        ])),
        TraceRule::SwapPair,
    ));
}

// 3. invert.rs:3003-3011 (Stmt::If silently dropped!)
Stmt::If { cond, .. } => {
    if self.expr_uses_vars(&cond.node, data_vars) {
        Err(NotInvertible::new(...))
    } else {
        Ok(()) // BUG: silently drops both then_branch and else_branch!
    }
}
```

- **Observed vs. Expected:**
  All 5 cases pass `oven check` (`rc=0`) and `oven compile --show-derived` (`✓ COMPILED`, `rc=0`) while emitting mathematically wrong `decrypt` bodies that fail round-trip in `oven test`:
  1. **Feistel final swap `(l, r) = (r, l)`:** Emits `(l, r) = (l, r)` (identity!). Textbook Feistel cipher with final swap fails `decrypt(k, encrypt(k, m)) != m` (`(0x6e, 0x48) != (18, 52)`).
  2. **Feistel temps `t1 = r; t2 = l xor (t1 + k); (l, r) = (t1, t2)`:** Emits `(l, r) = (r xor t1 + k, l)` referencing undefined variable `t1`.
  3. **`Stmt::If` (`if k != 0x00:8: x = x xor 0xFF:8` and non-injective `if true: x = 0x00:8`):** Emits `x = m; m = x xor k; return m`, dropping the entire `if` block. Non-injective `IfConst` (maps every `m` to `0x00:8`) is statically accepted as invertible (`check rc=0`, `compile rc=0`).
  4. **Dead data assignment (`a = m xor k; dead = a xor 0xFF:8; return a`):** Emits `a = m; a = a xor 0xFF:8; m = a xor k; return m`, inverting the unused variable `dead` into the plaintext!
  5. **Reassigned context variable (`rk = k xor 1; x = m + rk; rk = k xor 2; x = x xor rk`) & stateful loop key (`for r in 0..3: rk = rk + 1; x = (x + rk) xor 0xA5:8`):** Hoists both `rk` assignments to the top (`rk` always equals `k xor 2`), or executes `rk = rk + 1` in forward order inside `for r in reversed(0..3):`, failing round-trip on trial 2.

- **Minimal Repros, Commands, Real Outputs & Controls:**
  1. `inv_swap_bug.oven`:
     ```oven
     level L1
     scheme FeistelSwap is SymEnc:
       fn keygen() -> Bits(8):
         k <-$ Bits(8)
         return k
       fn encrypt(k: Bits(8), m: (Bits(8), Bits(8))) -> (Bits(8), Bits(8)):
         (l, r) = m
         (l, r) = (r, l xor k)
         (l, r) = (r, l)
         return (l, r)
       decrypt = encrypt^-1
     ```
     - `oven --format plain compile --show-derived inv_swap_bug.oven` → `rc=0`, prints:
       ```oven
       fn decrypt(k: Bits(8), m: (Bits(8), Bits(8))) -> (Bits(8), Bits(8)):
         (l, r) = m
         (l, r) = (l, r)
         (l, r) = (r xor k, l)
         return (l, r)
       ```
     - `oven --format plain test inv_swap_bug.oven` → `rc=1`, `✗ 2 FAILED` (`(0x6e, 0x48) != (18, 52)`).
     - **Control** (`FeistelNoSwap` without final `(l, r) = (r, l)`): `oven --format plain test` → `rc=0`, `✓ 1 PASSED` (1000 trials).
  2. `inv_if_const.oven` (`x = m xor k; if true: x = 0x00:8; return x`): `check` → `rc=0`; `compile --show-derived` → `x = m; m = x xor k; return m`.
  3. `inv_dead_assign.oven` (`a = m xor k; dead = a xor 0xFF:8; return a`): `compile --show-derived` → `a = m; a = a xor 0xFF:8; m = a xor k; return m`; `test` → `rc=1` (`✗ FAIL`).
  4. `inv_ctx_reassign.oven` & `inv_loop_rk2.oven`: `compile --show-derived` shows hoisted `rk = k xor 0x01:8; rk = k xor 0x02:8` and forward `rk = rk + 0x01:8` inside `for r in reversed(0..3):`; both fail `test` (`rc=1`).
  5. `inv_feistel_temp.oven`: `compile --show-derived` emits `(l, r) = (r xor t1 + k, l)`; `check` → `rc=0`, `test` → `rc=1` (`✗ FAIL`).

- **Note on L3 `CoreV3Correct` (clean defense):** At `level L3`, `CoreV3Correct` lowers the actual `encrypt` and derived `decrypt` bodies and properly rejects `FeistelSwap`, `IfConst`, and `DeadAssign` with `E_L3_ADMIT_FORBIDDEN` + `E_SCHEME_ROUNDTRIP_FAILED`.

- **Proposed Fix:**
  1. Fix `SwapPair` (`invert.rs:3023`) to emit `(b, a)`.
  2. Substitute `tmp1 -> v1` into `v2` (and vice versa) in `try_fold_feistel_temps`, or reject when temps depend on each other.
  3. In `invert_stmt_reverse` for `Stmt::If`, recursively invert both `then_branch` and `else_branch` (requiring identical active state transitions) when `cond` is data-independent; reject if either branch is non-invertible.
  4. In `Stmt::Assign`, skip dead assignments where `!active.contains(v)` (rather than blindly inverting them into `active[0]`).
  5. Reject (with `NotInvertible`) any context variable mutated after being read by a data step or mutated across loop iterations, or snapshot context values into SSA arrays per step/iteration.

---

### `R3-INV-04` — Tier C Auto-Inverter (`invert.rs`) silently accepts 8 non-bijective / mis-inverted algebraic constructs as invertible and generates broken inverses

- **Class:** `SOUND-FP` / `WRONG-CODEGEN`
- **Severity:** **HIGH**
- **Locations:**
  1. `compiler/crates/proofoven-ir/src/invert.rs:1577-1599` (`BinOp::Mod` returns `value_expr.clone()` on any `Ring`/`Word`/`Byte`/`GF` without checking `rhs == modulus` — accepts `(m + k) % 2` on `Byte` as invertible!)
  2. `compiler/crates/proofoven-ir/src/invert.rs:1815-1865` (`invert_power_exponent` computes `d = e^-1 mod phi(n)` without checking that `n` is square-free — mathematically invalid for `Byte` (`256`), `Word(w)` (`2^w`), `Z(4)`, `Z(9)`, `Z(256)`: for `m = 2`, `2^3 = 8`, `8^43 = 0 != 2 (mod 256)`)
  3. `compiler/crates/proofoven-ir/src/invert.rs:1566-1575` (`BinOp::Mul` for `Matrix` always emits `M^-1 * c`, ignoring `ld` — wrong for non-commutative right-multiplication `m * M` whose inverse is `c * M^-1`)
  4. `compiler/crates/proofoven-ir/src/invert.rs:2591-2650` (`try_invert_index_permutation` never checks that range length `end` equals input array length — accepts truncating `[m[i] | i in 0..4]` on `m: Byte[8]`!)
  5. `compiler/crates/proofoven-ir/src/invert.rs:2349-2385, 2429-2431` (never validates S-box bijectivity for `sbox BadS = [0, 0, 1, 2]`, and skips `ensure_fn_invertible` whenever `param_has_small_tab_domain` is true, accepting `fn zero_out(x: Bits(8)) -> Bits(8): return 0:8`)
  6. `compiler/crates/proofoven-ir/src/invert.rs:318-336` (tuple output `return (m, m)` emits `(m, m) = m; return (m, m)` returning a 2-tuple instead of `Bits(8)`)
  7. `compiler/crates/proofoven-ir/src/invert.rs:1750-1810` (`invert_multiplier` only evaluates `self.ctx.consts`, missing local `a = 2` in `a = 2; return (m * a) + k` on `Z(6)`)
  8. `compiler/crates/proofoven-ir/src/invert.rs:1867-1914` (`m || k` on `Bits(8) || Bits(8)` emits `__bit_slice(m, 0, 8)` which fails at runtime with `expected Byte/Int, got Bytes`, whereas `Bits(16) || Bits(16)` passes 1000/1000 trials)

- **Minimal Repros, Commands, Real Outputs & Controls (all confirmed):**
  1. `inv_mod_drop.oven` (`fn encrypt(k: Byte, m: Byte) -> Byte: return (m + k) % 2; decrypt = encrypt^-1`):
     - `compile --show-derived` → `rc=0`, emits `fn decrypt(k: Byte, m: Byte) -> Byte: m = m - k; return m`; `test` → `rc=1` (`✗ FAIL`).
  2. `inv_pow_z256.oven` (`fn encrypt(k: Z(256), m: Z(256)) -> Z(256): return (m ^ 3) + k; decrypt = encrypt^-1`):
     - `check` → `rc=0`; `compile --show-derived` → `m = (m - k) ^ 43`; `test` → `rc=1` (`✗ FAIL`).
     - **Control** (`PowZ15` over square-free `Z(15)` = `3 * 5`): `oven --format plain test` → `rc=0`, `✓ 1 PASSED` (1000 trials).
  3. `inv_mat_right2.oven` (`const M = Matrix([[1, 2], [0, 1]]); fn enc_right(m: Matrix) -> Matrix: return m * M`):
     - `compile --show-derived` → emits `M^-1 * m` for BOTH `M * m` and `m * M`!
     - `test` → `matrix_left_control` `✓ PASS`, `matrix_right_broken` `✗ FAIL` (`[[-5, -12], [3, 7]] != [[1, 0], [3, 1]]`).
  4. `inv_perm_trunc.oven` (`fn encrypt(k: Byte[4], m: Byte[8]) -> Byte[4]: return [m[i] | i in 0..4]; decrypt = encrypt^-1`):
     - `check` → `rc=0`; `compile --show-derived` → `m = [m[0], m[1], m[2], m[3]]`; `test` → `rc=1` (`0x01020304 != [1..8]`).
     - **Control** (`Perm4` on `Byte[4]`): `test` → `rc=0`, `✓ 1 PASSED` (1000 trials).
  5. `inv_bad_sbox.oven` (`sbox BadS = [0, 0, 1, 2]`) & `inv_bad_helper.oven` (`fn zero_out(x: Bits(8)) -> Bits(8): return 0x00:8`): both pass `check` (`rc=0`) and `compile --show-derived` (`rc=0`), failing only at runtime (`test rc=1`).
  6. `inv_dup_tuple.oven` (`fn dup(m: Bits(8)) -> (Bits(8), Bits(8)): return (m, m)`): `check` → `rc=0`; `test` → `rc=1` (`expected Byte/Int, got Tuple`).
  7. `inv_local_mult.oven` (`a = 2; return (m * a) + k` on `Z(6)`): `check` → `rc=0`; `compile --show-derived` → `m = (m - k) * a^-1`; `test` → `rc=1`.
  8. `inv_concat.oven` (`m || k` on `Bits(8) || Bits(8)`): `check` → `rc=0`; `test` → `rc=1` (`expected Byte/Int, got Bytes`); **Control** (`Concat16` on `Bits(16) || Bits(16)`): `test` → `rc=0`, `✓ 1 PASSED` (1000 trials).

- **Proposed Fix:**
  1. In `BinOp::Mod`, require `eval_const_bigint(rhs) == lhs_ty.ring_modulus()` (reject smaller moduli with `NotInvertible`).
  2. In `invert_power_exponent`, reject any composite modulus `n` divisible by a prime square (`p^2 | n`, including `Byte`, `Word(w)` for `w >= 2`, and non-squarefree `Z(n)`), unless `e == 1`.
  3. In `BinOp::Mul` for `Matrix`, emit `M^-1 * c` when `!ld` (`M * m`) and `c * M^-1` when `ld` (`m * M`).
  4. In `try_invert_index_permutation`, require known input length `== n` (from `var_shapes`/`var_types`).
  5. Check S-box bijectivity statically in `invert.rs` when `sbox_tables` is present; do not bypass `ensure_fn_invertible` for helper functions unless verified bijective by tabulation.
  6. Reject duplicate variable names in `Expr::Tuple` outputs (lines 318–336).
  7. Propagate local constant bindings in `eval_const_bigint` (or reject non-unit dynamic multipliers), and convert 8-bit `__bit_slice` results to `Byte` when `w == 8`.

---

### `R3-INV-05` — Unbounded nested exponentiation in `@correctness(delta = ...)` causes CPU hang / OOM DoS in `attrs.rs` and `schemes.rs`

- **Class:** `ROBUSTNESS`
- **Severity:** **HIGH**
- **Locations:**
  - `compiler/crates/proofoven-ir/src/attrs.rs:1560-1575, 1696-1718` (`BigNat::mul`, `BigNat::pow`, `ExactRational::pow_i32`)
  - `compiler/crates/proofoven-ir/src/schemes.rs:4125-4170` (duplicate `BigNat::mul`/`pow` in `extract_correctness_delta`)

- **Observed vs. Expected:**
  - `MAX_RATIONAL_EXP = 16_384` caps only the single-operator exponent `exp` in `pow_i32`. Nested exponentiation such as `(2 ^ 4096) ^ 512` (or `((2 ^ 16384) ^ 16384)`) passes the `exp <= 16_384` check at every AST node while producing multi-million-bit `BigNat` values multiplied via `O(N^2)` schoolbook multiplication in both `attrs.rs` (during `check_attributes`) and `schemes.rs` (during `analyze_all_schemes`).
  - **Expected:** Bound the total limb count / bit length of `BigNat` across all arithmetic operations (e.g., max `2048` limbs ≈ `61,000` bits) and fail cleanly with `E_ATTR_INVALID_ARG`.

- **Minimal Repro, Command, Real Output & Control:**
  ```oven
  // attr_pow_dos3.oven
  level L1
  @correctness(delta = (2 ^ 4096) ^ 512)
  scheme PowDos is BlockCipher:
    fn keygen() -> Bits(8):
      k <-$ Bits(8)
      return k
    fn encrypt(k: Bits(8), m: Bits(8)) -> Bits(8):
      return m xor k
    decrypt = encrypt^-1
  ```
  - Command: `/usr/bin/time -f "elapsed=%es" timeout 3 compiler/target/release/oven --format plain check attr_pow_dos3.oven`
  - Real output: **HUNG >3.00s** (killed by `timeout 3`, exit status `124`).
  - Control (`(2 ^ 4096) ^ 32`): completes in `0.21s` (`✓ OK`, already exceeding `2^16384`).

- **Proposed Fix:** Enforce a hard maximum limb budget (e.g., `MAX_LIMBS = 2048`) inside `BigNat::mul` and `BigNat::pow`, returning `Err("rational constant exceeds maximum precision")`, and remove the duplicate `BigNat` copy in `schemes.rs`.

---

### `R3-INV-06` — `lower.rs` omits `TopDecl::Reduction.methods` from `collect_all_top_decls`, `strip_top_decls`, and `visit_top_decl`, bypassing attribute validation, `@constant_time`, and `proof_pure_digest` purity

- **Class:** `INCOMPLETE-SILENT` / `FAIL-OPEN`
- **Severity:** **HIGH**
- **Locations:**
  - `compiler/crates/proofoven-ir/src/lower.rs:145-152` (`strip_top_decls` ignores `methods`)
  - `compiler/crates/proofoven-ir/src/lower.rs:724-735` (`visit_top_decl` ignores `methods`)
  - `compiler/crates/proofoven-ir/src/lower.rs:2485-2505` (`collect_all_top_decls` ignores `methods`)

```rust
// compiler/crates/proofoven-ir/src/lower.rs:145-152
TopDecl::Reduction { attrs, assumption, body, .. } => { // `methods` ignored!
    count += strip_attrs(attrs);
    if let Some(a) = assumption { count += strip_expr_nested(&mut a.node); }
    count += strip_stmts(body);
}

// compiler/crates/proofoven-ir/src/lower.rs:2487-2503
pub(crate) fn collect_all_top_decls(decls: &[Spanned<TopDecl>]) -> Vec<&Spanned<TopDecl>> {
    // descends into Module, Algebra, Scheme, Assumption.games — NEVER Reduction.methods!
}
```

- **Observed vs. Expected:**
  - Methods declared inside `reduction R(ch) for DDH(G):` are stored in `TopDecl::Reduction { methods, .. }`.
  - Because `collect_all_top_decls` omits `Reduction.methods`, every pass driven by `collect_all_top_decls` (`attrs::check_attributes`, `@constant_time` secret-branch checks, `bitword_items`/`alglatq_items` lowering, Big-O analysis, effect inference) completely skips reduction methods:
    1. `@totally_bogus_attr(1, 2, 3)` and `@constant_time` with a secret branch inside a reduction method pass `oven check` with **`✓ OK` (`rc=0`, 0 errors, 0 warnings)**.
    2. Adding a non-semantic `print("debug trace")` inside a reduction method perturbs `proof_pure_digest` (`0aa5b7b17bba4f06` vs `98c34e2480f8c81d`, `Stripped: 0`), violating the zero-effect proof-purity invariant.
  - **Expected:** `collect_all_top_decls`, `strip_top_decls`, and `visit_top_decl` must all descend into `Reduction.methods` (and `strip_top_decls`/`visit_top_decl` should also cover `SBox.where_binds` and `GamePatch::OnHandler.guard`).

- **Minimal Repro, Command, Real Output & Control:**
  ```oven
  // lower_red_clean.oven
  level L2
  algebra G:
    type Elem
  assumption DDH(G):
    x <-$ Bits(8)
    return x
  reduction R(ch) for DDH(G):
    @totally_bogus_attr(1, 2, 3)
    @constant_time
    fn secret_oracle(secret_k: Bits(8)) -> Bits(8):
      if secret_k == 0x00:8:
        return secret_k xor 0xFF:8
      return 0x00:8
  ```
  - Command: `compiler/target/release/oven --format plain check lower_red_clean.oven`
  - Real output: `rc=0`, `== ProofOven Check [✓ OK] ==` (`0 error(s), 0 warning(s)`).
  - Control (identical `fn secret_oracle` at top level): `oven --format plain check` → `rc=1`, emits `[E_UNKNOWN_ATTR]` AND `[E_TYPE_SECRET_BRANCH]`.
  - Proof-pure digest test (`lower_red_pure1.oven` vs `lower_red_pure2.oven` adding `print("debug trace")`): `Proof-Pure` changes from `0aa5b7b17bba4f06` to `98c34e2480f8c81d` (`Stripped: 0`); top-level control stays identical (`197aa3cd357f1650 == 197aa3cd357f1650`, `Stripped: 1`).

- **Proposed Fix:** Add `methods` traversal to `TopDecl::Reduction` in `strip_top_decls`, `visit_top_decl`, and `collect_all_top_decls` in `lower.rs`.

---

### `R3-INV-07` — `lower.rs` `is_replay_guard_cond` and `stmt_refreshes_state` accept trivial decoys (`assert(a == 2 - 1)`, `dummy = 42`), bypassing replay-guard plugins and Gate 6 mobile `on_heal` refresh checks

- **Class:** `FAIL-OPEN` / `SOUND-FP`
- **Severity:** **HIGH**
- **Locations:**
  - `compiler/crates/proofoven-ir/src/lower.rs:2125-2158` (`is_replay_guard_cond` → `ProtoItem.has_replay_guard` → `plugin_registry.rs:1043` and `smt_z3.rs:68`)
  - `compiler/crates/proofoven-ir/src/lower.rs:2024-2057` (`stmt_refreshes_state` → `OnHealHookIr.refreshes_state` → `adequacy.rs:1267`)

```rust
// compiler/crates/proofoven-ir/src/lower.rs:2137-2140
fn round_minus_one(e: &Expr) -> bool {
    match e {
        Expr::Binary { op: BinOp::Sub, rhs, .. } if matches!(rhs.node, Expr::Int(1)) => true,
        ...
    }
}
// compiler/crates/proofoven-ir/src/lower.rs:2033-2037
Pattern::Ident(lhs) => {
    !matches!(&value.node, Expr::Ident(rhs) if rhs == lhs) // `dummy = 42` -> true!
}
```

- **Observed vs. Expected:**
  1. **Replay-guard forgery:** `is_replay_guard_cond` sets `proto.has_replay_guard = true` on ANY `assert` or `verify` containing `ident == <anything> - 1` or `ident == ident + 1`, without checking that either variable is a protocol `state:` counter or round index, or that the state counter is updated. Adding `a = 1; assert(a == 2 - 1)` to a replay-vulnerable protocol flips `oven attack --plugin CheckReplay` (with `require_replay_guard = true`) from `FINDINGS DETECTED` (`rc=5`) to `NO ATTACK FOUND WITHIN MODEL` (`rc=0`).
  2. **Mobile `on_heal` forgery:** `stmt_refreshes_state` treats any non-self local assignment (`dummy = 42`, which neither samples randomness nor touches protocol `state:`/`sk`) or any function call whose name contains `"refresh"`/`"rotate"`/`"renew"` as a valid proactive secret refresh, silencing Gate 6 `W_MOBILE_ON_HEAL_NO_REFRESH`.
  - **Expected:** `has_replay_guard` must verify that a declared `state:` counter is compared against the incoming/round variable (`r == counter + 1` or `r > counter`) AND updated after the `verify`. `stmt_refreshes_state` must require fresh sampling (`<-$`) flowing into declared protocol `state:` variables.

- **Minimal Repros, Commands, Real Outputs & Controls:**
  1. Replay bypass (`det_replay_bypass.oven` vs `det_replay_ctrl.oven`):
     ```oven
     level L2
     protocol ReplayTarget:
       parties: A, B
       threat: malicious (1-of-2, PPT)
       state:
         bal = 100
       round r in 1..4:
         A -> B: 10
         B:
           a = 1
           assert(a == 2 - 1)
           bal = bal - 10

     detector CheckReplay on proto:
       code = "E_CUSTOM_NO_REPLAY_GUARD"
       severity = "error"
       require_replay_guard = true
     ```
     - Control (without `a = 1; assert(a == 2 - 1)`): `oven --format plain attack det_replay_ctrl.oven --plugin CheckReplay` → `rc=5`, `[E_CUSTOM_NO_REPLAY_GUARD] proto ReplayTarget has_replay_guard=false`.
     - Bypass: `oven --format plain attack det_replay_bypass.oven --plugin CheckReplay` → `rc=0`, `NO ATTACK FOUND WITHIN MODEL`.
  2. Mobile `on_heal` bypass (`lower_mobile_fake.oven` vs `lower_mobile_ctrl.oven`):
     - `threat: Mobile(threshold: 1)` with `on heal(A): dummy = 42` → `oven --format plain check` returns `✓ OK` (`0 warning(s)`, `rc=0`).
     - Control (`on heal(A): sk = sk`) → emits `[W_MOBILE_ON_HEAL_NO_REFRESH]`.

- **Proposed Fix:** Pass declared `state:` slot names and loop-round variable names into `collect_proto_info`; require `verify` (not `assert`) relating a round/message variable to a `state:` slot with a subsequent update for `has_replay_guard`, and require randomness (`<-$`) writing to a `state:` slot for `refreshes_state`.

---

### `R3-INV-08` — `@allow(...)` scanning bugs: a `// two_time_pad` comment on `@allow(legacy_primitive)` suppresses `E_TYPE_NONCE_REUSE` file-wide, and `@allow(scheme_missing_inverse)` on one scheme leaks to every other scheme in the file

- **Class:** `FAIL-OPEN` / `SOUND-FP`
- **Severity:** **HIGH**
- **Locations:**
  - `compiler/crates/proofoven-ir/src/freshness.rs:1550-1575` (`file_allows_two_time_pad`)
  - `compiler/crates/proofoven-ir/src/schemes.rs:3894-3925` (`source_has_unattached_allow_tag`)

```rust
// compiler/crates/proofoven-ir/src/freshness.rs:1557-1561
if !seen_decl
    && (trimmed.starts_with("@allow(") || trimmed.starts_with("[allow("))
    && trimmed.contains("two_time_pad")
{
    return true;
}

// compiler/crates/proofoven-ir/src/schemes.rs:3916-3918
if s == target_tag {
    // Only treat as file-level if followed by `level`/`import` or at top-level before scheme.
    return true; // BUG: returns true for ANY @allow(scheme_missing_inverse) anywhere in the file!
}
```

- **Observed vs. Expected:**
  1. Writing `@allow(legacy_primitive) // note: not two_time_pad` at the top of a file causes `file_allows_two_time_pad` to return `true` because it checks `trimmed.contains("two_time_pad")` on raw source text without stripping `//` comments or parsing `@allow` arguments — downgrading `E_TYPE_NONCE_REUSE` (`🔥 BURNT`, `rc=5`) to a warning (`rc=0`).
  2. Placing `@allow(scheme_missing_inverse)` on `SchemeA` causes `source_has_unattached_allow_tag` to return `true` unconditionally, silencing `W_SCHEME_MISSING_INVERSE` on every other scheme (`SchemeB`, etc.) in the same file.
  - **Expected:** Both file-level allow helpers must parse only unattached leading `@allow(...)` / `[allow(...)]` tokens (before `level`/`import`/`const`/`secparam`/`type`), ignoring comments and declaration-attached attributes — using a single shared helper in `attrs.rs`.

- **Minimal Repros, Commands, Real Outputs & Controls:**
  1. `attr_comment_ttp.oven`:
     ```oven
     @allow(legacy_primitive) // note: not two_time_pad
     level L2
     fn bad_otp(m1: Bits(128), m2: Bits(128)) -> (Bits(128), Bits(128)):
       k <-$ Bits(128)
       return (m1 xor k, m2 xor k)
     ```
     - `oven --format plain check attr_comment_ttp.oven` → `rc=0`, `[W_TYPE_KEY_REUSE_ALLOWED] (warning)`.
     - Control (replacing comment with `// harmless comment`): `oven --format plain check` → `rc=5`, `[E_TYPE_NONCE_REUSE] (error · 🔥 BURNT)`.
  2. `attr_smi_leak.oven` (`@allow(scheme_missing_inverse)` on `SchemeA` followed by bare `scheme SchemeB:` with only `encrypt`):
     - `oven --format plain check attr_smi_leak.oven` → 0 `W_SCHEME_MISSING_INVERSE` warnings (both `SchemeA` AND `SchemeB` silenced).
     - Control (removing `@allow` from `SchemeA`): emits `W_SCHEME_MISSING_INVERSE` on both `SchemeA` and `SchemeB`.

- **Proposed Fix:** Consolidate all file-level `@allow(tag)` detection into a single token-based function in `attrs.rs` that verifies the attribute is unattached (via `followed_by_unattached_decl`) and never scans raw comment text.

---

### `R3-INV-09` — Static `oven check`/`compile` never runs `derive_inverse` on scheme-member `decrypt = encrypt^-1` aliases (`NonInv64` passes with 0 errors), while `invert.rs` fails to resolve `const` moduli in `Z(Q)` (`SOUND-FN`)

- **Class:** `INCOMPLETE-SILENT` / `SOUND-FN`
- **Severity:** **MED**
- **Locations:**
  - `compiler/crates/proofoven-ir/src/typecheck.rs:9635-9648` (`resolve_target` handles scheme methods via `static_scheme_method_inverse_sig`, never invoking `crate::invert::derive_inverse`, unlike free functions at lines 9600–9620)
  - `compiler/crates/proofoven-cli/src/compile.rs:301, 336, 474` (`if let Ok(d) = derive_inverse(...)` silently discards `Err(NotInvertible)`)
  - `compiler/crates/proofoven-ir/src/invert.rs:692-700` (`resolve_ty` matches only literal `Expr::Int(n)` inside `Z(n)`/`F(n)`, not `eval_const_i128(e)`)

- **Observed vs. Expected:**
  1. Inside a `scheme`, `fn encrypt(k: Bits(64), m: Bits(64)) -> Bits(64): return 0:64` paired with `decrypt = encrypt^-1` passes `oven check` (`rc=0`, 0 errors) and `oven compile --show-derived` (`✓ COMPILED`, silently printing `(no Tier C inverse usages found)`), even though `Bits(64)` is outside the small-tabulation domain and `encrypt` is provably constant.
  2. Valid invertible cipher `const Q = 17; scheme ConstQ: fn encrypt(k: Z(Q), m: Z(Q)) -> Z(Q): return (3 * m) + k; decrypt = encrypt^-1` fails Tier C derivation (`E_NOT_INVERTIBLE: multiplication on plain Int/unknown type`) because `resolve_ty` does not call `eval_const_i128(e)` on `Z(Q)` (while literal `Z(17)` works).

- **Minimal Repros, Commands, Real Outputs & Controls:**
  1. `inv_noninv_64.oven`: `oven --format plain check inv_noninv_64.oven` → `rc=0` (`0 error(s), 1 warning(s)`).
  2. `inv_const_q.oven` (`const Q = 17` with `Z(Q)`): `oven --format plain check` → `rc=0`, `compile --show-derived` → `(no Tier C inverse usages found)`, `test` → `rc=1` (`E_NOT_INVERTIBLE: multiplication on plain Int/unknown type`).
     - Control (`Lit17` with literal `Z(17)`): `oven --format plain test` → `rc=0`, `✓ 1 PASSED` (1000 trials).

- **Proposed Fix:** Invoke `crate::invert::derive_inverse` for non-finite scheme-member `decrypt = encrypt^-1` aliases in `typecheck.rs` (surfacing `E_NOT_INVERTIBLE` statically), and replace `if let Expr::Int(n) = &e.node` with `self.eval_const_i128(e)` in `invert.rs:694`.

---

### `R3-INV-10` — `attrs.rs` permits contradictory/duplicate attributes, advertises unparseable `@secret` on `const`, and does not validate `@roles` parameter names

- **Class:** `DRIFT` / `INCOMPLETE-SILENT`
- **Severity:** **MED**
- **Locations:**
  - `compiler/crates/proofoven-ir/src/attrs.rs:191-199, 402-409` (`@secret` allows `AttrTarget::CONST`, yet `TopDecl::Const` has no `attrs` and parser rejects `@secret\nconst MY_KEY = 0x1234:16`)
  - `compiler/crates/proofoven-ir/src/attrs.rs:380-400, 452-510` (no duplicate or mutual-exclusion validation across a declaration's `attrs` list)
  - `compiler/crates/proofoven-ir/src/attrs.rs:889-955` & `schemes.rs:3850-3880` (`@roles(msg = "does_not_exist")` never verifies that bound names exist in the annotated function's parameter list)

- **Observed vs. Expected:**
  - A single declaration may carry `@no_auto_test` + `@auto_test(trials = 100)`, duplicate `@correctness(delta = 2^-128)` + `@correctness(delta = 1)`, `@concurrent` + `@sequential` + `@max_concurrency(1)` + `@max_concurrency(9999)`, or `@one_way` + `@inverse(f)` with 0 attribute diagnostics (silently using first-wins or last-wins precedence).
  - `@roles(msg = "does_not_exist")` produces no `E_ATTR_INVALID_ARG`, instead silently misclassifying the real message parameter `m` as a shared key parameter.
  - `@secret\nconst MY_KEY = 0x1234:16` fails parsing with `[E_SYN_UNEXPECTED_TOKEN] expected declaration after attribute, found identifier` despite `ATTR_REGISTRY` listing `AttrTarget::CONST` as a valid target for `@secret`.

- **Minimal Repros, Commands & Real Outputs:**
  - `attr_dups.oven` (`@no_auto_test` + `@auto_test(trials = 100)` + dual `@correctness` + `@concurrent` + `@sequential` + dual `@max_concurrency` + `@roles(msg = "does_not_exist")`): `oven --format plain check` emits 0 attribute errors for any of these conflicts.
  - `attr_ct_and_inv.oven` (`@one_way` + `@inverse(f)` on `fn f_inv`): 0 attribute errors.
  - `attr_unattached.oven` (`@secret\nconst MY_KEY = 0x1234:16`): `rc=1`, `[E_SYN_UNEXPECTED_TOKEN]`.

- **Proposed Fix:** Add per-declaration duplicate and mutual-exclusion checks in `attrs::check_attributes` (`no_auto_test` vs `auto_test`, `concurrent`/`ros_exposed` vs `sequential`/`single_session`, `one_way` vs `inverse`, duplicate single-valued attrs), validate `@roles` parameter names against `Fn.params`, and either support attributes on `TopDecl::Const` in the parser/AST or remove `AttrTarget::CONST` from `@secret`.

---

### `R3-INV-11` — `lower.rs` drops module qualification on `TopDecl::Protocol` (causing false `E_ADEQ_PROTOCOL_IDENTITY_MISMATCH` on distinct `M1.P`/`M2.P`) and `TopDecl::Theorem`/`Lemma`, and mutates `ir.level` on forbidden nested `level` directives

- **Class:** `MAPPING-WRONG` / `SOUND-FN`
- **Severity:** **MED**
- **Locations:**
  - `compiler/crates/proofoven-ir/src/lower.rs:781-793, 1525-1565` (lowers `TopDecl::Protocol` using bare `name` instead of `self.qualified_display_name(name)`, unlike `Algebra`/`Scheme`/`SBox`/`Fn`)
  - `compiler/crates/proofoven-ir/src/lower.rs:902` (lowers `TopDecl::Theorem`/`Lemma` using bare `name`)
  - `compiler/crates/proofoven-ir/src/lower.rs:621-623` (`TopDecl::Level(lvl)` unconditionally overwrites `self.level = *lvl`)

- **Observed vs. Expected:**
  1. Two distinct protocols `M1.P` and `M2.P` inside `module M1:` and `module M2:` are both lowered with `name = "P"` into `ir.proto_items`, triggering a false-positive `[E_ADEQ_PROTOCOL_IDENTITY_MISMATCH] protocol 'P' has conflicting definitions`.
  2. When a `level L3` file contains an invalid nested `module HideLevel: level L0`, `lower.rs` sets `ir.level = Level::L0` (last-write-wins), suppressing `E_L3_ADMIT_FORBIDDEN` in the same diagnostic pass (though `E_LEVEL_DUPLICATE` still fails the check with `rc=1`).

- **Minimal Repros, Commands & Real Outputs:**
  1. `lower_mod_proto_dup.oven` (`module M1: protocol P: ...` and `module M2: protocol P: ...`):
     - `compiler/target/release/oven --format json compile lower_mod_proto_dup.oven` → emits `[E_ADEQ_PROTOCOL_IDENTITY_MISMATCH] protocol 'P' has conflicting definitions` and two `bigo_estimates` both named `"P"`.
  2. `lower_level_downgrade.oven` (`level L3`, `theorem cheated_l3` with `by admit`, plus `module HideLevel: level L0`):
     - `oven --format plain check` reports `E_LEVEL_DUPLICATE` only (drops `E_L3_ADMIT_FORBIDDEN`), and `oven --format plain bake --no-lean` prints `Level L0`.
     - Control (without `module HideLevel: level L0`): emits `[E_L3_ADMIT_FORBIDDEN]`.

- **Proposed Fix:** Qualify `ProtoItem`/`ProtocolIr` and `TheoremItem` names with `self.qualified_display_name(name)` (matching `Algebra`/`Scheme`/`SBox`/`Fn`), and only record `TopDecl::Level` at top-level (when `self.module_path.is_empty()`) using monotonic `max` so nested/duplicate `level` directives can never downgrade `ir.level`.

---

## 3. Clean Invariants & Convergence Log

The following areas in `invert.rs`, `attrs.rs`, and `lower.rs` were explicitly probed and **held up cleanly**:

1. **`@allow(broken_primitive)` cannot suppress `E_BROKEN_PRIMITIVE` on claimed protocols:** On a protocol using `DES` and `verify h == MD5.hash(m)` with `threat: malicious (1-of-2, PPT)`, `oven bake --no-lean` still returns `🔥 BURNT` (`LEG-DES`, `LEG-MD5`, `E_BROKEN_PRIMITIVE`) even with file-level `@allow(broken_primitive)`.
2. **`@allow(admit)` cannot suppress `E_L3_ADMIT_FORBIDDEN`:** Placing `@allow(admit)` at the top of an `L3` file still triggers `E_L3_ADMIT_FORBIDDEN` (`◔ UNDERBAKED`) on `by admit`.
3. **Bracket `[...]` vs `@...` attribute parity:** `[constant_time]` enforces `E_TYPE_SECRET_BRANCH` identically to `@constant_time`, `[auto_test(trials = 0)]` emits `E_ATTR_INVALID_ARG`, and `[allow(totally_bogus_tag)]` emits `E_ATTR_INVALID_ARG` (including unattached before `level`).
4. **Unknown / invalid attributes before `level`/`const`/`type` rejected at parse time:** `@totally_fake_attr(999)` before `level`, `const`, or `type` fails closed with `E_SYN_UNEXPECTED_TOKEN` (`✗ RAW`, `rc=1`).
5. **`@inverse(nonexistent_fn)` validated statically:** Emits `E_INVERSE_NOT_FOUND` (`✗ RAW`, `rc=1`).
6. **`TopDecl::Impl` top-level attributes checked & block warned:** `@totally_bogus_impl_attr(999)` on `impl Foo:` emits `E_UNKNOWN_ATTR` alongside `W_IMPL_IGNORED`.
7. **Undeclared parties in `on recv`/`on corrupt`/`on heal` caught by Gate 7:** `Ghost1`, `Ghost2`, and `Ghost3` all trigger `E_ADEQ_UNKNOWN_PARTY` alongside `on input`.
8. **Hidden `admit()` inside `if true: admit()` / `_ = admit()` rejected:** Fails closed with `E_NAME_UNDEFINED` + `E_PROVER_EMPTY_PROOF`.
9. **CoreV3Correct L3 scheme correctness gate catches broken Tier C derivations:** `FeistelSwap` (`SwapPair` bug), `ModDrop`, `IfConst`, and `DeadAssign` all fail `oven bake` at `L3` with `E_L3_ADMIT_FORBIDDEN` + `E_SCHEME_ROUNDTRIP_FAILED` because `correct_v3.rs` lowers and checks the actual forward and derived ASTs.
10. **Clean Tier C derivations that passed 1000/1000 trials:** `FeistelNoSwap` (without final swap), `PowZ15` (`x^3` on square-free `Z(15)`), `Lit17` (`(3 * m) + k` on literal `Z(17)`), `Perm4` (`[m[(i + 1) % 4] | i in 0..4]` on `Byte[4]`), `Concat16` (`Bits(16) || Bits(16)`), `RotBits12` (`(m <<< 3) xor k`), and `enc_left` (`M * m`).
