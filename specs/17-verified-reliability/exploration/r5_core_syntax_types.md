# Round-5 Core Convergence Exploration #1: Core Lexer/Parser/Typechecker/Lowering Cross-Feature Combinator Fuzzer (`R5-SYN`)

- **Phase / Track:** Spec 17 Phase A — Round-5 Core Convergence Subagent #1 (`proofoven-syntax`, `proofoven-ir`)
- **Audited Binary:** `compiler/target/release/oven` (`oven 0.5.2`, invoked exclusively with `--format plain`)
- **Date:** 2026-12-29
- **Deduplication Baseline:** Verified against `specs/17-verified-reliability/reports/gate-G-A.md` §4 and Rounds 1–4 front-end reports (`deep_syntax_ir.md`, `r2_compiler_lsp_kitchen.md`, `r3_invert_attrs_lower.md`, `r4_threat_names_resolve.md`). Zero findings below duplicate Rounds 1–4 (`DEEP-SYN-01..15`, `R2-CMP-01..14`, `R3-INV-01..11`, `R4-IR-01..09`).
- **Scope:** Read-only across the repository; this report is the sole written file. All 464 scratch test cases were generated and executed in `/tmp/po-r5-syntax/` and deleted upon completion.

---

## 1. Summary Table of Genuinely New Findings (`R5-SYN-01`..`R5-SYN-06`)

| ID | Class (§6) | Severity | One-Line Summary | Status |
|---|---|---|---|---|
| `R5-SYN-01` | `SOUND-FP`, `FAIL-OPEN` | **CRITICAL** | Passing a nonce or one-time pad as a parameter to an anonymous/local lambda or pipe-lambda (`pad \|> ((p) => m xor p)`, `mask = (p, m) => m xor p`, or a local lambda inside `scheme.encrypt`) completely bypasses `freshness.rs` (`E_TYPE_NONCE_REUSE`), `flow.rs` `ParamPolicy` summaries, and dynamic `oven attack` (`BRK-25`), flipping `🔥 BURNT (rc=5)` to `✓ OK / NO ATTACK FOUND (rc=0)` | **Confirmed** |
| `R5-SYN-02` | `SOUND-FP`, `SOUND-FN`, `TYPE-ERASURE` | **HIGH** | Flat unscoped front-end tables across nested `module`s + `const` width erasure: `module M: type Key = Bits(256)` overwrites outer `type Key = Bits(128)` globally (false reject on valid outer code + false accept on invalid outer code) and leaks inner aliases out; `module M: enum Auth: Allow` overwrites outer `enum Auth` and silences `E_TYPE_NON_EXHAUSTIVE_MATCH`; `struct` names unify across modules (`M.Box` → outer `Box`); `const W = 128; Bits(W)` erases to wildcard `Bits(None)` | **Confirmed** |
| `R5-SYN-03` | `FAIL-OPEN`, `INCOMPLETE-SILENT` | **HIGH** | Static control-flow & return checking completely absent from `typecheck.rs`: `break`/`continue` outside loops (`fn`, `if`, lambda, top-level), top-level `return`, bare `return` in `fn() -> Int`, missing return paths (`if b: return 1`), non-Unit functions with no `return`, and unbounded `loop:`/`while` at `level L3` all pass `oven check` (`✓ OK`, `rc=0`) and `oven bake --no-lean` (`rc=0`), crashing or returning `Unit` at runtime | **Confirmed** |
| `R5-SYN-04` | `TYPE-ERASURE`, `FAIL-OPEN` | **HIGH** | Tuple destructuring (`bind_pattern_type`, `typecheck.rs:10918`) never checks tuple arity or tuple-ness of the RHS: `(a, b, c) = (1, 2)`, `(a, b) = (1, 2, 3)`, `(a, b) = 42`, and `for (a, b, c) in [(1, 2)]` all pass `oven check` (`✓ OK`, `rc=0`) across `L0..L3` and crash at runtime | **Confirmed** |
| `R5-SYN-05` | `TYPE-ERASURE`, `FAIL-OPEN` | **MED** | Pipe precedence (`3 \|> dbl + 1` → `(dbl + 1)(3)`; `3 \|> dbl(2) + 1` → `(dbl(2) + 1)(3)`) combines with `check_binary_op` allowing `Fn + Int` and `check_calls_in_expr` only rejecting literal callees (ignoring typed non-callable expressions like `(1 + 2)(3)`), so broken piped arithmetic passes `oven check` (`✓ OK`, `rc=0`) and crashes at runtime | **Confirmed** |
| `R5-SYN-06` | `ROBUSTNESS`, `TYPE-ERASURE` | **MED** | Block-vs-literal ambiguity & lambda-block return erasure: `parse_match_stmt` rejects valid Map/Set literals (`0 => {0: 1}`, `0 => {1, 2}`); `looks_like_lambda_block` rejects braced lambdas containing `if:`/`for:`/`while:`/`match:` while misparsing single-element Set `(n) => { n }` as a block; `LambdaBody::Block` erases its return type to `CanonType::Any` (`(n: Int) => { return "hello" }` passes `fn() -> Int`) | **Confirmed** |

**Totals:** `6` genuinely new confirmed findings (**`1 CRITICAL`**, **`3 HIGH`**, **`2 MED`**, **`0 LOW`**, **`0 (read-only)`**).

---

## 2. Detailed Findings (§6 Rubric)

---

### `R5-SYN-01` — Lambda-parameter & pipe-lambda indirection bypasses `freshness.rs` (`E_TYPE_NONCE_REUSE`), `flow.rs` interprocedural summaries, and `oven attack` (`BRK-25`)

- **Class:** `SOUND-FP`, `FAIL-OPEN` · **Severity:** **CRITICAL** · **Status:** Confirmed
- **Locations:**
  - `compiler/crates/proofoven-ir/src/freshness.rs:1123-1280` (`Expr::Call` resolves only named top-level/scheme callables via `self.flow.resolve_callee`; never binds arguments into inline `Expr::Lambda` or local-variable lambdas)
  - `compiler/crates/proofoven-ir/src/freshness.rs:1416-1435` (`Expr::Lambda` deletes every lambda parameter `p.name` from `body_env.bindings` without propagating caller argument bindings)
  - `compiler/crates/proofoven-ir/src/flow.rs:1150-1169, 1223-1241` (`eval_expr` for `Expr::Lambda` ignores `params` and `eval_call` cannot summarize local lambda values, leaving `ParamFlow.used_in_mask` / `used_as_nonce` false for `scheme` methods that delegate through a local lambda)

```rust
// compiler/crates/proofoven-ir/src/freshness.rs:1416-1425
Expr::Lambda { params, body } => {
    let mut body_env = env.clone();
    for p in params {
        body_env.bindings.remove(&p.name);
        body_env.ct_bindings.remove(&p.name);
    }
    match body {
        LambdaBody::Expr(e) => {
            self.check_expr(&e.node, e.span, &[], loop_depth + 1, &mut body_env, scope);
        }
```

- **Observed vs. Expected:**
  - Distinct from `DEEP-SYN-04` (variable reassignment, `Map`, `List`), passing a sampled one-time pad or AES-GCM nonce **as a parameter to a pipe-lambda or local lambda** completely severs freshness and interprocedural flow tracking:
    1. **Pipe-lambda OTP reuse (`pad |> ((p) => m1 xor p)`):** `oven check` flips from `🔥 BURNT (rc=5, E_TYPE_NONCE_REUSE)` to **`✓ OK (rc=0, 0 error(s), 0 warning(s))`**, and `oven attack` flips from `🔥 BURNT (rc=5, BRK-25 VERIFIED 4/4)` to **`NO ATTACK FOUND WITHIN MODEL (rc=0)`**.
    2. **Local lambda OTP / AES-GCM nonce reuse (`mask = (p, m) => m xor p; mask(pad, m1); mask(pad, m2)` and `enc = (nonce, msg) => AES_GCM.encrypt(k, nonce, "a", msg); enc(n, "m1"); enc(n, "m2")`):** Both `oven check` and `oven attack` flip to **`✓ OK` / `NO ATTACK FOUND WITHIN MODEL` (`rc=0`)**, and `oven bake --no-lean` awards **`◌ PROOFED` (`rc=0`)**.
    3. **Scheme-internal local lambda (`scheme BadOTPLam`):** Wrapping `m xor k` inside `f = (p, x) => x xor p; return f(k, m)` inside `encrypt` causes `flow.rs` to infer `ParamPolicy::Reusable` for `k`, flipping callers of `(BadOTPLam.encrypt(k, m1), BadOTPLam.encrypt(k, m2))` from `🔥 BURNT (rc=5, E_TYPE_NONCE_REUSE + BRK-25 VERIFIED)` to **`0 error(s)` (`check rc=0`) and `NO ATTACK FOUND WITHIN MODEL` (`attack rc=0`)**.
  - **Expected:** Inline lambda calls, pipe-desugared lambda calls, and local lambda bindings must bind argument flow/freshness facts to lambda parameters in both `flow.rs` and `freshness.rs`, preserving `E_TYPE_NONCE_REUSE` and `BRK-25` detection.

- **Minimal Repros, Exact Commands, Real Outputs & Controls:**
  - **Repro A — Pipe-lambda OTP (`brk25_pipe_lambda_fn.oven`):**
    ```oven
    level L2
    fn enc_two(m1: Bits(128), m2: Bits(128)) -> (Bits(128), Bits(128)):
      pad <-$ Bits(128)
      c1 = pad |> ((p) => m1 xor p)
      c2 = pad |> ((p) => m2 xor p)
      return (c1, c2)
    ```
    Commands & verbatim outputs:
    ```text
    $ compiler/target/release/oven --format plain check brk25_pipe_lambda_fn.oven   # rc=0
    == ProofOven Check [✓ OK] ==
    Digest  ff131dbf5876911c  ·  0 error(s), 0 warning(s)

    $ compiler/target/release/oven --format plain attack brk25_pipe_lambda_fn.oven  # rc=0
    == ProofOven Attack [NO WITNESS [298ms]] ==
    Result  NO ATTACK FOUND WITHIN MODEL
    ```
  - **Repro B — Local lambda inside `scheme.encrypt` (`brk25_lambda_scheme.oven`):**
    ```oven
    level L2
    scheme BadOTPLam is SymEnc:
      fn keygen() -> Bits(128):
        k <-$ Bits(128)
        return k
      fn encrypt(k: Bits(128), m: Bits(128)) -> Bits(128):
        f = (p, x) => x xor p
        return f(k, m)
      fn decrypt(k: Bits(128), c: Bits(128)) -> Bits(128):
        return c xor k

    fn use_bad(m1: Bits(128), m2: Bits(128)) -> (Bits(128), Bits(128)):
      k <-$ Bits(128)
      return (BadOTPLam.encrypt(k, m1), BadOTPLam.encrypt(k, m2))
    ```
    Output: `check` → `rc=0` (`0 error(s), 1 warning(s)` — only `W_SCHEME_DETERMINISTIC_ENCRYPT`), `attack` → `rc=0` (`NO ATTACK FOUND WITHIN MODEL`).
  - **Repro C — AES-GCM nonce reuse via pipe-lambda (`fresh_pipe_lambda_aesgcm.oven`):**
    ```oven
    level L2
    import std.crypto.AES_GCM
    protocol P_PipeLam:
      parties: A, B
      threat: malicious (1-of-2, PPT)
      A:
        k <-$ Bits(128)
        n <-$ Bits(96)
        (c1, t1) = n |> ((x) => AES_GCM.encrypt(k, x, "a", "m1"))
        (c2, t2) = n |> ((x) => AES_GCM.encrypt(k, x, "a", "m2"))
      A -> B: (c1, t1, c2, t2)
    ```
    Output: `check` → `rc=0` (`✓ OK`), `attack` → `rc=0` (`NO ATTACK FOUND WITHIN MODEL`), `bake --no-lean` → `rc=0` (`◌ PROOFED`).
  - **Controls (direct `m1 xor pad` / `m2 xor pad` and `BadOTP.encrypt` without local lambda):**
    ```text
    $ compiler/target/release/oven --format plain check brk25_ctrl_fn.oven   # rc=5
    == ProofOven Check [🔥 BURNT] ==
    [E_TYPE_NONCE_REUSE] (error · 🔥 BURNT) one-time key/nonce reused on 'pad': OneTimeMask policy violated: one-time pad sampled via `<-$` masks two distinct values ('m1' and 'm2') in 'xor'

    $ compiler/target/release/oven --format plain attack brk25_ctrl_fn.oven  # rc=5
    == ProofOven Attack [🔥 BURNT [292ms]] ==
    Defect #1 · [BRK-25] Distinguisher · target `enc_two` · ✓ VERIFIED (re-executed)
               message pairs through proofoven-eval; c1 xor c2 == m1 xor m2 held 4/4 trials -> VERIFIED
    ```

- **Family Search:** Checked both `freshness.rs` and `flow.rs`. Both inline `Expr::Lambda` callees (including all `x |> ((p) => ...)` desugarings) and local variables assigned a `Lambda` (`f = (p, m) => ...`) are completely opaque to parameter-level flow/freshness tracking.
- **Proposed Fix:** Track local lambda definitions in both `flow.rs` and `freshness.rs` (inline-evaluate or compute per-lambda `ParamFlow` summaries on `Expr::Lambda` and apply them at every `Expr::Call` site, including direct `Expr::Call { callee: Expr::Lambda { .. }, .. }`).

---

### `R5-SYN-02` — Flat unscoped front-end tables across nested `module`s (`type`, `enum`, `struct`) and `const`-parameter `Bits(W)` erasure

- **Class:** `SOUND-FP`, `SOUND-FN`, `TYPE-ERASURE` · **Severity:** **HIGH** · **Status:** Confirmed
- **Locations:**
  - `compiler/crates/proofoven-ir/src/type_canon.rs:208-221` (`TypeAliasTable::from_decls` flattens all `TopDecl::TypeAlias` across nested modules into one unscoped `BTreeMap<String, TypeExpr>`)
  - `compiler/crates/proofoven-ir/src/typecheck.rs:4999-5016` (`check_match_exhaustiveness_and_dropped_verify` flattens all `TopDecl::Enum` across nested modules into one unscoped `enums: BTreeMap<String, Vec<String>>`)
  - `compiler/crates/proofoven-ir/src/type_canon.rs` (`CanonType::Named(String)` erases module qualification on `struct` types, and `canonicalize_type` never evaluates `const` identifiers in `Bits(W)`, erasing `Bits(W)` to `Bits(None)`)

```rust
// compiler/crates/proofoven-ir/src/type_canon.rs:208-220
pub fn from_decls(decls: &[&Spanned<TopDecl>]) -> Self {
    let mut table = Self::new();
    for decl in decls {
        if let TopDecl::TypeAlias { name, target: Some(target), .. } = &decl.node {
            table.insert(name.clone(), target.clone()); // flat overwrite across modules!
        }
    }
    table
}
// compiler/crates/proofoven-ir/src/typecheck.rs:5002-5008
TopDecl::Enum { name, variants, .. } => {
    let vnames: Vec<String> = variants.iter().map(|(v, _)| v.clone()).collect();
    enums.insert(name.clone(), vnames); // flat overwrite across modules!
}
```

- **Observed vs. Expected:**
  1. **Module-local `type` overwrites outer `type` globally (both `SOUND-FN` and `SOUND-FP`):** Declaring `module M: type Key = Bits(256)` after top-level `type Key = Bits(128)` overwrites `Key` globally — causing valid outer `fn outer_valid(k: Key) -> Bits(128): return k` to **fail** (`E_TYPE_MISMATCH: expects Bits(128), got Bits(256)`) while invalid outer `fn outer_invalid(k: Key) -> Bits(256): return k` **passes** (`✓ OK`, `rc=0`). Module-local aliases (`module M: type Secret = Str`) also leak into outer scope (`fn outer(x: Secret) -> Str` passes `check`).
  2. **Module-local `enum` overwrites outer `enum`, silencing `E_TYPE_NON_EXHAUSTIVE_MATCH` and breaking valid matches:** Declaring an unrelated `module M: enum Auth: Allow` overwrites top-level `enum Auth { Allow, Deny, Revoked }`, causing a non-exhaustive match missing `Auth.Deny` and `Auth.Revoked` to pass `oven check` (`✓ OK`, `rc=0`). Conversely, declaring `module M: enum Tag { Alpha, Beta }` breaks a valid exhaustive match on outer `enum Tag { One, Two }` (`missing arm(s) for Tag.Alpha, Tag.Beta`).
  3. **Cross-module `struct` type confusion:** `struct Box { val: Int }` and `module M: struct Box { val: Str }` both canonicalize to `CanonType::Named("Box")`, so `fn leak_inner_as_outer() -> Box: return M.get_inner()` passes `oven check` (`rc=0`) and returns a `Str`-holding `M.Box` as outer `Box`.
  4. **`const` width erasure in `Bits(W)`:** `const W = 128; fn bad_width(k: Bits(W)) -> Bits(256): return k` passes `oven check` (`✓ OK`, `rc=0`) because `Bits(W)` erases to `Bits(None)` (whereas literal `Bits(128) -> Bits(256)` fails with `E_TYPE_MISMATCH`).
  - **Expected:** `TypeAliasTable`, `enums`, `structs`, and `const` value environments must be lexically scoped per module (inheriting enclosing scopes without leaking out or overwriting outer bindings), and `Bits(W)` must evaluate in-scope `const` integer expressions before width canonicalization.

- **Minimal Repros, Commands, Real Outputs & Controls:**
  - **Repro A — `type` overwrite (`mod_type_overwrite_outer_false_reject.oven` & `..._false_accept.oven`):**
    ```oven
    level L2
    type Key = Bits(128)
    module M:
      type Key = Bits(256)
    fn outer_valid(k: Key) -> Bits(128):
      return k
    ```
    Output (`oven --format plain check`): `rc=1`, `[E_TYPE_MISMATCH] (error · ✗ RAW) return statement in fn 'outer_valid' expects Bits(128), got Bits(256)`.
    Changing return type to `Bits(256)` yields `rc=0`, `== ProofOven Check [✓ OK] ==`.
  - **Repro B — `enum` overwrite silencing non-exhaustive match (`mod_enum_overwrite_silences_nonexhaustive.oven`):**
    ```oven
    level L2
    enum Auth:
      Allow
      Deny
      Revoked
    module M:
      enum Auth:
        Allow
    fn decide(a: Auth) -> Int:
      match a:
        Auth.Allow => 1
    ```
    Output (`oven --format plain check`): `rc=0`, `== ProofOven Check [✓ OK] ==`.
    Control (removing `module M:`): `rc=1`, `[E_TYPE_NON_EXHAUSTIVE_MATCH] non-exhaustive match on enum 'Auth': missing arm(s) for Auth.Deny, Auth.Revoked`.
  - **Repro C — `const` width erasure (`mod_const_bits_width_erasure.oven`):**
    ```oven
    level L2
    const W = 128
    fn bad_width(k: Bits(W)) -> Bits(256):
      return k
    ```
    Output (`oven --format plain check`): `rc=0`, `== ProofOven Check [✓ OK] ==`.
    Control (literal `Bits(128)`): `rc=1`, `[E_TYPE_MISMATCH] return statement in fn 'bad_width' expects Bits(256), got Bits(128)`.
  - **Repro D — Cross-module `struct` confusion (`mod_struct_shadow_cross_type.oven`):**
    ```oven
    level L2
    struct Box:
      val: Int
    module M:
      struct Box:
        val: Str
      fn get_inner() -> Box:
        return Box("hi")
    fn leak_inner_as_outer() -> Box:
      return M.get_inner()
    test "cross_struct":
      b = leak_inner_as_outer()
      assert(b.val == "hi")
    ```
    Output: `check` → `rc=0` (`✓ OK`), `test` → `rc=0` (`✓ 1 PASSED`).

- **Proposed Fix:** Build lexical scope frames (`outer -> module M -> module N`) for `type`, `enum`, `struct`, and `const` bindings during typechecking, qualify `CanonType::Named` with defining module path, and pass scoped `const` numeric bindings into `canonicalize_type` for `Bits(W)` / `Array[N]`.

---

### `R5-SYN-03` — Complete absence of static control-flow & return-path checking (`break`/`continue` outside loops, top-level `return`, missing returns, and `L3` unbounded `while`/`loop`)

- **Class:** `FAIL-OPEN`, `INCOMPLETE-SILENT` · **Severity:** **HIGH** · **Status:** Confirmed
- **Locations:**
  - `compiler/crates/proofoven-ir/src/typecheck.rs:10763-10917` (`check_stmts_types` handles `Stmt::Return(Some(e))` and `Stmt::Break(Some(e))` by only inferring `e`; completely ignores `Stmt::Return(None)`, `Stmt::Break(None)`, `Stmt::Continue`, loop nesting depth, function context, and definite-return analysis)
  - `compiler/crates/proofoven-ir/src/typecheck.rs` (`L3` termination pass checks only syntactic self-calls in `TopDecl::Fn`, never `Stmt::Loop` or unbounded `Stmt::While`)

- **Observed vs. Expected:**
  All of the following invalid programs pass `oven check` (`✓ OK`, `rc=0`, 0 errors, 0 warnings) across **all levels `L0..L3`** and `oven bake --no-lean` (`rc=0`), only to crash or produce `Unit` at runtime:
  1. `break` or `continue` outside any loop (in a plain `fn`, inside an `if`, inside a lambda within a loop, or at top level) → runtime `unexpected break outside loop` / `unexpected continue outside loop`.
  2. `return 42` at top level (`level L3`) → `check rc=0`, `bake --no-lean rc=0`, `roast rc=1`.
  3. Bare `return` (no value) in `fn f() -> Int` → returns `Unit` at runtime (`expected integer/bytes, got Unit`).
  4. Non-Unit function missing a `return` on an `else` path (`fn f(b: Bool) -> Int: if b: return 1`) or with zero `return` statements (`fn f() -> Int: x = 1`) → returns `Unit` at runtime (`cannot compare Unit and Int`).
  5. At `level L3`, `loop: x = 1` and `while n > 0: n = n + 1` pass `check` and `bake` with `0 error(s), 0 warning(s)` despite `L3` requiring termination proofs (`E_LEAN_TERMINATION_UNPROVED` fires on recursive `fn fact(n)`).
  - **Expected:** Statically reject `break`/`continue` outside enclosing loops (resetting loop depth across lambda/fn boundaries), reject `return` outside callables, check `Stmt::Return(None)` against non-Unit return types, enforce definite return on all paths for non-Unit functions, and require a termination measure or bound on `while`/`loop` at `L3`.

- **Minimal Repros, Commands, Real Outputs & Controls:**
  - **Repro A (`ctrl_break_runtime.oven`):**
    ```oven
    level L2
    fn f() -> Int:
      break
      return 42
    test "break_outside_loop_runtime":
      r = f()
      assert(r == 42)
    ```
    Output: `oven --format plain check` → `rc=0` (`✓ OK`, `0 error(s), 0 warning(s)`); `oven --format plain test` → `rc=1` (`✗ FAIL   unexpected break outside loop`).
  - **Repro B (`ctrl_return_missing_val_runtime.oven` & `ctrl_missing_ret_bake.oven`):**
    ```oven
    level L3
    fn f(b: Bool) -> Int:
      if b:
        return 1
    ```
    Output: `oven --format plain check` → `rc=0` (`✓ OK`, `0 error(s), 0 warning(s)`); `oven --format plain bake --no-lean` → `rc=0` (`○ NO CLAIMS`); calling `f(false) == 1` in `oven test` → `rc=1` (`cannot compare Unit and Int`).
    Bare `return` in `fn f() -> Int: return`: `check rc=0`; `test` (`f() + 1 == 1`) → `rc=1` (`expected integer/bytes, got Unit`).
  - **Repro C (`ctrl_top_return_bake.oven`):**
    `level L3\nreturn 42\n` → `check rc=0`, `bake --no-lean rc=0`, `roast rc=1`.
  - **Repro D (`level_l3_unbounded_while_and_loop.oven`):**
    `level L3` with `fn inf_loop() -> Int: loop: x = 1; return 0` and `fn inf_while(n: Int) -> Int: while n > 0: n = n + 1; return n` → `check rc=0`, `bake --no-lean rc=0`.
  - **Controls:** `fn f() -> Int: return "not_an_int"` → `check rc=1` (`E_TYPE_MISMATCH`); `level L3` recursive `fn fact(n: Int) -> Int` without `decreases` → `check rc=3` (`E_LEAN_TERMINATION_UNPROVED`).

- **Proposed Fix:** Thread `(in_fn: bool, loop_depth: usize)` through `check_stmts_types` (resetting `loop_depth = 0` inside `Expr::Lambda`), diagnose `Stmt::Return(None)` when `expected_ret` is non-Unit, add a conservative definite-return check for functions with explicit non-Unit return types, and extend the `L3` termination checker to `Stmt::Loop`/`Stmt::While`.

---

### `R5-SYN-04` — Tuple destructuring (`bind_pattern_type`) ignores tuple arity and non-tuple RHS types statically

- **Class:** `TYPE-ERASURE`, `FAIL-OPEN` · **Severity:** **HIGH** · **Status:** Confirmed
- **Locations:**
  - `compiler/crates/proofoven-ir/src/typecheck.rs:10918-10939` (`bind_pattern_type`)
  - `compiler/crates/proofoven-ir/src/typecheck.rs:10742-10755, 10865-10885` (`Stmt::Assign`, `Stmt::For`)

```rust
// compiler/crates/proofoven-ir/src/typecheck.rs:10922-10935
Pattern::Tuple(ps) => {
    if let CanonType::Tuple(ts) = ty {
        for (i, p) in ps.iter().enumerate() {
            let elem_ty = ts.get(i).cloned().unwrap_or(CanonType::Any);
            bind_pattern_type(p, elem_ty, env);
        }
    } else {
        for p in ps {
            bind_pattern_type(p, CanonType::Any, env);
        }
    }
}
```

- **Observed vs. Expected:**
  - When `Pattern::Tuple(ps)` binds against `CanonType::Tuple(ts)`, `bind_pattern_type` never checks `ps.len() == ts.len()`, silently filling excess bindings with `CanonType::Any` and dropping extra RHS elements. When `ty` is a concrete non-tuple (e.g. `CanonType::Int`), the `else` branch silently binds every pattern element to `CanonType::Any` without emitting `E_TYPE_MISMATCH`.
  - Consequently, `(a, b, c) = (1, 2)`, `(a, b) = (1, 2, 3)`, `(a, b) = 42`, and `for (a, b, c) in [(1, 2), (3, 4)]:` all pass `oven check` (`✓ OK`, `rc=0`) across `L0..L3`, then crash at runtime in `oven test`.
  - **Expected:** Emit `E_TYPE_MISMATCH` when `Pattern::Tuple(ps)` destructures a `CanonType::Tuple(ts)` with `ps.len() != ts.len()` or any concrete non-tuple `CanonType` (anything other than `Tuple` or `Any`).

- **Minimal Repros, Commands, Real Outputs & Control:**
  - **Repro A (`ctrl_tuple_arity_too_many_runtime.oven`):**
    ```oven
    level L2
    fn f() -> Int:
      (a, b, c) = (1, 2)
      return a + b + c
    test "tuple_too_many":
      assert(f() == 3)
    ```
    Output: `oven --format plain check` → `rc=0` (`✓ OK`); `oven --format plain test` → `rc=1` (`✗ FAIL   tuple destructuring length mismatch: expected 3, got 2`).
  - **Repro B (`ctrl_tuple_non_tuple_runtime.oven`):**
    `(a, b) = 42` → `check rc=0` (`✓ OK`); `test rc=1` (`✗ FAIL   cannot destructure Int into tuple pattern`).
  - **Repro C (`ctrl_for_tuple_arity_mismatch.oven`):**
    `for (a, b, c) in [(1, 2), (3, 4)]:` → `check rc=0` (`✓ OK`); `test rc=1` (`✗ FAIL   tuple destructuring length mismatch: expected 3, got 2`).
  - **Control (`destructure_tuple_type_propag.oven`):** `(a, b) = ("hello", 42); return a + 1` → `check rc=1` (`E_TYPE_MISMATCH`, confirming tuple element types ARE known to `bind_pattern_type`).

- **Proposed Fix:** Pass `span` and `diags` into `bind_pattern_type`; reject `CanonType::Tuple(ts)` when `ps.len() != ts.len()`, and reject non-`Any` non-`Tuple` types when matching `Pattern::Tuple`.

---

### `R5-SYN-05` — Pipe precedence (`3 |> dbl + 1`, `3 |> dbl(2) + 1`) + unchecked `Fn + Int` & non-callable expression calls

- **Class:** `TYPE-ERASURE`, `FAIL-OPEN` · **Severity:** **MED** · **Status:** Confirmed
- **Locations:**
  - `compiler/crates/proofoven-syntax/src/parser.rs:6951-6959, 7132-7156` (`|>` has `bp (8, 9)` < `+` `bp (20, 21)`, so `parse_pipe_rhs` parses `dbl + 1` or `dbl(2) + 1` as the RHS and wraps it as `Call { callee: rhs, args: [lhs] }`)
  - `compiler/crates/proofoven-ir/src/typecheck.rs:11385-11430` (`check_binary_op` never rejects `CanonType::Fn` operands on `+`/`-`/`*`/`/`)
  - `compiler/crates/proofoven-ir/src/typecheck.rs:12657-12672` (`check_calls_in_expr` emits `E_CALL_NON_CALLABLE` only for syntactic literals via `non_callable_literal_kind`, ignoring typed non-callable expressions like `(1 + 2)(3)` or `(dbl(2) + 1)(3)`)

- **Observed vs. Expected:**
  - Writing `3 |> dbl + 1` parses as `(dbl + 1)(3)` and `3 |> dbl(2) + 1` parses as `(dbl(2) + 1)(3)`. Because `check_binary_op` allows `Fn + Int` and `check_calls_in_expr` only inspects literal callees (never checking `callee_ty` in `check_and_infer_expr`), **all three** of `3 |> dbl + 1`, `3 |> dbl(2) + 1`, and `(1 + 2)(3)` pass `oven check` (`✓ OK`, `rc=0`, 0 errors, 0 warnings) and crash at runtime (`expected integer/bytes, got Fn` / `value of type Int is not callable`).
  - **Expected:** Reject `CanonType::Fn` in arithmetic binary operators (`E_TYPE_MISMATCH`), emit `E_CALL_NON_CALLABLE` whenever `check_and_infer_expr` infers a concrete non-callable callee type (`Int`, `Bool`, `Str`, `Tuple`, `List`, `Map`, `Bits`, etc.), and diagnose or tighten pipe RHS parsing (`parse_pipe_rhs`).

- **Minimal Repros, Commands, Real Outputs & Control:**
  - **Repro A (`pipe_pipe_prec_add_rhs.oven`):**
    ```oven
    level L2
    fn dbl(x: Int) -> Int:
      return x * 2
    test "pipe_prec_add_rhs":
      r = 3 |> dbl + 1
      assert(r == 7)
    ```
    Output: `oven --format plain check` → `rc=0` (`✓ OK`); `oven --format plain test` → `rc=1` (`✗ FAIL   expected integer/bytes, got Fn`).
  - **Repro B (`pipe_call_plus_int_test.oven`):**
    ```oven
    level L2
    fn dbl(x: Int) -> Int:
      return x * 2
    fn bad() -> Int:
      return 3 |> dbl(2) + 1
    test "t":
      assert(bad() == 7)
    ```
    Output: `oven --format plain check` → `rc=0` (`✓ OK`); `oven --format plain test` → `rc=1` (`✗ FAIL   value of type Int is not callable`).
  - **Repro C (`call_non_callable_binop.oven`):**
    `fn bad() -> Int: return (1 + 2)(3)` → `oven --format plain check` → `rc=0` (`✓ OK`).
  - **Control (`pipe_not_callable_int.oven`):** `fn bad() -> Int: return 5 |> 42` → `check rc=1` (`E_CALL_NON_CALLABLE`).

- **Proposed Fix:** In `check_and_infer_expr` (`Expr::Call`), reject concrete non-`Fn`/non-`Any` callee types with `E_CALL_NON_CALLABLE`; in `check_binary_op`, reject `CanonType::Fn` operands with `E_TYPE_MISMATCH`.

---

### `R5-SYN-06` — `match`/`lambda` `{...}` block-vs-literal parser ambiguities & `LambdaBody::Block` return-type erasure

- **Class:** `ROBUSTNESS`, `TYPE-ERASURE` · **Severity:** **MED** · **Status:** Confirmed
- **Locations:**
  - `compiler/crates/proofoven-syntax/src/parser.rs:6726-6735` (`parse_match_stmt` unconditionally calls `parse_braced_stmt_block()` whenever `=>` is followed by `{`, breaking Map/Set literals)
  - `compiler/crates/proofoven-syntax/src/parser.rs:7718-7773` (`looks_like_lambda_block` treats any depth-0 `:` without `;`/`=` as a Map literal, rejecting braced lambdas containing `if:`/`for:`/`while:`/`match:`, while misclassifying single-element Set `(n) => { n }` as a block)
  - `compiler/crates/proofoven-ir/src/typecheck.rs:11334-11337` (`LambdaBody::Block` always returns `CanonType::Any`)

```rust
// compiler/crates/proofoven-ir/src/typecheck.rs:11331-11338
let ret_ty = match body {
    LambdaBody::Expr(e) => {
        check_and_infer_expr(&e.node, e.span, &inner, aliases, sigs, diags)
    }
    LambdaBody::Block(stmts) => {
        check_stmts_types(stmts, &mut inner, aliases, sigs, None, None, diags);
        CanonType::Any // erases all `return` types inside block lambdas!
    }
};
```

- **Observed vs. Expected:**
  1. **Match arms cannot return Map or Set literals:** `match x: 0 => {0: 1, 2: 3}` and `match x: 0 => {1, 2, 3}` fail to parse with `[E_SYN_UNEXPECTED_TOKEN] expected newline or ';' after statement, found ':' / ','`.
  2. **Braced lambdas with colon-indented control flow fail to parse:** `g = (n) => { if n > 0: return 1 else: return 0 }` and `g = (n) => { for i in 0..n: print(i) }` fail with `[E_SYN_UNEXPECTED_TOKEN] expected 'then', found ':'` because `looks_like_lambda_block` sees `:` at depth 0 and returns `false`.
  3. **Single-element Set lambda silently misparsed as block + `LambdaBody::Block` return-type erasure:** `g = (n) => { n }` inside `fn f(x: Int) -> Set(Int)` parses as a block returning `Int` (failing at runtime with `'in' unsupported for RHS Int`), and `g = (n: Int) => { return "hello" }; return g(5)` inside `fn bad() -> Int` passes `oven check` (`✓ OK`, `rc=0`) because `LambdaBody::Block` forces `ret_ty = CanonType::Any`, crashing at runtime with `expected integer/bytes, got Str`.
  - **Expected:** Disambiguate `{...}` in both `parse_match_stmt` and `looks_like_lambda_block` by checking for statement keywords (`if`, `for`, `while`, `loop`, `match`, `return`, `verify`, `assert`, `let`, `break`, `continue`) at the start of the block rather than bare `:`, and infer the return type of `LambdaBody::Block` from its `Stmt::Return` / tail expression.

- **Minimal Repros, Commands, Real Outputs & Control:**
  - **Repro A (`lit_match_map_and_set.oven`):**
    ```oven
    level L2
    fn f(x: Int) -> Map(Int, Int):
      match x:
        0 => {0: 1, 2: 3}
        _ => {4: 5}
    ```
    Output (`oven --format plain check`): `rc=1`, `[E_SYN_UNEXPECTED_TOKEN] expected newline or ';' after statement, found ':'`.
  - **Repro B (`lit_lambda_braced_if_else.oven`):**
    ```oven
    level L2
    fn f(x: Int) -> Int:
      g = (n) => {
        if n > 0:
          return 1
        else:
          return 0
      }
      return g(x)
    ```
    Output (`oven --format plain check`): `rc=1`, `[E_SYN_UNEXPECTED_TOKEN] expected 'then', found ':'`.
  - **Repro C (`lambda_block_ret_test.oven`):**
    ```oven
    level L2
    fn bad() -> Int:
      g = (n: Int) => {
        return "hello"
      }
      return g(5)
    test "t":
      assert(bad() + 1 == 2)
    ```
    Output: `oven --format plain check` → `rc=0` (`✓ OK`); `oven --format plain test` → `rc=1` (`✗ FAIL   expected integer/bytes, got Str`).
  - **Control (`lambda_ret_type_unchecked.oven`):** Expression-body lambda `g = (n: Int) => n + 1; return g(5)` in `fn bad() -> Set(Int)` → `check rc=1` (`[E_TYPE_MISMATCH] expects Set<Int>, got Int`).

- **Proposed Fix:** Share a keyword-aware `looks_like_braced_block()` helper between `parse_match_stmt` and `parse_lambda_body` (recognizing leading statement keywords `if`/`for`/`while`/`loop`/`match`/`return`/`assert`/`verify`/`print`/`log`/`abort`/`break`/`continue`), and join returned/tail expression types in `typecheck.rs:11334` for `LambdaBody::Block`.

---

## 3. Randomized Combinator Fuzzing Summary & Convergence Verdict

### Campaign Coverage (`464` Total Front-End Test Cases)
- **Wave 1 (`266` cases):**
  - Nested modules + `scheme`/`type`/`const`/`enum`/`struct` shadowing & duplicate declarations (`15` cases)
  - Pipe `|>` chained with lambdas, method calls, named args, tuples, precedence vs `+`/`*`/`xor`/`==`/`and`/`not`/`<-$` (`13` cases)
  - `<-$` inline sampling & statement sampling inside expressions, default args, list comprehensions, `if` expressions, `match` arms, `for`/`while` loops (`12` cases)
  - String/hex/bytes/bits/unicode/escape literals (`\0`, `\x`, `\u{...}`, surrogates, OOB scalars, triple quotes, raw strings, empty/multiline `hex""`, `0:0`, `256:8`, `0b`/`0o`/`0x`, `1e400`, NUL byte, UTF-8 BOM, Greek/emoji idents) (`39` cases)
  - `break`/`continue`/`return` outside loops/functions, missing returns, `match` guards, stray tokens inside `match`, tuple/list/struct destructuring (`24` cases)
  - `L0`/`L1`/`L2`/`L3` level matrix across 9 checks (`36` cases)
  - Randomized pairwise cross-feature generator (`80` valid-grammar cases — `77/80` passed `check`; the only `3` failures exposed `R5-SYN-06` Map/Set literals in `match` arms)
  - Malformed/stray-delimiter recovery stress across 39 constructs (`39` cases)
  - Exact line/column span accuracy checks (`7` cases)
- **Wave 2 (`42` targeted follow-ups):** Deep cross-module shadowing, control-flow runtime crashes, pipe/lambda freshness, literal & block-comment spans, `L0..L3` cross-command checks (`check` / `test` / `roast` / `bake`).
- **Wave 3 (`145` cases: `25` targeted + `120` randomized cross-feature stress cases):** Modules + shadowing + pipes + lambdas + `<-$` + `match` + loops + tuples + `hex""` across `L0..L3`. **Result: `120/120` passed `oven check`.**
- **Final Verification (`11` cases):** Live `check` / `attack` / `bake` / `test` / `roast` controls & repros for `R5-SYN-01`..`06`.

### Robustness & Span Results
- **Timeouts (`timeout 3s`):** **`0 / 464`** (zero parser/lexer/typechecker hangs across all malformed & randomized inputs).
- **Panics (`rc=101`):** **`0 / 464`** (zero panics across all inputs).
- **Span Accuracy:** **`7 / 7`** standard LF/CRLF/multiline-block-comment/multiline-hex/unicode/multiline-expr/tabs span tests reported exact line numbers. *(Minor note: classic-Mac CR-only `\r` files misaligned diagnostic snippet line display to line 1 because snippet rendering splits on `\n`, though lexer tracked lines.)*
- **Lexer Literals & Duplicate Decl Hygiene:** All 39 literal edge cases (`\0`, `\x`, `\u{...}`, surrogates, OOB scalars, `hex""`, odd/bad hex, bit-width overflow `256:8`, `0:0`, `1e400`, trailing `_`) and all same-scope duplicate declarations (`module`, `const`, `struct`, `enum`, `fn`, `type`) behaved cleanly and rejected invalid inputs.

### Explicit Convergence Verdict: **`CONVERGED`**
Across 5 rounds of adversarial exploration culminating in 464 cross-feature combinator & fuzzing cases (`0` timeouts, `0` panics, `120/120` Wave-3 random pass rate), the core language front-end (`proofoven-syntax`, `proofoven-ir`) fault surface has **converged**:
- Lexer, parser recovery/termination, span accuracy, duplicate-declaration checks, and literal validation are solid with no remaining crash/hang/span-corruption classes.
- The `6` newly isolated findings (`1 CRITICAL`, `3 HIGH`, `2 MED`) represent the residual cross-feature tail (lambda-parameter opacity in `flow.rs`/`freshness.rs`, flat module tables in `type_canon.rs`/`typecheck.rs`, missing control-flow/tuple-arity checks, and `{...}`/`|>` edge cases). No further Round-6 front-end exploration pass is needed before Phase B remediation.
