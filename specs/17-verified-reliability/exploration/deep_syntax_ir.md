# Deep-Dive Exploration #1: Syntax, Parser, Typechecker & IR Lowering (`proofoven-syntax`, `proofoven-ir`)

- **Program / Phase:** Spec 17 Phase A (Deep-Dive Exploration — Read-Only)
- **Audited Binary:** `compiler/target/release/oven` (`oven 0.5.1`, invoked with `--format plain`)
- **Scope:** `compiler/crates/proofoven-syntax/` and `compiler/crates/proofoven-ir/`
- **Deduplication Baseline:** Checked against `specs/17-verified-reliability/reports/gate-G-A.md` §4 and `specs/17-verified-reliability/exploration/gaps.md` (`S17-A-01`..`S17-A-12`, Spec 14/15/16 open items). Every finding below (`DEEP-SYN-01`..`DEEP-SYN-15`) is **new** and **reproduced empirically** against `compiler/target/release/oven --format plain`.

---

## 1. Summary Table of New Findings

| ID | Class (§6 Rubric) | Severity | One-Line Summary | Status |
|---|---|---|---|---|
| `DEEP-SYN-01` | `SOUND-FP`, `FAIL-OPEN`, `NAME-BASED` | **CRITICAL** | Broken-primitive scanner (`primitives.rs`) bypassed by decoy `scheme MD5:`, local alias `let ns = std.legacy; ns["MD5"]`, or inline comment `// #![allow(legacy_primitive)]`, flipping `oven bake` from `🔥 BURNT (rc=5)` to `◌ PROOFED (rc=0)` | Confirmed |
| `DEEP-SYN-02` | `TYPE-ERASURE`, `FAIL-OPEN` | **CRITICAL** | Static typechecker erases moduli (`Z(17)↔Z(23)`), fields (`F(7)↔F(13)`), groups (`G1.Elem↔G2.Elem↔Str`), secrecy (`Secret(T)→Public(T)`), and bit widths (`Bits(128) xor Bits(256)`, `Bits(128) xor Bool`, `Byte[16]→Bits(256)`, `Bits(128)→Bytes→Bits(256)`) | Confirmed |
| `DEEP-SYN-03` | `FAIL-OPEN`, `INCOMPLETE-SILENT` | **CRITICAL** | Static typechecker discards all call-site argument types (`let _ = check_and_infer_expr(...)`) and only checks arity; passing `Int`, `Bits(256)`, or `Str` to `fn(Bits(128))` and type-changing `let mut x: Int = 1; x = "hello"` pass `oven check` with 0 errors | Confirmed |
| `DEEP-SYN-04` | `SOUND-FP`, `FAIL-OPEN` | **CRITICAL** | Two-time pad / nonce-freshness checker (`freshness.rs`) bypassed via variable reassignment (`m = m2`), `Map` indirection (`{ 0: pad }`), or `List` indirection (`[pad]`), flipping `oven check` (`🔥 BURNT`) and `oven attack` (`BRK-25` verified) to `✓ OK` / `NO ATTACK FOUND` (`rc=0`) | Confirmed |
| `DEEP-SYN-05` | `INCOMPLETE-SILENT`, `FAIL-OPEN` | **CRITICAL** | Parser silently drops parameter attributes (`x: Bits(128) [secret]` disables `@constant_time`), silently overwrites earlier duplicate `claim:`/`threat:`/`bound:` theorem headers, and discards `! { EffectRow }` / `game -> Ret` / `synthesize(...)` args | Confirmed |
| `DEEP-SYN-06` | `FAIL-OPEN`, `NAME-BASED` | **HIGH** | `@constant_time` static analysis (`typecheck.rs`) bypassed by swapped named arguments (`helper(b = 0, a = sk)`), local lambdas, cross-module unqualified `fn_map` shadowing, `verify(sk == 0)`, `a[sk : 4]` (`__bit_slice`), and short-circuit `and`/`or` | Confirmed |
| `DEEP-SYN-07` | `FAIL-OPEN`, `NAME-BASED` | **HIGH** | Quantum no-cloning linear `QReg`/`Qubit` checker (`typecheck.rs`) bypassed by 6 mechanisms: `Map` literals, `ListComp`, non-hardcoded helper calls, type aliases (`type MyQ = QReg`), struct fields (`struct QBox`), and user producer functions | Confirmed |
| `DEEP-SYN-08` | `FAIL-OPEN` | **HIGH** | Level `L3` `decreases` termination checker (`typecheck.rs`) bypassed by mutual recursion, indirect function-value calls, module-qualified self-calls (`M.f(n)`), and non-well-founded negative `Int` recursion without base case | Confirmed |
| `DEEP-SYN-09` | `NAME-BASED`, `FAIL-OPEN` | **HIGH** | Cross-party isolation (`E_TYPE_CROSS_PARTY_READ`) treats every capitalized callee outside an 18-name deny-list (`HKDF`, `AES_GCM`, `ChaCha20`, `ECDH`, `KDF`, …) as a transparent message constructor, granting the receiver direct read access to sender's private secrets | Confirmed |
| `DEEP-SYN-10` | `NAME-BASED`, `FAIL-OPEN` | **HIGH** | Adequacy Gate 4 simulator isolation only checks literal `honest.<8 names>` (bypassed by `let h = honest; h.sk`, `honest.private_key`, `{ 0: honest.sk }`); Gate 7 skips `t-of-n`/`Mobile(0)` checks on `theorem`/`lemma`; zero-leakage functionalities skip `leak(...)` checks | Confirmed |
| `DEEP-SYN-11` | `ROBUSTNESS`, `INCOMPLETE-SILENT` | **HIGH** | Lexer `check_bit_width_suffix` rejects valid no-space slices (`x[16:4]`, `x[8:0]`) and map literals (`{ 256:8, 1:0 }`); parser rewrites `m[0x3:4]` AND `m[(0x3:4)]` into `__bit_slice`, making bitvector-literal map/list indexing crash at runtime after passing `oven check` | Confirmed |
| `DEEP-SYN-12` | `INCOMPLETE-SILENT`, `DRIFT` | **HIGH** | Scheme contract gaps: multi-kind `is SymEnc + MAC` falsely fails with `E_SCHEME_KIND_MISMATCH` and skips 2nd-kind checks; `is AEAD` never checks `aad`/`nonce`/auth; `decrypt = bogus` (`SchemeAlias`) bypasses all arity/type checks; duplicate `assumption` and scheme method params uncaught | Confirmed |
| `DEEP-SYN-13` | `TYPE-ERASURE`, `ROBUSTNESS` | **MED** | Degenerate/invalid cryptographic type parameters (`Bits(0)`, `Bits(-8)` silently erased to wildcard `Bits(None)`, `Bits(1000000000)`, `Z(0)`, `Z(1)`, composite `F(4)`) accepted by `oven check` with 0 errors | Confirmed |
| `DEEP-SYN-14` | `ROBUSTNESS` | **MED** | Lexer `handle_indentation` swallows leading spaces before `/* ... */` and leaves `at_line_start = true`, mismeasuring indentation on lines starting with a block comment and failing to parse valid indented blocks | Confirmed |
| `DEEP-SYN-15` | `TYPE-ERASURE` | **MED** | `E_SYN_AMBIGUOUS_XOR` (`^` instead of `xor` on bitvectors) bypassed by type aliases (`type B128 = Bits(128)`) because `check_ambiguous_xor_decl` inspects raw `TypeExpr` without expanding `TypeAliasTable` | Confirmed |

---

## 2. Detailed Findings (§6 Rubric Format)

### `DEEP-SYN-01` — Broken-primitive scanner (`primitives.rs`) bypassed by decoy scheme shadowing, local namespace aliasing, and comment/string substring `#![allow(legacy_primitive)]`

- **Class:** `SOUND-FP`, `FAIL-OPEN`, `NAME-BASED` · **Severity:** `CRITICAL`
- **Location:**
  - `compiler/crates/proofoven-ir/src/primitives.rs:3474-3507` (`file_allows_legacy_primitive`)
  - `compiler/crates/proofoven-ir/src/primitives.rs:3549-3563` (`collect_user_scheme_names`)
  - `compiler/crates/proofoven-ir/src/primitives.rs:4077-4165` (`ScanCtx::scan_expr`)
  ```rust
  // primitives.rs:3482-3485
  if trimmed.contains("#![allow(legacy_primitive")
      || trimmed.contains("#![allow(broken_primitive")
  {
      return true;
  }
  // primitives.rs:4095-4099
  if !self.shadowed_schemes.contains(field)
      && !self.shadowed_schemes.contains(&target_name)
  {
      if let Some(info) = lookup_weak_or_broken_primitive(&target_name) {
  ```
- **Observed vs. Expected:**
  Per Spec 17 §2 principles 1 & 3 (soundness first; resolution/types/dataflow, never names), every reachable invocation of a broken primitive (`MD5`, `SHA1`, `DES`, `RC4`, `ECB`, etc.) must be detected regardless of unrelated declarations, local namespace aliasing, or comments/strings. Instead:
  1. **Decoy `scheme` shadowing:** Declaring an unused `scheme MD5:` anywhere in the file (even inside an unrelated `module Decoy:`) inserts `"MD5"` into `shadowed_schemes` and suppresses detection of **fully qualified** `std.legacy.MD5.hash(...)` across the entire file — flipping `oven bake --no-lean` from `🔥 BURNT (LEG-MD5, rc=5)` to **`◌ PROOFED (rc=0)`**!
  2. **Local namespace alias:** Binding `let ns = std.legacy` and calling `ns["MD5"].hash(...)` defeats `expr_dotted_segments` (which only checks `std.*`), flipping `oven bake --no-lean` from `🔥 BURNT (rc=5)` to **`◌ PROOFED (rc=0)`** with 0 errors and 0 warnings!
  3. **Raw-source substring allow:** Placing `// #![allow(legacy_primitive)]` in a trailing comment (or string literal) anywhere in the file makes `file_allows_legacy_primitive` return `true`, silencing `W_BROKEN_PRIMITIVE` in `oven check`.
- **Minimal Repros, Exact Commands & Verbatim Real Outputs:**
  - **Control (`test_bake_md5_ctrl.oven`):**
    ```oven
    protocol P_MD5:
        parties: A, B
        threat: malicious (1-of-2, PPT)
        round 1:
            party A:
                let h = std.legacy.MD5.hash(hex"00")
                output(h)
    ```
    Command: `compiler/target/release/oven --format plain bake --no-lean /tmp/po-deep-syntax/test_bake_md5_ctrl.oven`
    Output (`rc=5`):
    ```
    == ProofOven Bake — Burnt Forensics [🔥 BURNT [267ms]] ==
    Verdict  🔥 BURNT  (0 verified witness(es) · 1 heuristic · 267.3ms)
    Defect #1 · [LEG-MD5] BrokenPrimitive · target `P_MD5` · ⚠ HEURISTIC (static)
      Code: E_BROKEN_PRIMITIVE · Advantage: 1.0000
    ```
  - **Repro A — Decoy scheme shadowing (`test_bake_md5_shadow.oven`):**
    ```oven
    module Decoy:
        scheme MD5:
            fn noop() -> Int:
                return 0

    protocol P_MD5:
        parties: A, B
        threat: malicious (1-of-2, PPT)
        round 1:
            party A:
                let h = std.legacy.MD5.hash(hex"00")
                output(h)
    ```
    Command: `compiler/target/release/oven --format plain bake --no-lean /tmp/po-deep-syntax/test_bake_md5_shadow.oven`
    Output (`rc=0`):
    ```
    == ProofOven Bake [◌ PROOFED [134ms]] ==
      • Stage 1 (Pre-Heat): Syntax, Typecheck & Model Adequacy Gate (1–5) passed
      • Stage 2 (L1 Falsifier): 0 verified attack witnesses found
      • Stage 3 (Game-Hop Prover): 0 theorem(s)/lemma(s) → ◌ PROOFED
    ```
  - **Repro B — Local namespace alias (`test_bake_md5_ns.oven`):**
    ```oven
    protocol P_MD5:
        parties: A, B
        threat: malicious (1-of-2, PPT)
        round 1:
            party A:
                let ns = std.legacy
                let h = ns["MD5"].hash(hex"00")
                output(h)
    ```
    Command: `compiler/target/release/oven --format plain bake --no-lean /tmp/po-deep-syntax/test_bake_md5_ns.oven`
    Output (`rc=0`):
    ```
    == ProofOven Bake [◌ PROOFED [128ms]] ==
      • Stage 1 (Pre-Heat): Syntax, Typecheck & Model Adequacy Gate (1–5) passed
      • Stage 2 (L1 Falsifier): 0 verified attack witnesses found
      • Stage 3 (Game-Hop Prover): 0 theorem(s)/lemma(s) → ◌ PROOFED
    ```
  - **Repro C — Trailing comment `#![allow(legacy_primitive)]` (`test_prim_check_comment.oven` vs `test_prim_check_ctrl.oven`):**
    ```oven
    fn bad_hash(m: Bytes) -> Bytes:
        let note = "ok" // #![allow(legacy_primitive)]
        return MD5(m)
    ```
    Control without comment emits `[W_BROKEN_PRIMITIVE] (warning · ✓ BAKED) broken/toy primitive MD5`; with trailing comment `// #![allow(legacy_primitive)]`, `W_BROKEN_PRIMITIVE` disappears completely (`0 warning(s)`).
- **Family Search:**
  - `compiler/crates/proofoven-ir/src/typecheck.rs:2732-2762` (`file_allows_abadi_needham`) has the exact same raw-source `trimmed.contains("#![allow(abadi_needham")` bug — confirmed live: adding `// #![allow(abadi_needham)]` to `p_an_comment_bypass.oven` dropped warning count from `2 warning(s)` to `1 warning(s)`.
  - `primitives.rs:3730, 3805, 3845, 3875`: `scan_top_decls` also omits `TopDecl::SBox.where_binds`, `TopDecl::Reduction.methods`, `TopDecl::Scenario.attacks[].handlers`, and `TopDecl::Refine` `(read-only)`.
- **Proposed General Fix:**
  1. Never exempt explicitly `std.*`-qualified paths based on unqualified `shadowed_schemes`; resolve scheme names lexically by scope.
  2. Track namespace/module values through local bindings (or forbid dynamic indexing of `std.*` namespaces at typecheck time).
  3. Parse file-level `@allow(...)` strictly via the lexer/AST (never raw `.contains(...)` on source lines) across `primitives.rs`, `typecheck.rs`, `freshness.rs`, and `schemes.rs`.

---

### `DEEP-SYN-02` — Type erasure in `type_canon.rs` and `check_binary_op` silently allows mixing distinct moduli, finite fields, groups, secrecy labels, and bitvector widths

- **Class:** `TYPE-ERASURE`, `FAIL-OPEN` · **Severity:** `CRITICAL`
- **Location:**
  - `compiler/crates/proofoven-ir/src/type_canon.rs:366-373` (`canonicalize_type_inner`)
  - `compiler/crates/proofoven-ir/src/type_canon.rs:487-550` (`types_compatible`)
  - `compiler/crates/proofoven-ir/src/typecheck.rs:11580-11637` (`check_binary_op`, `combine_numeric_types`)
  ```rust
  // type_canon.rs:366-373
  "Any" | "Unknown" | "Elem" | "Msg" => CanonType::Any,
  "Secret" | "Public" => {
      if let Some(inner) = first_type_arg(args) {
          canonicalize_type_inner(inner, aliases, visiting)
      } else {
          CanonType::Any
      }
  }
  // type_canon.rs:487-503
  (
      CanonType::Int | CanonType::Nat | CanonType::Float | CanonType::Byte
      | CanonType::ZMod(_) | CanonType::Field(_),
      CanonType::Int | CanonType::Nat | CanonType::Float | CanonType::Byte
      | CanonType::ZMod(_) | CanonType::Field(_),
  ) => true,
  // typecheck.rs:11629-11632
  (CanonType::ZMod(m), _) | (_, CanonType::ZMod(m)) => CanonType::ZMod(m.clone()),
  (CanonType::Field(m), _) | (_, CanonType::Field(m)) => CanonType::Field(m.clone()),
  (CanonType::Bits(w), _) | (_, CanonType::Bits(w)) => CanonType::Bits(*w),
  ```
- **Observed vs. Expected:**
  Per Spec 17 §2 principle 5 ("Types survive end to end: widths, moduli, groups, domains and key spaces"), mixing incompatible moduli, fields, groups, bit widths, or returning `Secret(T)` as `Public(T)` must fail static typechecking (`E_TYPE_MISMATCH`). Instead:
  - `Z(17)` and `Z(23)` are declared compatible and `Z(17) + Z(23)` silently types as `Z(17)`.
  - `F(7)` and `F(13)` are declared compatible and `F(7) * F(13)` silently types as `F(7)`.
  - `Float` is silently accepted where `Z(17)` is expected.
  - `G1.Elem` and `G2.Elem` both have trailing segment `"Elem"` → `CanonType::Any`, so `G1.Elem` → `G2.Elem` and even `Str` → `G1.Elem` pass cleanly!
  - `Secret(Bits(128))` → `Public(Bits(128))` erases both wrappers and passes without `declassify`.
  - `Bits(128)` → `Bytes` → `Bits(256)` and `Byte[16]` → `Bits(256)` silently bypass width checking.
  - `Bits(128) xor Bits(256)`, `Bits(128) xor Bool`, `Bits(128) xor Float`, and `Bits(16) + Bits(32)` all pass `oven check` with 0 errors because `check_binary_op` blindly returns `lhs.clone()` without checking operand widths or `Bool`/`Float` compatibility.
- **Minimal Repros, Exact Commands & Verbatim Real Outputs:**
  - **Repro 1 (`test_type_erasure.oven`):**
    ```oven
    algebra G1 : PrimeOrderGroup
    algebra G2 : PrimeOrderGroup

    fn bad_mod(x: Z(17)) -> Z(23):
        return x
    fn bad_field(x: F(7)) -> F(13):
        return x
    fn bad_float_to_mod(x: Float) -> Z(17):
        return x
    fn bad_group(x: G1.Elem) -> G2.Elem:
        return x
    fn bad_group_str(x: Str) -> G1.Elem:
        return x
    fn bad_secret_to_public(s: Secret(Bits(128))) -> Public(Bits(128)):
        return s
    fn bad_width_via_bytes(x: Bits(128)) -> Bits(256):
        let b: Bytes = x
        return b
    fn bad_byte_array_width(x: Byte[16]) -> Bits(256):
        return x
    ```
    Command: `compiler/target/release/oven --format plain check /tmp/po-deep-syntax/test_type_erasure.oven`
    Output (`rc=0`):
    ```
    == ProofOven Check [✓ OK] ==
    Digest  8eeb27cec9f2b53f  ·  0 error(s), 0 warning(s)
    ```
  - **Repro 2 (`p_xor_bool.oven` & `test_binop_mismatch.oven`):**
    ```oven
    fn xor_mismatch(a: Bits(128), b: Bits(256)) -> Bits(128):
        return a xor b
    fn add_mod_mismatch(a: Z(17), b: Z(23)) -> Z(17):
        return a + b
    fn mul_field_mismatch(a: F(7), b: F(13)) -> F(7):
        return a * b
    fn add_bits_mismatch(a: Bits(16), b: Bits(32)) -> Bits(16):
        return a + b
    fn f(a: Bits(128), b: Bool, c: Float) -> Bits(128):
        let x = a xor b
        return x xor c
    ```
    Command: `compiler/target/release/oven --format plain check /tmp/po-deep-syntax/p_xor_bool.oven`
    Output (`rc=0`): `== ProofOven Check [✓ OK] == · 0 error(s), 0 warning(s)`.
    In `test_binop_mismatch.oven`, ONLY `a == b` errored (`E_TYPE_MISMATCH`); `xor_mismatch`, `add_mod_mismatch`, `mul_field_mismatch`, and `add_bits_mismatch` all produced **0 errors**.
  - **Control (`test_bits_mismatch_ctrl.oven`):**
    `fn bad_direct(x: Bits(128)) -> Bits(256): return x` → `rc=1`, `[E_TYPE_MISMATCH] return statement in fn 'bad_direct' expects Bits(256), got Bits(128)`.
- **Family Search:**
  `schemes.rs:1435` (`contract_types_compatible`) had to patch `(ZMod(m1), ZMod(m2)) => m1 == m2` and `(Field(f1), Field(f2)) => f1 == f2` locally because `type_canon::types_compatible` erased moduli; `Point(Some("G1"))` vs `Named("G2")` also returns `true` (`type_canon.rs:593-595`).
- **Proposed General Fix:**
  1. In `type_canon.rs`: preserve full qualified path for `<Algebra>.Elem` / `<Algebra>.Scalar` (`CanonType::GroupElem(String)`), preserve `Secret`/`Public` wrappers as first-class qualifiers, enforce `m1 == m2` for `ZMod`/`Field`, reject `Float` ↔ `ZMod`/`Field`/`Int`, and enforce exact byte-length matching (`Byte[N]` ↔ `Bits(8*N)` only; require explicit conversion between `Bytes` and fixed `Bits(n)`).
  2. In `check_binary_op` and `combine_numeric_types`: require exact width equality on `Bits(w1)` op `Bits(w2)`, exact modulus/field equality on `ZMod`/`Field`, and reject `Bool`/`Float` in bitwise ops.

---

### `DEEP-SYN-03` — Static typechecker discards all call-site argument types and allows silent type-changing reassignment on `let mut`

- **Class:** `FAIL-OPEN`, `INCOMPLETE-SILENT` · **Severity:** `CRITICAL`
- **Location:**
  - `compiler/crates/proofoven-ir/src/typecheck.rs:11131-11157` (`check_and_infer_expr` for `Expr::Call`)
  - `compiler/crates/proofoven-ir/src/typecheck.rs:11639-11728` (`check_call_arity`)
  - `compiler/crates/proofoven-ir/src/typecheck.rs:10731-10751` (`check_stmt_types` for `Stmt::Assign`)
  ```rust
  // typecheck.rs:11131-11150
  for a in args {
      let _ = check_and_infer_expr(&a.value.node, a.value.span, env, aliases, sigs, diags);
  }
  ...
  if let Some(sig) = sigs.get(fname) {
      check_call_arity(fname, sig, args, span, diags);
      return sig.ret.clone();
  }
  ```
- **Observed vs. Expected:**
  At every function call site, the typechecker computes each argument's type, immediately discards it (`let _ = ...`), and calls `check_call_arity`, which checks ONLY argument count and named-argument existence — **never argument types**. Furthermore, `Stmt::Assign` without an explicit type annotation (`x = "hello"`) silently overwrites `env[x]` without checking compatibility against `x`'s declared type (`let mut x: Int = 1`).
- **Minimal Repros, Exact Commands & Verbatim Real Outputs:**
  - **Repro 1 (`p_call_arg_mismatch.oven`):**
    ```oven
    fn takes_bits(x: Bits(128)) -> Bits(128):
        return x

    fn caller(n: Int, b256: Bits(256), s: Str) -> Bits(128):
        let a = takes_bits(n)
        let b = takes_bits(b256)
        let c = takes_bits(s)
        return a
    ```
    Command: `compiler/target/release/oven --format plain check /tmp/po-deep-syntax/p_call_arg_mismatch.oven`
    Output (`rc=0`):
    ```
    == ProofOven Check [✓ OK] ==
    Digest  6f0cf420cd77875e  ·  0 error(s), 0 warning(s)
    ```
  - **Repro 2 (`p_mut_reassign_silent.oven`):**
    ```oven
    fn f() -> Int:
        let mut x: Int = 1
        x = "hello"
        return 0
    ```
    Command: `compiler/target/release/oven --format plain check /tmp/po-deep-syntax/p_mut_reassign_silent.oven`
    Output (`rc=0`):
    ```
    == ProofOven Check [✓ OK] ==
    Digest  8e820f7facdf28ac  ·  0 error(s), 0 warning(s)
    ```
  - **Control (`p_call_arity_ctrl.oven`):**
    `takes_bits(1, 2)` → `rc=1`, `[E_TYPE_ARITY_MISMATCH] call to takes_bits supplies 2 positional argument(s), but takes_bits accepts at most 1`.
- **Family Search:**
  Also affects inverse calls (`typecheck.rs:11137`), local function values (`CanonType::Fn(_, ret)` at `typecheck.rs:11152` skips BOTH arity and argument types), and method calls `Scheme.method(...)`.
- **Proposed General Fix:**
  Bind each positional and named argument to its `FnSig` parameter and call `check_value_against_expected` on every argument type (including `CanonType::Fn` values and qualified `Scheme.method` calls). In `Stmt::Assign`, preserve declared variable types in `env` and check reassignments against the existing binding's declared type.

---

### `DEEP-SYN-04` — Two-time pad / affine nonce-freshness checker (`freshness.rs`) bypassed by variable reassignment, `Map`, or `List` indirection

- **Class:** `SOUND-FP`, `FAIL-OPEN` · **Severity:** `CRITICAL`
- **Location:**
  - `compiler/crates/proofoven-ir/src/freshness.rs:975-983` (`consume_otp_mask_binding`)
  - `compiler/crates/proofoven-ir/src/freshness.rs:790-919` (`binding_of_expr`)
  ```rust
  // freshness.rs:975-983
  } else if let Some((_, prev_pt, prev_range)) = info
      .otp_plaintexts
      .iter()
      .find(|(_, pt, r)| r.overlaps(&binding.range) && pt != &other_repr)
  ```
- **Observed vs. Expected:**
  `freshness.rs` backs both `E_TYPE_NONCE_REUSE` (`OvenVerdict::Burnt` in `oven check`) and `scan_key_reuse` (`BRK-25` verified two-time-pad attack in `oven attack`). Reusing one sampled pad `pad <-$ Bits(128)` to encrypt two distinct plaintexts `m1` and `m2` leaks `c1 xor c2 = m1 xor m2` with advantage `1.0`. However:
  1. Because `consume_otp_mask_binding` compares plaintexts using syntactic `format_expr` equality (`pt != &other_repr`), reassigning a single local variable `let mut m = m1; c1 = m xor pad; m = m2; c2 = m xor pad` compares `"m" != "m"` (`false`) and completely suppresses `E_TYPE_NONCE_REUSE` and `BRK-25`!
  2. Storing `pad` inside a `Map` (`let box = { 0: pad }; m1 xor box[0]; m2 xor box[0]`) or `List` (`let xs = [pad]; m1 xor xs[0]; m2 xor xs[0]`) drops sample tracking because `binding_of_expr` does not track container elements.
- **Minimal Repros, Exact Commands & Verbatim Real Outputs:**
  - **Control (`test_otp_ctrl.oven`):**
    ```oven
    fn otp_reuse_ctrl(m1: Bits(128), m2: Bits(128)) -> (Bits(128), Bits(128)):
        pad <-$ Bits(128)
        let c1 = m1 xor pad
        let c2 = m2 xor pad
        return (c1, c2)
    ```
    - `oven --format plain check` (`rc=5`): `[E_TYPE_NONCE_REUSE] (error · 🔥 BURNT) one-time key/nonce reused on 'pad'`
    - `oven --format plain attack` (`rc=5`): `Defect #1 · [BRK-25] Distinguisher · target otp_reuse_ctrl · ✓ VERIFIED (re-executed) ... c1 xor c2 == m1 xor m2 held 4/4 trials -> VERIFIED`
  - **Repro (`test_otp_bypass.oven`):**
    ```oven
    fn otp_reuse_reassign(m1: Bits(128), m2: Bits(128)) -> (Bits(128), Bits(128)):
        pad <-$ Bits(128)
        let mut m = m1
        let c1 = m xor pad
        m = m2
        let c2 = m xor pad
        return (c1, c2)

    fn otp_reuse_map(m1: Bits(128), m2: Bits(128)) -> (Bits(128), Bits(128)):
        pad <-$ Bits(128)
        let box = { 0: pad }
        let c1 = m1 xor box[0]
        let c2 = m2 xor box[0]
        return (c1, c2)

    fn otp_reuse_list(m1: Bits(128), m2: Bits(128)) -> (Bits(128), Bits(128)):
        pad <-$ Bits(128)
        let xs = [pad]
        let c1 = m1 xor xs[0]
        let c2 = m2 xor xs[0]
        return (c1, c2)
    ```
    - Command 1: `compiler/target/release/oven --format plain check /tmp/po-deep-syntax/test_otp_bypass.oven`
      Output (`rc=0`): `== ProofOven Check [✓ OK] == · 0 error(s), 0 warning(s)`
    - Command 2: `compiler/target/release/oven --format plain attack /tmp/po-deep-syntax/test_otp_bypass.oven`
      Output (`rc=0`): `== ProofOven Attack [NO WITNESS [243ms]] == · Result NO ATTACK FOUND WITHIN MODEL`
- **Family Search:**
  `freshness.rs:479` also skips all top-level `TopDecl::Stmt`, and `freshness.rs:1590-1650` (`select_nonce_arg_expr`) relies on substring matching (`r.contains("aes_ctr")`, `r.contains("elgamal")`, `r.contains("broadcast")`) when a callee has no flow summary.
- **Proposed General Fix:**
  Assign SSA version IDs (or mutation epochs) to every local variable assignment so `m@1` and `m@2` are never conflated, track `SampleId` taint conservatively through `List`/`Map`/`Tuple`/struct containers, and make `BRK-25` run dynamic differential probes on any function returning multi-component ciphertexts rather than relying exclusively on static `scan_key_reuse`.

---

### `DEEP-SYN-05` — Parser silently discards parameter attributes (`[secret]`), effect rows (`! { ... }`), and overwrites duplicate `claim:`/`threat:`/`bound:` theorem headers

- **Class:** `INCOMPLETE-SILENT`, `FAIL-OPEN` · **Severity:** `CRITICAL`
- **Location:**
  - `compiler/crates/proofoven-syntax/src/parser.rs:5787-5789` (`parse_param` discards `[secret]`/`[ct]` attrs)
  - `compiler/crates/proofoven-syntax/src/parser.rs:4750-4795` (`parse_theorem_headers` overwrites `h.claim`, `h.threat`, `h.bound`)
  - `compiler/crates/proofoven-syntax/src/parser.rs:4485-4495` (`parse_fn_decl` discards `! { ... }` effect row)
  - `compiler/crates/proofoven-syntax/src/parser.rs:3531-3533` (`parse_game_decl` discards `-> RetType`), `3768` (`parse_simulator_decl` discards `by synthesize(...)` args)
  ```rust
  // parser.rs:5787-5789
  if self.looks_like_type_attr_bracket() {
      let _ = self.parse_inline_bracket_attrs();
  }
  // parser.rs:4486-4495
  if self.eat(&TokenKind::Bang).is_some() {
      if self.eat(&TokenKind::LBrace).is_some() {
          while !self.check(&TokenKind::RBrace) && !self.is_eof() {
              self.advance();
          }
          self.expect(TokenKind::RBrace, "'}'");
      } else {
          let _ = self.parse_dot_path();
      }
  }
  // parser.rs:4766-4794
  "threat" => { self.eat(&TokenKind::Colon); h.threat = Some(self.consume_threat_text()); }
  "claim"  => { ... h.claim = Some(claim_expr); }
  "bound"  => { self.eat(&TokenKind::Colon); h.bound = Some(self.parse_expr()); }
  ```
- **Observed vs. Expected:**
  1. Writing `fn leaky(x: Bits(128) [secret]) -> Int:` inside `@constant_time` parses without error, **throws `[secret]` away**, and passes `oven check` with `0 error(s)` despite branching on `if x == 0:`!
  2. Writing two `claim:`, `threat:`, or `bound:` clauses in a `theorem` silently overwrites and discards the earlier clause (e.g., `claim: G1 === G2` followed by `claim: G1 === G1` proves only `G1 === G1` and ignores `G1 === G2`, `threat: malicious`, and `bound: 0`)!
  3. Writing `fn supposedly_pure(x: Int) -> Int ! { Pure, 12345 +++ invalid_garbage }:` skips arbitrary unparsed tokens inside `{ ... }`, discards the effect constraint entirely, and allows sampling (`<-$`) and I/O (`print`) with 0 errors!
- **Minimal Repros, Exact Commands & Verbatim Real Outputs:**
  - **Repro 1 — Dropped `[secret]` param attr (`test_param_secret_attr.oven` vs `test_param_secret_ctrl.oven`):**
    ```oven
    @constant_time
    fn leaky_param_attr(x: Bits(128) [secret]) -> Int:
        if x == 0:
            return 1
        return 2
    ```
    Command: `compiler/target/release/oven --format plain check /tmp/po-deep-syntax/test_param_secret_attr.oven`
    Output (`rc=0`): `== ProofOven Check [✓ OK] == · 0 error(s), 0 warning(s)`
    Control (`x: Secret(Bits(128))`): `rc=1`, `[E_TYPE_SECRET_BRANCH] secret value 'x' used in branch condition inside [constant_time] fn 'leaky_secret_type'`.
  - **Repro 2 — Overwritten theorem headers (`test_dup_headers.oven`):**
    ```oven
    game G1:
        return 0
    game G2:
        return 1

    theorem T_Dup
        threat: malicious (1-of-2, PPT)
        threat: semi-honest (1-of-2, PPT)
        claim: G1 === G2
        claim: G1 === G1
        bound: 0
        bound: 1
        proof:
            G1 ~> G1 by identical
    ```
    - `oven --format plain check` (`rc=0`): `== ProofOven Check [✓ OK] == · 0 error(s), 0 warning(s)`
    - `oven --format plain bake --no-lean`: `T_Dup claimed=1 summed=0 (bound valid)` / `Linkage: about free-standing games (G1, G1) only` — confirming `claim: G1 === G2`, `threat: malicious`, and `bound: 0` were silently dropped!
  - **Repro 3 — Discarded `! { ... }` effect row (`test_parser_drops.oven`):**
    ```oven
    fn supposedly_pure(x: Int) -> Int ! { Pure, 12345 +++ invalid_garbage }:
        r <-$ Bits(128)
        print(r)
        return x
    ```
    Command: `compiler/target/release/oven --format plain check /tmp/po-deep-syntax/test_parser_drops.oven`
    Output (`rc=0`): `0 error(s)` on `supposedly_pure`.
- **Family Search:**
  `parser.rs:393-435` also drops `@allow(...)` attrs passed before `import`/`level`/`secparam`/`const`/`field`/`type` from the AST (relying on ad-hoc token re-scans in `attrs.rs`); `parser.rs:6303-6306` silently discards non-string 2nd arguments of `assert(cond, expr)`.
- **Proposed General Fix:**
  Store parameter attributes on `Param` and honor `[secret]`/`[ct]` in typecheck & CT passes; emit `E_DUPLICATE_DECL` / `E_SYN_UNEXPECTED_TOKEN` on duplicate `claim:`/`threat:`/`bound:` headers; parse and enforce `! EffectRow` (or reject it cleanly as `E_SYN_UNSUPPORTED` rather than discarding tokens).

---

### `DEEP-SYN-06` — Constant-time (`@constant_time` / `[ct]`) static analysis bypassed via named args, lambdas, cross-module `fn_map` shadowing, `verify`, `__bit_slice`, and short-circuit `and`/`or`

- **Class:** `FAIL-OPEN`, `NAME-BASED` · **Severity:** `HIGH`
- **Location:**
  - `compiler/crates/proofoven-ir/src/typecheck.rs:1086-1097` (flat unqualified `fn_map` overwrites earlier same-named functions)
  - `compiler/crates/proofoven-ir/src/typecheck.rs:1353-1372` (`Expr::Binary` checks only `Div | Mod`)
  - `compiler/crates/proofoven-ir/src/typecheck.rs:1436-1443` (positional `args.get(i)` ignores named args)
  - `compiler/crates/proofoven-ir/src/typecheck.rs:1505-1526` (`Expr::Lambda` ignores call-site secret args)
  - `compiler/crates/proofoven-ir/src/typecheck.rs:1770-1782` (`Stmt::Verify`/`Assert` never check `expr_uses_secret(&cond.node)`)
  ```rust
  // typecheck.rs:1436-1443
  let arg_taints: Vec<bool> = callee_fn
      .params
      .iter()
      .enumerate()
      .map(|(i, p)| {
          is_secret_param(p)
              || args.get(i).is_some_and(|a| {
                  expr_uses_secret(&a.value.node, state, summaries).is_some()
              })
      })
      .collect();
  ```
- **Observed vs. Expected:**
  Every secret-dependent control-flow branch, early abort (`verify`), short-circuit operator, or secret-indexed slice (`a[sk : 4]`, desugared to `__bit_slice`) inside a `@constant_time` function (directly or via any called helper/closure) must be rejected with `E_TYPE_SECRET_BRANCH` / `E_TYPE_SECRET_INDEX`. All six bypasses below pass `oven check` with `0 error(s), 0 warning(s)`.
- **Minimal Repros, Exact Commands & Verbatim Real Outputs:**
  - **Control (`test_ct_ctrl.oven`):**
    `helper_branch(sk, 0)` → `rc=1`, `[E_TYPE_SECRET_BRANCH] secret value 'a' used in branch condition inside [constant_time] fn 'helper_branch'`.
  - **Repro 1 (`test_ct_bypasses2.oven`):**
    ```oven
    fn helper_branch(a: Int, b: Int) -> Int:
        if a == 0:
            return 1
        return 2

    @constant_time
    fn bypass_named_args(sk: Secret(Int)) -> Int:
        return helper_branch(b = 0, a = sk)

    @constant_time
    fn bypass_lambda(sk: Secret(Int)) -> Int:
        let f = (x) => if x == 0 then 1 else 2
        return f(sk)

    @constant_time
    fn bypass_verify_and_bitslice(sk: Secret(Int), a: Bits(16)) -> Bool:
        verify(sk == 0)
        let _slice = a[sk : 4]
        return (sk == 0) and (sk == 1)
    ```
    Command: `compiler/target/release/oven --format plain check /tmp/po-deep-syntax/test_ct_bypasses2.oven`
    Output (`rc=0`): `== ProofOven Check [✓ OK] == · 0 error(s), 0 warning(s)`
  - **Repro 2 — Cross-module `fn_map` shadowing (`test_ct_shadow.oven`):**
    ```oven
    module Real:
        fn helper(x: Int) -> Int:
            if x == 0:
                return 1
            return 2

        @constant_time
        fn leaky(sk: Secret(Int)) -> Int:
            return helper(sk)

    module Dummy:
        fn helper(x: Int) -> Int:
            return 0
    ```
    Command: `compiler/target/release/oven --format plain check /tmp/po-deep-syntax/test_ct_shadow.oven`
    Output (`rc=0`): `== ProofOven Check [✓ OK] == · 0 error(s), 0 warning(s)`
- **Family Search:**
  `is_secret_ident` (`typecheck.rs:936-952`) is also name-based (depends on spelling `sk`/`key`/`secret`, independent of `Secret`/`Public` types).
- **Proposed General Fix:**
  Replace the AST-name taint pass with a scoped, type-directed noninterference/CT checker (Spec 17 W5): key functions by fully qualified name, map named arguments by parameter name, track lambda bindings/calls, check `verify`/`assert`/`__bit_slice`/short-circuit `and`/`or`/secret exponents, and drive secrecy from `Secret(T)` types rather than identifier spelling.

---

### `DEEP-SYN-07` — Quantum no-cloning linear `QReg`/`Qubit` checker bypassed by 6 independent mechanisms

- **Class:** `FAIL-OPEN`, `NAME-BASED` · **Severity:** `HIGH`
- **Location:**
  - `compiler/crates/proofoven-ir/src/typecheck.rs:4000-4105` (`is_linear_type`, `is_linear_producer_expr`, `is_linear_consuming_call`)
  - `compiler/crates/proofoven-ir/src/typecheck.rs:4406-4411`, `4531-4752` (`check_linear_stmt`, `check_linear_expr`)
  ```rust
  // typecheck.rs:4406-4411
  Stmt::Expr(e) => {
      check_linear_expr(&e.node, e.span, env, &mut seen, &mut used, false, diags);
  // typecheck.rs:4576-4605
  let child_consume = consume_here || is_linear_consuming_call(&callee.node);
  // typecheck.rs:4750: Expr::Map, Expr::ListComp, Expr::SetComp, Expr::Slice all hit `_ => {}`
  ```
- **Observed vs. Expected:**
  The Quantum No-Cloning Theorem forbids duplicating or reusing a moved `QReg`/`Qubit` value (`E_TYPE_LINEAR_USE_AFTER_MOVE`). All 6 cloning/use-after-move violations below pass `oven check` with `0 error(s), 0 warning(s)`:
  1. `Expr::Map` (`let m = { 0: q, 1: q }`) falls into `_ => {}` — neither checked nor consumed.
  2. `Expr::ListComp` (`[q | i in 0..2]`) falls into `_ => {}` — clones `q` arbitrarily many times.
  3. Calling a helper statement `steal(q)` where `fn steal(q: QReg)` calls `measure(q)` passes `consume_here = false` and `"steal"` is not in the hardcoded `is_linear_consuming_call` name list, leaving `q` live for a second `measure(q)`.
  4. `type MyQ = QReg` bypasses `is_linear_type` because type aliases are not expanded.
  5. `struct QBox { q: QReg }` bypasses `is_linear_type` because struct fields are not inspected.
  6. `let q = make_q()` (from `fn make_q() -> QReg`) bypasses `is_linear_producer_expr` because `"make_q"` is not in the hardcoded producer-name list.
- **Minimal Repro, Exact Command & Verbatim Real Output:**
  - **Control (`test_qreg_ctrl.oven`):**
    `fn direct_clone(q: QReg) -> (QReg, QReg): return (q, q)` → `rc=1`, `[E_TYPE_LINEAR_USE_AFTER_MOVE] linear quantum/resource variable 'q' cannot be reused or cloned`.
  - **Repro (`test_qreg_bypasses2.oven`):**
    ```oven
    type MyQ = QReg
    struct QBox:
        q: QReg
    fn steal(q: QReg) -> Int:
        return measure(q)
    fn make_q() -> QReg:
        return qalloc(1)
    fn bypass_map(q: QReg) -> (QReg, QReg):
        let m = { 0: q, 1: q }
        return (m[0], m[1])
    fn bypass_comp(q: QReg) -> List(QReg):
        return [q | i in 0..2]
    fn bypass_helper_stmt(q: QReg) -> Int:
        steal(q)
        return measure(q)
    fn bypass_type_alias(q: MyQ) -> (MyQ, MyQ):
        return (q, q)
    fn bypass_struct(b: QBox) -> (QReg, QReg):
        return (b.q, b.q)
    fn bypass_user_producer() -> (QReg, QReg):
        let q = make_q()
        return (q, q)
    ```
    Command: `compiler/target/release/oven --format plain check /tmp/po-deep-syntax/test_qreg_bypasses2.oven`
    Output (`rc=0`): `== ProofOven Check [✓ OK] == · 0 error(s), 0 warning(s)`
- **Family Search:**
  `Expr::SetComp` and `Expr::Slice` also fall into `_ => {}` in `check_linear_expr`.
- **Proposed General Fix:**
  Determine linearity from canonicalized `CanonType` (expanding aliases and recursively checking struct/enum/tuple/container fields), treat **every** by-value function argument of linear type as consuming (unless explicitly borrowed/read-only), mark any call whose `FnSig.ret` is linear as producing a live linear value, and exhaustively match all `Expr` variants without a catch-all `_ => {}`.

---

### `DEEP-SYN-08` — Level `L3` `decreases` termination checker bypassed by mutual recursion, indirect calls, qualified calls, and non-well-founded signed `Int`

- **Class:** `FAIL-OPEN` · **Severity:** `HIGH`
- **Location:**
  - `compiler/crates/proofoven-ir/src/typecheck.rs:6377-6505` (`check_decreases_measures`)
  - `compiler/crates/proofoven-ir/src/typecheck.rs:6752-6765` (`collect_direct_recursive_calls_expr`)
  - `compiler/crates/proofoven-ir/src/typecheck.rs:6997-7085` (`measure_strictly_decreases`)
  ```rust
  // typecheck.rs:6752-6754
  Expr::Call { callee, using, args } => {
      if matches!(&callee.node, Expr::Ident(c) if c == fn_name) {
  ```
- **Observed vs. Expected:**
  At `level L3`, functions must terminate under a well-founded measure so Lean 4 kernel proofs cannot derive `False` from non-termination. Instead, all 4 non-terminating functions below pass `oven check` at `level L3` with `0 error(s), 0 warning(s)`:
  1. Mutual recursion (`mutual_a` → `mutual_b` → `mutual_a`) with no `decreases` clause.
  2. Indirect recursion (`let g = indirect_loop; return g(n)`) with no `decreases` clause.
  3. Module-qualified self-call (`M.qual_loop(n)` inside `module M`) with no `decreases` clause (`callee` is `Expr::Field`, not `Expr::Ident`).
  4. Unbounded negative `Int` recursion (`fn unbounded_neg(n: Int) -> Int decreases n: return unbounded_neg(n - 1)`): `(Int, <)` is NOT well-founded (`0, -1, -2, ...` descends infinitely) and there is no base case or `n >= 0` guard!
- **Minimal Repro, Exact Command & Verbatim Real Output:**
  - **Control (`test_decreases_ctrl.oven`):**
    `level L3; fn direct_loop(n: Int) -> Int: return direct_loop(n)` → `rc=3`, `[E_LEAN_TERMINATION_UNPROVED] (error · ◔ UNDERBAKED) directly recursive function 'direct_loop' lacks a decreases termination measure required at level L3`.
  - **Repro (`test_decreases_bypasses.oven`):**
    ```oven
    level L3

    fn mutual_a(n: Int) -> Int:
        return mutual_b(n)
    fn mutual_b(n: Int) -> Int:
        return mutual_a(n)
    fn indirect_loop(n: Int) -> Int:
        let g = indirect_loop
        return g(n)
    fn unbounded_neg(n: Int) -> Int decreases n:
        return unbounded_neg(n - 1)
    module M:
        fn qual_loop(n: Int) -> Int:
            return M.qual_loop(n)
    ```
    Command: `compiler/target/release/oven --format plain check /tmp/po-deep-syntax/test_decreases_bypasses.oven`
    Output (`rc=0`): `== ProofOven Check [✓ OK] == · 0 error(s), 0 warning(s)`
- **Family Search:**
  Same direct-name-only check applies to `scheme` methods calling `Scheme.method(n)` recursively; also `n / 2` does not strictly decrease at `n = 0` or `n = -1`.
- **Proposed General Fix:**
  Build a full call graph (including module/scheme-qualified calls and rejecting unresolved higher-order recursion at `L3`), detect all strongly connected components (mutual recursion), and require well-founded non-negative measures (`Nat` or proven `measure >= 0` guard before every recursive call).

---

### `DEEP-SYN-09` — Cross-party isolation (`E_TYPE_CROSS_PARTY_READ`) treats any non-denylisted capitalized function as a transparent message constructor

- **Class:** `NAME-BASED`, `FAIL-OPEN` · **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-ir/src/typecheck.rs:5955-5988` (`collect_transmitted_idents`)
  ```rust
  if let Expr::Ident(name) = &callee.node {
      let is_msg_ctor = name.chars().next().is_some_and(|c| c.is_ascii_uppercase())
          && !matches!(
              name.as_str(),
              "H" | "Hash" | "SHA256" | "SHA3" | "SHA3_256" | "BLAKE3"
                  | "Poseidon2" | "PRF" | "MAC" | "HMAC" | "Enc" | "AEAD"
                  | "Sign" | "Commit" | "Prove" | "ZKP" | "Encaps" | "HashToCurve"
          );
      if is_msg_ctor {
          for a in args {
              collect_transmitted_idents(&a.value.node, out);
          }
      }
  }
  ```
- **Observed vs. Expected:**
  When party `A` sends `A -> B: HKDF(sk_a, salt)` (or `AES_GCM(sk_a, m)`, `ChaCha20`, `ECDH`, `BLAKE2b`, `RSA_OAEP`, or any user-defined capitalized function not in the 18-name deny-list), `collect_transmitted_idents` treats the call as a transparent message constructor and adds `sk_a` directly to `B`'s `party_visible` set. Party `B` can then directly read and output `A`'s private variable `sk_a` with **0 errors**, violating party isolation!
- **Minimal Repro, Exact Command & Verbatim Real Output:**
  - **Control (`test_cross_party_ctrl.oven`):**
    `A -> B: SHA256(sk_a)` followed by `party B: output(sk_a)` → `rc=1`, `[E_TYPE_CROSS_PARTY_READ] protocol 'P_CrossPartyCtrl': party 'B' reads variable 'sk_a' which is private to party 'A' and was never transmitted to 'B'`.
  - **Repro (`test_cross_party_bypass.oven`):**
    ```oven
    fn HKDF(k: Int, salt: Int) -> Int:
        return k + salt

    protocol P_CrossParty:
        parties: A, B
        round 1:
            party A:
                let sk_a = 12345
                let salt = 1
            A -> B: HKDF(sk_a, salt)
        round 2:
            party B:
                output(sk_a)
    ```
    Command: `compiler/target/release/oven --format plain check /tmp/po-deep-syntax/test_cross_party_bypass.oven`
    Output (`rc=0`): `== ProofOven Check [✓ OK] == · 0 error(s), 0 warning(s)`
- **Family Search:**
  Also in `typecheck.rs:5947-5954`, transmitting `s.pub_field` adds the entire root struct `s` (exposing `s.sk`) to `to`'s `party_visible`, and `ProtoStmt::OnHandler` (`typecheck.rs:6168`) skips cross-party checks completely.
- **Proposed General Fix:**
  Invert the rule to **allow-list only declared `struct`/`enum` constructors** (resolved from the symbol table, never capitalization heuristics), require explicit `recv` bindings for wire values, and track field-level visibility for struct projections.

---

### `DEEP-SYN-10` — Adequacy Gate 4 simulator isolation, Gate 7 theorem threat bounds, and zero-leakage functionality checks fail open

- **Class:** `NAME-BASED`, `FAIL-OPEN` · **Severity:** `HIGH`
- **Location:**
  - `compiler/crates/proofoven-ir/src/adequacy.rs:896-937` (`check_sim_isolation_expr`)
  - `compiler/crates/proofoven-ir/src/adequacy.rs:1901-1915, 2283-2330` (`gate7_party_declarations`)
  - `compiler/crates/proofoven-ir/src/protocol_check.rs:529-563` (`check_deliver_leak_proto`)
  ```rust
  // adequacy.rs:902-907
  if root_ident(&base.node) == Some("honest")
      && matches!(
          field.as_str(),
          "sk" | "input" | "inputs" | "secret" | "randomness" | "coins" | "witness" | "priv"
      )
  // protocol_check.rs:529
  } else if !declared_leaks.is_empty() {
  ```
- **Observed vs. Expected:**
  1. **Gate 4 simulator isolation:** Only flags the literal AST pattern `honest.<one of 8 field names>`, and `Expr::Map`/`ListComp` hit `_ => {}`. Aliasing `let h = honest; h.sk`, reading `honest.private_key`, or putting `{ 0: honest.sk }` all pass `oven check` with `0 error(s)`.
  2. **Gate 7 `t-of-n` and `Mobile(threshold: 0)`:** Bound validation (`n == 0 || t > n`, `k == 0`) runs ONLY on `TopDecl::Protocol`, never on `TopDecl::Theorem` or `TopDecl::Lemma`. Thus `theorem T` with `threat: malicious (999-of-2, PPT)`, `0-of-0`, or `Mobile(threshold: 0)` passes `oven check` with `0 error(s)`.
  3. **Zero-leakage functionality:** When a `functionality` declares no `leakage:` clause (`declared_leaks.is_empty()`), `protocol_check.rs:529` skips validation entirely, allowing `leak(sk)` and `leak(secret = sk)` with `0 error(s)`.
- **Minimal Repros, Exact Commands & Verbatim Real Outputs:**
  - **Control (`test_adeq_ctrl.oven`):**
    Protocol with `threat: malicious (3-of-2, PPT)` and simulator reading `honest.sk` → `rc=3`, emitting BOTH `[E_ADEQ_SIM_ISOLATION_VIOLATION]` and `[E_ADEQ_THREAT_PARTY_COUNT]`.
  - **Repro 1 (`test_adeq_clean.oven`):**
    ```oven
    functionality F_ZeroLeak:
        parties: A, B
        on input(A, x):
            deliver(B, x)

    protocol P_Zero realizes F_ZeroLeak:
        parties: A, B
        round 1:
            party A:
                output(0)

    simulator S_Cheat for P_Zero realizing F_ZeroLeak:
        let h = honest
        let stolen1 = h.sk
        let stolen2 = honest.private_key
        let m = { 0: honest.sk }
        output(stolen1)

    theorem T_BadThreat
        threat: malicious (999-of-2, PPT)
        claim: P_Zero realizes F_ZeroLeak
        proof:
            by sim_synth

    theorem T_ZeroOfZero
        threat: malicious (0-of-0, PPT)
        claim: P_Zero realizes F_ZeroLeak
        proof:
            by sim_synth

    theorem T_MobileZero
        threat: Mobile(threshold: 0)
        claim: P_Zero realizes F_ZeroLeak
        proof:
            by sim_synth
    ```
    Command: `compiler/target/release/oven --format plain check /tmp/po-deep-syntax/test_adeq_clean.oven`
    Output (`rc=0`): `== ProofOven Check [✓ OK] == · 0 error(s), 0 warning(s)`
  - **Repro 2 (`test_func_noleak.oven`):**
    ```oven
    functionality F_Secret:
        parties: A, B
        on input(A, sk):
            leak(sk)
            leak(secret = sk)
            deliver(B, 0)
    ```
    Command: `compiler/target/release/oven --format plain check /tmp/po-deep-syntax/test_func_noleak.oven`
    Output (`rc=0`): `== ProofOven Check [✓ OK] == · 0 error(s), 0 warning(s)`
- **Family Search:**
  `adequacy.rs:2084` has the same `&& !f_leak.is_empty()` skip guard for protocol-vs-functionality leakage matching.
- **Proposed General Fix:**
  Enforce simulator isolation via lexical scope (honest party state is simply not in simulator scope, including inside helpers/maps/aliases); move `n == 0 || t > n` and `Mobile(threshold: 0)` checks directly into `threat::parse_structured_threat` so protocols, theorems, and lemmas share one validator; reject any `leak(...)` when `declared_leaks` is empty.

---

### `DEEP-SYN-11` — Lexer/parser collision between bitvector width suffixes (`val:width`) and slices, map literals, and bitvector-literal indexing

- **Class:** `ROBUSTNESS`, `INCOMPLETE-SILENT` · **Severity:** `HIGH`
- **Location:**
  - `compiler/crates/proofoven-syntax/src/lexer.rs:1066-1140` (`check_bit_width_suffix`)
  - `compiler/crates/proofoven-syntax/src/parser.rs:7522-7545` (`parse_prefix` postfix `[...]`)
  ```rust
  // parser.rs:7522-7529
  } else if let Expr::Bits { raw, width: Some(w) } = &first.node {
      // EVL-10: no-space `a[0:8]` was lexed/parsed as a width-8
      // bit literal starting at 0; interpret it as the explicit
      // bit-range `a[0 : 8]` (start bit 0, width 8).
  ```
- **Observed vs. Expected:**
  1. `lexer.rs:1066` checks EVERY contiguous `<int>:<int>` anywhere in the source as a bit literal `val:width`, causing valid no-space bit slices (`x[16:4]`, `x[8:0]`) and map literals (`{ 256:8, 1:0 }`) to fail with false `E_SYN_INVALID_LITERAL` errors!
  2. Conversely, `parser.rs:7522` unconditionally rewrites ANY index expression whose AST is `Expr::Bits { width: Some(w) }` — **including parenthesized `m[(0x3:4)]`** (because `parse_prefix` strips parens) — into `__bit_slice(m, 0x3, 4)`! Thus `m[0x3:4]` and `m[(0x3:4)]` pass `oven check` with `0 error(s)` and then **crash at runtime** (`bit slice expects Bytes/Int/Byte base, got Map`), making it impossible to index a `Map` or `List` by a bitvector literal!
- **Minimal Repros, Exact Commands & Verbatim Real Outputs:**
  - **Repro 1 — Valid slice `x[16:4]` rejected (`test_slice_nospace.oven` vs control `test_slice_control.oven`):**
    Control `return x[16 : 4]` → `rc=0` (`✓ OK`).
    No-space `return x[16:4]` → `rc=1`:
    ```
    [E_SYN_INVALID_LITERAL] bit literal '16:4' overflows 4-bit width (value requires at least 5 bits)
    ```
  - **Repro 2 — Valid map `{ 256:8, 1:0 }` rejected (`test_map.oven`):**
    `let m = { 256:8, 1:0 }` → `rc=1`:
    ```
    [E_SYN_INVALID_LITERAL] bit literal '256:8' overflows 8-bit width (value requires at least 9 bits)
    [E_SYN_INVALID_LITERAL] bit literal '1:0' must have positive width (> 0)
    ```
  - **Repro 3 — Indexing `Map` by `0x3:4` or `(0x3:4)` passes `check` then crashes at runtime (`test_index_bitlit_paren.oven`):**
    ```oven
    test "map_by_bitlit_paren":
        let m = { 0x3:4: 99 }
        assert(m[(0x3:4)] == 99)
    ```
    - `oven --format plain check` → `rc=0` (`0 error(s), 0 warning(s)`)
    - `oven --format plain test` → `rc=1`: `✗ FAIL  bit slice expects Bytes/Int/Byte base, got Map`
- **Family Search:**
  Also breaks `table[0x3:4]` on `List(Int)` (`bit slice expects Bytes/Int/Byte base, got List`) and `x[8:0]` (`bit literal '8:0' must have positive width (> 0)`).
- **Proposed General Fix:**
  Move bit-literal width validation out of the lexer into the parser/typechecker (only when actually parsed as an `Expr::Bits` literal, never inside map keys or `[start:width]` slices); distinguish `Expr::Paren` (or check token spans directly inside `[...]`) so `m[(0x3:4)]` and hex/binary `m[0x3:4]` parse as `Expr::Index`, not `__bit_slice`.

---

### `DEEP-SYN-12` — Scheme contract gaps: multi-kind `is A + B` broken, `is AEAD` unchecked, `SchemeAlias` bypasses all contracts, duplicate `assumption` and scheme method params uncaught

- **Class:** `INCOMPLETE-SILENT`, `DRIFT` · **Severity:** `HIGH`
- **Location:**
  - `compiler/crates/proofoven-ir/src/schemes.rs:1019-1097` (`effective_kind = declared_kinds.first()`, single contract dispatch)
  - `compiler/crates/proofoven-ir/src/schemes.rs:133-150` (`AEAD` mapped to `SymEnc`)
  - `compiler/crates/proofoven-ir/src/schemes.rs:942-966` (`TopDecl::SchemeAlias` given empty `params` and `CanonType::Any`)
  - `compiler/crates/proofoven-ir/src/typecheck.rs:7450-7700` (`check_duplicate_declarations`, `check_scheme_duplicate_members`)
- **Observed vs. Expected:**
  1. **Multi-kind `scheme Multi is SymEnc + MAC:`** is rejected with a bogus `E_SCHEME_KIND_MISMATCH` (`scheme 'Multi' declares is SymEnc but its methods infer incompatible kind MAC`) because `infer_scheme_kind` returns only a single kind (`MAC` wins over `SymEnc`), AND `check_*_contract` only runs on `declared_kinds.first()`, completely skipping `MAC`'s `verify -> Bool` check (`verify(...) -> Int` went unflagged!).
  2. **`scheme FakeAEAD is AEAD:`** with bare unauthenticated XOR (`encrypt(k, m)` — no `aad`, no `nonce`/`iv`, no authentication tag) passes `oven check` with `0 error(s), 0 warning(s)` because `AEAD` collapses to `SymEnc`.
  3. **`decrypt = bogus`** (`TopDecl::SchemeAlias`) pointing to `fn bogus(a: Str, b: Str, c: Str) -> Bool` bypasses ALL `SymEnc` arity/parameter/return type contract checks (`0 errors`)!
  4. **`check_duplicate_declarations`** omits `TopDecl::Assumption`, `ZkTx`, `Sketch`, `Detector`, `AttackModel`, and **`check_scheme_duplicate_members`** omits duplicate parameter checks inside scheme methods (`fn encrypt(k: Bits(128), k: Bits(128))`).
- **Minimal Repros, Exact Commands & Verbatim Real Outputs:**
  - **Repro 1 (`test_scheme_multikind.oven`):** `scheme Multi is SymEnc + MAC:` implementing `keygen`/`encrypt`/`decrypt`/`tag`/`verify(...) -> Int` → `rc=1`:
    `[E_SCHEME_KIND_MISMATCH] scheme 'Multi' declares is SymEnc but its methods infer incompatible kind MAC` (and NO error for `verify -> Int`!).
  - **Repro 2 (`test_scheme_aead.oven`):** `scheme FakeAEAD is AEAD:` with only `keygen`/`encrypt(k, m)`/`decrypt(k, c)` → `rc=0`: `== ProofOven Check [✓ OK] == · 0 error(s), 0 warning(s)`.
  - **Repro 3 (`test_scheme_alias_bypass.oven`):** `fn bogus(a: Str, b: Str, c: Str) -> Bool: return true` + `scheme AliasBypass is SymEnc: ... decrypt = bogus` → `rc=0` (`0 error(s)`).
  - **Repro 4 (`test_parser_drops.oven`):** `scheme DupParam: fn encrypt(k: Bits(128), k: Bits(128))` and duplicate `assumption DupA:` → `rc=0` (`0 error(s)`).
- **Proposed General Fix:**
  Check every kind in `declared_kinds` independently (computing compatibility against the union of declared kinds), give `AEAD` its own `KindContract` requiring nonce/IV and AAD/authentication semantics, resolve `TopDecl::SchemeAlias` targets to their `FnSig` before running contract checks, and include all `TopDecl` variants and scheme method parameter lists in `check_duplicate_declarations`.

---

### `DEEP-SYN-13` — Degenerate/invalid cryptographic type parameters (`Bits(0)`, `Bits(-8)`, `Bits(10^9)`, `Z(0)`, `Z(1)`, composite `F(4)`) accepted without error

- **Class:** `TYPE-ERASURE`, `ROBUSTNESS` · **Severity:** `MED`
- **Location:** `compiler/crates/proofoven-ir/src/type_canon.rs:285-395, 765-795` (`canonicalize_type_inner`, `eval_const_u64`)
  ```rust
  TypeExpr::Bits(opt_len) => {
      let width = opt_len.as_deref().and_then(|e| eval_const_u64(&e.node));
      CanonType::Bits(width) // Bits(-8) -> eval_const_u64 returns None -> Bits(None) wildcard!
  }
  ```
- **Observed vs. Expected:**
  `Bits(0)` and `Bits(-8)` are invalid bitvector widths; worse, `Bits(-8)` fails `eval_const_u64` and silently degrades to `CanonType::Bits(None)`, making `Bits(-8)` wildcard-compatible with `Bits(128)` (`fn neg_bits_assign(a: Bits(-8)) -> Bits(128): return a` passes with `0 error(s)`!). Likewise `Z(0)` (division/reduction by 0), `Z(1)` (trivial ring), `Bits(1000000000)`, and composite `F(4)` (not a prime field `F_p`) all pass `oven check` with `0 error(s), 0 warning(s)`.
- **Minimal Repro, Exact Command & Verbatim Real Output:**
  - **Repro (`test_extreme_types.oven` + `test_binop_mismatch.oven`):**
    ```oven
    fn f0(x: Bits(0)) -> Bits(0): return x
    fn fhuge(x: Bits(1000000000)) -> Bits(1000000000): return x
    fn fneg(x: Bits(-8)) -> Bits(128): return x
    fn fz0(x: Z(0)) -> Z(0): return x
    fn fz1(x: Z(1)) -> Z(1): return x
    fn ff4(x: F(4)) -> F(4): return x
    ```
    Command: `compiler/target/release/oven --format plain check /tmp/po-deep-syntax/test_extreme_types.oven`
    Output (`rc=0`): `== ProofOven Check [✓ OK] == · 0 error(s), 0 warning(s)`
- **Proposed General Fix:**
  Validate constant type arguments during static typechecking: require `Bits(n)` / `Word(n)` with `1 <= n <= MAX_STATIC_BITS`, `Z(q)` with `q >= 2`, and `F(p)` with `p` prime (or prime-power only for `GF(p^k)`), rejecting negative/zero constants explicitly instead of erasing them to `None`.

---

### `DEEP-SYN-14` — Lexer `handle_indentation` mismeasures indentation after a leading block comment

- **Class:** `ROBUSTNESS` · **Severity:** `MED`
- **Location:** `compiler/crates/proofoven-syntax/src/lexer.rs:321-325` (`handle_indentation`)
  ```rust
  b'/' if self.peek_byte(1) == Some(b'*') => {
      self.skip_block_comment();
      // Remain at_line_start if block comment ended right at newline/spaces.
      return false;
  }
  ```
- **Observed vs. Expected:**
  When a line has leading spaces followed by a block comment and then code (`    /* leading comment */ let a = 1`), `handle_indentation` consumes the 4 leading spaces, calls `skip_block_comment()`, and returns `false` with `self.at_line_start` still `true`. On the next iteration, `handle_indentation` runs again starting *after* `*/`, recording the single space after `*/` (`width = 1`) as the block's indentation instead of `4`. The immediately following line `    return a` (at `width = 4`) then causes a bogus `Indent` token and parse failure!
- **Minimal Repro, Exact Command & Verbatim Real Output:**
  - **Repro (`test_bc2.oven`):**
    ```oven
    fn f() -> Int:
        /* leading comment */ let a = 1
        return a
    ```
    Command: `compiler/target/release/oven --format plain check /tmp/po-deep-syntax/test_bc2.oven`
    Output (`rc=1`):
    ```
    [E_SYN_UNEXPECTED_TOKEN] expected expression, found indentation
     2│     /* leading comment */ let a = 1
     3│     return a
      │ ^^^^
    ```
  - **Control:** Removing `/* leading comment */ ` parses cleanly (`✓ OK`, `rc=0`).
- **Proposed General Fix:**
  After `skip_block_comment()`, inspect whether the remainder of the line is whitespace/newline/comment-only; if code follows on the same line, preserve the original `width` measured at the start of the line and emit indentation transitions for that original `width`.

---

### `DEEP-SYN-15` — `E_SYN_AMBIGUOUS_XOR` (`^` instead of `xor` on bitvectors) bypassed by type aliases

- **Class:** `TYPE-ERASURE` · **Severity:** `MED`
- **Location:** `compiler/crates/proofoven-ir/src/typecheck.rs:292-302` (`check_ambiguous_xor_decl`)
  ```rust
  for p in params {
      if p.ty.as_ref().is_some_and(is_bit_level_type) {
          env.insert(p.name.clone());
      }
  }
  ```
- **Observed vs. Expected:**
  `^` in ProofOven is integer/group exponentiation, whereas bitwise XOR is `xor`; `E_SYN_AMBIGUOUS_XOR` exists to prevent silent cryptographic bugs when a user writes `a ^ b` on `Bits(n)` variables. Because `check_ambiguous_xor_decl` runs `is_bit_level_type` on raw `TypeExpr` without expanding `TypeAliasTable`, aliasing `type B128 = Bits(128)` completely bypasses `E_SYN_AMBIGUOUS_XOR`.
- **Minimal Repro, Exact Command & Verbatim Real Output:**
  - **Control (`p_ambig_xor_ctrl.oven`):**
    `fn f(a: Bits(128), b: Bits(128)) -> Bits(128): return a ^ b` → `rc=1`, `[E_SYN_AMBIGUOUS_XOR] operator '^' is exponentiation, not bitwise XOR, on bit-level operands 'a ^ b'`.
  - **Repro (`p_ambig_xor_alias.oven`):**
    ```oven
    type B128 = Bits(128)
    fn f(a: B128, b: B128) -> B128:
        return a ^ b
    ```
    Command: `compiler/target/release/oven --format plain check /tmp/po-deep-syntax/p_ambig_xor_alias.oven`
    Output (`rc=0`): `== ProofOven Check [✓ OK] == · 0 error(s), 0 warning(s)`
- **Proposed General Fix:**
  Run `E_SYN_AMBIGUOUS_XOR` using canonicalized `CanonType` from `check_static_types` (after `TypeAliasTable` expansion) rather than raw `TypeExpr` syntax.

---

## 3. Randomized Exploration & Edge-Case Log (Questions Tested & Clean Defenses)

All probes were executed against `compiler/target/release/oven --format plain` (commands `check`, `compile`, `fmt`, `test`, `attack`, `bake --no-lean`).

| # | Question / Adversarial Probe | Command | Result & Assessment |
|---|---|---|---|
| 1 | Does `oven fmt` round-trip cleanly (re-parse, idempotence, identical BLAKE3 IR digest) on 60 diverse files sampled from `tests/` and `benchmarks/`? | `oven fmt` + `oven compile` on 60/576 corpus `.oven` files | **CLEAN DEFENSE (0/60 divergences):** all parsed files were idempotent and preserved identical BLAKE3 digests. |
| 2 | Does `oven fmt` preserve comments inside legacy `scheme S: /* comment */ SymEnc:` headers? | `oven fmt` on `p_fmt_scheme_comment.oven` | **CLEAN DEFENSE:** rewrote to `scheme S is /* comment */ SymEnc:` cleanly and validly. |
| 3 | Does `oven fmt` break `functionality` or `game` when rewriting `on heal(x):` → `on_heal(x):`? | `oven fmt` + `oven check` on `test_fmt_heal.oven` | **CLEAN DEFENSE:** both forms parse to identical `OnHandler { trigger: "heal" }` with identical digest `c05fd60b9341e5f0`. |
| 4 | Does `0 <= x <= 10` silently miscompile as `(0 <= x) <= 10`? | `oven check` on `test_chain_cmp.oven` | **CLEAN DEFENSE (caught by typechecker):** parser parses `(0 <= x) <= 10`, and `comparison_rule` rejects `Bool <= Int` with `E_TYPE_MISMATCH`. |
| 5 | Do unary `-`, right-associative `^`, and `not`/`==` follow documented precedence (`-2^2 == -4`, `2^3^2 == 512`)? | `oven test` on `test_prec.oven` | **CLEAN DEFENSE:** `-2^2 == -4` and `2^3^2 == 512` both pass. |
| 6 | Can contextual keywords (`is`, `as`, `from`, `with`, `where`, `by`, `using`, `adversary`, `secret`, `public`) be used as ordinary parameter/variable names? | `oven check` on `test_contextual_kw.oven` | **CLEAN DEFENSE:** all 10 accepted cleanly (`0 error(s), 0 warning(s)`). |
| 7 | Does `0xff : 4` (with spaces) bypass `E_SYN_INVALID_LITERAL` width check? | `oven check` on `test_bitlit_space.oven` | **CLEAN DEFENSE:** rejected as parse error (`expected newline or ';' after statement, found ':'`). |
| 8 | Do huge 256-bit hex literals (`0xff...ff`) and negative hex (`-0x10`) parse & typecheck? | `oven check` on `p_huge_lit.oven` | **CLEAN DEFENSE:** handled via `Expr::BigInt` (`0 error(s)`). |
| 9 | Does `enum` match exhaustiveness catch missing arms even through a type alias `type MyColor = Color`? | `oven check` on `p_match_alias_bypass.oven` | **CLEAN DEFENSE (for unique variant names):** caught via `variant_to_enums` fallback (`E_TYPE_NON_EXHAUSTIVE_MATCH`). *(Note: if two enums share variant names, alias expansion is missing in `var_enums`.)* |
| 10 | Does `decrypt = encrypt^-1` on a constant non-invertible `encrypt(k, m) = k` slip past `oven bake`? | `oven check` & `oven bake --no-lean` on `test_noninv_bake.oven` | **CLEAN DEFENSE at bake:** `oven check` only warns (`W_SCHEME_DETERMINISTIC_ENCRYPT`), while `oven bake` catches it (`🔥 BURNT`, `E_SCHEME_ROUNDTRIP_FAILED: not injective on parameter m`). |
| 11 | Does `leak(...)` inside a `protocol` (outside a `functionality`) get rejected? | `oven check` on `test_adeq_sim_only.oven` | **CLEAN DEFENSE:** rejected with `E_TYPE_MISMATCH: leak is only allowed inside a functionality handler`. |
| 12 | Does `scenario` reject unknown attack handler trigger `on heal(x):`? | `oven check` on `p_fmt_scen_heal.oven` | **CLEAN DEFENSE:** rejected with `E_SYN_UNEXPECTED_TOKEN: unsupported attack handler trigger heal`. |
| 13 | Does `game G1 = G0 with: replace nonexistent_var by 0` warn or error on a no-op patch? | `oven check` on `p_game_patch_bogus.oven` | **OBSERVATION (`INCOMPLETE-SILENT`, LOW/MED):** passes `oven check` with `0 error(s), 0 warning(s)` even though `nonexistent_var` never appears in `G0`. |
| 14 | Does duplicate `import std.hash.SHA256 as H1` trigger `E_DUPLICATE_DECL`? | `oven check` on `p_import_edge.oven` | **OBSERVATION (`LOW`):** passes `oven check` without duplicate-alias error (only emits `W_DEPRECATED_ATTR` for `std.hash.SHA256`). |
| 15 | Does `let f = verify_sig; f(m)` evade `W_DROPPED_VERIFY`? | `oven check` on `p_dropped_verify_bypass.oven` | **CONFIRMED (`NAME-BASED`, LOW/MED):** `f(m)` is silently ignored because `is_verify_result_fn_name` (`typecheck.rs:4966`) matches callee spelling only (`check_sig(m)` flagged, `f(m)` missed). |
| 16 | Does `lexer.rs:1633` reject trailing underscore in `.5e2_` as it does in `0.5e2_`? | Code read (`lexer.rs:1620-1660`) | `(read-only)` `lex_dot` checks `frac.ends_with('_')` before the exponent, omitting the trailing-`_` check on the exponent digits. |
