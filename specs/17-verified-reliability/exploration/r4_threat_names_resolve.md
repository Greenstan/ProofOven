# Round-4 Convergence Exploration #1: Threat Grammar, Name Mangling, Stdlib API Table, Protocol Checks, Assumption Resolution & Keywords

- **Target Files (~4,800 LOC audited):**
  1. `compiler/crates/proofoven-ir/src/threat.rs` (1,521 LOC) + consumers (`adequacy.rs`, `prover.rs`, `witness.rs`, `ast.rs`, `certcheck_bridge.rs`)
  2. `compiler/crates/proofoven-ir/src/names.rs` (417 LOC) + callers (`eval.rs`, `lower.rs`, `invert.rs`)
  3. `compiler/crates/proofoven-ir/src/stdlib_api.rs` (623 LOC) + callers (`typecheck.rs`, `proofoven-eval/src/stdlib/mod.rs`, `vm.rs`)
  4. `compiler/crates/proofoven-ir/src/protocol_check.rs` (944 LOC)
  5. `compiler/crates/proofoven-prover/src/assumption_resolve.rs` (934 LOC) + callers (`prover.rs`, `estimator.rs`)
  6. `compiler/crates/proofoven-syntax/src/keywords.rs` (401 LOC) + parity with `lexer.rs`, `parser.rs`, `scripts/sync_keywords.py`
- **Binary Under Test:** `compiler/target/release/oven` (`oven 0.5.1`, commit `488acf9`), invoked exclusively with `--format plain`.
- **Deduplication:** Filtered against `specs/17-verified-reliability/reports/gate-G-A.md` §4 and all `r2_*.md` / `r3_*.md` reports. In particular, excluded previously reported `assumption_resolve.rs:59-67` (`key_bits()` first-vs-min, in `deep_lattice_estimators.md`), `protocol_check.rs:529` (zero-leakage `declared_leaks.is_empty()`, in `deep_syntax_ir.md`), `R2-UX-03` (VM stripping named args on `AmbiguousPositional`), `R2-UX-06` (`adequacy.rs` Gate 4 `by reduce (A | B)`), and `R2-CMP-07` (shadowing `std.*`).

---

## 1. Summary Table (`R4-IR-01`..`R4-IR-09`)

| ID | Class (§6) | Severity | One-Line Summary | Status |
|---|---|---|---|---|
| `R4-IR-01` | `SOUND-FP`, `FAIL-OPEN` | **CRITICAL** | Two `assumption_resolve.rs` keyspace-cap bypasses: (a) `collect_numeric_env` omits `TopDecl::Const`, so `const KEY_BITS = 16; Bits(KEY_BITS)` disables the 16-bit cap (`128.0 b ✓ MEETS TARGET`, `rc=0` vs literal `16.0 b ⚠ BURNT (WEAK)`, `rc=4`); (b) `compute_scheme_keyspace` returns early on any unrelated 128-bit in-scope `scheme` referencing `AES128`, skipping `game_keyspace_bits` (`128.0 b`, `rc=0` vs control `16.0 b`, `rc=4`). | **Confirmed (CLI)** |
| `R4-IR-02` | `SOUND-FP`, `FAIL-OPEN` | **CRITICAL** | `assumption_resolve.rs:callee_root` collapses qualified calls (`M.inner_des(...)` → `"M"`, `std.legacy.DES.encrypt(...)` → `"std"`), yielding empty `transitive_stdlib_deps` and bypassing `estimator.rs:worst_weak_dep`: user-defined primitives wrapping 56-bit `DES` via a module or `std.legacy.DES` rate nominal **`128.0 b` (`rc=0`)** vs direct `DES.encrypt` **`56.0 b ⚠ WEAK` (`rc=4`)**. | **Confirmed (CLI)** |
| `R4-IR-03` | `SOUND-FP`, `FAIL-OPEN` | **HIGH** | Three `assumption_resolve.rs` argument-resolution bypasses: `RSA(8)` (`n < 16.0`) falls back to assumed 3072-bit **`132.0 b`** (vs `RSA(16)` `0.0 b ⚠ WEAK`); `const SMALL_N = 512; RSA(SMALL_N)` ignores `env` and falls back to **`132.0 b`** (vs `RSA(512)` `57.2 b ⚠ WEAK`); undeclared `PRF(NaN)` passes `parse::<f64>().is_ok()` and rates **`128.0 b ✓ MEETS TARGET`**; `requires PRF(TotallyNonexistentArg)` suppresses `E_PROVER_UNKNOWN_ASSUMPTION_ARG`. | **Confirmed (CLI)** |
| `R4-IR-04` | `SOUND-FN`, `INCOMPLETE-SILENT` | **HIGH** | `assumption_resolve.rs:resolve_assumptions` never splits `\|` disjunctions in theorem `assuming A \| B`, passing `DDH(P256)\|MLWE(...)` directly to `parse_assumption_parts` and falsely rejecting valid hybrid theorems (`◔ UNDERBAKED`, `rc=3`, `E_PROVER_UNKNOWN_ASSUMPTION_ARG` on `'P256)\|MLWE(256,2,3329,2'`). | **Confirmed (CLI)** |
| `R4-IR-05` | `SOUND-FP`, `FAIL-OPEN` | **HIGH** | `names.rs:is_import_mangled` / `is_internal_name` match valid user identifiers matching `__m<hex>_<tail>` (e.g. `__mac_tag`) and `__s<X>__<Y>` (e.g. `__secret__key`), causing `eval.rs:prefix_module_defs` to skip mangling and drop exports — silently **hijacking** imported module calls (`n6_lib.compute(5)` invokes importer's local `__mac_tag`, returning `6` instead of `105`) and hiding `n6_lib.__secret__key`. | **Confirmed (CLI)** |
| `R4-IR-06` | `SOUND-FP`, `FAIL-OPEN` | **HIGH** | `threat.rs` never validates `t <= n`/`n >= 1`/`mobile_threshold >= 1`, silently overwrites duplicate thresholds (`99-of-1 (1-of-2)` → `1-of-2`; `Mobile(threshold: 99, threshold: 1)` → `1`), discards `Adaptive(threshold: 999)`, accepts `classical (PPT) in QROM(H)` and `quantum (PPT)`, omits threshold checks on theorems/lemmas (`5-of-2`, `1-of-0`, `Mobile(threshold: 0)` bake `◌ PROOFED`, `rc=0`), and performs zero protocol-vs-theorem threat subsumption (`malicious` protocol proved under `semi-honest` theorem passes `check`, `rc=0`). | **Confirmed (CLI)** |
| `R4-IR-07` | `SOUND-FN`, `MAPPING-WRONG` | **HIGH** | `threat.rs` parses free-form `label "..."`, but downstream gates (`prover.rs:is_quantum_threat_text`, `adequacy.rs:has_classical_rom_text`, `ast.rs:parse_threat_models`) scan raw threat text instead of `ParsedThreat`: `label "non-quantum classical model"` burns a classical `PPT` `DDH(P256)` theorem (`🔥 BURNT`, `0.0 b`, `rc=5`), `label "replaces classical ROM"` rejects a `QROM` theorem (`rc=3`), and `label "no AGM(G) needed"` burns a `QPT` `MLWE` theorem (`🔥 BURNT`, `rc=5`). | **Confirmed (CLI)** |
| `R4-IR-08` | `FAIL-OPEN`, `INCOMPLETE-SILENT` | **MED** | Five `protocol_check.rs` static validation bypasses (all pass `oven check` with `0 error(s)`, `rc=0`): `requires A and B, not C` skips assumption resolution via `is_precondition_expr`; `ScopeIndex::collect` leaks unrelated `fn` params into protocol `assuming DDH(bogus_arg)`; `check_oracle_model` accepts `totally_fake.ROM("tag")`, `RandomOracle("")`, and `AGM(12345)`; duplicate/contradictory scenario parties (`A honest, A semi-honest`) accepted; contradictory stub (`properties: [AEAD]` + `forbid: [AEAD]`, `min_bits: classical 0`) accepted. | **Confirmed (CLI)** |
| `R4-IR-09` | `FAIL-OPEN`, `DRIFT` | **HIGH** | `stdlib_api.rs` static/runtime arity & alias gaps: (a) pure-positional wrong-arity calls on `PreferredKeyFirst` APIs (`AES_GCM.encrypt(k)`, `HMAC_SHA256(k)`, 7-arg `AES_GCM.encrypt`) pass `oven check` (`rc=0`); (b) deprecated aliases (`std.crypto.HMAC_SHA256`, `Ascon.seal`) bypass `lookup_stdlib_arg_order_for_path` (`Ascon.seal(bogus = k)` passes `check`, `rc=0`); (c) runtime `normalize_stdlib_arg_order` drops overlapping positional & extra args so `std.crypto.HMAC_SHA256(k1, m, 999, 888, key = k2)` passes both `check` and `test` (`✓ PASS`); (d) `lookup_deprecated_alias_path` suffix-matches `AliasKind::Global` names (`std.list.append`, `totally_fake.ROM`). | **Confirmed (CLI)** |

**Severity Totals:** `2 CRITICAL`, `6 HIGH`, `1 MED`, `0 LOW` (**9 genuine, confirmed new findings**). `proofoven-syntax/src/keywords.rs` **held up cleanly** (0 findings).

---

## 2. Detailed Findings (§6 Rubric)

---

### `R4-IR-01` — Two `assumption_resolve.rs` keyspace-cap bypasses (`const KEY_BITS = 16` omitted from `NumericEnv`; unrelated in-scope scheme shadows `game_keyspace_bits`)
- **Class:** `SOUND-FP`, `FAIL-OPEN` · **Severity:** `CRITICAL` · **Status:** **Confirmed (CLI)**
- **Location:**
  - `compiler/crates/proofoven-prover/src/assumption_resolve.rs:644-685` (`collect_numeric_env` handles `Module`/`Algebra`/`Scheme` param defaults and `SecParam`, completely omitting `TopDecl::Const`)
  - `compiler/crates/proofoven-prover/src/assumption_resolve.rs:728-785` (`compute_scheme_keyspace` returns `Some(bits)` early from `ref_candidates` on any unrelated in-scope scheme referencing the primitive, skipping `game_keyspace_bits`)
- **Observed vs. Expected:**
  1. Defining a 16-bit symmetric key via `const KEY_BITS = 16` and using `Bits(KEY_BITS)` in `keygen()`/`encrypt()` leaves `KEY_BITS` absent from `NumericEnv`, so `eval_type_bits` returns `None`, `scheme_key_bits` is `None`, and `oven estimate` rates the 16-bit cipher as **`128.0 b ✓ MEETS TARGET` (`rc=0`)** instead of **`16.0 b ⚠ BURNT (WEAK)` (`rc=4`)**.
  2. When a theorem proves `RealTinyKey ~=_c IdealTinyKey` where `RealTinyKey` samples `k <-$ Bits(16)` and calls `AES128.encrypt`, placing any unrelated 128-bit `scheme UnrelatedScheme` that calls `AES128.encrypt` elsewhere in the file causes `compute_scheme_keyspace` to return `Some(128.0)` at line 755 and never run `game_keyspace_bits` (lines 759–784), inflating the theorem's provable security from **`16.0 b ⚠ WEAK` (`rc=4`)** to **`128.0 b ✓ OK` (`rc=0`)**.
- **Minimal Repro (Part A — `const KEY_BITS = 16`):**
  ```oven
  level L2
  import std.notions.IND_CPA
  import std.assump.PRF

  const KEY_BITS = 16

  scheme ToyCipherConst is SymEnc:
    fn keygen() -> Bits(KEY_BITS):
      k <-$ Bits(KEY_BITS)
      return k
    fn encrypt(k: Bits(KEY_BITS), m: Bits(128)) -> Bits(128):
      return m xor AES128.encrypt(key = k || 0:112, pt = 0:128)
    fn decrypt(k: Bits(KEY_BITS), c: Bits(128)) -> Bits(128):
      return c xor AES128.encrypt(key = k || 0:112, pt = 0:128)

  game G0:
    return 0:128
  game G1:
    return 0:128

  theorem T_const_keyspace
    assuming PRF(AES128)
    claim:   ToyCipherConst is IND_CPA
    bound:   Adv(PRF(AES128))
  proof:
    G0 ~> G1 by egg | loss: 0
  ```
- **Command & Verbatim Output:**
  ```bash
  compiler/target/release/oven --format plain estimate /tmp/po-r4-threat/a1_const_keyspace.oven
  # exit code: 0
  ```
  ```text
  == ProofOven Bit-Security Estimate [✓ MEETS TARGET] ==
  T_const_keyspace  ✓ MEETS TARGET  ·  Regime: Computational  ·  Metric: br-fixed
    Provable: 128.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: PRF(AES128)
   PRF(AES128)   Grover/KeySearch(AES-128)   128.0 / 64.0   0.0 b   128.0 / 64.0   ✓ OK
  ```
- **Control (Part A — literal `Bits(16)`):**
  ```text
  == ProofOven Bit-Security Estimate [⚠ BURNT (WEAK)] ==   (exit code: 4)
  T_lit_keyspace  ⚠ BELOW TARGET  ·  Regime: Computational  ·  Metric: br-fixed
    Provable: 16.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: PRF(AES128)
   PRF(AES128)   Grover/KeySearch(AES-128)   16.0 / 8.0     0.0 b   16.0 / 8.0     ⚠ WEAK
  ```
- **Minimal Repro (Part B — unrelated scheme shadows `game_keyspace_bits`):**
  ```oven
  level L2
  import std.assump.PRF

  scheme UnrelatedScheme is SymEnc:
    fn keygen() -> Bits(128):
      k <-$ Bits(128)
      return k
    fn encrypt(k: Bits(128), m: Bits(128)) -> Bits(128):
      r <-$ Bits(128)
      return m xor AES128.encrypt(key = k, pt = r)
    fn decrypt(k: Bits(128), c: Bits(128)) -> Bits(128):
      return c

  game RealTinyKey:
    k <-$ Bits(16)
    m <-$ Bits(128)
    return m xor AES128.encrypt(key = k || 0:112, pt = 0:128)

  game IdealTinyKey:
    c <-$ Bits(128)
    return c

  theorem T_game_tiny_key
    assuming PRF(AES128)
    claim:   RealTinyKey ~=_c IdealTinyKey
    bound:   Adv(PRF(AES128))
  proof:
    RealTinyKey ~> IdealTinyKey by admit("placeholder") | loss: Adv(PRF(AES128))
  ```
- **Command & Verbatim Output (Part B vs. Control without `UnrelatedScheme`):**
  - With `UnrelatedScheme` (`rc=0`):
    ```text
    == ProofOven Bit-Security Estimate [conditional on admitted hop RealTinyKey ~> IdealTinyKey] ==
    T_game_tiny_key  conditional on admitted hop RealTinyKey ~> IdealTinyKey  ·  Regime: Computational  ·  Metric: br-fixed
      Provable: 128.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: PRF(AES128)
     PRF(AES128)   Grover/KeySearch(AES-128)   128.0 / 64.0   0.0 b   128.0 / 64.0   ✓ OK
    ```
  - Control without `UnrelatedScheme` (`rc=4`):
    ```text
    == ProofOven Bit-Security Estimate [⚠ BURNT (WEAK)] ==
    T_game_tiny_key  conditional on admitted hop RealTinyKey ~> IdealTinyKey (below target)  ·  Regime: Computational  ·  Metric: br-fixed
      Provable: 16.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: PRF(AES128)
     PRF(AES128)   Grover/KeySearch(AES-128)   16.0 / 8.0     0.0 b   16.0 / 8.0     ⚠ WEAK
    ```

---

### `R4-IR-02` — `assumption_resolve.rs:callee_root` drops module and `std.*` paths, bypassing `worst_weak_dep` for broken primitives (`DES`, `MD5`, `SHA1`)
- **Class:** `SOUND-FP`, `FAIL-OPEN` · **Severity:** `CRITICAL` · **Status:** **Confirmed (CLI)**
- **Location:**
  - `compiler/crates/proofoven-prover/src/assumption_resolve.rs:281-287` (`callee_root` returns outermost base identifier `"M"` / `"std"`)
  - `compiler/crates/proofoven-prover/src/assumption_resolve.rs:364-390, 459-484` (`collect_refs_expr` / `transitive_deps`)
  - `compiler/crates/proofoven-prover/src/estimator.rs:2771-2783` (`worst_weak_dep(&d.transitive_stdlib_deps)`)
- **Observed vs. Expected:**
  - `callee_root` recursively descends `Expr::Field { base, .. }` to the root identifier, recording `"M"` for `M.inner_des(k, m)` and `"std"` for `std.legacy.DES.encrypt(k, m)`.
  - `UserIndex.entities` indexes `"M.inner_des"` and `"inner_des"` (not `"M"`), and `lookup_stdlib_primitive("std")` returns `None`. Consequently `transitive_deps` returns `[]`, `worst_weak_dep` returns `None`, and `estimator.rs` assigns `GenericSymmetric/Grover` **`128.0 b`** (`oven estimate rc=0`, `oven bake` **`◌ PROOFED`**) to a user-defined PRF whose implementation is literally 56-bit `DES`.
- **Minimal Repro:**
  ```oven
  @allow(legacy_primitive)
  level L2
  import std.assump.PRF
  import std.legacy.DES

  module M:
    fn inner_des(k: Bytes, m: Bytes) -> Bytes:
      return DES.encrypt(k, m)

  fn mod_wrapped_des(k: Bytes, m: Bytes) -> Bytes:
    return M.inner_des(k, m)

  game G0:
    return 0:128
  game G1:
    return 0:128

  theorem T_mod_des
    assuming PRF(mod_wrapped_des)
    claim:   G0 ~=_c G1
    bound:   Adv(PRF(mod_wrapped_des))
  proof:
    G0 ~> G1 by egg | loss: 0
  ```
- **Command & Verbatim Output:**
  - Module-wrapped `DES` (`oven estimate`, `rc=0`; `oven bake` also `◌ PROOFED`, `rc=0`):
    ```text
    == ProofOven Bit-Security Estimate [conditional on mod_wrapped_des (user-defined primitive)] ==
    T_mod_des  conditional on mod_wrapped_des (user-defined primitive)  ·  Regime: Computational  ·  Metric: br-fixed
      Provable: unverified (nominal 128.0 b)  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: PRF(mod_wrapped_des)
     PRF(mod_wrapped_des)   GenericSymmetric/Grover   128.0 / 64.0   0.0 b   128.0 / 64.0   conditional
    ```
  - Qualified `std.legacy.DES.encrypt` (`oven estimate`, `rc=0`):
    ```text
    T_std_des  conditional on std_des (user-defined primitive)  ·  Regime: Computational  ·  Metric: br-fixed
      Provable: unverified (nominal 128.0 b)  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: PRF(std_des)
     PRF(std_des)   GenericSymmetric/Grover   128.0 / 64.0   0.0 b   128.0 / 64.0   conditional
    ```
- **Control (direct `DES.encrypt` without module/std qualification, `rc=4`):**
  ```text
  == ProofOven Bit-Security Estimate [⚠ BURNT (WEAK)] ==
  T_direct_des  conditional on direct_des (user-defined primitive) (below target)  ·  Regime: Computational  ·  Metric: br-fixed
    Provable: unverified (nominal 56.0 b)  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: PRF(direct_des)
   PRF(direct_des)   ExhaustiveSearch(DES)   56.0 / 28.0   0.0 b   56.0 / 28.0   ⚠ WEAK
  [W_ASSUMPTION_ON_USER_DEFINED_PRIMITIVE] ... 'direct_des' (transitively calls: DES): ...
  ```

---

### `R4-IR-03` — `assumption_resolve.rs`: `RSA(<16)` and `const`-bound `RSA(SMALL_N)` fall back to assumed 3072-bit `132.0 b`, `PRF(NaN)` resolves as `128.0 b ✓ MEETS TARGET`, and `requires` suppresses unresolved-arg errors
- **Class:** `SOUND-FP`, `FAIL-OPEN` · **Severity:** `HIGH` · **Status:** **Confirmed (CLI)**
- **Location:**
  - `compiler/crates/proofoven-prover/src/assumption_resolve.rs:560-567` (`trimmed.parse::<f64>().is_ok()` accepts `"NaN"` / `"inf"` without `.is_finite()`)
  - `compiler/crates/proofoven-prover/src/assumption_resolve.rs:860-868` (`if is_assuming` suppresses `UnresolvedArg` for `requires`)
  - `compiler/crates/proofoven-prover/src/assumption_resolve.rs:881-888` (`n >= 16.0` drops `< 16`-bit RSA moduli; `eval_numeric_str` ignores `env` / `const` declarations)
- **Observed vs. Expected:**
  1. `assuming RSA(8)` fails the `n >= 16.0` guard, leaving `modulus_bits = None`, so `estimator.rs` falls back to `GNFS(assumed N=3072)` = **nominal `132.0 b`** (`◌ PROOFED`) instead of `0.0 b ⚠ WEAK`.
  2. `const SMALL_N = 512; assuming RSA(SMALL_N)` cannot resolve `SMALL_N` via `eval_numeric_str`, falling back to **`132.0 b`** (`◌ PROOFED`) instead of **`57.2 b ⚠ WEAK`**.
  3. `assuming PRF(NaN)` (where `NaN` is never declared) hits `"NaN".parse::<f64>().is_ok() == true`, bypassing `E_PROVER_UNKNOWN_ASSUMPTION_ARG` and rating **`128.0 b ✓ MEETS TARGET`** (`◌ PROOFED`).
  4. `requires PRF(TotallyNonexistentArg)` skips `ResolutionIssueKind::UnresolvedArg` completely (`◌ PROOFED`, `rc=0`).
- **Minimal Repro:**
  ```oven
  level L2
  import std.assump.{RSA, PRF}
  const SMALL_N = 512
  game G0:
    return 0:128
  game G1:
    return 0:128

  theorem T_rsa_8
    assuming RSA(8)
    claim:   G0 ~=_c G1
    bound:   Adv(RSA(8))
  proof:
    G0 ~> G1 by egg | loss: 0

  theorem T_rsa_const_512
    assuming RSA(SMALL_N)
    claim:   G0 ~=_c G1
    bound:   Adv(RSA(SMALL_N))
  proof:
    G0 ~> G1 by egg | loss: 0

  theorem T_prf_nan
    assuming PRF(NaN)
    claim:   G0 ~=_c G1
    bound:   Adv(PRF(NaN))
  proof:
    G0 ~> G1 by egg | loss: 0
  ```
- **Command & Verbatim Output:**
  ```bash
  compiler/target/release/oven --format plain bake /tmp/po-r4-threat/a2_rsa_tiny.oven
  ```
  ```text
  [◌ PROOFED] T_rsa_8          claimed=`Adv(RSA(8))`        summed=`0`  (bound valid)
  [◌ PROOFED] T_rsa_const_512  claimed=`Adv(RSA(SMALL_N))`  summed=`0`  (bound valid)
  [◌ PROOFED] T_prf_nan        claimed=`Adv(PRF(NaN))`      summed=`0`  (bound valid)
  ...
   RSA(8)       GNFS(assumed N=3072)      132.0 / 0.0   0.0 b   132.0 / 0.0   conditional
   RSA(SMALL_N) GNFS(assumed N=3072)      132.0 / 0.0   0.0 b   132.0 / 0.0   conditional
   PRF(NaN)     GenericSymmetric/Grover   128.0 / 64.0  0.0 b   128.0 / 64.0  ✓ OK
  ```
- **Control (`RSA(16)` and literal `RSA(512)`, `oven estimate`, `rc=4`):**
  ```text
  == ProofOven Bit-Security Estimate [⚠ BURNT (WEAK)] ==
   RSA(16)    GNFS(16)    0.0 / 0.0    0.0 b   0.0 / 0.0    ⚠ WEAK
   RSA(512)   GNFS(512)   57.2 / 0.0   0.0 b   57.2 / 0.0   ⚠ WEAK
  ```

---

### `R4-IR-04` — `assumption_resolve.rs:resolve_assumptions` fails to split `|` disjunctions in theorem `assuming A | B`
- **Class:** `SOUND-FN`, `INCOMPLETE-SILENT` · **Severity:** `HIGH` · **Status:** **Confirmed (CLI)**
- **Location:**
  - `compiler/crates/proofoven-prover/src/assumption_resolve.rs:808-869`
  - `compiler/crates/proofoven-ir/src/assumptions.rs:288-328` (`parse_assumption_parts` slices from first `(` to last `)`)
- **Observed vs. Expected:**
  - Whereas `protocol_check.rs:212` splits `|` / `or` disjunctions via `assumption_atoms`, `assumption_resolve.rs` passes the whole disjunction `DDH(P256)|MLWE(256,2,3329,2)` to `parse_assumption_parts`. The parser slices from the first `(` to the last `)`, yielding the malformed single argument `'P256)|MLWE(256,2,3329,2'` and rejecting valid hybrid theorems as `◔ UNDERBAKED` (`rc=3`). (Distinct from `R2-UX-06`, which is in `adequacy.rs` Gate 4 on `by reduce (A | B)`.)
- **Minimal Repro & Verbatim Output:**
  ```oven
  theorem T_disj
    assuming DDH(P256) | MLWE(n = 256, k = 2, q = 3329, eta = 2)
    claim:   G0 ~=_c G1
    bound:   Adv(DDH(P256))
  proof:
    G0 ~> G1 by egg | loss: 0
  ```
  ```text
  [◔ UNDERBAKED] T_disj  claimed=`Adv(DDH(P256))`  summed=`0`  (bound valid)
  [E_PROVER_UNKNOWN_ASSUMPTION_ARG] (error · ◔ UNDERBAKED) theorem 'T_disj' assumes 'DDH(P256)|MLWE(256,2,3329,2)' whose argument 'P256)|MLWE(256,2,3329,2' does not resolve to a stdlib primitive, declared algebra/curve, or in-scope scheme/fn/stub/parameter
  ```
  - **Control:** `assuming DDH(P256)` alone resolves cleanly without `E_PROVER_UNKNOWN_ASSUMPTION_ARG`.

---

### `R4-IR-05` — `names.rs` legacy prefix detectors collide with valid user identifiers (`__mac_tag`, `__secret__key`), causing cross-module function hijacking and dropped exports
- **Class:** `SOUND-FP`, `FAIL-OPEN` · **Severity:** `HIGH` · **Status:** **Confirmed (CLI)**
- **Location:**
  - `compiler/crates/proofoven-ir/src/names.rs:317-327, 394-416` (`is_import_mangled`, `is_internal_name`, `strip_legacy_import_prefix`, `parse_legacy_scheme_name`)
  - `compiler/crates/proofoven-eval/src/eval.rs:8237-8271` (`prefix_module_defs` skips mangling whenever `is_import_mangled(k)` returns `true`)
- **Observed vs. Expected:**
  - `strip_legacy_import_prefix` treats ANY identifier starting with `__m<1+ hex digits>_<non-empty>` as already import-mangled — including completely ordinary user identifiers like `__mac_tag` (`"ac"` is valid hex!), `__m0_helper`, or `__mad_op`. Likewise `parse_legacy_scheme_name` matches `__secret__key` or `__state__init` (`__s<non-_>...__<tail>`).
  - Because `prefix_module_defs` checks `if !is_import_mangled(k)`, `n6_lib`'s `fn __mac_tag` is NOT mangled, is omitted from `n6_lib`'s exports, and collides with the importer's own `fn __mac_tag` — silently **hijacking `n6_lib.compute(5)` to call the importer's function (`6`) instead of `n6_lib`'s (`105`)**. Similarly, `n6_lib.__secret__key` disappears from `n6_lib`'s exported namespace (`field '__secret__key' not found on map`).
- **Minimal Repro:**
  - `n6_lib.oven`:
    ```oven
    level L0
    fn compute(x: Int) -> Int:
      return __mac_tag(x)

    fn __mac_tag(x: Int) -> Int:
      return x + 100

    fn __secret__key(x: Int) -> Int:
      return x + 200
    ```
  - `n6_main.oven`:
    ```oven
    level L0
    import n6_lib

    fn __mac_tag(x: Int) -> Int:
      return x + 1

    test "__mac_tag in imported module hijacked by local __mac_tag":
      assert(n6_lib.compute(5) == 105)

    test "__secret__key missing from n6_lib exports":
      assert(n6_lib.__secret__key(5) == 205)
    ```
- **Command & Verbatim Output:**
  ```bash
  compiler/target/release/oven --format plain test /tmp/po-r4-threat/n6_main.oven
  # exit code: 1
  ```
  ```text
  __mac_tag in imported module hijacked by local __mac_tag   ✗ FAIL   assertion failed (left: 6 == right: 105)
  __secret__key missing from n6_lib exports                  ✗ FAIL   field '__secret__key' not found on map
  ```
- **Control:** Renaming `__mac_tag` → `mac_tag` preserves isolation (`n6_lib.compute(5) == 105`) and exports normally.

---

### `R4-IR-06` — `threat.rs` accepts impossible/contradictory/overwritten thresholds, drops `Adaptive(threshold: k)`, and never enforces theorem-vs-protocol threat subsumption
- **Class:** `SOUND-FP`, `FAIL-OPEN` · **Severity:** `HIGH` · **Status:** **Confirmed (CLI)**
- **Location:**
  - `compiler/crates/proofoven-ir/src/threat.rs:731, 820-861, 983, 1029, 1145-1174, 1309-1347`
  - `compiler/crates/proofoven-ir/src/adequacy.rs:1901-1911` (theorems/lemmas call only `validate_threat_clause`, omitting the `n == 0 || t > n` and `mobile_threshold == 0` checks performed only on protocols at lines 2218–2300)
- **Observed vs. Expected:**
  1. `parse_t_of_n` accepts `5-of-2` and `1-of-0`, and `Mobile(threshold: 0)` is accepted by `parse_structured_threat`; because `adequacy.rs` checks these only on `Protocol`, **theorems and lemmas with `5-of-2`, `1-of-0`, or `Mobile(threshold: 0)` pass `oven check` (`rc=0`) and `oven bake` (`◌ PROOFED`, `rc=0`)**.
  2. Specifying two thresholds on a protocol (`malicious 99-of-1 (1-of-2, PPT)` or `Mobile(threshold: 99, threshold: 1)`) silently **overwrites** `parsed.threshold` / `parsed.mobile_threshold` with the second value, bypassing `E_ADEQ_THREAT_PARTY_COUNT`.
  3. `Adaptive(threshold: 999)` and `Adaptive(threshold: 0)` validate syntax at lines 825–854 and then discard the integer completely without storing or bounds-checking it.
  4. `check_contradictions` misses `classical (PPT) in QROM(H)` and `quantum (PPT)` (and the `in_models` loop accepts `in ROM(H) QROM(H)` without a comma).
  5. No pass compares a theorem's `threat` against the claimed protocol's `threat`: proving a `threat malicious static (1-of-2, PPT)` protocol under a downgraded `theorem ... threat semi-honest (1-of-2, PPT)` passes `oven check` (`✓ OK`, `0 error(s)`, `0 warning(s)`, `rc=0`).
- **Minimal Repro & Verbatim Output:**
  ```bash
  compiler/target/release/oven --format plain bake /tmp/po-r4-threat/t2_clean.oven
  # exit code: 0
  ```
  ```text
  == ProofOven Bake [◌ PROOFED [213ms]] ==
  Counts   5 proto(s), 3 theorem(s), 0 cipher/alg item(s), 0 open admit(s)
  Proof & Bound Chain
    [◌ PROOFED] T_impossible_5_of_2  claimed=`Adv(DDH(P256))`  summed=`0`  (bound valid)
    [◌ PROOFED] T_impossible_1_of_0  claimed=`Adv(DDH(P256))`  summed=`0`  (bound valid)
    [◌ PROOFED] T_mobile_zero        claimed=`Adv(DDH(P256))`  summed=`0`  (bound valid)
  ```
  (where the 5 accepted protocols are `P_overwrite` (`malicious 99-of-1 (1-of-2, PPT)`), `P_mobile_overwrite` (`Mobile(threshold: 99, threshold: 1)`), `P_adaptive_oob` (`Adaptive(threshold: 999)`), `P_classical_qrom` (`classical (PPT) in QROM(H)`), and `P_quantum_ppt` (`quantum (PPT)`).)
  - Threat-downgrade check (`P_Malicious` with `threat malicious static (1-of-2, PPT)` proved by `T_downgraded_threat` with `threat semi-honest (1-of-2, PPT)`):
    ```text
    == ProofOven Check [✓ OK] ==
    File    /tmp/po-r4-threat/t3_threat_downgrade.oven  (242.1ms)
    Digest  dfead927357ab6f1  ·  0 error(s), 0 warning(s)
    ```
- **Control (`protocol P_single_bad` with single `malicious (5-of-2, PPT)`, `rc=3`):**
  ```text
  [E_ADEQ_THREAT_PARTY_COUNT] (error · ◔ UNDERBAKED) protocol 'P_single_bad' has invalid corruption threshold `5-of-2` in threat 'malicious (5-of-2, PPT)' (requires n >= 1 and t <= n)
  ```

---

### `R4-IR-07` — Free-form `threat ... label "..."` poisons raw-text threat scanners, falsely burning valid classical and post-quantum theorems
- **Class:** `SOUND-FN`, `MAPPING-WRONG` · **Severity:** `HIGH` · **Status:** **Confirmed (CLI)**
- **Location:**
  - `compiler/crates/proofoven-ir/src/threat.rs:344-360` (parses `label "..."` into `ParsedThreat.label`)
  - `compiler/crates/proofoven-prover/src/prover.rs:7609-7615` (`is_quantum_threat_text` does `low.contains("quantum")` over the raw threat string)
  - `compiler/crates/proofoven-ir/src/adequacy.rs:490-505, 626-643` (`has_classical_rom_text` scans raw string for `ROM`)
  - `compiler/crates/proofoven-syntax/src/ast.rs:592-645` (`parse_threat_models` scans raw string for `AGM(...)`/`GGM(...)`/`ROM(...)`)
  - `compiler/crates/proofoven-lean-bridge/src/certcheck_bridge.rs:570-585` (`is_quantum_threat_item` raw substring scan)
- **Observed vs. Expected:**
  - `threat.rs` explicitly supports free-form annotations via `label "..."`, yet all downstream security gates bypass `ParsedThreat` and substring-scan the raw `threat` text including inside the quoted label.
- **Minimal Repros & Verbatim Outputs:**
  1. `threat malicious (PPT) label "non-quantum classical model"` with `assuming DDH(P256)` (`oven bake`, **`rc=5`**):
     ```text
     == ProofOven Bake — Burnt Forensics [🔥 BURNT [267ms]] ==
     Provable: 0.0 b  ·  Target: 128.0 b  ·  Bottleneck: DDH(P256)
     [E_ADEQ_QUANTUM_BROKEN_ASSUMP] (error · 🔥 BURNT) theorem 'T_classical_with_nonquantum_label' relies on classical assumption 'DDH(P256)' under a quantum / QPT threat model (broken in polynomial time by Shor's algorithm: 0.0 b quantum security)
     ```
  2. `threat malicious (QPT) in QROM(H) label "replaces classical ROM"` (`oven bake`, **`rc=3`**):
     ```text
     [E_ADEQ_QUANTUM_RO_MISMATCH] (error · ◔ UNDERBAKED) theorem 'T_qrom_with_rom_in_label' uses classical ROM under a quantum/QPT threat model
     ```
  3. `threat malicious (QPT) in QROM(H) label "no AGM(G) needed"` with `assuming MLWE(...)` (`oven bake`, **`rc=5`**):
     ```text
     [E_ADEQ_QUANTUM_BROKEN_ASSUMP] (error · 🔥 BURNT) theorem 'T_qpt_with_agm_in_label' uses classical group model `AGM(G)` under a quantum / QPT threat model
     ```
- **Control:** Removing the `label "..."` clause makes all three pass their respective adequacy gates cleanly.

---

### `R4-IR-08` — Five static validation bypasses in `protocol_check.rs` (`requires` boolean bypass, `fn`-param leak into `assuming`, lax oracle-model checks, duplicate scenario parties, contradictory stub constraints)
- **Class:** `FAIL-OPEN`, `INCOMPLETE-SILENT` · **Severity:** `MED` · **Status:** **Confirmed (CLI)**
- **Location:**
  - `compiler/crates/proofoven-ir/src/protocol_check.rs:48-137` (`ScopeIndex::collect` dumps every unrelated `fn`'s parameter names into flat `declared_names`)
  - `compiler/crates/proofoven-ir/src/protocol_check.rs:226-260` (`is_precondition_expr` skips assumption checking for `BinOp::And`/`Or` and `UnaryOp::Not`)
  - `compiler/crates/proofoven-ir/src/protocol_check.rs:306-352` (`check_oracle_model` ignores `Expr::Field` receiver, permits empty `""` tag, leaves `AGM`/`GGM` args unchecked)
  - `compiler/crates/proofoven-ir/src/protocol_check.rs:770-859` (`check_scenario_clauses` lacks duplicate-party check)
  - `compiler/crates/proofoven-ir/src/protocol_check.rs:864-944` (`check_stub_constraints` ignores `properties ∩ forbid != ∅` and `min_bits: classical 0`)
- **Minimal Repro:**
  ```oven
  level L2
  import std.assump.DDH

  fn unrelated_helper(bogus_arg: Int) -> Int:
    return bogus_arg

  protocol P_BadHeader
    requires NonExistentGarbage and FakeThing, not AnotherFake
    assuming DDH(bogus_arg)
    oracles  H1: totally_fake.ROM("tag"), H2: RandomOracle(""), G1: AGM(12345)
    parties: A, B
  :
    round 1:
      A -> B: 1

  scenario "dup party" for P_BadHeader:
    parties: A honest, A semi-honest

  stub ContradictoryStub:
    properties: [AEAD]
    forbid: [AEAD]
    min_bits: classical 0
  ```
- **Command & Verbatim Output:**
  ```bash
  compiler/target/release/oven --format plain check /tmp/po-r4-threat/p1_clean.oven
  # exit code: 0 (0 error(s), 1 warning(s) for deprecated ROM only)
  ```
- **Control (`requires NonExistentGarbage` without `and`/`not`, `assuming DDH(truly_unknown_arg)`, `rc=3`):**
  ```text
  [E_PROVER_UNKNOWN_ASSUMPTION] protocol 'P_Ctrl' requires unknown capability or assumption 'NonExistentGarbage'
  [E_PROVER_UNKNOWN_ASSUMPTION_ARG] protocol 'P_Ctrl' assumes `DDH(truly_unknown_arg)` with unresolved assumption argument 'truly_unknown_arg'
  ```

---

### `R4-IR-09` — `stdlib_api.rs` static/runtime arity bypasses, silent runtime dropping of positional & extra args on `PreferredKeyFirst` aliases, and `AliasKind::Global` suffix false positives
- **Class:** `FAIL-OPEN`, `DRIFT` · **Severity:** `HIGH` · **Status:** **Confirmed (CLI)**
- **Location:**
  - `compiler/crates/proofoven-ir/src/stdlib_api.rs:252-320, 605-623`
  - `compiler/crates/proofoven-ir/src/typecheck.rs:12392-12415, 12613-12616`
  - `compiler/crates/proofoven-eval/src/stdlib/mod.rs:1665-1755` (`resolve_alias_canonical`, `normalize_stdlib_arg_order`)
- **Observed vs. Expected:**
  1. `typecheck.rs:12613` only runs `check_stdlib_named_arity` when `args.iter().any(|a| a.name.is_some())`, so pure-positional wrong-arity calls on all `PreferredKeyFirst` APIs (`AES_GCM.encrypt(k)`, `ChaCha20.encrypt(k)`, `Ascon.encrypt(k)`, `HMAC_SHA256(k)`, 7-arg `AES_GCM.encrypt(...)`) pass `oven check` with **`✓ OK` (`0 error(s)`, `rc=0`)**.
  2. `lookup_stdlib_arg_order_for_path` does not resolve deprecated aliases (`std.crypto.HMAC_SHA256`, `Ascon.seal`), so `Ascon.seal(bogus = k)` and `std.crypto.HMAC_SHA256(k1, m, 999, 888, key = k2)` bypass static `E_TYPE_ARITY_MISMATCH` (`oven check`, `rc=0`).
  3. At runtime, `resolve_alias_canonical` maps `std.crypto.HMAC_SHA256` → `HMAC_SHA256` and invokes `normalize_stdlib_arg_order`, which loops `0..spec.params.len()` taking `resolved.remove(param)` first without checking `pos_args.len()` or positional/named collisions. Thus **`std.crypto.HMAC_SHA256(k1, m, 999, 888, key = k2)` passes BOTH `oven check` (`rc=0`) AND `oven test` (`✓ PASS`)**, silently dropping `k1`, `999`, and `888` and computing `HMAC_SHA256(key = k2, msg = m)`! Meanwhile `std.crypto.HMAC_SHA256(m, key = k2)` passes `oven check` (`rc=0`) and fails at runtime with `missing required argument msg`.
  4. `lookup_deprecated_alias_path` applies `path.ends_with(&format!(".{}", alias.alias))` indiscriminately to `AliasKind::Global` entries (`append`, `diff`, `entropy`, `ROM`, ...), emitting false `W_DEPRECATED_ATTR` on `std.list.append(xs, 1)` and `totally_fake.ROM("tag")`.
- **Minimal Repro & Verbatim Output:**
  - Static positional arity bypass (`s4_arity.oven`):
    ```oven
    level L1
    import std.crypto.{AES_GCM, ChaCha20, Ascon}
    fn bad_pos_arities(k: Bytes):
      a = AES_GCM.encrypt(k)
      b = ChaCha20.encrypt(k)
      c = Ascon.encrypt(k)
      d = HMAC_SHA256(k)
      e = AES_GCM.encrypt(k, k, k, k, k, k, k)
      return (a, b, c, d, e)
    ```
    ```text
    == ProofOven Check [✓ OK] ==   (0 error(s), 0 warning(s), exit code: 0)
    ```
  - Static + runtime silent arg drop (`s2_runtime.oven`):
    ```oven
    test "std.crypto.HMAC_SHA256 silently drops pos key and extra args":
      k1 = Hex("000102030405060708090a0b0c0d0e0f")
      k2 = Hex("101112131415161718191a1b1c1d1e1f")
      m  = Hex("616263")
      h_mixed = std.crypto.HMAC_SHA256(k1, m, 999, 888, key = k2)
      h_k2    = HMAC_SHA256(key = k2, msg = m)
      assert(h_mixed == h_k2, "mixed silently dropped k1 and extras")
    ```
    ```text
    oven check: 0 error(s) (exit code: 0)
    oven test : std.crypto.HMAC_SHA256 silently drops pos key and extra args   ✓ PASS
    ```
- **Control:** Calling canonical `HMAC_SHA256(k1, m, 999, 888, key = k2)` (without `std.crypto.`) is rejected statically with `E_TYPE_ARITY_MISMATCH: call to HMAC_SHA256 supplies too many positional arguments (expected at most 2)` (`rc=1`).

---

## 3. Clean Invariants & Convergence Assessment Per File

| File | LOC | New Findings | Clean Invariants Verified | Convergence Assessment |
|---|---:|---|---|---|
| `proofoven-syntax/src/keywords.rs` | 401 | **0** | `scripts/sync_keywords.py --check` passes (`rc=0`: 26 hard, 32 decl, 75 contextual, 9 operator words, 8 scheme kinds across lexer, 4 editor highlighters, and `keyword-reference.ts`); exact 1:1 bijection between `DECLARATION_KEYWORDS` and `parser::parse_top_decl`; all **75/75** `CONTEXTUAL_KEYWORDS` verified live as both local variable names and function parameter names (`0` failures). | **CONVERGED / CLEAN.** No genuine bugs found in `keywords.rs`. |
| `proofoven-ir/src/names.rs` | 417 | **1** (`R4-IR-05`) | Canonical `__q__` (`QualifiedName::internal_name` / `parse_internal`) and `__qi__` (`mangle_imported` / `parse_imported`) length-prefixed encodings are injective, reject leading zeros, truncated UTF-8 boundaries, duplicate/out-of-order segments, and trailing bytes. | **CONVERGED.** Only defect is the legacy unreserved-prefix collision (`__m<hex>_`, `__s...__`) with user identifiers. |
| `proofoven-ir/src/stdlib_api.rs` | 623 | **1** (`R4-IR-09`) | Core `STDLIB_ARG_ORDER_SPECS` parameter names/aliases and `AmbiguousPositional` rejection on direct canonical calls work as documented; `STDLIB_ALIASES` table is centralized. | **CONVERGED.** Residual defects are the alias/positional arity & runtime normalization gaps (`R4-IR-09`) plus already-tracked `R2-UX-03`. |
| `proofoven-ir/src/protocol_check.rs` | 944 | **1** (`R4-IR-08`) | Duplicate party/oracle detection, `deliver`/`leak` prohibition in protocols, `channels:` rejection, unknown stub `CapTag`/`ViewTrait`/`ThreatLevel` checks, and `protocol` `assuming` `\|`-splitting all work cleanly (and `adequacy.rs` catches nonexistent scenario targets). | **CONVERGED.** Remaining gaps are the 5 bounded header checks in `R4-IR-08` (plus already-tracked zero-leakage functionality gap in `deep_syntax_ir.md`). |
| `proofoven-ir/src/threat.rs` | 1,521 | **2** (`R4-IR-06`, `R4-IR-07`) | Typo detection + Levenshtein `did_you_mean`, basic mode contradictions (`semi-honest` vs `malicious`/`byzantine`/`covert`, `concurrent` vs `sequential`, `static` vs `adaptive`), balanced-paren/quote lexing, and protocol single `t-of-n` bounds check work cleanly. | **NEEDS REMEDIATION BEFORE CONVERGENCE.** Downstream consumers must switch from raw-text scanning to `ParsedThreat`, `threat.rs` must enforce threshold invariants & reject duplicate overwrites, and a real `threat_subsumes` check is missing. |
| `proofoven-prover/src/assumption_resolve.rs` | 934 | **4** (`R4-IR-01`..`04`) | Direct stdlib primitive lookup, curve lookup, basic `secparam` numeric env, and single-file direct `worst_weak_dep` / literal `Bits(16)` capping work as intended. | **NEEDS REMEDIATION BEFORE CONVERGENCE.** Highest bug density in this batch (2 CRITICAL + 2 HIGH): `TopDecl::Const` omission, `callee_root` path truncation, `compute_scheme_keyspace` shadowing, `RSA(<16)`/`NaN`, and `\|` disjunction handling. |
