# Round-5 Core Convergence Audit #4: Core Attack / Bake / Roast / Test / Estimate Verdict & Error Contract

- **Phase / Track:** Spec 17 Phase A — Round-5 Core Convergence Subagent #4 (`Core Attack / Bake / Roast / Test / Estimate Verdict & Error Contract Audit`)
- **Scope:** Core CLI verdict/diagnostic contract & scheme auto-property/forgery probes in `compiler/crates/proofoven-cli/src/{bake,roast,compile,estimate,scheme_correct,common}.rs`, `compiler/crates/proofoven-eval/src/runner.rs`, `compiler/crates/proofoven-ir/src/{diag,attrs,schemes}.rs`, and `compiler/crates/proofoven-cryptanalysis/src/proto_falsify.rs`.
- **Binary Tested:** Prebuilt `compiler/target/release/oven --format plain` (and `--format json` for JSON/exit-code contract checks); zero `cargo build`, `cargo test`, or `lake build` invocations.
- **Deduplication:** Cross-checked against `specs/17-verified-reliability/reports/gate-G-A.md` (§4), `specs/17-verified-reliability/exploration/gaps.md`, `deep_cryptanalysis_aux.md`, `r2_cryptographer_workflows.md`, `r2_compiler_lsp_kitchen.md`, `r3_targeted_trails.md`, `r3_bake_bridge_parity.md`, `r4_targeted_oven_keys.md`, `r4_cli_surfaces.md`, and `r4_threat_names_resolve.md`. Excluded already-logged items: `S17-A-01..12`, residual `VD-03`/`VD-04` (`bake.rs:4219-4220, 4299, 4558-4566`), `CI-23`/`D-16` (`bake.rs:4293` ignoring `--seed os` on scheme auto-properties), `DEEP-SYN-01` (decoy `scheme MD5:` / comment allow), `DEEP-SYN-12` (`oven check` static `FakeAEAD` contract), `DEEP-AUX-01..16`, `R2-UX-01..12`, and `R4-CA-01..09`. All 7 findings below (`R5-VRD-01`..`R5-VRD-07`) are **genuinely new and empirically confirmed**.

---

## 1. Summary Table of New Findings (`R5-VRD-01`..`R5-VRD-07`)

| ID | Class (§6 Rubric) | Severity | One-Line Summary | Confirmation |
|---|---|---|---|---|
| `R5-VRD-01` | `FAIL-OPEN`, `SOUND-FP` | **CRITICAL** | `inject_legacy_primitive_protocol_witnesses` (`bake.rs:1505-1507`) returns immediately when `ir.proto_items.is_empty()`, bypassing `E_BROKEN_PRIMITIVE` and `E_LEGACY_PRIMITIVE_WEAK` on **all** non-protocol `.oven` files (`scheme`, `fn`, `game`, `theorem`): files importing/calling `MD5`, `RC4`, and `DES` bake **`✓ BAKED` (`rc=0`) even under `L3 --strict`** (whereas adding a 1-line dummy `protocol` burns the identical file with `rc=5`). | **Confirmed (CLI)** |
| `R5-VRD-02` | `SOUND-FP`, `INCOMPLETE-SILENT` | **CRITICAL** | Scheme auto-properties (`runner.rs`) and L1 cipher probes (`proto_falsify.rs:2725-2745`) perform **zero** negative/forgery/tampering/collision/key-independence checks across all 7 scheme kinds (`AEAD`, `MAC`, `Sig`, `KEM`, `Hash`, `PKE`, `SymEnc`): AAD/nonce-ignoring `AEAD`, `verify -> true` / 50%-forging `MAC`/`Sig`, constant-`0:256` `KEM`/`Hash`, 1-bit-randomness `SymEnc`, and plaintext-returning `(r, m)` `SymEnc`/`PKE` all pass `oven test` (`✓ 1 PASSED`), `oven attack` (`NO WITNESS`), and `oven bake` (`◌ PROOFED` at L2 / `✓ BAKED --strict` at L3 — including `CoreV3Correct` proving bare-XOR AAD-ignoring `AEAD` as `✓ proved`). | **Confirmed (CLI)** |
| `R5-VRD-03` | `FAIL-OPEN`, `SOUND-FP` | **HIGH** | Four `oven bake` test/round-trip enforcement bypasses: (a) `oven bake` never runs inline `test`/`property` blocks (`test: assert(false)` bakes `✓ BAKED`, `rc=0` even under `L3 --strict`); (b) `level L0` skips scheme auto-properties (`bake.rs:4262`), awarding `◌ PROOFED` (`rc=0`) to broken `decrypt = 0`; (c) `@no_auto_test` on broken `MAC`/`Sig`/`KEM`/`PKE`/`Hash` bypasses round-trip falsification even at `L3 --strict`; (d) `@correctness(delta = 1)` / `delta = 100` / `delta = 999 / 1000` (`attrs.rs:1711` omits `< 1`, `runner.rs:641` clamps to `1.0`) lets **100%-failing schemes** pass both `oven test` and `oven bake --strict` (`✓ BAKED`, `rc=0`), and `bake` ignores `ProofOven.kitchen` `property_trials = 1000` (causing `delta = 99 / 100` to fail `oven test` yet pass `oven bake --strict`). | **Confirmed (CLI)** |
| `R5-VRD-04` | `FAIL-OPEN`, `UNCERTAINTY-HIDDEN` | **HIGH** | `OvenVerdict::Baked.exit_code(strict=true) == 0` awards **`✓ BAKED` (`rc=0`) even under `--strict`** when a passing V3 theorem coexists with `W_BROKEN_PRIMITIVE` (MD5), `W_SMALL_KEYSPACE` (32-bit key), `W_HEURISTIC_FINDING` (Weak Fiat–Shamir), `W_ATTACK_OUTSIDE_THREAT_MODEL` (3-round Feistel CCA), and `W_UNCLAIMED_ATTACK_FOUND`; additionally, `bake.rs:2686` leaves `Epistemic Horizon Receipt` stuck at `Status : ATTACK FOUND & RE-EXECUTED WITHIN MODEL` alongside `Stage 2: 0 verified attack witnesses` and `✓ BAKED`. | **Confirmed (CLI)** |
| `R5-VRD-05` | `FAIL-OPEN`, `UNCERTAINTY-HIDDEN` | **HIGH** | `oven test` (`roast.rs:1699, 1738`) exits **`0`** with JSON `"ok": true` when statistical tests are `INCONCLUSIVE` (`failed == 0`, `inconclusive == 1`, `passed == 0`); and both `oven test` (`runner.rs:28`) and `oven bake` (`bake.rs:4272`) silently discard `_untestable_notes` (`W_SCHEME_ROUNDTRIP_UNTESTABLE`) for every untestable scheme. | **Confirmed (CLI)** |
| `R5-VRD-06` | `DRIFT`, `FAIL-OPEN` | **MED** | Subcommand validation contract split: invalid `detector` / `attack_model` plugin schemas (`tests/audit/audit-7/sev.oven`, `noplugin_layer.oven`) fail `oven bake` and `oven attack` as `✗ RAW` (`rc=1`, `E_PLUGIN_INVALID_SCHEMA`), yet silently pass `oven check` (`✓ OK`, `rc=0`), `oven test` (`rc=0`), `oven roast` (`rc=0`), and `oven estimate` (`✓ MEETS TARGET`, `rc=0`). | **Confirmed (CLI)** |
| `R5-VRD-07` | `DRIFT`, `INCOMPLETE-SILENT` | **MED** | `oven attack` `--seed` contract gaps: while L1 cipher probes (`BRK-19`/`BRK-21`) honor `--seed 42` deterministically and use distinct OS entropy without `--seed`, Mode-B `oven attack --target` (`emit_concrete_attack`, `bake.rs:5971`) validates `--seed` at CLI entry yet never forwards it to `audit_targets` (`targeted.rs:2431` hardcodes seeds `1..=32`) and omits `seed`/`seed_source` from JSON; `BRK-25`/`BRK-20` traces omit sampled inputs across distinct OS-entropy runs. | **Confirmed (CLI)** |

**Totals:** `7` genuinely new confirmed findings — **`2 CRITICAL`**, **`3 HIGH`**, **`2 MED`**, **`0 LOW`** (`0 (read-only)`).

---

## 2. Detailed Findings (§6 Format)

---

### `R5-VRD-01` — `inject_legacy_primitive_protocol_witnesses` Skips All Non-Protocol Files (`ir.proto_items.is_empty()`), Letting `MD5`/`RC4`/`DES` Bake `✓ BAKED` Even Under `L3 --strict`

- **Class:** `FAIL-OPEN`, `SOUND-FP` · **Severity:** **CRITICAL** · **Status:** **Confirmed (CLI)**
- **Location:** `compiler/crates/proofoven-cli/src/bake.rs:1500-1508`
  ```rust
  pub(crate) fn inject_legacy_primitive_protocol_witnesses(
      ast: &proofoven_syntax::SourceFile,
      ir: &proofoven_ir::TypedIr,
      analysis: &mut AnalysisReport,
      strict: bool,
  ) {
      if ir.proto_items.is_empty() {
          return;
      }
  ```
- **Observed vs. Expected & Ground Truth:** Spec 16 SC-01..03 and `claim_gated_bake_tests.rs` state that broken primitives (`MD5`, `SHA1`, `RC4`, `DES`, `AES_ECB`, `TextbookRSA`) burn with `E_BROKEN_PRIMITIVE` (`🔥 BURNT`, `rc=5`) when used in security-critical roles, and non-critical broken hash usage escalates to `E_BROKEN_PRIMITIVE` under `--strict`. Because line 1506 exits immediately whenever `ir.proto_items.is_empty()`, **every `.oven` file without a `protocol` block** (schemes, standalone ciphers, game-hop proofs, and V3 L3 theorem modules) completely bypasses `E_BROKEN_PRIMITIVE` and `E_LEGACY_PRIMITIVE_WEAK`! Such files receive only non-burning `W_BROKEN_PRIMITIVE` warnings from static analysis and bake **`✓ BAKED` (`rc=0`) even under `--strict`** (at L3) or `◌ PROOFED` (`rc=0`) at L2.
- **Minimal Repro:**
  Take `tests/phase11_slice1/elgamal_ind_cpa_v3.oven`, add `import std.legacy.MD5`, `import std.legacy.RC4`, `import std.legacy.DES`, plus:
  ```oven
  scheme Md5Mac is MAC:
    fn keygen() -> Bits(128):
      k <-$ Bits(128)
      return k
    fn tag(k: Bits(128), m: Bytes) -> Bits(128):
      return MD5(k || m)
    fn verify(k: Bits(128), m: Bytes, t: Bits(128)) -> Bool:
      return t == MD5(k || m)

  fn encrypt_with_rc4(k: Bytes, pt: Bytes) -> Bytes:
    return RC4.encrypt(k, pt)

  fn encrypt_with_des(k: Bytes, pt: Bytes) -> Bytes:
    return DES.encrypt(k, pt)
  ```
- **Command & Verbatim Output:**
  ```text
  $ compiler/target/release/oven --format plain bake --no-lean --strict <broken_md5_rc4_no_proto.oven>
  == ProofOven Bake [✓ BAKED [340ms]] ==
  ...
  [W_BROKEN_PRIMITIVE] (warning · ✓ BAKED) broken/toy primitive `MD5` ...
  [W_BROKEN_PRIMITIVE] (warning · ✓ BAKED) broken/toy primitive `RC4` ...
  [W_BROKEN_PRIMITIVE] (warning · ✓ BAKED) broken/toy primitive `DES` ...
  EXIT=0
  ```
  Similarly, an L2 file containing `import std.legacy.MD5` and `scheme Md5Hash is Hash: fn hash(m: Bytes) -> Bits(128): return MD5(m)` with a trivial theorem bakes `== ProofOven Bake [◌ PROOFED [287ms]] ==` (`EXIT=0`).
- **Control:** Appending a 4-line unrelated dummy `protocol DummyProto: parties: Alice, Bob; round 1: Alice -> Bob: 1` to the exact same file causes `ir.proto_items` to be non-empty, immediately flipping both default and `--strict` bake to:
  ```text
  $ compiler/target/release/oven --format plain bake --no-lean <broken_md5_rc4_with_proto.oven>
  == ProofOven Bake — Burnt Forensics [🔥 BURNT [251ms]] ==
  ... [E_BROKEN_PRIMITIVE], [LEG-DES], [LEG-MD5], [LEG-RC4]
  EXIT=5
  ```
- **Family Search:** Affects all 16 `PrimitiveStatus::Broken` primitives (`MD5`, `SHA1`, `DES`, `DoubleDES`, `RC4`, `AES_ECB`, `TextbookRSA`, `CRC32`, classical ciphers) and all 3 `PrimitiveStatus::Legacy` primitives (`CBC_MAC`, `TripleDES`, `AES_CBC_NoMAC`) whenever `ir.proto_items.is_empty()`.
- **Proposed General Fix:** Remove the `if ir.proto_items.is_empty() { return; }` early return and apply the same security-critical / `--strict` legacy-primitive policy uniformly to `scheme`, `fn`, `game`, and `theorem` declarations as well as `protocol` declarations.

---

### `R5-VRD-02` — Zero Negative / Forgery / Tampering / Collision Probes Across All 7 Scheme Kinds (`runner.rs` & `proto_falsify.rs`), Plus `CoreV3Correct` Proving AAD-Ignoring `is AEAD` as `✓ BAKED --strict`

- **Class:** `SOUND-FP`, `INCOMPLETE-SILENT` · **Severity:** **CRITICAL** · **Status:** **Confirmed (CLI)**
- **Locations:**
  - `compiler/crates/proofoven-eval/src/runner.rs:956-1208` (`run_scheme_trial` only checks positive round-trip/consistency for every `SchemeKind`: `decrypt(encrypt(m)) == m`, `decaps(sk, ct) == ss`, `verify(pk, m, sign(sk, m)) == true`, `verify(k, m, tag(k, m)) == true`, `hash(m) == hash(m)`)
  - `compiler/crates/proofoven-ir/src/schemes.rs:124-137` (`SchemeKind::parse("AEAD")` collapses to `SchemeKind::SymEnc`, discarding AEAD semantics before `runner.rs` and `scheme_correct.rs`)
  - `compiler/crates/proofoven-cryptanalysis/src/proto_falsify.rs:2725-2745` (explicitly skips every scheme whose kind is not `SymEnc | BlockCipher`, and skips `keygen`, `encapsulate`, `decapsulate`, `sign`, `verify`, `tag`, `hash`, `encode`, `decode`)
  - `compiler/crates/proofoven-cli/src/scheme_correct.rs:124-131` (at L3, `CoreV3Correct` checks `decrypt(encrypt(m)) == m` for `SymEnc`/`AEAD` without verifying AAD/nonce/tag authentication, and skips `PKE`/`KEM`/`MAC`/`Sig`/`Hash` entirely)
- **Observed vs. Expected & Ground Truth:**
  Every cryptographic scheme kind has fundamental negative sanity properties that are cheaply falsifiable by concrete re-execution:
  1. **`is AEAD`** must reject tampered AAD, tampered ciphertext/tag, and mismatched nonces. A scheme `SilentAeadNoAad` that binds `aad` to `len(aad)` (avoiding `W_SCHEME_UNUSED_PARAM`) and passes constant `hex"00"` to `AES_GCM` passes `check` (`✓ OK`, 0 warnings), `test` (`✓ 1 PASSED`), `attack` (`NO WITNESS`), and `bake` (`◌ PROOFED`, `rc=0`). Worse, at **`level L3 --strict`**, an `is AEAD` scheme doing bare `encrypt(k, nonce, aad, m) = m xor k; decrypt(k, nonce, aad, c) = c xor k` (ignoring `aad`, ignoring `nonce`, zero authentication) passes `oven test`, gets **`BrokenAeadNoAad_correct ✓ proved (proof=xor_scalar)`** from `CoreV3Correct`, and bakes **`✓ BAKED` (`rc=0`)**!
  2. **`is MAC`** must reject forged/random tags, wrong keys, and tags moved to a different message `m2 != m1`. Schemes where `verify` always returns `true`, ignores `m`, ignores `k`, or accepts 50% of arbitrary forged tags (`(t[0] % 2) == 0`) all pass `check`, `test` (`✓ 1 PASSED`), `attack` (`NO WITNESS`), and `bake` (`◌ PROOFED` at L2 / `✓ BAKED --strict` at L3, `rc=0`).
  3. **`is Sig`** must reject forged signatures, tags moved to `m2 != m1`, and signatures verified under an independent `pk2 != pk`. Schemes where `verify` always returns `true` or checks only `sig == 0:256` (ignoring `m` and `pk`) pass `check`, `test`, `attack`, and `bake` (`✓ BAKED --strict` at L3, `rc=0`).
  4. **`is KEM`** must produce non-constant shared secrets that depend on `pk`/`sk`/`ct` (and fail decapsulation under independent `sk2` or tampered `ct`). A KEM returning `(ct, 0:256)` and `decaps -> 0:256` passes `check`, `test`, `attack`, and `bake` (`✓ BAKED --strict` at L3, `rc=0`).
  5. **`is Hash`** must be non-constant (`hash(m1) != hash(m2)` for distinct messages). `fn hash(m: Bytes) -> Bits(256): return 0:256` passes `check` (`✓ OK`, 0 warnings), `test` (`✓ 1 PASSED`), `attack` (`NO WITNESS`), and `bake` (`◌ PROOFED` / `✓ BAKED --strict`, `rc=0`).
  6. **`is SymEnc`** with 1-bit randomness (`r <-$ Bool; iv = if r then 0:128 else 1:128; return (r, m xor AES128.encrypt(k, iv))`, 50% nonce collision -> trivial 3-query CPA break!) passes `check` (`✓ OK`, 0 warnings), `test` (`✓ 1 PASSED`), `attack` (`NO WITNESS`), and `bake` (`◌ PROOFED`, `rc=0`). A randomized plaintext-leaking `encrypt(k, m) = (r, m)` (`r <-$ Bool`) likewise passes `check`, `test`, `attack`, and `bake` (`◌ PROOFED`, `rc=0`). Even `encrypt(k, m) = k` (literally returning the secret key as ciphertext!) receives `NO WITNESS` (`rc=0`) from `oven attack` (caught only by round-trip in `test`/`bake`).
  7. **`is PKE`** returning `(r, m)` (`r <-$ Bool`, plaintext verbatim!) passes `check`, `test`, `attack`, and `bake` (`◌ PROOFED` at L2 / `✓ BAKED --strict` at L3, `rc=0`).
- **Minimal Repros & Verbatim Outputs:**
  - *Repro A (`SilentAeadNoAad`, L2, 0 warnings):*
    ```oven
    level L2
    import std.crypto.AES_GCM
    import std.notions.IND_CCA2

    scheme SilentAeadNoAad is AEAD:
      fn keygen() -> Bits(128):
        k <-$ Bits(128)
        return k
      fn encrypt(k: Bits(128), nonce: Bits(96), aad: Bytes, m: Bytes) -> (Bytes, Bytes):
        _unused = len(aad)
        return AES_GCM.encrypt(k, nonce, hex"00", m)
      fn decrypt(k: Bits(128), nonce: Bits(96), aad: Bytes, ct: Bytes, tag: Bytes) -> Bytes:
        _unused = len(aad)
        return AES_GCM.decrypt(k, nonce, hex"00", ct, tag)

    game G0:
      return 0:128
    game G1:
      return 0:128
    theorem aead_sec
      claim: SilentAeadNoAad is IND_CCA2
      bound: 0
    proof:
      G0 ~> G1 by egg | loss: 0
    ```
    Output across all 4 core commands:
    ```text
    oven --format plain check  <SilentAeadNoAad.oven> -> rc=0 | ✓ OK (0 warnings)
    oven --format plain test   <SilentAeadNoAad.oven> -> rc=0 | ✓ 1 PASSED
    oven --format plain attack <SilentAeadNoAad.oven> -> rc=0 | NO WITNESS [276ms]
    oven --format plain bake --no-lean <SilentAeadNoAad.oven> -> rc=0 | ◌ PROOFED [322ms]
    ```
  - *Repro B (`BrokenAeadNoAad` bare XOR alongside `tests/phase11_slice1/elgamal_ind_cpa_v3.oven`, L3 `--strict`):*
    ```text
    $ compiler/target/release/oven --format plain bake --no-lean --strict <l3_aead_ignore_aad_baked.oven>
    == ProofOven Bake [✓ BAKED [243ms]] ==
      Phase 11 Step 7 — L3 Scheme Correctness (CoreV3Correct)
        BrokenAeadNoAad_correct  ✓ proved  (scheme `BrokenAeadNoAad`, proof=xor_scalar)
    EXIT=0
    ```
  - *Control:* Breaking positive round-trip (`decrypt` returns `0:128`) immediately triggers `E_SCHEME_ROUNDTRIP_FAILED` in `oven test` (`rc=1`) and `oven bake` at L1+ (`🔥 BURNT`, `rc=5`), confirming the runner executes the scheme but never runs negative security/tampering probes.
- **Proposed General Fix:** Preserve `is_aead` through `SchemeInfo` into `runner.rs` and `proto_falsify.rs`. Add concrete negative/falsification probes for all 7 kinds:
  - `AEAD`: tamper `aad`, tamper `ct`/`tag`, tamper `nonce` — decryption must fail/reject (`BRK-AEAD-TAMPER`).
  - `MAC` / `Sig`: probe random tag/sig, cross-message `m2 != m1`, and wrong key `k2 != k` / `pk2 != pk` — verification must return `false` (`BRK-MAC-FORGE` / `BRK-SIG-FORGE`).
  - `KEM`: probe independent `sk2` decapsulation, tampered `ct`, and shared-secret distinctness across fresh encapsulations (`BRK-KEM-CONST`).
  - `Hash`: probe distinct inputs `m1 != m2` (`hash(m1) != hash(m2)`) (`BRK-HASH-CONST`).
  - `SymEnc` / `PKE`: run randomized CPA collision/distinguishing probes (checking for ciphertext/nonce collisions across repeated encryptions of `m`, plaintext inclusion/leakage in tuple outputs, and key-equality leakage `ct == k`).

---

### `R5-VRD-03` — `oven bake` Ignores Failing `test` Blocks (`assert(false)`), Skips Round-Trip Checks at `L0`, and Allows `@no_auto_test` & `@correctness(delta >= 1)` to Pass 100%-Failing Schemes as `✓ BAKED --strict`

- **Class:** `FAIL-OPEN`, `SOUND-FP` · **Severity:** **HIGH** · **Status:** **Confirmed (CLI)**
- **Locations:**
  - `compiler/crates/proofoven-cli/src/bake.rs:4259-4355` (`cmd_bake` never invokes `proofoven_eval::runner::execute_tests`; gates `execute_scheme_auto_properties` behind `if eff_level >= Level::L1`; constructs `EvalOptions::default()` with `default_property_trials = None` → 256 instead of reading `ProofOven.kitchen`'s `property_trials = 1000`)
  - `compiler/crates/proofoven-eval/src/runner.rs:248` (`if scheme.no_auto_test { continue; }`)
  - `compiler/crates/proofoven-cli/src/scheme_correct.rs:124-131` (L3 `CoreV3Correct` only covers `SymEnc | BlockCipher | Codec`, leaving `PKE`/`KEM`/`MAC`/`Sig`/`Hash` unchecked when `@no_auto_test` is set)
  - `compiler/crates/proofoven-ir/src/attrs.rs:1711-1717` (`eval_positive_rational` checks only `val.is_positive()` (`> 0`), never `< 1`)
  - `compiler/crates/proofoven-eval/src/runner.rs:641-690` (`d.clamp(0.0, 1.0)` + `threshold = delta + 3.0 * sqrt(delta*(1-delta)/n)` accepts 100% failure `rate == 1.0` whenever `delta >= 1` or `delta + 3σ >= 1.0`, e.g., `delta = 999/1000` at `n=1000` or `delta = 99/100` at `n=256`)
- **Observed vs. Expected & Ground Truth:**
  1. **Failing `test` blocks ignored by `oven bake`:** Appending `test "must_fail": assert(false, "deliberate failure")` to `tests/phase11_slice1/elgamal_ind_cpa_v3.oven` produces `✗ 1 FAILED` (`rc=1`) under `oven test`, yet **`oven bake --no-lean --strict` awards `✓ BAKED` (`rc=0`)** (and L0/L1/L2 award `◌ PROOFED`, `rc=0`).
  2. **`level L0` skips scheme round-trip checks:** Adding `scheme BrokenEnc is SymEnc` (`decrypt` returns `0:128`) at `level L0` bakes `◌ PROOFED` (`rc=0`), whereas L1/L2/L3 burn it with `🔥 BURNT` (`rc=5`, `E_SCHEME_ROUNDTRIP_FAILED`).
  3. **`@no_auto_test` disables round-trip falsification at `L3 --strict`:** Putting `@no_auto_test` on `scheme BrokenMac is MAC` (`verify` returns `false`) alongside a passing V3 theorem makes `oven test` return `✓ 0 PASSED` (`rc=0`) and `oven bake --no-lean --strict` return **`✓ BAKED` (`rc=0`)**.
  4. **`@correctness(delta = 1)` / `delta = 100` / `delta = 999 / 1000` masks 100%-failing schemes:** Because `attrs.rs` accepts any positive rational (even `1` or `100`) and `runner.rs` clamps to `1.0` and tests `rate > threshold`, a MAC whose `verify` unconditionally returns `false` (100% failure rate!) passes `oven check` (`rc=0`), `oven test` (`✓ 1 PASSED`, `rc=0`), and `oven bake --no-lean --strict` (**`✓ BAKED`, `rc=0`**)! Worse, because `oven bake` ignores `ProofOven.kitchen`'s `property_trials = 1000` (using 256), `@correctness(delta = 99 / 100)` **fails `oven test` (`rc=1`) yet passes `oven bake --no-lean --strict` (`✓ BAKED`, `rc=0`)**.
- **Minimal Repros & Verbatim Outputs:**
  ```text
  # (a) V3 theorem + test "must_fail": assert(false)
  $ compiler/target/release/oven --format plain test <t1_failtest_L3.oven>
  == ProofOven Test [✗ 1 FAILED] ==    (EXIT=1)
  $ compiler/target/release/oven --format plain bake --no-lean --strict <t1_failtest_L3.oven>
  == ProofOven Bake [✓ BAKED [252ms]] ==  (EXIT=0)

  # (b) BrokenSym (decrypt=0) at L0 vs L1
  $ compiler/target/release/oven --format plain bake --no-lean <t2_broken_sym_L0.oven>
  == ProofOven Bake [◌ PROOFED [225ms]] ==  (EXIT=0)
  $ compiler/target/release/oven --format plain bake --no-lean <t2_broken_sym_L1.oven>
  == ProofOven Bake — Burnt Forensics [🔥 BURNT [258ms]] ==  [E_SCHEME_ROUNDTRIP_FAILED] (EXIT=5)

  # (c) @no_auto_test on BrokenMac (verify=false) at L3 --strict
  $ compiler/target/release/oven --format plain bake --no-lean --strict <t2_noauto_mac_L3.oven>
  == ProofOven Bake [✓ BAKED [243ms]] ==  (EXIT=0)

  # (d) @correctness(delta = 1) and delta = 99/100 on BrokenMac (verify=false)
  $ compiler/target/release/oven --format plain test <MAC_delta1.oven>
  == ProofOven Test [✓ 1 PASSED] ==       (EXIT=0)
  $ compiler/target/release/oven --format plain bake --no-lean --strict <MAC_delta1.oven>
  == ProofOven Bake [✓ BAKED [288ms]] ==  (EXIT=0)
  $ compiler/target/release/oven --format plain test <delta_99_100.oven>
  == ProofOven Test [✗ 1 FAILED] ==       (EXIT=1)
  $ compiler/target/release/oven --format plain bake --no-lean --strict <delta_99_100.oven>
  == ProofOven Bake [✓ BAKED [314ms]] ==  (EXIT=0)
  ```
- **Control:** Setting `@correctness(delta = 1 / 2)` on the same `BrokenMac` burns both `oven test` (`rc=1`) and `oven bake --no-lean --strict` (`🔥 BURNT`, `rc=5`, `E_SCHEME_ROUNDTRIP_FAILED`).
- **Proposed General Fix:** (1) Enforce `0 < delta < 1` (e.g., `delta <= 1/2` or at minimum `< 1`, and reject `100%` observed failure `failures == trials` unconditionally even when `delta + 3σ >= 1.0`). (2) Share `resolve_kitchen_property_trials` between `oven test` and `oven bake`. (3) At L3 / `--strict`, forbid `@no_auto_test` on schemes lacking a `CoreV3Correct` proof (or extend `CoreV3Correct` to `PKE`/`KEM`/`MAC`/`Sig`/`Hash`), and either execute `test` blocks during `oven bake` or explicitly report unchecked `test` blocks as a non-`Baked` gap.

---

### `R5-VRD-04` — Passing V3 Theorem + Four Severe Security Warnings Awards `✓ BAKED` (`rc=0`) Even Under `--strict`, and `W_HEURISTIC_FINDING` Corrupts `Epistemic Horizon Receipt`

- **Class:** `FAIL-OPEN`, `UNCERTAINTY-HIDDEN` · **Severity:** **HIGH** · **Status:** **Confirmed (CLI)**
- **Locations:**
  - `compiler/crates/proofoven-ir/src/diag.rs:32-43` (`OvenVerdict::Baked.exit_code(strict)` unconditionally returns `0`, ignoring all active warnings even when `strict == true`)
  - `compiler/crates/proofoven-cli/src/bake.rs:2686-2688`:
    ```rust
    if analysis.witnesses.is_empty() {
        analysis.horizon.verdict_label = NO_ATTACK_VERDICT_LABEL.to_string();
    }
    ```
    When a non-burning `W_HEURISTIC_FINDING` witness (`reexecuted_verified: false`) remains in `analysis.witnesses`, `analysis.witnesses.is_empty()` is `false`, leaving `analysis.horizon.verdict_label` stuck at `"ATTACK FOUND & RE-EXECUTED WITHIN MODEL"` even though Stage 2 reports `0 verified attack witnesses` and the overall verdict is `✓ BAKED`!
- **Observed vs. Expected & Ground Truth:**
  Combining a passing V3 ElGamal theorem (`elgamal_cpa`) with:
  - `W_BROKEN_PRIMITIVE` (`import std.legacy.MD5` + `fn helper_md5`),
  - `W_SMALL_KEYSPACE` (`fn medium_small_key(pt: Bits(32), k: Bits(32))`),
  - `W_HEURISTIC_FINDING` (`fn weak_fs_sign`: Weak Fiat–Shamir `c = SHA256(A)`), and
  - `W_ATTACK_OUTSIDE_THREAT_MODEL` (3-round Feistel CCA break `BRK-21-CCA` on `Aux.MyElGamal`)
  yields **`✓ BAKED` (`EXIT=0`) even under `oven bake --no-lean --strict`**, stamps every single warning `(warning · ✓ BAKED)`, AND prints the self-contradictory Epistemic Horizon Receipt `Status : ATTACK FOUND & RE-EXECUTED WITHIN MODEL` directly beneath `Stage 2: 0 verified attack witnesses; 1 suspected static finding(s) (non-burning)`!
- **Minimal Repro & Verbatim Output:**
  File `<v3_all4_exact.oven>` combining `tests/phase11_slice1/elgamal_ind_cpa_v3.oven` with `helper_md5`, `medium_small_key`, `weak_fs_sign`, and 3-round Feistel `Aux.MyElGamal`/`MyElGamal_dec`:
  ```text
  $ compiler/target/release/oven --format plain bake --no-lean --strict <v3_all4_exact.oven>
  == ProofOven Bake [✓ BAKED [363ms]] ==
    • Stage 2 (L1 Falsifier): 0 verified attack witnesses; 1 suspected static finding(s) (non-burning)
    • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ✓ BAKED
  ...
  Warnings
  [W_BROKEN_PRIMITIVE] (warning · ✓ BAKED) broken/toy primitive `MD5` used in import `std.legacy.MD5` ...
  [W_BROKEN_PRIMITIVE] (warning · ✓ BAKED) broken/toy primitive `MD5` used in fn `helper_md5` ...
  [W_HEURISTIC_FINDING] (warning · ✓ BAKED) [PROTO-FROZEN-HEART] Weak Fiat-Shamir (Frozen Heart) in `weak_fs_sign` ...
  [W_SMALL_KEYSPACE] (warning · ✓ BAKED) Small keyspace for `medium_small_key`: measured log2|K| = 32 < λ = 128 ...
  [W_ATTACK_OUTSIDE_THREAT_MODEL] (warning · ✓ BAKED) Attack witness [BRK-21-CCA] on `MyElGamal` ...
  ----------------------------------------------------------------------------
  Epistemic Horizon Receipt
    Status : ATTACK FOUND & RE-EXECUTED WITHIN MODEL
  EXIT=0
  ```
- **Control:** Removing `weak_fs_sign` clears the horizon contradiction (`NO ATTACK FOUND WITHIN MODEL`), confirming `bake.rs:2686` misclassifies non-re-executed heuristic witnesses as `"ATTACK FOUND & RE-EXECUTED WITHIN MODEL"`.
- **Proposed General Fix:** (1) In `bake.rs:2686`, compute `horizon.verdict_label` from `analysis.witnesses.iter().any(|w| w.reexecuted_verified)` (reporting `WARNINGS DETECTED` / `HEURISTIC FINDING` when only unverified static findings remain, never `"ATTACK FOUND & RE-EXECUTED"`). (2) Under `--strict`, disallow file-level `✓ BAKED` (`rc=0`) when security-relevant warnings (`W_BROKEN_PRIMITIVE`, `W_SMALL_KEYSPACE`, `W_UNCLAIMED_ATTACK_FOUND`, `W_HEURISTIC_FINDING`, `W_ATTACK_INCONCLUSIVE`) are active in the file, or downgrade to per-obligation verdicts (§1.1).

---

### `R5-VRD-05` — `oven test` Exits `0` (`"ok": true`) on `INCONCLUSIVE` Statistical Tests, and Both `oven test` and `oven bake` Discard `W_SCHEME_ROUNDTRIP_UNTESTABLE`

- **Class:** `FAIL-OPEN`, `UNCERTAINTY-HIDDEN` · **Severity:** **HIGH** · **Status:** **Confirmed (CLI)**
- **Locations:**
  - `compiler/crates/proofoven-cli/src/roast.rs:1699, 1738`:
    ```rust
    "ok": failed == 0,
    ...
    if failed == 0 { 0 } else { 1 }
    ```
  - `compiler/crates/proofoven-eval/src/runner.rs:28`:
    ```rust
    let (auto_outcomes, _untestable_notes) = run_scheme_auto_properties(&base, ast, &opts);
    ```
  - `compiler/crates/proofoven-cli/src/bake.rs:4272`:
    ```rust
    if let Ok((auto_outcomes, _untestable_notes)) =
        proofoven_eval::runner::execute_scheme_auto_properties(&loaded.ast, eval_opts)
    ```
- **Observed vs. Expected & Ground Truth:**
  1. When a statistical assertion in `test` cannot be decided at 95% confidence (`ControlFlow::Inconclusive`), `oven test` sets `passed = false, inconclusive = true`, prints `⚠ 1 INCONCLUSIVE (0 passed)`, and **exits `0` with JSON `"ok": true`**! CI scripts checking exit status or `.ok` treat an undecided statistical test as passing.
  2. Although `execute_scheme_auto_properties`'s doc comment (`runner.rs:34-36`) explicitly documents returning `untestable_notes` carrying `W_SCHEME_ROUNDTRIP_UNTESTABLE` diagnostics for skipped schemes, **both** `execute_tests` (`runner.rs:28`) and `cmd_bake` (`bake.rs:4272`) bind it to `_untestable_notes` and drop it on the floor. Running `oven test tests/phase11_slice1/elgamal_ind_cpa_v3.oven` silently outputs `✓ 0 PASSED` (`rc=0`) with zero indication that `MyElGamal` was skipped as untestable (generalizing `R2-UX-12`'s `CramerShoup` observation to every abstract-domain scheme across both `oven test` and `oven bake`).
- **Minimal Repro & Verbatim Output:**
  ```oven
  level L1
  test "coin_flip_inconclusive":
    assert(Pr[(<-$ uniform(0..2)) == 0] < 0.5)
  ```
  ```text
  $ compiler/target/release/oven --format plain test <inconclusive_stat.oven>
  == ProofOven Test [⚠ 1 INCONCLUSIVE (0 passed)] ==
  Files  1  ·  Passed: 0  ·  Failed: 0  ·  Inconclusive: 1
  EXIT=0

  $ compiler/target/release/oven --format json test <inconclusive_stat.oven>
  { "failed": 0, "inconclusive": 1, "ok": true, "passed": 0, ... }
  EXIT=0

  $ compiler/target/release/oven --format plain test tests/phase11_slice1/elgamal_ind_cpa_v3.oven
  == ProofOven Test [✓ 0 PASSED] ==
  Files  1  ·  Passed: 0  ·  Failed: 0  ·  Inconclusive: 0
  EXIT=0
  ```
- **Control:** Replacing `< 0.5` with `< 0.1` fails decisively (`✗ 1 FAILED`, `EXIT=1`, `"ok": false`).
- **Proposed General Fix:** Return a non-zero exit code (e.g., `2` or `3`) and `"ok": false` whenever `inconclusive > 0` in `cmd_test`. Surface `untestable_notes` as `W_SCHEME_ROUNDTRIP_UNTESTABLE` warnings in both `cmd_test` and `cmd_bake`.

---

### `R5-VRD-06` — `oven check` / `test` / `roast` / `estimate` Silently Accept Invalid `detector` / `attack_model` Plugins Rejected by `oven bake` & `oven attack`

- **Class:** `DRIFT`, `FAIL-OPEN` · **Severity:** **MED** · **Status:** **Confirmed (CLI)**
- **Locations:**
  - `compiler/crates/proofoven-cli/src/compile.rs:790-810` (`cmd_check` never calls `DetectorRegistry::validate_oven_plugins`)
  - `compiler/crates/proofoven-cli/src/roast.rs:146, 1639` (`cmd_roast`/`cmd_test` never call `validate_oven_plugins`)
  - `compiler/crates/proofoven-cli/src/estimate.rs:1032` (`cmd_estimate` never calls `validate_oven_plugins`)
  - `compiler/crates/proofoven-cli/src/bake.rs:4054, 6759` (only `cmd_bake` and `cmd_attack` validate plugin schemas)
- **Observed vs. Expected & Ground Truth:** `oven check` is advertised as the fast static checker for syntax, types, and schema errors. On existing repo fixtures `tests/audit/audit-7/sev.oven` (invalid severity) and `tests/audit/audit-7/noplugin_layer.oven` (missing `on <layer>`), `oven check` reports `✓ OK` (`rc=0`), whereas `oven bake` and `oven attack` immediately reject them as `✗ RAW` (`rc=1`, `E_PLUGIN_INVALID_SCHEMA`).
- **Minimal Repro & Verbatim Output:**
  ```text
  $ compiler/target/release/oven --format plain check tests/audit/audit-7/sev.oven
  == ProofOven Check [✓ OK] ==          (EXIT=0)
  $ compiler/target/release/oven --format plain bake --no-lean tests/audit/audit-7/sev.oven
  == ProofOven Bake [✗ RAW [260ms]] ==  [E_PLUGIN_INVALID_SCHEMA] (EXIT=1)
  $ compiler/target/release/oven --format plain attack tests/audit/audit-7/sev.oven
  == ProofOven Attack — Invalid Plugin Schema [✗ RAW [260ms]] == [E_PLUGIN_INVALID_SCHEMA] (EXIT=1)
  ```
  Identical divergence on `tests/audit/audit-7/noplugin_layer.oven`: `check`/`test`/`roast`/`estimate` all exit `0`, while `bake`/`attack` exit `1` (`E_PLUGIN_INVALID_SCHEMA`).
- **Proposed General Fix:** Move `DetectorRegistry::validate_oven_plugins` into `proofoven_ir::lower_and_check` (or `parse_and_lower_file`) so all static/execution subcommands share one consistent schema-validation contract.

---

### `R5-VRD-07` — `oven attack` `--seed` Contract Gaps on Mode-B `--target` and `BRK-25`/`BRK-20` Trace Auditability

- **Class:** `DRIFT`, `INCOMPLETE-SILENT` · **Severity:** **MED** · **Status:** **Confirmed (CLI)**
- **Locations:**
  - `compiler/crates/proofoven-cli/src/bake.rs:5971-6034` (`emit_concrete_attack` does not accept `attack_opts`/seed and omits `"seed"` / `"seed_source"` from its JSON output)
  - `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:2431` (Pollard-rho uses hardcoded `for seed in 1..=32u64`, never consuming CLI `--seed`)
  - `compiler/crates/proofoven-cryptanalysis/src/proto_falsify.rs:7027` (`BRK-25` trace logs `"on 4 fresh random plaintext pairs (AttackOptions probe RNG)"` without recording the sampled values)
- **Observed vs. Expected & Ground Truth:**
  - **What works (verified):** On L1 evaluator cipher probes (`caesar` `BRK-19`, `feistel2` `BRK-21`), `oven attack --seed 42` is 100% deterministic across runs (`seed=0x000000000000002a`, `seed_source="deterministic"`, identical JSON & `trace_steps`), and omitting `--seed` uses distinct 256-bit OS entropy (`seed=0xbf4724ca8cd58d4b` vs `0x26b734dce9538012`) with distinct probed `trace_steps`.
  - **Gaps:**
    1. On Mode-B `oven attack --target <rsa.json>`, CLI entry validates `--seed` (`--seed not_a_seed` exits `1`), but `emit_concrete_attack` drops `attack_opts`, omits `"seed"` and `"seed_source"` from JSON (`seed=None`), and never threads `--seed` into `AttackBudget` / `targeted.rs`.
    2. On `BRK-25` (`two_time_pad`) and `BRK-20` (`vigenere`), runs without `--seed` receive distinct OS seeds (`0xbb17ce6a81ac2124` vs `0x26dbeca75f995fa9`), yet emitted `trace_steps` are byte-for-byte identical because sampled plaintexts/ciphertexts are omitted from the witness trace.
- **Minimal Repro & Verbatim Output:**
  ```text
  caesar       | --seed 42 run1==run2: True  | no-seed distinct seeds & traces: True  (0xbf4724ca8cd58d4b vs 0x26b734dce9538012)
  feistel2     | --seed 42 run1==run2: True  | no-seed distinct seeds & traces: True
  two_time_pad | --seed 42 run1==run2: True  | no-seed distinct seeds: True, distinct traces: False
  vigenere     | --seed 42 run1==run2: True  | no-seed distinct seeds: True, distinct traces: False
  rsa_target   | --seed 42: seed=None (omitted from JSON) | no-seed: seed=None | --seed not_a_seed: rc=1
  ```
- **Proposed General Fix:** Include `"seed"` and `"seed_source"` in `emit_concrete_attack` JSON (and pass seed into `AttackBudget` for randomized concrete probes); record at least one concrete sampled plaintext/ciphertext witness pair in `BRK-25` and `BRK-20` `trace_steps` for independent auditability.

---

## 3. Empirical Matrices & Convergence Verdict

### 3.1 Multi-Item Verdict Lattice & Exit-Code Matrix

| Scenario (combined with passing V3 ElGamal `elgamal_cpa`) | `check` | `test` | `bake --no-lean` | `bake --no-lean --strict` | `bake --no-lean --quantum` | Expected Contract |
|---|---|---|---|---|---|---|
| Failing `test "must_fail": assert(false)` (`level L0`) | `rc=0` `✓ OK` | `rc=1` `✗ 1 FAILED` | `rc=0` `◌ PROOFED` | `rc=2` `◌ PROOFED` | `rc=5` `🔥 BURNT` | Fail / non-`Baked` |
| Failing `test "must_fail": assert(false)` (`level L1`) | `rc=0` `✓ OK` | `rc=1` `✗ 1 FAILED` | `rc=0` `◌ PROOFED` | `rc=2` `◌ PROOFED` | `rc=5` `🔥 BURNT` | Fail / non-`Baked` |
| Failing `test "must_fail": assert(false)` (`level L2`) | `rc=0` `✓ OK` | `rc=1` `✗ 1 FAILED` | `rc=0` `◌ PROOFED` | `rc=2` `◌ PROOFED` | `rc=5` `🔥 BURNT` | Fail / non-`Baked` |
| Failing `test "must_fail": assert(false)` (`level L3`) | `rc=0` `✓ OK` | `rc=1` `✗ 1 FAILED` | **`rc=0` `✓ BAKED`** | **`rc=0` `✓ BAKED`** | `rc=5` `🔥 BURNT` | **BUG (`R5-VRD-03`)** |
| Broken `SymEnc` round-trip (`decrypt = 0`) (`level L0`) | `rc=0` `⚠` | `rc=1` `✗ 1 FAILED` | **`rc=0` `◌ PROOFED`** | `rc=2` `◌ PROOFED` | — | **BUG (`R5-VRD-03`)** |
| Broken `SymEnc` round-trip (`decrypt = 0`) (`L1`/`L2`/`L3`) | `rc=0` `⚠` | `rc=1` `✗ 1 FAILED` | `rc=5` `🔥 BURNT` | `rc=5` `🔥 BURNT` | — | OK (`E_SCHEME_ROUNDTRIP_FAILED`) |
| `@no_auto_test` on broken `MAC` (`verify = false`, `L3`) | `rc=0` `⚠` | **`rc=0` `✓ 0 PASSED`** | **`rc=0` `✓ BAKED`** | **`rc=0` `✓ BAKED`** | — | **BUG (`R5-VRD-03`)** |
| `@correctness(delta = 1)` on broken `MAC` (`verify = false`, `L3`) | `rc=0` `⚠` | **`rc=0` `✓ 1 PASSED`** | **`rc=0` `✓ BAKED`** | **`rc=0` `✓ BAKED`** | — | **BUG (`R5-VRD-03`)** |
| `@correctness(delta = 99 / 100)` on broken `MAC` (`L3`) | `rc=0` `⚠` | `rc=1` `✗ 1 FAILED` | **`rc=0` `✓ BAKED`** | **`rc=0` `✓ BAKED`** | — | **BUG (`R5-VRD-03`: 1000 vs 256 trials)** |
| `MD5` + `RC4` + `DES` (no `protocol` block, `L3`) | `rc=0` `⚠` | `rc=0` `✓ 1 PASSED` | **`rc=0` `✓ BAKED`** | **`rc=0` `✓ BAKED`** | — | **BUG (`R5-VRD-01`)** |
| `MD5` + `RC4` + `DES` (+ dummy `protocol`, `L3`) | `rc=0` `⚠` | `rc=0` `✓ 1 PASSED` | `rc=5` `🔥 BURNT` | `rc=5` `🔥 BURNT` | — | OK (`E_BROKEN_PRIMITIVE`) |
| V3 + `W_BROKEN_PRIMITIVE` + `W_SMALL_KEYSPACE` + `W_HEURISTIC_FINDING` + `W_ATTACK_OUTSIDE_THREAT_MODEL` (`L3`) | `rc=0` `⚠` | — | **`rc=0` `✓ BAKED`** | **`rc=0` `✓ BAKED`** (+ bogus horizon) | — | **BUG (`R5-VRD-04`)** |
| Inconclusive `test` (`Pr[(<-$ uniform(0..2)) == 0] < 0.5`) | `rc=0` `✓ OK` | **`rc=0` `⚠ 1 INCONCLUSIVE`** | — | — | — | **BUG (`R5-VRD-05`)** |
| Invalid `detector` plugin (`tests/audit/audit-7/sev.oven`) | **`rc=0` `✓ OK`** | **`rc=0` `✓ 0 PASSED`** | `rc=1` `✗ RAW` | `rc=1` `✗ RAW` | — | **BUG (`R5-VRD-06`)** |

### 3.2 Scheme Auto-Property & Forgery-Probe Stress Table (All 7 Kinds)

| Scheme Kind | Subtle Broken Construction | `check` | `test` | `attack` | `bake` (L2) | `bake --strict` (L3 + V3) | Caught? |
|---|---|---|---|---|---|---|---|
| `is AEAD` | `SilentAeadNoAad` (ignores `aad`, `len(aad)` dummy read) | `rc=0` `✓ OK` (0 warn) | `rc=0` `✓ 1 PASSED` | `rc=0` `NO WITNESS` | `rc=0` `◌ PROOFED` | — | **MISSED (`R5-VRD-02`)** |
| `is AEAD` | `BrokenAeadFixedNonce` (hardcodes `nonce = 0:96`) | `rc=0` `⚠` | `rc=0` `✓ 1 PASSED` | `rc=0` `NO WITNESS` | `rc=0` `◌ PROOFED` | — | **MISSED (`R5-VRD-02`)** |
| `is AEAD` | `BrokenAeadNoAuth` (unauthenticated XOR, ignores `aad`/`nonce`) | `rc=0` `⚠` | `rc=0` `✓ 1 PASSED` | `rc=0` `NO WITNESS` | `rc=0` `◌ PROOFED` | **`rc=0` `✓ BAKED`** (`CoreV3Correct` `✓ proved`!) | **MISSED (`R5-VRD-02`)** |
| `is MAC` | `verify` always returns `true` | `rc=0` `⚠` | `rc=0` `✓ 1 PASSED` | `rc=0` `NO WITNESS` | `rc=0` `◌ PROOFED` | **`rc=0` `✓ BAKED`** | **MISSED (`R5-VRD-02`)** |
| `is MAC` | `verify` ignores `m` (tag for `m1` verifies for `m2`) | `rc=0` `⚠` | `rc=0` `✓ 1 PASSED` | `rc=0` `NO WITNESS` | `rc=0` `◌ PROOFED` | — | **MISSED (`R5-VRD-02`)** |
| `is MAC` | `verify` ignores `k` (SHA256(m), verifies under `k2`) | `rc=0` `⚠` | `rc=0` `✓ 1 PASSED` | `rc=0` `NO WITNESS` | `rc=0` `◌ PROOFED` | — | **MISSED (`R5-VRD-02`)** |
| `is MAC` | `verify` accepts 50% of forged tags (`t[0] % 2 == 0`) | `rc=0` `⚠` | `rc=0` `✓ 1 PASSED` | `rc=0` `NO WITNESS` | `rc=0` `◌ PROOFED` | — | **MISSED (`R5-VRD-02`)** |
| `is Sig` | `verify` always returns `true` | `rc=0` `⚠` | `rc=0` `✓ 1 PASSED` | `rc=0` `NO WITNESS` | `rc=0` `◌ PROOFED` | **`rc=0` `✓ BAKED`** | **MISSED (`R5-VRD-02`)** |
| `is Sig` | `verify` ignores `m` & accepts under any `pk2` (`sig == 0:256`) | `rc=0` `⚠` | `rc=0` `✓ 1 PASSED` | `rc=0` `NO WITNESS` | `rc=0` `◌ PROOFED` | — | **MISSED (`R5-VRD-02`)** |
| `is KEM` | `encaps`/`decaps` constant `0:256` (independent of `pk`/`sk`/`ct`) | `rc=0` `⚠` | `rc=0` `✓ 1 PASSED` | `rc=0` `NO WITNESS` | `rc=0` `◌ PROOFED` | **`rc=0` `✓ BAKED`** | **MISSED (`R5-VRD-02`)** |
| `is Hash` | `hash(m)` constant `0:256` for all messages | `rc=0` `✓ OK` (0 warn) | `rc=0` `✓ 1 PASSED` | `rc=0` `NO WITNESS` | `rc=0` `◌ PROOFED` | **`rc=0` `✓ BAKED`** | **MISSED (`R5-VRD-02`)** |
| `is SymEnc` | 1-bit randomness (`r <-$ Bool`, 50% nonce collision) | `rc=0` `✓ OK` (0 warn) | `rc=0` `✓ 1 PASSED` | `rc=0` `NO WITNESS` | `rc=0` `◌ PROOFED` | — | **MISSED (`R5-VRD-02`)** |
| `is SymEnc` | Randomized plaintext leak (`r <-$ Bool; return (r, m)`) | `rc=0` `⚠` | `rc=0` `✓ 1 PASSED` | `rc=0` `NO WITNESS` | `rc=0` `◌ PROOFED` | — | **MISSED (`R5-VRD-02`)** |
| `is SymEnc` | Key-leaking constant ciphertext (`encrypt(k,m)=k; decrypt=0`) | `rc=0` `⚠` | `rc=1` `✗ 1 FAILED` | **`rc=0` `NO WITNESS`** | `rc=5` `🔥 BURNT` | `rc=5` `🔥 BURNT` | Caught by roundtrip in `test`/`bake`; **missed by `attack`** |
| `is PKE` | Randomized plaintext leak (`r <-$ Bool; return (r, m)`) | `rc=0` `⚠` | `rc=0` `✓ 1 PASSED` | `rc=0` `NO WITNESS` | `rc=0` `◌ PROOFED` | **`rc=0` `✓ BAKED`** | **MISSED (`R5-VRD-02`)** |

### 3.3 Convergence Verdict

- **Status: CONVERGED for Phase A exploration of core CLI verdict/error contracts and attack/scheme probes.**
- This round closed the remaining high-impact blind spots in the core verdict lattice (`bake`, `test`, `check`, `roast`, `attack`, `estimate`): the non-protocol `E_BROKEN_PRIMITIVE` bypass (`R5-VRD-01`), the total absence of negative/forgery probes across all 7 scheme kinds (`R5-VRD-02`), `test`/`L0`/`@no_auto_test`/`@correctness(delta >= 1)` round-trip bypasses (`R5-VRD-03`), `--strict` + 4-warning `✓ BAKED` with horizon contradiction (`R5-VRD-04`), inconclusive `oven test` exit-0 + dropped `W_SCHEME_ROUNDTRIP_UNTESTABLE` (`R5-VRD-05`), plugin schema validation divergence (`R5-VRD-06`), and Mode-B `--seed` propagation (`R5-VRD-07`).
- Every core verdict-aggregation path in `bake.rs`, `roast.rs`, `compile.rs`, `estimate.rs`, `scheme_correct.rs`, `runner.rs`, and `proto_falsify.rs` is now fully mapped with live repros; further exploratory rounds on these files will yield sharply diminishing returns, and the area is ready for Phase B remediation planning.
