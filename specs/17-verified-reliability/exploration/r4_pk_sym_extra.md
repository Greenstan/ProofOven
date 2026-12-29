# Round-4 Convergence Exploration #2: `pk_sym_extra.rs`, `trace_primitives.rs`, `value.rs` & Remaining Stdlib Edge Cases

- **Scope:**
  - `compiler/crates/proofoven-eval/src/stdlib/pk_sym_extra.rs` (1,460 LOC) and its Layer-1 self-hosted counterpart `compiler/crates/proofoven-eval/stdlib/rsa_padding.oven` / `compiler/crates/proofoven-eval/src/stdlib/self_hosted.rs` (`RSA_OAEP`, `RSA_PSS`, `SPECK`, `Ascon`).
  - `compiler/crates/proofoven-eval/src/stdlib/trace_primitives.rs` (624 LOC) and its CLI integration in `compiler/crates/proofoven-cli/src/roast.rs` (`SHA256_trace`, `AES128_trace`, `ChaCha20_trace`, `NTT_trace`, `oven trace --into-primitives`).
  - `compiler/crates/proofoven-eval/src/value.rs` (523 LOC) and its value-semantics, redaction, and distribution consumers in `compiler/crates/proofoven-eval/src/stdlib/mod.rs`, `compiler/crates/proofoven-eval/src/stdlib/dist.rs`, and `compiler/crates/proofoven-eval/src/eval.rs`.
- **Binary Under Test:** `compiler/target/release/oven --format plain` (`oven 0.5.1`, commit `488acf9`; no rebuilds performed).
- **Independent Ground Truth:** Python 3 (`cryptography`, `hashlib`, independent Python NIST SP 800-232 Ascon-AEAD128 & Ascon-Hash256, independent Python FIPS 180-4 SHA-256 step tracer, independent Python FIPS 197 AES-128 10-round tracer, RFC 8439 §2.3.2 ChaCha20 state vector, NSA ePrint 2013/404 SPECK vectors, RFC 8017 OAEP/PSS crafted forgery vectors).
- **Deduplication:** Filtered against `specs/17-verified-reliability/reports/gate-G-A.md` §4 (`S17-A-01`..`12`), `specs/17-verified-reliability/exploration/deep_eval_stdlib.md` (`DEEP-EVAL-01`..`21`), `specs/17-verified-reliability/exploration/r2_advanced_stdlib_kats.md` (`R2-STD-01`..`13`), and `specs/17-verified-reliability/exploration/r3_gpu_math_vm.md` (`R3-VM-01`..`15`). Known family siblings (e.g., `Byte[-1]`/`Bool[-1]` `ArrayDomain` panic under `DEEP-EVAL-16`, `ct_audit_rsa_oaep_unpad` vs branching Layer-1 `rsa_padding.oven` under `S17-A-11`) are noted without inflating counts.

---

## 1. Summary Table of New Findings (`R4-EVL-01`..`R4-EVL-05`)

Counts: **0 CRITICAL · 3 HIGH · 2 MED · 0 LOW** (`5` genuinely new distinct findings: `4` fully confirmed live, `1` confirmed live + `(read-only)` `RustReference` code-path additions).

| ID | Class (§6) | Severity | One-Line Summary | Status |
|---|---|---|---|---|
| `R4-EVL-01` | `SOUND-FP` / `INCOMPLETE-SILENT` / `DRIFT` | **HIGH** | `oven trace --into-primitives` never enables `opts.trace_into_primitives` (leaving `trace_primitives.rs` runtime hooks dead code from CLI); its source-text scanner traces never-executed `if false:` branches and silently substitutes `""` / `00..00` even on literal `SHA256(Hex("616263"))` and `AES128.encrypt(key=Hex(...), pt=Hex(...))`. | **CONFIRMED** |
| `R4-EVL-02` | `SOUND-FN` / `SOUND-FP` | **HIGH** | `tvd()` always returns `1.0` between identical sample lists and probability maps (`tvd(["a","b"], {"a":0.5,"b":0.5}) == 1`, `tvd(s, hist(s)) == 1`) due to disjoint key namespaces; `empirical_probs` accepts negative/zero-sum maps yielding `TVD = 2`, `shannon_entropy = -2`, `min_entropy = -1`; `choose(xs, 2^64+1)` silently truncates `k`. | **CONFIRMED** |
| `R4-EVL-03` | `ROBUSTNESS` / `SOUND-FP` / `FAIL-OPEN` | **HIGH** | `RSA_OAEP`/`RSA_PSS` unchecked `bits`/`salt_len`: `pk.bits = 1e12` aborts with OOM `SIGABRT` (`rc=-6`); `keygen(2^64+528, true)` truncates to `528`; `pk.bits = 2048` on 1024-bit `n` allows 256-byte zero-padded PSS signatures; `keygen(512, true)` produces a key unusable by `RSA_OAEP.encrypt("")` and default `RSA_PSS.sign`; `(read-only)` `pk_sym_extra.rs` `RustReference` path has `usize` wraparound panic on `salt_len = 2^64 - 34` and pre-check OOM. | **CONFIRMED** + `(read-only)` |
| `R4-EVL-04` | `FAIL-OPEN` / `INCOMPLETE-SILENT` | **MED** | `EvalOptions::redact_secrets` (`--redact-secrets`) leaks secrets unredacted in `Result` maps (`redact_value` skips map keys), `prints`, `logs`, and protocol `outputs`/`sent`/`received` (`PartyView` plain and JSON output), exposing both `sk` and sampled coins. | **CONFIRMED** |
| `R4-EVL-05` | `SOUND-FN` / `DRIFT` | **MED** | `Value` display & equality defects (`value.rs`, `stdlib/mod.rs`): `GfElem` `Display` omits `poly`, causing distinct fields `GF(2^4, 0x13)(5) != GF(2^4, 0x19)(5)` to collide in `str()`, `hist()`, `SHA256`, `BLAKE3`, `RandomOracle`, and `transcript_encode`; `Closure`/`NaN` break reflexivity & set-membership laws; `Map` `Display` hijacks any map with `"__stat": "StatisticalEstimate"`. | **CONFIRMED** |

---

## 2. Detailed Findings (§6 Format)

### `R4-EVL-01` — `oven trace --into-primitives` Uses a Broken Text Scanner That Traces Dead Code and Substitutes Empty/Zero Inputs (Real `trace_primitives.rs` Hooks Unwired)
- **Class:** `SOUND-FP` / `INCOMPLETE-SILENT` / `DRIFT` · **Severity:** **HIGH**
- **Location:**
  - `compiler/crates/proofoven-cli/src/roast.rs:1049-1140, 1224-1256` (`collect_primitive_subcomponent_trace`, `cmd_trace`)
  - `compiler/crates/proofoven-eval/src/stdlib/trace_primitives.rs:130-147, 334-354` (`trace_sha256_to_session`, `trace_aes128_to_session`)
  - `compiler/crates/proofoven-eval/src/stdlib/crypto.rs:6792-6796, 6913-6921`
- **Code Snippet (`compiler/crates/proofoven-cli/src/roast.rs:1066-1088, 1244-1256`):**
  ```rust
  // roast.rs:1244-1256 — `opts.trace_into_primitives` is NEVER set!
  let report = match roast_file(&ast, opts) { ... };
  let primitive_trace = if into_primitives {
      let prim_events = collect_primitive_subcomponent_trace(&source, report.trace.len());
      report.trace.extend(prim_events.iter().cloned());
      prim_events
  } else { Vec::new() };

  // roast.rs:1066-1074 — scans raw source lines and stops at the FIRST `)`!
  while let Some(pos) = rest.find("SHA256(") {
      let after = &rest[pos + "SHA256(".len()..];
      if let Some(end) = after.find(')') {
          let arg_str = &after[..end];
          let input = parse_simple_literal_bytes(arg_str, &bindings).unwrap_or_default();
          events.extend(trace_sha256_primitive(&input, &mut step));
  ```
- **Observed vs. Expected:**
  - `proofoven-eval` already implements real runtime primitive tracing (`trace_sha256_to_session` and `trace_aes128_to_session` in `trace_primitives.rs`), gated on `session.opts.trace_into_primitives` inside `crypto.rs:6792, 6913`. However, `cmd_trace` (`roast.rs:1224-1256`) never sets `opts.trace_into_primitives = into_primitives`, making those hooks dead code from the CLI.
  - Instead, `cmd_trace` post-processes the raw `.oven` source text with `collect_primitive_subcomponent_trace`, which:
    1. Splits arguments at the first `)` (`after.find(')')`), breaking nested calls such as `SHA256(Hex("616263"))` and `AES128.encrypt(key=Hex("2b7e..."), pt=Hex("3243..."))` and silently tracing `SHA256("")` (`e3b0c442...`) and `AES128(00..00, 00..00)` (`66e94bd4...`).
    2. Cannot evaluate runtime expressions (`let msg = a + b`, `xor_bytes(...)`), silently falling back to `""` and 16 zero bytes.
    3. Ignores control flow, emitting a full 67-event SHA-256 trace for `if false: let dead = SHA256("DEAD_BRANCH_NEVER_EXECUTED")`.
  - Expected: `oven trace --into-primitives` must set `opts.trace_into_primitives = into_primitives` so executed runtime calls emit exact intermediate states for the actual runtime arguments, and never trace unexecuted branches.
- **Minimal Repro & Command:**
  ```oven
  // repro_trace_cli.oven
  if false:
    let dead = SHA256("DEAD_BRANCH_NEVER_EXECUTED")

  let h1 = SHA256(Hex("616263"))
  let a = "a"
  let b = "b"
  let h2 = SHA256(a + b)
  let ct = AES128.encrypt(key=Hex("2b7e151628aed2a6abf7158809cf4f3c"), pt=Hex("3243f6a8885a308d313198a2e0370734"))
  ```
  - Command: `compiler/target/release/oven --format plain trace --into-primitives repro_trace_cli.oven`
  - Real Output (excerpt, `rc = 0`):
    ```text
    Prims --into-primitives enabled · 146 subcomponent step(s)
      [sha256.pad] block 1/1 (26 input bytes, 208 bits) padded=0x444541445f4252414e43485f4e455645...
      [sha256.digest] digest=0xcbd189d3f0bf0bf94df519a43f9d27eacc2ba5336e9d16eb41ec50adf654a3f0
      [sha256.pad] block 1/1 (0 input bytes, 0 bits) padded=0x80000000000000000000000000000000...
      [sha256.digest] digest=0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
      [aes128.ciphertext] ciphertext=0x66e94bd4ef8a2c3b884cfa59ca342b2e
    ```
  - Ground truth (Python `hashlib` & FIPS 197): Dead branch should produce 0 events; `SHA256(Hex("616263"))` = `ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad`; `SHA256("ab")` = `fb8e20fc2e4c3f248c60c39bd652f3c1347298bb977b8b4d5903b85055620603`; `AES128(2b7e..., 3243...)` = `3925841d02dc09fbdc118597196a0b32` (not `66e94bd4ef8a2c3b884cfa59ca342b2e` = `AES128(0^128, 0^128)`).
- **Control:** Direct `SHA256_trace(Hex("616263"))` and `AES128_trace(key=Hex("2b7e..."), pt=Hex("3243..."))` via `oven roast` produce exact FIPS 180-4 / FIPS 197 digests and round states.
- **Family Search:** Affects all `oven trace --into-primitives` invocations (plain, JSON, TUI, and `--save-trace`). Also note `roast.rs:768-1048` duplicates ~280 lines of SHA-256/AES-128 tracing logic already in `trace_primitives.rs`.
- **Proposed Fix:** Set `opts.trace_into_primitives = into_primitives;` in `cmd_trace` (`roast.rs:1224`) and remove the source-text scanner `collect_primitive_subcomponent_trace` (and duplicate `trace_sha256_primitive`/`trace_aes128_primitive` helpers), reading the real runtime `primitive.*` events from `report.trace`.

---

### `R4-EVL-02` — `tvd()` Always Returns `1.0` Between Identical Lists & Maps/`hist()`, `empirical_probs` Accepts Negative Probabilities, and `choose` Truncates `k`
- **Class:** `SOUND-FN` / `SOUND-FP` · **Severity:** **HIGH**
- **Location:**
  - `compiler/crates/proofoven-eval/src/stdlib/dist.rs:265-303` (`empirical_probs`)
  - `compiler/crates/proofoven-eval/src/stdlib/dist.rs:640-738` (`choose`, `tvd`, `shannon_entropy`, `min_entropy`, `hist`)
- **Code Snippet (`compiler/crates/proofoven-eval/src/stdlib/dist.rs:266-300, 647`):**
  ```rust
  Value::Map(m) => {
      let mut out = BTreeMap::new();
      let mut sum = 0.0f64;
      for (k, val) in m {
          if k.starts_with("__") { continue; }
          let p = value_to_f64(val)?; // No check for p >= 0.0 or p.is_finite()!
          out.insert(k.clone(), p);   // Raw map key ("a", "1")
          sum += p;
      }
      if sum > 0.0 && (sum - 1.0).abs() > 1e-6 {
          for p in out.values_mut() { *p /= sum; }
      }
      Ok(out)
  }
  Value::List(xs) | Value::Tuple(xs) | Value::Set(xs) => {
      ...
      for x in xs {
          *counts.entry(value_key_string(x)).or_insert(0) += 1; // Type-prefixed ("s:1:a", "i:1")!
      }
      ...
  }
  // dist.rs:647
  let k = pos_args[1].as_i128()? as usize; // Silent 64-bit truncation!
  ```
- **Observed vs. Expected:**
  1. **Disjoint key namespaces in `tvd(list, map)` and `tvd(samples, hist(samples))`:** `empirical_probs` keys `List`/`Tuple`/`Set` samples with `value_key_string(x)` (`"s:1:a"`, `"i:1"`), whereas `Map` inputs and `hist()` outputs use raw display strings (`"a"`, `"1"`). Consequently, comparing any empirical sample list against an exact probability map — or even against its own `hist(samples)` — has zero overlapping keys and **always returns `1.0`** (maximum TVD) instead of `0.0`.
  2. **Negative and zero-sum probability maps accepted silently:** `empirical_probs` validates neither `p >= 0.0 && p.is_finite()` nor `sum > 0.0`, causing `tvd({"a":-1.0,"b":2.0}, {"a":1.0,"b":0.0}) == 2`, `shannon_entropy({"a":-1.0,"b":2.0}) == -2`, `min_entropy({"a":-1.0,"b":2.0}) == -1`, and `tvd({"a":0.0,"b":0.0}, {"a":1.0}) == 0.5`.
  3. **`choose(xs, k)` 64-bit truncation:** `choose([10, 20, 30], (2 ^ 64) + 1)` silently truncates `k` to `1` and succeeds instead of rejecting `k > 3`.
- **Minimal Repro & Command:**
  ```oven
  // repro_dist.oven
  print("tvd_str_list_vs_map=", tvd(["a", "b"], { "a": 0.5, "b": 0.5 }))
  print("tvd_int_list_vs_map=", tvd([1, 2], { "1": 0.5, "2": 0.5 }))
  let s = ["a", "a", "b", "b"]
  print("tvd_list_vs_hist=", tvd(s, hist(s)))
  print("tvd_neg_prob=", tvd({ "a": -1.0, "b": 2.0 }, { "a": 1.0, "b": 0.0 }))
  print("shannon_neg_prob=", shannon_entropy({ "a": -1.0, "b": 2.0 }))
  print("min_ent_neg_prob=", min_entropy({ "a": -1.0, "b": 2.0 }))
  print("tvd_zero_map=", tvd({ "a": 0.0, "b": 0.0 }, { "a": 1.0 }))
  print("choose_trunc=", choose([10, 20, 30], (2 ^ 64) + 1))
  ```
  - Command: `compiler/target/release/oven --format plain roast --seed 42 repro_dist.oven`
  - Real Output (`rc = 0`):
    ```text
    tvd_str_list_vs_map= 1
    tvd_int_list_vs_map= 1
    tvd_list_vs_hist= 1
    tvd_neg_prob= 2
    shannon_neg_prob= -2
    min_ent_neg_prob= -1
    tvd_zero_map= 0.5
    choose_trunc= [20]
    ```
  - Ground truth: $\mathrm{TVD}(P, P) = 0$; valid probability distributions satisfy $p_i \ge 0$, $\sum p_i > 0$, $\mathrm{TVD} \in [0, 1]$, $H(P) \ge 0$, $H_\infty(P) \ge 0$; `choose` with $k > n$ must error.
- **Control:** `tvd({"a": 0.5, "b": 0.5}, {"a": 0.5, "b": 0.5})` returns `0`; `tvd(["a", "b"], ["a", "b"])` returns `0` (bootstrap estimate).
- **Family Search:** Also note `ArrayDomain` (`Byte[-1]`, `Bool[-1]`) in `dist.rs:67` panics with `capacity overflow` (`rc = 101`), a sibling of `DEEP-EVAL-16` (`Bits(-8)` / `Set(Bool, -1)`).
- **Proposed Fix:** (1) Reject negative/non-finite weights and `sum <= 0.0` in `empirical_probs`. (2) Normalize map-vs-list keys consistently in `tvd` (or key `hist` and list samples using a single canonical display/typed key helper when one side is a `Map`). (3) Use `usize::try_from(k_i128)` in `choose` and `ArrayDomain`/`BitsDomain`/`SetDomain`.

---

### `R4-EVL-03` — `RSA_OAEP` / `RSA_PSS` Unchecked `bits` & `salt_len` Cause OOM `SIGABRT`, 64-Bit Truncation, Signature-Length Malleability, Unusable 512-Bit Keys & `(read-only)` `RustReference` Panic
- **Class:** `ROBUSTNESS` / `SOUND-FP` / `FAIL-OPEN` · **Severity:** **HIGH**
- **Location:**
  - `compiler/crates/proofoven-eval/src/stdlib/pk_sym_extra.rs:107, 395-408, 424-435, 642-675, 1198-1215, 1260-1296`
  - `compiler/crates/proofoven-eval/src/stdlib/self_hosted.rs:1345-1356, 1378-1389`
- **Code Snippet (`compiler/crates/proofoven-eval/src/stdlib/pk_sym_extra.rs:395-405, 642-670, 1200-1206`):**
  ```rust
  // pk_sym_extra.rs:395-405 (mirrored in self_hosted.rs:1345-1356)
  let bits = match m.get("bits") {
      Some(v) => {
          let b = v.as_i128()?;
          if b <= 0 { return Err(format!("{fn_name}: invalid pk.bits")); }
          (b as usize).max(n_bits) // No upper bound & silent 64-bit truncation!
      }
      None => n_bits,
  };
  // pk_sym_extra.rs:1200-1205 (RSA_OAEP.keygen / RSA_PSS.keygen)
  let b = v.as_i128()?;
  if b < 0 { return Err(...); }
  b as usize // Silent 64-bit truncation: (2^64 + 528) as usize == 528!
  // pk_sym_extra.rs:642, 670 (RustReference RSA_PSS.verify — read-only)
  if sig.len() != k || em_len < SHA256_LEN + salt_len + 2 { return false; } // wraps usize!
  let ps_len = db_len - salt_len - 1; // wraps and panics on &db[..ps_len]!
  ```
- **Observed vs. Expected:**
  1. **Live OOM `SIGABRT` (`rc = -6`):** Neither `extract_rsa_pk_fields`/`extract_rsa_sk_fields` (`self_hosted.rs`) nor `extract_rsa_pk`/`extract_rsa_sk` (`pk_sym_extra.rs`) enforces an upper bound on `pk["bits"]`/`sk["bits"]`. Passing `bits: 1000000000000` to `RSA_OAEP.encrypt` attempts to allocate ~125 GB and immediately aborts the process (`SIGABRT`).
  2. **Live 64-bit `as usize` truncation:** `RSA_OAEP.keygen((2 ^ 64) + 528, true)` silently truncates `bits` to `528` (`rc = 0`, `pk["bits"] == 528`) instead of rejecting `bits > 4096`.
  3. **RFC 8017 §8.1.2 signature-length malleability:** Allowing `pk["bits"] > n.bits()` (`(b as usize).max(n_bits)`) decouples `k = (bits + 7) / 8` from the actual modulus octet length `ceil(n.bits() / 8)`: with a 1024-bit modulus and `bits: 2048`, `RSA_PSS.sign`/`RSA_PSS.verify` produce and accept 256-byte leading-zero-padded signatures (`len(sig) = 256`, `verify = true`).
  4. **Unusable `RSA_INSECURE_MIN_BITS = 512`:** `RSA_OAEP.keygen(512, true)` succeeds (`k = 64` bytes), yet `RSA_OAEP.encrypt(pk, Hex(""))` unconditionally fails (`modulus too small`: OAEP-SHA256 requires `k >= 2 * 32 + 2 = 66` bytes = `528` bits); `RSA_PSS.keygen(512, true)` similarly fails default `RSA_PSS.sign(sk, msg)` (`em_len = 64 < 32 + 32 + 2 = 66`, succeeding only for `salt_len <= 30`).
  5. **`(read-only)` `pk_sym_extra.rs` `RustReference` path (`SelfHostedMode::RustReference`):** `RSA_PSS.verify` (`pk_sym_extra.rs:642, 670, 1291`) casts `s as usize` (truncating `salt_len = 2^64` to `0`, accepting a `salt_len = 0` signature) and adds `SHA256_LEN + salt_len + 2` without overflow checking (wrapping `salt_len = usize::MAX - 33` to `0` and panicking on `&db[..ps_len]`); `RSA_PSS.sign` (`pk_sym_extra.rs:1265-1269`) truncates `s as usize` and allocates `vec![0u8; salt_len]` before checking `em_len < 32 + s_len + 2`.
- **Minimal Repro & Commands:**
  - Repro A (64-bit truncation & 512-bit unusable key):
    ```oven
    let (pk1, _) = RSA_OAEP.keygen((2 ^ 64) + 528, true)
    print("kg_trunc_bits=", pk1["bits"])
    let (pk512, _) = RSA_OAEP.keygen(512, true)
    let _ = RSA_OAEP.encrypt(pk512, Hex(""))
    ```
    Output: `kg_trunc_bits= 528` followed by `error: RSA_OAEP.encrypt: modulus too small` (`rc = 1`).
  - Repro B (OOM `SIGABRT`):
    ```oven
    let (pk, _) = RSA_OAEP.keygen(1024, true)
    let pk_oom = { "n": pk["n"], "e": pk["e"], "bits": 1000000000000 }
    let _ = RSA_OAEP.encrypt(pk_oom, Utf8("hi"))
    ```
    Command: `compiler/target/release/oven --format plain roast --seed 42 repro_rsa_oom.oven`
    Real Output (`rc = -6`, `SIGABRT`):
    ```text
    memory allocation of 124999999932 bytes failed
    ```
  - Repro C (RFC 8017 signature-length malleability):
    ```oven
    let (pk, sk) = RSA_PSS.keygen(1024, true)
    let pk_big = { "n": pk["n"], "e": pk["e"], "bits": 2048 }
    let sk_big = { "n": sk["n"], "e": sk["e"], "d": sk["d"], "bits": 2048 }
    let sig = RSA_PSS.sign(sk_big, Utf8("hi"), 32)
    print("pss_spoof_sig_len=", len(sig), "verify_big=", RSA_PSS.verify(pk_big, Utf8("hi"), sig, 32))
    ```
    Real Output (`rc = 0`): `pss_spoof_sig_len= 256 verify_big= true`.
- **Control:** `RSA_OAEP.keygen(4097)` cleanly rejects `> 4096` (`rc = 1`); valid 1024-bit and 1025-bit keys pass full Python `cryptography` interop and all 21 crafted OAEP/PSS forgery vectors.
- **Proposed Fix:** (1) Derive `k` strictly from `n.bits()` (`(n_bits + 7) / 8`) and reject `pk.bits != n_bits` (or cap `bits <= RSA_MAX_BITS`) using `usize::try_from`. (2) Raise `RSA_INSECURE_MIN_BITS` for `RSA_OAEP` to `528` (or `544`), and check `salt_len` with `checked_add` and `usize::try_from` before allocation in `pk_sym_extra.rs`.

---

### `R4-EVL-04` — `EvalOptions::redact_secrets` (`--redact-secrets`) Leaks Secrets in `Result` Maps, `prints`, `logs`, and Protocol `outputs`/`sent`/`received`
- **Class:** `FAIL-OPEN` / `INCOMPLETE-SILENT` · **Severity:** **MED**
- **Location:**
  - `compiler/crates/proofoven-eval/src/value.rs:93, 500-511` (`EvalOptions::redact_secrets`, `EvalReport`)
  - `compiler/crates/proofoven-eval/src/eval.rs:8500-8645` (`is_secret_key`, `redact_party_view`, `redact_value`, `redact_report`)
- **Code Snippet (`compiler/crates/proofoven-eval/src/eval.rs:8537-8556, 8633-8645`):**
  ```rust
  fn redact_value(val: &mut Value) {
      match val {
          Value::PartyViewVal(pv) => redact_party_view(pv),
          Value::Map(m) => {
              for v in m.values_mut() { redact_value(v); } // NEVER checks is_secret_key(k)!
          }
          ...
      }
  }
  fn redact_report(report: &mut EvalReport) {
      for pv in report.party_views.values_mut() { redact_party_view(pv); }
      for ev in report.trace.iter_mut() { ... }
      redact_value(&mut report.last_value);
      // NEVER redacts report.prints, report.logs, or pv.outputs / pv.sent / pv.received!
  }
  ```
- **Observed vs. Expected:**
  - The CLI documents `--redact-secrets` as `"Redact secret values in displayed output/traces"`.
  - In live execution with `--redact-secrets`:
    1. Secret map fields (`"sk"`, `"secret"`, `"d"`) returned in `Result` are printed completely unredacted (`redact_value` ignores map keys).
    2. `print(...)` and `log(...)` lines (`report.prints`, `report.logs`) are never passed through `redact_detail_string`.
    3. In protocol scenarios, `PartyView.inputs["sk"]` and `PartyView.coins` are redacted to `<REDACTED>`, while `PartyView.outputs`, `PartyView.sent`, `PartyView.received`, and `last_value` display the exact secret input `777777` and sampled coin `1011` verbatim in both plain and JSON output (and RSA private fields `d`/`d_rsa`/`p`/`q` do not match `is_secret_key` even in `inputs`).
- **Minimal Repro & Commands:**
  - Repro 1 (`repro_redact1.oven`):
    ```oven
    print("print_sk=SUPER_SECRET_123")
    log("log_secret=LOG_SECRET_456")
    { "sk": "MAP_SECRET_789", "secret": 999999 }
    ```
    Command: `compiler/target/release/oven --format plain roast --redact-secrets --seed 42 repro_redact1.oven`
    Real Output (`rc = 0`):
    ```text
    Output
    print_sk=SUPER_SECRET_123
    [log] log_secret=LOG_SECRET_456
    ----------------------------------------------------------------------------
    Result  {secret: 999999, sk: "MAP_SECRET_789"}
    ```
  - Repro 2 (`repro_redact2.oven`):
    ```oven
    protocol SecretProto:
      parties: [Alice, Bob]
      round 1:
        Alice:
          r <-$ uniform(1000..9999)
          output (sk, d_rsa, r)
        Alice -> Bob: (sk, d_rsa, r)
        Bob:
          output (sk, d_rsa, r)

    scenario "leak" for SecretProto [seed = 42]:
      inputs:
        Alice.sk = 777777
        Alice.d_rsa = 888888
      expect: no_abort
    ```
    Command: `compiler/target/release/oven --format plain roast --redact-secrets --scenario leak --seed 42 repro_redact2.oven`
    Real Output (`rc = 0`):
    ```text
    Alice  Inputs: d_rsa=888888, sk=<REDACTED>   Outputs: (777777, 888888, 1011)   Sent: r1→Bob: (777777, 888888, 1011)
    Result {Alice: {output: (777777, 888888, 1011), ...}, Bob: {output: (777777, 888888, 1011), ...}}
    ```
- **Control:** `Alice.inputs["sk"]` and `Alice.coins` ARE redacted to `<REDACTED>` in the same run.
- **Proposed Fix:** Redact `is_secret_key(k)` entries inside `redact_value` (`Value::Map`), apply `redact_detail_string` to `report.prints`, `report.logs`, and `test_outcomes`, track secret values/taint (or redact matched coin/secret literals) in `PartyView` outputs/messages, and include RSA private field names (`d`, `p`, `q`, `lambda`, `phi`) in `is_secret_key`.

---

### `R4-EVL-05` — `Value` Display & Equality Defects (`GfElem` Poly Omission Causes Hash Collisions, `Closure`/`NaN` Reflexivity Contradictions, `__stat` Display Hijack)
- **Class:** `SOUND-FN` / `DRIFT` · **Severity:** **MED**
- **Location:**
  - `compiler/crates/proofoven-eval/src/value.rs:370-376, 437-478` (`Value::Display` for `GfElem`, `Map`)
  - `compiler/crates/proofoven-eval/src/stdlib/mod.rs:211, 218-360, 716-722, 811-845` (`value_to_bytes_compact`, `values_equal`, `format_key_string`)
- **Code Snippet (`compiler/crates/proofoven-eval/src/value.rs:370-376, 437-440`, `stdlib/mod.rs:211`):**
  ```rust
  // value.rs:370-376 — omits `poly`!
  Value::GfElem { val, deg, .. } => {
      if *deg <= 8 { write!(f, "GF(2^{deg})(0x{val:02x})") }
      else { write!(f, "GF(2^{deg})(0x{val:x})") }
  }
  // stdlib/mod.rs:211 — hashes GfElem via its lossy Display string!
  other => Ok(other.to_display_string().into_bytes()),
  // value.rs:438 — any Map containing "__stat": "StatisticalEstimate" hides all fields
  if matches!(m.get("__stat"), Some(Value::Str(t)) if t == "StatisticalEstimate") { ... }
  ```
- **Observed vs. Expected:**
  1. **`GfElem` `Display` omits `poly`, causing cross-field hash collisions:** `GF(2^4, 0x13)(5)` and `GF(2^4, 0x19)(5)` represent elements in distinct extension fields (`g1 == g2` is `false`), yet `Value::Display` formats both as `"GF(2^4)(0x05)"`. Because `value_to_bytes_compact` (`stdlib/mod.rs:211`) falls back to `to_display_string()`, **all** of `str(g1) == str(g2)`, `SHA256(g1) == SHA256(g2)`, `BLAKE3(g1) == BLAKE3(g2)`, `RandomOracle("d")(g1) == RandomOracle("d")(g2)`, `transcript_encode([g1]) == transcript_encode([g2])`, and `hist([g1, g2])` collide (`true` / `{GF(2^4)(0x05): 2}`).
  2. **`Value::Closure` & `NaN` equality/set-membership contradictions:**
     - For `let f = (x) => x + 1`, `{ "a": f } == { "a": f }` returns `false` (violating reflexivity via `values_equal`'s `_ => false`) and `f in set([f])` returns `false`, yet `set([f]) == set([f])` returns `true` (via `format_key_string`), and two identical lambdas on different lines have `len(set([f, f2])) == 2` because `format!("{body:?}")` embeds AST source `Span` offsets.
     - For `let nan = (0 ^ -1) - (0 ^ -1)`, `nan == nan` is `false` and `nan in set([nan])` is `false`, yet `set([nan]) == set([nan])` is `true` and `len(set([nan, nan])) == 1`.
  3. **`Value::Map` `Display` hijacking:** Printing `{ "__stat": "StatisticalEstimate", "secret": 12345 }` drops all user fields and prints `0.000000 (0% CI [0.000000, 0.000000], trials=0)`.
- **Minimal Repro & Command:**
  ```oven
  // repro_value.oven
  let g1 = GF(2^4, 0x13)(5)
  let g2 = GF(2^4, 0x19)(5)
  print("g1_eq_g2:", g1 == g2, "str_eq:", str(g1) == str(g2), "sha256_eq:", SHA256(g1) == SHA256(g2), "ro_eq:", RandomOracle("d")(g1) == RandomOracle("d")(g2), "te_eq:", transcript_encode([g1]) == transcript_encode([g2]), "hist:", hist([g1, g2]))
  let f = (x) => x + 1
  print("map_f_eq:", { "a": f } == { "a": f }, "set_f_eq:", set([f]) == set([f]), "f_in_set:", f in set([f]))
  let nan = (0 ^ -1) - (0 ^ -1)
  print("nan_eq:", nan == nan, "set_nan_eq:", set([nan]) == set([nan]), "nan_in_set:", nan in set([nan]))
  print("fake_stat:", { "__stat": "StatisticalEstimate", "secret": 12345 })
  ```
  - Command: `compiler/target/release/oven --format plain roast repro_value.oven`
  - Real Output (`rc = 0`):
    ```text
    g1_eq_g2: false str_eq: true sha256_eq: true ro_eq: true te_eq: true hist: {GF(2^4)(0x05): 2}
    map_f_eq: false set_f_eq: true f_in_set: false
    nan_eq: false set_nan_eq: true nan_in_set: false
    fake_stat: 0.000000 (0% CI [0.000000, 0.000000], trials=0)
    ```
- **Control:** `GF(2^4, 0x13)(5)` vs `GF(2^4, 0x13)(6)` produce distinct `SHA256`, `RandomOracle`, and `str()` outputs; `set([g1, g2])` preserves length `2` because `format_key_string` includes `poly`.
- **Proposed Fix:** (1) Include `poly` in `Value::Display` for `GfElem` (or add a dedicated `Value::GfElem` arm in `value_to_bytes_compact` serializing `(deg, poly, val)`). (2) Represent `StatisticalEstimate` as a dedicated `Value` variant rather than an in-band string key in `Value::Map`. (3) Make `in` on `Value::Set` use `value_key_string` consistently with `Set` equality/dedup, or reject unhashable `Closure`/`NaN` in sets.

---

## 3. Complete Primitive/Function Test Matrix & Convergence Assessment

All tests below were executed live on `compiler/target/release/oven --format plain` (`oven 0.5.1`) and cross-checked against independent Python 3 ground truth.

| Module / Primitive | Functions & Test Cases Verified | Verdict | Finding ID / Notes |
|---|---|---|---|
| `pk_sym_extra.rs`: **Ascon** | `Ascon.hash` (14 lengths: `0,1,7,8,9,15,16,17,23,24,25,31,32,33`), `Ascon.encrypt`/`decrypt` (81 AAD×PT boundary pairs), `Ascon.seal`/`open` (deprecation warnings + named args), 1-bit tamper in tag/CT/AAD/nonce/key (`None`), short/long/empty tags (`None`), bad key/nonce lengths (`rc=1`), VM `--vm-strict` parity | **PASS** | 95/95 SP 800-232 KATs + all negative cases clean |
| `pk_sym_extra.rs`: **SPECK** | `SPECK.encrypt`/`decrypt`, `*_32_64`, `*_64_128`, `*_128_128` (NSA ePrint 2013/404 vectors, named args, VM `--vm-strict` parity), positional-ambiguity guard (`rc=1`), bad key/block lengths (`rc=1`), `SPECK.encrypt_round` (32-bit word wrap; `BigInt` rejected cleanly) | **PASS** | All NSA vectors & negative cases clean |
| `pk_sym_extra.rs` + `rsa_padding.oven`: **RSA_OAEP & RSA_PSS** | Python `cryptography` bidirectional interop (1024-bit & 1025-bit `modBits=8m+1`, CRT & non-CRT, empty & custom labels, PSS `salt_len=0, 32, MAX=94`, named args, VM & AST parity), 21 crafted RFC 8017 OAEP/PSS forgery/padding negatives (`Y=1`, bad `lHash`, bad `PS`, missing `0x01`, `ct>=n`, `ct=0`, top bit set in `masked_db[0]`, bad trailer `0xbd`, bad `PS`/`sep`/`H`, `sig>=n`, `sig=0/1`, `salt_len=-1`) — **ALL PASS**; **FAIL:** `pk.bits=1e12` OOM `SIGABRT`, `keygen(2^64+528)` truncation, `pk.bits=2048` on 1024-bit `n` 256B PSS sig malleability, `keygen(512, true)` unusable for OAEP & default PSS, `(read-only)` `RustReference` `salt_len` wraparound panic | **PARTIAL FAIL** | **`R4-EVL-03`** (HIGH) |
| `trace_primitives.rs`: **Direct Builtins** | `SHA256_trace` (7 messages across 0/55/56/63/64B block boundaries: `padded_blocks`, `schedule`, all 64 `rounds`, `digest` vs FIPS 180-4 & `SHA256`), `AES128_trace` (FIPS 197 App B & C.1: all 11 `round_keys` & all 10 rounds `sub`/`shift`/`mix`/`ark` vs Python & `AES128.encrypt`), `ChaCha20_trace` (RFC 8439 §2.3.2 `double_rounds[9]` & `keystream`, counters `0` & `2^32-1`, `-1`/`2^32` rejected), `NTT_trace` (lengths `2..256` with negative coeffs vs `ntt()`, invalid lengths `0/1/3/512` rejected), VM `--vm-strict` parity | **PASS** | All 4 trace builtins 100% accurate & panic-free |
| `roast.rs` + `trace_primitives.rs`: **`oven trace --into-primitives`** | Literal `SHA256(Hex("616263"))`, literal `AES128.encrypt(key=Hex(...), pt=Hex(...))`, runtime expressions `a + b`, `xor_bytes(...)`, dead `if false:` branch | **FAIL** | **`R4-EVL-01`** (HIGH) |
| `value.rs` + `eval.rs`: **`--redact-secrets`** | `EvalOptions::redact_secrets` on `Result` maps, `print`, `log`, and 2-party protocol scenario (`PartyView` plain & JSON) | **FAIL** | **`R4-EVL-04`** (MED) |
| `value.rs` + `stdlib/mod.rs`: **Value Semantics** | `GfElem` display/hashing across distinct polynomials, `Closure`/`NaN`/`-0.0`/`Matrix`/`Bytes`/`Lattice` equality & `Set`/`Map`/`in`, `__stat` display hijacking, ragged `Matrix`/`Lattice` rejection | **PARTIAL FAIL** | **`R4-EVL-05`** (MED) |
| `dist.rs`: **Distributions & Metrics** | `tvd` (list vs map, list vs `hist`, negative/zero-sum maps), `shannon_entropy`, `min_entropy`, `choose` (`2^64+1`), `hist`, `uniform` large ranges, `ArrayDomain` (`Byte[-1]`, `DEEP-EVAL-16` sibling) | **FAIL** | **`R4-EVL-02`** (HIGH) |

### Convergence Assessment
- **Strong Phase A convergence signal in `proofoven-eval`:** Zero new **CRITICAL** bugs were found across ~2,600 LOC of previously unaudited evaluator modules (`pk_sym_extra.rs`, `trace_primitives.rs`, `value.rs`) and remaining stdlib edge cases (`dist.rs`).
- Every core cryptographic algorithm in `pk_sym_extra.rs` (`Ascon`, `SPECK`, `RSA_OAEP`, `RSA_PSS`) and every step-by-step tracer builtin in `trace_primitives.rs` (`SHA256_trace`, `AES128_trace`, `ChaCha20_trace`, `NTT_trace`) passed 100% of independent NIST/RFC/NSA/FIPS positive and crafted negative KATs with exact VM/AST parity.
- The **5 new findings** (`3 HIGH`, `2 MED`) are localized to CLI trace wiring (`roast.rs` vs `trace_primitives.rs`), input-bound/truncation hardening (`RSA` `bits`/`salt_len`, `choose`), distribution metric validation (`dist.rs`), `--redact-secrets` coverage, and `Value` display/equality edge cases (`GfElem`, `Closure`/`NaN`, `__stat`). No further exploration rounds are needed for `proofoven-eval`.
