# Round-2 Deep Exploration #2: Advanced & Frontier Stdlib KATs, Self-Hosted `.oven` Modules & Scenario Runner

- **Scope:**
  - All 13 Layer-1 self-hosted stdlib `.oven` modules (`compiler/crates/proofoven-eval/stdlib/*.oven`) and their Rust Layer-0/reference counterparts (`compiler/crates/proofoven-eval/src/stdlib/{crypto,frontier,pk_sym_extra,math,text_bytes,legacy,self_hosted,mod}.rs`, `gpu_kernels.rs`).
  - Scenario & functionality runtime execution (`compiler/crates/proofoven-eval/src/eval.rs`: `run_scenario`, `exec_functionality_*`, `take_pinned_coin`, `intercept_and_deliver_message`; `lib.rs`: `roast_file_inner`).
  - Serialization, codecs, conversions, primality, NTT/INTT, and NIST/RFC/NSA/FIPS known-answer tests (KATs) including negative vectors.
- **Binary Under Test:** `compiler/target/release/oven` (`oven 0.5.1`, commit `488acf9`), invoked exclusively with `--format plain`.
- **Independent Ground Truth:** Python 3 (`cryptography`, `hashlib`, `zlib`, independent Python NIST SP 800-232 Ascon-AEAD128 & Ascon-Hash256, independent GF(2¹²⁸) GHASH + AES-128-GCM, NIST FIPS 203 ML-KEM implicit rejection `SHAKE256(z || c)`, NSA ePrint 2013/404 SPECK vectors, RFC 8439, RFC 4231, RFC 4493, RFC 9380, exact number theory / elliptic-curve math).
- **Deduplication:** Strictly filtered against `specs/17-verified-reliability/reports/gate-G-A.md` §4 (including `S17-A-01`..`12`, `DEEP-EVAL-01`..`21`, and Spec 14 `PRO-08`..`10`). Only materially new, distinct, or broken-fix defects are reported below.

---

## 1. Summary Table of New Findings (`R2-STD-01`..`R2-STD-13`)

| ID | Class (§6) | Severity | One-Line Summary | Status |
|---|---|---|---|---|
| `R2-STD-01` | `SOUND-FP` / `FAIL-OPEN` | **CRITICAL** | Scenario `[seed = ...]` headers are dead code on default `oven roast --scenario`: OS-entropy `opts.seed != EvalOptions::default().seed` always sets `explicit_seed = true`, silently overriding every scenario seed on every run. | **CONFIRMED** |
| `R2-STD-02` | `SOUND-FN` / `SOUND-FP` | **HIGH** | Scenario `coins` double-pushes pinned values into both `(party, round)` and `(party:label, round)`, hijacking subsequent unrelated random draws (`y == x`) and causing false `no_nonce_reuse` failures on honest protocols. | **CONFIRMED** |
| `R2-STD-03` | `SOUND-FP` / `FAIL-OPEN` | **CRITICAL** | Scenario/functionality verification gaps: `expect: no_nonce_reuse` misses reused `AES_GCM` nonces; `expect: abort_on_replay` passes on unrelated non-replay aborts; `--input` bypasses `where` constraints; unmatched `functionality` inputs silently pass (`rc=0`); `run_scenario` drops `s.logs`. | **CONFIRMED** |
| `R2-STD-04` | `SOUND-FP` | **CRITICAL** | `BLS12_381` trailing-byte signature, public-key, and `GT` malleability: `verify(pk_bytes \|\| "deadbeef", msg, sig_bytes \|\| "cafebabe") == true`, breaking SUF-CMA; `is_on_curve` accepts trailing garbage that fails `==`; `hash_to_g1` accepts empty DST (violating RFC 9380 §3.1). | **CONFIRMED** |
| `R2-STD-05` | `SOUND-FP` | **CRITICAL** | `SigmaBullets.verify_ipa` (both Layer-1 `.oven` and Rust reference) never validates `proof["inner_product"]`, returning `true` for arbitrary forged inner-product claims (`999999999` vs `70`) in both 1-arg and 2-arg modes. | **CONFIRMED** |
| `R2-STD-06` | `SOUND-FP` | **CRITICAL** | `merkle_root` suffers from Bitcoin CVE-2012-2459 odd-leaf duplication collisions (`merkle_root(["a","b","c"]) == merkle_root(["a","b","c","c"])`) in both Layer-1 `.oven` (`n <= 512`) and Layer-0 parallel Rust (`n = 513` vs `514`), breaking `CRHF`. | **CONFIRMED** |
| `R2-STD-07` | `SOUND-FP` | **CRITICAL** | `Poseidon2.hash` suffers from trivial byte-length, leading-zero, cross-type, and chunk-boundary collisions (`Hex("00") == Hex("0000") == Hex("00000000000000")`, `Hex("01") == Hex("0001")`, `"a" == 97 == Hex("61")`, `("abcdefg","h") == "abcdefgh"`) and outputs only 64 bits. | **CONFIRMED** |
| `R2-STD-08` | `SOUND-FP` | **HIGH** | `FROST` & `AdaptorSig` SUF-CMA scalar malleability (`z + order`, `z - order` verify `true`), `AdaptorSig.pre_verify` accepts `(O, O, {R: O, T: O, s_hat: 0})` and trivial `T = O`, `AdaptorSig.extract` ignores `R_sig`, and `FROST.sign_share` accepts `< t` signers and `id = 0`. | **CONFIRMED** |
| `R2-STD-09` | `SOUND-FP` / `FAIL-OPEN` | **HIGH** | `ABE.encrypt` and `IPFE.encrypt` accept identity public keys (`O_G2`/`1_GT` and `O_Ristretto`), collapsing confidentiality so zero-secret forged keys decrypt arbitrary ciphertexts without `msk`. | **CONFIRMED** |
| `R2-STD-10` | `SOUND-FP` / `FAIL-OPEN` | **HIGH** | RSW `TLP.lock` accepts `T = 0`, prime `N = 17` (contradicting its own error string), even `N = 16` (collapsing `T = 1,000,000` to `k = 1` in $O(1)$), and silently falls back on invalid `phi_N`; `LatticeTLP.setup` accepts composite `q = 32`. | **CONFIRMED** |
| `R2-STD-11` | `ROBUSTNESS` | **HIGH** | Live Rust panics (`rc = 101`): `PathORAM.access` panics with `index out of bounds` (`usize::MAX`) on crafted `height = 64` or negative `pos_map` leaf `-1`; `pad_10star(Hex(""), 2 ^ 64)` wraps `blk` to `0` and panics with division by zero. | **CONFIRMED** |
| `R2-STD-12` | `SOUND-FP` / `FAIL-OPEN` | **MED** | Domain-separation & serialization ambiguities: `transcript_encode(["a"]) == transcript_encode([Hex("61")]) == transcript_encode([97])`; `RandomOracle` multi-arg concatenation collision `RO("a","bc") == RO("ab","c")`; `goldreich_levin_bit(-5, 3) == goldreich_levin_bit(5, 3)`; `Hex("abc")` and `from_bits([1])` silently zero-pad. | **CONFIRMED** |
| `R2-STD-13` | `DRIFT` / `FAIL-OPEN` | **MED** | `TraitorTracing.trace_keys` ignores `msk` secret keys (accepts dummy `{ "n": 8 }`), `iO.check_equiv` returns `true` vacuously on empty domain `0`/`[]`, and `std.legacy.RC4.encrypt(key, data)` silently reverses `(pt, key)` order vs `DES`/`TripleDES`/`AES_CBC_NoMAC`. | **CONFIRMED** |

---

## 2. Detailed Findings (§6 Format)

### `R2-STD-01` — Scenario `[seed = ...]` Headers Are Dead Code Under Default `oven roast --scenario`
- **Class:** `SOUND-FP` / `FAIL-OPEN`
- **Severity:** **CRITICAL**
- **Location:** `compiler/crates/proofoven-eval/src/eval.rs:5957-5968`
- **Code Snippet (`eval.rs:5957-5968`):**
  ```rust
  pub fn run_scenario(&mut self, sc: &ScenarioDef) -> Result<Value, String> {
      let explicit_seed = self.opts.seed_explicit || self.opts.seed != EvalOptions::default().seed;
      let seed = if self.opts.random_inputs {
          match sc.seed {
              Some(sc_s) => sc_s ^ self.opts.seed.wrapping_mul(0x9E37_79B9_7F4A_7C15),
              None => self.opts.seed,
          }
      } else if explicit_seed {
          self.opts.seed
      } else {
          sc.seed.unwrap_or(self.opts.seed)
      };
  ```
- **Observed vs. Expected:**
  - When a user invokes `oven roast --scenario seeded file.oven` without `--seed`, the CLI initializes `opts.seed` from 256-bit OS entropy (`seed_explicit = false`, `seed = <random u64>`).
  - Because `self.opts.seed != EvalOptions::default().seed` is true with probability $1 - 2^{-64}$, `explicit_seed` evaluates to `true` even when `--seed` was NOT passed on the CLI. Consequently, `sc.seed` (`[seed = 999]`, `[seed = 0x1001]`, etc.) is **never used**, and every deterministic scenario produces nondeterministic results across repeated runs.
  - Expected: Scenario header `[seed = N]` must take precedence whenever `self.opts.seed_explicit == false`; CLI `--seed` overrides only when `self.opts.seed_explicit == true`.
- **Minimal Repro & Command:**
  ```oven
  // repro_seed.oven
  protocol SeedProto:
    parties: [Alice]
    round 1:
      Alice:
        x <-$ Z(1000000000)
        output x

  scenario "seeded" for SeedProto [seed = 999]:
    expect: no_abort
  ```
  - Command (run twice):
    `compiler/target/release/oven --format plain roast --scenario seeded repro_seed.oven`
  - Real Output (Run 1 vs Run 2):
    ```text
    Run 1: Result  {Alice: {output: 599542597 (mod 1000000000), ...}}
    Run 2: Result  {Alice: {output: 985368225 (mod 1000000000), ...}}
    ```
  - Ground truth: A deterministic PRNG seeded with fixed `999` must return the exact same element of `Z(1000000000)` on every invocation.
- **Control:** Passing `--seed 123` explicitly produces `383448266 (mod 1000000000)` deterministically on every run.
- **Family Search:** Affects every `scenario "... [seed = ...]"` file across `tests/` and `benchmarks/` (including `tests/phase01/large_cases/lc02_psi_suite.oven:205-296`, `tests/phase01/algorithms/psi_ca.oven:68-80`, `tests/phase01/algorithms/schnorr_and_ot.oven:95`).
- **Proposed Fix:** Change `eval.rs:5958` to `let explicit_seed = self.opts.seed_explicit;` (never infer CLI explicitness from `opts.seed != EvalOptions::default().seed` when `opts.seed` is populated by OS entropy).

---

### `R2-STD-02` — Scenario `coins` Double-Push Hijacks Subsequent Random Draws & Causes False `no_nonce_reuse` Failure
- **Class:** `SOUND-FN` / `SOUND-FP`
- **Severity:** **HIGH**
- **Location:**
  - `compiler/crates/proofoven-eval/src/eval.rs:6006-6016`
  - `compiler/crates/proofoven-eval/src/eval.rs:2955-2984` (`take_pinned_coin`)
- **Code Snippet (`eval.rs:6008-6015`):**
  ```rust
  s.coin_pins
      .entry((party.clone(), rd))
      .or_default()
      .push_back(val.clone());
  s.coin_pins
      .entry((format!("{party}:{label}"), rd))
      .or_default()
      .push_back(val);
  ```
- **Observed vs. Expected:**
  - Declaring a single pinned coin `Alice.coins("x", round = 1) = 777777` pushes `777777` **twice** into `s.coin_pins`: once under `("Alice", 1)` and once under `("Alice:x", 1)`.
  - When `x <-$ Z(1000000)` executes, `take_pinned_coin` pops from `("Alice:x", 1)`, leaving the duplicate copy in `("Alice", 1)`. When the next unrelated draw `y <-$ Z(1000000)` executes in the same round, `take_pinned_coin` pops the leftover `777777` from `("Alice", 1)`, silently forcing `y = 777777 == x` and causing `expect: no_nonce_reuse` to **falsely fail** on an honest protocol!
  - Expected: Pinning a labeled coin `Alice.coins("x", round = 1)` must pin **only** one draw (specifically matching `"x"` if labeled, or popping from both maps atomically), never duplicating the value into unrelated draws.
- **Minimal Repro & Command:**
  ```oven
  // repro_coins.oven
  protocol CoinTest:
    parties: [Alice]
    round 1:
      Alice:
        x <-$ Z(1000000)
        y <-$ Z(1000000)
        output (x, y)

  scenario "pin_one_coin" for CoinTest [seed = 42]:
    inputs:
      Alice.coins("x", round = 1) = 777777
    expect: no_abort

  scenario "pin_one_coin_reuse" for CoinTest [seed = 42]:
    inputs:
      Alice.coins("x", round = 1) = 777777
    expect: no_nonce_reuse, no_abort
  ```
  - Command 1: `compiler/target/release/oven --format plain roast --scenario pin_one_coin repro_coins.oven`
    ```text
    Result  {Alice: {output: (777777, 777777), ...}}
    ```
  - Command 2: `compiler/target/release/oven --format plain roast --scenario pin_one_coin_reuse repro_coins.oven`
    ```text
    error: scenario 'pin_one_coin_reuse' expect `no_nonce_reuse` failed: coin `777777` reused by Alice and Alice
    (exit code 1)
    ```
  - Ground truth: Independent uniform draw `y <-$ Z(1000000)` has probability $10^{-6}$ of equaling `777777`; pinning only `x` must not overwrite `y`.
- **Control:** Removing `Alice.coins("x", round = 1) = 777777` produces distinct random `(x, y)` and passes `expect: no_nonce_reuse`.
- **Family Search:** Any protocol drawing ≥ 2 random values in a round with at least one `party.coins("label", round = r)` pin is corrupted identically.
- **Proposed Fix:** Store labeled pins only under `(party, round)` as `VecDeque<(Option<String>, Value)>` (or remove from both indices on consumption) so each `coins(...)` binding is consumed at most once.

---

### `R2-STD-03` — Scenario `expect` / `--input` / `functionality` Fail-Open Gaps (`no_nonce_reuse`, `abort_on_replay`, `where` Bypass, Unmatched Inputs, Swallowed Logs)
- **Class:** `SOUND-FP` / `FAIL-OPEN`
- **Severity:** **CRITICAL**
- **Location:**
  - `compiler/crates/proofoven-eval/src/eval.rs:6022-6030` (`--input` override skips `where`)
  - `compiler/crates/proofoven-eval/src/eval.rs:6315-6388` (`no_nonce_reuse` & `abort_on_replay`)
  - `compiler/crates/proofoven-eval/src/eval.rs:6412-6414` (`run_scenario` drops `s.logs`)
  - `compiler/crates/proofoven-eval/src/eval.rs:7155-7180` (`exec_functionality_instance_named_inputs` ignores `matched == false`)
- **Code Snippet (`eval.rs:6315-6387` & `7169-7176`):**
  ```rust
  Expr::Ident(name) if name == "no_nonce_reuse" => {
      let mut seen: BTreeMap<String, String> = BTreeMap::new();
      for (party, pv) in &s.party_views {
          for (_label, coin) in &pv.coins { ... }
      }
  }
  // ...
  let aborted_round = s.trace.iter().rev().find_map(|ev| {
      if ev.kind == "abort" && ev.party.as_deref() == Some(party.as_str())
         && round.is_none_or(|r| ev.round == r) { Some(ev.round) } else { None }
  });
  ```
- **Observed vs. Expected:**
  1. **`expect: no_nonce_reuse` misses actual cryptographic nonce reuse:** It only compares stringified `PartyView.coins` (distinct `<-$` draws). Reusing the exact same `96`-bit nonce `n` across two `AES_GCM.encrypt(k, n, ...)` calls silently passes (`rc=0`).
  2. **`expect: abort_on_replay(Bob, round = 2)` passes on ANY unrelated abort:** Even with zero `attack` block and zero replayed messages, `verify 1 == 2 else abort("unrelated_error")` in round 2 satisfies `abort_on_replay(Bob, round = 2)` (`rc=0`).
  3. **`--input` override silently bypasses `where` constraints:** `eval.rs:6022` removes `override_vals` and `continue`s before checking `InputBindKind::Random { constraint, .. }`, so `--input Alice.v=5` passes `where Alice.v >= 50` (`rc=0`, outputs `5`).
  4. **Unmatched `functionality` inputs silently pass:** `exec_functionality_instance_named_inputs` discards the `bool` `matched` return value of `dispatch_functionality_input`, so a typo `A.Putt = 5` (when the handler is `on input(A, Put(x))`) exits `0` with unchanged state `s = 0` and empty output.
  5. **`run_scenario` drops `s.logs`:** `eval.rs:6412-6414` merges `op_count`, `party_views`, and `trace` back to `self`, omitting `self.logs.extend(s.logs)`, silently swallowing all `print(...)` output during scenario execution.
  6. **Silent skip without `--scenario`:** `lib.rs:58` runs scenarios on `oven roast file.oven` only if `--scenario`, `--input`, `--random-inputs`, or `--gen` is passed; plain `oven roast file.oven` on a file containing `scenario ... expect: 1 == 2` executes `0 ops` and exits `0`.
- **Minimal Repro & Commands:**
  - (a) Nonce reuse missed:
    ```oven
    protocol BadNonce:
      parties: [Alice]
      round 1:
        Alice:
          k <-$ Bits(128)
          n <-$ Bits(96)
          (c1, t1) = AES_GCM.encrypt(k, n, Hex(""), Utf8("msg1"))
          (c2, t2) = AES_GCM.encrypt(k, n, Hex(""), Utf8("msg2"))
          output (c1, c2)
    scenario "check_nonce_reuse" for BadNonce [seed = 1]:
      expect: no_nonce_reuse, no_abort
    ```
    Command: `compiler/target/release/oven --format plain roast --scenario check_nonce_reuse repro_nonce.oven` -> `rc=0`, `Result {Alice: {output: (0x5559232b, 0x55592328), ...}}`.
  - (b) False `abort_on_replay` pass:
    ```oven
    protocol UnrelatedAbort:
      parties: [Alice, Bob]
      round 1:
        Alice:
          x = 1
        Alice -> Bob: x
      round 2:
        Bob:
          verify 1 == 2 else abort("unrelated_error")
          output 1
    scenario "fake_replay_pass" for UnrelatedAbort [seed = 1]:
      expect: abort_on_replay(Bob, round = 2)
    ```
    Command: `compiler/target/release/oven --format plain roast --scenario fake_replay_pass repro_replay.oven` -> `rc=0`, `Result {aborted: "unrelated_error", ...}`.
  - (c) `--input` bypassing `where`:
    `compiler/target/release/oven --format plain roast --input Alice.v=5 --scenario where_test repro_where.oven` -> `rc=0`, `Inputs: v=5`, `Outputs: 5` (violating `where Alice.v >= 50`).
  - (d) Unmatched `functionality` typo:
    `A.Putt = 5` on `functionality F_Store` with `on input(A, Put(x))` -> `rc=0`, `state: {s: 0}, delivered: {}`.
- **Control:** `expect: 1 == 2` with `--scenario` fails with `rc=1`; `expect: no_abort` on an aborting protocol fails with `rc=1`.
- **Family Search:** Applies across all `scenario` and `functionality` executions in `eval.rs` (`run_scenario`, `exec_functionality_instance_named_inputs`) and `runner.rs` (`sweep_file`).
- **Proposed Fix:** (1) Track `(key, nonce)` tuples across all AEAD/cipher calls in `EvalSession` for `no_nonce_reuse`. (2) Require an active `attack_inject` event targeting `(party, round)` (plus an honest no-attack control run not aborting) for `abort_on_replay`. (3) Validate `--input` overrides against any declared `where` constraint. (4) Fail with an explicit diagnostic when a scenario supplies an input to a `functionality` that matches zero handlers. (5) Propagate `self.logs.extend(s.logs)` in `run_scenario`.

---

### `R2-STD-04` — `BLS12_381` Trailing-Byte Signature, Public-Key & `GT` Malleability (+ Empty DST Accepted)
- **Class:** `SOUND-FP`
- **Severity:** **CRITICAL**
- **Location:**
  - `compiler/crates/proofoven-eval/src/stdlib/crypto.rs:2482-2550` (`value_to_bls_g1_affine`, `value_to_bls_g2_affine`, `value_to_bls_gt`)
  - `compiler/crates/proofoven-eval/src/stdlib/crypto.rs:2565-2580` (`bls_hash_to_g1_affine_with_dst`)
- **Code Snippet (`crypto.rs:2482-2501`):**
  ```rust
  let slice = bytes_cow.as_ref();
  if slice.len() == 48 {
      ...
  }
  G1Affine::deserialize_compressed(slice)
      .map_err(|e| format!("invalid BLS12_381 G1 point (curve/subgroup check failed): {e}"))
  ```
- **Observed vs. Expected:**
  - `ark_serialize::CanonicalDeserialize::deserialize_compressed(&[u8])` reads from `&[u8]` as an `io::Read`, consuming exactly 48 bytes (`G1`), 96 bytes (`G2`), or 576 bytes (`GT`) and **silently ignoring any trailing bytes**.
  - Consequently, appending arbitrary garbage (`Hex("deadbeef")`, `Hex("cafebabe")`) to any valid BLS public key or signature still passes `BLS12_381.verify(pk_bytes || garbage1, msg, sig_bytes || garbage2) == true` — breaking SUF-CMA strong unforgeability and canonical serialization (IETF draft-irtf-cfrg-bls-signature §2.5 requires exact 48/96-byte compressed encodings).
  - Likewise, `BLS12_381.is_on_curve` returns `true` for forged G1/G2/GT maps whose `"bytes"` field has trailing garbage, while `gt_tr == gt` returns `false` (breaking equality vs group semantics).
  - Additionally, `BLS12_381.hash_to_g1(Utf8("abc"), Hex(""))` accepts an empty DST, violating RFC 9380 §3.1 (`len(DST) >= 1`).
- **Minimal Repro & Command:**
  ```oven
  // repro_bls_mall.oven
  let g1 = BLS12_381.g1()
  let g2 = BLS12_381.g2()
  let gt = BLS12_381.pairing(g1, g2)
  let pk = BLS12_381.scalar_mul_g2(g2, 424242)
  let sig = BLS12_381.sign(424242, Utf8("hello bls"))
  print("verify_trailing=" + str(BLS12_381.verify(pk["bytes"] || Hex("deadbeef"), Utf8("hello bls"), sig["bytes"] || Hex("cafebabe"))))
  let gt_tr = { "__type": "ECPoint", "curve": "BLS12_381_GT", "inf": false, "bytes": gt["bytes"] || Hex("deadbeef") }
  print("gt_tr_on_curve=" + str(BLS12_381.is_on_curve(gt_tr)) + ",eq_gt=" + str(gt_tr == gt))
  print("empty_dst=" + str(BLS12_381.is_on_curve(BLS12_381.hash_to_g1(Utf8("abc"), Hex("")))))
  ```
  - Command: `compiler/target/release/oven --format plain roast repro_bls_mall.oven`
  - Real Output:
    ```text
    verify_trailing=true
    gt_tr_on_curve=true,eq_gt=false
    empty_dst=true
    ```
  - Ground truth: IETF BLS signature spec & Zcash BLS12-381 serialization require exact lengths `G1 = 48B`, `G2 = 96B`, `GT = 576B`; RFC 9380 §3.1 requires `len(DST) >= 1`.
- **Control:** Valid 48B/96B subgroup checks reject order-3 G1 torsion point `Hex("80" || 00^47)` (`is_on_curve == false`, `verify == false`) and reject identity PK (`verify(id2, msg, id1) == false`).
- **Family Search:** Affects all three BLS12-381 deserializers (`value_to_bls_g1_affine`, `value_to_bls_g2_affine`, `value_to_bls_gt`) and every caller (`BLS12_381.verify`, `pairing`, `pairing_check`, `add_g1/g2`, `scalar_mul_g1/g2`, `gt_mul`, `gt_pow`, `is_on_curve`, `ABE.decrypt`).
- **Proposed Fix:** Enforce exact byte lengths (`slice.len() == 48` for G1, `slice.len() == 96` for G2, `slice.len() == 576` for GT) before calling `deserialize_compressed`, and reject empty DST in `bls_hash_to_g1_affine_with_dst`.

---

### `R2-STD-05` — `SigmaBullets.verify_ipa` Never Validates `proof["inner_product"]`
- **Class:** `SOUND-FP`
- **Severity:** **CRITICAL**
- **Location:**
  - `compiler/crates/proofoven-eval/stdlib/zk_and_helpers.oven:267-366`
  - `compiler/crates/proofoven-eval/src/stdlib/crypto.rs:5153-5260` (identical bug in Rust reference)
- **Code Snippet (`zk_and_helpers.oven:267-295, 363-366`):**
  ```oven
  fn verify_ipa(proof, has_expected_commit: Bool, expected_commit) -> Bool:
    ...
    // Checks __type, n, commitment, L, R, a_final, b_final — NEVER reads proof["inner_product"]!
    ab = (a_final * b_final) % l_ord
    rhs = (a_final * g_vec[0]) + (b_final * h_vec[0]) + (ab * u_gen)
    return __l0_ec_ed_encode(p_cur) == __l0_ec_ed_encode(rhs)
  ```
- **Observed vs. Expected:**
  - `SigmaBullets.prove_ipa(a, b)` commits to $P = \langle a, G \rangle + \langle b, H \rangle + \langle a, b \rangle U$ and returns `"inner_product": ip` inside the proof map, with no separate public-input commitment to $\langle a, G \rangle + \langle b, H \rangle$ vs `ip`.
  - `SigmaBullets.verify_ipa` completely ignores `proof["inner_product"]`. An adversary can replace `proof["inner_product"]` (true value `70`) with ANY forged value (`999999999`) and pass BOTH `SigmaBullets.verify_ipa(tampered_ipa)` and `SigmaBullets.verify_ipa(commit, tampered_ipa)` as `true`.
  - Expected: Per Bulletproofs (Bünz et al., IEEE S&P 2018 §3), the verifier takes the public commitment $C_v = \langle a, G \rangle + \langle b, H \rangle$ and claimed inner product $c$ separately, forms $P = C_v + c \cdot U$ itself, and binds $c$ into the Fiat-Shamir transcript.
- **Minimal Repro & Command:**
  ```oven
  // repro_ipa.oven
  let ipa = SigmaBullets.prove_ipa([1, 2, 3, 4], [5, 6, 7, 8])
  let tampered = {
    "__type": "IPAProof", "scheme": ipa["scheme"], "n": ipa["n"],
    "commitment": ipa["commitment"], "inner_product": 999999999,
    "L": ipa["L"], "R": ipa["R"], "a_final": ipa["a_final"], "b_final": ipa["b_final"]
  }
  print("real_ip=" + str(ipa["inner_product"]))
  print("verify_tampered_1arg=" + str(SigmaBullets.verify_ipa(tampered)))
  print("verify_tampered_2arg=" + str(SigmaBullets.verify_ipa(ipa["commitment"], tampered)))
  ```
  - Command: `compiler/target/release/oven --format plain --seed 42 roast repro_ipa.oven`
  - Real Output:
    ```text
    real_ip=70
    verify_tampered_1arg=true
    verify_tampered_2arg=true
    ```
  - Ground truth: $\langle [1,2,3,4], [5,6,7,8] \rangle = 5 + 12 + 21 + 32 = 70 \ne 999999999$.
- **Control:** Flipping `a_final` to `a_final + 1` causes `SigmaBullets.verify_ipa` to return `false`.
- **Family Search:** Present identically in Layer-1 `zk_and_helpers.oven:267-366` and Layer-0 Rust reference `crypto.rs:5153-5260`, and exposed via both `SigmaBullets.verify_ipa` and `ZKP.verify_ipa`.
- **Proposed Fix:** Commit separately to vector commitment $C_{ab} = \langle a, G \rangle + \langle b, H \rangle$, reconstruct $P = C_{ab} + c \cdot U$ inside `verify_ipa` from the claimed `inner_product` $c$, bind $(C_{ab}, c)$ into the Fiat-Shamir transcript, and require `0 <= a_final, b_final < l_ord`.

---

### `R2-STD-06` — `merkle_root` Bitcoin CVE-2012-2459 Odd-Leaf Duplication Collision (Both Layer-1 & Parallel Rust)
- **Class:** `SOUND-FP`
- **Severity:** **CRITICAL**
- **Location:**
  - `compiler/crates/proofoven-eval/stdlib/zk_and_helpers.oven:445-451`
  - `compiler/crates/proofoven-eval/src/gpu_kernels.rs:2114-2119` (`merkle_root_blake3`)
- **Code Snippet (`zk_and_helpers.oven:445-451`):**
  ```oven
  while len(level) > 1 @ expected_iters(16):
    lvl_len = len(level)
    if (lvl_len % 2) == 1:
      level = push(level, level[lvl_len - 1])
      lvl_len = lvl_len + 1
  ```
- **Observed vs. Expected:**
  - Duplicating the last node on every odd-length tree level causes trivial second-preimage / collision pairs for every non-power-of-2 leaf list (Bitcoin CVE-2012-2459): `merkle_root(["a", "b", "c"]) == merkle_root(["a", "b", "c", "c"])`, and identically in the parallel Rust kernel for `n > 512` (`513` leaves vs `514` leaves with the last leaf repeated).
  - This directly falsifies the collision-resistance assumption claimed for `merkle_root` in `zk_and_helpers.oven:548-553` (`H_Merkle_Binding`).
  - Expected: Collision-resistant Merkle trees (e.g., RFC 6962 Certificate Transparency / BLAKE3 tree mode) either promote an unpaired node without duplication or domain-separate / commit to the leaf count `n`.
- **Minimal Repro & Command:**
  ```oven
  // repro_merkle.oven
  print("3_eq_4=" + str(merkle_root(["a", "b", "c"]) == merkle_root(["a", "b", "c", "c"])))
  let big513 = []
  let i = 0
  while i < 513:
    big513 = push(big513, "leaf" + str(i))
    i = i + 1
  let big514 = push(big513, "leaf512")
  print("513_eq_514=" + str(merkle_root(big513) == merkle_root(big514)))
  ```
  - Command: `compiler/target/release/oven --format plain roast repro_merkle.oven`
  - Real Output:
    ```text
    3_eq_4=true
    513_eq_514=true
    ```
  - Ground truth: Distinct lists `["a", "b", "c"] != ["a", "b", "c", "c"]` must not trivially produce identical cryptographic Merkle roots.
- **Control:** `merkle_root(["a", "b"]) != merkle_root(["a", "b", "c"])` (`true`) and `merkle_root(["a"]) != merkle_root(["a", "a"])` (`true`, because `n = 1` skips the `while len(level) > 1` loop).
- **Family Search:** Identical odd-node duplication exists in both `stdlib/zk_and_helpers.oven:447-450` and `src/gpu_kernels.rs:2115-2119`.
- **Proposed Fix:** Use RFC 6962 unbalanced Merkle tree construction (split at largest power of 2 `< n`) or promote unpaired nodes and domain-separate the root with the leaf count `len(leaves)`.

---

### `R2-STD-07` — `Poseidon2.hash` Trivial Byte-Length, Leading-Zero, Cross-Type & Chunk-Boundary Collisions
- **Class:** `SOUND-FP`
- **Severity:** **CRITICAL**
- **Location:** `compiler/crates/proofoven-eval/src/stdlib/crypto.rs:6559-6632` (`poseidon2_sponge_hash`, `value_to_goldilocks_elems`)
- **Code Snippet (`crypto.rs:6603-6619`):**
  ```rust
  Value::Bytes(bs) => {
      for chunk in bs.chunks(7) {
          let mut acc = 0u64;
          for &b in chunk {
              acc = (acc << 8) | (b as u64);
          }
          out.push(acc % POSEIDON2_GOLDILOCKS_P);
      }
      Ok(())
  }
  ```
- **Observed vs. Expected:**
  - `value_to_goldilocks_elems` packs each 7-byte chunk of `Bytes`/`Str` into a big-endian integer without encoding byte length or type tags, and recursively flattens lists/tuples/multi-args into one flat `Vec<u64>`.
  - Consequently, trivial distinct inputs collide with zero work:
    - All 1..7-byte zero buffers collide: `Poseidon2.hash(Hex("00")) == Poseidon2.hash(Hex("0000")) == Poseidon2.hash(Hex("00000000000000")) == 6668428532406076247`.
    - Leading zero bytes are lost: `Poseidon2.hash(Hex("01")) == Poseidon2.hash(Hex("0001")) == 14167251602215435586`.
    - Cross-type collisions: `Poseidon2.hash("a") == Poseidon2.hash(97) == Poseidon2.hash(Hex("61")) == 15947718134028321867`.
    - Multi-arg chunk collisions: `Poseidon2.hash("abcdefg", "h") == Poseidon2.hash("abcdefgh") == 14353342358226766668`.
  - Furthermore, `poseidon2_sponge_hash` squeezes only a single 64-bit Goldilocks field element (`state[0]`), providing only 32-bit birthday collision resistance rather than the 256-bit (4-element) digest required for collision resistance over Goldilocks.
- **Minimal Repro & Command:**
  ```oven
  // repro_poseidon2.oven
  print("h_00=" + str(Poseidon2.hash(Hex("00"))))
  print("h_0000=" + str(Poseidon2.hash(Hex("0000"))))
  print("h_00x7=" + str(Poseidon2.hash(Hex("00000000000000"))))
  print("h_01=" + str(Poseidon2.hash(Hex("01"))))
  print("h_0001=" + str(Poseidon2.hash(Hex("0001"))))
  print("h_str_a=" + str(Poseidon2.hash("a")))
  print("h_int_97=" + str(Poseidon2.hash(97)))
  print("h_bytes_61=" + str(Poseidon2.hash(Hex("61"))))
  print("h_split=" + str(Poseidon2.hash("abcdefg", "h")))
  print("h_join=" + str(Poseidon2.hash("abcdefgh")))
  ```
  - Command: `compiler/target/release/oven --format plain roast repro_poseidon2.oven`
  - Real Output:
    ```text
    h_00=6668428532406076247
    h_0000=6668428532406076247
    h_00x7=6668428532406076247
    h_01=14167251602215435586
    h_0001=14167251602215435586
    h_str_a=15947718134028321867
    h_int_97=15947718134028321867
    h_bytes_61=15947718134028321867
    h_split=14353342358226766668
    h_join=14353342358226766668
    ```
  - Ground truth: A cryptographic hash function must injectively encode byte lengths and distinct arguments (e.g., 10*1 byte-level padding + type/arity framing) before sponge absorption.
- **Control:** `Poseidon2.permute_inv(Poseidon2.permute([1,2,3,4,5,6,7,8])) == [1,2,3,4,5,6,7,8]` passes (`true`), and `Poseidon2.hash(1) != Poseidon2.hash(2)`.
- **Family Search:** Applies to `Poseidon2(...)`, `Poseidon2.hash(...)`, `std.crypto.Poseidon2.hash(...)`, and `std.hash.Poseidon2.hash(...)`.
- **Proposed Fix:** Prefix each input with a type tag and exact byte/element length before packing into Goldilocks limbs (or apply `0x01` byte padding before 7-byte chunking), and document/expose a 4-limb (256-bit) digest mode for collision-resistant use.

---

### `R2-STD-08` — `FROST` & `AdaptorSig` SUF-CMA Scalar Malleability, Unchecked Pre-Sig/Extraction & Threshold/ID Validation Gaps
- **Class:** `SOUND-FP`
- **Severity:** **HIGH**
- **Location:**
  - `compiler/crates/proofoven-eval/stdlib/frontier_advanced.oven:168-235`
  - `compiler/crates/proofoven-eval/stdlib/frontier_modes.oven:220-265`
  - `compiler/crates/proofoven-eval/src/stdlib/frontier.rs:2555-2700` (identical in Rust reference)
- **Code Snippet (`frontier_advanced.oven:218-235`, `frontier_modes.oven:220-263`):**
  ```oven
  // FROST.verify — no check 0 <= z < l_ord!
  lhs = z * g
  rhs = r_pt + c * group_pk
  return lhs == rhs

  // AdaptorSig.extract — ignores r_sig and stmt_t completely!
  fn extract(pre_sig, sig) -> Int:
    (ok_u, r_pt, stmt_t, s_hat) = __l0_unpack_adaptor_presig(pre_sig)
    (ok_s, r_sig, s) = __l0_unpack_schnorr_sig(sig)
    l_ord = Ristretto255.order()
    return (s - s_hat) % l_ord
  ```
- **Observed vs. Expected:**
  - Distinct from `DEEP-EVAL-06` (which reported `(O, 0)` on `FROST.verify` and `AdaptorSig.verify`):
    1. **SUF-CMA scalar malleability:** Neither `FROST.verify`, `AdaptorSig.verify`, nor `AdaptorSig.pre_verify` enforces canonical scalar range `0 <= z < l_ord`. Given any valid signature `(R, z)`, both `(R, z + order)` and `(R, z - order)` verify as `true` (contrast `SigmaBullets.verify:154` which checks `if z >= l_ord: return false`).
    2. **`AdaptorSig.pre_verify` identity forgery & trivial statement:** `AdaptorSig.pre_verify(O, O, msg, {R: O, T: O, s_hat: 0})` returns `true`, and `AdaptorSig.pre_sign`/`pre_verify` accept trivial statement `T = O` (where witness `t = 0` is public!).
    3. **`AdaptorSig.extract` unvalidated:** `AdaptorSig.extract(ps, (G, 12345))` never checks `r_sig == r_pt + stmt_t` or `t * G == stmt_t`, silently returning an arbitrary garbage scalar.
    4. **`FROST.sign_share` & `aggregate` validation gaps:** `FROST.sign_share` accepts fewer than `t` commitments (1-of-3 in a `t = 2` group) and accepts participant `id = 0` (the secret polynomial's constant term `f(0) = sk`!); `FROST.aggregate` neither validates `len(zs) == len(all_comms)` nor verifies partial signatures against signer public keys `pk_i` (RFC 9591 §5.3).
- **Minimal Repro & Command:**
  ```oven
  // repro_frost_adaptor.oven
  import std.adv.FROST
  import std.adv.AdaptorSig
  let (gpk, shares) = FROST.keygen(2, 3)
  let (n1, c1) = FROST.nonce_commit(shares[0])
  let (n2, c2) = FROST.nonce_commit(shares[1])
  let comms = [c1, c2]
  let z1 = FROST.sign_share(shares[0], n1, comms, Utf8("hello frost"))
  let z2 = FROST.sign_share(shares[1], n2, comms, Utf8("hello frost"))
  let sig = FROST.aggregate(comms, [z1, z2], Utf8("hello frost"))
  let l_ord = Ristretto255.order()
  print("frost_z_plus_l=" + str(FROST.verify(gpk, Utf8("hello frost"), (sig[0], sig[1] + l_ord))))
  print("frost_z_minus_l=" + str(FROST.verify(gpk, Utf8("hello frost"), (sig[0], sig[1] - l_ord))))
  let (sk, pk) = AdaptorSig.keygen()
  let (t_wit, T_stmt) = AdaptorSig.gen_statement()
  let ps = AdaptorSig.pre_sign(sk, T_stmt, Utf8("swap"))
  let asig = AdaptorSig.adapt(ps, t_wit)
  let id = Ristretto255.identity()
  print("adaptor_s_plus_l=" + str(AdaptorSig.verify(pk, Utf8("swap"), (asig[0], asig[1] + l_ord))))
  print("adaptor_pre_verify_zero=" + str(AdaptorSig.pre_verify(id, id, Utf8("forged"), { "R": id, "T": id, "s_hat": 0 })))
  print("adaptor_pre_verify_idT=" + str(AdaptorSig.pre_verify(pk, id, Utf8("zeroT"), AdaptorSig.pre_sign(sk, id, Utf8("zeroT")))))
  print("adaptor_extract_bogus=" + str(AdaptorSig.extract(ps, (Ristretto255.generator(), 12345))))
  ```
  - Command: `compiler/target/release/oven --format plain --seed 42 roast repro_frost_adaptor.oven`
  - Real Output:
    ```text
    frost_z_plus_l=true
    frost_z_minus_l=true
    adaptor_s_plus_l=true
    adaptor_pre_verify_zero=true
    adaptor_pre_verify_idT=true
    adaptor_extract_bogus=4688312721235227855470986031411575970982973041581516534771892203577984143860
    ```
  - Ground truth: RFC 9591 §5.3 / BIP-340 / Schnorr SUF-CMA require canonical `0 <= z < order`, non-identity `pk`/`T`, `len(comms) >= t`, `1 <= id <= n`, and `R_sig == R_pre + T` + `t * G == T` on witness extraction.
- **Control:** Tampering `msg` fails `FROST.verify` and `AdaptorSig.verify` (`false`); honest `AdaptorSig.extract(ps, asig) == t_wit` (`true`).
- **Family Search:** Present identically in both Layer-1 `.oven` (`frontier_advanced.oven`, `frontier_modes.oven`) and Rust reference `frontier.rs`.
- **Proposed Fix:** Enforce `0 <= z < l_ord` and non-identity `pk`/`R`/`T` in `FROST.verify`, `AdaptorSig.verify`, `AdaptorSig.pre_verify`, and `AdaptorSig.pre_sign`; verify `r_sig == r_pt + stmt_t` and `t * G == stmt_t` in `AdaptorSig.extract`; enforce `1 <= id <= n` and `len(comms) >= t` in `FROST.sign_share` and `len(zs) == len(comms)` in `FROST.aggregate`.

---

### `R2-STD-09` — `ABE.encrypt` and `IPFE.encrypt` Accept Identity Public Keys, Collapsing Confidentiality
- **Class:** `SOUND-FP` / `FAIL-OPEN`
- **Severity:** **HIGH**
- **Location:**
  - `compiler/crates/proofoven-eval/stdlib/frontier_advanced.oven:296-310, 397-436`
  - `compiler/crates/proofoven-eval/src/stdlib/frontier.rs:1131-1165, 1301-1340`
- **Code Snippet (`frontier_advanced.oven:397-416`):**
  ```oven
  fn encrypt(pk, required_attrs_val, threshold: Int, msg) -> Map:
    h2 = __l0_map_get(pk, "h2")
    if not __l0_bls_is_g2(h2):
      __l0_fail("ABE.encrypt pk h2 must be a BLS12-381 G2 point")
    egg_alpha = __l0_map_get(pk, "egg_alpha")
    ...
    c_point = BLS12_381.scalar_mul_g2(h2, s)
    kem_gt = BLS12_381.gt_pow(egg_alpha, s)
  ```
- **Observed vs. Expected:**
  - `ABE.encrypt` checks only that `h2` is a `BLS12_381_G2` point — it never rejects `h2 == O_G2` or `egg_alpha == 1_GT`. When `pk = {h2: O_G2, egg_alpha: 1_GT}`, `kem_gt = 1_GT^s = 1_GT` for EVERY random `s`, so the symmetric DEK is a public constant and **any attacker with zero secret keys** can decrypt the ciphertext using a fabricated zero `ABE_SK` (`D = O_G1, d_a = O_G1, dp_a = O_G2`).
  - Similarly, `IPFE.encrypt` never validates that `pk["h"]` elements are non-identity Ristretto255 points. When `pk = {dim: 2, h: [O, O]}`, `ct_i = r * O + x_i * G = x_i * G`, leaking plaintext vector `x` directly via BSGS (`fake_sk = {y: [1, 0], sk_y: 0}` recovers `42` without `msk`).
- **Minimal Repro & Command:**
  ```oven
  // repro_abe_ipfe_idpk.oven
  import std.adv.ABE
  import std.adv.IPFE
  let zero_abe_pk = { "__type": "ABE_PK", "h2": BLS12_381.identity_g2(), "egg_alpha": BLS12_381.gt_identity() }
  let ct_abe = ABE.encrypt(zero_abe_pk, ["A"], 1, "leaked_abe_plaintext")
  let fake_abe_sk = {
    "__type": "ABE_SK", "D": BLS12_381.identity_g1(), "attrs": ["A"],
    "attr_keys": { "A": { "d_a": BLS12_381.identity_g1(), "dp_a": BLS12_381.identity_g2() } }
  }
  print("abe_zero_pk_dec=" + str(ABE.decrypt(fake_abe_sk, ct_abe)))
  let id = Ristretto255.identity()
  let ct_ipfe = IPFE.encrypt({ "__type": "IPFE_PK", "dim": 2, "h": [id, id] }, [42, 7])
  print("ipfe_zero_pk_dec=" + str(IPFE.decrypt({ "__type": "IPFE_SK", "dim": 2, "y": [1, 0], "sk_y": 0 }, ct_ipfe)))
  ```
  - Command: `compiler/target/release/oven --format plain --seed 42 roast repro_abe_ipfe_idpk.oven`
  - Real Output:
    ```text
    abe_zero_pk_dec=leaked_abe_plaintext
    ipfe_zero_pk_dec=42
    ```
  - Ground truth: In BSW07 CP-ABE and ABDP15 DDH-IPFE, public-key components must be non-identity generators of the prime-order subgroup (`h2 != O_G2`, `egg_alpha != 1_GT`, `h_i != O_Ristretto`).
- **Control:** With honestly generated `ABE.setup()` / `IPFE.setup()`, `fake_abe_sk` returns `()` (`None`) and `fake_ipfe_sk` fails BSGS.
- **Family Search:** Present in both Layer-1 `frontier_advanced.oven` and Rust reference `frontier.rs`; `BroadcastEnc.encrypt` also does not reject identity `node_pks[i] == O` (which collapses shared secret to `O`).
- **Proposed Fix:** Reject identity group elements in `ABE.encrypt` (`h2 == O_G2` or `is_gt_identity(egg_alpha)`), `IPFE.encrypt` (`h_i == O` or `!is_on_curve(h_i)`), and `BroadcastEnc.encrypt` (`node_pks[i] == O`).

---

### `R2-STD-10` — RSW `TLP.lock` Accepts `T = 0`, Prime/Even Moduli (`N = 16` Collapses `T = 10^6` to $O(1)$), and Invalid `phi_N`; `LatticeTLP.setup` Accepts Composite `q`
- **Class:** `SOUND-FP` / `FAIL-OPEN`
- **Severity:** **HIGH**
- **Location:**
  - `compiler/crates/proofoven-eval/stdlib/frontier_modes.oven:145-190`
  - `compiler/crates/proofoven-eval/stdlib/pq_tlp.oven:136-148`
  - `compiler/crates/proofoven-eval/src/stdlib/frontier.rs:2169-2215` (identical in Rust reference)
- **Code Snippet (`frontier_modes.oven:145-171`):**
  ```oven
  fn lock(msg, t: Int, n: Int, has_phi: Bool, phi_n: Int) -> Tuple:
    if n < 15:
      __l0_fail("TLP.lock requires composite modulus N >= 15")
    ...
    use_phi = has_phi and tlp_phi_valid(n, phi_n, a)
    if use_phi:
      e_exp = mod_pow(2, t, phi_n)
      k_int = mod_pow(a, e_exp, n)
    else:
      if t < 0 or t > 5000000:
        __l0_fail("TLP.lock T exceeds limit")
      k_int = __l0_seq_square(a, t, n)
  ```
- **Observed vs. Expected:**
  1. Despite its error message `"TLP.lock requires composite modulus N >= 15"`, `TLP.lock` checks ONLY `n < 15`. It silently accepts prime moduli (`N = 17`, where $\phi(N) = N - 1$ is public!) and even moduli (`N = 16`, where Carmichael $\lambda(16) = 4 = 2^2$, so **every** odd `a` satisfies $a^{2^T} \equiv 1 \pmod{16}$ for ALL $T \ge 2$, collapsing a $T = 1{,}000{,}000$ puzzle to $k = 1$ in $O(1)$ time!).
  2. `TLP.lock` accepts `T = 0` (zero sequential squarings, breaking time-lock delay).
  3. Passing an invalid `phi_N = 999` to `TLP.lock` silently falls back to slow sequential squaring instead of rejecting the malformed trapdoor.
  4. `LatticeTLP.setup(8, 32)` checks only `17 <= q <= 1073741823`, accepting composite/power-of-2 moduli `q = 32` (and samples ternary secrets via `raw_s[i] % 3 - 1`, introducing `86/256` vs `85/256` modulo bias).
- **Minimal Repro & Command:**
  ```oven
  // repro_tlp.oven
  import std.adv.TLP
  import std.adv.LatticeTLP
  let (n, phi) = TLP.setup(101, 103)
  let (a0, c0) = TLP.lock("zero_delay", 0, n)
  print("t0=" + str(TLP.unlock(a0, c0, 0, n)))
  let (ap, cp) = TLP.lock("prime_n", 10, 17)
  print("prime17=" + str(TLP.unlock(ap, cp, 10, 17)))
  let (ae, ce) = TLP.lock("even16_collapse", 1000000, 16, 4)
  print("even16_t1M=" + str(TLP.trapdoor_unlock(ae, ce, 1000000, 16, 4)) + ",a=" + str(ae) + ",a^4mod16=" + str(mod_pow(ae, 4, 16)))
  let (aw, cw) = TLP.lock("wrong_phi", 10, n, 999)
  print("wrong_phi=" + str(TLP.unlock(aw, cw, 10, n)))
  let (lpp32, ltd32) = LatticeTLP.setup(8, 32)
  let lpz32 = LatticeTLP.lock(lpp32, "comp_q", 5, ltd32)
  print("ltlp_q32=" + str(LatticeTLP.unlock(lpp32, lpz32)))
  ```
  - Command: `compiler/target/release/oven --format plain --seed 42 roast repro_tlp.oven`
  - Real Output:
    ```text
    t0=zero_delay
    prime17=prime_n
    even16_t1M=even16_collapse,a=7,a^4mod16=1
    wrong_phi=wrong_phi
    ltlp_q32=comp_q
    ```
  - Ground truth: RSW (1996) requires an odd composite RSA modulus $N = pq$ (never prime, never even) and $T \ge 1$; an explicit wrong trapdoor `phi_N` must fail closed.
- **Control:** `TLP.setup(15, 17)` correctly rejects composite `p = 15`; `LatticeTLP.lock` correctly rejects `T = 0`.
- **Family Search:** Identical in Layer-1 `frontier_modes.oven` and Rust reference `frontier.rs:2169-2215`.
- **Proposed Fix:** In `TLP.lock`/`unlock`/`trapdoor_unlock`, require `t >= 1`, `(n % 2) == 1`, and `not is_prime(n)`, and fail immediately if `has_phi` is true and `not tlp_phi_valid(n, phi_n, a)`. In `LatticeTLP.setup`, require `is_prime(q)` and use rejection sampling (`b < 255`) for unbiased ternary coefficients.

---

### `R2-STD-11` — Live Rust Panics (`rc = 101`) in `PathORAM.access` and `pad_10star`
- **Class:** `ROBUSTNESS`
- **Severity:** **HIGH**
- **Location:**
  - `compiler/crates/proofoven-eval/src/stdlib/self_hosted.rs:2758-2822` (`PathORAM.access`)
  - `compiler/crates/proofoven-eval/src/stdlib/text_bytes.rs:480-505` (`pad_10star`)
- **Code Snippet (`self_hosted.rs:2758-2765, 2821`; `text_bytes.rs:495-503`):**
  ```rust
  // self_hosted.rs:2758-2821
  let height = usize::try_from(height_i).map_err(|_| "invalid height".to_string())?;
  let base_leaf = 1usize << height;               // overflows for height >= 64!
  let old_leaf_node = base_leaf + (old_leaf as usize); // wraps for old_leaf < 0!
  ...
  new_tree[idx] = placed;                         // PANIC: idx == usize::MAX!

  // text_bytes.rs:495-503
  let blk = blk_raw as usize;                     // truncates 2^64 to 0!
  bs.push(0x80);
  while bs.len() % blk != 0 {                     // PANIC: divisor of zero!
  ```
- **Observed vs. Expected:**
  - Calling `PathORAM.access` with a state map having `height = 64` or negative `pos_map` leaf `-1` panics the Rust evaluator (`rc = 101`: `index out of bounds: the len is 3 but the index is 18446744073709551615`).
  - Calling `pad_10star(Hex(""), 2 ^ 64)` truncates `i128` to `usize` (`0`) and panics with `attempt to calculate the remainder with a divisor of zero` (`rc = 101`).
  - Expected: Clean runtime `Err(...)` (`rc = 1`), never an uncaught Rust panic.
- **Minimal Repro & Commands:**
  - Repro 1 (`repro_oram_panic.oven`):
    ```oven
    import std.adv.PathORAM
    let st = { "__type": "PathORAMState", "num_blocks": 2, "bucket_size": 2, "height": 1, "num_leaves": 2, "pos_map": [-1, 0], "tree": [[], [], []], "stash": [] }
    let r = PathORAM.access(st, "read", 0)
    ```
    Command: `compiler/target/release/oven --format plain roast repro_oram_panic.oven`
    ```text
    thread 'main' panicked at crates/proofoven-eval/src/stdlib/self_hosted.rs:2821:29:
    index out of bounds: the len is 3 but the index is 18446744073709551615
    (exit code 101)
    ```
  - Repro 2 (`repro_pad10star_panic.oven`):
    ```oven
    let x = pad_10star(Hex(""), 2 ^ 64)
    ```
    Command: `compiler/target/release/oven --format plain roast repro_pad10star_panic.oven`
    ```text
    thread 'main' panicked at crates/proofoven-eval/src/stdlib/text_bytes.rs:501:19:
    attempt to calculate the remainder with a divisor of zero
    (exit code 101)
    ```
- **Control:** `PathORAM.access(st, "read", -1)` and `pad_10star(Hex(""), -1)` cleanly return `rc = 1` with error messages.
- **Family Search:** `frontier.rs:2771-2812` (`oram_access` Rust reference) has the same unchecked `as usize` casts on `height`/`old_leaf`/`new_tree[node - 1]`; `text_bytes.rs:365-408` (`to_bytes_be`/`to_bytes_le`) also lacks `checked_size` upper bounds (allowing OOM via huge `len`).
- **Proposed Fix:** In `PathORAM.access`, validate `1 <= height <= 20`, `num_leaves == 1 << height`, `tree.len() == (1 << (height + 1)) - 1`, `0 <= old_leaf < num_leaves`, and bounds-check `idx < new_tree.len()`. In `pad_10star`, `to_bytes_be`, and `to_bytes_le`, use `checked_size(..., ...)` (rejecting `blk == 0` or `> 1_000_000`).

---

### `R2-STD-12` — Domain-Separation & Serialization Ambiguities (`transcript_encode`, `RandomOracle`, `goldreich_levin_bit`, `Hex`, `from_bits`)
- **Class:** `SOUND-FP` / `FAIL-OPEN`
- **Severity:** **MED**
- **Location:**
  - `compiler/crates/proofoven-eval/src/stdlib/text_bytes.rs:109-129, 429-448, 493-516`
  - `compiler/crates/proofoven-eval/src/stdlib/crypto.rs:4295-4302, 6764-6778`
  - `compiler/crates/proofoven-eval/stdlib/zk_and_helpers.oven:477-490` & `self_hosted.rs:4061-4069`
- **Code Snippet (`text_bytes.rs:505-516`, `crypto.rs:4295-4302`):**
  ```rust
  // transcript_encode: length-prefixed, but NO type tag (uses value_to_bytes_compact!)
  for item in items {
      let encoded = value_to_bytes_compact(item)?;
      out.extend_from_slice(&(encoded.len() as u64).to_be_bytes());
      out.extend_from_slice(&encoded);
  }
  // encode_hash_inputs (used by RandomOracle): raw concatenation without length framing!
  fn encode_hash_inputs(args: &[Value]) -> Result<Vec<u8>, String> {
      let mut buf = Vec::new();
      for a in args { buf.extend_from_slice(&value_to_bytes_compact(a)?); }
      Ok(buf)
  }
  ```
- **Observed vs. Expected:**
  1. `transcript_encode(["a"]) == transcript_encode([Hex("61")]) == transcript_encode([97])` (`true`), breaking cross-type domain separation in Fiat-Shamir transcripts.
  2. `RandomOracle("dom1")("a", "bc") == RandomOracle("dom1")("ab", "c")` (`true`), breaking multi-argument tuple injectivity in `ROM`/`QROM` oracles (a classic Fiat-Shamir / weak-FS bug).
  3. `goldreich_levin_bit(-5, 3) == goldreich_levin_bit(5, 3) == 1` because `__l0_to_bigint_le_bytes` calls `bi.to_bytes_le()` and discards the sign.
  4. `Hex("abc")` silently left-pads odd-length hex to `0x0abc` instead of rejecting invalid hex; `from_bits([1]) == from_bits([1, 0, 0, 0, 0, 0, 0, 0])` (`0x80`) silently right-pads non-multiple-of-8 bit lists.
- **Minimal Repro & Command:**
  ```oven
  // repro_ser.oven
  print("te_str_bytes=" + str(transcript_encode(["a"]) == transcript_encode([Hex("61")])))
  print("te_str_int=" + str(transcript_encode(["a"]) == transcript_encode([97])))
  let ro = RandomOracle("dom1")
  print("ro_concat_coll=" + str(ro("a", "bc") == ro("ab", "c")))
  print("gl_neg=" + str(goldreich_levin_bit(-5, 3) == goldreich_levin_bit(5, 3)))
  print("hex_odd=" + Hex.encode(Hex("abc")))
  print("from_bits_1=" + Hex.encode(from_bits([1])))
  ```
  - Command: `compiler/target/release/oven --format plain roast repro_ser.oven`
  - Real Output:
    ```text
    te_str_bytes=true
    te_str_int=true
    ro_concat_coll=true
    gl_neg=true
    hex_odd=0abc
    from_bits_1=80
    ```
  - Ground truth: Fiat-Shamir transcripts and multi-arg random oracles must be injective over `(type, arity, elements)` to prevent domain-separation collisions; hex decoders (RFC 4648) must reject odd-length strings.
- **Control:** `transcript_encode(["a", "bc"]) != transcript_encode(["ab", "c"])` (`true`) and `Hex("zz")` rejects invalid characters (`rc = 1`).
- **Family Search:** `SHA256`, `SHA3_256`, `BLAKE3`, `std.legacy.MD5`, and `std.legacy.SHA1` share `encode_hash_inputs` for multi-argument calls.
- **Proposed Fix:** Include a 1-byte type tag in `transcript_encode`; length-prefix multi-arg `RandomOracle` inputs (when `pos_args.len() > 1`); reject negative integers in `goldreich_levin_bit`; reject odd-length strings in `Hex.decode` and non-multiple-of-8 lists in `from_bits`.

---

### `R2-STD-13` — `TraitorTracing.trace_keys` Ignores `msk`, `iO.check_equiv` Vacuous on Empty Domain, and `std.legacy.RC4` Reversed Arg Order
- **Class:** `DRIFT` / `FAIL-OPEN`
- **Severity:** **MED**
- **Location:**
  - `compiler/crates/proofoven-eval/stdlib/frontier_modes.oven:578-605` (`TraitorTracing.trace_keys`)
  - `compiler/crates/proofoven-eval/stdlib/frontier_advanced.oven:832-860` (`iO.check_equiv`)
  - `compiler/crates/proofoven-eval/src/stdlib/legacy.rs:1358-1365` (`std.legacy.RC4.encrypt`)
- **Code Snippet (`frontier_modes.oven:584-586`, `legacy.rs:1358-1365`):**
  ```oven
  // TraitorTracing.trace_keys: msk is NEVER verified or used except for msk["n"] == n!
  n = __l0_map_get(pk, "n")
  msk_n = __l0_map_get(msk, "n")
  if n != msk_n or n <= 0:
    __l0_fail("TraitorTracing.trace_keys: pk and msk user count mismatch")
  ```
  ```rust
  // legacy.rs:1358-1365 — (key, data), opposite of DES/DoubleDES/TripleDES/AES_CBC_NoMAC (pt, key)!
  "std.legacy.RC4.encrypt" | "std.legacy.RC4.decrypt" => (|| {
      let key = pos_args[0].as_bytes()?;
      let data = pos_args[1].as_bytes()?;
  ```
- **Observed vs. Expected:**
  1. `TraitorTracing.trace_keys(tpk, { "n": 8 }, [tsk2, tsk5])` returns `5` — the `msk` parameter is completely unused (no `user_sks` check, no ownership verification against `tpk["user_pks"]`).
  2. `iO.check_equiv(obf1, obf2, [])` and `iO.check_equiv(obf1, obf2, 0)` return `true` vacuously for unequal circuits `[1,2,3]` and `[9,8,7]` instead of rejecting an empty test domain.
  3. `std.legacy.RC4.encrypt` takes `(key, data)` while `std.legacy.DES.encrypt`, `DoubleDES.encrypt`, `TripleDES.encrypt`, `AES_ECB.encrypt`, and `AES_CBC_NoMAC.encrypt` all take `(pt, key)` — silently encrypting `"Key"` with key `"Plaintext"` (`2e5936`, 3 bytes) when called consistently with the rest of `std.legacy.*`.
- **Minimal Repro & Command:**
  ```oven
  // repro_drift.oven
  import std.adv.TraitorTracing
  import std.adv.iO
  let (tpk, tmsk) = TraitorTracing.setup(8)
  let tsk2 = TraitorTracing.keygen(tmsk, 2)
  let tsk5 = TraitorTracing.keygen(tmsk, 5)
  print("tt_fake_msk=" + str(TraitorTracing.trace_keys(tpk, { "n": 8 }, [tsk2, tsk5])))
  print("io_empty=" + str(iO.check_equiv(iO.obfuscate("a", [1,2,3]), iO.obfuscate("b", [9,8,7]), 0)))
  print("rc4_pt_key=" + Hex.encode(std.legacy.RC4.encrypt(Utf8("Plaintext"), Utf8("Key"))))
  print("rc4_key_pt=" + Hex.encode(std.legacy.RC4.encrypt(Utf8("Key"), Utf8("Plaintext"))))
  ```
  - Command: `compiler/target/release/oven --format plain --seed 42 roast repro_drift.oven`
  - Real Output:
    ```text
    tt_fake_msk=5
    io_empty=true
    rc4_pt_key=2e5936
    rc4_key_pt=bbf316e8d940af0ad3
    ```
  - Ground truth: Wikipedia/RFC 6229 RC4(`key="Key"`, `pt="Plaintext"`) = `bbf316e8d940af0ad3`.
- **Control:** `iO.check_equiv(obf1, obf2, 3)` returns `false`; `std.legacy.DES.encrypt(Hex("0123456789abcdef"), Hex("133457799bbcdff1"))` matches NIST vector `85e813540f0ab405` in `(pt, key)` order.
- **Family Search:** Checked all `std.legacy.*` ciphers in `legacy.rs` and `legacy_modes.oven`: only `RC4` and `CBC_MAC` take `(key, data)` while `DES`/`DoubleDES`/`TripleDES`/`AES_ECB`/`AES_CBC_NoMAC` take `(data, key)`.
- **Proposed Fix:** Require named parameters (like `SPECK` / `AES_CTR`) for `std.legacy.RC4`, reject empty domain in `iO.check_equiv`, and either verify `msk` against `pk` or document `TraitorTracing.trace_keys` as public-tracing (no `msk` argument).

---

## 3. Complete Advanced Primitive & Math KAT Verification Matrix

All vectors below were executed live on `compiler/target/release/oven --format plain` (`oven 0.5.1`) and cross-checked against Python 3 independent ground truth.

| Primitive / Module | Tests & Vectors Run | Verdict | Notes / Finding ID |
|---|---|---|---|
| **Ascon-Hash256** (NIST SP 800-232) | `""`, `0x00`, `0x00..0f` | **PASS** | Exact match (`0b3be585...`, `07286210...`, `3158c194...`) |
| **Ascon-AEAD128** (NIST SP 800-232) | Empty PT+AAD, multi-block 19B PT + 5B AAD, 8B PT + 16B AAD, round-trip decrypt, 1-bit tampered tag (`None`) | **PASS** | Exact byte-for-byte match vs independent Python SP 800-232 reference |
| **SPECK 32/64, 64/128, 128/128** (NSA ePrint 2013/404) | Official NSA encrypt & decrypt vectors (named args `key=, pt=`) | **PASS** | Exact match (`f24268a8`, `8b024e4548a56f8c`, `180d575cdffe60786532787951985da6`) |
| **AES_GCM** (NIST SP 800-38D) | TC1 (empty PT/AAD), TC2 (16B zero), TC4 (60B PT + 20B AAD, 12B IV), TC5 (8B IV), TC6 (60B IV), 1-byte IV (independent GF(2¹²⁸) GHASH), 0-byte IV rejected (`rc=1`) | **PASS** | All 6 positive vectors + 0-byte IV negative vector exact match |
| **ChaCha20 & ChaCha20_Poly1305** (RFC 8439) | §2.4.2 114B sunscreen stream vector, §2.8.2 AEAD CT + 16B Poly1305 tag | **PASS** | Exact byte-for-byte match vs `cryptography` |
| **AES_CTR, AES_OFB, AES_CFB** (`aes_modes.oven`, NIST SP 800-38A) | Single-block NIST vectors, 40B (2.5-block) multi-block CFB/OFB vs `cryptography`, 128-bit `AES_CTR` counter wrap (`ff..ff` → `00..00`) | **PASS** | Exact match |
| **AES_CMAC** (`aes_modes.oven`, RFC 4493) | Empty msg (`bb1d6929...`), 16B msg (`070a16b4...`) | **PASS** | Exact match |
| **HMAC_SHA256** (`hmac_sha256.oven`, RFC 4231) | TC1 (`b0344c61...`), TC6 131-byte key > block size (`60e43159...`) | **PASS** | Exact match |
| **ML-KEM 512 / 768 / 1024** (NIST FIPS 203) | Key/CT/SS lengths (`800/1632/768/32`, `1184/2400/1088/32`, `1568/3168/1568/32`), round-trip, implicit rejection determinism on two distinct tampered CTs verified equal to `SHAKE256(z \|\| ct, 32)`, bad `ek`/`dk`/`ct` lengths rejected, non-canonical 12-bit coeff `3329` rejected in `ek`, `dk.s_hat`, and `dk.ek`, tampered `H(ek)` rejected | **PASS** | All positive and negative FIPS 203 checks pass |
| **RSA_OAEP & RSA_PSS** (`rsa_padding.oven`, RFC 8017) | 1024-bit round-trip with label, wrong label (`None`), tampered CT (`None`), PSS `salt_len = 32` & `salt_len = 0`, mismatched `salt_len` (`false`), zero sig (`false`) | **PASS** | All positive & negative checks pass |
| **BLS12-381** (`crypto.rs`) | Pairing bilinearity, identity G1/G2/GT, negative scalars, `pairing_check`, sign/verify, identity PK + zero sig (`false`), `sk = 0`, order-3 non-subgroup G1 point rejected (`false`); **FAIL:** trailing bytes accepted on `pk`/`sig`/`G1`/`G2`/`GT` & empty DST accepted | **FAIL** | **`R2-STD-04`** (CRITICAL) |
| **Poseidon2** (`crypto.rs`) | `permute_inv(permute(s)) == s` (`PASS`); **FAIL:** trivial byte-length, leading-zero, cross-type & chunk-boundary collisions + 64-bit digest | **FAIL** | **`R2-STD-07`** (CRITICAL) |
| **SigmaBullets IPA & Pedersen** (`zk_and_helpers.oven`, `crypto.rs`) | Valid IPA round-trip (`ip = 70`), `pedersen_commit(0, 0) == O`; **FAIL:** `verify_ipa` ignores `proof["inner_product"]` (`999999999` accepted) | **FAIL** | **`R2-STD-05`** (CRITICAL) |
| **merkle_root** (`zk_and_helpers.oven`, `gpu_kernels.rs`) | **FAIL:** odd-leaf duplication collision `[a,b,c] == [a,b,c,c]` (Layer-1) and `513 == 514` (Layer-0 parallel) | **FAIL** | **`R2-STD-06`** (CRITICAL) |
| **FROST** (`frontier_advanced.oven`, `frontier.rs`) | 2-of-3 round-trip (`PASS`); **FAIL:** `z ± order` scalar malleability, `< t` signers accepted, `id = 0` accepted, unvalidated partial shares | **FAIL** | **`R2-STD-08`** (HIGH) |
| **AdaptorSig** (`frontier_modes.oven`, `frontier.rs`) | Full pre-sign/adapt/verify/extract (`PASS`); **FAIL:** `s + order` malleability, `pre_verify(O, O, {O, O, 0}) == true`, trivial `T = O` accepted, `extract` ignores `R_sig` | **FAIL** | **`R2-STD-08`** (HIGH) |
| **IPFE** (`frontier_advanced.oven`, `frontier.rs`) | Negative vectors (`dot = -60`), boundaries `+100000`/`-100000`, zero `y`; **FAIL:** accepts identity `pk.h = [O, O]` leaking plaintext `42` | **FAIL** | **`R2-STD-09`** (HIGH) |
| **ABE** (`frontier_advanced.oven`, `frontier.rs`) | 2-of-3 threshold, 1-attr denied, 2-user collusion denied, dup index denied; **FAIL:** accepts identity `pk = {h2: O_G2, egg_alpha: 1_GT}`, decryptable with zero fake `sk` | **FAIL** | **`R2-STD-09`** (HIGH) |
| **PuncturedPRF** (`frontier_advanced.oven`) | `eval_punctured(kp, x*) == None`, `x != x*` matches `eval(k, x)`, resists `Byte(5)`/`BigInt(5)`/`"5"`/`Z(17)(5)`/`-7` coercion bypasses | **PASS** | Proper domain-tagged `value_key_string` isolation |
| **PathORAM** (`frontier_advanced.oven`, `self_hosted.rs`) | `1×1` & 60-op `8×1` read/write consistency (`max_stash = 4`), OOB/neg `addr` rejected; **FAIL:** Rust panic (`rc=101`) on crafted `height = 64` or negative `pos_map` leaf `-1` | **FAIL** | **`R2-STD-11`** (HIGH) |
| **BroadcastEnc** (`frontier_modes.oven`) | `[1, 3]` decrypt / revoked `4` denied, empty recipient set (`cover_size = 0`), `n = 1` edge case | **PASS / EDGE** | Does not reject identity `node_pks[i] == O` (noted in `R2-STD-09` family) |
| **TraitorTracing (PLBE)** (`frontier_modes.oven`) | Collusion `{2, 5}` traced to `5`, cutoffs `1, 4, n+1`, empty key list (`None`); **EDGE:** `trace_keys` ignores `msk` (`{ "n": 8 }` accepted) | **EDGE** | **`R2-STD-13`** (MED) |
| **RSW TLP & LatticeTLP** (`frontier_modes.oven`, `pq_tlp.oven`) | Normal unlock & trapdoor unlock (`PASS`); **FAIL:** `TLP.lock` accepts `T = 0`, prime `N = 17`, even `N = 16` ($O(1)$ collapse for `T = 10^6`), wrong `phi_N` silent fallback; `LatticeTLP.setup` accepts composite `q = 32` | **FAIL** | **`R2-STD-10`** (HIGH) |
| **iO & SW-PKE** (`frontier_advanced.oven`) | `sw_pke` round-trip (`PASS`); **EDGE:** `iO.check_equiv` returns `true` vacuously on empty domain `0`/`[]` | **EDGE** | **`R2-STD-13`** (MED) |
| **goldreich_levin_bit** (`zk_and_helpers.oven`) | Positive ints & byte strings (`PASS`); **EDGE:** strips sign on negative ints (`gl(-5, 3) == gl(5, 3)`) | **EDGE** | **`R2-STD-12`** (MED) |
| **is_prime** (`math.rs`, Baillie-PSW) | 0, 1, negatives (`-1, -7, -561`), 11 Carmichael numbers (incl. `561, 1105, 1729, 341550071728321, 3825123056546413051`), strong & Lucas pseudoprimes (`0` FPs); primes `2..2^255 - 19` (`0` FNs) | **PASS** | Baillie-PSW clean across all 32 composite & 11 prime vectors |
| **NTT / INTT (mod 3329)** (`math.rs`, `gpu_kernels.rs`) | Negative coefficients round-trip (`intt(ntt(a)) == a mod 3329`), cyclic convolution `[1,2,3,4] * [5,6,7,8] = [66,68,66,60]`, invalid lengths `1, 3` rejected | **PASS** | Exact match |
| **Number Theory & GF** (`math.rs`) | `totient`, `is_primitive_root`, `find_generator`, `crt` (coprime, consistent non-coprime, inconsistent/zero/neg rejected), `lagrange_interp` (dup `x` rejected), `GF(2^8)` FIPS 197 `0x57 * 0x83 == 0xc1` & inverse | **PASS** | Exact match |
| **Legacy Ciphers & Hashes** (`legacy.rs`, `legacy_modes.oven`) | MD5, SHA1, CRC32, DES, 3DES, AES_CBC_NoMAC match exact NIST/RFC/IEEE vectors; **EDGE:** `RC4.encrypt` reverses arg order to `(key, data)` | **PASS / EDGE** | **`R2-STD-13`** (MED) |
| **Conversions & Serialization** (`text_bytes.rs`, `crypto.rs`) | `to_bytes_be/le` neg/zero/overflow rejected, `Hex("zz")` rejected, `pad_pkcs7`/`unpad_pkcs7` RT; **FAIL:** `pad_10star(Hex(""), 2^64)` panics (`rc=101`), `transcript_encode` type collision, `RandomOracle` concat collision, `Hex("abc")` & `from_bits([1])` silent padding | **FAIL** | **`R2-STD-11`** (HIGH), **`R2-STD-12`** (MED) |
| **Scenarios & Functionalities** (`eval.rs`, `lib.rs`) | `expect: 1 == 2` & `expect: no_abort` catch errors under `--scenario`; **FAIL:** `[seed=...]` dead code, `coins` double-push corrupts 2nd draw & fails `no_nonce_reuse`, `no_nonce_reuse` misses `AES_GCM` reuse, `abort_on_replay` passes on unrelated abort, `--input` bypasses `where`, unmatched `functionality` input silently passes, `logs` dropped | **FAIL** | **`R2-STD-01`** (CRITICAL), **`R2-STD-02`** (HIGH), **`R2-STD-03`** (CRITICAL) |
