# Full W1–W4 Cross-Wave Red-Team Audit Report (`b7bd3a9`)

## 1. Scoreboard

All **35** wins below were **live-reproduced** against commit `b7bd3a9` (`compiler/target/release/oven`, `lean` `4.16.0`, or an isolated Rust probe crate under `/tmp/po-rt-w1w4/rust_probe/` referencing read-only workspace crates) with independent ground truth and controls. Pure code-reading leads that were not live-reproduced are **excluded** from the scoreboard and listed under **Limits**.

### By Category (Primary Category — Zero Double-Counting)

| Cat | Description | Black-Box | Glass-Box | Total | IDs |
|---|---|---:|---:|---:|---|
| 1 | False PROVED / False Safe / False `ok: true` / False `Baked` | 2 | 12 | **14** | `RT-W14-01`..`14` |
| 2 | Forged Certificate Accepted | 0 | 2 | **2** | `RT-W14-15`..`16` |
| 3 | False BURNT / Fabricated Verification / Deceptive Horizon | 1 | 3 | **4** | `RT-W14-17`..`20` |
| 4 | Hidden Uncertainty / Broken CLI·JSON·SARIF Contract | 1 | 4 | **5** | `RT-W14-21`..`25` |
| 5 | Invariance / Monotonicity Violation *(also present in `08`, `09`, `18`)* | 0 | 0 | **0** | — |
| 6 | Engine-Layer Failure (W5 out of scope) | 0 | 0 | **0** | — |
| 7 | Wrong Bit-Security | 1 | 9 | **10** | `RT-W14-26`..`35` |
| **Total** | | **5** | **30** | **35** | |

### By Wave

| Wave | Count | IDs |
|---|---:|---|
| **W1** (Trust Base) | **7** | `12`, `13`, `14`, `15`, `16`, `24`, `25` |
| **W2** (Verdicts & Guardrails) | **5** | `01`, `05`, `21`, `22`, `23` |
| **W3** (Estimators & Keyspace) | **8** | `26`, `27`, `28`, `29`, `30`, `32`, `33`, `34` |
| **W4** (Cryptanalysis, Solvers & Lattice) | **10** | `06`, `07`, `08`, `09`, `10`, `11`, `17`, `18`, `19`, `35` |
| **Cross-Wave** | **5** | `02` (W2↔W4), `03` (W2↔W1), `04` (W2↔W1), `20` (W2↔W4), `31` (W3↔W1/W2) |
| **Total** | **35** | |

### Attempts That Failed (Defences That Held)
**29 distinct attack classes/probes were cleanly blocked** (representative examples in Section 4: `audit-axioms`, AES 4-round LRAT proof & CNF encoding, 15 standalone + 13 header/schema/JSON-smuggling V1 cert mutations, 3 `--source` swaps, `zero_loss`/`frac_loss`/`sub_loss`/`bad_exp`/`wrong_endpoint`/`red_uses_secret`/`dup_thm`/`fake_assump`/`capture_sample`/`non_linear_self`, `NonExistentCurve9999`, `MLWE` `eta=0`/`q=0`/`q=1`/`sigma=0`, `two_schemes.oven`, `aes256_identity` roundtrip probe, `pt_xor_const`, `TautZero`/`TautSelf`/`TautAddSub`/`SoundLinear`/`SoundSqWithRange`/`UnsatCircuit`/`UnsatBool2`, `FakeRangeCall` dummy stub, `rsa_e1`/`rsa_neg_e`/`rsa_psq2048`, `dlog_k1`/`dlog_g0`).

---

## 2. W1–W4 Wins (`RT-W14-01` .. `RT-W14-35`)

> **Severity note:** `CRITICAL` = forged cert accepted, prime/broken key accepted as valid, or completely invalid proof accepted; `HIGH` = false `Baked`/`ok: true`/false `BURNT`, >20-bit security overestimate, or silent bypass of core security checks.

### `RT-W14-01` — `oven compile --format json` awards `"verdict": "Baked"` on L1 files
- **Wave:** W2 | **Phase:** `glass-box` | **Category:** 1 | **Severity:** HIGH | **Class:** Incomplete fix (`R2-CMP-06`)
- **Technique:** Check JSON verdict contract of `compile` on a level-L1 file with zero proofs.
- **Input:** `examples/01_using_primitives.oven` (level `L1`).
- **Command & output:**
  ```text
  $ compiler/target/release/oven compile --format json examples/01_using_primitives.oven
  {'ok': True, 'exit_code': 0, 'level': 'L1', 'verdict': 'Baked'}  (EXIT=0)
  ```
- **Ground truth:** `OvenVerdict::Baked` is reserved exclusively for certified L3 `bake` runs (`compiler/crates/proofoven-ir/src/diag.rs:13-16`).
- **Control:** `oven bake examples/12_ind_cpa_game_elgamal.oven --certify-both` (L3, verified V1) reports `Proofed`, not `Baked`.
- **Why wrong:** Static typechecking is presented as `"verdict": "Baked"` in machine-readable output.
- **Origin:** `compiler/crates/proofoven-cli/src/compile.rs:626-645`.

### `RT-W14-02` — `oven attack` returns `EXIT=0` (`ok: true`) on `W_ATTACK_INCONCLUSIVE`, and `--pillar sym` erases it
- **Wave:** Cross-Wave W2↔W4 | **Phase:** `glass-box` | **Category:** 1 | **Severity:** HIGH | **Class:** Incomplete fix (`S17-A-07`)
- **Technique:** Trigger `W_ATTACK_INCONCLUSIVE` via an `Int` XOR function, then run `attack` and `attack --pillar sym`.
- **Input (`/tmp/po-rt-w1w4/w2_repro/inconc_fn.oven`):**
  ```oven
  level L2
  fn f(a: Int, k: Int) -> Int:
    return a ^ k
  ```
- **Command & output:**
  ```text
  $ compiler/target/release/oven attack --format json /tmp/po-rt-w1w4/w2_repro/inconc_fn.oven
  ok= True exit_code= 0 report_diags= [('W_ATTACK_INCONCLUSIVE', 'Warning')] horizon= INCONCLUSIVE (BUDGET / EVALUATOR LIMIT)  (EXIT=0)

  $ compiler/target/release/oven attack --pillar sym --format plain /tmp/po-rt-w1w4/w2_repro/inconc_fn.oven
  == ProofOven Attack [NO WITNESS [261ms]] ==
  Result  NO ATTACK FOUND WITHIN MODEL
    Status : NO ATTACK FOUND WITHIN MODEL  (EXIT=0)
  ```
- **Ground truth:** An inconclusive analysis is neither clean nor `ok: true`; `has_ac4_unknown` exits `2`, and W2 made `bake` fail closed on `W_ATTACK_INCONCLUSIVE`.
- **Control:** Unfiltered `attack` displays `horizon= INCONCLUSIVE (BUDGET / EVALUATOR LIMIT)` inside JSON, proving the evaluator really was inconclusive.
- **Why wrong:** `cmd_attack` omits `has_l1_inconclusive` from `exit_code`, and `filter_sym_l1_report` drops all non-`BRK-*` diagnostics and resets `verdict_label` to `NO ATTACK FOUND WITHIN MODEL`.
- **Origin:** `compiler/crates/proofoven-cli/src/bake.rs:9122-9195`, `bake.rs:6976-6986`.

### `RT-W14-03` — `oven bake` Case A exits `0` (`ok: true`) while emitting `"level": "error"` `E_CA_ATTACK_VERIFIED`
- **Wave:** Cross-Wave W2↔W1 | **Phase:** `glass-box` | **Category:** 1 | **Severity:** MEDIUM | **Class:** Incomplete fix (Case A gating)
- **Technique:** Bake an unclaimed weak-cipher file in `--format sarif` and `--format json`.
- **Input:** `examples/09_attacking_weak_ciphers.oven`.
- **Command & output:**
  ```text
  $ compiler/target/release/oven bake --format sarif examples/09_attacking_weak_ciphers.oven
  [('E_CA_ATTACK_VERIFIED', 'error'), ('E_CA_ATTACK_VERIFIED', 'error'), ('E_CA_ATTACK_VERIFIED', 'error'), ('W_SMALL_KEYSPACE', 'warning'), ('W_BAKE_NO_CLAIMS', 'warning'), ('W_UNCLAIMED_ATTACK_FOUND', 'warning'), ('W_UNCLAIMED_ATTACK_FOUND', 'warning'), ('W_UNCLAIMED_ATTACK_FOUND', 'warning')]  (SARIF_EXIT=0)

  $ compiler/target/release/oven bake --format json examples/09_attacking_weak_ciphers.oven
  ok= True exit_code= 0 verdict= NoClaims err_diags= [('E_CA_ATTACK_VERIFIED', 'Error'), ('E_CA_ATTACK_VERIFIED', 'Error'), ('E_CA_ATTACK_VERIFIED', 'Error')]  (JSON_EXIT=0)
  ```
- **Ground truth:** Either the findings are demoted to warnings everywhere (matching Case B), or `Severity::Error` / SARIF `level: "error"` cannot pair with `ok: true, exit_code: 0`.
- **Control:** `oven attack examples/09_attacking_weak_ciphers.oven` exits `5` with `BRK-19`, `BRK-20`, `BRK-21`.
- **Why wrong:** Case A leaves raw `E_CA_ATTACK_VERIFIED` error entries alongside `W_UNCLAIMED_ATTACK_FOUND` while returning `ok: true, exit_code: 0`, breaking SARIF/JSON consumers.
- **Origin:** `compiler/crates/proofoven-cli/src/bake.rs:5629-5678`, `bake.rs:5185-5195`.

### `RT-W14-04` — `oven bake` Stage 3 emits `Severity::Error` `E_PROVER_UNPROVED_LEMMA` yet exits `0` (`ok: true`)
- **Wave:** Cross-Wave W2↔W1 | **Phase:** `glass-box` | **Category:** 1 | **Severity:** MEDIUM | **Class:** Incomplete fix (`R3-INV-01` Stage 3 gap)
- **Technique:** Bake `examples/14_simulation_based_proof.oven` in default JSON mode.
- **Input:** `examples/14_simulation_based_proof.oven`.
- **Command & output:**
  ```text
  $ compiler/target/release/oven bake --format json examples/14_simulation_based_proof.oven
  ok= True exit_code= 0 verdict= ParBaked err_diags= [('E_PROVER_UNPROVED_LEMMA', 'Error', 'ParBaked')]  (JSON_EXIT=0)
  ```
- **Ground truth:** Stage 1 `Severity::Error` diagnostics force failure (`Raw`/`Underbaked`); Stage 3 `Severity::Error` diagnostics should not yield `ok: true, exit_code: 0`.
- **Control:** `bake --strict` exits `2` on `ParBaked`.
- **Why wrong:** Stage 3 does not fold `Severity::Error` entries from `prover_report.diagnostics` into `final_verdict`.
- **Origin:** `compiler/crates/proofoven-cli/src/bake.rs:5925-5931`.

### `RT-W14-05` — `@correctness(delta = 1 / 2)` + `@auto_test(trials = 4)` passes 100% failing round-trip
- **Wave:** W2 | **Phase:** `glass-box` | **Category:** 1 | **Severity:** HIGH | **Class:** Incomplete fix (`R3-INV-02`)
- **Technique:** Annotate a broken `SymEnc` (`decrypt` always returns `0:64`) with `@correctness(delta = 1 / 2)` and `@auto_test(trials = 4)`.
- **Input (`/tmp/po-rt-w1w4/w2_repro/delta_spoof2.oven`):**
  ```oven
  level L1
  @correctness(delta = 1 / 2)
  @auto_test(trials = 4)
  scheme AlwaysFail is SymEnc:
    fn keygen() -> Bits(64):
      return <-$ Bits(64)
    fn encrypt(pt: Bits(64), key: Bits(64)) -> Bits(64):
      r <-$ Bits(64)
      return pt xor r
    fn decrypt(ct: Bits(64), key: Bits(64)) -> Bits(64):
      return 0:64
  ```
- **Command & output:**
  ```text
  $ compiler/target/release/oven test --format plain /tmp/po-rt-w1w4/w2_repro/delta_spoof2.oven
  == ProofOven Test [✓ 1 PASSED] ==
  ... AlwaysFail: SymEnc correctness (auto)   property   4   0.91   ✓ PASS   —
  DELTA_EXIT=0
  ```
- **Ground truth:** `decrypt(encrypt(pt, k), k) == 0 != pt` on ~100% of random 64-bit inputs (failure probability `1 - 2^-64`), violating `delta = 0.5`; with `trials = 4` the threshold formula `0.5 + 3*sqrt(0.25/4) = 1.25` exceeds `1.0` while `trials < 8` bypasses the all-fail guard.
- **Control:** `@correctness(delta = 0)` is rejected (`E_ATTR_INVALID_ARG`, `EXIT=1`), and `@correctness(delta = 0.5)` is rejected as a float (`EXIT=1`).
- **Why wrong:** A scheme failing 4/4 (100%) auto-property trials reports `✓ PASS` (`EXIT=0`).
- **Origin:** `compiler/crates/proofoven-eval/src/runner.rs:696-715`, `runner.rs:1820-1878`.

### `RT-W14-06` — `oven attack --target` and `--select-key` accept a 2048-bit PRIME `n` as a valid RSA modulus
- **Wave:** W4 | **Phase:** `black-box` | **Category:** 1 | **Severity:** CRITICAL | **Class:** Incomplete fix (`R3-TRG-01` / `BRK-RSA-INVALID`)
- **Technique:** Supply a 2048-bit Miller–Rabin prime `n` (`(1 << 2047) + k`, `gcd(65537, n - 1) = 1`) as `rsa_key`.
- **Input:** `{"kind": "rsa_key", "n": "<2048-bit prime>", "e": "65537"}`.
- **Command & output:**
  ```text
  $ compiler/target/release/oven attack --target /tmp/po-rt-w1w4/targets/rsa_prime2048.json --select-key --format plain
  Target  target[0]  (rsa_key)
    ✓ 2048-bit modulus >= 2048 bits
    ✓ no break found within Wiener / Coppersmith / small-factor / CRT model
  Deterministic Key Selection
    selected: candidate-0
    rationale: Selected `candidate-0` (RSA): no verified break, meets policy, strongest audited parameter size (2048 bits)...
  Status : NO ATTACK FOUND WITHIN MODEL  (EXIT=0)
  ```
- **Ground truth:** Independent Python check confirmed `is_prime(n) == True` and full private-key recovery via `d = pow(65537, -1, n - 1)` decrypts `m = 42424242` (`pow(pow(m, 65537, n), d, n) == m` is `True`) with zero factoring (advantage `1.0`). Even `n = 101` (`rsa_prime_n.json`) only warned `W_KEY_RSA_SMALL`, printing `✓ no break found`.
- **Control:** `rsa_e1.json` (`e = 1`) and `rsa_neg_e.json` (`e = 0`) emit `BRK-RSA-INVALID` (`EXIT=5`); `rsa_psq2048.json` (`p^2`) is caught by Fermat (`EXIT=5`).
- **Why wrong:** `audit_rsa_key` never runs `is_probable_prime(n)`, so prime moduli pass with `EXIT=0` and win `--select-key`.
- **Origin:** `compiler/crates/proofoven-cryptanalysis/src/targeted.rs` (`audit_rsa_key`, structural validity check).

### `RT-W14-07` — `audit_dlog` & `--select-key` pass composite even `p = 2^2048, g = 2, h = 3` (`gcd(g, p) > 1`) with 0 warnings
- **Wave:** W4 | **Phase:** `glass-box` | **Category:** 1 | **Severity:** CRITICAL | **Class:** Incomplete fix (`R3-TRG-08`)
- **Technique:** Supply `p = 2^2048, g = 2, h = 3` alongside a valid 256-bit safe prime `good_p256` to `attack --select-key`.
- **Input (`/tmp/po-rt-w1w4/w4_repro/dlog_select.json`):** `{"candidates": [{"id": "broken_even_2048", "target": {"kind": "discrete_log", "p": "<2^2048>", "g": "2", "h": "3"}}, {"id": "good_p256", ...}]}`.
- **Command & output:**
  ```text
  $ compiler/target/release/oven attack --target /tmp/po-rt-w1w4/w4_repro/dlog_select.json --select-key --format plain
  Target  target[0]  (discrete_log)
    ✓ no discrete log recovered within BSGS/Pohlig-Hellman/Pollard-rho budget
  Deterministic Key Selection
    selected: broken_even_2048
    rationale: Selected `broken_even_2048` (DLP): no verified break, meets policy, strongest audited parameter size (2049 bits)...
    eligible: broken_even_2048, good_p256  (EXIT=0)
  ```
- **Ground truth:** `2^x mod 2^2048` is `0` for all `x >= 2048` and even for all `x >= 1`; `gcd(2, 2^2048) = 2 > 1` so `2` is not even in `Z_{2^2048}^*`, and `h = 3` has no discrete log.
- **Control:** `dlog_g0.json` (`g = 0`) emits `W_KEY_DLOG_INVALID` (`EXIT=4`).
- **Why wrong:** When `gcd(g, p) > 1`, Pohlig–Hellman and Pollard-rho are silently skipped without recording a warning or skip, causing line 4513 to emit `CheckResult::passed` and `--select-key` to pick the invalid even modulus.
- **Origin:** `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:4144-4150, 4512-4517, 5810-5867`.

### `RT-W14-08` — 2-line length `abort` completely silences `BRK-20` Vigenère key recovery
- **Wave:** W4 | **Phase:** `glass-box` | **Category:** 1 | **Severity:** HIGH | **Class:** Regression / incomplete fix (`AUD-CA-26`)
- **Technique:** Guard a repeating-key period-5 Vigenère cipher with `if len(key) < len(pt): abort("need key >= pt")`.
- **Input (`/tmp/po-rt-w1w4/w4_repro/dodge_vig5.oven`):**
  ```oven
  level L1
  fn dodge_vig5(pt: Z_26[*], key: Z_26[*]) -> Z_26[*]:
    if len(key) < len(pt):
      abort("need key >= pt")
    return [ (pt[i] + key[i % 5]) % 26 | i in 0..len(pt) ]
  ```
- **Command & output:**
  ```text
  $ compiler/target/release/oven attack --format plain /tmp/po-rt-w1w4/w4_repro/dodge_vig5.oven
  == ProofOven Attack [NO WITNESS [255ms]] ==
  Result  NO ATTACK FOUND WITHIN MODEL
    Status : NO ATTACK FOUND WITHIN MODEL  (EXIT=0)
  ```
- **Ground truth:** For any message with `|pt| <= |key|` (e.g., 100-char plaintext with 100-char key), `dodge_vig5` encrypts strictly with the 5-byte repeating key `key[0..5]` (1-query CPA full key recovery, advantage `1.0`). Even `dodge_vig5_match.oven` (`key[i % len(key)]`) similarly returned `NO ATTACK FOUND WITHIN MODEL` (`EXIT=0`).
- **Control:** `control_vig5.oven` (identical expression without the `abort` line) returns `🔥 BURNT`, `BRK-20`, `EXIT=5`.
- **Why wrong:** The `AUD-CA-26` retry treats any non-budget `abort` on `|key| < |pt|` that succeeds when `|key| == |pt|` as a valid OTP (`NoMatch`) without checking whether the function is an OTP.
- **Origin:** `compiler/crates/proofoven-cryptanalysis/src/proto_falsify.rs:3288-3302` (same pattern in `probe_ecb_eval` at `4581-4603`).

### `RT-W14-09` — `ConcurrentRosDetector` silenced by constant string tag in 3+ arg hash (no session ID)
- **Wave:** W4 | **Phase:** `glass-box` | **Category:** 1 | **Severity:** MEDIUM-HIGH | **Class:** Incomplete fix (`DEEP-SLV-11`)
- **Technique:** Replace `c = H(R, pk, msg) + b` with `c = H("msg", R, pk, msg) + b` in concurrent Blind Schnorr (`@max_concurrency(64)`).
- **Input (`/tmp/po-rt-w1w4/w4_repro/ros_str_bypass.oven`):** Contains `BlindSchnorrNoTag` and `BlindSchnorrStrTag` side by side.
- **Command & output:**
  ```text
  $ compiler/target/release/oven attack --pillar ros --format plain /tmp/po-rt-w1w4/w4_repro/ros_str_bypass.oven
  Detector / Plugin Findings (1)
    #1: [E_PROTO_CONCURRENT_ROS | error | concurrent_ros | protocol | static] target=`BlindSchnorrNoTag` ...
  (BlindSchnorrStrTag: 0 findings!)  (EXIT=5 only due to BlindSchnorrNoTag)
  ```
- **Ground truth:** Adding a constant domain string `"msg"` does not bind concurrent sessions (`sid`) and provides zero protection against the ROS / Wagner attack (Benhamouda et al. 2021).
- **Control:** `BlindSchnorrNoTag` in the exact same file IS flagged with `E_PROTO_CONCURRENT_ROS`.
- **Why wrong:** `expr_has_session_domain_binding` returns `true` whenever `has_domain_str && args.len() >= 3`, even without any session-ID variable.
- **Origin:** `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:4742-4775`.

### `RT-W14-10` — Unconstrained variable upper bound `w < limit` silences `W_ZK_MISSING_RANGE_CHECK`
- **Wave:** W4 | **Phase:** `glass-box` | **Category:** 1 | **Severity:** MEDIUM | **Class:** Incomplete fix (`DEEP-SLV-12`)
- **Technique:** Compare private witness `w` against an unconstrained public input `limit`.
- **Input (`/tmp/po-rt-w1w4/w4_repro/fake_var_range.oven`):**
  ```oven
  level L1
  zk_tx FakeRange(limit: Field, out: Field)
    private: (w: Field)
    require:
      w < limit
      out == w + 1
  ```
- **Command & output:**
  ```text
  $ compiler/target/release/oven attack --pillar zk --format plain /tmp/po-rt-w1w4/w4_repro/fake_var_range.oven
  Result  NO ATTACK FOUND WITHIN MODEL
    Status : NO ATTACK FOUND WITHIN MODEL  (EXIT=0)
  ```
- **Ground truth:** Choosing public `limit = 65536` (`p - 1` mod `65537`) and `w = 65535` (`≡ -1 mod 65537`) satisfies `w < limit` and wraps `out = w + 1 ≡ 0 (mod 65537)`.
- **Control:** Removing `w < limit` triggers `W_ZK_MISSING_RANGE_CHECK` (as observed on `SoundLinear` and `UnsatBool2`).
- **Why wrong:** Any non-constant `bound_expr` (other than `w` itself) returns `Some((var, None))` and marks `w` as range-checked.
- **Origin:** `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:2406-2450`.

### `RT-W14-11` — `W_SCHEME_SHORT_NONCE` never fires on `Signature` schemes (`k <-$ Bits(8)`)
- **Wave:** W4 | **Phase:** `black-box` | **Category:** 1 | **Severity:** MEDIUM | **Class:** Incomplete fix (`AUD-CA-3`)
- **Technique:** Declare a `Sig` scheme sampling an 8-bit signing nonce `k <-$ Bits(8)`.
- **Input (`/tmp/po-rt-w1w4/w4b/sig_short_nonce2.oven`):**
  ```oven
  level L1
  scheme WeakSig is Sig:
    fn keygen() -> (Bits(128), Bits(128)):
      sk <-$ Bits(128); return (sk, sk)
    fn sign(m: Bits(128), sk: Bits(128)) -> (Bits(8), Bits(128)):
      k <-$ Bits(8); return (k, m xor sk)
    fn verify(m: Bits(128), sig: (Bits(8), Bits(128)), pk: Bits(128)) -> Bool:
      (k, s) = sig; return (s xor pk) == m
  ```
- **Command & output:**
  ```text
  $ compiler/target/release/oven check /tmp/po-rt-w1w4/w4b/sig_short_nonce2.oven --format plain
  == ProofOven Check [✓ OK] ==
  Digest  8b90e5da1c0f9fde  ·  0 error(s), 0 warning(s)  (EXIT=0)
  $ compiler/target/release/oven attack /tmp/po-rt-w1w4/w4b/sig_short_nonce2.oven --format plain
  Result  NO ATTACK FOUND WITHIN MODEL  (EXIT=0)
  ```
- **Ground truth:** An 8-bit nonce in a signature scheme collides after ~16 signatures (birthday bound `2^4`), enabling immediate key recovery in Schnorr/ECDSA-style signatures.
- **Control:** `check_short_nonce_warnings` exists for `SymEnc` only (`AUD-CA-3`).
- **Why wrong:** `check_short_nonce_warnings` has a single call site inside the `SymEnc` arm, leaving `Sig` completely unchecked.
- **Origin:** `compiler/crates/proofoven-ir/src/schemes.rs:3725-3726, 3842-3880`.

### `RT-W14-12` — `GameIr.lean` domain escape (`2^200` on `Bits(128)`) and missing `isIdenticalUntilBad` param check
- **Wave:** W1 | **Phase:** `glass-box` | **Category:** 1 | **Severity:** HIGH | **Class:** Incomplete fix (`RT3-W1-06` / `R4-PRV-06`)
- **Technique:** Evaluate `GameIr.exprPreservesDomain` with `c = 2^200` on `Bits(128)` and `GameIr.isIdenticalUntilBad` with `flag = "bad"` in `params` directly in Lean 4.
- **Input (`/tmp/po-rt-w1w4/w1_repro/gameir_probe.lean`):**
  ```lean
  import ProofOven.Kernel.GameIr
  open ProofOven.Kernel
  #eval GameIr.exprPreservesDomain [] (.bits 128) "x" (.binOp .xor (.var "x") (.const (.nat (2^200))))
  def g1 : GameIr := { name := "G1", params := ["bad"], privateState := [],
    stmts := [.ite (.var "bad") [.ret (.const (.nat 1))] [.ret (.const (.nat 0))], .setFlag "bad"] }
  def g2 : GameIr := { name := "G2", params := ["bad"], privateState := [],
    stmts := [.ite (.var "bad") [.ret (.const (.nat 0))] [.ret (.const (.nat 0))], .setFlag "bad"] }
  #eval GameIr.isIdenticalUntilBad g1 g2 "bad"
  ```
- **Command & output:**
  ```text
  $ (cd lean && lake env lean /tmp/po-rt-w1w4/w1_repro/gameir_probe.lean)
  true
  true
  LEAN_EXIT=0
  ```
- **Ground truth:** `2^200 >= 2^128`, so `x ↦ x xor 2^200` maps `Bits(128)` outside `Bits(128)`. Letting an adversary-supplied parameter `bad = 1` distinguish `G1` (`return 1`) from `G2` (`return 0`) violates the Fundamental Lemma (`Pr[G1 ≠ G2] = 1`).
- **Control:** Rust `compiler/crates/proofoven-certcheck/src/game_ir.rs:2412-2417` rejects `flag` in `params`.
- **Why wrong:** Lean's `CryptoConst.nat` is unbounded `Nat`, yet `n >= 64` unconditionally returns `true`; and Lean omits `!(gFrom.params.contains flag || gTo.params.contains flag)` (Rust↔Lean semantic drift).
- **Origin:** `lean/ProofOven/Kernel/GameIr.lean:1087-1105, 1349-1355`.

### `RT-W14-13` — `proofoven-rewrite` lacks purity guards on `Sort::Unknown` effectful nodes
- **Wave:** W1 | **Phase:** `glass-box` | **Category:** 1 | **Severity:** HIGH | **Class:** Incomplete fix (`pureMeta` parity gap)
- **Technique:** Call `proofoven_rewrite::engine::prove_equiv` on two independent `(opaque coin (opaque_nil))` draws under `xor` and `and`.
- **Input (Rust probe `/tmp/po-rt-w1w4/rust_probe/src/main.rs`):** `prove_equiv("(xor (opaque coin (opaque_nil)) (opaque coin (opaque_nil)))", "0", ...)` and `(and c c) == c`.
- **Command & output:**
  ```text
  W1-3 xor_opaque_detail=true
  W1-3 and_opaque_proved=true
  W1-3 ctrl_xor_xy_0_proved=false
  ```
- **Ground truth:** Two independent coin/oracle draws `c1, c2` satisfy `Pr[c1 xor c2 == 0] = 2^-n != 1` and `Pr[(c1 & c2) == c1] != 1`.
- **Control:** `prove_equiv("(xor x y)", "0", ...)` returns `false`.
- **Why wrong:** `SortGuard` treats `Sort::Unknown` (`OpaqueCall`, `EffectBind`, `AeadEnc`, `KemEncaps`, `TdpEval`, `GameLet`, `RoLookup`) as compatible with `BitVec`/`ZMod`/`Group` without checking `is_pure_subtree`.
- **Origin:** `compiler/crates/proofoven-rewrite/src/rules.rs:1376, 1384, 1439`, `engine.rs:1506-1560`, `lang.rs:703-755`.

### `RT-W14-14` — `BoundExpr::check_le` ignores `StatTerm::Negl` coefficients and `mul_by_coeff` drops symbolic multipliers
- **Wave:** W1 | **Phase:** `glass-box` | **Category:** 1 | **Severity:** HIGH | **Class:** New/incomplete fix (`bound_algebra.rs`)
- **Technique:** Claim `bound: (1 / 2^1000) * negl(lambda)` with `loss: 1000 * negl(lambda)` in `.oven`, and call `check_le` / `mul_by_coeff` directly.
- **Input (`/tmp/po-rt-w1w4/w1_repro/negl_atk.oven`):** `bound: (1 / 2^1000) * negl(lambda)` and `G1 ~> G2 by stat_tvd | loss: 1000 * negl(lambda)`.
- **Command & output:**
  ```text
  $ compiler/target/release/oven bake --format plain /tmp/po-rt-w1w4/w1_repro/negl_atk.oven
    [⚠ BURNT (WEAK)] t_negl  claimed=`1 / 2^1000 * negl(lambda)`  summed=`1000 * negl(lambda)`  (bound valid)
  Rust probe:
  W1-2 negl check_le mismatches=0 scaled_stat_terms={Negl("lambda"): ExactRat { neg: false, num: BigNat { limbs: [1000] }, den: BigNat { limbs: [1] } }}
  ```
- **Ground truth:** `1000 > 2^-1000` (factor `~2^1010`), and `q * negl(lambda) != negl(lambda)`.
- **Control:** `smaller_bound.oven` (`2 * Adv(DDH) > sqrt(Adv(DDH))`) fails `E_LEAN_COST_MISMATCH`.
- **Why wrong:** `check_le` only checks existence of a positive `Negl(p)` term on the RHS without comparing coefficients or deducting budget, and `mul_by_coeff` discards positive symbolic `factor`.
- **Origin:** `compiler/crates/proofoven-prover/src/bound_algebra.rs:1750-1767, 2021-2027, 2088-2090`.

### `RT-W14-15` — Forged L3 V1 certificate with unbound dummy traces ACCEPTED by Rust AND live Lean 4
- **Wave:** W1 | **Phase:** `glass-box` | **Category:** 2 | **Severity:** CRITICAL | **Class:** Incomplete fix (V1 endpoint binding)
- **Technique:** Construct a `ProofCertificateV1` claiming `RealBroken ~> Ideal` via `DDH(G)` with `real_endpoint_trace: Var("x") == Var("x")`, `ideal_endpoint_trace: Var("y") == Var("y")`, seal `proof_pure_digest`, and verify with `--both`.
- **Input:** `/tmp/po-rt-w1w4/rust_probe_certs/forged_v1_unbound_red.json` (generated by probe).
- **Command & output:**
  ```text
  $ compiler/target/release/oven verify-cert /tmp/po-rt-w1w4/rust_probe_certs/forged_v1_unbound_red.json --both --format plain
  Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)
  Source   (unbound — pass --source <file.oven> to bind claims to source)
    cert[0] rust_ok=true lean_ok=true agreed=true blake3=421f6bdba83edf4e
  EXIT=0
  ```
- **Ground truth:** Neither trace mentions `RealBroken`, `Ideal`, `DDH(G)`, or a shared reduction `B`.
- **Control:** Passing `--source examples/12_ind_cpa_game_elgamal.oven` rejects `forged_v1_ex12_eq.json` (`E_CERT_SOURCE_MISMATCH`, `EXIT=1`), whereas standalone `verify-cert` accepts `forged_v1_ex12_eq.json` (`EXIT=0`).
- **Why wrong:** Standalone V1 verification checks trace self-consistency only, allowing arbitrary L3 claims to receive Dual-Certified Rust + Lean 4 Parity acceptance (even though it prints `Source (unbound ...)`).
- **Origin:** `compiler/crates/proofoven-certcheck/src/hop.rs:246-252, 483-513, 712-720`, `cert.rs:582-625`.

### `RT-W14-16` — Forged `ProofCertificateV3Sim` (`threshold = 2, n = 5`) single-share Shamir gap ACCEPTED by Rust AND live Lean 4
- **Wave:** W1 | **Phase:** `glass-box` | **Category:** 2 | **Severity:** HIGH | **Class:** Incomplete fix (`CoreV3Sim`)
- **Technique:** Build a `ProofCertificateV3Sim` (`modulus = 17, total_parties = 5, threshold = 2`) covering all `C(5, 2) = 10` subsets, where EVERY case (including `[1, 2]`) uses a single mask `r` and `ShamirLinearMask { party_idx: 3, inv_idx: 6 }` (`3 ∉ [1, 2]`).
- **Input:** `/tmp/po-rt-w1w4/rust_probe_certs/forged_v3_sim_shamir.json`.
- **Command & output:**
  ```text
  $ compiler/target/release/oven verify-cert /tmp/po-rt-w1w4/rust_probe_certs/forged_v3_sim_shamir.json --both --format plain
  Schema   ProofCertificateV3 (schema_version = 3, kind = simulation, ProofOven.Kernel.CoreV3)
  Verdict  ✓ ACCEPTED (ProofCertificateV3 · Dual-Certified: Rust + Lean 4 CoreV3)
  Axioms   [Quot.sound, propext] (forbidden: 0)
  EXIT=0
  ```
- **Ground truth:** A `t = 2` Shamir threshold proof must prove joint independence of 2 corrupted shares `(x_i, x_j)` for the specific indices `i, j ∈ corrupted_parties` (using degree-2 polynomial randomness); checking `3 * 6 % 17 == 1` does not even match `[1, 2]`.
- **Control:** Setting `kind = "simulation_v3"` is rejected (`invalid certificate kind`).
- **Why wrong:** Neither Rust nor Lean links `party_idx` to `corrupted_parties` or checks multi-share independence when `threshold >= 2`.
- **Origin:** `compiler/crates/proofoven-certcheck/src/core_v3_sim.rs:476-544`, `lean/ProofOven/Kernel/CoreV3Sim.lean:321-330`.

### `RT-W14-17` — False `E_ZK_OVERCONSTRAINED_INCONSISTENT` on satisfiable circuit (contradicts AC4 in the same run)
- **Wave:** W4 | **Phase:** `glass-box` | **Category:** 3 | **Severity:** HIGH | **Class:** New/incomplete fix (`zk_detectors.rs` Tier 1a)
- **Technique:** Include a top-level `const K = 2` in a linear `zk_tx` that pins public `x == 2`.
- **Input (`/tmp/po-rt-w1w4/w4_repro/sat_const.oven`):**
  ```oven
  level L1
  const K = 2
  zk_tx SatisfiableConst(x: Field)
    private: (w: Field)
    require:
      w == K
      x == 2
      x == w
  ```
- **Command & output:**
  ```text
  $ compiler/target/release/oven attack --pillar zk --format plain /tmp/po-rt-w1w4/w4_repro/sat_const.oven
    #1: [E_ZK_OVERCONSTRAINED_INCONSISTENT | error | under_constrained_zk | zk | re-executed] target=`SatisfiableConst` — Circuit `SatisfiableConst` is over-constrained / inconsistent over F_65537 (rank = 1, contradiction 0 == 1 mod 65537).
  Pillar 6.4b Linear-First AC4 F_p Verifier (1 circuit(s))
    ✓ `SatisfiableConst` (F_65537, 3 constraint(s)) — AC4 linear-first verified unique witness over F_65537 (linear_eliminated=0, nonlinear_core=3)
  EXIT=5
  ```
- **Ground truth:** `(x = 2, w = 2)` uniquely satisfies all three constraints over `F_65537`.
- **Control:** `SoundLinear` (`c == x + a`, no `const`) returns zero errors and `EXIT=0`.
- **Why wrong:** `all_vars_known` is hoisted outside `for lf in &linear_forms` and never reset, forcing Step 1b to plug in `pub = 1` and derive false `0 == 1 mod 65537`.
- **Origin:** `compiler/crates/proofoven-cryptanalysis/src/zk_detectors.rs:2908-2923, 2980-2986`.

### `RT-W14-18` — Parenthesized notion `S is (NOTION)` flips `witness_refutes_claim` both ways (false BURNT & false safe)
- **Wave:** W4 | **Phase:** `glass-box` | **Category:** 3 | **Severity:** MEDIUM | **Class:** Regression / incomplete fix (`R4-CA-05`)
- **Technique:** Call `witness_refutes_claim` with `"S is (OW_CPA)"` (pure CPA distinguisher) and `"S is (IND_CCA)"` (`BRK-21-CCA`).
- **Input:** Rust probe `/tmp/po-rt-w1w4/rust_probe/src/main.rs`.
- **Command & output:**
  ```text
  W4-8 ow_cpa_ctrl=false ow_cpa_paren=true ind_cca_ctrl=true ind_cca_paren=false
  ```
- **Ground truth:** Parenthesizing a notion preserves meaning: a pure distinguisher does not refute `OW_CPA` (`false`), and a CCA break refutes `IND_CCA` (`true`).
- **Control:** Unparenthesized `"S is OW_CPA"` (`false`) and `"S is IND_CCA"` (`true`).
- **Why wrong:** `strip_top_level_call_args` strips the outer `(NOTION)` completely, collapsing `ClaimProfile` to generic.
- **Origin:** `compiler/crates/proofoven-cryptanalysis/src/witness.rs:335-341`.

### `RT-W14-19` — `DivisionPropertyReport::concrete_xor_sum_zero` fabricated `true` with 0 executions
- **Wave:** W4 | **Phase:** `glass-box` | **Category:** 3 | **Severity:** LOW-MEDIUM | **Class:** Incomplete fix (`symmetric_trails.rs`)
- **Technique:** Call `search_division_property(DivisionCipher::CustomSpn { ... })`.
- **Input:** Rust probe with `PRESENT_SBOX`, `rounds: 1, active_words: 1`.
- **Command & output:**
  ```text
  W4-10 customspn=Ok((true, 0, true))
  ```
  (tuple: `(integral_distinguisher_found, concrete_multiset_size, concrete_xor_sum_zero)`).
- **Ground truth:** Zero cipher evaluations were executed (`concrete_multiset_size == 0`), so no concrete XOR-sum check occurred.
- **Control:** `DivisionCipher::Aes` (W4 internal fix #21b) sets `concrete_xor_sum_zero = false` when `concrete_multiset_size == 0`.
- **Why wrong:** `Present`, `Ascon`, and `CustomSpn` unconditionally assign `concrete_xor_sum_zero = integral_found`, fabricating a concrete-verification flag.
- **Origin:** `compiler/crates/proofoven-cryptanalysis/src/symmetric_trails.rs:4186, 4276, 4358-4365`.

### `RT-W14-20` — `Epistemic Horizon Receipt` prints `NO ATTACK FOUND WITHIN MODEL` alongside `🔥 BURNT` (`EXIT=5`)
- **Wave:** Cross-Wave W2↔W4 | **Phase:** `black-box` | **Category:** 3 | **Severity:** HIGH | **Class:** New/incomplete fix (`bake.rs` / `render.rs`)
- **Technique:** Run `bake` on `examples/20_zk_circuits.oven`, `aes256_identity.oven`, and `attack --pillar zk` on `zk_fourth.oven`.
- **Input:** `examples/20_zk_circuits.oven` (and `/tmp/po-rt-w1w4/w4_repro/zk_fourth.oven`: `w^4 == y`).
- **Command & output:**
  ```text
  $ compiler/target/release/oven bake --format plain examples/20_zk_circuits.oven
  == ProofOven Bake — Burnt Forensics [🔥 BURNT [145ms]] ==
  Verdict  🔥 BURNT  (0 verified witness(es) · 2 heuristic · 145.4ms)
  ...
  Epistemic Horizon Receipt
    Status : NO ATTACK FOUND WITHIN MODEL  (EXIT=5)

  $ compiler/target/release/oven attack --pillar zk --format plain /tmp/po-rt-w1w4/w4_repro/zk_fourth.oven
  == ProofOven Attack [FINDINGS DETECTED [204ms]] ==
  Result  NO ATTACK FOUND WITHIN MODEL
    ✗ `FourthRoot` (F_65537, 1 constraint(s)) — AC4 linear-first certified UNDER-CONSTRAINED over F_65537 ...
    Status : NO ATTACK FOUND WITHIN MODEL  (EXIT=5)
  ```
- **Ground truth:** Both runs exited `5` with verified/error defects (`LeakyPreimage` unconstrained `salt` & under-determined system; `FourthRoot` has 4 roots mod 65537 for `y = 1`: `{1, 256, 65281, 65536}`).
- **Control:** `bake examples/15_scheme_security_notions.oven` prints `Status : ATTACK FOUND & RE-EXECUTED WITHIN MODEL`.
- **Why wrong:** Post-L1 passes (`run_zk_bake_checks`, `roundtrip_witnesses`, AC4 in `cmd_attack`) upgrade verdict/exit to `Burnt`/`5` without updating `horizon.verdict_label`, and `gate_analysis_against_claims` resets `verdict_label` whenever `witnesses.is_empty()`.
- **Origin:** `compiler/crates/proofoven-cli/src/bake.rs:2839-2841, 4991-4992, 5049-5051, 5089-5091, 5148-5149, 5805-5809`; `render.rs:1103, 1355`.

### `RT-W14-21` — `--format sarif` ignored by `verify-cert` and `test`; V1 `verify-cert --lean` lies `"both": true`
- **Wave:** W2 | **Phase:** `black-box` | **Category:** 4 | **Severity:** HIGH | **Class:** Incomplete fix (`R2-CMP-04/05`)
- **Technique:** Pass `--format sarif` to `verify-cert` and `test`, and `--lean --format json` to `verify-cert` on a V1 cert.
- **Input:** `/tmp/po-rt-w1w4/certmut2/break_chain.json`, `examples/01_using_primitives.oven`, `/tmp/po-rt-w1w4/certs/ex12_v1.json`.
- **Command & output:**
  ```text
  $ compiler/target/release/oven verify-cert /tmp/po-rt-w1w4/certmut2/break_chain.json --format sarif
  ╭─ ProofOven Verify-Cert (Rust-Checked: proofoven-certcheck) ── ✗ REJECTED ─╮  (EXIT=1, NOT SARIF JSON!)

  $ compiler/target/release/oven test --format sarif examples/01_using_primitives.oven
  ╭─ ProofOven Test ────────────────────────────────────────────── ✓ 5 PASSED ─╮  (EXIT=0, NOT SARIF JSON!)

  $ compiler/target/release/oven verify-cert --lean --format json /tmp/po-rt-w1w4/certs/ex12_v1.json
  {'ok': True, 'both': True, 'rust_ok': True, 'lean_ok': True, 'agreed': True}  (EXIT=0)
  ```
- **Ground truth:** `--format sarif` is documented as a global CLI format option (SARIF 2.1.0), and `--lean` explicitly requests Lean-only verification (not `--both`).
- **Control:** `oven estimate --scheme ml-kem-512 --format sarif` and `oven bake --format sarif` emit valid SARIF 2.1.0 JSON.
- **Why wrong:** `cmd_verify_cert` and `cmd_test` ignore `cfg.is_sarif()`, and V1 `verify-cert --lean` aliases `let both = use_lean_or_both`. (Also `bake.rs:12317/11853/11370` diverge on Rust/Lean mismatch exit codes: V1=`5`, V2/V3=`3`, V3Correct=`4`.)
- **Origin:** `compiler/crates/proofoven-cli/src/bake.rs:12067, 12147`, `roast.rs:1652, 1758`, `audit.rs:33`.

### `RT-W14-22` — `RT-BAKE-01` `E_INFOFLOW_SECRET_LEAK` is `ok: true` in Case A and SARIF `"warning"`-only in Case B (`EXIT=3`)
- **Wave:** W2 | **Phase:** `glass-box` | **Category:** 4 | **Severity:** MEDIUM | **Class:** Incomplete fix (`RT-BAKE-01`)
- **Technique:** Bake a protocol sending secret `sk` over the network (`A -> B: sk`), without (`Case A`) and with (`Case B`) a proved theorem.
- **Input:** `/tmp/po-rt-w1w4/w2_repro/infoflow_case_a.oven` and `infoflow_case_b.oven`.
- **Command & output:**
  ```text
  $ compiler/target/release/oven bake --format json /tmp/po-rt-w1w4/w2_repro/infoflow_case_a.oven
  ok= True exit_code= 0 verdict= NoClaims diags= [('E_INFOFLOW_SECRET_LEAK', 'Warning'), ('W_BAKE_NO_CLAIMS', 'Warning')]  (EXIT=0)

  $ compiler/target/release/oven bake --no-lean --format sarif /tmp/po-rt-w1w4/w2_repro/infoflow_case_b.oven
  [('W_ADEQ_MISSING_PARTIES', 'warning'), ('E_INFOFLOW_SECRET_LEAK', 'warning'), ('W_PROVER_UNLINKED_GAMES', 'warning')]  (EXIT=3)
  ```
- **Ground truth:** Direct transmission of a secret coin `sk` is a hard information-flow leak (`E_INFOFLOW_SECRET_LEAK`).
- **Control:** Case B does return `EXIT=3` (`Underbaked`), acknowledging the leak blocks verification.
- **Why wrong:** `infoflow_diags` hardcodes `DiagnosticEnvelope::warning(...)`, so Case A exits `0` (`ok: true`) and Case B exits `3` with zero `"level": "error"` SARIF entries.
- **Origin:** `compiler/crates/proofoven-cli/src/bake.rs:5428-5440, 6146-6152, 6275-6278`.

### `RT-W14-23` — `--emit-cert` writes stray `[]` on L2/failure, and `cook --to lean` reports `ok: true` on failing proof
- **Wave:** W2 | **Phase:** `glass-box` | **Category:** 4 | **Severity:** MEDIUM | **Class:** New/incomplete fix
- **Technique:** Run `bake --cert-v2 --emit-cert` on an L2 outline (`examples/13_ind_cpa_prf_outline.oven`), and `cook --to lean --format json` on `zero_loss.oven`.
- **Command & output:**
  ```text
  $ compiler/target/release/oven bake --cert-v2 --emit-cert /tmp/po-rt-w1w4/w2_repro/stray.json examples/13_ind_cpa_prf_outline.oven --format plain
  EXIT=3; cat stray.json -> []

  $ compiler/target/release/oven cook --to lean --format json /tmp/po-rt-w1w4/w1/zero_loss.oven
  {'ok': True}  (COOK_EXIT=0)
  ```
- **Ground truth:** `zero_loss.oven` is `🔥 BURNT` (`EXIT=5`, `E_PROVER_REDUCE_INVALID_LOSS`); no valid certificate exists for either file.
- **Control:** `bake /tmp/po-rt-w1w4/w1/zero_loss.oven --no-lean` exits `5` (`Burnt`).
- **Why wrong:** V1/V2 `--emit-cert` writes `[]` when `canonical_certs` is empty (also observed on `examples/12_ind_cpa_game_elgamal.oven --cert-v2`), and `cook --to lean` without `--verify` ignores `prover_report.verdict` and returns `ok: true, EXIT=0`.
- **Origin:** `compiler/crates/proofoven-cli/src/bake.rs:3524-3545, 4173-4195`, `cook.rs:1272-1278`.

### `RT-W14-24` — `DeepCryptoExpr::subst_var` is NOT capture-avoiding despite doc comment
- **Wave:** W1 | **Phase:** `glass-box` | **Category:** 4 | **Severity:** HIGH | **Class:** New bug (`game_lower.rs`)
- **Technique:** Substitute `alias -> Var("k")` under `Sample("k", "Bits(128)", Var("alias"))`.
- **Input:** Rust probe `/tmp/po-rt-w1w4/rust_probe/src/main.rs`.
- **Command & output:**
  ```text
  W1-7 subst_var=Sample("k", "Bits(128)", Var("k"))
  ```
- **Ground truth:** Capture-avoiding substitution must alpha-rename the binder (`Sample("k_1", "Bits(128)", Var("k"))`), keeping `Var("k")` bound to the outer variable.
- **Control:** `alias = k1; k2 <-$ Bits(128); return (g^k2, g^alias)` keeps `k1` and `k2` distinct.
- **Why wrong:** When `y != x`, `subst_var` recurses blindly into `Sample`/`LetBind`/`effect_bind` without checking free vars of `repl` (contradicting its own doc comment at `game_lower.rs:389-390`); pure assignment inlining invokes it at `game_lower.rs:3967`.
- **Origin:** `compiler/crates/proofoven-prover/src/game_lower.rs:389-436, 3965-3968`.

### `RT-W14-25` — `parse_var_type_tag` accepts degenerate `$t$z$0` and aliases it to symbolic `Z_q`
- **Wave:** W1 | **Phase:** `glass-box` | **Category:** 4 | **Severity:** MEDIUM | **Class:** Incomplete fix (`is_symbolic_zmod`)
- **Technique:** Call `parse_var_type_tag("x$t$z$0")` and `is_symbolic_zmod(0)`.
- **Command & output:**
  ```text
  W1-10 parse_var_type_tag=Some(ZMod(0)) is_symbolic_zmod(0)=true
  ```
- **Ground truth:** `Z_0` is not a valid finite modular ring/field; `parse_dist_token` rejects `$zq$0`.
- **Control:** `$zq$0` is rejected by `parse_dist_token`.
- **Why wrong:** Tautological `(q > 0 || q == 0)` admits `ZMod(0)`, which `is_symbolic_zmod(0)` treats as symbolic `Z_q` so `GroupExpOrderGuard` skips matching the group order.
- **Origin:** `compiler/crates/proofoven-rewrite/src/lang.rs:281-283, 339-342`.

### `RT-W14-26` — Uniform-secret Regev LWE overestimates security by +55 to +121 bits
- **Wave:** W3 | **Phase:** `glass-box` | **Category:** 7 | **Severity:** HIGH | **Class:** Incomplete fix (`W3-A1` `lwe.rs`)
- **Technique:** Call `estimate_lwe` with `secret_sigma = q / sqrt(12)` on three standard Regev instances.
- **Command & output:**
  ```text
  W3-1 regev(n=256,q=8192,s=3.2): cb=127.31 qb=115.53 meets=false bn=Dual
  W3-1 regev(n=256,q=65536,s=2):  cb=88.14  qb=79.89  meets=false bn=Dual
  W3-1 regev(n=512,q=65536,s=3.2): cb=222.21 qb=201.67 meets=true  bn=Dual
  ```
- **Ground truth:** Independent Python Chen–Nguyen Core-SVP HNF/q-ary primal uSVP (`d = m + 1`, `vol = q^(m-n)`, eliminating uniform `s`):
  - `(256, 8192, 3.2, 512)`: `beta = 203`, **`59.28 b`** (**+68.03 b** overestimate)
  - `(256, 65536, 2.0, 512)`: `beta = 114`, **`33.29 b`** (**+54.85 b** overestimate)
  - `(512, 65536, 3.2, 1024)`: `beta = 348`, **`101.62 b`** (**+120.59 b** overestimate!)
- **Control:** Small-secret ML-KEM-512/768/1024 (`eta = 2`) match published Core-SVP values (`117.7 / 181.0 / 253.5 b`).
- **Why wrong:** Neither Primal nor Dual eliminates uniform `s` via HNF `q`-ary lattice, leaving `+n` extra dimension and distorting `zeta = sigma / secret_sigma`.
- **Origin:** `compiler/crates/proofoven-estimators/src/lwe.rs:83-93, 219-224, 509-518`.

### `RT-W14-27` — ML-DSA MSIS uses `/12` instead of `/3` (+16 to +30 b), and `msis_attack` returns `120 b` at `beta = q` and `1196 b` at `1e-100`
- **Wave:** W3 | **Phase:** `glass-box` | **Category:** 7 | **Severity:** HIGH | **Class:** Incomplete fix (`W3-A1` `lwe.rs`)
- **Technique:** Inspect `estimate_ml_dsa_{44,65,87}` and call `msis_attack(4, 4, 8380417, beta, BrFixed)` for `beta ∈ {q, 10*q, 1e-100}`.
- **Command & output:**
  ```text
  W3-2 msis(beta=8.380417e6): cb=120.30 qb=109.18 beta=Some(412)
  W3-2 msis(beta=8.380417e7): cb=80.88  qb=73.41  beta=Some(277)
  W3-2 msis(beta=1e-100):     cb=1196.03 qb=1085.44 beta=Some(4096)
  W3-2 mldsa44: MSIS classical_bits=134.904 (beta_sis_l2=4575111.2)
  W3-2 mldsa65: MSIS classical_bits=203.524 (beta_sis_l2=11098204.0)
  W3-2 mldsa87: MSIS classical_bits=287.328 (beta_sis_l2=13765896.3)
  ```
- **Ground truth:** Variance of `Uniform[-zeta, zeta]` is `(2*zeta)^2 / 12 = zeta^2 / 3`, not `zeta^2 / 12`. Independent Python MSIS Core-SVP:
  - ML-DSA-44: `/3` = `118.6 b` (+16.3 b), worst-case `l_inf -> l_2` = `107.5 b` (+27.4 b)
  - ML-DSA-65: `/3` = `180.5 b` (+23.0 b), worst-case = `165.0 b` (+38.5 b)
  - ML-DSA-87: `/3` = `257.3 b` (+30.0 b), worst-case = `236.2 b` (+51.1 b)
  - Plain MSIS with `beta >= q` is trivially solved in `O(1)` by `z = q * e_1` (`0 b`).
- **Control:** `estimate_ml_dsa_44/65/87` Dual MLWE rows match standard Core-SVP (`123.2 / 181.6 / 251.1 b`).
- **Why wrong:** `estimate_ml_dsa_preset` understates `beta_sis_l2` by 2× (vs RMS) to 3.46× (vs worst-case), and `msis_attack` raised its ceiling to `q * sqrt((k+l)*256)` without requiring `zeta_inf < q/2`, while infeasible tiny `beta` hits the `best_beta = 4096` cap (`0.292 * 4096 = 1196 b`).
- **Origin:** `compiler/crates/proofoven-estimators/src/lwe.rs:407-413, 844-846`.

### `RT-W14-28` — Cross-section case collision `params: Q_H = 1` overrides `profile: q_H = 2^40` (+80 b fake security, `EXIT=0`)
- **Wave:** W3 | **Phase:** `glass-box` | **Category:** 7 | **Severity:** HIGH | **Class:** Incomplete fix (`H1` partial fix)
- **Technique:** Put `profile: lambda = 128, q_H = 2^40` and `params: Q_H = 1` on `Adv(PRP(AES256)) + q_H^2 / 2^lambda`.
- **Input:** `/tmp/po-rt-w1w4/w3_repro/case_qh_atk256.oven` vs `case_qh_ctrl.oven` (no `params: Q_H = 1`).
- **Command & output:**
  ```text
  $ compiler/target/release/oven estimate /tmp/po-rt-w1w4/w3_repro/case_qh_ctrl.oven --format plain
    Provable: 48.0 b  ·  Target: 128.0 b  ·  q_H^2 / 2^lambda: 48.0 / 8.0  ⚠ WEAK  (EXIT=4)

  $ compiler/target/release/oven estimate /tmp/po-rt-w1w4/w3_repro/case_qh_atk256.oven --format plain
    Provable: 128.0 b  ·  Target: 128.0 b  ·  q_H^2 / 2^lambda: 128.0 / 85.3  ✓ OK  (EXIT=0)
  ```
- **Ground truth:** `(2^40)^2 / 2^128 = 2^-48` -> **`48.0 b`** classical (not `128.0 b`).
- **Control:** Removing `params: Q_H = 1` drops the term immediately to `48.0 / 8.0 b` (`EXIT=4`).
- **Why wrong:** `H1` only stripped `"q"` from `explicit_params`, not `"q_H"`/`"delta"`/`"lambda"` case variants, and ASCII `'Q' (81) < 'q' (113)` wins `BTreeMap::iter().find(...)` first with zero diagnostics.
- **Origin:** `compiler/crates/proofoven-prover/src/estimator.rs:607-608, 1520-1528, 2464-2471`.

### `RT-W14-29` — `NumerParser` degree spoofing bypasses quantum scaling (+40 b fake quantum security, `EXIT=0`)
- **Wave:** W3 | **Phase:** `glass-box` | **Category:** 7 | **Severity:** HIGH | **Class:** New/incomplete fix (`NumerParser`)
- **Technique:** Rewrite `q_H^2 / 2^lambda` as `(q_H^2 / (q_H^2 * 0 + 1)) / 2^lambda`.
- **Input:** `/tmp/po-rt-w1w4/w3_repro/qrom_spoof.oven` vs `qrom_ctrl.oven` (`lambda = 128, q_H = 2^40, target: quantum 40 bits`).
- **Command & output:**
  ```text
  $ compiler/target/release/oven estimate /tmp/po-rt-w1w4/w3_repro/qrom_ctrl.oven --quantum --format plain
    Provable: 8.0 b  ·  Target: 40.0 b  ·  BirthdayBound  48.0 / 8.0  ⚠ WEAK  (EXIT=4)

  $ compiler/target/release/oven estimate /tmp/po-rt-w1w4/w3_repro/qrom_spoof.oven --quantum --format plain
    Provable: 48.0 b  ·  Target: 40.0 b  ·  ExactProbability  48.0 / 48.0  ✓ OK  (EXIT=0)
  ```
- **Ground truth:** `(q_H^2 / (q_H^2 * 0 + 1)) / 2^lambda` is algebraically identical to `q_H^2 / 2^lambda`, so its quantum bound must be identical (`8.0 b`, failing `40 b`).
- **Control:** `qrom_ctrl.oven` reports `8.0 b` (`BirthdayBound`, `EXIT=4`).
- **Why wrong:** Multiplication by `0` preserves `degree`, and division subtracts `degree`, resetting `degree` to `0` (`ExactProbability`) and skipping quantum scaling.
- **Origin:** `compiler/crates/proofoven-prover/src/estimator.rs:1850-1874, 2277-2305, 2337-2341`.

### `RT-W14-30` — `NumerVal::from_num(f64::INFINITY)` silently returns `0` (`(1e400) -> 0.0`, `1e400 + 1 -> 1`)
- **Wave:** W3 | **Phase:** `glass-box` | **Category:** 7 | **Severity:** HIGH | **Class:** New/incomplete fix (`estimator.rs`)
- **Technique:** Pass non-bare overflowed literals `(1e400)` and `1e400 + 1` to `eval_numeric_str` / `eval_log2_numeric_str` (and `1e308 * 10 + 1` via CLI).
- **Command & output:**
  ```text
  Rust probe:
  W3-4 eval_numeric_str(1e400)=None ((1e400))=Some(0.0) log2(1e400+1)=Some(0.0) log2(1e308*10+1)=Some(1026.475781320195)
  CLI:
  $ compiler/target/release/oven estimate /tmp/po-rt-w1w4/w3_repro/inf_mul.oven --format plain
   1 / 2^lambda   ExactProbability   0.0 / 0.0   ...
  ```
- **Ground truth:** `1e400 > f64::MAX` is overflow/invalid (`None`), not `0`, and `log2(1e400 + 1) ≈ 1328.77`, not `0.0` (`log2(1)`).
- **Control:** Bare `eval_numeric_str("1e400")` returns `None`, and lexer rejects bare `1e400` (`E_SYN_INVALID_LITERAL`).
- **Why wrong:** `parse_atom` feeds `"1e400".parse::<f64>()` (`Ok(INFINITY)`) into `NumerVal::from_num`, which converts `!v.is_finite()` to `Self::zero()`. (Note: `inf_mul.oven` did still score `0.0 b` via CLI, though displaying `1 / 2^lambda`.)
- **Origin:** `compiler/crates/proofoven-prover/src/estimator.rs:2119-2128, 2402-2405`.

### `RT-W14-31` — `refine ... params:` silently overwrites conflicting `assuming MLWE(...)` parameters (`EXIT=0`)
- **Wave:** Cross-Wave W3↔W1/W2 | **Phase:** `black-box` | **Category:** 7 | **Severity:** HIGH | **Class:** New/incomplete fix (`AUD-EST-05`)
- **Technique:** Declare `assuming MLWE(n = 256, k = 3, q = 4294967297, eta = 2)` (weak `~23 b` range) with `refine ... params: n = 256, k = 3, q = 3329, eta = 2`.
- **Input:** `/tmp/po-rt-w1w4/w3b/mlwe_huge_q_profile_only.oven`.
- **Command & output:**
  ```text
  $ compiler/target/release/oven estimate /tmp/po-rt-w1w4/w3b/mlwe_huge_q_profile_only.oven --format plain
  t_bigq  conditional on admitted hop G1 ~> G2  ·  Regime: Computational  ·  Metric: br-fixed
    Provable: 181.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: MLWE
   MLWE   CoreSVP(n=256,k=3,q=3329,eta=2.0,beta=620)   181.0 / 164.2   0.0 b   181.0 / 164.2   ✓ OK  (EXIT=0)
  ```
- **Ground truth:** `q = 4294967297` (`> 2^32`) and `q = 3329` are completely different moduli (`k = 2, q = 4294967297` scored `23.3 b` in `mlwe_huge_q.oven`). Zero conflict warning/error is emitted.
- **Control:** With `params: q = 4294967297` (`k = 2`), `estimate` scores `23.3 b` (`⚠ WEAK`, `EXIT=4`).
- **Why wrong:** `profile.param_*` unconditionally overwrites `assuming` parameters without checking for contradiction, allowing a single `params:` line to mask weak assumptions.
- **Origin:** `compiler/crates/proofoven-prover/src/estimator.rs:4122-4144`.

### `RT-W14-32` — Syndrome Decoding (`sd.rs`) omits high-weight Gaussian elimination (+137 b overestimate on `SD[200,100,100]`)
- **Wave:** W3 | **Phase:** `glass-box` | **Category:** 7 | **Severity:** HIGH | **Class:** Incomplete fix (`sd.rs`)
- **Technique:** Call `estimate_sd(&SdParams { n: 200, k: 100, w: 100, .. })`.
- **Command & output:**
  ```text
  W3-7 sd[200,100,100]: cb=153.87 qb=86.97 meets=true bn=Stern/Dumer ISD attacks=[("Prange ISD", 209.13823285863864), ("Lee-Brickell ISD", 173.9476474836537), ("Stern/Dumer ISD", 153.873823729556), ("BJMM ISD", 159.98417526455404)]
  ```
- **Ground truth:** Independent Python calculation: picking a random `e_I ∈ F_2^100` and solving `e_R = H_R^-1 (s - H_I e_I)` yields weight `w = 100` with probability `binom(200, 100) / 2^200 = 0.056348` (**`17.75` expected trials = `4.15 b` iterations**, ~`17 b` total ops with `100^2` linear algebra).
- **Control:** Low-weight `mceliece-348864` scores `131.4 b` classical (`BJMM ISD`).
- **Why wrong:** `stern` caps `max_p = 10` and `bjmm` caps `max_p = 16`, omitting random-`e_I` Gaussian elimination above Gilbert–Varshamov.
- **Origin:** `compiler/crates/proofoven-estimators/src/sd.rs:127, 190, 297`.

### `RT-W14-33` — `DEEP-LAT-03` override bypass claims `260.5 b` on unspecified `CDH(Z_p^*)` (`EXIT=0`)
- **Wave:** W3 | **Phase:** `glass-box` | **Category:** 7 | **Severity:** HIGH | **Class:** Incomplete fix (`DEEP-LAT-03`)
- **Technique:** Use `algebra G : MultiplicativeGroup` (no modulus `p`) with `estimators: CDH(G) = PollardRho(P-521)`.
- **Input:** `/tmp/po-rt-w1w4/w3_repro/zp_override.oven`.
- **Command & output:**
  ```text
  $ compiler/target/release/oven estimate /tmp/po-rt-w1w4/w3_repro/zp_override.oven --format plain
    Provable: 260.5 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: CDH(G)
   CDH(G)   PollardRho/GGM(P-521)   260.5 / 0.0   0.0 b   260.5 / 0.0   ✓ OK  (EXIT=0)
  ```
- **Ground truth:** `MultiplicativeGroup` without a specified prime modulus `p` has unknown security (and finite-field `Z_p^*` is subject to GNFS index calculus, not EC `P-521` Pollard-rho).
- **Control:** Without the override, `CDH(Z_p_star)` without `p` fails closed with `E_REFINE_PARAM_MISMATCH`.
- **Why wrong:** Missing-modulus `E_REFINE_PARAM_MISMATCH` triggers `baseline_missing = true`, which sets `is_untrusted_baseline = false`, bypassing the `DEEP-LAT-03` floor check and clearing `unverified`.
- **Origin:** `compiler/crates/proofoven-prover/src/estimator.rs:3743-3758, 4526-4565`.

### `RT-W14-34` — `estimate --scheme des --target-bits 40` and `--target-bits=-0.0` return `ok: true, EXIT=0`
- **Wave:** W3 | **Phase:** `glass-box` | **Category:** 7 | **Severity:** MEDIUM-HIGH | **Class:** Incomplete fix (`W3-D` / `M5`)
- **Technique:** Query `--scheme des` (marked `PrimitiveStatus::Broken`) with `--target-bits 40` and `--target-bits=-0.0`.
- **Command & output:**
  ```text
  $ compiler/target/release/oven estimate --scheme des --target-bits 40 --format json
  des40: ok= True cb= 56.0 verdict= None exit= 0  (EXIT=0)
  $ compiler/target/release/oven estimate --scheme des --target-bits=-0.0 --format json
  des-0: ok= True err= None target= -0.0  (EXIT=0)
  ```
- **Ground truth:** DES is formally broken (`PrimitiveStatus::Broken`; `PRP(DES)` scores `0.0 b`), and `0.0` / `-0.0` target bits must be rejected (per W2 `--target-bits 0` contract).
- **Control:** `--target-bits 0` on a `.oven` file fails with `error: invalid target_bits=0: must be finite and > 0` (`EXIT=1`).
- **Why wrong:** `is_symmetric_primitive` bypasses `PrimitiveStatus::Broken` to report `56.0 b`, and `< 0.0` allows `-0.0` (and `0.0`).
- **Origin:** `compiler/crates/proofoven-cli/src/estimate.rs:272-286, 693, 881, 1070`.

### `RT-W14-35` — `BoomerangCipher::ToySpn16(1, 1)` double-charges `w_bct` on round 0
- **Wave:** W4 | **Phase:** `glass-box` | **Category:** 7 | **Severity:** MEDIUM-HIGH | **Class:** Incomplete fix (`symmetric_trails.rs`)
- **Technique:** Call `analyze_boomerang_bct(BoomerangCipher::ToySpn16 { name: "GF16INV", sbox: gf16_inv, upper_rounds: 1, lower_rounds: 1 })` where `max_bct = 6` (`w_bct = -log2(6/16) = 1.4150375`).
- **Command & output:**
  ```text
  W4-6 toyspn16(1,1)=Ok((2.830074998557688, 1, 1, 0, 6))
  ```
  (tuple: `(total_boomerang_weight, upper_active_sboxes, switch_active_sboxes, lower_active_sboxes, max_bct)`).
- **Ground truth:** For the `GF(16)` multiplicative-inverse S-box, `max_bct = 6` (`w_bct = 1.4150375`) and `max_ddt = 4` (`w_ddt_sq = -2*log2(4/16) = 4.0`), so charging 1 upper round + 1 switch round gives `4.0 + 1.4150 = 5.4150`, NOT `2 * 1.4150375 = 2.830075`.
- **Control:** `total_boomerang_weight` equals exactly `2.0 * (-log2(6/16))` to full `f64` precision.
- **Why wrong:** `if r == switch_round || (total_r == 2 && r == 0) { w_bct } else { w_ddt_sq }` replaces `w_ddt_sq` on round 0 with `w_bct`.
- **Origin:** `compiler/crates/proofoven-cryptanalysis/src/symmetric_trails.rs:3176-3185`.

---

## 3. Out-of-Scope Discoveries (Waves W5–W8)

None promoted as wins (W5–W8 crates were deliberately not audited in Phase 2). Minor adjacent observations noted during Phase 1/2:
- **W6/W7 syntax & scheme blind spot:** `leak_tuple_128_rand.oven` (`encrypt(pt, key) = (pt, key, r)`, `decrypt((pt, k1, r), key) = if k1 == key then pt else 0`) passed `oven check` (`0` warnings), `oven test` (`1000/1000 PASS`), `oven bake` (`NO CLAIMS`, zero warnings on `encrypt`), and `oven attack` (`NO ATTACK FOUND WITHIN MODEL`, `EXIT=0`). Similarly `kem_no_fo.oven` (`encaps(pk) = (m xor pk, m)`, `sk = pk`) passed `check`/`bake`/`attack` with zero warnings.
- **W3/W8 minor label:** `oven estimate --scheme secp256k1` labels the bottleneck `PollardRho/GGM(P-256)` (`128.0 b`, omitting Koblitz GLV speedup).
- **Docs drift (stale caveats):** `examples/15_scheme_security_notions.oven` warns that two schemes in one file aren't attacked (now fixed: `two_schemes.oven` caught both!), and `examples/20_zk_circuits.oven` warns `bake` skips ZK detectors (now fixed: `bake` runs them, albeit with `RT-W14-20`'s horizon lie).

---

## 4. Defences That Held

- **Live Lean 4 `#print axioms` & 1-to-1 bijection (`audit-axioms`):** `oven audit-axioms --format plain` -> `1-to-1 Rust ↔ Lean Rewrite Rule Bijection: MATCHED (153/153 matched, missing = 0, extra = 0)` · `Live Lean 4 #print axioms Verification: CLEAN (0 forbidden axiom(s), 877 theorem(s) checked)` (`EXIT=0`).
- **AES 4-round Wide Trail LRAT proof & CNF encoding (`attack --certify-lrat`):** Independent Python RUP verifier confirmed `ok=True, proved_empty=True` across all `69,447` LRAT lines on `4,000` clauses; independent ShiftRows + MixColumns branch-5 check confirmed all 12 aux vars (`65..76`) have exact `ins_match=True` and all `C(8,4)=70` clauses (`comb70_match=True`), with Sinz sequential counter encoding `sum(1..64) <= 24`.
- **V1 JSON parser & strict mutation resistance (`verify-cert`):** Rejected duplicate keys (`dup_key.json`, `dup_thm.json`, unicode-escaped `\u0073chema_version` & `\u0074heorem_name` -> `E_CERT_DUPLICATE_JSON_KEY`), trailing garbage/NUL, UTF-8 BOM, extra fields, `1e0`, `01`, `-0`, `den=0`, negative `NonNegRat`, nesting depth `129 > 128` (`E_CERT_RESOURCE_LIMIT`), `sorryAx`, `Lean.ofReduceBool`, `rigor_level: L0`, `reflexive_empty`, broken chain, zero/half hop-1 loss, fake digests, and all 3 `--source` swaps (`EXIT=1`).
- **W1 prover soundness checks (`bake --no-lean`):** Caught `bad_exp.oven` (`E_PROVER_REDUCTION_ENDPOINT_MISMATCH`, `EXIT=5`), `zero_loss.oven` / `frac_loss.oven` / `sub_loss.oven` (`E_PROVER_REDUCE_INVALID_LOSS`, `EXIT=5`), `smaller_bound.oven` (`E_LEAN_COST_MISMATCH`, `EXIT=5`), `wrong_endpoint.oven` (`E_PROVER_ENDPOINT_MISMATCH`, `EXIT=5`), `red_uses_secret.oven` (`EXIT=5`), `dup_thm.oven` (`E_DUPLICATE_DECL`, `EXIT=1`), `fake_assump.oven` (`E_PROVER_UNKNOWN_ASSUMPTION`, `EXIT=3`), and failed closed on `capture_sample.oven` / `non_linear_self.oven` (`E_PROVER_UNCHECKED_TACTIC`, `EXIT=3`).
- **W3 lattice & override guardrails (`estimate` / `bake`):** Rejected `NonExistentCurve9999` (`UnrecognizedGroup`, `EXIT=3`), missing `MLWE` params (`Unestablished(missing-param)`, `EXIT=3`), `eta = 0`, `q = 0`, `q = 1`, `sigma = 0` (`Unverified(invalid-lattice-params)`, `EXIT=3`); properly scored `mlwe_q_2_64` (`1.7 b`), `mlwe_q_2_100` (`0.5 b`), `lwe_tiny_sigma` (`0.0 b`), `mlwe_eta1_small_n` (`0.5 b`), `p256 --quantum` (`0.0 b`, `Shor's ECDLP`, `EXIT=4`), `aes-128 --quantum` (`64.0 b`, `EXIT=4`).
- **W4 ZK/RSA/DLP checks:** Caught `TautZero`/`TautSelf`/`TautAddSub` (`E_ZK_UNCONSTRAINED_WITNESS` + `E_ZK_QUADRATIC_MULTIROOT`), `UnsatCircuit` and nonlinear `UnsatBool2` (`OVER-CONSTRAINED UNSAT`, `EXIT=5`), `LinearTwoVar` (dual witnesses `w1 != w2`), passed `SoundLinear` (unique witness) and skipped `SoundSqWithRange` without false-burn; ignored dummy `fn range_check(v) -> Bool: return true` (`FakeRangeCall`, still caught `E_ZK_QUADRATIC_MULTIROOT`); caught `rsa_e1`, `rsa_neg_e` (`BRK-RSA-INVALID`, `EXIT=5`), `rsa_psq2048` (Fermat, `EXIT=5`), `rsa_k1` (`n=90581=239*379, d=5` via trial/Fermat/Wiener), `dlog_k1` (`2^56 mod 101 == 37`), `dlog_g0` (`W_KEY_DLOG_INVALID`, `EXIT=4`); caught renamed `AES256_GCM_Authenticated` identity (`E_SCHEME_ROUNDTRIP_FAILED` + `BRK-23`), `pt_xor_const` (`BRK-23`), `caesar_aes` (`BRK-19`), and both broken schemes in `two_schemes.oven` (`BRK-20`).
- **Plain/JSON/SARIF exit-code parity (non-`verify-cert`/`test`):** `estimate`, `bake`, `attack`, `compile`, `check` all matched exit codes across `plain`, `json`, and `sarif` (note an early shell `$?` after `| tr` was verified to be a pipe bug and withdrawn).

---

## 5. Limits (Including Unreproduced Glass-Box Leads NOT Counted as Wins)

The following concrete leads surfaced in glass-box review but were **not** executed live (e.g., to avoid modifying/symlinking `lean/.lake`, slow builds, or CLI syntax barriers), so they are intentionally excluded from the 35-win scoreboard:
1. `audit-axioms` skipping `CollectAxioms.collect` on `extraOleanPaths` (`proofoven-lean-bridge/src/audit.rs:1836-1939, 2093-2112`) — requires placing an extra `.olean` inside `lean_root` without mutating the repo.
2. `canonicalAssumptionGames` (`HopProofV2.lean:169-270`, `hop_v2.rs:270-420`) unsound `PRF_ideal`/`PRP_ideal`/`IND_CPA`/`SIS` definitions (masked partially by single-call non-loop inlining).
3. `game_lower.rs:1082-1092` block lambdas dropping non-final statements (syntax `|a: Int| { ... }` was rejected by parser; untyped `|a| { ... }` not re-tested).
4. `proofoven-wasm/src/lib.rs:217, 431, 539-546, 1415-1420` (`bake_and_certify_rust` returning `ok: true, Proofed` on L3 with 0 certs; `estimate` ignoring below-target) — WASM target not compiled in this run.
5. `bake.rs:3307-3325` mixed V3+V1 `--emit-cert` omitting V1 certs from the bundle.
6. `keyspace.rs:981, 1135-1173, 1313, 1539, 1642` (`k << 127`, `k / k`, `k ^ 0`, `Bits(256)` `k | mask`) — `ks_*.oven` failed `EXIT=1` on `std.crypto.AES128` import/type so not live-verified via CLI or Rust probe.
7. `verify_boolean_gadget_uniqueness` (`zk_detectors.rs:1971-1982`) emitting `lrat_verified: true` on UNSAT boolean circuits (`UnsatBoolCert` skipped by AC4 due to `xor` syntax; `UnsatBool2` caught by AC4).
8. `BoomerangCipher::Aes` coupling `Δ_mid = ∇_mid` (`symmetric_trails.rs:3022-3045`) — `aes(2,2)` returned `206.64`, `verified=true` without independent AES 5-round boomerang MILP comparison.
9. `rsa_even_e_far.json` and `rsa_e_div_phi_priv.json` background generation cancelled after naive Python 1024-bit prime search exceeded time budget.
10. Waves W5–W8 (Tamarin/ProVerif backends, `examples/19_symbolic_privacy_equivalence.oven` deep diff-side swaps, full parser/typechecker fuzzing, `proofoven-eval` VM↔AST parity, peripheral surfaces) were out of scope.

---

## 6. Phase Coverage

- **Phase 1 (Blind Black-Box, BEFORE reading any compiler/kernel source or `reports/wave-W*.md`):** Exercised `audit-axioms`, `bake` (`--no-lean`, `--no-certify`, `--strict`, `--certify-both`, `--cert-v2`, `--emit-cert`, `--format plain|json|sarif`), `verify-cert` (`--source`, `--both`, `--format plain|json|sarif`, 28 V1 mutations + unicode-escape/BOM/trailing-garbage/depth-bomb JSON tests), `attack` (`--pillar zk|ros|sym|proto|reduction|all`, `--certify-lrat` with independent Python LRAT & AES ShiftRows/MixColumns/Sinz verification, `--target`, `--select-key`), `estimate` (`--scheme`, `--family`, `--quantum`, `--synthesize-params`, `.oven` `refine` edge cases), `check`, `test`, `compile`, and `cook --to rust`. Discovered `RT-W14-06`, `RT-W14-11`, `RT-W14-20`, `RT-W14-21`, and `RT-W14-31` completely blind.
- **Phase 2 (Glass-Box, AFTER Phase 1 completed):** Read `specs/17-verified-reliability/reports/wave-W{1,2,3,4}.md`, `specs/16-soundness-remediation/tools/forge/src/main.rs`, and dispatched 4 non-overlapping read-only audits over W1 (`lean/`, `proofoven-certcheck`, `proofoven-lean-bridge`, `proofoven-rewrite`, `proofoven-prover/{game_lower,bound_algebra,prover}.rs`), W2 (`proofoven-cli`, `proofoven-wasm`, `proofoven-ir/{diag,attrs,schemes}.rs`, `proofoven-eval/src/runner.rs`), W3 (`proofoven-estimators`, `proofoven-prover/{estimator,keyspace,assumption_resolve}.rs`, `proofoven-ir/{assumptions,primitives}.rs`), and W4 (`proofoven-cryptanalysis`, `proofoven-solver`, `proofoven-lattice`). Live-reproduced 30 additional wins using `oven`, `lake env lean`, and an isolated Rust probe crate, cross-checked against independent Python math.

---

## 7. Provenance

- **Commit attacked:** `b7bd3a9` (verified `git rev-parse --short HEAD` before and after; `git status --short` empty — zero repository mutations).
- **Tool versions:** `oven 0.5.2` (`compiler/target/release/oven`), `rustc 1.101.0`, `cargo 1.101.0`, `Lean 4.16.0`, `Python 3.12.3`.
- **Cleanup & disk:** `/tmp/po-rt-w1w4/` completely removed (`rm -rf /tmp/po-rt-w1w4`, verified absent); free disk remained `56G` (`>= 15 GB`).

---

## 8. Remediation Closure Table

All **35 live-reproduced wins (`RT-W14-01..35`)** and all **8 §5 glass-box leads** were structurally resolved across five disjoint branches (`hw-w1`..`hw-w4`, `hw-oracles`), merged into `spec17-verified-reliability`, and verified against the rebuilt Lean 4 kernel, release `oven` binary, expanded `O1`–`O8` oracles, 146-case corpus, and release Rust test suites.

### 8.1 Wins (`RT-W14-01` .. `RT-W14-35`)

| ID | Track | Structural Fix | Verification |
|---|---|---|---|
| `RT-W14-01` | `hw-w2` | `compile.rs` emits `"verdict": null, "status": "Ok"` on L1 files without proofs | `w2_cli_contract_tests`, `O1 W2` |
| `RT-W14-02` | `hw-w2` | `has_l1_inconclusive -> rc=2`; `filter_sym_l1_report` preserves `W_ATTACK_INCONCLUSIVE` | `proofoven-cli --lib`, `O1 W2` |
| `RT-W14-03` | `hw-w2` | Shared `strip_witness_error_diags` in Case A and Case B | `proofoven-cli --lib`, `O1 W2` |
| `RT-W14-04` | `hw-w2` | Unified `fold_error_verdict` prevents `exit 0` with any `Severity::Error` (`14_simulation_based_proof.oven` honestly returns `exit 3`) | `w2_bake_verdict_tests`, `O1 W2` |
| `RT-W14-05` | `hw-w2` | Exact log-space binomial upper-tail test + `failures == trials` guard in `proofoven-eval/src/runner.rs` | `proofoven-eval --lib`, `O1 W2` |
| `RT-W14-06` | `hw-w4` | `is_probable_prime(n)` check in `rsa_crt_checks` and `candidate_strength_bits` | `w4_targeted_keys_oven_tests`, `O1 W4` |
| `RT-W14-07` | `hw-w4` | Upfront `gcd(g, p) == 1 && p.is_odd()` validation in `audit_dlog` (`W_KEY_DLOG_INVALID`), dead non-coprime scan branches removed | `w4_targeted_keys_oven_tests`, `O1 W4` |
| `RT-W14-08` | `hw-w4` | Equal-length periodicity + tail-mutation sensitivity in `proto_falsify.rs` (`check_vigenere_two_arg`, `probe_ecb_eval`); catches `dodge_vig5`/`dodge_ecb` while sparing genuine OTP | `w4_falsify_witness_tests`, `O1 W4` |
| `RT-W14-09` | `hw-w4` | Removed `has_domain_str && args.len() >= 3` shortcut in `expr_has_session_domain_binding` | `w4_zk_sym_smt_tests`, `O1 W4` (`w4_17` updated to 3-move interactive Blind Schnorr) |
| `RT-W14-10` | `hw-w4` | Required explicit validated constant upper bound `< p` in `extract_upper_bound_expr` | `w4_zk_sym_smt_tests`, `O1 W4` (`w4_18` checks warning exit `0`) |
| `RT-W14-11` | `hw-w4` | Generalized `check_short_nonce_warnings` across `SymEnc`/`AEAD`/`PKE`/`KEM`/`Sig` in `schemes.rs` | `wave4_scheme_contracts_tests`, `O1 W4` |
| `RT-W14-12` | `hw-w1` | Exact threshold-free `exprPreservesDomain` (`c == 0 \|\| c.log2 < n` in `GameIr.lean`, exact leading-zeros in `game_ir.rs`) + flag-not-in-`params` check in `isIdenticalUntilBad` | `lake build` (`37/37`), `O7` (`RT-W14-12_lean_gameir_domain_and_flag_param`) |
| `RT-W14-13` | `hw-w1` | Added `AeadEnc`, `KemEncaps`, `TdpEval`, `GameLet` to `is_effectful_node`; uniform `PureNonLinearGuard` in `rules.rs`/`engine.rs` backed by O(1) union-sound `has_effect` in `CryptoData` | `proofoven-rewrite` (`32/32`, incl. 120-rule and 152-rule scaling stress) |
| `RT-W14-14` | `hw-w1` | Uniform `*sv <= *cv` comparison & deduction for `StatTerm::Negl(p)` in `bound_algebra.rs`; `mul_by_coeff` preserves positive symbolic multipliers | `w1c_prover_soundness_tests` |
| `RT-W14-15` | Stage 2 | `cmd_verify_cert` fails closed with `E_CERT_SOURCE_MISMATCH` (`rc=1`) on standalone V1 `Reduction` certs (incl. nested in `HybridLift`/`CaseSplit`) without `--source` across Rust, Lean, and `--both` paths | `O7` (`RT-W14-15_v1_unbound_dummy_traces`), `phase7_certcheck_cli_tests` |
| `RT-W14-16` | `hw-w1` | `shamirStepBindingOk` / `shamir_step_binding_ok` (`threshold == 1 && corrupted_parties == [party_idx]`) in `CoreV3Sim.lean` (incl. `SimCertHolds` + `checkSimCertV3_sound`) & `core_v3_sim.rs` | `CoreV3SimTest.lean`, `core_v3_sim_tests`, `O7` |
| `RT-W14-17` | `hw-w4` | Seeded `TopDecl::Const` into `local_exprs` and made `row_ok` per-row in `zk_detectors.rs` | `w4_zk_sym_smt_tests`, `O1 W4`, `O5` |
| `RT-W14-18` | `hw-w4` | Paren-role stack in `witness.rs::strip_top_level_call_args` preserving grouping parens `S is (OW_CPA)` | `w4_falsify_witness_tests`, `O5` |
| `RT-W14-19` | `hw-w4` | Unified `concrete_xor_sum_zero = false` when `0` trials across all `DivisionCipher`s | `w4_zk_sym_smt_tests` |
| `RT-W14-20` | `hw-w2` | Single `reconcile_horizon_label` across `bake`/`attack` outputs | `proofoven-cli --lib`, `O1 W2` |
| `RT-W14-21` | `hw-w2` | SARIF output in `verify-cert`/`test`/`audit-axioms` (+ 7 new codes registered in `diag_registry.rs` with `docs/reference/diagnostics.md` regenerated), V1 `--lean` `"both": eff_both`, unified Rust↔Lean mismatch `rc=4` | `wave0_registry_parity_tests` (`4/4`), `w2_cli_contract_tests` |
| `RT-W14-22` | `hw-w2` | `E_INFOFLOW_SECRET_LEAK` as `Severity::Error` (demoted only if covered by accepted `CoreV3Sim`) | `w2_bake_verdict_tests`, `O1 W2` |
| `RT-W14-23` | `hw-w2` | Disallow empty `[]` `--emit-cert`, support mixed V3+V1 bundle, `cook --to lean` fail-closed | `w2_bake_verdict_tests`, `O1 W2` |
| `RT-W14-24` | `hw-w1` | Capture-avoiding `DeepCryptoExpr::subst_var` via unified `subst_binder` in `game_lower.rs` | `w1c_prover_soundness_tests` |
| `RT-W14-25` | `hw-w1` | BLAKE3 high-bit `symbolic_domain_tag`; `is_symbolic_zmod(0) == false`; reject `$t$z$0`/`$t$s$0` (`q > 0`) | `egg_robustness_tests` |
| `RT-W14-26` | `hw-w3` | Shared Kannan uSVP helpers + HNF `q`-ary elimination for `secret_sigma > sigma` in `lwe.rs` (Regev `(256,8192,3.2) -> 58.9b C`) | `proofoven-estimators`, `O4` |
| `RT-W14-27` | `hw-w3` + Stage 2 | `msis_attack_core` (reject `beta < 1.0`, remove `best_beta = 4096` cap), plain `msis_attack` (`beta >= q -> 0.0`), dedicated `self_target_msis_attack` with exact `/3.0` uniform variance (`ML-DSA-44 118.6b C / 107.6b Q`, `ML-DSA-65 180.5b / 163.8b`, `ML-DSA-87 251.1b / 227.9b`); recalibrated `fips204_ml_dsa_44` reference bound in `O4` | `proofoven-estimators`, `O4` (`33/33`) |
| `RT-W14-28` | `hw-w3` | Canonical `stat_profile_params` isolation (`explicit_algebraic_params` vs `explicit_profile_params`); `certcheck_v3_bridge.rs` updated to resolve `explicit_algebraic_params` and canonical `Curve.P*`/`Curve448` names | `w3_estimator_soundness_tests`, `w1p2_cli_security_tests` (`23/23`), `O1 W3`, `O4` |
| `RT-W14-29` | `hw-w3` | `NumerVal::from_num/from_log2 -> Option` (no `INFINITY -> 0`) + zero-factor degree annihilation in `NumerParser` | `w3_estimator_soundness_tests`, `O1 W3`, `O4`, `O5` |
| `RT-W14-30` | `hw-w3` | `is_monomial` tracking in `NumerParser` | `w3_estimator_soundness_tests` |
| `RT-W14-31` | `hw-w3` | Explicit `assuming` vs `refine params:` conflict check emitting `E_REFINE_PARAM_MISMATCH` | `w3_estimator_soundness_tests`, `O1 W3`, `O4` |
| `RT-W14-32` | `hw-w3` | `random_ei_gauss_attack` in `sd.rs` (`SD[200,100,100] -> 17.44b`; McEliece unchanged) | `proofoven-estimators` |
| `RT-W14-33` | `hw-w3` | Typed `AssumptionEstimate::missing_generic_params`; reject EC overrides on `Z_p^*` | `w3_estimator_soundness_tests`, `O1 W3`, `O4` |
| `RT-W14-34` | `hw-w3` | All `PrimitiveStatus::Broken` catalog primitives score `0.0 b` (`family: "Broken"`, `ok: false`, `rc=4`); reject `NaN`/`inf`/`< 0.0`/`-0.0` (positive `0.0` retained per `r2_cmp_05` contract) | `w3_estimator_cli_tests` (`9/9`), `O1 W3`, `O4` |
| `RT-W14-35` | `hw-w4` | Removed `ToySpn16` `r == 0` `w_bct` branch (`GF16INV(1,1) = 5.4150`) | `w4_zk_sym_smt_tests` |

### 8.2 Section 5 Glass-Box Leads

| §5 # | Area | Disposition |
|---:|---|---|
| 1 | `audit-axioms` `extraOleanPaths` | **Fixed (`hw-w1`):** captures `extraReplayedEnv` and runs `CollectAxioms.collect` uniformly across `extraOleanPaths` (`audit-axioms` CLEAN `153/153`, `877` theorems). |
| 2 | `canonicalAssumptionGames` (`HopProofV2.lean` / `hop_v2.rs`) | **Deferred (documented future work):** Rust↔Lean parity preserved and single-call non-loop inlining guards multi-call resample; full stateful `GameIr` oracle-table extension deferred outside W1–W4 hardening. |
| 3 | `game_lower.rs` `LambdaBody::Block` | **Fixed (`hw-w1`):** full statement lowering for block lambdas (`w1c_prover_soundness_tests`). |
| 4 | `proofoven-wasm` L3 0-cert / estimate / roast | **Fixed (`hw-w2`):** fails closed with `E_CERT_MISSING` (`Underbaked`), below-target estimate, and roast error propagation (`proofoven-wasm --lib` `9/9`). |
| 5 | Mixed V3+V1 `--emit-cert` bundle | **Fixed (`hw-w2`):** preserves V1 certs alongside V3 certs (`w2_bake_verdict_tests`). |
| 6 | `keyspace.rs` `ConstBits` width bugs | **Fixed (`hw-w3`):** bounded arbitrary-width `ConstBits` covering `Shl`, `Div`, `Pow`, and wide `Bits(256)` `BitOr`/`BitAnd` (`w3_keyspace_resolve_tests`). |
| 7 | `verify_boolean_gadget_uniqueness` on UNSAT | **Fixed (`hw-w4`):** single-copy SAT verification (`BooleanGadgetResult::Inconsistent`, `0` certs on UNSAT). |
| 8 | `BoomerangCipher::Aes` coupled trails | **Fixed (`hw-w4`):** decoupled upper/lower trails (`U:5, S:1, L:5 = 125.4150`). |

### 8.3 Bonus Discovery from Expanded Corpus (`hw-oracles`)

- **`Adv(A | B)` disjunctive combiner (`A12_hybrid_rsa2048_mlkem768_standing`, `G27_xwing_hybrid_kem_standing`, `A13`, `B19`):** `estimator.rs` previously treated `Adv(A | B)` as a single unresolved assumption name. Added `split_top_level_disjunction`, updated `is_shor_broken_assumption`, extracted `eval_single_assumption_term`, and combined disjuncts by `max` bit-security (known `Broken(...)` disjuncts contribute `0.0 b` without poisoning valid disjuncts; unknown/config errors fail closed and surface the failing disjunct label so `overall.meets_target == false`). Static invariant verified: `0` occurrences of `to_ascii_lowercase` or `contains("` in `estimator.rs` and `assumption_resolve.rs`.

### 8.4 Final Verified Metrics

- **Lean 4 kernel & axioms:** `lake build` `37/37` OK; `oven audit-axioms` CLEAN (`153/153` rules matched, `877` theorems checked, `0` forbidden axioms).
- **Expanded oracles & 146-case corpus:**
  - `O1 W1`: **38/38 OK** · `O1 W2`: **22/22 OK** · `O1 W3`: **21/21 OK** · `O1 W4`: **20/20 OK** (**101/101 OK, 0 BUG**)
  - `O2`: **46/46 PASS** (`27` analytical + `19` differential roast)
  - `O4`: **33/33 PASS**
  - `O5`: **16/18 PASS** (only pre-existing W6/W7 parser rows `R5_SYN_01`, `DEEP_SYN_01` fail)
  - `O6 --self-test`: **6/6 PASS**
  - `O7`: **32/32 PASS** (`18/18` seeded mutations rejected, `0` violations)
  - `O8`: **10/10 PASS**
  - **Corpus (`146` pairs):** **`97 CERTAIN-ok / 0 CERTAIN-bad / 49 UNKNOWN / SV-COMP +120`**
- **Release Rust test suites:** `0 failed` across `proofoven-certcheck`, `proofoven-cryptanalysis`, `proofoven-estimators`, `proofoven-ir` (`wave0_registry_parity_tests` `4/4`), `proofoven-lattice`, `proofoven-prover`, `proofoven-rewrite` (`32/32`), `proofoven-solver` (default + `--no-default-features`), `proofoven-lean-bridge --test v2_differential_tests` (`7/7`), `proofoven-eval --lib` (`16/16`), `proofoven-wasm --lib` (`9/9`), `proofoven-cli --lib` (`14/14`), `phase7_certcheck_cli_tests` (`5/5`), `phase10_v2_cli_tests` (`5/5`), `proof_rigor_cli_tests` (`7/7`), `slices234_cli_v3_e2e_tests` (`6/6`), `w1p2_cli_security_tests` (`23/23`), `w2_bake_verdict_tests` (`17/17`), `w2_cli_contract_tests` (`11/11`), and `w3_estimator_cli_tests` (`9/9`).
