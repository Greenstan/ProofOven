# Deep-Dive Exploration #2: Evaluator, VM, AOT Codegen, Algebra & Stdlib KATs

- **Scope:** `compiler/crates/proofoven-eval/` (evaluator `eval.rs`, bytecode VM `vm.rs`, value representation `value.rs`, runner `runner.rs`, all `stdlib/*.rs` and self-hosted `stdlib/*.oven` modules) and `compiler/crates/proofoven-cli/` (`roast`, `test`, `cook --to rust` / `rust_codegen.rs`).
- **Binary Under Test:** `compiler/target/release/oven` (`oven 0.5.1`, commit `488acf9`), invoked with `--format plain`.
- **Independent Ground Truth:** Python 3 (`cryptography 41.0.7`, `hashlib`, `hmac`, exact integer/field/matrix math, NIST FIPS 197 / FIPS 203 / SP 800-38A / SP 800-38D / SP 800-232, RFC 4231 / 4493 / 8017 / 8439, NSA SPECK ePrint 2013/404).
- **Overlap Check:** Filtered against Spec 14/15/16 known issues and `specs/17-verified-reliability/reports/gate-G-A.md` §4 (`S17-A-01`..`S17-A-12`, `EV-01`..`EV-05`). Previously-marked-fixed Spec 16 items (`EV-01`, `EV-02`) are reported ONLY where concrete live bypasses were reproduced.

---

## 1. Summary Table of New Findings (`DEEP-EVAL-01`..`DEEP-EVAL-21`)

| ID | Class (§6) | Severity | One-Line Summary | Status |
|---|---|---|---|---|
| `DEEP-EVAL-01` | `SOUND-FP` / `SELF-ASSERTED` / `TRANSLATION-UNSOUND` | **CRITICAL** | `cook --to rust --certify` prints `[✓ CERTIFIED]` / `VERIFIED` via a tautological Lean cert while emitting semantically diverging 64-bit wrapping `i64` Rust (truncated `/`, Euclidean `%`, negative constant-folded `1 << 63`, broken `<<`/`>>`/`<<<`/`>>>`, duplicate `fn main`). | **CONFIRMED** |
| `DEEP-EVAL-02` | `SOUND-FP` | **CRITICAL** | `ZKP.prove`/`SigmaBullets.prove` & `verify` ignore the statement-witness relation and prove knowledge of a freshly hashed dummy scalar, accepting false statements and wrong witnesses (`ZKP.verify(7*G, prove(7*G, 999999)) == true`). | **CONFIRMED** |
| `DEEP-EVAL-03` | `SOUND-FP` | **CRITICAL** | Wesolowski `VDF.verify` accepts the $O(1)$ forgery `(y = 0, pi = 0)` for every generator `g`, delay `T` (e.g. $10^9$), and modulus `N >= 3` (`0^l * g^r ≡ 0 mod N`), breaking VDF uniqueness and soundness. | **CONFIRMED** |
| `DEEP-EVAL-04` | `SOUND-FP` | **CRITICAL** | `Pr[e1] == Pr[e2]` (and `!=`) bypasses `EV-01` confidence intervals and `sufficient = false`, passing `assert(Pr[f(1e-6)] == Pr[1 == 2])` and `assert(Pr[f(1e-6)] == Pr[f(1e-5)])` as `✓ PASS` with `Inconclusive: 0`. | **CONFIRMED** |
| `DEEP-EVAL-05` | `SOUND-FP` / `FAIL-OPEN` | **CRITICAL** | `P256.is_on_curve`, `Ristretto255.is_on_curve`, and `BLS12_381.is_on_curve` accept points from *other* curves; `P256.is_on_curve` accepts non-canonical `x >= p` (breaking `== G`); `ec_add`/`ec_scalar_mul` operate on off-curve and Ed25519 torsion points unvalidated. | **CONFIRMED** |
| `DEEP-EVAL-06` | `SOUND-FP` | **HIGH** | `FROST.verify` and `AdaptorSig.verify` accept the identity public key `O` with forged zero signature `(O, 0)` on arbitrary messages (`0 * G == O + c * O`). | **CONFIRMED** |
| `DEEP-EVAL-07` | `SOUND-FP` / `SOUND-FN` | **HIGH** | `Shamir.split(secret, t, n, p)` allows `n >= p` (leaking plaintext `secret` in share `x = p ≡ 0 mod p`) and composite `p`, and samples biased coefficients capped at $2^{256}$. | **CONFIRMED** |
| `DEEP-EVAL-08` | `SOUND-FP` / `FAIL-OPEN` | **HIGH** | `Rabin.invert`, `GoldwasserMicali.decrypt`, and `Paillier.decrypt` silently return bogus values on non-QRs / zero / non-coprime ciphertexts instead of rejecting invalid domain elements. | **CONFIRMED** |
| `DEEP-EVAL-09` | `TRANSLATION-UNSOUND` | **HIGH** | Live AST-walker (`eval.rs`) vs Bytecode VM (`vm.rs`) semantic divergence: `Byte` bitwise ops (`xor`, `&`, `|`) with out-of-range `Int` (`256`, `-1`) silently truncate `(& 0xFF)` in the VM but error in the AST-walker. | **CONFIRMED** |
| `DEEP-EVAL-10` | `SOUND-FN` / `FAIL-OPEN` | **HIGH** | `exec_protocol` has no per-party variable isolation: all parties share a single flat scope, so `Bob.x = 222` silently overwrites `Alice.x = 111` (Alice outputs `222` while `PartyView` reports `Inputs: x=111`). | **CONFIRMED** |
| `DEEP-EVAL-11` | `HARDCODED` / `NAME-BASED` | **HIGH** | Bypass of `EV-02` fix: `exec_protocol` gates hardcoded `sk_s = 1, sk_l = 1, pk = 2*G` injection behind `format!("{:?}", def.body).contains("ThresholdExp")`, triggered even by a string literal `"ThresholdExp"`. | **CONFIRMED** |
| `DEEP-EVAL-12` | `INCOMPLETE-SILENT` | **HIGH** | `on input`, `on recv`, `on corrupt`, and `on heal` handlers inside `protocol` declarations are silently ignored (`ProtoStmt::OnHandler { .. } => {}`); `on corrupt`/`on heal` are also ignored in `functionality`. | **CONFIRMED** |
| `DEEP-EVAL-13` | `SOUND-FN` | **HIGH** | Matrix `det(M, m)`, `inv(M, m)`, and `Matrix(Z(m), M)^-1` over composite rings $\mathbb{Z}/m\mathbb{Z}$ falsely reject invertible matrices (including self-inverse `[[2,3],[3,2]]` mod 6 with $\det = 1$). | **CONFIRMED** |
| `DEEP-EVAL-14` | `TYPE-ERASURE` | **HIGH** | `Bits(n)` / `Bytes(1)` runtime type erasure: `Bits(8)` and `Bytes(1)` sample as `Int` (breaking `Hex.encode`, allowing `Bits(8) xor Bits(16)`, inverting `__bit_slice` to LSB-0), `Bits(5) \|\| Bits(12)` yields 24 bits, and `&`/`|`/`xor` silently zero-extend/negate/truncate mismatched widths. | **CONFIRMED** |
| `DEEP-EVAL-15` | `HARDCODED` / `SOUND-FN` | **HIGH** | `discrete_gauss(sigma)` implements rounded continuous normal `(BoxMuller * sigma).round()` instead of discrete Gaussian $D_{\mathbb{Z},\sigma}$, yielding $\ge 8.95\%$ TVD error at $\sigma=0.3$ (and $>10.4\%$ at $\sigma=0.5$). | **CONFIRMED** |
| `DEEP-EVAL-16` | `ROBUSTNESS` | **MED** | Unchecked negative/huge sizes crash the runtime: `Bits(-8)` aborts with OOM `SIGABRT`, `Set(Bool, -1)` panics with `capacity overflow`, and `uniform(0..=i128::MAX)` wraps `end + 1` to `i128::MIN`. | **CONFIRMED** |
| `DEEP-EVAL-17` | `ROBUSTNESS` | **MED** | `1 clmul -1` hangs in an unbounded infinite loop in `eval_bin_clmul` (bypassing `--max-steps`) because arithmetic right-shift of negative `BigInt` never reaches zero. | **CONFIRMED** |
| `DEEP-EVAL-18` | `SOUND-FN` / `ROBUSTNESS` | **MED** | Integer overflow/edge inconsistencies: `abs(-(2^127))` wraps to negative `-2^127`; `1 << 127` wraps to `-2^127` and `1 << 128` wraps to `0` (contradicting `2^127` and `BigInt <<`); `0 ^ -1` returns `inf`. | **CONFIRMED** |
| `DEEP-EVAL-19` | `TYPE-ERASURE` / `FAIL-OPEN` | **MED** | Cross-ring/cross-field `<` succeeds (`Z(5)(2) < Z(7)(3) == true`, `GF(2^8)(3) < GF(2^4, 0x13)(4) == true`); `==` breaks transitivity without error; `GF(2^4, 0x03)` promotes degree-1 poly `0x03` to `0x13`. | **CONFIRMED** |
| `DEEP-EVAL-20` | `FAIL-OPEN` | **MED** | `eval_sample` accepts any deterministic function call on the RHS of `<-$` (`let x <-$ abs(-5)` succeeds as `5` and records it as a random coin). | **CONFIRMED** |
| `DEEP-EVAL-21` | `HARDCODED` / `SOUND-FN` | **MED** | `ElGamal.encrypt` samples `r = from_bytes_be(rand_bytes(32)) % order`, allowing `r == 0` (emitting unblinded `(O, m * G)`), introducing 6.67% relative modulo bias on Ristretto255, and skipping `is_on_curve(pk)`. | **CONFIRMED** |

---

## 2. Detailed Findings (§6 Format)

### `DEEP-EVAL-01` — Certified AOT Rust Codegen (`cook --to rust --certify`) Emits Tautological "VERIFIED" Cert for Semantically Diverging 64-bit Wrapping Rust
- **Class:** `SOUND-FP` / `SELF-ASSERTED` / `TRANSLATION-UNSOUND`
- **Severity:** **CRITICAL**
- **Location:**
  - `compiler/crates/proofoven-cli/src/rust_codegen.rs:1576-1607`
  - `compiler/crates/proofoven-cli/src/cook.rs:624-670, 1515-1524`
- **Code Snippet (`rust_codegen.rs:1576-1583`):**
  ```rust
  BinOp::Add => format!("(({l}).wrapping_add({r}))"),
  BinOp::Sub => format!("(({l}).wrapping_sub({r}))"),
  BinOp::Mul => format!("(({l}).wrapping_mul({r}))"),
  BinOp::Div => format!("(({l}) / ({r}))"),
  BinOp::Mod => format!("(({l}).rem_euclid({r}))"),
  ```
- **Observed vs. Expected:**
  - ProofOven's runtime semantics (`eval.rs` and `vm.rs`) specify arbitrary-precision integers (no 64-bit wrap), floored division paired with floored modulo (`a == (a / b) * b + (a % b)`), error on negative shift counts, and 128-bit rotation on `Int`.
  - `cook --to rust` instead emits 64-bit `i64` with `wrapping_add`/`wrapping_sub`/`wrapping_mul`, truncated-toward-zero `/`, Euclidean `rem_euclid` (violating `a == (a / b) * b + (a % b)`: `(-7)/2 = -3`, `(-7)%2 = 1`, `-3*2 + 1 = -5 != -7`, and `7 % (-2) = 1 != -1`), constant-folds `1 << 63` to negative `-9223372036854775808i64`, silently returns `0` on negative shifts in `__po_shl`/`__po_shr`, rotates over 64 bits in `__po_rotl`/`__po_rotr`, and emits duplicate `fn main()` if the user defines `fn main()`.
  - Worse, `cook --to rust --certify` outputs `[✓ CERTIFIED]` and `Tier 0 Lean 4 translation cert: VERIFIED (forbid_unsafe=true)` without invoking Lean 4 and emits a `.cert.lean` whose theorems prove ONLY `rfl`/`decide` on self-asserted struct fields (`forbidUnsafeCode = true`, digest string length `= 64`, fake `.eggEquiv "OvenTypedIR" "SafeRustStageB"` label) — proving zero semantic equivalence between `.oven` and `.rs`.
- **Minimal Repro & Command:**
  ```oven
  // repro_aot.oven
  fn run() -> Int:
    let d1 = (-7) / 2
    let m1 = (-7) % 2
    let d2 = 7 / (-2)
    let m2 = 7 % (-2)
    let big = 4611686018427387904 + 4611686018427387904
    let sh = 1 << 63
    let r = 1 <<< 1
    print("d1=", d1, "m1=", m1, "d2=", d2, "m2=", m2, "big=", big, "sh=", sh, "r=", r)
    return 0

  print("roast:", run())
  ```
  - Command 1: `compiler/target/release/oven --format plain roast repro_aot.oven`
    ```text
    d1= -4 m1= 1 d2= -4 m2= -1 big= 9223372036854775808 sh= 9223372036854775808 r= 2
    roast: 0
    ```
  - Command 2: `compiler/target/release/oven --format plain cook --to rust --certify --out out_dir repro_aot.oven`
    ```text
    == ProofOven Cook (Certified Rust) [✓ CERTIFIED] ==
    Source   repro_aot.oven
    Digests  oven:69c69cb996ef8ece  rust:0f83de8b3013f348
      → out_dir/repro_aot.rs
      → out_dir/repro_aot.cert.lean
    Tier 0   Lean 4 translation cert: VERIFIED (forbid_unsafe=true)
    ```
    Emitted `repro_aot.rs` (verbatim excerpt):
    ```rust
    let mut d1: i64 = ((-7i64) / (2i64));                                            // -3 != -4
    let mut m1: i64 = ((-7i64).rem_euclid(2i64));                                    // 1  (d1*2+m1 = -5 != -7)
    let mut d2: i64 = ((7i64) / (-2i64));                                            // -3 != -4
    let mut m2: i64 = ((7i64).rem_euclid(-2i64));                                    // 1  != -1
    let mut big: i64 = ((4611686018427387904i64).wrapping_add(4611686018427387904i64)); // -9223372036854775808 != +9223372036854775808
    let mut sh: i64 = -9223372036854775808i64;                                       // -9223372036854775808 != +9223372036854775808
    ```
- **Control:** Small non-negative in-range values (e.g., `7 / 2 = 3`, `7 % 2 = 1`, `2 + 3 = 5`) agree between `roast` and emitted Rust.
- **Family Search:** Also affects `cook --to bin` (which compiles the identical `rust_codegen.rs` output) and `cook.rs:624-670` (fake `ProofCertificateV1` embedding).
- **Proposed Fix:** (1) Remove the tautological `VERIFIED`/`[✓ CERTIFIED]` label unless an actual translation-validation proof (e.g. Aeneas/Lean refinement) is mechanically checked; report `UNVERIFIED-EMITTED` otherwise. (2) Either restrict AOT codegen to explicitly fixed-width types (`u64`/`i64`/`Bits(n)`) with checked overflow/floored div-mod helpers matching `eval.rs`, or lower `Int` to arbitrary-precision `BigInt`. (3) Mangle user `fn main` when generating the Rust entry point.

---

### `DEEP-EVAL-02` — `ZKP` / `SigmaBullets` Accepts Arbitrary False Statements and Wrong Witnesses
- **Class:** `SOUND-FP`
- **Severity:** **CRITICAL**
- **Location:**
  - `compiler/crates/proofoven-eval/stdlib/zk_and_helpers.oven:72-154`
  - `compiler/crates/proofoven-eval/src/stdlib/crypto.rs:4547-4605, 4674-4780` (identical bug in Rust reference)
- **Code Snippet (`zk_and_helpers.oven:77-92`):**
  ```oven
  w = sigma_hash_to_scalar(Utf8("ProofOven::SigmaBullets::Schnorr::wit"), [tag_bytes, stmt_bytes, wit_bytes])
  if w == 0:
    w = 1
  y_pt = w * g
  ...
  return { "__type": "ZKProof", ..., "public_key": y_bytes, "commit": r_bytes, "challenge": c_le, "response": z_le, "stmt_hash": stmt_hash }
  ```
- **Observed vs. Expected:**
  - A zero-knowledge proof of knowledge (Schnorr / Sigma protocol) for statement $Y = w \cdot G$ MUST verify the relation between the *claimed statement* $Y$ and the proof transcript ($z \cdot G = R + c \cdot Y$); a prover without $w = \mathrm{dlog}_G(Y)$ must be unable to produce a valid proof (soundness).
  - Instead, `ZKP.prove` / `SigmaBullets.prove` hashes `(tag, stmt, wit)` into an arbitrary fresh scalar `w`, computes a fresh unrelated public key `y_pt = w * G`, embeds `y_pt` inside the proof map, and `verify` checks only `SHA256(stmt) == proof.stmt_hash` and `z * G == R + c * proof.public_key`. Consequently, **any** false statement paired with **any** garbage witness produces an accepted proof.
- **Minimal Repro & Command:**
  ```oven
  let g = Ristretto255.generator();
  let stmt = 7 * g;
  let fake_pf = ZKP.prove(stmt, 999999);
  print("ZKP.verify(7*G, prove(7*G, 999999))=" + str(ZKP.verify(stmt, fake_pf)));
  let false_pf = SigmaBullets.prove("dlog", "0 == 1", "");
  print("SigmaBullets.verify('dlog', '0 == 1', prove('dlog', '0 == 1', ''))=" + str(SigmaBullets.verify("dlog", "0 == 1", false_pf)));
  ```
  Command: `compiler/target/release/oven --format plain --seed 42 roast repro_zkp.oven`
  ```text
  ZKP.verify(7*G, prove(7*G, 999999))=true
  SigmaBullets.verify('dlog', '0 == 1', prove('dlog', '0 == 1', ''))=true
  ```
- **Control:** Changing the statement *after* proof generation (`ZKP.verify(2 * g, fake_pf)`) returns `false` only because `stmt_hash` mismatches.
- **Family Search:** Present in both Layer-1 `zk_and_helpers.oven:72-154` and Rust reference `crypto.rs:4547-4780` (`build_zkp_proof`/`verify_zkp_proof`).
- **Proposed Fix:** Bind `ZKP.prove`/`verify` to an explicit algebraic relation (e.g., for DLOG statements `stmt: ECPoint`, verify `wit * G == stmt` in `prove` and check `z * G == R + c * stmt` in `verify` without trusting a prover-supplied `public_key`); reject unstructured string statements with `E_ZKP_UNSUPPORTED_RELATION`.

---

### `DEEP-EVAL-03` — Wesolowski `VDF.verify` Accepts Trivial $O(1)$ Forgery `(y = 0, pi = 0)` for Any `(g, T, N)`
- **Class:** `SOUND-FP`
- **Severity:** **CRITICAL**
- **Location:**
  - `compiler/crates/proofoven-eval/stdlib/frontier_modes.oven:62-74`
  - `compiler/crates/proofoven-eval/src/stdlib/frontier.rs:2119-2135` (identical bug in Rust reference)
- **Code Snippet (`frontier_modes.oven:62-74`):**
  ```oven
  fn verify(g_in: Int, y_in: Int, pi_in: Int, t: Int, n: Int) -> Bool:
    if n < 3:
      __l0_fail("VDF.verify requires modulus N >= 3")
    if y_in < 0 or y_in >= n or pi_in < 0 or pi_in >= n:
      return false
    g = g_in % n
    l_prime = vdf_challenge_prime(g, y_in, t)
    r = mod_pow(2, t, l_prime)
    pi_l = mod_pow(pi_in, l_prime, n)
    g_r = mod_pow(g, r, n)
    lhs = (pi_l * g_r) % n
    return lhs == y_in
  ```
- **Observed vs. Expected:**
  - By Wesolowski (EUROCRYPT 2019), VDF soundness and uniqueness require working in a group of unknown order (e.g., $\mathbb{Z}_N^* / \{\pm 1\}$) where $y, \pi$ are valid group elements ($\gcd(y, N) = \gcd(\pi, N) = 1$, $y \not\equiv 0$, $\pi \not\equiv 0$).
  - Because `VDF.verify` accepts `y_in == 0` and `pi_in == 0`, `(0^l_prime * g^r) % N == 0 == y_in` evaluates to **`true`** for **every** generator `g`, **every** delay `T`, and **every** modulus `N >= 3` — allowing instant forgery of a distinct output `y = 0 != g^(2^T) mod N` in $O(1)$ time.
- **Minimal Repro & Command:**
  ```oven
  let real = std.adv.VDF.eval(3, 10, 77);
  print("real_y=" + str(real[0]) + ", real_ver=" + str(std.adv.VDF.verify(3, real[0], real[1], 10, 77)));
  print("forged_0_0_ver=" + str(std.adv.VDF.verify(3, 0, 0, 10, 77)));
  print("forged_0_0_t1e9_ver=" + str(std.adv.VDF.verify(3, 0, 0, 1000000000, 77)));
  ```
  Command: `compiler/target/release/oven --format plain roast repro_vdf.oven`
  ```text
  real_y=4, real_ver=true
  forged_0_0_ver=true
  forged_0_0_t1e9_ver=true
  ```
  Ground truth: $3^{2^{10}} \bmod 77 = 4 \ne 0$, yet `(y = 0, pi = 0)` verifies as `true` for both $T=10$ and $T=10^9$.
- **Control:** Tampering `real_y` to `real_y + 1 = 5` (`std.adv.VDF.verify(3, 5, real[1], 10, 77)`) returns `false`.
- **Family Search:** Both `stdlib/frontier_modes.oven:62-74` and `src/stdlib/frontier.rs:2119-2135` have the exact same check `if y_in < 0 || y_in >= n || pi_in < 0 || pi_in >= n`.
- **Proposed Fix:** Require `gcd(g, n) == 1`, `gcd(y_in, n) == 1`, `gcd(pi_in, n) == 1`, and `y_in > 0 && pi_in > 0` (and reject small-order elements `g ∈ {0, 1, n - 1}`) in both `VDF.eval` and `VDF.verify`.

---

### `DEEP-EVAL-04` — `Pr[e1] == Pr[e2]` Bypasses `EV-01` Confidence Intervals and `sufficient = false`
- **Class:** `SOUND-FP`
- **Severity:** **CRITICAL**
- **Location:** `compiler/crates/proofoven-eval/src/eval.rs:9631-9641`
- **Code Snippet (`eval.rs:9632-9639`):**
  ```rust
  if let Some(li) = dist::statistical_interval(lv) {
      if let Some(ri) = dist::statistical_interval(rv) {
          return Ok(Value::Bool(match op {
              BinOp::Eq => (li.estimate - ri.estimate).abs() <= 1e-12,
              BinOp::Ne => (li.estimate - ri.estimate).abs() > 1e-12,
              _ => return compare_stat_to_number(op, &li, ri.estimate).map(Value::Bool),
          }));
      }
  ```
- **Observed vs. Expected:**
  - Spec 16 `EV-01` added Wilson confidence intervals and `ControlFlow::Inconclusive` when comparing `Pr[...]` against a constant bound so under-sampled rare events cannot pass vacuously.
  - However, when comparing **two** statistical estimates (`Pr[e1] == Pr[e2]` or `Pr[e1] != Pr[e2]`), `eval_bin_cmp` completely ignores both intervals (`lower`, `upper`) AND `sufficient == false`, comparing only the raw 1,000-trial point estimates (`0.0 == 0.0`). Even for `<`/`<=`/`>`/`>=`, `ri`'s uncertainty interval is discarded (only `ri.estimate` is used). Thus `assert(Pr[f(1e-6)] == Pr[1 == 2])` and `assert(Pr[f(1e-6)] == Pr[f(1e-5)])` pass `oven test` as `✓ PASS` (`Inconclusive: 0`).
  - Furthermore, `Pr[bernoulli(p)]` exactness (`eval.rs:4043`) is name-matched to literal `Expr::Ident("bernoulli")`; aliasing `let f = bernoulli; Pr[f(1e-6)]` silently drops back to 1,000-trial Monte Carlo (`0/1000` hits).
- **Minimal Repro & Command:**
  ```oven
  test "pr_eq_rare_vs_false" {
      let f = bernoulli;
      assert(Pr[f(0.000001)] == Pr[1 == 2]);
  }
  test "pr_eq_two_rare" {
      let f = bernoulli;
      assert(Pr[f(0.000001)] == Pr[f(0.00001)]);
  }
  ```
  Command: `compiler/target/release/oven --format plain --seed 42 test repro_pr_eq.oven`
  ```text
  == ProofOven Test [✓ 2 PASSED] ==
  Files  1  ·  Passed: 2  ·  Failed: 0  ·  Inconclusive: 0
  ```
- **Control:** Comparing `Pr[f(0.000001)] <= 2^-128` against a numeric literal correctly reports `⚠ INCONCLUSIVE`.
- **Family Search:** Affects both `Pr[e1] op Pr[e2]` and `tvd(a, b) op tvd(c, d)` (both produce `StatisticalEstimate` maps handled at `eval.rs:9632-9639`).
- **Proposed Fix:** When comparing two `StatisticalEstimate` values, propagate `ControlFlow::Inconclusive` whenever either operand has `!exact` and their confidence intervals overlap (or either has `!sufficient`), instead of comparing raw point estimates.

---

### `DEEP-EVAL-05` — Cross-Curve `is_on_curve` Spoofing, Non-Canonical P-256 Coordinates, and Unvalidated Off-Curve/Torsion Operations
- **Class:** `SOUND-FP` / `FAIL-OPEN`
- **Severity:** **CRITICAL**
- **Location:**
  - `compiler/crates/proofoven-eval/src/stdlib/crypto.rs:6971, 7043, 7062` (missing curve-name checks)
  - `compiler/crates/proofoven-eval/src/stdlib/crypto.rs:2715-2726, 2652-2656` (non-canonical `x >= p` accepted by `P256.is_on_curve` but fails `ec_points_equal`)
  - `compiler/crates/proofoven-eval/src/stdlib/crypto.rs:2813-2960` (`ec_add`/`ec_scalar_mul` skip curve/subgroup validation and `.unwrap()` map fields)
- **Code Snippet (`crypto.rs:6971-6988`):**
  ```rust
  "P256.is_on_curve" => ec_is_on_curve(match pos_args.first() {
      Some(v) => v,
      None => return Some(Err("P256.is_on_curve expects a point".to_string())),
  })
  .map(Value::Bool),
  "P384.is_on_curve" => (|| {
      let v = pos_args.first().ok_or("P384.is_on_curve expects a point")?;
      if ec_curve_name(v) != Some("P384") { return Ok(Value::Bool(false)); }
      Ok(Value::Bool(ec_is_on_curve(v)?))
  })(),
  ```
- **Observed vs. Expected:**
  1. Only `P384.is_on_curve` verifies `ec_curve_name(v) == Some("P384")`. Calling `P256.is_on_curve(P384.generator())`, `P256.is_on_curve(Ristretto255.generator())`, `P256.is_on_curve(BLS12_381.g1())`, `Ristretto255.is_on_curve(P256.generator())`, and `BLS12_381.is_on_curve(P256.generator())` ALL return **`true`**.
  2. `P256.is_on_curve` uses `Fp256::from_value` which silently reduces `x, y mod p` without checking $0 \le x, y < p$ (unlike `P384`), so a forged non-canonical point `(G.x + p, G.y)` passes `P256.is_on_curve == true` yet fails equality `bad_p256 == P256.generator()` (`false`, because `ec_points_equal` compares unreduced BigInts).
  3. `ec_add` and `ec_scalar_mul` never validate on-curve or prime-order subgroup membership on P-256, P-384, or Ristretto255: scalar multiplication `2 * off_curve_p256` and `2 * tors2` (Ed25519 order-2 torsion point `(0, p - 1)`) execute silently instead of rejecting invalid points (enabling invalid-curve and small-subgroup attacks in protocols using `*` / `+`).
- **Minimal Repro & Command:**
  ```oven
  let gp256 = P256.generator();
  let gp384 = P384.generator();
  let grist = Ristretto255.generator();
  let gbls1 = BLS12_381.g1();
  print("P256.is_on_curve(P384.G)=" + str(P256.is_on_curve(gp384)));
  print("P256.is_on_curve(Rist.G)=" + str(P256.is_on_curve(grist)));
  print("Rist.is_on_curve(P256.G)=" + str(Ristretto255.is_on_curve(gp256)));
  print("BLS.is_on_curve(P256.G)=" + str(BLS12_381.is_on_curve(gp256)));
  let p256_p = 115792089210356248762697446949407573530086143415290314195533631308867097853951;
  let bad_p256 = { "__type": "ECPoint", "curve": "P256", "x": gp256.x + p256_p, "y": gp256.y, "inf": false };
  print("P256 non-canonical x+p is_on_curve=" + str(P256.is_on_curve(bad_p256)));
  print("P256 non-canonical x+p == G: " + str(bad_p256 == gp256));
  let off_p256 = { "__type": "ECPoint", "curve": "P256", "x": 1, "y": 1, "inf": false };
  let off2 = 2 * off_p256;
  print("P256 2*off_curve succeeded, on_curve=" + str(P256.is_on_curve(off2)));
  let p25519 = 2^255 - 19;
  let tors2 = { "__type": "ECPoint", "curve": "Ristretto255", "x": 0, "y": p25519 - 1, "inf": false };
  print("Rist tors2 is_on_curve=" + str(Ristretto255.is_on_curve(tors2)));
  print("Rist 2*tors2 == id: " + str((2 * tors2) == Ristretto255.identity()));
  ```
  Command: `compiler/target/release/oven --format plain roast repro_ec.oven`
  ```text
  P256.is_on_curve(P384.G)=true
  P256.is_on_curve(Rist.G)=true
  Rist.is_on_curve(P256.G)=true
  BLS.is_on_curve(P256.G)=true
  P256 non-canonical x+p is_on_curve=true
  P256 non-canonical x+p == G: false
  P256 2*off_curve succeeded, on_curve=false
  Rist tors2 is_on_curve=false
  Rist 2*tors2 == id: true
  ```
- **Control:** `P384.is_on_curve(P256.generator())` returns `false`.
- **Family Search:** Affects `P256.is_on_curve`, `Ristretto255.is_on_curve`, `BLS12_381.is_on_curve`, and `ec_add`/`ec_scalar_mul`/`ec_neg` (which also call `.unwrap()` on `m.get("x")`/`m.get("y")`, panicking on malformed `ECPoint` maps).
- **Proposed Fix:** Enforce `ec_curve_name(v) == Some(expected_curve)` in every `<Curve>.is_on_curve`; enforce canonical range `0 <= x, y < p` in `P256` and `Ristretto255` `ec_is_on_curve`; validate `ec_is_on_curve` (or represent EC points as an opaque validated `Value::ECPoint` variant rather than user-forgeable `Value::Map`) in `ec_add`/`ec_scalar_mul`/`ec_neg`.

---

### `DEEP-EVAL-06` — `FROST.verify` and `AdaptorSig.verify` Accept Identity Public Key `O` with Zero Signature `(O, 0)`
- **Class:** `SOUND-FP`
- **Severity:** **HIGH**
- **Location:**
  - `compiler/crates/proofoven-eval/stdlib/frontier_advanced.oven:243-259` (`FROST.verify`)
  - `compiler/crates/proofoven-eval/stdlib/frontier_modes.oven:256-270` (`AdaptorSig.verify`)
  - `compiler/crates/proofoven-eval/src/stdlib/frontier.rs:2555-2571, 2673-2689` (Rust reference)
- **Code Snippet (`frontier_advanced.oven:243-259`):**
  ```oven
  fn verify(group_pk, msg_val, sig) -> Bool:
    if not __l0_ec_is_point(group_pk):
      return false
    if not Ristretto255.is_on_curve(group_pk):
      return false
    ...
    lhs = z * g
    rhs = r_pt + c * group_pk
    return lhs == rhs
  ```
- **Observed vs. Expected:**
  - RFC 9591 (FROST) and Schnorr signature standards reject the identity element `O` as a public key (compare `BLS12_381.verify` at `crypto.rs:7165`, which explicitly checks `if pk.is_zero() { return Ok(Value::Bool(false)); }`).
  - Both `FROST.verify` and `AdaptorSig.verify` accept `pk = Ristretto255.identity()` and `sig = (Ristretto255.identity(), 0)` on **every** message because $0 \cdot G = O = O + c \cdot O$.
- **Minimal Repro & Command:**
  ```oven
  let O = Ristretto255.identity();
  let msg = Hex("68656c6c6f");
  print("FROST.verify(O, msg, (O, 0))=" + str(std.adv.FROST.verify(O, msg, (O, 0))));
  print("AdaptorSig.verify(O, msg, (O, 0))=" + str(std.adv.AdaptorSig.verify(O, msg, (O, 0))));
  ```
  Command: `compiler/target/release/oven --format plain roast repro_frost_id.oven`
  ```text
  FROST.verify(O, msg, (O, 0))=true
  AdaptorSig.verify(O, msg, (O, 0))=true
  ```
- **Control:** `BLS12_381.verify(BLS12_381.identity_g2(), Hex("68656c6c6f"), BLS12_381.identity_g1())` returns `false`.
- **Family Search:** Present in `frontier_advanced.oven` (`FROST.verify`), `frontier_modes.oven` (`AdaptorSig.verify`, `AdaptorSig.pre_verify`), and `frontier.rs` (`frost_verify`, `adaptor_verify`, `adaptor_pre_verify`).
- **Proposed Fix:** Reject `pk == Ristretto255.identity()` (and verify `ec_curve_name == Some("Ristretto255")`) in `FROST.verify`, `AdaptorSig.verify`, and `AdaptorSig.pre_verify`.

---

### `DEEP-EVAL-07` — `Shamir.split` Allows `n >= p` (Leaking Plaintext Secret in Share `x = p`) and Composite `p`, with Biased Coefficients
- **Class:** `SOUND-FP` / `SOUND-FN`
- **Severity:** **HIGH**
- **Location:**
  - `compiler/crates/proofoven-eval/stdlib/shamir.oven:8-24`
  - `compiler/crates/proofoven-eval/src/stdlib/crypto.rs:7182-7210` (Rust reference)
- **Code Snippet (`shamir.oven:9-23`):**
  ```oven
  fn split(secret: Int, t: Int, n: Int, p: Int) -> List:
      if t < 1 or t > n:
        __l0_fail("Shamir.split requires 1 <= t <= n")
      s_norm = secret % p
      coeffs = [s_norm]
      j = 1
      while j < t @ expected_iters(t):
        rbuf = __l0_rand_bytes(32)
        c = from_bytes_be(rbuf) % p
        coeffs = push(coeffs, c)
        j = j + 1
  ```
- **Observed vs. Expected:**
  - Shamir's $(t, n)$ threshold secret sharing requires a finite field $\mathbb{F}_p$ (prime $p$) with $p > n$ so that evaluation points $1, \dots, n \in \mathbb{F}_p \setminus \{0\}$ are distinct and nonzero, and polynomial coefficients $a_1, \dots, a_{t-1}$ are uniformly distributed over $\mathbb{F}_p$.
  - `Shamir.split` checks neither `is_prime(p)` nor `p > n`. When `n >= p` (e.g., `p = 5, n = 5, t = 3, secret = 4`), share #5 is evaluated at $x = 5 \equiv 0 \pmod 5$, directly leaking $f(0) = \text{secret} = 4$ in plaintext in a single share! Composite `p = 6` is also silently accepted (causing subsequent `Shamir.reconstruct` to fail whenever $\gcd(x_i - x_j, p) > 1$). Furthermore, `from_bytes_be(rand_bytes(32)) % p` introduces modulo bias and cannot sample coefficients $\ge 2^{256}$ when $p > 2^{256}$.
- **Minimal Repro & Command:**
  ```oven
  let sh = Shamir.split(4, 3, 5, 5);
  print("shamir_p5_n5_shares=" + str(sh));
  print("share_5_is_secret=" + str(sh[4][1] == 4));
  let sh_comp = Shamir.split(5, 2, 4, 6);
  print("shamir_p6_shares=" + str(sh_comp));
  ```
  Command: `compiler/target/release/oven --format plain --seed 12345 roast repro_shamir.oven`
  ```text
  shamir_p5_n5_shares=[(1, 1), (2, 0), (3, 1), (4, 4), (5, 4)]
  share_5_is_secret=true
  shamir_p6_shares=[(1, 4), (2, 3), (3, 2), (4, 1)]
  ```
- **Control:** `Shamir.split(4, 0, 3, 7)` and `Shamir.split(4, 4, 3, 7)` properly error with `Shamir.split requires 1 <= t <= n`.
- **Family Search:** Identical missing checks and 32-byte `mod_norm` bias exist in `stdlib/shamir.oven:8-24` and `src/stdlib/crypto.rs:7182-7210`.
- **Proposed Fix:** Require `is_prime(p)` and `p > n` in `Shamir.split` (and `is_prime(p)` in `Shamir.reconstruct`), and sample coefficients via rejection sampling (`sample_bigint_below(&p)`).

---

### `DEEP-EVAL-08` — `Rabin.invert`, `GoldwasserMicali.decrypt`, and `Paillier.decrypt` Silently Output Bogus Values on Invalid Inputs
- **Class:** `SOUND-FP` / `FAIL-OPEN`
- **Severity:** **HIGH**
- **Location:**
  - `compiler/crates/proofoven-eval/stdlib/rabin_gm_paillier.oven:64-71, 118-124, 165-170`
  - `compiler/crates/proofoven-eval/src/stdlib/crypto.rs:7598-7780` (Rust reference)
- **Code Snippet (`rabin_gm_paillier.oven:64-71, 118-124, 165-170`):**
  ```oven
  fn invert(p: Int, q: Int, y: Int) -> Int:
      if (p % 4) != 3 or (q % 4) != 3:
        __l0_fail("Rabin.invert requires Blum primes p == q == 3 (mod 4)")
      rp = mod_pow(y, (p + 1) / 4, p)
      rq = mod_pow(y, (q + 1) / 4, q)
      return crt([(rp, p), (rq, q)])
  ```
  ```oven
  fn decrypt(sk, ct) -> Int:
    p = sk; ep = (p - 1) / 2; legendre = mod_pow(ct, ep, p)
    if legendre == 1: return 0
    return 1
  ```
  ```oven
  fn decrypt(sk, ct: Int) -> Int:
    (n, lam, mu) = sk; n2 = n * n
    u = mod_pow(ct, lam, n2)
    l_val = (u - 1) / n
    return (l_val * mu) % n
  ```
- **Observed vs. Expected:**
  1. `Rabin.invert(7, 11, 3)`: $3$ is a quadratic non-residue mod $7$ ($3^3 \equiv -1 \pmod 7$), so $3$ has **no** square root mod $77$. Yet `Rabin.invert(7, 11, 3)` silently returns `16`, where $16^2 \equiv 25 \ne 3 \pmod{77}$!
  2. `GoldwasserMicali.decrypt`: only computes the Legendre symbol mod $p$ (ignoring $q$ and never checking $\gcd(\text{ct}, N) = 1$ or $\text{ct} \in J_N$). Passing invalid ciphertexts `ct = 0` or `ct = p` silently returns bit `1` (since $0^{(p-1)/2} = 0 \ne 1$).
  3. `Paillier.decrypt`: never checks $0 < \text{ct} < N^2$, $\gcd(\text{ct}, N) = 1$, or $(u - 1) \equiv 0 \pmod N$. Passing `ct = 0` or `ct = n` yields `u = 0`, `l_val = (-1) / n = -1` (floor division), and returns garbage plaintext `(-mu) % n = 1368786675`.
- **Minimal Repro & Command:**
  ```oven
  let r_inv = Rabin.invert(7, 11, 3);
  print("rabin_non_qr_inv:" + str(r_inv) + ", sq_mod_77=" + str((r_inv * r_inv) % 77));
  let gm = GoldwasserMicali.keygen(32);
  let gm_sk = gm[1];
  print("gm_dec_zero:" + str(GoldwasserMicali.decrypt(gm_sk, 0)));
  print("gm_dec_p:" + str(GoldwasserMicali.decrypt(gm_sk, gm_sk[0])));
  let pa = Paillier.keygen(32);
  print("paillier_dec_zero:" + str(Paillier.decrypt(pa[1], 0)));
  print("paillier_dec_n:" + str(Paillier.decrypt(pa[1], pa[0][0])));
  ```
  Command: `compiler/target/release/oven --format plain --seed 12345 roast repro_pk_edges.oven`
  ```text
  rabin_non_qr_inv:16, sq_mod_77=25
  gm_dec_zero:1
  gm_dec_p:1
  paillier_dec_zero:1368786675
  paillier_dec_n:1368786675
  ```
- **Control:** Valid ciphertexts/QRs round-trip properly (`Rabin.eval(77, 16) == 25`, `Rabin.invert(7, 11, 25)` returns a true square root of 25 mod 77).
- **Family Search:** Present in both `stdlib/rabin_gm_paillier.oven` and `src/stdlib/crypto.rs:7598-7780`.
- **Proposed Fix:** In `Rabin.invert`, verify `(rp * rp) % p == y % p` and `(rq * rq) % q == y % q` (and primality of `p, q`). In `GoldwasserMicali.decrypt`, check both Legendre symbols `(ct/p)` and `(ct/q)` and reject `gcd(ct, n) != 1` or mismatched Jacobi symbol. In `Paillier.decrypt`, require `0 < ct < n^2`, `gcd(ct, n) == 1`, and `(u - 1) % n == 0`.

---

### `DEEP-EVAL-09` — AST-Walker vs. Bytecode VM Divergence on `Byte` Bitwise Operations with Out-of-Range `Int`
- **Class:** `TRANSLATION-UNSOUND`
- **Severity:** **HIGH**
- **Location:**
  - `compiler/crates/proofoven-eval/src/vm.rs:3413-3414, 3437-3438, 3461-3462, 3573, 3587, 3601, 3752-3753, 3773`
  - vs. `compiler/crates/proofoven-eval/src/eval.rs:10602-10609, 10637-10644, 10672-10679`
- **Code Snippet (`vm.rs:3413-3414` vs. `eval.rs:10602-10605`):**
  ```rust
  // vm.rs (Op::BitXor, Op::BitAnd, Op::BitOr, Op::Bit*Imm, Op::StoreLocalXor*):
  (VmVal::Byte(a), VmVal::Int(b)) => Some(VmVal::Byte(*a ^ ((*b & 0xFF) as u8))),
  // eval.rs (eval_bin_xor, eval_bin_bitand, eval_bin_bitor):
  (Value::Byte(a), other) => {
      let b = other.as_u8().map_err(ControlFlow::Error)?;
      Ok(Value::Byte(a ^ b))
  }
  ```
- **Observed vs. Expected:**
  - The AST-walker and Bytecode VM MUST implement identical semantics for every program.
  - In `eval.rs`, `Byte(5) xor 256`, `Byte(5) & 256`, `Byte(5) | 256`, and `Byte(5) xor -1` call `other.as_u8()` which rejects any integer outside `0..=255` with `error: Byte value out of range`.
  - In `vm.rs`, all 8 fast-path byte bitwise opcodes silently mask `(*b & 0xFF) as u8` and succeed! Thus moving an expression between top-level / AST-walked code and a VM-compiled `fn` silently flips error vs. success (and silently truncates values in VM-compiled crypto code).
- **Minimal Repro & Command:**
  ```oven
  // repro_vm.oven (runs on VM with --vm-strict)
  fn run_it() {
      return Byte(5) xor 256;
  }
  print(run_it());
  ```
  ```oven
  // repro_ast.oven (dead `Pr[true]` forces AST-walker fallback)
  fn run_it() {
      if false { let _p = Pr[true]; }
      return Byte(5) xor 256;
  }
  print(run_it());
  ```
  - VM command: `compiler/target/release/oven --format plain --vm-strict roast repro_vm.oven` → `exit 0`, output: `0x05`
  - AST command: `compiler/target/release/oven --format plain roast repro_ast.oven` → `exit 1`, stderr: `error: Byte value out of range: 256 is not in 0..=255`
  - Reproduced identically across all 6 variants: `Byte(5) xor 256`, `Byte(5) xor x` (`x=256`), `Byte(5) & 256` (`0x00`), `Byte(5) | 256` (`0x05`), `Byte(5) xor -1` (`0xfa`), and fused `b = b xor 256` (`0x05`).
- **Control:** For in-range values (`Byte(5) xor 255`), both VM and AST-walker return `0xfa`.
- **Family Search:** All 8 `VmVal::Byte` fast paths in `vm.rs`: `Op::BitXor` (`:3413`), `Op::BitAnd` (`:3437`), `Op::BitOr` (`:3461`), `Op::BitAndImm` (`:3573`), `Op::BitXorImm` (`:3587`), `Op::BitOrImm` (`:3601`), `Op::StoreLocalXorLocal` (`:3752`), `Op::StoreLocalXorImm` (`:3773`).
- **Proposed Fix:** Guard every `VmVal::Byte`/`VmVal::Int` fast path in `vm.rs` with `if (0..=255).contains(&b)` (falling back to `eval_bin_*` on out-of-range ints so identical errors are raised).

---

### `DEEP-EVAL-10` — `exec_protocol` Shares a Single Flat Scope Across All Parties, Clobbering Same-Named Party Inputs
- **Class:** `SOUND-FN` / `FAIL-OPEN`
- **Severity:** **HIGH**
- **Location:** `compiler/crates/proofoven-eval/src/eval.rs:5494-5518, 5675-5708`
- **Code Snippet (`eval.rs:5495-5503`):**
  ```rust
  for (k, v) in &named_args {
      if let Some((party, var)) = k.split_once('.') {
          let pv = self.party_views.entry(party.to_string())
              .or_insert_with(|| PartyView::new(party));
          pv.inputs.insert(var.to_string(), v.to_display_string());
          self.define_local(var.to_string(), v.clone());
  ```
- **Observed vs. Expected:**
  - In a multi-party cryptographic protocol, each party `Alice`, `Bob`, ... MUST execute with its own isolated local state and private inputs.
  - `exec_protocol` dumps every `Party.var` input into the SAME flat scope frame via `self.define_local(var, v)`. When two parties have identically named inputs (e.g., `Alice.x = 111, Bob.x = 222` — standard in MPC/OT/PSI!), the later input silently overwrites the earlier one: `Alice` executes with `x == 222` and outputs `222`, even while the `Party Views` table displays `Alice | Inputs: x=111 | Outputs: 222`! Furthermore, `pv.state_snapshots` (`eval.rs:5694-5702`) snapshots the entire shared frame into every party's `PartyView`, leaking all parties' private locals into every other party's view.
- **Minimal Repro & Command:**
  ```oven
  protocol ClobberTest:
    round 1:
      Alice:
        output x
      Bob:
        output x

  let r = ClobberTest(Alice.x = 111, Bob.x = 222);
  print("Alice.output=" + str(r.Alice.output) + " (expected 111!)");
  print("Bob.output=" + str(r.Bob.output) + " (expected 222)");
  ```
  Command: `compiler/target/release/oven --format plain --seed 42 roast repro_clobber.oven`
  ```text
  Alice.output=222 (expected 111!)
  Bob.output=222 (expected 222)
  Party   Inputs   Outputs
  Alice   x=111    222
  Bob     x=222    222
  ```
- **Control:** Using distinct names (`Alice.x_a = 111, Bob.x_b = 222`) outputs `111` and `222`.
- **Family Search:** Also affects any two parties defining same-named local variables across rounds in `ProtoStmt::PartyBlock` (`eval.rs:5675-5708`).
- **Proposed Fix:** Maintain a `BTreeMap<String, BTreeMap<String, Value>>` of per-party isolated frames inside `exec_protocol`, swapping in only the active party's frame (plus protocol-level public parameters/state) when entering `ProtoStmt::PartyBlock` and delivering messages strictly via explicit `send`/`recv` channels.

---

### `DEEP-EVAL-11` — Residual `EV-02` Bypass: Debug-String Substring `"ThresholdExp"` Silently Injects Hardcoded `sk_s = 1, sk_l = 1, pk = 2 * G`
- **Class:** `HARDCODED` / `NAME-BASED`
- **Severity:** **HIGH**
- **Location:** `compiler/crates/proofoven-eval/src/eval.rs:5545-5572`
- **Code Snippet (`eval.rs:5545-5555`):**
  ```rust
  let uses_threshold_elgamal = format!("{:?}", def.body).contains("ThresholdExp");
  if uses_threshold_elgamal {
      if !local_has(&self.scopes, "sk_s") {
          self.define_local("sk_s".to_string(), Value::Int(1));
      }
      if !local_has(&self.scopes, "sk_l") {
          self.define_local("sk_l".to_string(), Value::Int(1));
      }
      if !local_has(&self.scopes, "pk") { ... }
  ```
- **Observed vs. Expected:**
  - Spec 16 `EV-02` (marked fixed) required removing hardcoded default secrets from `exec_protocol`.
  - Instead, the injection was gated on `format!("{:?}", def.body).contains("ThresholdExp")` (a raw Rust `Debug` substring match violating §2 principle 3). Any protocol whose body happens to contain `"ThresholdExp"` — even inside a string literal `tag = "ThresholdExp"` or an identifier name — silently defines `sk_s = 1`, `sk_l = 1`, and `pk = 2 * Ristretto255.generator()`.
- **Minimal Repro & Command:**
  ```oven
  protocol Innocent:
    round 1:
      Alice:
        tag = "ThresholdExp"
        output (sk_s, sk_l, pk == 2 * Ristretto255.generator())

  let r = Innocent();
  print("Alice.output=" + str(r.Alice.output));
  ```
  Command: `compiler/target/release/oven --format plain --seed 42 roast repro_ev02_bypass.oven`
  ```text
  Alice.output=(1, 1, true)
  ```
- **Control:** Changing `tag = "ThresholdExp"` to `tag = "Other"` fails with `undefined variable: sk_s`.
- **Family Search:** Checked `eval.rs` for other `format!("{:?}"...).contains(...)` checks; `eval.rs:5545` is the residual `EV-02` site.
- **Proposed Fix:** Delete `eval.rs:5542-5572` completely; pass explicit keys in legacy ThresholdExp scenarios/fixtures instead of injecting hardcoded secrets in the interpreter.

---

### `DEEP-EVAL-12` — `on input` / `on recv` / `on corrupt` / `on heal` Handlers Are Silent No-Ops in Protocols (and `on corrupt`/`on heal` in Functionalities)
- **Class:** `INCOMPLETE-SILENT`
- **Severity:** **HIGH**
- **Location:**
  - `compiler/crates/proofoven-eval/src/eval.rs:5727` (`exec_proto_stmts`)
  - `compiler/crates/proofoven-eval/src/eval.rs:6991` (`dispatch_functionality_input`)
- **Code Snippet (`eval.rs:5727` & `eval.rs:6991`):**
  ```rust
  // eval.rs:5727 (inside exec_proto_stmts):
  ProtoStmt::OnHandler { .. } => {}
  // eval.rs:6991 (inside dispatch_functionality_input):
  if trigger != "input" && trigger != "recv" {
      continue;
  }
  ```
- **Observed vs. Expected:**
  - Protocols that declare reactive event handlers (`on input`, `on recv`, `on corrupt`, `on heal`) parse and execute with exit code `0`, but `exec_proto_stmts` silently discards all `ProtoStmt::OnHandler` statements as no-ops! Likewise, functionality `on corrupt` / `on heal` handlers are never dispatched.
- **Minimal Repro & Command:**
  ```oven
  protocol HandlerIgnored:
    on corrupt(Alice):
      abort("corrupted")
    on input(Alice, m):
      output m + 100
    round 1:
      Alice:
        output 1

  let r = HandlerIgnored(Alice.m = 5);
  print("Alice.output=" + str(r.Alice.output));
  ```
  Command: `compiler/target/release/oven --format plain --seed 42 roast repro_handler.oven`
  ```text
  Alice.output=1
  ```
  Expected: either dispatch `on input(Alice, m)` (producing `105` before round 1) or fail closed with an explicit unsupported-construct error instead of silently ignoring declared handlers.
- **Control:** Calling a `functionality`'s `on input` handler via `.input(party, msg)` executes the handler body.
- **Family Search:** `ProtoStmt::OnHandler` is ignored in `eval.rs:5727`; `on corrupt`/`on heal` are skipped at `eval.rs:6991`.
- **Proposed Fix:** Either implement reactive handler dispatch for `protocol` and `corrupt`/`heal` events, or fail closed with `E_UNSUPPORTED_PROTOCOL_HANDLER` during evaluation when unimplemented `OnHandler` triggers are present.

---

### `DEEP-EVAL-13` — Composite-Modulus Matrix `det` and `inv` Falsely Reject Invertible Matrices Over $\mathbb{Z}/m\mathbb{Z}$
- **Class:** `SOUND-FN`
- **Severity:** **HIGH**
- **Location:**
  - `compiler/crates/proofoven-eval/src/stdlib/math.rs:1164-1180, 2125-2130, 2261-2285` (`rref_mod`, `det(M, p)`, `inv(M, p)`)
  - `compiler/crates/proofoven-eval/src/eval.rs:10313-10326` (`eval_matrix_inv`)
- **Code Snippet (`math.rs:1164-1179` & `eval.rs:10315-10326`):**
  ```rust
  // math.rs:1164 (rref_mod): picks FIRST non-zero entry, even if non-unit mod p!
  for r in pivot_row..rows {
      if !m[r][col].is_zero() { found = Some(r); break; }
  }
  ...
  let pv_inv = mod_inv_big(&pv, p)?;
  ```
  ```rust
  // eval.rs:10315 (eval_matrix_inv): fails whenever no single entry in column is a unit!
  for r in col..n {
      if let Ok(inv_p) = math::mod_inv_big(&aug[r][col], &modulus) { chosen = Some((r, inv_p)); break; }
  }
  let Some((pivot_row, inv_p)) = chosen else {
      return Err(ControlFlow::Error(format!("matrix is singular modulo {modulus}")));
  };
  ```
- **Observed vs. Expected:**
  - Over a composite ring $\mathbb{Z}/m\mathbb{Z}$ (such as $\mathbb{Z}_6$ or Hill cipher's $\mathbb{Z}_{26}$), a square matrix $M$ is invertible iff $\gcd(\det(M), m) = 1$.
  - For $M_1 = \begin{pmatrix}2 & 1\\ 1 & 1\end{pmatrix}$ over $\mathbb{Z}_6$: $\det(M_1) = 1 \pmod 6$ and $M_1^{-1} = \begin{pmatrix}1 & 5\\ 5 & 2\end{pmatrix} \pmod 6$. Yet BOTH `det([[2, 1], [1, 1]], 6)` and `inv([[2, 1], [1, 1]], 6)` fail with `modular inverse does not exist for gcd=2` (inconsistent with `det(Matrix(Z(6), M1))` which uses exact Bareiss `det_exact_big` and returns `1 (mod 6)`!).
  - For $M_2 = \begin{pmatrix}2 & 3\\ 3 & 2\end{pmatrix}$ over $\mathbb{Z}_6$: $\det(M_2) = 4 - 9 = -5 \equiv 1 \pmod 6$ and $M_2^2 = \begin{pmatrix}13 & 12\\ 12 & 13\end{pmatrix} \equiv I \pmod 6$ ($M_2$ is **its own inverse**!). Yet `Matrix(Z(6), [[2, 3], [3, 2]])^-1` falsely reports `error: matrix is singular modulo 6` because neither $2$ nor $3$ is a unit mod $6$ (even though $\gcd(2, 3) = 1$, so $2 - 3 \equiv 5$ is a unit via row combination!).
- **Minimal Repro & Command:**
  ```oven
  // Case A:
  print(det([[2, 1], [1, 1]], 6));
  // Case B:
  let M2 = Matrix(Z(6), [[2, 3], [3, 2]]);
  print("det(M2)=" + str(det(M2)));
  print("M2*M2=" + str(M2 * M2));
  print("M2^-1=" + str(M2^-1));
  ```
  - Command A: `compiler/target/release/oven --format plain eval 'det([[2, 1], [1, 1]], 6)'`
    `error: modular inverse does not exist for gcd=2`
  - Command B: `compiler/target/release/oven --format plain roast repro_mat_z6.oven`
    `error: matrix is singular modulo 6`
- **Control:** `det(Matrix(Z(6), [[2, 1], [1, 1]]))` returns `1 (mod 6)` and `Matrix(Z(6), [[2, 1], [1, 1]])^-1` returns `[[1 (mod 6), 5 (mod 6)], [5 (mod 6), 2 (mod 6)]]`.
- **Family Search:** Affects `det(M, m)`, `inv(M, m)`, `rref(M, m)` (`math.rs`), and `Matrix(Z(m), M)^-1` (`eval.rs:10300-10355`).
- **Proposed Fix:** Use exact integer Bareiss `det_exact_big(m) mod p` for `det(M, p)`, and implement matrix inversion over $\mathbb{Z}/m\mathbb{Z}$ via Euclidean row operations (eliminating column pairs via `egcd` until a unit pivot is formed) or CRT over prime-power factors of $m$ (or adjugate $\cdot \det^{-1} \bmod m$).

---

### `DEEP-EVAL-14` — `Bits(n)` / `Bytes(1)` Type Erasure: `Bits(8)`/`Bytes(1)` Sample as `Int`, Width Mismatch Silently Zero-Extends/Truncates, Non-Byte `Bits` Concat Injects Padding Bits, and `__bit_slice` Inverts Bit Order
- **Class:** `TYPE-ERASURE`
- **Severity:** **HIGH**
- **Location:**
  - `compiler/crates/proofoven-eval/src/stdlib/dist.rs:58-70` (`BitsDomain` special-cases `bits == 8` to `Value::Int`)
  - `compiler/crates/proofoven-eval/src/stdlib/mod.rs:1885-1896` (`Bytes(1)` maps to `BitsDomain { width: 8 }`)
  - `compiler/crates/proofoven-eval/src/stdlib/text_bytes.rs:300-345` (`__bit_slice` MSB-0 on `Bytes`/`Byte` vs LSB-0 on `Int`)
  - `compiler/crates/proofoven-eval/src/eval.rs:10545-10555, 10617-10626, 10652-10661` (`xor`/`&`/`|` width coercion)
- **Code Snippet (`dist.rs:66-70`):**
  ```rust
  if bits == 8 && nbytes == 1 {
      Ok(Value::Int(buf[0] as i128))
  } else {
      Ok(Value::Bytes(buf))
  }
  ```
- **Observed vs. Expected:**
  1. `Bytes(1)` returns `Value::Int` while `Bytes(0)` and `Bytes(2)` return `Value::Bytes` — so `let b1 <-$ Bytes(1); Hex.encode(b1)` crashes with `error: expected Bytes, got Int`.
  2. `Bits(8)` samples as `Value::Int` while `Bits(7)` and `Bits(16)` sample as `Value::Bytes` — so `b8 <-$ Bits(8); b16 <-$ Bits(16); b8 xor b16` **silently succeeds** (zero-extending `b8` to 2 bytes!), violating bit-width safety.
  3. `__bit_slice` indexes bit `0` from MSB on `Byte`/`Bytes` (`Byte(0xf0)[0:4] == 15`, `Hex("f0")[0:4] == 15`) but from LSB on `Int` (`Int(0xf0)[0:4] == 0`), so bit-slicing `Bits(8)` extracts the **opposite half** compared to `Bits(7)`/`Bits(16)`/`Byte`!
  4. Non-byte-aligned `Bits(5) || Bits(12)` concatenates padded `Bytes` (`len = 1` and `len = 2`), yielding **3 bytes = 24 bits** with 7 injected zero bits instead of 17 bits.
  5. `Hex("ff") & Hex("00ff")` and `Hex("ff") | Hex("00ff")` silently zero-extend mismatched widths to `00ff`; `Hex("00") xor (-1)` returns `0x01` (silently taking `abs(-1)` via `bigint_to_be_bytes_fixed`); `Hex("00") xor 256` returns `0x00` (silently truncating high byte).
- **Minimal Repro & Command:**
  ```oven
  // Repro 1 (Bytes(1) type bug):
  let b1 <-$ Bytes(1);
  print(Hex.encode(b1));
  ```
  Command: `compiler/target/release/oven --format plain --seed 42 roast repro_bytes1.oven`
  ```text
  error: expected Bytes, got Int
  ```
  ```oven
  // Repro 2 (Bits(8) xor Bits(16), non-byte concat, bit_slice inversion, &/|/xor):
  let b8 <-$ Bits(8); let b16 <-$ Bits(16);
  print("b8=" + str(b8) + ", b16=" + str(b16) + ", b8 xor b16=" + str(b8 xor b16));
  let b5 <-$ Bits(5); let b12 <-$ Bits(12);
  print("b5||b12=" + Hex.encode(b5 || b12) + ", len=" + str(len(b5 || b12)));
  print("Byte(0xf0)[0:4]=" + str(Byte(0xf0)[0:4]) + ", Int(0xf0)[0:4]=" + str((0xf0)[0:4]));
  print("and=" + Hex.encode(Hex("ff") & Hex("00ff")) + ", xor_neg1=" + Hex.encode(Hex("00") xor (-1)) + ", xor_256=" + Hex.encode(Hex("00") xor 256));
  ```
  Command: `compiler/target/release/oven --format plain --seed 42 roast repro_bits.oven`
  ```text
  b8=120, b16=0x11bc, b8 xor b16=0x11c4
  b5||b12=1801bc, len=3
  Byte(0xf0)[0:4]=15, Int(0xf0)[0:4]=0
  and=00ff, xor_neg1=01, xor_256=00
  ```
- **Control:** `Hex("ff") xor Hex("00ff")` properly errors with `xor_bytes requires equal-length byte strings, got 1 and 2`.
- **Family Search:** Affects `BitsDomain` (`dist.rs:58`), `BytesType` (`stdlib/mod.rs:1885`), `eval_bin_bitand`/`eval_bin_bitor`/`eval_bin_xor` (`eval.rs:10545-10680`), `__bit_slice` (`text_bytes.rs:300`).
- **Proposed Fix:** Introduce a width-preserving `Value::Bits { width: usize, data: Vec<u8> }` runtime representation (distinct from `Int` and `Bytes`), reject width mismatches in `xor`/`&`/`|` and negative/overflowing ints in `Bytes xor Int`, fix `Bytes(1)` to return `Value::Bytes(vec![b])`, and unify `__bit_slice` bit numbering across all bit-bearing types.

---

### `DEEP-EVAL-15` — `discrete_gauss(sigma)` Samples a Rounded Continuous Normal Instead of Discrete Gaussian $D_{\mathbb{Z},\sigma}$ ($\ge 8.95\%$ TVD Error)
- **Class:** `HARDCODED` / `SOUND-FN`
- **Severity:** **HIGH**
- **Location:** `compiler/crates/proofoven-eval/src/stdlib/dist.rs:235-240`
- **Code Snippet (`dist.rs:235-240`):**
  ```rust
  fn sample_discrete_gauss(sigma: f64, session: &mut EvalSession) -> i128 {
      let u1: f64 = (session.rng.r#gen::<f64>()).max(1e-12);
      let u2: f64 = session.rng.r#gen::<f64>();
      let z = (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos();
      (z * sigma).round() as i128
  }
  ```
- **Observed vs. Expected:**
  - The discrete Gaussian distribution $D_{\mathbb{Z}, \sigma}$ assigns probability $\Pr[X = k] \propto \exp(-k^2 / (2\sigma^2))$ for $k \in \mathbb{Z}$.
  - Rounding a continuous Box-Muller sample gives $\Pr[X = k] = \Phi((k + 0.5)/\sigma) - \Phi((k - 0.5)/\sigma)$, which differs dramatically from $D_{\mathbb{Z}, \sigma}$ for small $\sigma$ used in lattice schemes (and further truncates the tail at $u_1 \ge 10^{-12}$, i.e., $|z| \le \sqrt{24 \ln 10} \approx 7.43$).
  - Ground truth at $\sigma = 0.3$:
    - True $D_{\mathbb{Z}, 0.3}(0) = 1 / \sum_{k \in \mathbb{Z}} e^{-k^2 / 0.18} = \mathbf{0.9923}$.
    - Rounded continuous normal $\mathrm{erf}(0.5 / (0.3\sqrt{2})) = \mathbf{0.9044}$.
    - TVD lower bound: $|0.9923 - 0.9044| = \mathbf{0.0879}$ (and at $\sigma = 0.5$: $0.7869$ vs. $0.6827$, TVD $\ge \mathbf{0.1042}$).
- **Minimal Repro & Command:**
  ```oven
  let zeros = 0;
  let n = 20000;
  for i in 0..n {
      if discrete_gauss(0.3) == 0 { zeros = zeros + 1; }
  }
  print("zeros=" + str(zeros) + "/" + str(n));
  ```
  Command: `compiler/target/release/oven --format plain --seed 12345 roast repro_dg.oven`
  ```text
  zeros=18057/20000
  ```
  Empirical $P(0) = 0.9029$ (95% CI $[0.8987, 0.9069]$), matching rounded continuous normal ($0.9044$) and diverging from true $D_{\mathbb{Z}, 0.3}(0) = 0.9923$ by $8.95$ percentage points ($> 100\sigma$ separation).
- **Control:** `cbd(2)` samples exact centered binomial $\sum_{i=1}^2 (a_i - b_i)$ via independent fair coin flips.
- **Family Search:** `dist.rs:235-240` (`sample_discrete_gauss`); note `proofoven-lattice` has its own discrete Gaussian sampler which is not wired into `stdlib/dist.rs`.
- **Proposed Fix:** Replace `sample_discrete_gauss` with exact rejection sampling / Karney's algorithm / CDT-backed discrete Gaussian sampling over $\mathbb{Z}$ with documented parameter convention ($\sigma$ vs. $s = \sqrt{2\pi}\sigma$).

---

### `DEEP-EVAL-16` — Unchecked Negative/Overflowing Bounds in `Bits(n)`, `Set(T, k)`, and `uniform(0..=i128::MAX)` Crash or Wrap
- **Class:** `ROBUSTNESS`
- **Severity:** **MED**
- **Location:**
  - `compiler/crates/proofoven-eval/src/stdlib/mod.rs:1875-1884, 1898-1906` (`BitsType`, `SetType`)
  - `compiler/crates/proofoven-eval/src/stdlib/dist.rs:24, 59, 95` (`Range`, `BitsDomain`, `SetDomain`)
- **Code Snippet (`dist.rs:24, 59`):**
  ```rust
  let hi = if inc { end + 1 } else { end }; // wraps i128::MAX + 1 -> i128::MIN!
  let bits = m.get("width").and_then(|v| v.as_i128().ok()).unwrap_or(64) as usize; // -8 -> usize::MAX-7!
  let nbytes = (bits + 7) / 8;
  let mut buf = vec![0u8; nbytes]; // OOM SIGABRT!
  ```
- **Observed vs. Expected:**
  - `Bits(-8)` aborts the entire process with `SIGABRT` (`memory allocation of 2305843009213693951 bytes failed`, exit `-6`).
  - `Set(Bool, -1)` panics with `capacity overflow` (`exit 101`).
  - `uniform(0..=(2^127 - 1))` wraps `end + 1` in release mode to `i128::MIN` (`-170141183460469231731687303715884105728`) and falsely errors `cannot sample from empty range 0..-170141183460469231731687303715884105728`.
- **Minimal Repro & Commands:**
  - `compiler/target/release/oven --format plain eval '<-$ Bits(-8)'` (or `let b <-$ Bits(-8);` via `roast`):
    `memory allocation of 2305843009213693951 bytes failed` (`exit -6` / `SIGABRT`)
  - `let s <-$ Set(Bool, -1);` via `roast`:
    `thread 'main' panicked at ... capacity overflow` (`exit 101`)
  - `let mx = 2^127 - 1; let x <-$ uniform(0..=mx);` via `roast`:
    `error: cannot sample from empty range 0..-170141183460469231731687303715884105728`
- **Control:** `Bytes(-1)` properly rejects with `Bytes(n) length out of range: -1`.
- **Family Search:** Also `ArrayDomain` (`dist.rs:73`) casts `len as usize` without checking `< 0`; `pad_10star` (`text_bytes.rs:502`) has no upper bound on `blk`.
- **Proposed Fix:** Enforce `0 <= bits <= 8 * 1_048_576` in `BitsType`, `0 <= k <= 1_000_000` in `SetType`, and compute inclusive range span via `BigInt` or `end.abs_diff(start)` in `u128` without `end + 1` overflow.

---

### `DEEP-EVAL-17` — `1 clmul -1` Hangs in an Unbounded Infinite Loop (Bypassing `--max-steps`)
- **Class:** `ROBUSTNESS`
- **Severity:** **MED**
- **Location:** `compiler/crates/proofoven-eval/src/eval.rs:10486-10496`
- **Code Snippet (`eval.rs:10489-10495`):**
  ```rust
  while !y.is_zero() {
      if (&y & BigInt::from(1)) == BigInt::from(1) {
          res ^= &x;
      }
      x <<= 1;
      y >>= 1;
  }
  ```
- **Observed vs. Expected:**
  - Carryless polynomial multiplication `clmul` operates on non-negative bit-vectors / $\mathbb{F}_2[x]$ polynomials.
  - Because `num_bigint::BigInt`'s right-shift on negative numbers is arithmetic (`-1 >> 1 == -1`), any negative RHS causes `while !y.is_zero()` to loop forever, allocating unbounded memory for `x <<= 1` and ignoring `--max-steps`.
- **Minimal Repro & Command:**
  Command: `timeout 2 compiler/target/release/oven --format plain eval '1 clmul -1'`
  Output: hangs until killed by timeout (`[TIMEOUT/2s]`).
- **Control:** `3 clmul 5` terminates immediately with `15`.
- **Family Search:** Checked `gf_mul_poly` (uses bounded `for _ in 0..deg`) and `gf_pow_poly` (negates negative exp first); `eval_bin_clmul` is the unique unbounded loop.
- **Proposed Fix:** Reject negative operands in `eval_bin_clmul` (`if x.is_negative() || y.is_negative() { return Err(...); }`).

---

### `DEEP-EVAL-18` — Integer Wrapping & Boundary Bugs: `abs(-(2^127)) < 0`, `1 << 127 < 0`, `1 << 128 == 0`, `0 ^ -1 == inf`
- **Class:** `SOUND-FN` / `ROBUSTNESS`
- **Severity:** **MED**
- **Location:**
  - `compiler/crates/proofoven-eval/src/stdlib/math.rs:1951` (`abs`)
  - `compiler/crates/proofoven-eval/src/eval.rs:10742-10751` (`eval_bin_shl`)
  - `compiler/crates/proofoven-eval/src/eval.rs:10467-10470` (`eval_bin_pow`)
- **Code Snippet:**
  ```rust
  // math.rs:1951
  Value::Int(n) => Ok(Value::Int(n.abs())), // wraps i128::MIN -> i128::MIN in release!
  // eval.rs:10742
  Value::Int(a) => {
      let s = bounded_shift_count(&cb, 128, "<<")?;
      if s >= 128 { Ok(Value::Int(0)) } else { Ok(Value::Int(((a as u128) << s) as i128)) }
  }
  // eval.rs:10467
  if exp.is_negative() {
      return Ok(Value::Float(base.to_f64().unwrap_or(0.0).powf(exp.to_f64().unwrap_or(0.0))));
  }
  ```
- **Observed vs. Expected:**
  1. `abs(-(2^127))` (`i128::MIN`) wraps in release mode and returns **negative** `-170141183460469231731687303715884105728` (violating `abs(x) >= 0`; meanwhile unary `-(-(2^127))` properly promotes to positive `BigInt`).
  2. `1 << 127` wraps into negative `-170141183460469231731687303715884105728` and `1 << 128` wraps to `0`, contradicting `2^127 = +170141183460469231731687303715884105728` and `(2^128) << 1 = 680564733841876926926749214863536422912` (where `Value::BigInt` shifts without truncation!).
  3. `0 ^ -1` silently returns floating-point `inf` instead of a division-by-zero error.
- **Minimal Repro & Command:**
  ```oven
  let m = -(2^127);
  print("abs(i128::MIN)=" + str(abs(m)));
  print("1<<127=" + str(1 << 127));
  print("2^127=" + str(2^127));
  print("1<<128=" + str(1 << 128));
  print("0^-1=" + str(0 ^ -1));
  ```
  Command: `compiler/target/release/oven --format plain roast repro_int.oven`
  ```text
  abs(i128::MIN)=-170141183460469231731687303715884105728
  1<<127=-170141183460469231731687303715884105728
  2^127=170141183460469231731687303715884105728
  1<<128=0
  0^-1=inf
  ```
- **Control:** `-( -(2^127) )` returns `+170141183460469231731687303715884105728`; `1 / 0` errors with `division by zero`.
- **Family Search:** `abs` (`math.rs:1951`), `eval_bin_shl` (`eval.rs:10742`), `eval_bin_pow` (`eval.rs:10467`), and `rotl`/`rotr` on `Int` (`math.rs:1805`, silently truncates `Int` to 64-bit `u64`).
- **Proposed Fix:** Use `n.checked_abs().map(Value::Int).unwrap_or_else(|| Value::BigInt(-BigInt::from(*n)))` in `abs`; promote `Value::Int << s` to `BigInt` on overflow (consistent with `+`, `-`, `*`, `BigInt <<`); reject `base == 0 && exp < 0` in `eval_bin_pow`.

---

### `DEEP-EVAL-19` — Cross-Ring / Cross-Field Ordering Succeeds, Non-Transitive Equality, and Degree-1 `GF` Poly Promotion
- **Class:** `TYPE-ERASURE` / `FAIL-OPEN`
- **Severity:** **MED**
- **Location:**
  - `compiler/crates/proofoven-eval/src/eval.rs:9278-9289` (`compare_values`)
  - `compiler/crates/proofoven-eval/src/stdlib/mod.rs:433-458` (`try_values_equal`)
  - `compiler/crates/proofoven-eval/src/stdlib/math.rs:706-718, 1588-1595` (`coerce_to_gf`, `GF`)
- **Code Snippet (`eval.rs:9278-9284`):**
  ```rust
  (Value::GfElem { val: x, .. }, Value::GfElem { val: y, .. }) => Ok(x.cmp(y)),
  ...
  (Value::ModInt { val: x, .. }, Value::ModInt { val: y, .. }) => Ok(x.cmp(y)),
  ```
- **Observed vs. Expected:**
  1. `Z(5)(2) + Z(7)(2)` rightly errors (`incompatible Z(n) moduli`), yet `Z(5)(2) < Z(7)(3)` silently returns `true` and `GF(2^8)(3) < GF(2^4, 0x13)(4)` silently returns `true` (ignoring moduli/degrees/polynomials AND imposing an order on unordered finite fields/rings!).
  2. `Z(5)(2) == 2` is `true` and `Z(7)(2) == 2` is `true`, while `Z(5)(2) == Z(7)(2)` silently returns `false` instead of raising a modulus-mismatch error.
  3. `GF(2^4, 0x03)` silently promotes degree-1 polynomial `0x03` (`x + 1`) to `0x13` (`x^4 + x + 1`) even though the error message on `math.rs:1584` explicitly states `top bit 0x10 must be present`.
  4. `GF(2^8)(GF(2^4, 0x13)(5))` silently strips source field metadata and treats the raw integer `5` as a `GF(2^8)` element via `coerce_to_gf`.
- **Minimal Repro & Command:**
  ```oven
  let a = Z(5)(2); let b = Z(7)(2);
  print("Z5==Z7:" + str(a == b) + ", Z5<Z7:" + str(a < Z(7)(3)) + ", a==2:" + str(a == 2) + ", b==2:" + str(b == 2));
  print("GF8<GF4:" + str(GF(2^8)(3) < GF(2^4, 0x13)(4)));
  print("GF4_0x03:" + str(GF(2^4, 0x03)));
  print("GF8(GF4(5)):" + str(GF(2^8)(GF(2^4, 0x13)(5))));
  ```
  Command: `compiler/target/release/oven --format plain roast repro_rings.oven`
  ```text
  Z5==Z7:false, Z5<Z7:true, a==2:true, b==2:true
  GF8<GF4:true
  GF4_0x03:{__type: "GFField", deg: 4, order: 16, poly: 19}
  GF8(GF4(5)):GF(2^8)(0x05)
  ```
- **Control:** `Z(5)(2) + Z(7)(2)` and `GF(2^8)(3) + GF(2^4, 0x13)(3)` both error on incompatible moduli/fields.
- **Family Search:** `compare_values` (`eval.rs:9278-9289`), `try_values_equal` (`stdlib/mod.rs:433-458`), `GF` (`math.rs:1588`), `coerce_to_gf` (`math.rs:706`).
- **Proposed Fix:** Error on mismatched moduli/fields in `try_values_equal` and `compare_values` (matching `coerce_mod_pair`/`coerce_gf_pair`); require explicit degree-`deg` top bit `p_big >= top` in `GF(2^deg, poly)`.

---

### `DEEP-EVAL-20` — `eval_sample` Silently Accepts Any Deterministic Function Call on the RHS of `<-$`
- **Class:** `FAIL-OPEN`
- **Severity:** **MED**
- **Location:** `compiler/crates/proofoven-eval/src/eval.rs:3011-3019`
- **Code Snippet (`eval.rs:3011-3013`):**
  ```rust
  let val = if matches!(&dist_expr.node, Expr::Call { .. }) && !is_sample_descriptor(&spec) {
      spec
  } else { ... }
  ```
- **Observed vs. Expected:**
  - `x <-$ expr` is probabilistic sampling from a distribution/domain (or randomized algorithm).
  - Because any `Expr::Call` returning a non-descriptor value is blindly accepted, `let x <-$ abs(-5)` silently binds `x = 5` and records `5` in `party_views.coins` as a fresh random coin! Conversely, storing a distribution call like `let d = bernoulli(0.5); x <-$ d` fails because `bernoulli`/`cbd`/`discrete_gauss`/`laplace` eagerly return sampled values instead of `Dist` descriptors (unlike `uniform`).
- **Minimal Repro & Command:**
  ```oven
  let x <-$ abs(-5);
  print("sampled_from_abs=" + str(x));
  ```
  Command: `compiler/target/release/oven --format plain --seed 42 roast repro_sample.oven`
  ```text
  sampled_from_abs=5
  ```
- **Control:** `let y = 5; let x <-$ y;` properly errors with `cannot sample from Int value '5'`.
- **Family Search:** `bernoulli`, `cbd`, `discrete_gauss`, `laplace` in `dist.rs:593-610` eagerly sample instead of returning `Dist` maps (unlike `uniform` at `dist.rs:581`), which motivated the overly permissive `Expr::Call` fallback.
- **Proposed Fix:** Make `bernoulli`/`cbd`/`discrete_gauss`/`laplace` return `Dist` descriptors (matching `dist.rs:124-160`, which ALREADY implements sampling from `Dist` maps for all four!) and restrict `<-$` to `is_sample_descriptor` or explicitly randomized functions.

---

### `DEEP-EVAL-21` — `ElGamal.encrypt` Allows Ephemeral Scalar `r = 0`, Has 6.67% Modulo Bias on Ristretto255, and Skips `pk` Curve Validation
- **Class:** `HARDCODED` / `SOUND-FN`
- **Severity:** **MED**
- **Location:**
  - `compiler/crates/proofoven-eval/stdlib/elgamal.oven:16-36`
  - `compiler/crates/proofoven-eval/src/stdlib/crypto.rs:7265-7290` (Rust reference)
- **Code Snippet (`elgamal.oven:31-38`):**
  ```oven
  rbuf = __l0_rand_bytes(32)
  r = from_bytes_be(rbuf) % order
  c1 = r * g
  gm = m * g
  pkr = r * pk
  c2 = gm + pkr
  ```
- **Observed vs. Expected:**
  1. `ElGamal.keygen` checks `if sk == 0: sk = 1`, but `ElGamal.encrypt` omits this check, allowing `r == 0` (which outputs `(O, m * G)`, leaking `m * G` unblinded).
  2. Reducing 32 random bytes (256 bits) modulo the Ristretto255 order $L = 2^{252} + 27742317777372353535851937790883648493$ gives $2^{256} = 15 \cdot L + r_{\text{rem}}$ with $r_{\text{rem}} / L \approx 0.9999999999999999$, so low scalars $[0, r_{\text{rem}})$ occur with probability $16 / 2^{256}$ while high scalars occur with $15 / 2^{256}$ — a **6.67% relative bias** (`16/15 = 1.0667`, unlike `frontier_modes.oven`'s `sample_ristretto_scalar_nonzero` which uses 64-byte wide reduction!).
  3. `ElGamal.encrypt` checks `__l0_ec_is_point(pk)` (map tag only) without calling `is_on_curve(pk)` — accepting off-curve or torsion points.
- **Independent Ground Truth (Python 3):**
  ```text
  L = 2^252 + 27742317777372353535851937790883648493
  2^256 = 15 * L + 7237005577332262213973186563042994240413239274941949949428319933631315875101
  Prob ratio (low vs high scalars) = 16/15 = 1.0667 (6.67% relative bias)
  ```
- **Control:** `frontier_modes.oven:34` and `frontier_advanced.oven:39` use 64-byte wide reduction (`__l0_rand_bytes(64)`) and reject `s == 0`.
- **Family Search:** Affects `ElGamal.keygen` and `ElGamal.encrypt` in both `stdlib/elgamal.oven` and `src/stdlib/crypto.rs:7265-7290`.
- **Proposed Fix:** Sample `sk` and `r` via rejection sampling (`sample_bigint_below(&order)`) with `r != 0`, and validate `is_on_curve(pk)` (curve-specific) in `ElGamal.encrypt`.

---

## 3. KAT & Algebra Verification Matrix

| Primitive / Structure | Test Vector Source / Ground Truth | Cases Tested (Pos + Neg/Edge) | Result |
|---|---|---|---|
| `SHA256` | Python `hashlib.sha256` (empty, `"abc"`, 2-block) | 3 pos | **PASS** |
| `SHA3_256` | Python `hashlib.sha3_256` (empty, `"abc"`, 136B, 200B) | 4 pos | **PASS** |
| `BLAKE3` | Official BLAKE3 vector (`""` = `af1349b9...`) | 1 pos | **PASS** |
| `HMAC_SHA256` | RFC 4231 TC 1,2,3,4,6,7 + empty key/msg | 7 pos | **PASS** |
| `AES128` / `AES256` | NIST FIPS 197 Appendix C.1 & C.3 (enc + dec) | 4 pos | **PASS** |
| `AES_GCM` | NIST SP 800-38D TC 1–6 (96-bit, 64-bit, 480-bit IVs; empty PT/AAD) + tampered tag + empty IV | 18 pos, 2 neg | **PASS** |
| `ChaCha20_Poly1305` | RFC 8439 §2.8.2 + empty PT/AAD + tampered AAD | 4 pos, 1 neg | **PASS** |
| `AES_CMAC` | RFC 4493 TC 1–4 (0B, 16B, 40B, 64B) | 4 pos | **PASS** |
| `AES_CTR` / `AES_CFB` / `AES_OFB` | Python `cryptography` (SP 800-38A, 35B partial block, CTR wrap `0xFF..FF → 0x00..00`) | 7 pos | **PASS** |
| `SPECK` (128/128) | NSA ePrint 2013/404 test vector | 1 pos | **PASS** |
| `Ascon` (AEAD128 & Hash256) | NIST SP 800-232 (independent Python reference: empty + 17B AD / 25B PT + tampered tag) | 4 pos, 1 neg | **PASS** |
| `Poseidon2` | `permute_inv(permute(s)) == s` over Goldilocks $p = 2^{64}-2^{32}+1$ | 1 pos | **PASS** |
| `std.legacy` (`AES_ECB`, `AES_CBC_NoMAC`, `CBC_MAC`, `TripleDES`) | Python `cryptography` (PKCS#7 CBC, 32B ECB/CBC-MAC, 24B 3DES EDE) | 4 pos | **PASS** |
| `MLKEM` (512 / 768 / 1024) | FIPS 203 key/CT sizes, encaps/decaps roundtrip, implicit rejection on 1-bit CT flip, bad PK (`coeff >= 3329`) rejection | 9 pos, 4 neg | **PASS** |
| `RSA_OAEP` / `RSA_PSS` | Cross-interop with Python `cryptography` (2048-bit RFC 8017 SHA-256/MGF1-SHA256) + tampered CT/label/sig/msg | 4 pos, 4 neg | **PASS** |
| `P256` / `P384` | Python `cryptography` `k*G`, `0*G`, `n*G`, `(n+1)*G`, `(-1)*G`; cross-curve `is_on_curve`, non-canonical `x+p`, off-curve `*` | 14 pos, 5 edge | **FAIL** (`DEEP-EVAL-05`) |
| `Ristretto255` | Group laws (`0*G`, `n*G`, `(-1)*G`), torsion-2 check, cross-curve `is_on_curve`, torsion-2 `*` | 4 pos, 3 edge | **FAIL** (`DEEP-EVAL-05`) |
| `BLS12_381` | Bilinearity $e(aP, bQ) = e(P,Q)^{ab}$, non-degeneracy, $e(O,Q)=1$, sign/verify + wrong msg + zero PK; cross-curve `is_on_curve` | 9 pos/neg, 1 edge | **EDGE/FAIL** (`DEEP-EVAL-05`) |
| `ZKP` / `SigmaBullets` | Valid DLOG proof + wrong witness `prove(7*G, 999999)` + false stmt `"0 == 1"` | 1 pos, 2 neg | **FAIL** (`DEEP-EVAL-02`) |
| `std.adv.VDF` | Valid `eval`/`verify` + `(y=0, pi=0)` forgery at $T=10$ and $T=10^9$ + negative $T$ | 1 pos, 3 neg | **FAIL** (`DEEP-EVAL-03`) |
| `std.adv.FROST` / `AdaptorSig` | Identity PK `O` + forged `(O, 0)` signature | 2 neg | **FAIL** (`DEEP-EVAL-06`) |
| `std.adv.PuncturedPRF` | Non-punctured agreement + punctured point returns `None` | 2 pos/neg | **PASS** |
| `Shamir` | `t=0`, `t>n`, dup `x`, `n >= p` (`p=5, n=5`), composite `p=6` | 3 neg, 2 edge | **FAIL** (`DEEP-EVAL-07`) |
| `Rabin` / `GoldwasserMicali` / `Paillier` | Non-QR `Rabin.invert(7, 11, 3)`, `GM.decrypt(sk, 0/p)`, `Paillier.decrypt(sk, 0/n)` | 5 neg | **FAIL** (`DEEP-EVAL-08`) |
| `ElGamal` | Ephemeral `r = 0`, 32-byte `mod L` bias (6.67%), missing `is_on_curve(pk)` | 3 edge | **FAIL** (`DEEP-EVAL-21`) |
| `Z(n)` Rings | `Z(0)`, `Z(-5)`, `Z(1)`, non-unit inv, `0^-1`, `0^0`, `Z(5)+Z(7)`, `Z(5)<Z(7)`, `Z(5)==Z(7)` | 10 edge | **FAIL** (`DEEP-EVAL-19`) |
| `GF(2^n)` Fields | AES `0x57*0x83=0xc1`, `0x53^-1=0xca`, `0^-1`, reducible `0x11f`, `GF(2^8)+GF(2^4)`, `GF(2^4, 0x03)`, `GF8<GF4` | 9 edge | **FAIL** (`DEEP-EVAL-19`) |
| `Bits(n)` / `Bytes(n)` / `Int` | `Bits(8)`/`Bytes(1)` sampling, `Bits(5)\|\|Bits(12)`, `Bits(-8)`, `__bit_slice`, `&`/`|`/`xor` mismatch, `abs(i128::MIN)`, `1<<127`, `1<<128`, `0^-1`, `1 clmul -1` | 14 edge | **FAIL** (`DEEP-EVAL-14,16,17,18`) |
| Matrices & NTT | `det`/`inv` over composite `Z(6)` (`[[2,1],[1,1]]`, `[[2,3],[3,2]]`), `ntt`/`intt` negative coeff (`-1 -> 3328`) | 5 edge | **FAIL** (`DEEP-EVAL-13`; NTT **PASS**) |
| AST vs. VM Parity | 24 differential tests (bitwise, short-circuit, div/mod, shifts, aliasing, shadowing, match, loops) | 24 diff | **FAIL** (`DEEP-EVAL-09`, 6/24 diverged) |
| AOT `cook --to rust` / `--certify` | Signed `/`, `%`, `i64` overflow, `1 << 63`, shifts/rotates, Lean cert audit | 7 diff | **FAIL** (`DEEP-EVAL-01`) |
| Sampling / `Pr[...]` / Protocols | `discrete_gauss(0.3)`, `uniform` empty/max, `Set(Bool, -1)`, `Pr[]==Pr[]`, `<-$ abs(-5)`, party isolation, `"ThresholdExp"`, `on corrupt`/`on input`, `scenario expect` | 12 edge | **FAIL** (`DEEP-EVAL-04,10,11,12,15,16,20`; `scenario --scenario` expect **PASS**) |
