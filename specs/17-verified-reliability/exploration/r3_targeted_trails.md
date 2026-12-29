# Round-3 Deep Exploration #2: Targeted Attacks (`targeted.rs`) & Symmetric Trails (`symmetric_trails.rs`)

- **Scope:**
  - `compiler/crates/proofoven-cryptanalysis/src/targeted.rs` (5,021 LOC — all 8 `ConcreteTarget` audit pipelines, RSA/DLP/ECDSA/LWE/S-box verifiers, batch-GCD, and `--select-key`)
  - `compiler/crates/proofoven-cryptanalysis/src/symmetric_trails.rs` (3,915 LOC — S-box DDT/LAT/BCT/ANF analyzers, AES/SPECK/DES/ChaCha/Ascon trail engines, impossible-differential, boomerang/BCT MILP, rotational-XOR, and division-property integral engines)
  - CLI wiring in `compiler/crates/proofoven-cli/src/bake.rs` (`oven attack --target`, `--select-key`, `--sym-mode`, `--pillar sym`)
- **Binary & Oracles:** Prebuilt `compiler/target/release/oven --format plain` (`oven 0.5.1`) + independent Python 3 exact ground-truth arithmetic/cipher verification. Zero `cargo build` / `cargo test` / `lake build` invocations; zero edits outside this report.
- **Deduplication:** Cross-checked against `specs/17-verified-reliability/reports/gate-G-A.md` (§4), `specs/17-verified-reliability/exploration/r2_solver_lattice_internals.md` (`R2-SLV-01`..`09`), and `specs/17-verified-reliability/exploration/deep_cryptanalysis_aux.md` (`DEEP-AUX-01`..`16`). Excludes `DEEP-SLV-09` (hardcoded LRAT Horn tautologies), `R2-SLV-01` (Boneh–Durfee), `R2-SLV-03` (`audit_lwe` unscaled secret), and `R2-SLV-04` (ROCA 256-bit gate & 500k cap). All 12 findings below (`R3-TRG-01`..`R3-TRG-12`) are new and distinct.

---

## 1. Summary Table of New Findings (`R3-TRG-01` .. `R3-TRG-12`)

| ID | Class (§6 Rubric) | Severity | One-Line Summary | Status |
|---|---|---|---|---|
| `R3-TRG-01` | `SOUND-FP`, `FAIL-OPEN` | **CRITICAL** | `audit_rsa_key`/`audit_dlog`/`audit_hnp` + `select_key` silently accept structurally broken keys (`n = -2^3072`, `e = 1`, `p = -2^1024`, `q = -2^512`, `gcd(e, lcm(p-1,q-1)) != 1`, and 16-bit curve orders where `min_ec_order_bits = 224` is dead code) as `NO ATTACK FOUND` (`rc=0`) and select them over valid 2049-bit keys. | **Confirmed (CLI)** |
| `R3-TRG-02` | `SOUND-FN`, `SOUND-FP` | **CRITICAL** | `batch_gcd_shared_factors` reduces `% left.product` instead of `% left.product^2` (and aborts if any modulus `<= 1`), causing `audit_rsa_moduli` & cross-target batch-GCD to report `✓ no shared prime found` (`rc=0`) on cyclic shared-prime triangles `[p1*p2, p2*p3, p3*p1]`, duplicate moduli `[p1*p2, p1*p2]`, and batches containing a single `<= 1` modulus. | **Confirmed (CLI)** |
| `R3-TRG-03` | `SOUND-FN`, `SOUND-FP`, `UNVERIFIED-WITNESS` | **CRITICAL** | ECDSA/Schnorr nonce-reuse solver misses BIP-62/RFC-6979 low-S normalized nonce reuse (`k2 = q - k1`) when `public_key` is supplied (`NO ATTACK FOUND`, `rc=0`), and without `public_key` emits fabricated **wrong** secret keys marked `reexecuted_verified=true` (`rc=5`) for both low-S ECDSA and Schnorr nonce reuse. | **Confirmed (CLI)** |
| `R3-TRG-04` | `SOUND-FN`, `SOUND-FP` | **HIGH** | `rsa_crt_checks` uses an inverted Garner CRT formula (`h = (m2 - m1) * qinv mod p; rec = m1 + h * p`) with probes `2..17`: CRT recombination is dead code (`h = 0`) on all real keys (`p, q > 17`) and falsely burns valid small RSA CRT keys (`p=11, q=13, e=7`) with `BRK-RSA-CRT`. | **Confirmed (CLI)** |
| `R3-TRG-05` | `SOUND-FN`, `MAPPING-WRONG` | **HIGH** | `rsa_crt_checks` unconditionally fires `BRK-RSA-D-LEAK` and `BRK-RSA-CRT-EXPONENT-LEAK` whenever `d`/`dp`/`dq` are supplied for CRT key validation, causing `--select-key` to reject every valid 2048+/3072-bit RSA keypair carrying full private CRT material (`rc=5`). | **Confirmed (CLI)** |
| `R3-TRG-06` | `SOUND-FN` | **HIGH** | `hastad_linear_padded_root` sets `x_bound = min_n - 1 ≈ N^{1/e}` (exceeding the finite-`m` Howgrave–Graham bound `N^{1/e - 1/(e(m+1))}`), failing on textbook `e`-recipient linear-padded Håstad broadcast (`e = 3`, 3 × 256-bit moduli) even for an 8-bit message `m = 0xab`; duplicate moduli in a 4-pair broadcast also skip Håstad instead of selecting 3 coprime pairs. | **Confirmed (CLI)** |
| `R3-TRG-07` | `SOUND-FN` | **HIGH** | `try_partial_d_msb` assumes `e*d - 1 = k * phi(n)` with `k in [center - 128, center + 128]`, silently missing standard FIPS/PKCS#1 RSA keys (`d = e^-1 mod lcm(p-1, q-1)`) even when 249 of 255 bits of `d` are known (only 6 unknown bits = 64 candidates). | **Confirmed (CLI)** |
| `R3-TRG-08` | `SOUND-FN`, `SOUND-FP` | **HIGH** | `audit_dlog` & `lenient_small_prime_power_solve` fail on smooth Pohlig–Hellman when explicit `order = p - 1` has higher prime-power valuation than `ord(g)` (all quadratic residues in `Z_p^*`), falsely claim `"no DLP solution"` on solvable composite-modulus DLPs (`2^3 ≡ 8 mod 15`), and miss order-5 small-subgroup confinement when `p - 1` has an unfactored large cofactor. | **Confirmed (CLI)** |
| `R3-TRG-09` | `SOUND-FP`, `HARDCODED` | **HIGH** | `analyze_boomerang_bct` (`symmetric_trails.rs`) uses an unsound 1D AES MILP (omitting ShiftRows) that outputs an impossible 5-round AES trail (`active=[U:5, S:1, L:5]`, 11 active S-boxes) marked `verified=true` by checking only a single S-box, and for `ToySpn16` (`PRESENT-16`) builds a vacuous uncoupled MILP that miscounts rounds (`pred = 3.91e-3` vs `quartets = 4096/4096 = 1.0`, 256× error); ChaCha 1r QR RX (`da_rot^4`) also overestimates true empirical prob (`0.00684`) by ~2.9×. | **Confirmed (CLI)** |
| `R3-TRG-10` | `SOUND-FP`, `SOUND-FN` | **HIGH** | `compute_ddt`, `compute_lat`, and `compute_algebraic_degree` silently discard output bits `>= log2(len)` and transitions `dy >= len`, reporting mathematically impossible `max_ddt=0, degree=0` on linear `S(x) = x << 4` and `max_ddt=0, max_lat=4` (passing linear bias) on `S(x) = (x << 4) | PRESENT[x]` whose top 4 bits leak `x` verbatim; `audit_sbox` also passes 100%-linear 2-bit/3-bit identity S-boxes on `max_lat`. | **Confirmed (CLI)** |
| `R3-TRG-11` | `SOUND-FN`, `HARDCODED` | **MED** | `DivisionCipher::Aes` hardcodes `max_integral_rounds = 3` (missing 4r integral at `active_bytes = 4`) and couples `pt[0..active_bytes] = x` (breaking 3r concrete XOR-sum to `false` for `active_bytes >= 2`); `ImpossibleDiffCipher::Feistel` hardcodes `impossible_found = (rounds == 5)` (missing 2r/3r impossible differentials); `CustomSpn` never simulates an SPN cipher. | `(read-only)` / Python-verified |
| `R3-TRG-12` | `ROBUSTNESS`, `DRIFT` | **MED** | Unbounded `p_bits` shift in `partial_p_*`/`partial_dp_*` causes >5 s hang/OOM on `p_bits = 1_000_000`; `CustomSBox` serde tag (`"custom_s_box"`) disagrees with `kind_name()`/`target_kind` (`"custom_sbox"`); `TargetAuditReport::verdict()` ignores `W_SYM_WEAK_SBOX` (diverging from `ConcreteAuditReport.verdict`); `audit_common_modulus` misses trivial `gcd(c1, n) > 1` factorization. | **Confirmed (CLI)** |

---

## 2. Detailed Findings (§6 Rubric)

---

### `R3-TRG-01` — Structurally invalid / broken keys (`n < 0`, `e = 1`, `gcd(e, lcm) != 1`, 16-bit curve orders) pass as `NO ATTACK FOUND` (`rc=0`) and win `--select-key`
- **Class:** `SOUND-FP`, `FAIL-OPEN` · **Severity:** `CRITICAL` · **Status:** **Confirmed (CLI)**
- **Location:**
  - `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:466` (`min_ec_order_bits: 224` never enforced)
  - `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:1286-1289` (`if t.n <= 1 || t.e <= 1 { checks.push(CheckResult::skipped(...)); return false; }`)
  - `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:1388-1495` (2-prime `p, q` validation omits `gcd(e, lcm(p-1, q-1)) == 1`, unlike multi-prime at line 1335)
  - `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:3450-3453, 3838-3849, 4640-4648, 4679-4738` (`select_key` accepts skipped invalid targets and ranks them by `BigInt::bits()`, which measures magnitude of negative integers)
- **Observed vs. Expected & Ground Truth:**
  1. An RSA key with `e = 1` performs identity encryption ($c = m^1 \bmod n = m$, zero confidentiality); a negative modulus $n = -2^{3072}$ is not a valid RSA modulus at all. Because `t.n.bits()` returns magnitude bit-length (`3073 >= 2048`) and `t.n <= 1 || t.e <= 1` emits only `CheckResult::skipped` (neither a witness nor a `W_KEY_*` warning), `audit_rsa_key` returns `NO ATTACK FOUND WITHIN MODEL` (`exit 0`) and `select_key` **selects `n = -2^{3072}` (and ranks `e = 1` above a healthy 2049-bit `e = 65537` RSA key!)**.
  2. Identically, `select_key` accepts `DiscreteLog` with `p = -2^{1024}` (ranked as `1025 bits`) and `EcdsaHnp` with `curve_order_q = -2^{512}` (ranked as `513 bits`) with `rc=0`.
  3. `AuditPolicy.min_ec_order_bits` (`default = 224`) is never compared against `t.curve_order_q.bits()` or `t.p.bits()` anywhere in `targeted.rs`; a 16-bit curve order `q = 65537` receives zero warnings and is selected by `--select-key` (`rc=0`).
  4. For 2-prime RSA with supplied `p, q` (without `d`) where $3 \mid (p - 1)$ and $e = 3$, $\gcd(e, \operatorname{lcm}(p-1, q-1)) = 3 \ne 1$ so no decryption exponent $d$ exists; `rsa_crt_checks` omits the invertibility check and reports `NO ATTACK FOUND` (`rc=0`).
- **Minimal Repro & Verbatim Output:**
  - Command 1 (`n = -2^3072`, `e = 1`, vs. healthy 2049-bit RSA key):
    ```bash
    compiler/target/release/oven --format plain attack --target t3a_neg_n_decimal_select.json --select-key
    ```
    ```text
    == ProofOven Targeted Cryptanalysis [NO ATTACK FOUND WITHIN MODEL [126ms]] ==
    Result  NO ATTACK FOUND WITHIN MODEL
    Target  target[0]  (rsa_key)
      ✓ 3073-bit modulus >= 2048 bits
      … RSA structural sanity — n or e <= 1
    Target  target[1]  (rsa_key)
      ✓ 2050-bit modulus >= 2048 bits
      … RSA structural sanity — n or e <= 1
    Target  target[2]  (rsa_key)
      ✓ 2049-bit modulus >= 2048 bits
      … RSA CRT key consistency — no private/CRT components supplied (public-only audit)
      ✓ no break found within Wiener / Coppersmith / small-factor / CRT model
    Deterministic Key Selection
      selected: negative-n-3072
      rationale: Selected `negative-n-3072` (RSA): no verified break, meets policy, strongest audited parameter size (3073 bits). Accepted within policy and model only; never a proof of security.
      eligible: negative-n-3072, e-equals-1-2050, healthy-rsa-2049
    EXIT=0
    ```
  - Command 2 (`neg-dlp-1024`, `neg-ecdsa-512` and 16-bit ECDSA `q = 65537`):
    ```text
    Target  target[0]  (ecdsa_hnp)
      … ECDSA/Schnorr HNP — curve_order_q <= 1
    Target  target[1]  (discrete_log)
      … DLP input validation — p <= 1
    Deterministic Key Selection
      selected: neg-dlp-1024
      eligible: neg-dlp-1024, neg-ecdsa-512
    EXIT=0
    ```
    And on `q = 65537`: `selected: tiny-ecdsa-16bit`, `EXIT=0`.
  - Command 3 (`p_bad - 1` divisible by `e = 3`, 2048-bit `n = p_bad * q_bad`): `Result NO ATTACK FOUND WITHIN MODEL`, `EXIT=0`.
- **Control:** Removing the invalid candidates leaves `healthy-rsa-2049` selected (`rc=0`); supplying `primes: [p_bad, q_bad]` (multi-prime path) triggers `e is not invertible modulo lcm(p_i-1)` (`BRK-RSA-CRT`, `rc=5`).
- **Family Search:** Checked all 8 target handlers; every structural guard (`n <= 1`, `e <= 1`, `p <= 1`, `curve_order_q <= 1`, `a.is_empty()`, `table.len() < 4`) emits `CheckResult::skipped` instead of a rejection warning/error, causing fail-open `rc=0`.
- **Proposed General Fix:** Emit a hard rejection (`BRK-*-INVALID` or `W_KEY_INVALID`) whenever `n <= 1`, `e <= 1`, `p <= 1`, `q <= 1`, or `gcd(e, lcm(p-1, q-1)) != 1`; enforce `policy.min_ec_order_bits` in `audit_hnp` and `audit_dlog`; and in `select_key`, reject any candidate with a structural `Skipped` validation check or zero completed security checks.

---

### `R3-TRG-02` — Product-tree `batch_gcd_shared_factors` misses all cyclic/triangle shared-prime moduli, duplicates, and poisoned batches
- **Class:** `SOUND-FN`, `SOUND-FP` · **Severity:** `CRITICAL` · **Status:** **Confirmed (CLI)**
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:3269-3303, 3315-3365, 4515-4550`
  ```rust
  // targeted.rs:3275-3290
  if let Some(idx) = node.leaf {
      let g = moduli[idx].gcd(outside_mod);
      if g > BigInt::one() && g < moduli[idx] {
          out[idx] = Some(g);
      }
      return;
  }
  ...
  let left_out = (outside_mod * &right.product) % &left.product;
  let right_out = (outside_mod * &left.product) % &right.product;
  // targeted.rs:3297:
  if moduli.len() < 2 || moduli.iter().any(|m| *m <= BigInt::one()) { return out; }
  ```
- **Observed vs. Expected & Ground Truth:**
  1. For three RSA moduli $n_0 = p_1 p_2$, $n_1 = p_2 p_3$, $n_2 = p_3 p_1$ (a triangle where *every* modulus shares *both* of its prime factors with the other two!), `outside_mod` at leaf $i$ equals $(\prod_{j \ne i} n_j) \bmod n_i = 0$ because $n_i \mid \prod_{j \ne i} n_j$. Thus `gcd(n_i, 0) = n_i`, which fails `g < moduli[idx]` for **all 3 leaves**! `audit_rsa_moduli` reports `✓ no shared prime found among supplied moduli` (`rc=0`).
  2. Identically, duplicate moduli `[p1*p2, p1*p2]` yield `outside_mod = 0`, `g = n_i`, returning `None` with zero warning (`rc=0`).
  3. Including a single invalid modulus (`1` or `0`) alongside two keys sharing a prime (`[p1*p2, p1*p3, 1]`) hits line 3297 and aborts the entire batch, reporting `✓ no shared prime found` (`rc=0`).
  4. The same `batch_gcd_shared_factors` function is called for cross-target RSA scanning in `audit_targets` (`targeted.rs:4515`), so the same blind spots affect multi-target `rsa_key` audits.
- **Minimal Repro & Verbatim Output:**
  - Triangle `[p1*p2, p2*p3, p3*p1]` (256-bit primes):
    ```bash
    compiler/target/release/oven --format plain attack --target t7a_batch_gcd_triangle.json
    ```
    ```text
    == ProofOven Targeted Cryptanalysis [NO ATTACK FOUND WITHIN MODEL [0ms]] ==
    Result  NO ATTACK FOUND WITHIN MODEL
    Target  triangle_shared_primes  (rsa_moduli)
      ✓ no shared prime found among supplied moduli
    EXIT=0
    ```
  - Poisoned batch `[p1*p2, p1*p3, 1]` and duplicate `[p1*p2, p1*p2]`: both return `✓ no shared prime found among supplied moduli`, `EXIT=0`.
- **Control:** Removing the 3rd modulus (`[p1*p2, p1*p3]`) immediately breaks both keys in 0 ms (`BRK-RSA-GCD`, `EXIT=5`, `shared_p = p1`).
- **Proposed General Fix:** Implement Bernstein's remainder tree modulo $n_i^2$ (`R_i = (P mod n_i^2) / n_i`, then `gcd(R_i, n_i)`), and whenever `g == n_i` (indicating either a duplicate modulus or that both prime factors appear among other moduli), flag duplicate moduli explicitly and fall back to pairwise GCD against the remaining moduli for that index. Filter invalid `m <= 1` entries with a warning instead of aborting the whole batch.

---

### `R3-TRG-03` — ECDSA/Schnorr nonce-reuse solver misses low-S normalized reuse (`k2 = q - k1`) with `public_key` and emits fabricated wrong keys marked `reexecuted_verified=true` without `public_key`
- **Class:** `SOUND-FN`, `SOUND-FP`, `UNVERIFIED-WITNESS` · **Severity:** `CRITICAL` · **Status:** **Confirmed (CLI)**
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:915-967, 3930-3957`
  ```rust
  // targeted.rs:3934-3949
  if a.r == b.r && a.s != b.s {
      let ds = mod_norm(&(&a.s - &b.s), &t.curve_order_q);
      let dz = mod_norm(&(&a.z - &b.z), &t.curve_order_q);
      if let Some(inv_ds) = mod_inv(&ds, &t.curve_order_q) {
          let k_candidate = mod_norm(&(&dz * inv_ds), &t.curve_order_q);
          if let Some(r_inv) = mod_inv(&a.r, &t.curve_order_q) {
              let d_candidate = mod_norm(&((&a.s * &k_candidate - &a.z) * r_inv), &t.curve_order_q);
              if verify_ecdsa_nonce_reuse_candidate(t, &d_candidate) { ... }
  ```
- **Observed vs. Expected & Ground Truth:**
  1. In real-world ECDSA (BIP-62, Bitcoin, Ethereum, RFC 6979 low-S canonicalization), signatures with $s > q/2$ are replaced by $s' = q - s$, which corresponds to negating the nonce $k' = q - k$ while keeping the **exact same $r = (kG)_x \bmod q = ((-k)G)_x \bmod q$**. For two signatures reusing $k$ where one is low-S normalized, $s_1 = k^{-1}(z_1 + rd)$ and $s_2 = -k^{-1}(z_2 + rd)$, so $k = (z_1 + z_2)(s_1 + s_2)^{-1} \bmod q$ (addition, not subtraction).
  2. When a valid P-256 `public_key` is supplied, `audit_hnp` tries only $(z_1 - z_2)/(s_1 - s_2)$, fails `d*G == pk`, and returns **`NO ATTACK FOUND WITHIN MODEL` (`exit 0`)**!
  3. When `public_key` is omitted, `verify_ecdsa_nonce_reuse_candidate` (`lines 915-942`) checks only $s_1^{-1}(z_1 + r d) \equiv s_2^{-1}(z_2 + r d) \pmod q$ — an algebraic **tautology** satisfied by construction of $d_{\text{cand}}$ for *any* two pairs sharing $r$! Consequently, for **both** low-S ECDSA reuse and **Schnorr** nonce reuse ($s = k + z d \bmod q$, despite the engine advertising `"ECDSA/Schnorr nonce reuse"`), it outputs a **completely wrong secret key** with **`reexecuted_verified=true`** (`exit 5`)!
- **Minimal Repro & Verbatim Output:**
  - True P-256 private key: `d = 0x123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0`, $r = (kG)_x \bmod q$, $s_2 = q - s_{2,\text{raw}}$.
  - **With `public_key`** (`t9c_p256_low_s_with_pk.json`):
    ```bash
    compiler/target/release/oven --format plain attack --target t9c_p256_low_s_with_pk.json
    ```
    ```text
    == ProofOven Targeted Cryptanalysis [NO ATTACK FOUND WITHIN MODEL [2ms]] ==
    Result  NO ATTACK FOUND WITHIN MODEL
    Target  p256_low_s_with_pk  (ecdsa_hnp)
      … ECDSA/Schnorr HNP — no nonce reuse found and no leak width supplied (leaked_msb_bits / leaked_lsb_bits)
    EXIT=0
    ```
  - **Without `public_key`** (`t9a_ecdsa_low_s_nonce_reuse.json` & `t9b_schnorr_nonce_reuse.json`):
    ```text
    #1 [BRK-ECDSA-HNP | KeyRecovery] target=`ecdsa_low_s_reuse` (reexecuted_verified=true)
       recovered: sk=0x47a68980bedef02001b845e0ccff661a4f763ccbe6e038763451db8496eead56
    #1 [BRK-ECDSA-HNP | KeyRecovery] target=`schnorr_reuse` (reexecuted_verified=true)
       recovered: sk=0xe8a438ed392ee7b37e959a3f66d5a1a90ca78cf4383843e704f0bbe8f00c28f8
    ```
    Both recovered secrets are **wrong** (`!= 0x123456...`), yet stamped `reexecuted_verified=true`!
- **Control:** Using un-normalized `s2_raw` WITH `public_key` recovers exact `sk = 0x123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0` in 2 ms (`rc=5`).
- **Proposed General Fix:** In nonce-reuse recovery, test both sign choices $k = (z_1 - z_2)(s_1 - s_2)^{-1}$ and $k = (z_1 + z_2)(s_1 + s_2)^{-1}$ (allowing $k_b \in \{k_a, q - k_a\}$ in the verifier); add an explicit scheme tag (`ecdsa` vs. `schnorr`) instead of applying ECDSA formulas to Schnorr; and do not mark 2-sample algebraic solutions without `public_key` (or 3rd consistent signature) as `reexecuted_verified=true` unless `r == (k*G).x` or `d*G == pk` is verified.

---

### `R3-TRG-04` — Inverted Garner CRT recombination in `rsa_crt_checks` makes CRT testing dead code on real keys (`p, q > 17`) and falsely burns valid small CRT keys
- **Class:** `SOUND-FN`, `SOUND-FP` · **Severity:** `HIGH` · **Status:** **Confirmed (CLI)**
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:1464-1482`
  ```rust
  for msg in [2u64, 3, 5, 7, 11, 13, 17] {
      ...
      let c = m.modpow(&t.e, &t.n);
      let m1 = c.modpow(&dp, &p);
      let m2 = c.modpow(&dq, &q);
      let h = mod_norm(&((&m2 - &m1) * &qinv), &p);
      let rec = &m1 + &h * &p;
      if mod_norm(&rec, &t.n) != m {
          issues.push(format!("CRT decryption round-trip failed for probe m={msg}"));
          break;
      }
  }
  ```
- **Observed vs. Expected & Ground Truth:**
  - `qinv` is verified at line 1413 to be $q^{-1} \bmod p$. Standard Garner recombination is $h = q_{\text{inv}} (m_1 - m_2) \bmod p$, $\mathrm{rec} = m_2 + h \cdot q$, which satisfies $\mathrm{rec} \equiv m_2 \pmod q$ and $\mathrm{rec} \equiv m_2 + q^{-1}(m_1 - m_2)q \equiv m_1 \pmod p$.
  - Lines 1472–1473 compute $h = (m_2 - m_1) q_{\text{inv}} \bmod p$ and $\mathrm{rec} = m_1 + h \cdot p$, which is **wrong modulo $q$** whenever $m_1 \ne m_2$.
  - Because probes are restricted to $\{2, 3, 5, 7, 11, 13, 17\}$, for every real RSA key ($p, q > 17$), $m < \min(p, q) \implies m_1 = m_2 = m \implies h = 0$, so **the CRT recombination code path is never actually tested on any key with $p, q > 17$**! Conversely, on a mathematically valid RSA CRT key with $p = 11, q = 13, n = 143, e = 7, d = 103, d_p = 3, d_q = 7, q_{\text{inv}} = 6$, probe $m = 17$ has $m_1 = 6 \ne m_2 = 4$, producing $\mathrm{rec} = 6 + ((4-6)\cdot 6 \bmod 11)\cdot 11 = 116 \ne 17$ and emitting a false positive **`BRK-RSA-CRT`**!
- **Minimal Repro & Verbatim Output:**
  ```bash
  compiler/target/release/oven --format plain attack --target t1_valid_small_crt.json
  ```
  ```text
  Target  valid_small_crt  (rsa_key)
    ⚠ [W_KEY_RSA_SMALL] RSA modulus is 8 bits, below policy minimum 2048 bits
    ✗ [BRK-RSA-CRT] RSA CRT key validation failed for target `valid_small_crt`: CRT decryption round-trip failed for probe m=17
  ```
- **Control:** On valid CRT key `(p=23, q=29, e=5)` where both primes exceed `17`, the same broken formula prints `✓ CRT decryption round-trip verified` because $m_1 = m_2 = m$ forces $h = 0$ on all probes.
- **Proposed General Fix:** Replace lines 1472–1473 with Garner's formula `let h = mod_norm(&((&m1 - &m2) * &qinv), &p); let rec = &m2 + &h * &q;` and include at least one deterministic probe $m > \min(p, q)$ (e.g., `m = (&t.n >> 1) + 7` coprime to `n`) so CRT recombination is genuinely exercised on 2048-bit+ keys.

---

### `R3-TRG-05` — Supplying private CRT material (`d`/`dp`/`dq`) on a healthy 2048+/3072-bit RSA key unconditionally triggers `BRK-RSA-D-LEAK` / `BRK-RSA-CRT-EXPONENT-LEAK`, breaking `--select-key`
- **Class:** `SOUND-FN`, `MAPPING-WRONG` · **Severity:** `HIGH` · **Status:** **Confirmed (CLI)**
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:222, 1831-1895, 4674, 4679-4710`
- **Observed vs. Expected & Ground Truth:**
  - `RsaKeyTarget` explicitly documents `p, q, d, dp, dq, qinv` as *"Optional private/CRT components for key-validation and selection"* (`line 222`), and `select_recommendations` (`line 4674`) advises rejecting keys whose CRT components fail validation.
  - Yet immediately after validating CRT consistency (which passes!), `rsa_crt_checks` (`lines 1831-1895`) unconditionally runs `factor_from_private_exponent` and `factor_from_crt_exponent` on the user-supplied `d`, `dp`, `dq` and emits `BRK-RSA-D-LEAK` and `BRK-RSA-CRT-EXPONENT-LEAK` (`OvenVerdict::Burnt`).
  - `select_key` rejects any candidate with `rep.has_broken()`, so **every valid 2048/3072/4096-bit RSA keypair carrying private CRT components is rejected as broken**.
- **Minimal Repro & Verbatim Output:**
  ```bash
  compiler/target/release/oven --format plain attack --target t2_clean_2048_full_crt.json --select-key
  ```
  ```text
  == ProofOven Targeted Cryptanalysis [ATTACK FOUND & VERIFIED [237ms]] ==
  Target  healthy-rsa-2049-full-crt  (rsa_key)
    ✓ 2049-bit modulus >= 2048 bits
    ✓ p*q == n, p/q probable prime, supplied e*d/dp/dq/qinv relations consistent, CRT decryption round-trip verified
    ✗ [BRK-RSA-D-LEAK] RSA factors recovered for target `healthy-rsa-2049-full-crt` from supplied private exponent d
    ✗ [BRK-RSA-CRT-EXPONENT-LEAK] RSA factors recovered for target `healthy-rsa-2049-full-crt` from supplied dp
  EXIT=5
  ```
- **Control:** Removing `d, dp, dq` from the exact same 2049-bit RSA candidate (`ctrl_2049_pq_only.json`, keeping `p, q, qinv`) passes and is selected (`selected: healthy-rsa-2049-pq`, `EXIT=0`).
- **Proposed General Fix:** Distinguish *owner key-validation / `--select-key` mode* (where `p, q, d, dp, dq, qinv` are private inputs being validated for consistency and must NOT trigger `BRK-RSA-D-LEAK` / `BRK-RSA-CRT-EXPONENT-LEAK`) from *attacker leak-exploitation mode* (where `d`/`dp`/`dq` are supplied without `p, q` as leaked oracle material).

---

### `R3-TRG-06` — `hastad_linear_padded_root` sets `x_bound = min_n - 1 ≈ N^{1/e}`, failing on textbook `e`-recipient linear-padded Håstad broadcast even for 8-bit plaintexts
- **Class:** `SOUND-FN` · **Severity:** `HIGH` · **Status:** **Confirmed (CLI)**
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:2911-2925, 3022-3029`
  ```rust
  let min_n = pairs.iter().map(|p| p.n.clone()).min()?;
  let x_bound = &min_n - BigInt::one();
  for m in [2usize, 3, 4, 5] {
      let roots = coppersmith_small_root(&modulus, &combined, &x_bound, m);
  ```
- **Observed vs. Expected & Ground Truth:**
  - For $e = 3$ and 3 equal-size 256-bit RSA moduli $n_1, n_2, n_3$, $N = n_1 n_2 n_3 \approx n_{\min}^3$, so `x_bound = min_n - 1` $\approx N^{1/3}$.
  - In Howgrave–Graham / Coppersmith's univariate method with lattice parameter $m \in \{2, 3, 4, 5\}$, the lattice guarantees roots up to $X < N^{1/e - 1/(e(m+1))}$ (at $m = 5$, $X \approx N^{5/18} \approx n_{\min}^{5/6}$, ~213 bits). Passing $X \approx N^{1/3}$ scales the $x^i$ columns by $X^i$ above the Minkowski bound, causing LLL to fail to isolate a vanishing integer polynomial **even when the true message $m = \text{0xab}$ is only 8 bits wide**!
  - Separately (`targeted.rs:3022`), if 4 pairs are supplied for $e = 3$ where two pairs repeat the same modulus (`[n1, n1, n2, n3]`), `pairwise_coprime` fails and skips Håstad completely instead of deduplicating the 3 pairwise-coprime pairs.
- **Minimal Repro & Verbatim Output:**
  - 3 × 256-bit moduli, $e = 3$, affine padding $c_i = (a_i m + b_i)^3 \bmod n_i$ with $(a_i, b_i) \in \{(3,17),(5,29),(7,43)\}$:
    ```text
    256b_m_8bit_3p      : rc=0 | Result  NO ATTACK FOUND WITHIN MODEL
    256b_m_32bit_3p     : rc=0 | Result  NO ATTACK FOUND WITHIN MODEL
    256b_m_64bit_3p     : rc=0 | Result  NO ATTACK FOUND WITHIN MODEL
    256b_m_128bit_3p    : rc=0 | Result  NO ATTACK FOUND WITHIN MODEL
    ```
  - Duplicate modulus + 3 valid coprime pairs (`t10_bcast_dup_plus_valid.json`):
    ```text
    Target  bcast_dup_plus_valid  (rsa_broadcast)
      … RSA Håstad broadcast — moduli are not pairwise coprime and no useful GCD was recovered
    EXIT=0
    ```
- **Control:** Adding a 4th modulus (`256b_m_128bit_4p`, so $n_{\min} \approx N^{1/4} < N^{5/18}$) immediately breaks 128-bit `m` (`BRK-RSA-HASTAD`, `rc=5`).
- **Proposed General Fix:** Compute `x_bound` strictly inside the Howgrave–Graham threshold for each `m` (e.g., `X = min(min_n - 1, floor(N^(1/e - 1/(e*(m+1)) - eps)))`, plus a geometric schedule of smaller `X` bounds if the first fails), and deduplicate identical moduli before checking pairwise coprimality.

---

### `R3-TRG-07` — `try_partial_d_msb` misses standard FIPS/PKCS#1 RSA keys (`d = e^-1 mod lcm(p-1, q-1)`) even with only 6 unknown bits
- **Class:** `SOUND-FN` · **Severity:** `HIGH` · **Status:** **Confirmed (CLI)**
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:993-1044`
  ```rust
  let center = ((e * &base - BigInt::one()) / n).to_u64().unwrap_or(0);
  let k_radius = 128u64;
  let lo = center.saturating_sub(k_radius).max(1);
  let hi = center.saturating_add(k_radius);
  ```
- **Observed vs. Expected & Ground Truth:**
  - Modern RSA implementations (FIPS 186-4, PKCS#1, OpenSSL, and ProofOven's own `verify_rsa_factors` at line 804) define $d = e^{-1} \bmod \lambda(n)$ where $\lambda(n) = \operatorname{lcm}(p-1, q-1) = \phi(n) / g$ with $g = \gcd(p-1, q-1) \ge 2$ (always even for odd primes).
  - Thus $ed - 1 = k_\lambda \lambda(n) = (k_\lambda / g) \phi(n)$, so `center` $\approx (ed - 1)/n \approx k_\lambda / g \le k_\lambda / 2$. For $e = 65537$, $k_\lambda$ is off from `center` by a factor of $g \ge 2$ (thousands away from `center ± 128`), and $ed \equiv 1 \pmod{k}$ holds for $k_\lambda$, not for `center`.
  - Even when 249 of 255 MSBs of $d$ are known (leaving just $2^6 = 64$ possible values of $d$!), `try_partial_d_msb` misses the key completely!
- **Minimal Repro & Verbatim Output:**
  - 255-bit RSA key, $e = 65537$, $d = e^{-1} \bmod \operatorname{lcm}(p-1, q-1)$, `partial_d_msb` with 249 known bits (6 unknown bits):
    ```bash
    compiler/target/release/oven --format plain attack --target t4_partial_d_msb_lcm_6bit_unknown.json
    ```
    ```text
    Status : NO ATTACK FOUND WITHIN MODEL
    EXIT=4  (policy warning W_KEY_RSA_SMALL only; partial-d missed!)
    ```
- **Control:** Exact same key with $d = e^{-1} \bmod \phi(n)$ and 6 unknown LSBs (`t4_partial_d_msb_phi_6bit_unknown_ctrl.json`) breaks in 12 ms (`BRK-RSA-D-LEAK`, `EXIT=5`).
- **Proposed General Fix:** When `shift <= 20`, directly scan `base..base + (1 << shift)` (filtered by `d` odd), or search $k_\lambda \in [1, e)$ (for small $e \le 65537$) / multiples $g \cdot \text{center}$ rather than assuming $ed - 1 = k\phi(n)$ with $g = 1$.

---

### `R3-TRG-08` — `audit_dlog` fails smooth Pohlig–Hellman on explicit `order = p - 1` (all quadratic residues), falsely claims `"no DLP solution"` on solvable composite-modulus DLPs, and misses order-5 small-subgroup confinement
- **Class:** `SOUND-FN`, `SOUND-FP` · **Severity:** `HIGH` · **Status:** **Confirmed (CLI)**
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:3484-3566, 3759-3788`
- **Observed vs. Expected & Ground Truth:**
  1. **Explicit `order = p - 1` quadratic-residue failure:** When `t.order` is supplied (e.g., `order = p - 1` for a smooth 43-bit prime $p$), `audit_dlog` skips the order-reduction loop (`lines 3545-3553` only run when `t.order` is `None`). For any quadratic residue $g$ (half of $\mathbb{Z}_p^*$, $\operatorname{ord}(g) = (p-1)/2$ where $4 \mid (p-1)$), `lenient_small_prime_power_solve` (`line 3759`) computes $\gamma = g^{\text{order}/2} \equiv 1 \pmod p$, causing `bsgs_mod_p(1, h_1, p, 2)` to fail on digit $j = 1$ whenever $x$ is odd. `audit_dlog` then burns 2.5 s in Pollard-rho and returns **`NO ATTACK FOUND` (`rc=0`)**!
  2. **False `"no DLP solution"` on composite modulus:** For $p = 15, g = 2, h = 8$, $2^3 \equiv 8 \pmod{15}$ is trivially solvable ($x = 3$). Because `audit_dlog` assumes $p$ is prime and computes group order from $p - 1 = 14$, it checks $8^{14} \equiv 4 \not\equiv 1 \pmod{15}$ and falsely prints **`✓ h is not in the subgroup generated by g (no DLP solution)` (`rc=0`)**!
  3. **Small-subgroup confinement blind spot:** For a 46-bit prime $p$ with $p - 1 = 2 \cdot 5 \cdot r_1 \cdot r_2$ ($r_1, r_2 > 10^6$) and $g$ of order 5 ($h = g^3 \bmod p$), `factor_integer` stops at $10^6$, marks factorization `incomplete`, and skips both BSGS and Pohlig–Hellman (`rc=0`) without ever checking small orders or partial smooth factors of $p - 1$.
- **Minimal Repro & Verbatim Outputs:**
  - Smooth 43-bit $p$, QR $g$, explicit `"order": str(p-1)`:
    ```bash
    compiler/target/release/oven --format plain attack --target t8b_dlp_smooth_explicit_order_qr.json
    ```
    ```text
    Result  NO ATTACK FOUND WITHIN MODEL  [2482ms]
      ✓ no discrete log recovered within BSGS/Pohlig-Hellman/Pollard-rho budget
    EXIT=0
    ```
  - **Control** (exact same target omitting `"order"`): breaks in **2 ms** (`BRK-DLP-SMALL`, `recovered: x=0x2dfdc1c35`, `EXIT=5`).
  - Composite $p = 15, g = 2, h = 8$: `✓ h is not in the subgroup generated by g (no DLP solution)`, `EXIT=0`.
  - Order-5 small subgroup in 46-bit $p$: `… DLP Pohlig-Hellman — p-1 factorization incomplete`, `EXIT=0`.
- **Proposed General Fix:** Always reduce explicit `order` to exact $\operatorname{ord}(g)$ using its prime factors before Pohlig–Hellman; test `is_probable_prime(&t.p)` before using $p - 1$ (using $\lambda(p)$ or falling back to BSGS for small composite $p$); and always run a cheap bounded BSGS (e.g., `order_bound = 65536`) even when $p - 1$ factorization is incomplete so small-subgroup confinements are caught immediately.

---

### `R3-TRG-09` — Unsound AES Boomerang MILP (impossible 11-S-box 5r trail marked `verified=true`), vacuous `ToySpn16` MILP (256× prob mismatch), and 2.9×–4.3× ChaCha QR RX overestimate
- **Class:** `SOUND-FP`, `HARDCODED` · **Severity:** `HIGH` · **Status:** **Confirmed (CLI)**
- **Location:**
  - `compiler/crates/proofoven-cryptanalysis/src/symmetric_trails.rs:2614-2685` (`BoomerangCipher::Aes`)
  - `compiler/crates/proofoven-cryptanalysis/src/symmetric_trails.rs:2746-2860` (`BoomerangCipher::ToySpn16`)
  - `compiler/crates/proofoven-cryptanalysis/src/symmetric_trails.rs:3284` (`RxArxCipher::ChaChaQuarterRound`)
- **Observed vs. Expected & Ground Truth:**
  1. **Impossible 5-round AES Boomerang trail:** `BoomerangCipher::Aes` models active S-boxes with only scalar per-round sums `u_0 + u_1 >= 5`, `u_1 + s >= 5`, `s + l_0 >= 5`, `l_0 + l_1 >= 5`, completely omitting ShiftRows column diffusion. Its optimal solution is `(u_0, u_1, s, l_0, l_1) = (1, 4, 1, 4, 1)` (`active=[U:5, S:1, L:5]`, 11 active S-boxes across 5 rounds). In real AES, `1 -> 4 -> 1` over 3 consecutive rounds (`u_0 -> u_1 -> s` inside $E_0$) is **mathematically impossible**: 1 active byte $\xrightarrow{\text{MC}}$ 4 bytes in 1 column $\xrightarrow{\text{SR}}$ 1 byte in each of 4 columns $\xrightarrow{\text{MC}}$ **16** active bytes (minimum 3-round AES active S-boxes is **9**, not **6**!). Yet the engine prints `verified=true` by checking only a **1-round single AES S-box** (`6/256`).
  2. **Vacuous `ToySpn16` MILP & 256× probability mismatch:** For `PRESENT-16 (1+1=2r)`, every variable has lower bound `1.0`, making `v[r] + v[r+1] >= 2.0` vacuous; moreover, the MILP sums **3 layers** (`u_0` + `s_var` + `l_0`, weight `4 + 0 + 4 = 8.0`, `predicted_prob = 3.906e-3`) while `toy_spn16_encrypt` executes only **2 rounds** (`total_r = upper_rounds + lower_rounds = 2`), yielding **`quartets = 4096/4096 = 1.000`** — a **256× discrepancy** silently marked `verified=true`!
  3. **ChaCha 1r QR RX independence error:** `search_rotational_xor_arx(ChaChaQuarterRound { rounds: 1, rot: 1 })` predicts `da_rot(1, 32)^4 = (3/8)^4 = 0.019775` assuming all 4 additions in the quarter-round are independent. Independent 100,000-trial Python simulation yields `684/100000 = 0.006840` (~2.89× lower; `oven`'s own 4096-trial output prints `19/4096 = 0.004639`, a 4.26× discrepancy!).
- **Minimal Repro & Verbatim Output:**
  ```bash
  compiler/target/release/oven --format plain attack --sym-mode all
  ```
  ```text
  [Boomerang/BCT]   AES-128 (2+2r) -> max_BCT=6 weight=125.42 prob=1.763e-38 quartets=6/256 verified=true
    AES (2+1+2=5r) Boomerang BCT MILP (HiGHS): max_bct=6/256 at (0x01,0x06), active=[U:5, S:1, L:5], weight=125.42 (prob=2^-125.42), S-box quartet hits=6/256, verified=true
  [Boomerang/BCT]   PRESENT-16 (1+1r) -> max_BCT=16 weight=8.00 prob=3.906e-3 quartets=4096/4096 verified=true
    PRESENT-16 (1+1=2r) Boomerang BCT MILP (HiGHS): max_bct=16/16 at (0x1,0x5), weight=8.00, quartets=4096/4096, verified=true
  [Rotational-XOR]  ChaCha Quarter-Round (RFC 8439) (1r, rot=1) -> pred=0.01978 empirical=19/4096 (0.00464) verified=true
  ```
- **Proposed General Fix:** Use the real byte-level ShiftRows+MixColumns MILP (`build_aes_word_milp`-style) separately for $E_0$ and $E_1$ coupled through BCT switch indicators; align `ToySpn16` round count (`upper + 1 + lower` or no extra `s_var`) and model actual nibble-level bit-transpose diffusion; and warn or flag `verified=false` when `empirical_prob` deviates from `predicted_prob` by more than a statistical tolerance (e.g., $>5\sigma$).

---

### `R3-TRG-10` — `compute_ddt` / `compute_lat` / `compute_algebraic_degree` silently drop output bits `>= log2(len)` (reporting impossible `max_ddt = 0`), and `audit_sbox` passes 100%-linear 2-/3-bit S-boxes on `max_lat`
- **Class:** `SOUND-FP`, `SOUND-FN` · **Severity:** `HIGH` · **Status:** **Confirmed (CLI)**
- **Location:**
  - `compiler/crates/proofoven-cryptanalysis/src/symmetric_trails.rs:92-95` (`if dy < n { row[dy] += 1; }`)
  - `compiler/crates/proofoven-cryptanalysis/src/symmetric_trails.rs:115-117, 214` (output masks `beta` and ANF bits capped at `n` / `bits = log2(n)`)
  - `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:4404-4412` (`lat_limit = 1 << ((bits + 1) / 2)` equals $N/2$ for `bits` $\in \{2, 3\}$)
- **Observed vs. Expected & Ground Truth:**
  - For any $m$-to-$k$-bit S-box (`len = 2^m`, `k > m`), every DDT row sums to $2^m$, so $\max \mathrm{DDT} \ge 2$ is a mathematical theorem.
  - Because `compute_ddt` silently discards every transition with `dy >= n`, `compute_lat` only iterates output masks `beta < n`, and `compute_algebraic_degree` only iterates output bits `0..m`:
    1. On linear `SHIFT4` ($S(x) = x \ll 4$, length 16, exact ground truth `max_ddt = 16`, `max_lat = 8`, `degree = 1`), ProofOven reports **`max_ddt = 0, max_lat = 8, degree = 0`** and emits **no** differential-uniformity warning!
    2. On `LEAK_HI4` ($S(x) = (x \ll 4) \mid \text{PRESENT}[x]$, whose upper 4 bits output the plaintext $x$ verbatim, exact ground truth `max_ddt = 4`, `max_lat = 8`, nonlinearity `0`), ProofOven reports **`max_ddt = 0, max_lat = 4, degree = 3`**, passing both DDT and LAT checks!
    3. On 2-bit and 3-bit identity S-boxes (`ID2 = [0..4]`, `ID3 = [0..8]`), `lat_limit = 1 << ((bits + 1) / 2)` equals `2` and `4` ($= N/2$, 100% linear!), so `audit_sbox` emits **no** linear-bias warning!
- **Minimal Repro & Verbatim Outputs:**
  - `SHIFT4` via `.oven` (`oven --format plain attack shift4_sym.oven --pillar sym`):
    ```text
    User-Declared S-Box Analysis (1)
      S-Box      : Shift4 (4-bit, 16 entries, bijective=false)
      Metrics    : max_DDT=0  ·  max_LAT=8  ·  max_BCT=0  ·  alg_degree=0
    ```
  - `LEAK_HI4` via `--target` (`oven --format plain attack --target sbox_leak_hi4.json`):
    ```text
    Target  target[0]  (custom_sbox)
      ⚠ [W_SYM_WEAK_SBOX] S-box `LEAK_HI4` is not bijective (not a permutation over 4-bit words)
    Bounds : target[0]: 16 entries, 4 bits; max_ddt=0, max_lat=4, max_bct=0, degree=3
    ```
  - `ID3` via `--target` (`sbox_id3.json`): emits only `max_DDT=8 > 4` and **no** linear-bias warning despite `max_lat = 4 = N/2` (0 nonlinearity).
- **Control:** Standard square bijective S-boxes (`AES`, `PRESENT`, `ASCON`, `SKINNY`, `ID8`) match exact Python ground truth on all metrics (`AES`: `max_ddt=4, max_lat=16, max_bct=6, deg=7`; `PRESENT`: `4, 4, 16, 3`; `ASCON`: `8, 8, 16, 2`; `ID8`: `256, 128, 256, 1`).
- **Proposed General Fix:** Derive `out_bits = max(bits, bit_width(max(sbox)))` (up to 8) in `compute_ddt`, `compute_lat`, and `compute_algebraic_degree` (or explicitly validate `sbox[x] < n` for square $m \times m$ S-boxes and size tables to `1 << out_bits` for $m \times k$ S-boxes); tighten `lat_limit` for `bits <= 3` to `< N/2` (e.g., `2` for 3-bit, `0` or warn always-affine for 2-bit).

---

### `R3-TRG-11` — Hardcoded round shortcuts & broken multi-byte concrete check in `DivisionCipher::Aes`, `ImpossibleDiffCipher::Feistel`, and `CustomSpn`
- **Class:** `SOUND-FN`, `HARDCODED` · **Severity:** `MED` · **Status:** `(read-only)` / Python-verified
- **Location:**
  - `compiler/crates/proofoven-cryptanalysis/src/symmetric_trails.rs:2224` (`Feistel`: `let impossible_found = rounds == 5;`)
  - `compiler/crates/proofoven-cryptanalysis/src/symmetric_trails.rs:2428-2437` (`CustomSpn`: concrete check only tests `sbox[x] == sbox[x ^ 1]`)
  - `compiler/crates/proofoven-cryptanalysis/src/symmetric_trails.rs:3566, 3585-3595` (`DivisionCipher::Aes`: hardcoded `max_integral_rounds = 3` and coupled `pt[0..active_bytes] = x`)
  - `compiler/crates/proofoven-cryptanalysis/src/symmetric_trails.rs:3863-3912` (`DivisionCipher::CustomSpn`: ignores linear layer, assumes `state_bits = bits * 4`)
- **Observed vs. Expected & Ground Truth:**
  1. `DivisionCipher::Aes { rounds: 3, active_bytes }` hardcodes `let max_integral_rounds = 3;` for all `active_bytes in 1..=4` (missing the textbook 4-round AES integral distinguisher when `active_bytes == 4`). Furthermore, its concrete check (`lines 3585-3595`) sets `pt[0] = pt[1] = ... = pt[active_bytes-1] = x` over 256 plaintexts instead of an independent $2^{8 \cdot \text{active\_bytes}}$ multiset. Exact Python execution of `aes_encrypt_reduced_rounds` confirms `xor_zero = True` for `active_bytes = 1`, and **`xor_zero = False` for `active_bytes = 2` and `active_bytes = 4`**, causing `DivisionCipher::Aes { rounds: 3, active_bytes: 2 }` to fail its own verification (`verified = false`)!
  2. `ImpossibleDiffCipher::Feistel` hardcodes `let impossible_found = rounds == 5;`, silently reporting `impossible_found = false` for 2-round and 3-round bijective Feistel where `(a, 0) -/-> (0, a)` is 100% impossible (`L_2 = a != 0` and `L_3 = b != 0`, `concrete_hits = 0/256`).
  3. `ImpossibleDiffCipher::CustomSpn` never simulates an SPN cipher in its concrete verification branch (`lines 2428-2437`), only checking `sbox[x] == sbox[x ^ 1]` (already checked by `validate_bijective_sbox`).
- **Proposed General Fix:** Derive `max_integral_rounds` for `DivisionCipher::Aes` from `active_bytes` (4 rounds for `active_bytes == 4`), restrict the 256-plaintext concrete check to `active_bytes == 1` (or run exact $2^{16}$ for `active_bytes == 2` without coupling bytes), and compute Feistel impossible differentials by forward/backward truncated state propagation rather than `rounds == 5`.

---

### `R3-TRG-12` — Unbounded `p_bits` shift DoS, `custom_s_box` vs `custom_sbox` schema drift, `TargetAuditReport::verdict()` inconsistency, and missed `gcd(c1, n)` factor in common-modulus attack
- **Class:** `ROBUSTNESS`, `DRIFT`, `SOUND-FN` · **Severity:** `MED` · **Status:** **Confirmed (CLI)**
- **Location:**
  - `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:169` vs `181, 4377` (`#[serde(rename_all = "snake_case")] CustomSBox` -> `"custom_s_box"` vs `"custom_sbox"`)
  - `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:598-611` vs `4614-4621` (`TargetAuditReport::has_policy_warning` checks only `W_KEY_*`, ignoring `W_SYM_WEAK_SBOX`)
  - `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:2035-2065, 2497-2530` (missing `p_bits <= 4096` guard present in `partial_d_*` at lines 1001/1054)
  - `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:3172-3228` (`audit_common_modulus` skips when `mod_inv(&c1, &n)` fails instead of emitting `BRK-RSA-GCD` for `1 < gcd(c1, n) < n`)
- **Minimal Repros & Verbatim Outputs:**
  1. `edge_rsa_huge_partial_p.json` (`n = 143, partial_p_msb: {bits: 1, value: "1", p_bits: 1000000}`): `BigInt::one() << 999999` causes **>5 s hang (`TIMEOUT`)** (and OOM at larger `p_bits`), whereas `partial_d_msb` with `p_bits: 1000000` finishes cleanly in <1 ms because line 1001 caps `total_bits <= 4096`.
  2. `{"kind": "custom_sbox", ...}` (matching `target_kind: "custom_sbox"` emitted by `oven attack`!):
     ```text
     error: target JSON: unknown variant `custom_sbox`, expected one of ..., `custom_s_box`
     ```
  3. `t11_common_mod_gcd_factor.json` ($n = 1000003 \cdot 1000033$, $m = 7p$, $e_1 = 17, e_2 = 65537$):
     ```text
     Target  common_mod_gcd_c  (rsa_common_modulus)
       … RSA common modulus — ciphertext not invertible for negative Bezout exponent
     EXIT=0
     ```
     (Misses trivial factor `gcd(c1, n) = p`.)
- **Proposed General Fix:** Cap `p_bits <= 4096` in `partial_p_*` and `partial_dp_*`/`partial_dq_*`; add `#[serde(rename = "custom_sbox", alias = "custom_s_box")]` on `ConcreteTarget::CustomSBox`; include `W_SYM_*` in `TargetAuditReport::has_policy_warning()`; and check `gcd(c1, n)` / `gcd(c2, n)` when `modpow_signed` encounters a non-invertible ciphertext.

---

## 3. Verification Matrix: Attack Families & S-Box / Symmetric Trail Analyzers

### 3A. `targeted.rs` Attack Family & Edge-Input Matrix (Live `oven 0.5.1` + Python Ground Truth)

| Attack Family / Component | Test Case(s) Run Live | Result | Assessment |
|---|---|---|---|
| RSA Trial division & even / `gcd(n,e)` | Small factors, even `n`, `gcd(n,e)>1` | `BRK-RSA-GCD` (`rc=5`) | **Clean** |
| RSA Fermat close-prime | Close 1024-bit & 40-bit primes | `BRK-RSA-GCD` (`rc=5`) | **Clean** |
| RSA Wiener (`d < N^{0.25}`) | Small `d` (`delta = 0.22`) | `BRK-RSA-WIENER` (`rc=5`) | **Clean** (Boneh–Durfee `0.25..0.292` already logged as `R2-SLV-01`) |
| RSA Pollard `p-1` / Williams `p+1` | 125-bit `n`, 1000-smooth `p-1` | `BRK-RSA-POLLARD-PM1` (`rc=5`) | **Clean** |
| RSA Pollard `rho` / ECM / CFRAC / SQUFOF | 59-bit, 79-bit, 105-bit `n` | `BRK-RSA-CFRAC` / `POLLARD-RHO` / `ECM` (`rc=5`) | **Clean** (ROCA cap already logged as `R2-SLV-04`) |
| RSA Franklin–Reiter related-message | 512-bit `n`, `e=3`, known `delta` | `BRK-RSA-FRANKLIN-REITER` (`rc=5`) | **Clean** |
| RSA Bellcore CRT fault | 512-bit `n`, faulty sig + message | `BRK-RSA-BELLCORE` (`rc=5`) | **Clean** |
| RSA Coppersmith `partial_p_msb` / `partial_p_lsb` | 512-bit `n`, 80 & 40 unknown bits | `BRK-RSA-COPPERSMITH` (`rc=5`) | **Clean** (except unbounded `p_bits` DoS — `R3-TRG-12`) |
| RSA Coppersmith `partial_dp_msb` / `lsb` (`e=3`) | 512-bit `n`, 40 & 60 unknown bits | `BRK-RSA-CRT-EXPONENT-LEAK` (`rc=5`) | **Clean** (except unbounded `p_bits` DoS — `R3-TRG-12`) |
| RSA Stereotyped prefix & small-`e` root | 512-bit `n`, `e=3`, pre-shifted prefix & `m^3 < n` | `BRK-RSA-STEREOTYPED` / `COPPERSMITH` (`rc=5`) | **Clean** |
| RSA `partial_d_msb` | 255-bit `n`, 6 unknown bits (`d mod phi` vs `d mod lcm`) | `mod phi`: `rc=5`; `mod lcm`: **MISSED (`rc=4`)** | **BUG (`R3-TRG-07`)** |
| RSA CRT key validation & `--select-key` | Valid `(p=11,q=13,e=7)`; healthy 2049-bit full CRT; `e=1`; `n=-2^3072`; `gcd(e,lcm)!=1` | False `BRK-RSA-CRT`; rejects valid full-CRT; selects `n=-2^3072` & `e=1` | **BUG (`R3-TRG-01`, `R3-TRG-04`, `R3-TRG-05`)** |
| RSA Håstad broadcast (unpadded) | `e=3`, 3 coprime moduli | `BRK-RSA-HASTAD` (`rc=5`) | **Clean** |
| RSA Håstad broadcast (linear-padded) | `e=3`, 3 × 256-bit moduli, 8–128-bit `m`; 4-pair with duplicate | 3-pair **MISSED (`rc=0`)**; 4-pair distinct `rc=5`; dup skipped | **BUG (`R3-TRG-06`)** |
| RSA Common Modulus | Coprime `e1,e2` vs `gcd(c1,n) > 1` | Coprime `rc=5`; `gcd(c1,n) > 1` skipped (`rc=0`) | **Clean** on coprime / **MED (`R3-TRG-12`)** |
| RSA Batch-GCD (`rsa_moduli` & cross-target) | Pair `[p1*p2, p1*p3]`, triangle `[p1*p2, p2*p3, p3*p1]`, dup, poison `1` | Pair `rc=5`; triangle/dup/poison **MISSED (`rc=0`)** | **BUG (`R3-TRG-02`)** |
| DLP (BSGS / Pohlig–Hellman / Pollard-rho) | Smooth 43-bit auto vs explicit `order=p-1`; `p=15`; order-5 subgroup; `order_bound=0` | Auto & `ob=0` `rc=5`; explicit `p-1`, `p=15`, order-5 **MISSED (`rc=0`)** | **BUG (`R3-TRG-08`)** |
| ECDSA HNP (MSB/LSB biased nonces) | 64-bit `q`, 8-bit MSB non-zero `leaked_value` | `BRK-ECDSA-HNP` exact `sk` (`rc=5`) | **Clean** |
| ECDSA/Schnorr Nonce Reuse | P-256 raw reuse; P-256 low-S reuse (±`public_key`); Schnorr reuse | Raw `rc=5`; low-S w/ pk **MISSED (`rc=0`)**; low-S/Schnorr w/o pk **WRONG `sk` (`verified=true`)** | **BUG (`R3-TRG-03`)** |
| Small-LWE | 6×4 `q=101` small secret `s=[1,-1,2,0]` | `BRK-LWE-LATTICE` exact `s` (`rc=5`) | **Clean** on small secret (uniform secret already `R2-SLV-03`) |
| Edge-input crash/panic resilience (32 cases) | `0`, `1`, negative moduli, empty arrays, ragged matrices, `s=0`, unknown curve | **0 panics/crashes**; 1 timeout (`p_bits=1000000`); invalid inputs fail open (`rc=0`) | **No panics** (`R3-TRG-01`, `R3-TRG-12`) |

### 3B. `symmetric_trails.rs` S-Box & Trail Ground-Truth Matrix

| Analyzer / S-Box | Python Exact Ground Truth | ProofOven Output | Assessment |
|---|---|---|---|
| `AES_SBOX` (8-bit, 256) | `bij=T, max_ddt=4, max_lat=16 (NL=112), max_bct=6, deg=7` | `bij=true, max_ddt=4, max_lat=16, max_bct=6, deg=7` | **Clean (Exact)** |
| `PRESENT_SBOX` (4-bit, 16) | `bij=T, max_ddt=4, max_lat=4 (NL=4), max_bct=16, deg=3` | `bij=true, max_ddt=4, max_lat=4, max_bct=16, deg=3` | **Clean (Exact)** |
| `ASCON_SBOX` (5-bit, 32) | `bij=T, max_ddt=8, max_lat=8 (NL=8), max_bct=16, deg=2` | `bij=true, max_ddt=8, max_lat=8, max_bct=16, deg=2` | **Clean (Exact)** |
| `ID8` (8-bit identity) & `NONBIJ` (all-0) | `ID8: 256,128,256,1`; `NONBIJ: 16,8,0,0` | Exact match + `W_SYM_WEAK_SBOX` (`rc=4`) | **Clean (Exact)** |
| `SHIFT4` (`x << 4`) & `LEAK_HI4` (`(x<<4)\|PRESENT[x]`) | `SHIFT4: ddt=16,lat=8,deg=1`; `LEAK_HI4: ddt=4,lat=8,deg=3` | `SHIFT4: ddt=0,lat=8,deg=0`; `LEAK_HI4: ddt=0,lat=4,deg=3` | **BUG (`R3-TRG-10`)** |
| `ID2` / `ID3` (2-bit / 3-bit identity) | 100% linear (`max_lat = N/2`, `NL = 0`) | Passes `max_lat <= lat_limit` (no LAT warning) | **BUG (`R3-TRG-10`)** |
| `EMPTY`/`LEN1`/`LEN2`/`non-pow2` | Rejected / skipped cleanly without panic | Skipped cleanly (`rc=0`, 0 panics) | **No panics** |
| SPECK-32/64 cipher & Lipmaa–Moriai | Official NSA 22r KAT `(0xa868, 0x42f2)` | Exact match (`True`) | **Clean** |
| `rx_add_prob` DP (Ashur–Liu) | Exact 6-bit brute-force enumeration (`max_err`) | `max_err = 0.00e+00` | **Clean (Exact)** |
| Ascon 2r/3r active S-box lower bound | Exact `p_L` weight check: 2r $\ge 4$, 3r $\ge 7$ | `build_ascon_active_sbox_milp`: 2r=4, 3r=7 | **Clean** |
| AES 4r Impossible Diff | Biham–Keller 4r (no final MC): 12 contradictions at R2 | `found=true, 12 positions, concrete=0/2048` | **Clean** (modulo `DEEP-SLV-09` LRAT) |
| Feistel Impossible Diff | 2r, 3r, 5r `(a,0)-/->(0,a)` impossible (`0/256`) | Hardcoded `rounds == 5` (misses 2r/3r) | **BUG (`R3-TRG-11`)** |
| AES & `ToySpn16` Boomerang/BCT MILP | 3r AES $\ge 9$ S-boxes; 2r `PRESENT-16` prob `1.0` | AES outputs impossible 11-S-box 5r (`verified=true`); `PRESENT-16` 256× off | **BUG (`R3-TRG-09`)** |
| ChaCha 1r QR Rotational-XOR | Empirical 100k trials: `0.006840` | Naive `da_rot^4 = 0.019775` (2.9×–4.3× overestimate) | **BUG (`R3-TRG-09`)** |
| Division Property (`AES`, `PRESENT`, `Ascon`) | `PRESENT` 1-nib: 1–4r `xor=0`, 5r `!=0`; `AES` 3r coupled `ab=2,4`: `xor!=0` | `PRESENT` exact; `AES` hardcoded `max=3` & broken `ab>=2` check | **Clean** on PRESENT/Ascon; **BUG (`R3-TRG-11`)** on AES |
