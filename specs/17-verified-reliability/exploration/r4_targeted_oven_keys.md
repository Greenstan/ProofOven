# Round-4 Convergence Exploration #3: Target Extraction, Key Parsing, Witness Gating & Classical Oracles

- **Scope (4 unaudited `proofoven-cryptanalysis` files, ~3,071 LOC):**
  - `compiler/crates/proofoven-cryptanalysis/src/targeted_oven.rs` (1,302 LOC) — target extraction from `target.json`, `.oven` AST/eval globals/scenarios/S-boxes, and `.oventrace.jsonl` traces
  - `compiler/crates/proofoven-cryptanalysis/src/targeted_keys.rs` (535 LOC) — pure-Rust PEM/DER/X.509/PKCS#1/PKCS#8/OpenSSH RSA key decoding
  - `compiler/crates/proofoven-cryptanalysis/src/witness.rs` (485 LOC) — `AttackWitness`, `witness_refutes_claim`, `EpistemicHorizonReceipt`
  - `compiler/crates/proofoven-cryptanalysis/src/classical.rs` (749 LOC) — standalone Caesar/Vigenère/Substitution/Feistel/ECB oracle solvers
- **Binary & Oracles:** Prebuilt `compiler/target/release/oven --format plain` (`oven 0.5.1`) + independent Python 3 ground-truth verification. Zero `cargo build` / `cargo test` / `lake build` invocations; zero edits outside this report.
- **Deduplication:** Cross-checked against `specs/17-verified-reliability/reports/gate-G-A.md` (§4), `specs/17-verified-reliability/exploration/deep_cryptanalysis_aux.md` (`DEEP-AUX-01`..`16`), and `specs/17-verified-reliability/exploration/r3_targeted_trails.md` (`R3-TRG-01`..`12`). Excludes `DEEP-AUX-03` (`bake.rs` `KEY_RECOVERY_REFUTED_NOTIONS` omitting `IND_EAV`), `R3-TRG-01` (`targeted.rs` accepting `n <= 1 || e <= 1`), `R3-TRG-03` (low-S `k2 = q - k1` nonce reuse in `targeted.rs`), and `R3-TRG-05` (`BRK-RSA-D-LEAK` on supplied private keys). All 9 findings below (`R4-CA-01`..`R4-CA-09`) are new and distinct.

---

## 1. Summary Table (`R4-CA-01` .. `R4-CA-09`)

| ID | Class (§6 Rubric) | Severity | One-Line Summary | Status |
|---|---|---|---|---|
| `R4-CA-01` | `ROBUSTNESS`, `PANIC` | **HIGH** | `targeted_keys.rs` `parse_openssh_private_rsa` checks `p * q == n` without `p > 1 && q > 1`, crashing `oven` (`exit 101`, divide-by-zero panic) on `p = 1, q = n`. | **Confirmed (CLI)** |
| `R4-CA-02` | `SOUND-FP`, `INCOMPLETE-SILENT` | **HIGH** | `targeted_oven.rs` `targets_from_views_and_trace` auto-guesses `leaked_msb_bits` even when `--param leaked_lsb_bits=<k>` is set (aborting HNP with `Checked: 0`, `rc=0`), and `samples_by_key.or_insert` drops `leaked_value` whenever a public `(r, s, z)` event precedes the side-channel record. | **Confirmed (CLI)** |
| `R4-CA-03` | `UNVERIFIED-WITNESS`, `MAPPING-WRONG`, `SOUND-FP` | **HIGH** | `targeted_oven.rs` `infer_curve_order` ignores explicit `curve_order_q`/`q` fields and `secp256k1` in trace records, silently substituting P-256's order and emitting fabricated wrong private keys marked `reexecuted_verified=true` (`rc=5`). | **Confirmed (CLI)** |
| `R4-CA-04` | `INCOMPLETE-SILENT`, `SOUND-FP` | **HIGH** | `targeted_oven.rs` inferred `.oven` maps silently drop 14 RSA attack fields (Bellcore fault, Franklin-Reiter, Coppersmith prefix/short-pad, `partial_d`/`dp`/`dq`, `primes`), drop `{ moduli: [...] }` despite matching `looks_like_structured_target`, and skip `extract_from_sboxes` / `else if` scalar targets whenever any global target exists. | **Confirmed (CLI)** |
| `R4-CA-05` | `NAME-BASED`, `SOUND-FN` | **HIGH** | `witness.rs` `parse_claim_profile` tokenizes target function/scheme identifiers inside `claim_text`, so renaming `CleanFeistel_enc` → `IndCcaFeistel_enc` (claiming `PRP` under `CPA`) or `FooMac` → `PrivacyMac` (claiming `EUF_CMA`) flips `oven bake` to `🔥 BURNT` (`rc=5`). | **Confirmed (CLI)** |
| `R4-CA-06` | `MAPPING-WRONG`, `SOUND-FN`, `SOUND-FP` | **HIGH** | `witness.rs` `witness_refutes_claim` lets pure `Distinguisher` (`BRK-21`) burn `OW_CPA` (`rc=5`, confirmed live), ignores `passive_only_threat` for `ActiveProtocol`, blocks `PassiveTranscript` on confidentiality claims, fails open on `threat.invalid`, and omits `reexecuted_verified`. | **Confirmed (CLI)** / `(read-only)` |
| `R4-CA-07` | `NAME-BASED`, `SOUND-FN`, `INCOMPLETE-SILENT` | **MED** | `targeted_oven.rs` top-level scalar fallback treats unrelated `const N = 15; const e = 3` as an RSA key (burning non-RSA files with `BRK-RSA-GCD`, `rc=5`), and `scan_named_map` splits `:` inside nested maps before `=`, corrupting `partial_p_msb = { bits: ... }` in traces. | **Confirmed (CLI)** |
| `R4-CA-08` | `INCOMPLETE-SILENT`, `SOUND-FN`, `SOUND-FP` | **MED** | `targeted_keys.rs` `parse_rsa_private_key_der` accepts RFC 8017 `version=1` multi-prime keys while silently dropping `otherPrimeInfos` (false `BRK-RSA-CRT`) and omits `n <= 1 \|\| e <= 1`; `parse_pem_rsa` silently ignores all PEM blocks after #1 (`rc=0` on healthy+broken bundle) and rejects RFC 7468 pre-encapsulation text. | **Confirmed (CLI)** |
| `R4-CA-09` | `ROBUSTNESS`, `DRIFT`, `SOUND-FN` | **MED** | `u8` overflow in `(a * (i as u8) + b) % 26` (`classical.rs:331` and mirrored in `proto_falsify.rs:6133,6163,6397`) panics in debug and wraps mod 256 in release, misclassifying 7/12 valid affine keys (`a in {11,15,17,19,21,23,25}`); `classical.rs:210` overflows `u8` on `b >= 230`; entire `classical.rs` (749 LOC) is dead code from CLI. | **Confirmed (CLI)** / `(read-only)` |

**Totals:** `0 CRITICAL`, `6 HIGH`, `3 MED`, `0 LOW` (9 distinct findings; all 9 backed by live `oven 0.5.1` reproduction on their primary or mirrored paths).

---

## 2. Detailed Findings (§6 Rubric)

---

### `R4-CA-01` — `parse_openssh_private_rsa` panics with divide-by-zero (`exit 101`) when `p = 1` or `q = 1`

- **Class:** `ROBUSTNESS`, `PANIC` · **Severity:** `HIGH` · **Status:** **Confirmed (CLI)**
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/targeted_keys.rs:458-466`
```rust
    if n <= BigInt::from(1) || e <= BigInt::from(1) || &p * &q != n {
        return Err("invalid OpenSSH RSA private key parameters".to_string());
    }
    let mut key = RsaKeyTarget::public(n, e);
    key.d = Some(d_exp.clone());
    key.p = Some(p.clone());
    key.q = Some(q.clone());
    key.dp = Some(mod_norm_big(&d_exp, &(&p - BigInt::one())));
    key.dq = Some(mod_norm_big(&d_exp, &(&q - BigInt::one())));
```
- **Observed vs. Expected & Ground Truth:** A malformed `openssh-key-v1` RSA private key with `n = 15, e = 3, d = 1, iqmp = 1, p = 1, q = 15` satisfies `n > 1`, `e > 1`, and `p * q == n`, bypassing line 458. Line 465 then computes `d_exp % (p - 1) = d_exp % 0`, crashing the compiler with an unhandled Rust panic (`exit 101`) instead of returning `Err("invalid OpenSSH RSA private key parameters")`. The symmetric case `p = n, q = 1` panics on line 466.
- **Minimal Repro & Verbatim Output:**
  Generate an unencrypted `-----BEGIN OPENSSH PRIVATE KEY-----` blob (`openssh-key-v1\0`, cipher `"none"`, kdf `"none"`, 1 key, matching checkints, `ssh-rsa`, `n=15, e=3, d=1, iqmp=1, p=1, q=15`) and run:
  ```bash
  compiler/target/release/oven --format plain attack --target crash_ssh_priv.key
  ```
  ```text
  thread 'main' panicked at .../num-bigint-0.4.8/src/biguint/division.rs:115:9:
  attempt to divide by zero
  EXIT=101
  ```
- **Control:** Setting `p = 3, q = 5` parses cleanly without panic.
- **Family Search:** Checked all `%` / `mod_norm_big` sites in `targeted_keys.rs`; lines 465–466 are the only unchecked modular reductions. Also checked `trim_mpint` (lines 354–360): negative RFC 4251 `mpint`s (MSB set without leading `0x00`) are silently reinterpreted as positive rather than rejected.
- **Proposed General Fix:** Guard `p <= BigInt::one() || q <= BigInt::one()` at line 458 before computing `dp`/`dq`, and reject negative SSH `mpint`s (`!bytes.is_empty() && bytes[0] & 0x80 != 0`).

---

### `R4-CA-02` — Trace ECDSA extraction breaks `--param leaked_lsb_bits` via unconditional MSB auto-guess and drops `leaked_value` when public `(r, s, z)` precedes side-channel record

- **Class:** `SOUND-FP`, `INCOMPLETE-SILENT` · **Severity:** `HIGH` · **Status:** **Confirmed (CLI)**
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/targeted_oven.rs:1100-1134`
```rust
    for text in &texts {
        for smp in samples_from_text(text) {
            let key = (smp.r.to_string(), smp.s.to_string(), smp.z.to_string());
            samples_by_key.entry(key).or_insert(smp);
        }
    }
    ...
    let leaked_msb_bits = params
        .get("leaked_msb_bits")
        .and_then(|s| s.trim().parse::<usize>().ok())
        .or_else(|| {
            // Trivial hint: if every sample has a leaked value, guess width from max bit-length.
            ...
        });
    let leaked_lsb_bits = params
        .get("leaked_lsb_bits")
        .and_then(|s| s.trim().parse::<usize>().ok());
```
- **Observed vs. Expected & Ground Truth:**
  1. When a user audits an LSB-leaking ECDSA trace with `--from-trace trace_lsb.jsonl --param leaked_lsb_bits=8`, `params.get("leaked_msb_bits")` is `None`, so `.or_else(...)` **still executes** and auto-populates `leaked_msb_bits = Some(8)` alongside `leaked_lsb_bits = Some(8)`. `audit_hnp` then refuses to run because both MSB and LSB leak widths are set (`Checked: 0 attack class(es)`), returning `NO ATTACK FOUND WITHIN MODEL` (`exit 0`) on a completely breakable 45-sample P-256 LSB HNP trace.
  2. When a trace records a public signature emission `{ r, s, z }` (e.g., `send` event, `leaked_value: None`) before a side-channel or coin snapshot `{ r, s, z, leak: <msb> }` for the same signature, `samples_by_key.entry(key).or_insert(smp)` retains the first entry with `leaked_value: None` and silently discards the leaked nonce bits, causing HNP to fail (`NO ATTACK FOUND`, `exit 0`).
  3. Even for MSB leaks without `--param`, inferring width from `max(v.bits())` underestimates `L` whenever all samples happen to have a leading zero bit (shifting by `q_bits - max_bits` instead of `q_bits - L`), and fails entirely when all leaked MSBs are `0` (standard zero-MSB HNP).
- **Minimal Repro & Verbatim Output:**
  1. **LSB leak trace (45 P-256 signatures, 8 LSBs leaked in `leak`):**
     ```bash
     compiler/target/release/oven --format plain attack --from-trace trace_lsb.jsonl --param leaked_lsb_bits=8
     ```
     ```text
     == ProofOven Targeted Cryptanalysis [NO ATTACK FOUND WITHIN MODEL [0ms]] ==
     Result  NO ATTACK FOUND WITHIN MODEL
     Target  trace_ecdsa  (ecdsa_hnp)
       … ECDSA/Schnorr HNP — specify only one of leaked_msb_bits / leaked_lsb_bits
     Epistemic Horizon Receipt
       Status : NO ATTACK FOUND WITHIN MODEL
       Bounds : trace_ecdsa: curve order bits = 256, samples = 45
       Checked: 0 attack class(es)
     EXIT=0
     ```
     **Control:** The identical 45 samples passed via `target.json` with `"leaked_lsb_bits": 8` recover exact `sk=0x23b8c1e9392457de3eb13b9046685257bdd640fb06671ad11c80317fa3b1799d` (`[BRK-ECDSA-HNP]`, `EXIT=5`).
  2. **Public-first vs leak-first trace (45 P-256 signatures, 8 MSBs leaked):**
     - `pub_first.jsonl` (`send {r,s,z}` then `leak {r,s,z,leak}`): `Result NO ATTACK FOUND WITHIN MODEL` (`EXIT=0`).
     - **Control** `leak_first.jsonl` (same 90 events in reverse pair order): `✗ [BRK-ECDSA-HNP] ECDSA/Schnorr biased-nonce HNP recovered secret` (`EXIT=5`).
- **Family Search:** Checked `ecdsa_hnp_from_map` (lines 243–282); `.oven` map extraction does not auto-guess `leaked_msb_bits` or deduplicate by `(r, s, z)`, so this is specific to `targets_from_views_and_trace`.
- **Proposed General Fix:** (1) Never auto-guess `leaked_msb_bits` when `leaked_lsb_bits.is_some()` (and prefer explicit width metadata over `max_bits` heuristics). (2) When deduplicating `samples_by_key`, merge `leaked_value`: if the existing entry has `None` and the incoming entry has `Some(v)`, upgrade it.

---

### `R4-CA-03` — `infer_curve_order` ignores explicit `curve_order_q`/`q` and `secp256k1` in traces, emitting fabricated wrong private keys marked `reexecuted_verified=true`

- **Class:** `UNVERIFIED-WITNESS`, `MAPPING-WRONG`, `SOUND-FP` · **Severity:** `HIGH` · **Status:** **Confirmed (CLI)**
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/targeted_oven.rs:1072-1091, 1138-1142`
```rust
fn infer_curve_order(texts: &[String], params: &BTreeMap<String, String>) -> BigInt {
    if let Some(raw) = params.get("curve_order_q").or_else(|| params.get("q"))... {
        return raw;
    }
    for t in texts {
        let lower = t.to_ascii_lowercase();
        if lower.contains("p256") || lower.contains("secp256r1") || lower.contains("p-256") {
            return proofoven_eval::stdlib::crypto::ec_order_for_curve("P256");
        }
        if lower.contains("ristretto255") || lower.contains("ed25519") { ... }
        if lower.contains("bls12") { ... }
    }
    proofoven_eval::stdlib::crypto::ec_order_for_curve("P256")
}
```
- **Observed vs. Expected & Ground Truth:** A `secp256k1` nonce-reuse trace explicitly containing both `"secp256k1"` and `curve_order_q: 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141` is ignored by `infer_curve_order`, which neither parses `curve_order_q`/`q` from the trace maps nor recognizes `secp256k1`, and silently falls back to P-256's order (`0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551`). Because `targets_from_views_and_trace` also hardcodes `public_key: None` (line 1138), `audit_hnp` solves the linear system modulo P-256's order and emits a **mathematically wrong secret key** labeled `reexecuted_verified=true` (`exit 5`). For biased-nonce HNP on `secp256k1` or custom-order curves, the wrong modulus causes silent `NO ATTACK FOUND` (`exit 0`).
- **Minimal Repro & Verbatim Output:**
  Two `secp256k1` signatures reusing nonce `k` with true secret key `d = 0xdeadbeefcafebabe1234567890abcdef1234567890abcdef1234567890abcdef`, each trace line carrying `secp256k1 { curve_order_q: 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141, r: ..., s: ..., z: ... }`:
  ```bash
  compiler/target/release/oven --format plain attack --from-trace secp256k1_reuse.jsonl
  ```
  ```text
  == ProofOven Targeted Cryptanalysis [ATTACK FOUND & VERIFIED [3ms]] ==
  Result  ATTACK FOUND & RE-EXECUTED WITHIN MODEL
  Target  trace_ecdsa  (ecdsa_hnp)
    ✗ [BRK-ECDSA-HNP] ECDSA/Schnorr nonce reuse recovered secret for target `trace_ecdsa`
  Verified Attack Witnesses (1)
    #1 [BRK-ECDSA-HNP | KeyRecovery] target=`trace_ecdsa` (reexecuted_verified=true)
       recovered: sk=0x4f55bdf474ce5da891cc60948b5b56e977cbf9b7436eac9b258491a2cb429631
  EXIT=5
  ```
  (Ground truth: `sk = 0xdeadbeefcafebabe1234567890abcdef1234567890abcdef1234567890abcdef != 0x4f55bdf4...`; verified `s1 != k^-1 (z1 + r*sk_reported) mod q_secp256k1`.)
- **Control:** Passing `--param curve_order_q=0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141` recovers the true `d = 0xdeadbeef...`.
- **Proposed General Fix:** Extract explicit `curve_order_q`/`q` and `public_key` directly from parsed trace maps; recognize `secp256k1`, `p384`, `p521`, and `bn254` in `infer_curve_order`; and return an explicit error or warning instead of silently defaulting an unknown curve order to P-256.

---

### `R4-CA-04` — Inferred `.oven` maps silently drop 14 RSA attack fields and `rsa_moduli`, and global targets shadow `sbox` / `else if` scalar targets

- **Class:** `INCOMPLETE-SILENT`, `SOUND-FP` · **Severity:** `HIGH` · **Status:** **Confirmed (CLI)**
- **Location:**
  - `compiler/crates/proofoven-cryptanalysis/src/targeted_oven.rs:465-541` (inferred `target_from_value` branches)
  - `compiler/crates/proofoven-cryptanalysis/src/targeted_oven.rs:601-647` (`looks_like_structured_target` & `collect_from_globals`)
  - `compiler/crates/proofoven-cryptanalysis/src/targeted_oven.rs:784-788` (`extract_targets_from_oven`)
- **Observed vs. Expected & Ground Truth:**
  1. When an `.oven` map omits `kind: "rsa_key"` (the inferred `{ n, e, ... }` path at lines 465–480), `target_from_value` copies only `n, e, c, p, q, d, dp, dq, qinv, partial_p_msb, partial_p_lsb` and **silently drops 14 RSA attack fields**: `primes`/`factors`, `partial_d_msb`/`lsb`, `partial_dp_msb`/`lsb`, `partial_dq_msb`/`lsb`, `faulty_signature`/`faulty_s`, `signature`/`s`, `message`/`m`, `related_c`/`c2`, `related_delta`/`delta`, `pad_bits`, `message_prefix`/`prefix`, and `message_prefix_shift`/`prefix_shift`. A 2049-bit RSA target carrying a textbook Bellcore CRT fault (`faulty_signature`, `message`) is silently audited as a public-only key and reports `NO ATTACK FOUND WITHIN MODEL` (`exit 0`).
  2. `looks_like_structured_target` (line 606) explicitly matches `(has("moduli") && m.len() <= 3)`, yet `target_from_value` has **no inferred branch** for `RsaModuli` (nor `RsaBroadcast` or `RsaCommonModulus`), so `{ moduli: [p*q, p*r] }` is silently discarded.
  3. `extract_targets_from_oven` (line 785) calls `extract_from_sboxes(&session)` only `if extraction.targets.is_empty()`. An `.oven` file declaring a healthy 2049-bit RSA constant alongside a broken linear `sbox LinearBox` skips S-box auditing completely (`NO ATTACK FOUND`, `exit 0`). Similarly, `collect_from_globals` gates scalar targets behind `if out.is_empty()` and chains `rsa_*` / `dlog_*` / `rsa_moduli` with `else if`, silently dropping secondary targets.
- **Minimal Repro & Verbatim Output:**
  1. **Bellcore fault without vs with `kind: "rsa_key"`:**
     ```oven
     level L1
     const bellcore = { n: "<2049-bit n>", e: 65537, faulty_signature: "<s_fault>", message: "0xdeadbeefcafebabe" }
     ```
     - Without `kind`: `oven --format plain attack --target inferred_bc.oven` → `Result NO ATTACK FOUND WITHIN MODEL` (`EXIT=0`).
     - **Control** (adding `kind: "rsa_key"`): `✗ [BRK-RSA-BELLCORE] RSA factors recovered for target bellcore via Bellcore CRT fault attack` (`EXIT=5`).
  2. **Inferred `rsa_moduli` `{ moduli: [p*q, p*r] }`:**
     - Without `kind`: `error: no concrete Mode-B target found` (`EXIT=1`).
     - **Control** (adding `kind: "rsa_moduli"`): `✗ [BRK-RSA-GCD] Shared RSA factor recovered` (`EXIT=5`).
  3. **Healthy RSA global shadowing broken `sbox LinearBox(x: Byte) -> Byte = [0..15]`:**
     - `oven --format plain attack --target shadow_sbox.oven` → `Result NO ATTACK FOUND WITHIN MODEL` (`EXIT=0`).
     - **Control** (`--target sbox:LinearBox`): `⚠ [W_SYM_WEAK_SBOX] max_DDT=16 > 4`, `max_LAT=8 > 4` (`EXIT=4`).
- **Proposed General Fix:** Factor RSA field extraction into a single shared helper used by both explicit and inferred `target_from_value` paths (and trace extraction); add inferred branches for `RsaModuli`, `RsaBroadcast`, and `RsaCommonModulus`; and always append `extract_from_sboxes(&session)` and independent scalar target groups instead of gating on `is_empty()` / `else if`.

---

### `R4-CA-05` — `witness.rs` `parse_claim_profile` tokenizes scheme/function names inside `claim_text`, flipping security notions and falsely burning valid claims

- **Class:** `NAME-BASED`, `SOUND-FN` · **Severity:** `HIGH` · **Status:** **Confirmed (CLI)**
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/witness.rs:165-220`
```rust
fn parse_claim_profile(claim_text: &str) -> ClaimProfile {
    ...
    let tokens = proofoven_ir::assumptions::assumption_tokens(claim_text);
    ...
        "ind" | "indist" => match next {
            "cca" | "cca1" | "cca2" => p.ind_cca = true,
            ...
        },
        "secrecy" | "privacy" | "confidential" | ... => p.conf_word = true,
        "unforgeability" | ... | "auth" | ... | "sig" | "mac" | "cma" => p.auth_word = true,
```
- **Observed vs. Expected & Ground Truth:** `parse_claim_profile` runs `assumption_tokens` over the entire `claim_text` string — including the target function/scheme identifier (e.g., `PRP(IndCcaFeistel_enc)` or `EUF_CMA(PrivacyMac)`). Because `assumption_tokens` splits CamelCase and underscores into lowercase words:
  1. A 3-round Luby–Rackoff Feistel cipher (which is a valid CPA-PRP, only broken under CCA by `BRK-21-CCA`) claiming `PRP(IndCcaFeistel_enc)` under `threat chosen-plaintext adversary (CPA, PPT)` produces tokens `["prp", "ind", "cca", "feistel", "enc"]`, setting `p.ind_cca = true`. `witness_refutes_claim` therefore treats the CPA-PRP claim as an IND-CCA claim and **burns it (`🔥 BURNT [BRK-21-CCA]`, `exit 5`)**.
  2. A 2-round Feistel function claiming `EUF_CMA(PrivacyMac)` (authentication-only) produces tokens `["euf", "cma", "privacy", "mac"]`, setting `p.conf_word = true` and burning the authentication claim with a confidentiality distinguisher (`🔥 BURNT [BRK-21]`, `exit 5`).
  3. Symmetrically, naming a confidentiality scheme `AuthCipher`/`SigCipher`/`ProtocolEnc` sets `p.auth_word = true`.
- **Minimal Repro & Verbatim Output:**
  ```oven
  level L1
  fn IndCcaFeistel_enc(l: Bits(64), r: Bits(64), F) -> (Bits(64), Bits(64)):
    for i in 0..3:
      (l, r) = (r, l xor F(r, i))
    return (l, r)
  fn IndCcaFeistel_dec(l: Bits(64), r: Bits(64), F) -> (Bits(64), Bits(64)):
    for i in 0..3:
      let k = 2 - i
      (l, r) = (r xor F(l, k), l)
    return (l, r)
  theorem prp_only
    threat chosen-plaintext adversary (CPA, PPT)
    claim: PRP(IndCcaFeistel_enc)
  proof:
    admit
  ```
  - `oven --format plain bake --no-lean exp_IndCcaFeistel.oven`:
    ```text
    == ProofOven Bake — Burnt Forensics [🔥 BURNT [135ms]] ==
    Verdict  🔥 BURNT  (1 verified witness(es) · 134.9ms)
    Defect #1 · [BRK-21-CCA] Distinguisher · target `IndCcaFeistel_enc` · ✓ VERIFIED (re-executed)
    EXIT=5
    ```
  - **Control** (renaming ONLY `IndCcaFeistel` → `CleanFeistel`): `Stage 2 (L1 Falsifier): 0 verified attack witnesses found`, `EXIT=4` (only due to `admit`).
  - Second pair: `EUF_CMA(PrivacyMac)` → `🔥 BURNT [BRK-21]` (`EXIT=5`) vs `EUF_CMA(FooMac)` → `0 verified attack witnesses found` (`EXIT=4`).
- **Proposed General Fix:** Parse the structured AST claim (`ClaimKind::SchemeNotion { notion, .. }`, `App { func, args }`, `Equiv { lhs, rhs }`) rather than tokenizing raw `claim_text`, inspecting only the notion/predicate position and never target identifier arguments.

---

### `R4-CA-06` — `witness_refutes_claim` lets pure `Distinguisher` burn `OW_CPA`, ignores `passive_only_threat` for `ActiveProtocol`, blocks `PassiveTranscript` on confidentiality claims, and omits `reexecuted_verified`

- **Class:** `MAPPING-WRONG`, `SOUND-FN`, `SOUND-FP` · **Severity:** `HIGH` · **Status:** **Confirmed (CLI)** (`OW_CPA`) / `(read-only)` (remaining branches)
- **Location:**
  - `compiler/crates/proofoven-cryptanalysis/src/witness.rs:130, 145, 310-312, 334-340, 372-374`
  - (Echoed in `compiler/crates/proofoven-cli/src/bake.rs:2513`, which also lists `"OW_CPA"` in `CPA_DISTINGUISHER_REFUTED_NOTIONS`.)
```rust
// witness.rs:130, 145, 334-339
fn has_cpa_notion(&self) -> bool { self.ind_cpa || self.prp || self.prf || self.ow_cpa || self.kem_cpa }
...
AttackGoal::MessageRecovery | AttackGoal::Distinguisher => {
    if w.attack_class == "ReductionCounterexample" { true }
    else { has_conf_claim || is_generic_claim || claim.realizes }
}
// witness.rs:372-374
Some(AccessModel::ActiveProtocol) | Some(AccessModel::PassiveTranscript) => {
    has_auth_claim || is_generic_claim || claim.realizes
}
```
- **Observed vs. Expected & Ground Truth:**
  1. **Confirmed live (`OW_CPA` burned by `Distinguisher`):** `witness.rs:300` documents the implication hierarchy `KeyRecovery => MessageRecovery => Distinguisher`. One-wayness (`OW-CPA`) requires inverting a random ciphertext (broken by `KeyRecovery` or `MessageRecovery`), **not** merely distinguishing two chosen ciphertexts (e.g., 2-round Feistel or deterministic AES-ECB is one-way on random blocks despite being CPA-distinguishable). Because `witness.rs` puts `ow_cpa` inside `has_conf()`/`has_cpa_notion()` and lumps `Distinguisher` with `MessageRecovery` (and `bake.rs:2513` puts `"OW_CPA"` in `CPA_DISTINGUISHER_REFUTED_NOTIONS`), a 2-query `BRK-21` `Distinguisher` falsely burns `claim: Feistel2 is OW_CPA` (`🔥 BURNT`, `exit 5`).
  2. **`ActiveProtocol` ignores `passive_only_threat` `(read-only)`:** Line 354 gates `ChosenCiphertext` with `&& !passive_only_threat`, but line 372 omits `!passive_only_threat` for `ActiveProtocol`, allowing an active-adversary attack to refute a `threat: semi-honest` (`passive`) protocol claim.
  3. **`PassiveTranscript` misses confidentiality claims `(read-only)`:** Line 372 requires `has_auth_claim || is_generic_claim || claim.realizes`, so a passive-transcript `KeyRecovery` or `MessageRecovery` witness returns `false` against `IND-CPA`, `IND-CCA`, `IND-EAV`, and `secrecy` claims.
  4. **Fail-open on `threat.invalid` & missing `reexecuted_verified` check `(read-only)`:** Line 311 (`if threat.invalid { return false; }`) silently suppresses even a `CiphertextOnly` key-recovery witness whenever `threat_text` fails `parse_structured_threat`; and `witness_refutes_claim` never verifies `w.reexecuted_verified`.
- **Minimal Repro & Verbatim Output (`OW_CPA`):**
  ```oven
  level L1
  scheme Feistel2:
    fn encrypt(l: Bits(64), r: Bits(64), F) -> (Bits(64), Bits(64)):
      for i in 0..2:
        (l, r) = (r, l xor F(r, i))
      return (l, r)
  theorem feistel2_ow_cpa
    threat chosen-plaintext adversary (CPA, PPT)
    claim: Feistel2 is OW_CPA
  proof:
    admit
  ```
  ```bash
  compiler/target/release/oven --format plain bake --no-lean ow_cpa_feistel2.oven
  ```
  ```text
  == ProofOven Bake — Burnt Forensics [🔥 BURNT [438ms]] ==
  Verdict  🔥 BURNT  (1 verified witness(es) · 437.5ms)
  Defect #1 · [BRK-21] Distinguisher · target `encrypt` · ✓ VERIFIED (re-executed)
    Goal: Distinguisher · Access: ChosenPlaintext · Queries: 2 · Data: 32B
  EXIT=5
  ```
- **Proposed General Fix:** Split `ow_cpa` out of indistinguishability notions so `AttackGoal::Distinguisher` does not refute `OW-CPA` (in both `witness.rs` and `bake.rs:2513`); gate `AccessModel::ActiveProtocol` with `!passive_only_threat`; allow `AccessModel::PassiveTranscript` to refute `has_conf_claim` (when goal matches); and require `w.reexecuted_verified` inside `witness_refutes_claim`.

---

### `R4-CA-07` — Unrelated top-level `N`/`e` constants falsely trigger RSA factoring (`RC=5`), and `scan_named_map` corrupts `=`-separated nested maps in traces

- **Class:** `NAME-BASED`, `SOUND-FN`, `INCOMPLETE-SILENT` · **Severity:** `MED` · **Status:** **Confirmed (CLI)**
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/targeted_oven.rs:631, 955`
```rust
// line 631:
if let (Some(n), Some(e)) = (big("rsa_n").or_else(|| big("N")), big("rsa_e").or_else(|| big("e"))) {
// line 955:
let Some((k, v)) = part.split_once(':').or_else(|| part.split_once('=')) else {
```
- **Observed vs. Expected & Ground Truth:**
  1. Any non-RSA `.oven` file defining generic top-level constants `N` and `e` (common in lattice/LWE dimensions, party counts, or toy arithmetic) is silently extracted by `collect_from_globals` as `ConcreteTarget::RsaKey(n = N, e = e)` and factored, emitting `ATTACK FOUND & RE-EXECUTED WITHIN MODEL` (`exit 5`) under `oven attack --pillar nt` or `--target`.
  2. In `scan_named_map`, `part.split_once(':').or_else(|| part.split_once('='))` unconditionally prioritizes `:` over `=` regardless of nesting depth. On a trace map formatted with `=` containing a nested `:` map — e.g. `{ n = ..., e = 65537, partial_p_msb = { bits: 160, value: ..., p_bits: 257 } }` — `split_once(':')` splits inside `{ bits: ... }`, producing key `"partial_p_msb = { bits"` and silently dropping `partial_p_msb`.
- **Minimal Repro & Verbatim Output:**
  1. Non-RSA `.oven` file (`const N = 15; const e = 3; fn add_noise(x: Int) -> Int: return (x + e) % N`):
     ```bash
     compiler/target/release/oven --format plain attack --pillar nt ne_fp.oven
     ```
     ```text
     == ProofOven Attack [FINDINGS DETECTED [270ms]] ==
     Result  ATTACK FOUND & RE-EXECUTED WITHIN MODEL
     Target  rsa_key  (rsa_key)
       ⚠ [W_KEY_RSA_SMALL] RSA modulus is 4 bits, below policy minimum 2048 bits
       ✗ [BRK-RSA-GCD] RSA public exponent shares factor...
     EXIT=5
     ```
  2. Trace with `=` vs `:` around nested `partial_p_msb`:
     - `eq_nested.jsonl` (`partial_p_msb = { bits: 160, ... }`): `✓ no break found within Wiener / Coppersmith / small-factor / CRT model` (`EXIT=4`, small-modulus warning only).
     - **Control** `colon_nested.jsonl` (`partial_p_msb: { bits: 160, ... }`): `✗ [BRK-RSA-COPPERSMITH] RSA factor recovered for target trace_rsa from partial` (`EXIT=5`).
- **Proposed General Fix:** Require explicit `rsa_n`/`rsa_e` names (remove bare `N`/`e` fallback) in `collect_from_globals`; in `scan_named_map`, split only at the first top-level (`depth == 0`, outside quotes) `:` or `=` character.

---

### `R4-CA-08` — `targeted_keys.rs` drops RFC 8017 `version=1` `otherPrimeInfos` (false `BRK-RSA-CRT`), skips `n <= 1 || e <= 1` on private keys, ignores multi-block PEM keys, and rejects RFC 7468 preambles

- **Class:** `INCOMPLETE-SILENT`, `SOUND-FN`, `SOUND-FP` · **Severity:** `MED` · **Status:** **Confirmed (CLI)**
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/targeted_keys.rs:132-154, 275-298, 484-492`
- **Observed vs. Expected & Ground Truth:**
  1. `parse_rsa_private_key_der` explicitly accepts RFC 8017 multi-prime `version == 1` (`if version != 0 && version != 1`), but never reads the trailing `OtherPrimeInfos` sequence (`key.primes` stays empty). Consequently, `audit_rsa_key` treats a valid 3-prime 2050-bit RSA private key (`n = p * q * r3`) as a 2-prime key and emits a false `[BRK-RSA-CRT] p*q == n failed or factor <= 1` (while never auditing `r3`).
  2. Unlike `parse_rsa_public_key_der` (line 126), `parse_rsa_private_key_der` omits `if n <= 1 || e <= 1`, accepting degenerate PKCS#1 private keys (`n = 0, e = 0` or `n = 2^2048, e = 1`).
  3. `parse_pem_rsa` returns on the first `-----END ` line, silently ignoring all subsequent blocks in PEM bundles / certificate chains: a `.pem` file containing a healthy 2049-bit RSA public key followed by a 4-bit broken key (`n = 15, e = 3`) reports `NO ATTACK FOUND WITHIN MODEL` (`exit 0`).
  4. `parse_rsa_key_text` checks `trimmed.starts_with("-----BEGIN ")`, rejecting valid RFC 7468 PEM files with pre-encapsulation headers (e.g., OpenSSL `Bag Attributes` or `#` comments). (Traditional RFC 1421 `Proc-Type: 4,ENCRYPTED` PKCS#1 PEM keys also fail with `invalid base64 byte 0x3a` instead of the encrypted-key diagnostic.)
- **Minimal Repro & Verbatim Output:**
  1. Valid RFC 8017 `version=1` 3-prime 2050-bit RSA PEM (`n = p * q * r3`):
     ```text
     ✗ [BRK-RSA-CRT] RSA CRT key validation failed for target `multiprime_v1.pem`: p*q == n failed or factor <= 1
     EXIT=5
     ```
  2. Multi-block PEM (healthy 2049-bit RSA public key followed by `n = 15, e = 3`):
     ```text
     Result  NO ATTACK FOUND WITHIN MODEL
     Target  multiblock_healthy_first.pem  (rsa_key)
       ✓ 2049-bit modulus >= 2048 bits
       ✓ no break found within Wiener / Coppersmith / small-factor / CRT model
     EXIT=0
     ```
  3. PEM with `Bag Attributes` preamble:
     ```text
     error: unrecognized key text (expected PEM or OpenSSH ssh-rsa); raw DER decode also failed: ...
     EXIT=1
     ```
- **Proposed General Fix:** Parse `OtherPrimeInfos` into `key.primes` when `version == 1` (or reject `version == 1` explicitly if unsupported); enforce `n > 1 && e > 1` in `parse_rsa_private_key_der`; scan all `-----BEGIN ...-----` blocks in PEM files (allowing RFC 7468 preamble text) and return all extracted keys in `TargetDocument.targets`.

---

### `R4-CA-09` — `u8` arithmetic overflows in affine/Caesar checks (`classical.rs` & mirrored in `proto_falsify.rs`) misclassify 7/12 valid affine keys (`a >= 11`) and panic in debug builds; `classical.rs` is dead code from CLI

- **Class:** `ROBUSTNESS`, `DRIFT`, `SOUND-FN` · **Severity:** `MED` · **Status:** **Confirmed (CLI)** (`proto_falsify.rs` mirror) / `(read-only)` (`classical.rs`)
- **Location:**
  - `compiler/crates/proofoven-cryptanalysis/src/classical.rs:210-211, 331`
  - Mirrored live in `compiler/crates/proofoven-cryptanalysis/src/proto_falsify.rs:6133, 6163, 6397`
```rust
// classical.rs:210-211 (b is arbitrary u8 from enc(probe1)):
let d1: Vec<u8> = ct1.iter().map(|&b| (b + 26 - k) % 26).collect();
// classical.rs:331 and proto_falsify.rs:6133, 6163, 6397:
if (0..26).all(|i| (a * (i as u8) + b) % 26 == table[i]) {
```
- **Observed vs. Expected & Ground Truth:**
  1. In `u8` arithmetic, `a * (i as u8) + b` overflows `u8::MAX` (255) for `i = 25` whenever `a >= 11` (e.g., `11 * 24 = 264`). That affects **7 of the 12 valid invertible affine multipliers mod 26** (`a ∈ {11, 15, 17, 19, 21, 23, 25}`). In debug builds (`cargo test`), this panics with `attempt to multiply with overflow`. In release builds, `u8` wraps modulo 256 (`256 ≡ 22 mod 26`), corrupting the mod-26 remainder. Live in `oven attack`, `enc_aff11` (`(11*x + 5) % 26`) bypasses `BRK-23` (Affine `KnownPlaintext`, keyspace 312) and also bypasses `is_affine_substitution_table`, misclassifying as `BRK-24` (general substitution `ChosenPlaintext`, `26! ~= 2^88` keyspace).
  2. In `classical.rs:210-211` `(read-only)`, `break_caesar_oracle` computes `(b + 26 - k) % 26` in `u8` on raw oracle output bytes; any binary/modern oracle emitting a byte `b >= 230` panics in debug builds.
  3. All 749 LOC of `classical.rs` are unused by `oven` CLI / `run_l1_falsifier` (only unit-tested in `cryptanalysis_tests.rs`), having diverged from `proto_falsify.rs`'s parallel reimplementation.
- **Minimal Repro & Verbatim Output:**
  ```oven
  level L1
  fn enc_aff11(m: List(Z(26))) -> List(Z(26)):
    let out = []
    for x in m:
      out = out + [(11 * x + 5) % 26]
    return out
  ```
  - `oven --format plain attack aff11.oven`:
    ```text
    Defect #1 · [BRK-24] KeyRecovery · target `enc_aff11` · ✓ VERIFIED (re-executed)
      Summary: Monoalphabetic substitution cipher `enc_aff11` broken via chosen-plaintext table recovery...
      Goal: KeyRecovery · Access: ChosenPlaintext · Queries: 7 · Data: 127B
    ```
  - **Control** (`11` → `3` in `aff3.oven`):
    ```text
    Defect #1 · [BRK-23] KeyRecovery · target `enc_aff3` · ✓ VERIFIED (re-executed)
      Summary: Affine cipher `enc_aff3` broken by chosen/known-plaintext recovery: recovered ct = 3*pt + 5 (mod 26)...
      Goal: KeyRecovery · Access: KnownPlaintext · Queries: 5 · Data: 69B · Secret: a=3, b=5
    ```
- **Proposed General Fix:** Widen arithmetic to `u16` (`(((a as u16) * (i as u16) + (b as u16)) % 26) as u8` and `((b as u16) + 26 - (k as u16)) % 26`) in both `classical.rs` and `proto_falsify.rs` (and guard `ct1.iter().all(|&b| b < 26)` before raw-mode Caesar decryption). Consolidate or deprecate the duplicate dead `classical.rs` oracles.

---

## 3. Clean Invariants & Convergence Assessment per File

| File | LOC | New Findings | Clean Invariants Verified | Convergence Assessment |
|---|---:|---:|---|---|
| `targeted_oven.rs` | 1,302 | 4 (`R4-CA-02`, `03`, `04`, `07`) | `kind_param_keys` matches `apply_target_params` 1-to-1 across all 8 target kinds; `apply_params_multi` properly rejects ambiguous/unknown `--param` keys; `balanced_brace_end` / `unquote_field` slice only on ASCII `{`/`}`/`"`/`'` boundaries (UTF-8 safe); `BigInt` hex literals in `.oven` decode cleanly; `parse_trace_jsonl` rejects malformed JSON/missing required fields cleanly. | **Converged.** Extraction gaps stem from three clear root causes: duplicated field mapping between explicit/inferred/trace paths, ad-hoc regex-less trace parsing (`scan_named_map`/`infer_curve_order`/`leaked_msb_bits`), and name-based `N`/`e` fallback. |
| `targeted_keys.rs` | 535 | 2 (`R4-CA-01`, `08`) | `Der::read_tlv` bounds-checks all lengths safely (`n <= 4`, `pos + len <= data.len()` on 64-bit); `Der::read_integer` rejects empty and negative DER integers; SPKI/PKCS#8 explicitly reject EC (`id-ecPublicKey`) and Ed25519 OIDs; encrypted PKCS#8 (`ENCRYPTED` label) and encrypted OpenSSH (`cipher != "none" || kdf != "none"`) return explicit errors; OpenSSH private key field order (`n, e, d, iqmp, p, q`) matches OpenSSH `sshkey.c`. | **Converged.** Pure-Rust ASN.1/SSH parser is compact and otherwise memory-safe; fixing `p <= 1 || q <= 1`, `OtherPrimeInfos`, `n <= 1 || e <= 1`, and multi-PEM/preamble handling closes the module. |
| `witness.rs` | 485 | 2 (`R4-CA-05`, `06`) | `measured_advantage_dominates` properly rejects `None`, `NaN`, `inf`, `<= 0.0`, and advantages `<= bound + bound*1e-9`; `AccessModel::StaticAudit` and `None` are always rejected from burning claims; `EpistemicHorizonReceipt` priority order (`verified > inconclusive > suspected > no_attack`) is consistent. | **Converged.** Remaining defects are concentrated in `parse_claim_profile` (string-tokenizing identifiers) and `witness_refutes_claim` (notion/access matrix edge cases). |
| `classical.rs` | 749 | 1 (`R4-CA-09`) | `caesar_encrypt`/`decrypt`, `vigenere_encrypt`/`decrypt`, `eval_feistel`, `chi_squared_english` (empty -> `INFINITY`, all `ENGLISH_FREQ[i] > 0`), `distinguish_feistel_cpa`, `distinguish_feistel_cca` (both swap and no-swap 3-round Luby–Rackoff algebra verified exact), and `distinguish_ecb_mode` are mathematically sound and panic-free. | **Converged.** Module is clean aside from the `u8` overflow bugs (shared with `proto_falsify.rs`) and being dead code from CLI. |

**Overall Convergence Verdict:** These final four `proofoven-cryptanalysis` modules contain **zero new `CRITICAL` bugs** and **6 `HIGH` / 3 `MED`** well-localized engineering and soundness-gating defects, all reproducible end-to-end. Together with Rounds 1–3, the `proofoven-cryptanalysis` crate has reached **Phase A exploration convergence**.
