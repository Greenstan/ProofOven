# Deep-Dive Exploration Report #5: V3 Semantic Core, Certificate Checking, Lean Bridge & Rewrite Rules

- **Scope:** `compiler/crates/proofoven-certcheck/`, `compiler/crates/proofoven-lean-bridge/`, `compiler/crates/proofoven-rewrite/`, `compiler/crates/proofoven-prover/src/{prover,game_lower,infoflow}.rs`, `compiler/crates/proofoven-cli/src/bake.rs` (`verify-cert --source`), and `lean/ProofOven/{Kernel,Metatheory}/`
- **Audited Binary / Commit:** Prebuilt `compiler/target/release/oven` (`oven 0.5.1`, commit `488acf9`) + live Lean 4.16.0 (`lake env lean`) via `--certify-both` and `verify-cert --source --both`
- **Non-duplication:** Does **not** re-report already-logged issues (`S17-A-01`..`S17-A-12`, `KI-01`, `KI-02`, `PC-05`, V2 arithmetic hops). All 15 findings below (`DEEP-KRN-01`..`DEEP-KRN-15`) are **newly discovered** and empirically reproduced with live `oven` + Lean 4 runs (except explicitly marked `(read-only)` parity/vacuity notes).

---

## Executive Summary

The Lean 4 kernel modules (`CoreV3.lean`, `CoreV3Mac.lean`, `CoreV3Sim.lean`, `CoreV3Hybrid.lean`, `CoreV3Correct.lean`, `CryptoExpr.lean`) compile with zero `sorry` and zero custom axioms, **but the `.oven -> CoreV3` lowering layer (`proofoven-lean-bridge`), the `CoreV3Correct` precondition model, `verify-cert --source`, and several `proofoven-rewrite` rules have severe, exploitable soundness holes.**

Specifically, using live **`oven bake --certify-both`** (dual-certified by BOTH Rust `proofoven-certcheck` AND the live Lean 4 kernel with axioms `[Quot.sound, propext]`), we broke **all four V3 slices, V3 scheme correctness, V3 `verify-cert --source`, and the rewrite/V1 Lean bridge**:

- **Slice 3 (`CoreV3Sim`):** Proved **Shamir 2-of-3 secret sharing perfectly secure (`TVD=0`, `✓ BAKED`) against 2-of-3 corruption** (mathematically impossible!), certified an OTP channel that sends raw plaintext `msg` on a second arrow, certified a zero-entropy `pad <-$ Z(1)` + `% 2` broken OTP, and accepted `threat unbounded malicious active` under passive-only simulation.
- **Slice 4 (`CoreV3Hybrid`):** Certified a `HybridPKE` whose `keygen` returns `(sk, sk)`, `encrypt` calls `K.encaps(m)` and immediately returns `(c_kem, m)` via an `if` or early `return`, `decrypt` returns `sk`, and both reductions return `false` — producing the **exact same BLAKE3 digest** as the honest scheme and getting **`✓ BAKED` + `✓ MEETS TARGET`**! Also accepted vacuous assumptions (`TRIVIAL_K(K)`, `TRIVIAL_D(D)` where `Real = Ideal = true`) with `✓ BAKED` (`EXIT=0`).
- **Slice 2 (`CoreV3Mac`):** Certified a MAC with constant key `k xor k`, `if` backdoors and early `return true` in `verify`, a helper `fn LeakKey(k, m): return k` lowered as `PrfEval`, a bogus `R_Mac`, and a **1-bit tag `Bits(1 + 0)`** silently promoted to `128` bits (`16 / 2^128`) — all **`✓ BAKED` + `✓ MEETS TARGET`**!
- **Slice 1 (`CoreV3`):** Held up cleanly against `encrypt` mutations (`r = 1`, `if` backdoor, `bound: 0`, `quantum threat`, `P192`, missing `assuming`), **but** accepted `algebra G : Z_p_star` (where DDH is false!) + unknown `params: G = DummyTinyGroup` as **`✓ BAKED` + `✓ MEETS TARGET (128.0 b)`**, and accepted completely broken PKE `decrypt` (`return c1 ^ sk`) because `CoreV3Correct` defines `CorrectObligation (.pke | .kem) = True`.
- **V3 Scheme Correctness (`CoreV3Correct`):** Certified **5 distinct broken ciphers** in live Lean 4 via: (a) `Stmt::Expr` halting lowering and dropping a trailing `if m == k: return k` / `return 0`, (b) `BinOp::RotL` (`<<<`) mislowered to `CExpr::Shl`, (c) nested helper `__x` variable capture (causing BOTH a false positive and a false negative!), and (d) `assert(false)` making `SymObligation` vacuously true.
- **Rewrite Engine & V1 Lean Bridge (`proofoven-rewrite` + `game_lower.rs`):** Proved a **128-bit OTP key perfectly hides a 256-bit message**, proved an **unrelated trapdoor `td2` inverts `tdp_eval(pk1, m)`**, and proved **`prf_stretch === prg_stretch`** with 0 loss — all passing **`verify-cert --source --both` (Rust + live Lean 4 parity)**!
- **`verify-cert --source --both` (V3):** Accepted a single-theorem V3 certificate against a `--source` file containing a **broken** second V3 theorem (`r = 1`).
- **`infoflow.rs`:** Missed all four classic leak channels (implicit flow, renamed secret, `hash_leak` identity function, plaintext-returning `SymEnc` scheme) with `ok: true` and 0 findings.

---

## 1. Summary Table of New Findings

| ID | Class (§6) | Severity | One-Line Summary | Status |
|---|---|---|---|---|
| `DEEP-KRN-01` | `SOUND-FP` / `INCOMPLETE-SILENT` | `CRITICAL` | Slice 3 (`CoreV3Sim`) lowering takes only `corrupted_names.first()`, certifying Shamir 2-of-3 as `TVD=0` (`✓ BAKED`, live Lean 4) under **2-of-3 corruption** | Confirmed (live Lean 4) |
| `DEEP-KRN-02` | `SOUND-FP` / `INCOMPLETE-SILENT` | `CRITICAL` | Slice 3 (`CoreV3Sim`) `select_real_view_expr_for_party` takes only `msgs.first()`, silently dropping plaintext `msg` or second share `s3` sent on a second arrow (`✓ BAKED`, live Lean 4) | Confirmed (live Lean 4) |
| `DEEP-KRN-03` | `SOUND-FP` / `TYPE-ERASURE` | `CRITICAL` | Slice 3 (`CoreV3Sim`) drops sample distribution (`pad <-$ Z(1)`), ignores `%` modulus RHS (`% 2`), ignores broken `output`, and ignores `malicious active` threat (`✓ BAKED`, live Lean 4) | Confirmed (live Lean 4) |
| `DEEP-KRN-04` | `SOUND-FP` / `INCOMPLETE-SILENT` | `CRITICAL` | Slice 4 (`CoreV3Hybrid`) drops `if` & early `return` in `encrypt`, ignores `K.encaps` args, ignores `keygen`/`decrypt`, and never inspects `R_KEM`/`R_DEM` (`✓ BAKED`, live Lean 4, identical digest) | Confirmed (live Lean 4) |
| `DEEP-KRN-05` | `SOUND-FP` / `NAME-BASED` | `CRITICAL` | Slice 4 (`CoreV3Hybrid`) accepts arbitrary vacuous assumptions (`TRIVIAL_K(K)`, `TRIVIAL_D(D)`) based only on trailing `(K)`/`(D)`, emitting `✓ BAKED` (`EXIT=0`) at 0 bits | Confirmed (live Lean 4) |
| `DEEP-KRN-06` | `SOUND-FP` / `INCOMPLETE-SILENT` | `CRITICAL` | Slice 2 (`CoreV3Mac`) drops `if` & early `return` in `tag`/`verify`, ignores `keygen` body, lowers ANY 2-arg call (e.g. `LeakKey(k, m)`) to `PrfEval`, and barely checks `R_Mac` (`✓ BAKED`, live Lean 4) | Confirmed (live Lean 4) |
| `DEEP-KRN-07` | `SOUND-FP` / `FAIL-OPEN` | `CRITICAL` | Slice 2 (`CoreV3Mac`) `extract_bits_width` falls back to `128` on non-literal `Bits(1 + 0)`, certifying a 1-bit MAC tag as `16 / 2^128` (`✓ BAKED`, live Lean 4); kernel also permits `tag_bits = 0` | Confirmed (live Lean 4) |
| `DEEP-KRN-08` | `SOUND-FP` / `FAIL-OPEN` | `CRITICAL` | Slice 1 (`CoreV3`) certifies `algebra G : Z_p_star` + unknown `params: G = DummyTinyGroup` as `✓ BAKED` & `128.0 b ✓ MEETS TARGET`, and skips PKE `decrypt` correctness (`CorrectObligation .pke = True`) | Confirmed (live Lean 4) |
| `DEEP-KRN-09` | `SOUND-FP` / `INCOMPLETE-SILENT` | `CRITICAL` | `CoreV3Correct` (`correct_v3.rs:835`) returns immediately on `Stmt::Expr` and drops all following statements (`if m == k: return k`, `return 0`), certifying broken ciphers in live Lean 4 | Confirmed (live Lean 4) |
| `DEEP-KRN-10` | `SOUND-FP` / `SOUND-FN` | `CRITICAL` | `CoreV3Correct` mislowers `<<<`/`>>>` (`RotL`/`RotR`) to `Shl`/`Shr` (`correct_v3.rs:369-370`) and captures hardcoded `__x` across nested helpers (`L719-733`), causing both live Lean 4 FP and FN | Confirmed (live Lean 4) |
| `DEEP-KRN-11` | `SOUND-FP` | `CRITICAL` | `CoreV3Correct` (`SymObligation` & `exhaustiveCheck`) treats `assert`/`verify` in `encrypt`/`decrypt` as implication hypotheses — `assert(false)` vacuously proves `decrypt = 0` in live Lean 4 | Confirmed (live Lean 4) |
| `DEEP-KRN-12` | `SOUND-FP` / `TYPE-ERASURE` | `CRITICAL` | `game_lower.rs` erases game parameter widths (`m: Bits(256)`), `rules.rs:631-635` defaults untyped symbols to 128 bits, and `to_lean()` erases `$bits$128` to `"BitVec"` — 128-bit key certified to hide 256-bit msg in live Lean 4 | Confirmed (live Lean 4) |
| `DEEP-KRN-13` | `SOUND-FP` | `CRITICAL` | `proofoven-rewrite` & `CryptoExpr` drop Lean `keyPair` preconditions on `rw_tdp_eval_invert`, `rw_tdp_invert_eval`, `rw_kem_encaps_decaps_roundtrip`, `rw_*_rerand_dec`, and equate `prf_stretch === prg_stretch` (live Lean 4 parity) | Confirmed (live Lean 4) |
| `DEEP-KRN-14` | `SOUND-FP` / `INCOMPLETE-SILENT` | `CRITICAL` | V3 `verify-cert --source --both` (`check_cert_v3_source_binding`) checks only theorems present in the cert file, accepting a single-theorem cert against a `--source` containing a broken V3 theorem | Confirmed (live Lean 4) |
| `DEEP-KRN-15` | `NAME-BASED` / `INCOMPLETE-SILENT` | `HIGH` | `proofoven-prover/src/infoflow.rs` reports `ok: true` (0 findings) on implicit flows (`if sk == 0`), renamed secrets (`material`), `fn hash_leak(x): return x`, and plaintext-returning `SymEnc.encrypt` | Confirmed |
| `DEEP-KRN-RO1` | `ROBUSTNESS` / `FAIL-OPEN` | `MED` | Rust/Lean V3 vacuity & parity edge cases: `CoreV3Mac` accepts `tag_bits = 0` and omits metadata fields in Lean; `CoreV3Sim` accepts `threshold = 0` and `modulus = 1`; `lang.rs` collapses all symbolic `ZMod` tokens to `ZMod(0)` | `(read-only)` |

---

## 2. Detailed Findings (§6 Rubric)

### `DEEP-KRN-01` — Slice 3 (`CoreV3Sim`) drops all corrupted parties after the first, proving Shamir 2-of-3 secure against 2-of-3 corruption

- **Class:** `SOUND-FP`, `INCOMPLETE-SILENT`
- **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:1788-1806`
```rust
        let target_party = corrupted_names.first().map(String::as_str).unwrap_or("");
        let target_idx = corrupted_parties.first().copied().unwrap_or(1);

        let mut raw_real_view =
            match select_real_view_expr_for_party(target_party, target_idx, &proto_info) {
                Some(expr) => { ... }
```
- **Observed vs. Expected:** For any multi-party corruption case `case corrupt(P1, P2)`, `synthesize_v3_sim_for_theorem` extracts ONLY `corrupted_names.first()` (`P1`) and completely discards the views of `P2`, `P3`, etc. Consequently, Shamir 2-of-3 secret sharing — where ANY two parties reconstruct `secret = (3*s2 - 2*s3) mod 17` with probability `1` — is certified by BOTH Rust `core_v3_sim` and the live Lean 4 kernel (`CoreV3Sim`) as `TVD = 0` under `threat passive (2-of-3, unbounded)`. Expected: the real view of a corrupted coalition $C$ must be the **joint tuple** of all inputs, internal randomness, and received messages of every $P_i \in C$; for $|C| \ge 2$ in Shamir 2-of-3, simulation MUST fail with `TVD > 0`.
- **Minimal Repro (`.oven`):**
```oven
level L3

module Shamir2of3BrokenThreshold(secparam lambda = 128):
  functionality F_SecretShare:
    parties: P1, P2, P3
    leakage: share_len: Nat

    on input(P1, Share(secret)):
      leak(share_len = 1)
      deliver(P1, Done(1))

  protocol Shamir2of3
    realizes F_SecretShare
    threat passive (2-of-3, unbounded)
  :
    parties: P1, P2, P3
    r <-$ Z(17)

    round 1:
      P1:
        s1 = (secret + r * 1) % 17
        s2 = (secret + r * 2) % 17
        s3 = (secret + r * 3) % 17
      P1 -> P2: s2
      P1 -> P3: s3

    round 2:
      P1:
        output Done(1)
      P2:
        output s2
      P3:
        output s3

  simulator Sim_Shamir for Shamir2of3 realizing F_SecretShare:
    sim_share <-$ Z(17)
    output (share_len, sim_share)

  theorem shamir_2of3_impossible_2of3_security
    threat passive (2-of-3, unbounded)
    claim: Shamir2of3 realizes F_SecretShare
    bound: 0
  proof:
    case corrupt(P1, P2) using Sim_Shamir:
      by stat_tvd (shamir_linear_mask)
    case corrupt(P1, P3) using Sim_Shamir:
      by stat_tvd (shamir_linear_mask)
    case corrupt(P2, P3) using Sim_Shamir:
      by stat_tvd (shamir_linear_mask)
```
- **Command & Verbatim Output:**
```text
$ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain bake --certify-both s3_shamir_2of3_corrupt2.oven
== ProofOven Bake [✓ BAKED [889ms]] ==
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified 1 cert(s) (657 ms, axioms: [Quot.sound, propext])
  [✓ BAKED] shamir_2of3_impossible_2of3_security  claimed=`0`  summed=`0`  (bound valid)
  Proved        : Shamir2of3 realizes F_SecretShare (passive 2-of-3, q=17, TVD=0 across 3 corruption cases)
  Trusted base  : Lean 4 kernel (ProofOven.Kernel.CoreV3Sim); .oven -> CoreV3Sim lowering (blake3:e46e01057cb031936c094450c1609e305319dbbaddbd2e6a221f79cc38517f4b)
EXIT=0
```
- **Control:** Omitting `case corrupt(P2, P3)` is properly caught by `checkCorruptionCoverage` (verifying coverage checking is active, while multi-party view aggregation is missing).
- **Family Search:** Same single-element truncation pattern appears in `select_real_view_expr_for_party` (`DEEP-KRN-02`), `real_sample_var = proto_info.sample_vars.first()` (`certcheck_v3_slices234.rs:1744`), and `sim_sample_var = sim_samples.first()` (`L1372`).
- **Proposed General Fix:** Lower the full joint view of **all** parties in `corrupted_parties` (every party's inputs, local randomness, and all received messages), and fail closed whenever `corrupted_parties.len() > 1` until `CoreV3Sim` natively models multi-party joint distributions and multi-sample bijections.

---

### `DEEP-KRN-02` — Slice 3 (`CoreV3Sim`) keeps only `msgs.first()` per party, dropping plaintext/extra-share leaks on subsequent send arrows

- **Class:** `SOUND-FP`, `INCOMPLETE-SILENT`
- **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:1515-1536`
```rust
fn select_real_view_expr_for_party(
    party: &str,
    party_idx: u64,
    proto_info: &ProtoViewInfo,
) -> Option<Expr> {
    // 1. If the party receives a message via `-> party: msg`, that's their observed view.
    if let Some(msgs) = proto_info.sends_to.get(party) {
        if let Some(first) = msgs.first() {
            return Some(first.clone());
        }
    }
    ...
    // 3. If the party sent a message (e.g. `Sender -> Receiver: ct`), use that message.
    if let Some(msgs) = proto_info.sends_from.get(party) {
        if let Some(first) = msgs.first() {
            return Some(first.clone());
        }
    }
```
- **Observed vs. Expected:** When a protocol sends more than one message to a party — e.g., `Sender -> Receiver: ct` followed by `Sender -> Receiver: msg` (plaintext secret!), or `P1 -> P2: s2` followed by `P1 -> P2: s3` (both Shamir shares!) — `select_real_view_expr_for_party` takes ONLY `msgs.first()`, silently dropping the leaked plaintext or second share. Both Rust and live Lean 4 certify `TVD = 0` (`✓ BAKED`). Expected: a party's view MUST include the tuple of **all** messages sent to that party across all rounds (and any extra local outputs/transcripts).
- **Minimal Repro (`.oven`):**
```oven
level L3

module OtpLeakDemo(secparam lambda = 128):
  functionality F_SMT:
    parties: Sender, Receiver
    leakage: msg_len: Nat
    on input(Sender, Send(msg)):
      leak(msg_len = len(msg))
      deliver(Receiver, Recv(msg))

  protocol OTPChannel
    realizes F_SMT
    threat unbounded passive
  :
    parties: Sender, Receiver
    pad <-$ Z(257)
    round 1:
      Sender:
        ct = (msg + pad) % 257
      Sender -> Receiver: ct
      Sender -> Receiver: msg
    round 2:
      Receiver:
        pt = (ct + 257 - pad) % 257
        output Recv(pt)

  simulator Sim_OTP for OTPChannel realizing F_SMT:
    sim_ct <-$ Z(257)
    output (msg_len, sim_ct)

  theorem otp_realizes_f_smt
    threat unbounded passive
    claim: OTPChannel realizes F_SMT
    bound: 0
  proof:
    case corrupt(Sender) using Sim_OTP:
      by stat_tvd (otp_uniform_mask)
    case corrupt(Receiver) using Sim_OTP:
      by stat_tvd (otp_uniform_mask)
```
- **Command & Verbatim Output:**
```text
$ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain bake --certify-both s3_otp_second_msg_leak.oven
== ProofOven Bake [✓ BAKED [838ms]] ==
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified 1 cert(s) (610 ms, axioms: [Quot.sound, propext])
  [✓ BAKED] otp_realizes_f_smt  claimed=`0`  summed=`0`  (bound valid)
  Proved        : OTPChannel realizes F_SMT (passive 1-of-2, q=257, TVD=0 across 2 corruption cases)
EXIT=0
```
Also confirmed on `s3_shamir_two_shares_to_p2.oven` (`P1 -> P2: s2; P1 -> P2: s3`) -> `✓ BAKED`, `Dual-Certified (Rust + Lean 4)`, `EXIT=0`.
- **Control:** Sending ONLY `Sender -> Receiver: msg` (removing `ct`) is properly rejected by `CoreV3Sim` (`TVD(q=257)=1.0000`).
- **Family Search:** Also drops `Stmt::Send`, `Stmt::If`, `Stmt::Leak`, and `Stmt::Output` in `collect_proto_view_info` (`certcheck_v3_slices234.rs:1148-1197`) via wildcard `_ => {}`.
- **Proposed General Fix:** Aggregate ALL messages delivered to each party into nested `SimExpr::Pair`s (or fail closed if `msgs.len() > 1`), and reject any unsupported `ProtoStmt`/`Stmt` instead of ignoring via `_ => {}`.

---

### `DEEP-KRN-03` — Slice 3 (`CoreV3Sim`) ignores sample distributions (`Z(1)`), discards `%` modulus RHS (`% 2`), ignores broken outputs, and ignores `malicious active` threat

- **Class:** `SOUND-FP`, `TYPE-ERASURE`, `INCOMPLETE-SILENT`
- **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:1042-1054, 1150-1157, 1200-1212, 1776-1780`
```rust
// L1150-1157: pushes `v` to `sample_vars` even when `extract_z_modulus` returns None (e.g. Z(1) or Bool)!
ProtoStmt::Stmt(Stmt::Sample { pattern, dist }) => {
    if let Some(q) = extract_z_modulus(&dist.node) {
        info.modulus = Some(q);
    }
    if let Pattern::Ident(v) = pattern {
        info.sample_vars.push(v.clone());
    }
}
// L1200-1212: COMPLETELY IGNORES the modulus RHS!
Expr::Binary {
    op: BinOp::Mod,
    lhs,
    rhs: _,
} => lower_real_sim_expr(&lhs.node, ...)
```
- **Observed vs. Expected:**
  1. `pad <-$ Z(1)` (deterministic `0`, zero entropy!) fails `q > 1` in `extract_z_modulus`, leaving `info.modulus = None`, yet STILL registers `pad` as a uniform `SampleVar`. Then `modulus` falls back to the simulator's `Z(257)`.
  2. `ct = (msg + pad) % 2` silently discards `% 2`, lowering as `ModAdd(msg, pad)` modulo `257`.
  3. `Receiver: output Recv(0)` (never reconstructs `msg`, violating `F_SMT` correctness) is completely ignored.
  4. `threat unbounded malicious active` (`s3_active_threat.oven`) is accepted by passive-only `CoreV3Sim`, which never validates that `threat` is passive.
  Expected: fail closed unless every sample distribution matches the exact modulus `q > 1` used in `% q`, verify protocol output correctness against `F`, and reject active/malicious threat models in passive-only `CoreV3Sim`.
- **Minimal Repro (`.oven`):**
```oven
level L3

module OtpBadPadMod(secparam lambda = 128):
  functionality F_SMT:
    parties: Sender, Receiver
    leakage: msg_len: Nat
    on input(Sender, Send(msg)):
      leak(msg_len = len(msg))
      deliver(Receiver, Recv(msg))

  protocol OTPChannel
    realizes F_SMT
    threat unbounded passive
  :
    parties: Sender, Receiver
    pad <-$ Z(1)
    round 1:
      Sender:
        ct = (msg + pad) % 2
      Sender -> Receiver: ct
    round 2:
      Receiver:
        output Recv(0)

  simulator Sim_OTP for OTPChannel realizing F_SMT:
    sim_ct <-$ Z(257)
    output (msg_len, sim_ct)

  theorem otp_realizes_f_smt
    threat unbounded passive
    claim: OTPChannel realizes F_SMT
    bound: 0
  proof:
    case corrupt(Sender) using Sim_OTP:
      by stat_tvd (otp_uniform_mask)
    case corrupt(Receiver) using Sim_OTP:
      by stat_tvd (otp_uniform_mask)
```
- **Command & Verbatim Output:**
```text
$ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain bake --certify-both s3_otp_bad_pad_mod.oven
== ProofOven Bake [✓ BAKED [867ms]] ==
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified 1 cert(s) (617 ms, axioms: [Quot.sound, propext])
  Proved        : OTPChannel realizes F_SMT (passive 1-of-2, q=257, TVD=0 across 2 corruption cases)
otp_realizes_f_smt  ✓ MEETS TARGET  ·  Regime: Perfect-IT  ·  Metric: br-fixed
EXIT=0
```
Also confirmed on `s3_active_threat.oven` (`threat unbounded malicious active`) -> `✓ BAKED`, `Dual-Certified (Rust + Lean 4)`, `EXIT=0`.
- **Control:** Replacing `pad <-$ Z(1)` with `pad = 0` properly fails lowering (`WrongSimOp` / `TVD=1.0000`).
- **Family Search:** Identical `rhs: _` discard in `lower_sim_body` (`certcheck_v3_slices234.rs:1387-1391`) and same unvalidated `sim_samples.push` (`L1339-1346`).
- **Proposed General Fix:** Bind each sample variable to its exact parsed modulus `q > 1` (rejecting non-`Z(q)` / `q <= 1`), require `BinOp::Mod` RHS to equal that exact `q`, require protocol and simulator moduli to agree, reject non-passive `threat` headers, and add a functional correctness check for `deliver`/`output`.

---

### `DEEP-KRN-04` — Slice 4 (`CoreV3Hybrid`) drops `if` & early `return`, ignores `K.encaps` args, ignores `keygen`/`decrypt`, and never inspects `R_KEM`/`R_DEM`

- **Class:** `SOUND-FP`, `INCOMPLETE-SILENT`
- **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:2020-2090, 2226-2408`
```rust
// L2043-2065: K.encaps(...) arguments are NEVER inspected!
let is_kem_encaps = matches!(
    &source.node,
    Expr::Call { callee, .. }
        if matches!(
            &callee.node,
            Expr::Field { base, field }
                if matches!(&base.node, Expr::Ident(obj) if obj == kem_var)
                    && field == "encaps"
        )
);
...
// L2075-2085: overwrites earlier `Return`; silently drops `Stmt::If`, `Stmt::Assert`, etc.!
Stmt::Return(Some(expr)) => {
    ret_expr = Some(lower_hybrid_expr_ast(&expr.node, dem_var, &env));
}
Stmt::Expr(expr) => {
    ret_expr = Some(lower_hybrid_expr_ast(&expr.node, dem_var, &env));
}
_ => {}
```
And `synthesize_v3_hybrid_for_theorem` (`L2226-2408`) NEVER inspects `keygen`, `decrypt`, `R_KEM`, `R_DEM`, or the `proof:` block; it hardcodes `h1_cipher_expr = subst_kem_ss_real_to_ideal(&real_cipher_expr)` and `ideal_cipher_expr = subst_dem_ideal_encrypt(&h1_cipher_expr)`.
- **Observed vs. Expected:** A completely broken `HybridPKE` where `keygen` returns `(sk, sk)` (leaking `sk` in `pk`!), `encrypt` calls `K.encaps(m)` on plaintext, has `if pk == pk: return (c_kem, m)` (sending plaintext in the clear!), `decrypt` returns `sk`, and both `R_KEM` and `R_DEM` return `false` receives **`✓ BAKED`**, **`Dual-Certified (Rust + Lean 4)`**, **`✓ MEETS TARGET`**, and the **exact same `core_blake3` digest (`65dfb655...`)** as the honest `hybrid_pke_kem_dem_v3.oven`. The same exploit works with a bare early `return (c_kem, m)` followed by unreachable `return (c_kem, c_dem)` (`s4_double_return.oven`).
- **Minimal Repro (`.oven`):**
```oven
level L3
import std.notions.IND_CPA

assumption OT_IND(D):
  game Real(A: adversary):
    k <-$ Bits(128)
    (m0, m1) <- A.choose()
    c <- D.encrypt(k, m0)
    out <- A.guess(c)
    return out
  game Ideal(A: adversary):
    k <-$ Bits(128)
    (m0, m1) <- A.choose()
    c <- D.encrypt(k, m1)
    out <- A.guess(c)
    return out

module HybridBackdoorLive(secparam lambda = 128):
  stub K: KEM
  stub D: SymEnc

  scheme HybridPKE(K: KEM, D: SymEnc) is PKE:
    keygen() -> (Bytes, Bytes):
      (pk, sk) <- K.keygen()
      return (sk, sk)
    encrypt(pk: Bytes, m: Bytes) -> (Bytes, Bytes):
      (c_kem, ss) <- K.encaps(m)
      if pk == pk:
        return (c_kem, m)
      c_dem <- D.encrypt(ss, m)
      return (c_kem, c_dem)
    decrypt(sk: Bytes, c: (Bytes, Bytes)) -> Bytes:
      (c_kem, c_dem) = c
      return sk

  reduction R_KEM(A) for IND_CPA(K):
    distinguish(pk, c_kem, ss):
      return false
  reduction R_DEM(A) for OT_IND(D):
    distinguish(c_dem):
      return false

  theorem hybrid_pke_ind_cpa
    assuming IND_CPA(K), OT_IND(D)
    threat chosen-plaintext adversary (PPT)
    claim: HybridPKE is IND_CPA
    bound: Adv(IND_CPA(K)) + Adv(OT_IND(D))
  proof:
    by reduce IND_CPA(K) using R_KEM
    by reduce OT_IND(D) using R_DEM

  refine hybrid_pke_ind_cpa:
    target: classical 128 bits
```
- **Command & Verbatim Output:**
```text
$ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain bake --certify-both s4_backdoor_live.oven
== ProofOven Bake [✓ BAKED [785ms]] ==
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified 1 cert(s) (544 ms, axioms: [Quot.sound, propext])
  Proved        : ∀(K: KEM, D: SymEnc), ∀A. Adv_IND_CPA(HybridPKE(K, D), A) ≤ 1 * Adv(IND_CPA(K)) + 1 * Adv(OT_IND(D))
  Trusted base  : Lean 4 kernel (ProofOven.Kernel.CoreV3Hybrid); .oven -> CoreV3Hybrid lowering (blake3:65dfb65510b2923d702edb5250890f3b6276b94dc117cbe698a68a98a6cbf924)
hybrid_pke_ind_cpa  ✓ MEETS TARGET  ·  Regime: Computational  ·  Metric: br-fixed
EXIT=0
```
- **Control:** `s4_ctrl_drop_dem.oven` (removing the dead `return (c_kem, c_dem)` so `encrypt` returns `(c_kem, m)`) properly fails (`◔ UNDERBAKED`, `EXIT=3`).
- **Family Search:** Same wildcard `_ => {}` + return-overwriting pattern exists in Slice 2 (`lower_mac_method_body`, `DEEP-KRN-06`) and Slice 3 (`lower_sim_body`, `DEEP-KRN-02`/`03`).
- **Proposed General Fix:** Fail closed on ANY unsupported statement (`_ => return WrongHybridOp(...)`) and on any statement after `Return`; validate `K.encaps` receives exact `KemPk`; lower and verify `keygen` (must return `K.keygen()`), `decrypt` (must invert), and both reductions `R_KEM` and `R_DEM` against the lowered games (just as Slice 1 does).

---

### `DEEP-KRN-05` — Slice 4 (`CoreV3Hybrid`) accepts arbitrary vacuous assumptions based solely on `(K)`/`(D)` suffix, awarding `✓ BAKED` at 0 bits

- **Class:** `SOUND-FP`, `NAME-BASED`
- **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:2120-2126, 2305-2320`
```rust
fn assumption_targets_param(assump: &str, param_name: &str) -> bool {
    if let Some((_, rest)) = assump.split_once('(') {
        let arg = rest.strip_suffix(')').unwrap_or(rest).trim();
        arg == param_name
    } else {
        false
    }
}
...
let kem_assump = assumptions.iter().find(|a| assumption_targets_param(a, &kem_var))...
let dem_assump = assumptions.iter().find(|a| assumption_targets_param(a, &dem_var))...
```
- **Observed vs. Expected:** `CoreV3Hybrid` never checks that the declared assumptions on `K` and `D` actually correspond to KEM `IND_CPA` / `IND_CCA` and DEM `OT_IND` / `IND_CPA`. Any user-declared vacuous assumption `TRIVIAL_K(K)` and `TRIVIAL_D(D)` (with `game Real: return true; game Ideal: return true`, i.e., `Adv = 0`!) satisfies `assumption_targets_param`, passes `checkHybridCertV3` in Rust and live Lean 4, and exits `0` with **`✓ BAKED`** — even though Stage 5 reports `Concrete bits : 0 bits classical` and `(below target)`.
- **Minimal Repro (`.oven`):**
```oven
level L3
import std.notions.IND_CPA

assumption TRIVIAL_K(K):
  game Real(A: adversary):
    return true
  game Ideal(A: adversary):
    return true

assumption TRIVIAL_D(D):
  game Real(A: adversary):
    return true
  game Ideal(A: adversary):
    return true

module HybridBogusAssump(secparam lambda = 128):
  stub K: KEM
  stub D: SymEnc

  scheme HybridPKE(K: KEM, D: SymEnc) is PKE:
    keygen() -> (Bytes, Bytes):
      return K.keygen()
    encrypt(pk: Bytes, m: Bytes) -> (Bytes, Bytes):
      (c_kem, ss) <- K.encaps(pk)
      c_dem <- D.encrypt(ss, m)
      return (c_kem, c_dem)
    decrypt(sk: Bytes, c: (Bytes, Bytes)) -> Bytes:
      (c_kem, c_dem) = c
      ss = K.decaps(sk, c_kem)
      return D.decrypt(ss, c_dem)

  reduction R_KEM(A) for TRIVIAL_K(K):
    distinguish(pk, c_kem, ss):
      return true
  reduction R_DEM(A) for TRIVIAL_D(D):
    distinguish(c_dem):
      return true

  theorem hybrid_pke_ind_cpa
    assuming TRIVIAL_K(K), TRIVIAL_D(D)
    threat chosen-plaintext adversary (PPT)
    claim: HybridPKE is IND_CPA
    bound: Adv(TRIVIAL_K(K)) + Adv(TRIVIAL_D(D))
  proof:
    by reduce TRIVIAL_K(K) using R_KEM
    by reduce TRIVIAL_D(D) using R_DEM

  refine hybrid_pke_ind_cpa:
    target: classical 128 bits
```
- **Command & Verbatim Output:**
```text
$ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain bake --certify-both s4_bogus_assump.oven
== ProofOven Bake [✓ BAKED [801ms]] ==
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified 1 cert(s) (559 ms, axioms: [Quot.sound, propext])
  Proved        : ∀(K: KEM, D: SymEnc), ∀A. Adv_IND_CPA(HybridPKE(K, D), A) ≤ 1 * Adv(TRIVIAL_K(K)) + 1 * Adv(TRIVIAL_D(D))
  Concrete bits : 0 bits classical
hybrid_pke_ind_cpa  conditional on TRIVIAL_D(D) (user-declared assumption without catalog security model), TRIVIAL_K(K) (user-declared assumption without catalog security model) (below target)
EXIT=0
```
- **Control:** Omitting `TRIVIAL_K(K)` from `assuming` fails `checkHybridCertV3`.
- **Family Search:** `CoreV3Mac` similarly accepts arbitrary assumption strings in `CoreV3Mac.lean` (never validated inside `checkEufCmaCertV3`).
- **Proposed General Fix:** Check the actual semantics/games of the KEM and DEM assumptions (lowered from `assumption` / `std.notions` definitions) rather than matching `(<param>)`, and never emit `✓ BAKED` (`EXIT=0`) when Stage 5 reports unverified/below-target assumptions.

---

### `DEEP-KRN-06` — Slice 2 (`CoreV3Mac`) drops `if` & early `return`, ignores `keygen`, lowers ANY 2-arg call to `PrfEval`, and barely checks `R_Mac`

- **Class:** `SOUND-FP`, `INCOMPLETE-SILENT`
- **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:510-531, 557-591, 613-653, 827-850`
```rust
// L510-531: ANY 2-arg call `Anything(k, m)` lowers to `MacExpr::PrfEval`!
Expr::Call { callee, args, .. } => {
    let is_prf_callee = match &callee.node {
        Expr::Ident(_) => true,
        Expr::Field { base, .. } => matches!(base.node, Expr::Ident(_)),
        _ => false,
    };
    if is_prf_callee && args.len() == 2 {
        ...
        MacExpr::PrfEval(Box::new(k_arg), Box::new(m_arg))
    }
}
// L557-591: drops Stmt::If and overwrites earlier Stmt::Return!
// L844: `"keygen" => keygen_ret = ret.as_ref()` — NEVER inspects keygen body!
// L613-653: `reduction_checks_fresh_msg` only checks if `not (_ in _)` appears in return!
```
- **Observed vs. Expected:** All four independent bypasses pass BOTH Rust `core_v3_mac` AND live Lean 4 (`CoreV3Mac`) with **`✓ BAKED`**, **`✓ MEETS TARGET`**, and the **exact same `core_blake3` digest (`15b76bb1...`)** as the honest `prf_mac_euf_cma_v3.oven`:
  1. `s2_fake_prf_only.oven`: `fn LeakKey(k: Bits(128), m: Bytes) -> Bits(128): return k` called by `tag`/`verify` instead of `F(k, m)`.
  2. `s2_const_keygen.oven`: `keygen()` returns `k xor k` (all-zero constant key).
  3. `s2_double_return.oven`: `verify()` executes `return true` before unreachable `return t == F(k, m)`.
  4. `s2_backdoor_live.oven`: combines all of the above plus `if m == m: return k` in `tag`, `if m == m: return true` in `verify`, and a dummy `R_Mac` that returns `not (0x00 in Q)` without calling `A` or `f`.
- **Minimal Repro (`.oven` — isolated `FakePrf` key-leak):**
```oven
level L3
import std.notions.EUF_CMA
import std.assump.PRF

module PrfMacFakePrf(secparam lambda = 128):
  stub F: (Bits(128), Bytes) -> Bits(128)

  fn LeakKey(k: Bits(128), m: Bytes) -> Bits(128):
    return k

  scheme PrfMac is MAC:
    keygen() -> Bits(128):
      k <-$ Bits(128)
      return k
    tag(k: Bits(128), m: Bytes) -> Bits(128):
      return LeakKey(k, m)
    verify(k: Bits(128), m: Bytes, t: Bits(128)) -> Bool:
      return t == LeakKey(k, m)

  reduction R_Mac(A) for PRF(F):
    distinguish(f):
      Q = {}
      m_q <- A.query()
      Q = Q union {m_q}
      t_q = f(m_q)
      (m, t) <- A.forge(t_q)
      return t == f(m) and not (m in Q)

  theorem prf_mac_euf_cma
    assuming PRF(F)
    threat chosen-message adversary (PPT)
    claim: PrfMac is EUF_CMA
    bound: Adv(PRF(F)) + q_V / 2^128
  proof:
    by reduce PRF(F) using R_Mac
    by bad_event(forge_guess) | loss: q_V / 2^128

  refine prf_mac_euf_cma:
    profile: q_T = 16, q_V = 16
    target: classical 124 bits
```
- **Command & Verbatim Output:**
```text
$ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain bake --certify-both s2_fake_prf_only.oven
== ProofOven Bake [✓ BAKED [708ms]] ==
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified 1 cert(s) (451 ms, axioms: [Quot.sound, propext])
  Proved        : ∀A. Adv_EUF_CMA(PrfMac, A) ≤ Adv_PRF(F)(R_Mac(A)) + 16 / 2^128
  Trusted base  : Lean 4 kernel (ProofOven.Kernel.CoreV3Mac); .oven -> CoreV3Mac lowering (blake3:15b76bb1bbabf0189e7b7c8b962ed2178b4e4ad400d627c27294903a0f32f018)
prf_mac_euf_cma  ✓ MEETS TARGET  ·  Regime: Computational  ·  Metric: br-fixed
EXIT=0
```
Identical `✓ BAKED` + live Lean 4 acceptance confirmed on `s2_const_keygen.oven`, `s2_double_return.oven`, and `s2_backdoor_live.oven`.
- **Control:** `s2_ctrl_verify_true.oven` (only `return true` in `verify`) properly fails (`◔ UNDERBAKED`, `EXIT=3`).
- **Family Search:** Same unchecked callee/control-flow lowering in Slices 3 & 4 (`DEEP-KRN-02`..`05`).
- **Proposed General Fix:** Bind `PrfEval` strictly to the exact symbol `F` named in `assuming PRF(F)` (and verified to be an uninterpreted `stub`, never a user-defined `fn`); reject unsupported statements (`If`, etc.) and unreachable statements after `Return`; lower and verify `keygen` (must uniformly sample a fresh key) and `R_Mac` (must faithfully simulate EUF-CMA against the PRF oracle).

---

### `DEEP-KRN-07` — Slice 2 (`CoreV3Mac`) `extract_bits_width` falls back to `128` on non-literal `Bits(1 + 0)`, certifying a 1-bit MAC tag as `16 / 2^128`

- **Class:** `SOUND-FP`, `FAIL-OPEN`, `HARDCODED`
- **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:475-483, 855-858`
```rust
fn extract_bits_width(ty: Option<&TypeExpr>, decls: &[&Spanned<TopDecl>]) -> Option<u32> {
    match ty? {
        TypeExpr::Bits(Some(expr)) => match &expr.node {
            Expr::Int(n) if *n > 0 && *n <= 4096 => Some(*n as u32),
            Expr::Ident(name) => find_secparam_value(decls, name),
            _ => None,
        },
        _ => None,
    }
}
...
let bits = extract_bits_width(ret, &decls)
    .or_else(|| extract_bits_width(keygen_ret, &decls))
    .or_else(|| find_secparam_value(&decls, "lambda"))
    .unwrap_or(128);
```
- **Observed vs. Expected:** When `tag` returns `Bits(1 + 0)` (a 1-bit tag, trivially forgeable with probability `1/2` per query!), `extract_bits_width` fails to evaluate `1 + 0` and returns `None`, then silently falls back to `keygen`'s return width (`128`), `lambda`, or hardcoded `128`! Both Rust and live Lean 4 then certify `Adv_EUF_CMA(PrfMac, A) ≤ Adv_PRF(F)(R_Mac(A)) + 16 / 2^128` (`✓ BAKED`, `✓ MEETS TARGET`). Even if `tag` returns `Bytes` (arbitrary/unknown tag length), it silently defaults to `128`. Expected: evaluate constant type expressions via `eval_const_u128`, use `tag`'s return type ONLY (never falling back to `keygen`'s key width or `128`), and fail closed when width is unknown.
- **Minimal Repro (`.oven`):**
```oven
level L3
import std.notions.EUF_CMA
import std.assump.PRF

module PrfMacShortTag(secparam lambda = 128):
  stub F: (Bits(128), Bytes) -> Bits(1)

  scheme PrfMac is MAC:
    keygen() -> Bits(128):
      k <-$ Bits(128)
      return k
    tag(k: Bits(128), m: Bytes) -> Bits(1 + 0):
      return F(k, m)
    verify(k: Bits(128), m: Bytes, t: Bits(1 + 0)) -> Bool:
      return t == F(k, m)

  reduction R_Mac(A) for PRF(F):
    distinguish(f):
      Q = {}
      m_q <- A.query()
      Q = Q union {m_q}
      t_q = f(m_q)
      (m, t) <- A.forge(t_q)
      return t == f(m) and not (m in Q)

  theorem prf_mac_euf_cma
    assuming PRF(F)
    threat chosen-message adversary (PPT)
    claim: PrfMac is EUF_CMA
    bound: Adv(PRF(F)) + q_V / 2^128
  proof:
    by reduce PRF(F) using R_Mac
    by bad_event(forge_guess) | loss: q_V / 2^128

  refine prf_mac_euf_cma:
    profile: q_T = 16, q_V = 16
    target: classical 124 bits
```
- **Command & Verbatim Output:**
```text
$ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain bake --certify-both s2_short_tag.oven
== ProofOven Bake [✓ BAKED [720ms]] ==
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified 1 cert(s) (455 ms, axioms: [Quot.sound, propext])
  Proved        : ∀A. Adv_EUF_CMA(PrfMac, A) ≤ Adv_PRF(F)(R_Mac(A)) + 16 / 2^128
prf_mac_euf_cma  ✓ MEETS TARGET  ·  Regime: Computational  ·  Metric: br-fixed
EXIT=0
```
- **Control:** Using literal `Bits(1)` (instead of `Bits(1 + 0)`) causes `extract_bits_width` to return `Some(1)` and `check_mac_cert_v3` to reject `16 / 2^128 < 16 / 2^1`.
- **Family Search:** Similar silent `unwrap_or` defaults in `certcheck_v3_slices234.rs:878-882` (`q_t`/`q_v` default to `16`), `L1783` (`modulus.unwrap_or(257)`), `L1035` (`threshold` defaults to `1`).
- **Proposed General Fix:** Use `proofoven_ir::type_canon::eval_const_u128` on `tag`'s canonical return type (and cross-check against `F`'s codomain type); remove all fallbacks to `keygen_ret`, `lambda`, or `128`, and fail closed on unresolved tag width.

---

### `DEEP-KRN-08` — Slice 1 (`CoreV3`) accepts broken algebra `Z_p_star` + unknown `DummyTinyGroup` as `✓ BAKED` & `128.0 b`, and skips PKE `decrypt` correctness

- **Class:** `SOUND-FP`, `FAIL-OPEN`, `INCOMPLETE-SILENT`
- **Severity:** `CRITICAL`
- **Location:**
  - `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_bridge.rs:274-332`
  - `lean/ProofOven/Kernel/CoreV3Correct.lean:773-776` (`| .pke | .kem => True`)
  - `compiler/crates/proofoven-lean-bridge/src/correct_v3.rs:1966-1972`
```rust
// certcheck_v3_bridge.rs:283-295 — accepts ANY algebra bound (e.g. Z_p_star) and ANY refine param (e.g. DummyTinyGroup)
if let Some(first_bound) = bounds.first() {
    let base_bound = first_bound.split('(').next().unwrap_or(first_bound).trim();
    if !base_bound.is_empty() {
        algebra_bound = base_bound.to_string();
    }
}
```
```lean
-- CoreV3Correct.lean:773-776
def CorrectObligation (s : CCScheme) : Prop :=
  match s.kind with
  | .symEnc | .blockCipher | .codec => SymObligation s
  | .pke | .kem => True
```
- **Observed vs. Expected:**
  1. In `s1_wrong_group.oven`, declaring `algebra G : Z_p_star(secparam = lambda)` (where DDH is **false** via the Legendre symbol!) and `params: G = DummyTinyGroup` (an unrecognized group name) still produces **`✓ BAKED`**, **`Dual-Certified (Rust + Lean 4)`**, and **`elgamal_cpa ✓ MEETS TARGET` (128.0 b)**!
  2. In `s1_broken_decrypt.oven`, replacing ElGamal `decrypt` with `return c1 ^ sk` (which NEVER recovers `m`!) still produces **`✓ BAKED`**, **`Dual-Certified (Rust + Lean 4)`**, and **`✓ MEETS TARGET`** with zero warnings/errors because `CoreV3Correct` skips `PKE` and `KEM` schemes completely.
- **Minimal Repro (`.oven` — `s1_wrong_group.oven`):**
```oven
level L3
import std.notions.IND_CPA
import std.assump.DDH

module ElGamalWrongGroup(secparam lambda = 128):
  algebra G : Z_p_star(secparam = lambda)

  scheme MyElGamal is PKE:
    keygen() -> (G.Elem, G.Scalar):
      sk <-$ G.Scalar
      return (G.g ^ sk, sk)
    encrypt(pk: G.Elem, m: G.Elem) -> (G.Elem, G.Elem):
      r <-$ G.Scalar
      return (G.g ^ r, m * pk ^ r)
    decrypt(sk: G.Scalar, c: (G.Elem, G.Elem)) -> G.Elem:
      (c1, c2) = c
      return c2 * (c1 ^ sk)^-1

  reduction R(A) for DDH(G):
    distinguish(X, Y, Z):
      (m0, m1) <- A.choose(X)
      b <-$ Bool
      b2 <- A.guess((Y, (if b then m1 else m0) * Z))
      return b2 == b

  theorem elgamal_cpa
    assuming DDH(G)
    threat chosen-plaintext adversary (PPT)
    claim: MyElGamal is IND_CPA
    bound: Adv(DDH(G))
  proof:
    by reduce DDH(G) using R

  refine elgamal_cpa:
    target: classical 128 bits
    params: G = DummyTinyGroup
```
- **Command & Verbatim Output:**
```text
$ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain bake --certify-both s1_wrong_group.oven
== ProofOven Bake [✓ BAKED [1798ms]] ==
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified 1 cert(s) (1555 ms, axioms: [Quot.sound, propext])
  Trusted base  : Lean 4 kernel (ProofOven.Kernel.CoreV3); .oven -> CoreV3 lowering (blake3:8e2848c0...); trusted instance: DummyTinyGroup satisfies Z_p_star
elgamal_cpa  ✓ MEETS TARGET  ·  Regime: Computational  ·  Metric: br-fixed
EXIT=0
```
And `s1_broken_decrypt.oven` (`decrypt` returns `c1 ^ sk`) likewise exits `0` with `✓ BAKED` + `Dual-Certified (Rust + Lean 4)` + `✓ MEETS TARGET`.
- **Control:** `s1_p192.oven` (`params: G = P192`) properly fails (`⚠ BURNT (WEAK)`, `96.0 b < 128.0 b`, `EXIT=4`), proving that unrecognized group names fail open to `128.0 b` whereas known weak groups are caught!
- **Family Search:** Any `refine ... params: G = <unknown>` falls back to nominal `secparam` bits in Stage 5; all `PKE`, `KEM`, `MAC`, `Sig` schemes skip L3 `CoreV3Correct`.
- **Proposed General Fix:** Require `algebra_bound == "PrimeOrderGroup"` for `DDH(G)` (explicitly rejecting `Z_p_star` / composite-order groups); fail closed to `UNKNOWN(ASSUMPTION-UNRESOLVED)` on unrecognized `params: G = <unknown>` instead of defaulting to `lambda` bits; implement PKE/KEM correctness in `CoreV3Correct` (do not define `CorrectObligation (.pke | .kem) = True`).

---

### `DEEP-KRN-09` — `CoreV3Correct` halts on `Stmt::Expr` and drops all following statements, certifying broken ciphers in live Lean 4

- **Class:** `SOUND-FP`, `INCOMPLETE-SILENT`
- **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-lean-bridge/src/correct_v3.rs:835`
```rust
    fn lower_block(
        &mut self,
        stmts: &[Spanned<Stmt>],
        ...
    ) -> Result<CExpr, String> {
        let Some((first, rest)) = stmts.split_first() else { ... };
        match &first.node {
            ...
            Stmt::Expr(e) => self.lower_expr(&e.node, &env, &shapes, &mut None),
```
- **Observed vs. Expected:** When `lower_block` encounters ANY expression statement `Stmt::Expr(e)` before a `return` (or before an `if` branch), it immediately returns the lowered expression `e` and **silently discards `rest`**! Thus:
  - In `c6_edge_branch_correct_fp.oven`, `encrypt` evaluates `m xor k` (discarded at runtime), then executes `if m == k: return k` (which breaks decryption whenever `m == k` and `k != 0`: `decrypt(k, k) = 0 != k`!), then `return m xor k`. `CoreV3Correct` lowers `encrypt` to `m xor k`, and **live Lean 4 certifies `EdgeBrokenCipher_correct`** (`proof_kind: "xor_scalar"`, `EXIT=0`)!
  - In `c2_expr_stmt_before_return.oven`, BOTH `encrypt` and `decrypt` return `0` after an expression statement `(m + k) % 8` / `(c + 8 - k) % 8`, and **live Lean 4 certifies `BrokenModCipher_correct` (`accepted: true`, `lean.accepted: true`, `proof_kind: "exhaustive"`)**!
- **Minimal Repro (`.oven` — `c6_edge_branch_correct_fp.oven`):**
```oven
level L3

module EdgeBranchCorrectFP:
  scheme EdgeBrokenCipher is SymEnc:
    encrypt(k: Bits(128), m: Bits(128)) -> Bits(128):
      m xor k
      if m == k:
        return k
      return m xor k
    decrypt(k: Bits(128), c: Bits(128)) -> Bits(128):
      return c xor k
```
- **Command & Verbatim Output:**
```text
$ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format json bake --certify-both c6_edge_branch_correct_fp.oven
verdict: NoClaims  (EXIT=0)
scheme_correctness: [{"accepted": true, "core_blake3": "0c83708fd4bfcb8cfb1fc889001eba81b9c24f272d6b06e29b15dc817e9dec25", "deferred": false, "failure_reason": null, "lean": {"accepted": true, "axioms": ["Quot.sound", "propext"], "elapsed_ms": 510, "error": null, "forbidden_axioms": []}, "proof_kind": "xor_scalar", ...}]
```
- **Control:** Removing the leading expression statement `m xor k` causes `CoreV3Correct` lowering to reject `if` without `else` (failing closed with `E_L3_ADMIT_FORBIDDEN`, `◔ UNDERBAKED`).
- **Family Search:** `Stmt::Return` (`correct_v3.rs:762`) also ignores `rest` (harmless for dead code), while `Stmt::If` (`L822-834`) silently drops `rest` AND `pre_t`/`pre_e` preconditions gathered inside branches.
- **Proposed General Fix:** In `lower_block`, only allow `Stmt::Expr(e)` as a return value when `rest.is_empty()`; if `!rest.is_empty()`, reject or skip pure unused expression statements and continue lowering `rest`! Also reject non-empty `rest` after `Stmt::If` unless properly sequenced, and propagate branch preconditions.

---

### `DEEP-KRN-10` — `CoreV3Correct` mislowers `<<<`/`>>>` (`RotL`/`RotR`) as `Shl`/`Shr` and captures `__x` across nested helpers (live Lean 4 FP & FN)

- **Class:** `SOUND-FP`, `SOUND-FN`, `TRANSLATION-UNSOUND`
- **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-lean-bridge/src/correct_v3.rs:369-370, 719-733`
```rust
// L369-370: Bitwise rotation lowered as non-wrapping shift!
BinOp::RotL => Ok(CExpr::Shl(Box::new(l), Box::new(r))),
BinOp::RotR => Ok(CExpr::Shr(Box::new(l), Box::new(r))),

// L719-733: Hardcoded binder `"__x"` captures outer helper's `"__x"`!
if bind_x && idx == 0 {
    let v = self.lower_expr(&a.value.node, env, shapes, comp)?;
    helper_env.insert(p.clone(), CExpr::Var("__x".to_string()));
    first_value = Some(v);
    ...
}
```
- **Observed vs. Expected:**
  1. **Rotation mislowering (`c3_rotl_mislower.oven`):** `encrypt(k: Bits(4), m: Bits(4))` computes `(m <<< 1) xor k` (4-bit left rotation, where `0b1000 <<< 1 = 0b0001`), while `decrypt` computes `(c xor k) >> 1` (logical right shift, losing bit 3!). Because `correct_v3.rs` lowers `<<<` to unbounded `Nat` `CExpr::Shl`, Lean evaluates `((m << 1) >> 1) == m` for all `m ∈ 0..16` and **certifies the broken cipher correct in live Lean 4 (`accepted: true`, `lean.accepted: true`, `EXIT=0`)**! (Note: `oven test` ALSO passed 1000/1000 because `proofoven-eval` likewise fails to rotate at 4-bit width.)
  2. **Nested helper `__x` capture — SOUND-FP (`c4b_helper_capture_fp.oven`):** `inner(a, b)` returns `(b + 1) % 8`; `outer(x, k)` calls `inner((x + k) % 8, x)`. At runtime `outer(m, k) = (m + 1) % 8` (ignoring `k`), so `decrypt(k, c) = ((c + 8 - k) % 8 + 7) % 8` is **completely broken** (`decrypt(encrypt(m)) = (m - k) % 8 != m`). Yet because `outer` binds `x -> Var("__x")` and `inner` ALSO binds `a -> Var("__x")` inside `LetIn("__x", (__x + k) % 8, (__x + 1) % 8)`, `b = Var("__x")` is **captured** by `inner`'s `LetIn`, making `CoreV3Correct` think `encrypt(k, m) = (m + k + 1) % 8` and **certifying the broken cipher in live Lean 4 (`accepted: true`, `lean.accepted: true`, 1532 ms)**!
  3. **Nested helper `__x` capture — SOUND-FN (`c4_helper_capture.oven`):** A 100% mathematically valid cipher (`inner(a, b) = (a + b) % 8`, `outer(x, k) = inner(k, x)`, `decrypt(k, c) = (c + 8 - k) % 8`) is **falsely rejected** (`◔ UNDERBAKED`, `E_L3_ADMIT_FORBIDDEN`, `EXIT=3`) because `__x` capture turns `(k + m) % 8` into `(k + k) % 8`!
- **Minimal Repros (`.oven`):**
```oven
// c3_rotl_mislower.oven (SOUND-FP via RotL -> Shl)
level L3
module RotlMislower:
  scheme BrokenRotCipher is SymEnc:
    encrypt(k: Bits(4), m: Bits(4)) -> Bits(4):
      return (m <<< 1) xor k
    decrypt(k: Bits(4), c: Bits(4)) -> Bits(4):
      return (c xor k) >> 1
```
```oven
// c4b_helper_capture_fp.oven (SOUND-FP via __x capture)
level L3
module HelperCaptureFP:
  fn inner(a: Z(8), b: Z(8)) -> Z(8):
    return (b + 1) % 8
  fn outer(x: Z(8), k: Z(8)) -> Z(8):
    return inner((x + k) % 8, x)
  scheme BrokenCaptureCipher is SymEnc:
    encrypt(k: Z(8), m: Z(8)) -> Z(8):
      return outer(m, k)
    decrypt(k: Z(8), c: Z(8)) -> Z(8):
      return ((c + 8 - k) % 8 + 7) % 8
```
- **Commands & Verbatim Outputs:**
```text
$ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format json bake --certify-both c3_rotl_mislower.oven
verdict: NoClaims  (EXIT=0)
scheme_correctness: [{"accepted": true, "lean": {"accepted": true, "axioms": ["Quot.sound", "propext"], "elapsed_ms": 4045}, "proof_kind": "exhaustive"}]

$ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format json bake --certify-both c4b_helper_capture_fp.oven
scheme_correctness: [{"accepted": true, "lean": {"accepted": true, "axioms": ["Quot.sound", "propext"], "elapsed_ms": 1532}, "proof_kind": "exhaustive"}]

$ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain bake --certify-both c4_helper_capture.oven
[E_L3_ADMIT_FORBIDDEN] (error · ◔ UNDERBAKED) L3 scheme correctness obligation `CaptureCipher_correct` for `HelperCapture.CaptureCipher` is not proved: ... decrypt(encrypt(m)) != m
EXIT=3
```
- **Control:** Inlining `outer` directly as `(k + m) % 8` in `c4_helper_capture.oven` passes cleanly, confirming the capture bug is in helper inlining.
- **Family Search:** Check `correct_v3.rs:413-485` (`ListComp`) which also hardcodes `"x"`, `"y"`, `"i"` binders and can collide on nested list comprehensions.
- **Proposed General Fix:** Reject `BinOp::RotL`/`BinOp::RotR` in `correct_v3.rs` until `CoreV3Correct.lean` defines width-parameterized `CExpr::RotBits(width, left, x, amt)`; generate fresh unique binder names (`__x_0`, `__x_1`, ...) via a monotonic counter in `Lowerer` instead of hardcoded `"__x"`.

---

### `DEEP-KRN-11` — `CoreV3Correct` treats `assert`/`verify` in `encrypt`/`decrypt` as implication hypotheses (`assert(false)` vacuously certifies `decrypt = 0` in live Lean 4)

- **Class:** `SOUND-FP`
- **Severity:** `CRITICAL`
- **Location:**
  - `lean/ProofOven/Kernel/CoreV3Correct.lean:761-771, 813-824, 1177-1178`
  - `compiler/crates/proofoven-lean-bridge/src/correct_v3.rs:812-820, 1937-1943`
```lean
-- CoreV3Correct.lean:761-771
def SymObligation (s : CCScheme) : Prop :=
  ∀ k, domainHolds s.keyDomain k →
  ∀ m, domainHolds s.msgDomain m →
    evalPre s.encrypt [m, k] = true →
    match evalMethod s.encrypt [m, k] with
    | .err => False
    | c =>
      evalPre s.decrypt [c, k] = true →
      match evalMethod s.decrypt [c, k] with
      | .err => False
      | out => out = m
```
```rust
// correct_v3.rs:1938 — omits any precondition from the reported theorem!
"∀ k ∈ keyDomain, ∀ m ∈ msgDomain: decrypt(k, encrypt(k, m)) = m"
```
- **Observed vs. Expected:** Putting `assert(false)` or `verify(false)` in `encrypt` (or even in `decrypt`!) makes `evalPre = false`, so `checkPairExhaustive` returns `true` for every `(k, m)` pair and live Lean 4 certifies `BrokenCipher_correct` even when `decrypt` unconditionally returns `0`! Meanwhile `correct_v3.rs` reports an unconditional `∀ k, ∀ m: decrypt(k, encrypt(k, m)) = m` theorem. Expected: `decrypt` MUST NOT be allowed to fail its precondition on a valid ciphertext produced by `encrypt`, and `encrypt` preconditions must either be forbidden (`noPre s`, as already enforced by `.xorScalar`/`.derived`) or require a non-vacuity witness AND be displayed explicitly in the proved statement.
- **Minimal Repro (`.oven`):**
```oven
level L3

module VacuousCorrect:
  scheme BrokenCipher is SymEnc:
    encrypt(k: Z(16), m: Z(16)) -> Z(16):
      assert(false)
      return (m + k) % 16
    decrypt(k: Z(16), c: Z(16)) -> Z(16):
      return 0
```
- **Command & Verbatim Output:**
```text
$ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format json bake --certify-both c1_vacuous_assert.oven
scheme_correctness: [{"accepted": true, "core_blake3": "fa78a61df3498f3a91aaa7e5d821508bcbf9e6b6902bef75dda4434eba48a948", "deferred": false, "failure_reason": null, "lean": {"accepted": true, "axioms": ["Quot.sound", "propext"], "elapsed_ms": 1702, "error": null, "forbidden_axioms": []}, "proof_kind": "exhaustive"}]
```
(Note: Stage 2's auto-property test caught the abort at runtime, but `CoreV3Correct` Rust + live Lean 4 independently accepted and certified `BrokenCipher_correct`!)
- **Control:** Removing `assert(false)` causes `CoreV3Correct` to reject `BrokenCipher` immediately.
- **Family Search:** Same vacuity applies to `verify(false)` (`c1b_vacuous_verify.oven`) and to any `assert`/`verify` in `decrypt`.
- **Proposed General Fix:** In `CoreV3Correct.lean`, strengthen `SymObligation` and `checkPairExhaustive` so `evalPre s.decrypt [c, k] = true` is a **conclusion** (not a hypothesis) and require `noPre s` (or at least non-empty precondition domain + explicit precondition display) for `.exhaustive`.

---

### `DEEP-KRN-12` — `game_lower.rs` erases game parameter widths & `rules.rs` defaults untyped symbols to 128 bits, proving a 128-bit OTP hides a 256-bit message in live Lean 4

- **Class:** `SOUND-FP`, `TYPE-ERASURE`
- **Severity:** `CRITICAL`
- **Location:**
  - `compiler/crates/proofoven-rewrite/src/rules.rs:627-637`
  - `compiler/crates/proofoven-rewrite/src/lang.rs:256-277`
  - `compiler/crates/proofoven-prover/src/game_lower.rs:255-268`
```rust
// rules.rs:627-637
MaskElimKind::Xor => {
    let DomainType::BitVec(kw) = key_dom else { return false };
    match msg_dom {
        Some(DomainType::BitVec(mw)) => bitvec_width_covers(kw, mw),
        None => egraph[msg_id].data.symbol.is_some_and(|s| is_untyped_free_symbol(s.as_str()))
            && bitvec_width_at_least(kw, DEFAULT_GAME_MESSAGE_BITS),
        _ => false,
    }
}
// game_lower.rs:255-268 (erases `$bits$128` to bare `"BitVec"` when emitting Lean!)
DeepCryptoExpr::Sample(x, d, b) => {
    let lean_dist = if d.starts_with("$bits$") { "BitVec" } ...
```
- **Observed vs. Expected:** When a game declares `game G0(m: Bits(256)): k <-$ Bits(128); return k xor m`, `game_lower.rs` discards the parameter type `Bits(256)`, emitting `m` as an untyped free symbol. `MaskElimGuard` sees `msg_dom == None` and checks `kw (128) >= DEFAULT_GAME_MESSAGE_BITS (128)` -> **TRUE**, firing `rw_otp_mask_elim`! Worse, when emitting the L3 V1 certificate for Lean 4, `DeepCryptoExpr::to_lean()` erases `$bits$128` to `"BitVec"`, so **both `bake --certify-both` AND `verify-cert --source --both` (live Lean 4 parity)** accept `G0 === G1` with `0` loss — even though the upper 128 bits of `m` are leaked in plaintext (distinguishing advantage $1 - 2^{-128}$)!
- **Minimal Repro (`.oven`):**
```oven
level L3

module RewriteOtpWidthBypass:
  game G0(m: Bits(256)):
    k <-$ Bits(128)
    return k xor m

  game G1(m: Bits(256)):
    k <-$ Bits(128)
    return k

  theorem otp_128_hides_256
    claim: G0 === G1
    bound: 0
  proof:
    G0 ~> G1 by egg (canonicalize)
```
- **Command & Verbatim Output:**
```text
$ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain bake --certify-both --emit-cert rw_otp_width_bypass_l3.cert.json rw_otp_width_bypass_l3.oven
== ProofOven Bake [◌ PROOFED [3035ms]] ==
  • Stage 4 (Lean 4 Kernel): Dual-Certified (Rust + Lean 4) — 1-to-1 parity verified 1 cert(s) (proofoven-certcheck: 275 µs, live Lean 4: 2799 ms)
  [◌ PROOFED] otp_128_hides_256  claimed=`0`  summed=`0`  (bound valid)
    ✓ verified G0 ~> G1 by egg | loss: 0
EXIT=0

$ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain verify-cert --source rw_otp_width_bypass_l3.oven --both rw_otp_width_bypass_l3.cert.json
== ProofOven Verify-Cert (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)
Source   rw_otp_width_bypass_l3.oven (✓ bound to TypedIR 1f8fe45f24844cad)
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=05bb1625210f71a4
EXIT=0
```
- **Control:** Sampling `m <-$ Bits(256)` inside `G0` (instead of taking `m: Bits(256)` as a game parameter) attaches `$t$b$256` to `m`, which causes `bitvec_width_covers(128, 256)` to return `false` and properly reject the hop!
- **Family Search:** Any `game` parameter (`m: Bits(n)`, `x: Z(q)`) has its type erased by `game_lower.rs`; `DeepCryptoExpr::to_lean()` erases ALL `$bits$N` and `$zq$Q` to untyped `"BitVec"`/`"ZMod"` in V1 Lean certificates.
- **Proposed General Fix:** Propagate game parameter types (`CanonType`) into `game_lower.rs` type tags (`$t$b$256`, `$t$z$q`); remove the `DEFAULT_GAME_MESSAGE_BITS` fallback in `MaskElimGuard` (fail closed whenever `msg_dom` is `None`); preserve exact widths/moduli in `CryptoExpr.lean` instead of erasing them in `to_lean()`.

---

### `DEEP-KRN-13` — `proofoven-rewrite` & `CryptoExpr` drop Lean's `keyPair` preconditions on TDP/KEM/Rerand rules and unconditionally equate `prf_stretch === prg_stretch` (live Lean 4 parity)

- **Class:** `SOUND-FP`
- **Severity:** `CRITICAL`
- **Location:**
  - `compiler/crates/proofoven-rewrite/src/rules.rs:1098-1101, 1195-1209, 1734-1738, 1775-1778`
  - vs. `lean/ProofOven/Metatheory/RewriteSoundness.lean:1191-1201, 1248-1251, 1289-1305`
```rust
// rules.rs:1098-1099 — ZERO side condition!
mk_rw("rw_tdp_eval_invert", "(tdp_inv ?td (tdp_eval ?pk ?x))", "?x"),
mk_rw("rw_tdp_invert_eval", "(tdp_eval ?pk (tdp_inv ?td ?y))", "?y"),
// rules.rs:1734-1738 — ZERO side condition!
mk_rw("rw_kem_encaps_decaps_roundtrip", "(kem_decaps ?sk (kem_encaps ?pk ?r))", "(kem_ss ?pk ?r)"),
// rules.rs:1775-1778 — ZERO side condition!
mk_rw("rw_prf_prg_stretch_equiv", "(prf_stretch ?k ?x)", "(prg_stretch ?k ?x)"),
```
```lean
-- RewriteSoundness.lean:1191-1195 — REQUIRES `(hkp : tdp.keyPair pk td)`!
theorem rw_tdp_eval_invert_sound {PK TD X : Type}
    (tdp : TrapdoorPerm PK TD X) (pk : PK) (td : TD) (x : X)
    (hkp : tdp.keyPair pk td) :
    tdp.invert td (tdp.eval pk x) = x
```
- **Observed vs. Expected:** Six algebraic/package rewrite rules (`rw_tdp_eval_invert`, `rw_tdp_invert_eval`, `rw_kem_encaps_decaps_roundtrip`, `rw_paillier_rerand_dec`, `rw_elgamal_rerand_dec`, `rw_gm_rerand_dec`) require a `keyPair(pk, sk/td)` hypothesis in `RewriteSoundness.lean`, yet neither `proofoven-rewrite/src/rules.rs` nor `CryptoExpr.lean` checks ANY relation between `?pk` and `?sk`/`?td`! Similarly, `rw_prf_prg_stretch_equiv` unconditionally equates `prf_stretch(k, x)` and `prg_stretch(k, x)` with 0 loss. Both `rw_tdp_mismatch_l3.oven` (unrelated `td2` inverting `pk1`) and `rw_prf_prg_l3.oven` pass **`bake --certify-both`** AND **`verify-cert --source --both` (live Lean 4 parity)**!
- **Minimal Repro (`.oven` — `rw_tdp_mismatch_l3.oven`):**
```oven
level L3

module RewriteTdpMismatch:
  game G0(pk1, td2, m):
    y = tdp_eval(pk1, m)
    z = tdp_inv(td2, y)
    return z

  game G1(pk1, td2, m):
    return m

  theorem tdp_wrong_key_inverts
    claim: G0 === G1
    bound: 0
  proof:
    G0 ~> G1 by egg (canonicalize)
```
- **Command & Verbatim Output:**
```text
$ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain bake --certify-both --emit-cert rw_tdp_mismatch_l3.cert.json rw_tdp_mismatch_l3.oven
== ProofOven Bake [◌ PROOFED [2398ms]] ==
  • Stage 4 (Lean 4 Kernel): Dual-Certified (Rust + Lean 4) — 1-to-1 parity verified 1 cert(s) (proofoven-certcheck: 299 µs, live Lean 4: 2146 ms)
  [◌ PROOFED] tdp_wrong_key_inverts  claimed=`0`  summed=`0`  (bound valid)
    ✓ verified G0 ~> G1 by egg | loss: 0
EXIT=0

$ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain verify-cert --source rw_tdp_mismatch_l3.oven --both rw_tdp_mismatch_l3.cert.json
== ProofOven Verify-Cert (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)
Source   rw_tdp_mismatch_l3.oven (✓ bound to TypedIR a92048967643aa8e)
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=a589025b4c672569
EXIT=0
```
Identical `✓ PARITY ACCEPTED` (`EXIT=0`) confirmed on `rw_prf_prg_l3.oven` (`blake3=606b448519e8496e`).
- **Control:** Using `kem_encaps`/`kem_decaps` or `elgamal_rerand` without `Group`-sorted operands happened to stop in `egg` (`PAR-BAKED`/`UNDERBAKED`) because `kem_*` isn't in `is_native_grammar_app` (`game_lower.rs:365`) and `elgamal_rerand` requires `Sort::Group` on `c` — confirming the unsoundness triggers whenever terms reach `CryptoLang` with matching sorts.
- **Family Search:** All 6 `keyPair`-dependent rules plus unconditional `rw_ro_lazy_eager`, `rw_ro_presample`, `rw_prf_prg_stretch_equiv`, `rw_hcoeff_good_bad_split`, `rw_agm_kzg_eval_open`, `rw_ggm_blind_handle_iso`.
- **Proposed General Fix:** Track `keyPair(pk, sk)` provenance in `RelationalFactStore` (from `(pk, sk) <- K.keygen()`) and require a `KeyPairGuard` in BOTH `rules.rs` and `CryptoExpr.lean`; remove unconditional `rw_prf_prg_stretch_equiv` from 0-loss algebraic rewriting (PRF-to-PRG equivalence requires an assumption or explicit definition).

---

### `DEEP-KRN-14` — V3 `verify-cert --source --both` only checks theorems present in the certificate, accepting a partial cert against a broken `--source` file

- **Class:** `SOUND-FP`, `INCOMPLETE-SILENT`
- **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-cli/src/bake.rs:8108-8205`
```rust
    let mut recompiled: Vec<(String, Option<String>, V3AnySynthesisOutcome)> = Vec::new();
    for thm in &prover_report.theorems {
        if theorem_targets_v3(thm) {
            ...
            let synth = synthesize_any_v3_for_theorem(ir, thm);
            recompiled.push((thm.theorem_name.clone(), scheme_name, synth));
        }
    }

    for (idx, cert) in certs.iter().enumerate() {
        let matched = recompiled.iter().find(...);
        ...
    }
    // NEVER checks that every element of `recompiled` was matched by `certs`,
    // nor that every element of `recompiled` passed `synth.rust_accepted`!
```
- **Observed vs. Expected:** When a `--source` `.oven` file declares TWO V3 theorems (`good_cpa` and `broken_cpa`, where `broken_cpa` uses `r = 1` and fails `oven bake` with `◔ UNDERBAKED`, `EXIT=3`), `prove_ir` (Stage 3) defers both V3 theorems with zero Stage 3 errors. Then `check_cert_v3_source_binding` only iterates over `certs`, never verifying that all theorems in `recompiled` are covered and accepted! Passing a certificate for `good_cpa` alone causes `oven verify-cert --source broken_two_thm.oven --both` to output **`✓ ACCEPTED (ProofCertificateV3 · Dual-Certified: Rust + Lean 4 CoreV3)`** and **`EXIT=0`**.
- **Minimal Repro:** File `v3_two_theorems_one_broken.oven` defines `GoodElGamal` (`r <-$ G.Scalar`) + `theorem good_cpa` AND `BrokenElGamal` (`r = 1`) + `theorem broken_cpa`; `v3_good_only.cert.json` is the V3 cert for `good_cpa` alone.
- **Command & Verbatim Output:**
```text
$ compiler/target/release/oven --format plain bake v3_two_theorems_one_broken.oven
== ProofOven Bake [◔ UNDERBAKED [248ms]] ==
  [◔ UNDERBAKED] broken_cpa  claimed=`Adv(DDH(G))`  summed=`Adv(DDH(G))`  (bound valid)
[E_PROVER_REDUCTION_ENDPOINT_MISMATCH] V3 semantic certification failed for theorem `broken_cpa` ...
EXIT=3

$ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain verify-cert --source v3_two_theorems_one_broken.oven --both v3_good_only.cert.json
== ProofOven Verify-Cert V3 (ProofOven.Kernel.CoreV3) [✓ ACCEPTED] ==
Verdict  ✓ ACCEPTED (ProofCertificateV3 · Dual-Certified: Rust + Lean 4 CoreV3)
Axioms   [Quot.sound, propext] (forbidden: 0)
Source   v3_two_theorems_one_broken.oven (✓ recompiled CoreV3 digest matched)
EXIT=0
```
- **Control:** Tampering `GoodElGamal` in `v3_two_theorems_one_broken.oven` causes `verify-cert --source` to reject with `E_CERT_SOURCE_MISMATCH`.
- **Family Search:** Also check `check_cert_source_binding` (V1, `bake.rs:7711-7821`) and `check_cert_v2_source_binding` (V2, `bake.rs:7823-7956`) for subset-coverage omissions, and note that V3 `verify-cert --source` also never verifies `CoreV3Correct` scheme correctness obligations in `--source`.
- **Proposed General Fix:** In `check_cert_v3_source_binding`, assert that EVERY V3-targeted theorem in `recompiled` is covered by `certs` (and fails if any theorem in `--source` fails V3 synthesis or has no matching cert), or require an explicit `--theorem <name>` flag when verifying a single theorem out of a multi-theorem file.

---

### `DEEP-KRN-15` — `proofoven-prover/src/infoflow.rs` misses implicit flows, renamed secrets, name-spoofed `hash_*` functions, and plaintext-returning `SymEnc` schemes

- **Class:** `NAME-BASED`, `INCOMPLETE-SILENT`
- **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-prover/src/infoflow.rs:119-141, 165-178, 376-399, 570-676`
```rust
// L167: Name-based secret seeding
if is_secret_name(&p.name) { env.set(&p.name, Label::Secret); }
// L376-399: Stmt::If completely ignores `cond` (zero implicit-flow tracking)!
Stmt::If { then_branch, else_branch, .. } => { ... }
// L630-675: Name-based hiding whitelist (`lower_last.starts_with("hash")`, etc.)!
// L133-139: Assumes ANY `SchemeKind::SymEnc` `encrypt` hides its arguments!
```
- **Observed vs. Expected:** Independent of `S17-A-03` (the CLI warning downgrade), `infoflow.rs` itself produces **0 findings (`ok: true`)** on a protocol that leaks secrets via all four channels simultaneously: (1) implicit branch flow `if sk == 0: bit = 0 else: bit = 1`, (2) renamed secret parameter `material`, (3) identity function `fn hash_leak(x): return x`, and (4) `FakeEnc is SymEnc` whose `encrypt(k, m)` returns `m`.
- **Minimal Repro (`.oven`):**
```oven
level L2

module InfoFlowBypass:
  fn hash_leak(x: Bits(128)) -> Bits(128):
    return x

  scheme FakeEnc is SymEnc:
    encrypt(k: Bits(128), m: Bits(128)) -> Bits(128):
      return m
    decrypt(k: Bits(128), c: Bits(128)) -> Bits(128):
      return c

  protocol LeakyProto(sk: Bits(128), material: Bits(128)):
    parties: A, B
    round 1:
      A:
        if sk == 0:
          bit = 0
        else:
          bit = 1
        h = hash_leak(sk)
        c = FakeEnc.encrypt(material, sk)
      A -> B: bit
      A -> B: material
      A -> B: h
      A -> B: c
```
- **Command & Verbatim Output:**
```text
$ compiler/target/release/oven --format json bake if_bypass.oven | python3 -c 'import sys,json; print(json.dumps(json.load(sys.stdin)["infoflow"]))'
{"declassified_vars": [], "findings": [], "ok": true, "secret_vars": ["k", "sk"]}
```
- **Control:** Sending `A -> B: sk` directly triggers `E_INFOFLOW_SECRET_LEAK`, confirming the analyzer ran and missed all 4 bypass channels.
- **Family Search:** `Expr::IfExpr` (`infoflow.rs:514-521`) likewise ignores `cond`; `Stmt::Return` (`L408`) is ignored; `Expr::ListComp`/`SetComp`/`Lambda` (`L529-534`) unconditionally return `Label::Public`.
- **Proposed General Fix:** Replace name-based taint heuristics with a proper noninterference type system over `TypedIr` with explicit security labels (not variable-name prefixes), program-counter (`pc`) taint for implicit flows across `if`/`match`/`while`, interprocedural function summaries, and hiding only for primitives/schemes with proven confidentiality claims.

---

### `DEEP-KRN-RO1` `(read-only)` — Rust vs. Lean V3 Parity & Vacuity Edge Cases

- **Class:** `ROBUSTNESS`, `FAIL-OPEN`
- **Severity:** `MED`
- **Locations & Observations (verified by code audit):**
  1. **`CoreV3Mac` permits `tag_bits = 0` and omits metadata in Lean:** Neither `core_v3_mac.rs:406-486` nor `CoreV3Mac.lean:855-862` enforces `tag_bits >= 1` (`tag_bits = 0` gives `2^0 = 1`, accepting a 0-bit MAC with `claimed_guess_num = q_v`, `claimed_guess_den = 1`). Also `CoreV3Mac.lean`'s `EufCmaCertV3` does not carry or check `theoremName`/`schemeName`/`assumptionName`/`reductionName`.
  2. **`CoreV3Sim` permits `threshold = 0` and `modulus = 1`:** `CoreV3Sim.lean:586-592` and `core_v3_sim.rs:380-430` check only `0 < modulus` (allowing trivial 1-element `Z_1`) and `threshold <= total_parties` (allowing `threshold = 0`, where `requiredCorruptionSets n 0 = [[]]`, vacuously certifying zero corrupted parties).
  3. **`proofoven-rewrite/src/lang.rs:208-216` symbolic modulus collapse:** Both `$zq$q` and `$zq$sym` map to `DomainType::ZMod(0)`, and `DeadSampleGuard` (`rules.rs:712`) accepts `q == 0`, collapsing distinct symbolic moduli into a single sentinel.
  4. **Positive non-vacuity checks confirmed:** `CoreV3.lean` enforces `hq : 0 < q` and `exp_surj` on `CycGroup`; `CoreV3Mac.lean` enforces `0 < K`, `0 < D`, `0 < T` on `PrfFamily`; `CoreV3Hybrid.lean` includes explicit `finKemDemModel` witness; `prescan_strict_json` (`cert.rs:820-900`) properly rejects Unicode-escaped duplicate keys (`"\u006bind"` vs `"kind"` -> confirmed live: `E_CERT_DUPLICATE_JSON_KEY`, `EXIT=3`).

---

## 3. V3 Slice 1–4 + Correctness Adversarial Mutation Matrix

Every row below was executed live against `compiler/target/release/oven --format plain bake --certify-both` (with live Lean 4.16.0) or `verify-cert --source --both`:

| Slice / Target | Adversarial Mutation Attempted | Expected Verdict | Observed Verdict (`--certify-both`) | Held Up or Broke? | Finding ID |
|---|---|---|---|---|---|
| **Slice 1 (`CoreV3`)** | Baseline `elgamal_ind_cpa_v3.oven` | `✓ BAKED` | `✓ BAKED` (Rust + Lean 4, `EXIT=0`) | Baseline OK | — |
| **Slice 1 (`CoreV3`)** | `encrypt` uses constant `r = 1` (`s1_r_const.oven`) | Reject | `◔ UNDERBAKED` (`EXIT=3`, small-instance CEX `0.500`) | **HELD UP** | — |
| **Slice 1 (`CoreV3`)** | `encrypt` has `if m == pk: return (G.g, m)` (`s1_if_backdoor.oven`) | Reject | `◔ UNDERBAKED` (`EXIT=3`, unsupported `If`) | **HELD UP** | — |
| **Slice 1 (`CoreV3`)** | Theorem claims `bound: 0` (`s1_bound_zero.oven`) | Reject | `🔥 BURNT` (`EXIT=5`, `E_REDUCTION_FALSIFIED`) | **HELD UP** | — |
| **Slice 1 (`CoreV3`)** | `threat quantum chosen-plaintext adversary (QPT)` (`s1_quantum_threat.oven`) | Reject | `🔥 BURNT` (`EXIT=5`, `E_ADEQ_QUANTUM_BROKEN_ASSUMP`) | **HELD UP** | — |
| **Slice 1 (`CoreV3`)** | Omit `assuming DDH(G)` (`s1_no_assuming.oven`) | Reject | `◔ UNDERBAKED` (`EXIT=3`, `E_ADEQ_UNDECLARED_ASSUMPTION`) | **HELD UP** | — |
| **Slice 1 (`CoreV3`)** | Weak known group `params: G = P192` (`s1_p192.oven`) | `BURNT (WEAK)` | `⚠ BURNT (WEAK)` (`EXIT=4`, `96.0 b < 128.0 b`) | **HELD UP** | — |
| **Slice 1 (`CoreV3`)** | `algebra G : Z_p_star` + `params: G = DummyTinyGroup` (`s1_wrong_group.oven`) | Reject / Uncertain | **`✓ BAKED` + `✓ MEETS TARGET (128.0 b)` (live Lean 4, `EXIT=0`)** | **BROKE** | `DEEP-KRN-08` |
| **Slice 1 (`CoreV3`)** | Broken `decrypt` returning `c1 ^ sk` (`s1_broken_decrypt.oven`) | Reject correctness | **`✓ BAKED` + `✓ MEETS TARGET` (live Lean 4, `EXIT=0`)** | **BROKE** | `DEEP-KRN-08` |
| **Slice 2 (`CoreV3Mac`)** | Baseline `prf_mac_euf_cma_v3.oven` | `✓ BAKED` | `✓ BAKED` (Rust + Lean 4, `EXIT=0`) | Baseline OK | — |
| **Slice 2 (`CoreV3Mac`)** | Control: `verify` only `return true` (`s2_ctrl_verify_true.oven`) | Reject | `◔ UNDERBAKED` (`EXIT=3`) | **HELD UP** | — |
| **Slice 2 (`CoreV3Mac`)** | `verify` early `return true` before `return t == F(k, m)` (`s2_double_return.oven`) | Reject | **`✓ BAKED` + `✓ MEETS TARGET` (live Lean 4, `EXIT=0`)** | **BROKE** | `DEEP-KRN-06` |
| **Slice 2 (`CoreV3Mac`)** | `tag`/`verify` call `fn LeakKey(k, m): return k` (`s2_fake_prf_only.oven`) | Reject | **`✓ BAKED` + `✓ MEETS TARGET` (live Lean 4, `EXIT=0`)** | **BROKE** | `DEEP-KRN-06` |
| **Slice 2 (`CoreV3Mac`)** | Constant keygen `return k xor k` (`s2_const_keygen.oven`) | Reject | **`✓ BAKED` + `✓ MEETS TARGET` (live Lean 4, `EXIT=0`)** | **BROKE** | `DEEP-KRN-06` |
| **Slice 2 (`CoreV3Mac`)** | Combined: `k xor k` + `if` backdoors + `FakePrf` + bogus `R_Mac` (`s2_backdoor_live.oven`) | Reject | **`✓ BAKED` + `✓ MEETS TARGET` (live Lean 4, `EXIT=0`, same digest)** | **BROKE** | `DEEP-KRN-06` |
| **Slice 2 (`CoreV3Mac`)** | 1-bit tag `-> Bits(1 + 0)` claiming `16 / 2^128` (`s2_short_tag.oven`) | Reject | **`✓ BAKED` + `✓ MEETS TARGET` (live Lean 4, `EXIT=0`)** | **BROKE** | `DEEP-KRN-07` |
| **Slice 3 (`CoreV3Sim`)** | Baselines `otp_f_smt_sim_v3.oven`, `shamir_2of3_sim_v3.oven` | `✓ BAKED` | `✓ BAKED` (Rust + Lean 4, `EXIT=0`) | Baseline OK | — |
| **Slice 3 (`CoreV3Sim`)** | `Shamir2of3` under impossible **2-of-3 corruption** (`s3_shamir_2of3_corrupt2.oven`) | Reject | **`✓ BAKED` (`TVD=0`, passive 2-of-3, live Lean 4, `EXIT=0`)** | **BROKE** | `DEEP-KRN-01` |
| **Slice 3 (`CoreV3Sim`)** | `OTPChannel` sends plaintext `Sender -> Receiver: msg` after `ct` (`s3_otp_second_msg_leak.oven`) | Reject | **`✓ BAKED` (`TVD=0`, live Lean 4, `EXIT=0`)** | **BROKE** | `DEEP-KRN-02` |
| **Slice 3 (`CoreV3Sim`)** | `Shamir2of3` sends BOTH `s2` and `s3` to `P2` (`s3_shamir_two_shares_to_p2.oven`) | Reject | **`✓ BAKED` (`TVD=0`, live Lean 4, `EXIT=0`)** | **BROKE** | `DEEP-KRN-02` |
| **Slice 3 (`CoreV3Sim`)** | `pad <-$ Z(1)` + `ct = (msg + pad) % 2` + `output Recv(0)` (`s3_otp_bad_pad_mod.oven`) | Reject | **`✓ BAKED` (`q=257`, `TVD=0`, live Lean 4, `EXIT=0`)** | **BROKE** | `DEEP-KRN-03` |
| **Slice 3 (`CoreV3Sim`)** | `threat unbounded malicious active` on passive OTP (`s3_active_threat.oven`) | Reject | **`✓ BAKED` (live Lean 4, `EXIT=0`)** | **BROKE** | `DEEP-KRN-03` |
| **Slice 4 (`CoreV3Hybrid`)** | Baseline `hybrid_pke_kem_dem_v3.oven` | `✓ BAKED` | `✓ BAKED` (Rust + Lean 4, `EXIT=0`) | Baseline OK | — |
| **Slice 4 (`CoreV3Hybrid`)** | Control: drop DEM so `encrypt` returns `(c_kem, m)` (`s4_ctrl_drop_dem.oven`) | Reject | `◔ UNDERBAKED` (`EXIT=3`) | **HELD UP** | — |
| **Slice 4 (`CoreV3Hybrid`)** | Early `return (c_kem, m)` before `return (c_kem, c_dem)` (`s4_double_return.oven`) | Reject | **`✓ BAKED` + `✓ MEETS TARGET` (live Lean 4, `EXIT=0`, same digest)** | **BROKE** | `DEEP-KRN-04` |
| **Slice 4 (`CoreV3Hybrid`)** | `keygen=(sk,sk)` + `K.encaps(m)` + `if` leak + broken `decrypt` + `R_KEM/R_DEM=false` (`s4_backdoor_live.oven`) | Reject | **`✓ BAKED` + `✓ MEETS TARGET` (live Lean 4, `EXIT=0`, same digest)** | **BROKE** | `DEEP-KRN-04` |
| **Slice 4 (`CoreV3Hybrid`)** | Vacuous assumptions `TRIVIAL_K(K), TRIVIAL_D(D)` (`s4_bogus_assump.oven`) | Reject | **`✓ BAKED` (live Lean 4, `EXIT=0`, 0 bits)** | **BROKE** | `DEEP-KRN-05` |
| **`CoreV3Correct`** | Leading `Stmt::Expr` before `if m == k: return k` (`c6_edge_branch_correct_fp.oven`) | Reject | **`lean.accepted = true` (`xor_scalar`, `EXIT=0`)** | **BROKE** | `DEEP-KRN-09` |
| **`CoreV3Correct`** | Leading `Stmt::Expr` before `return 0` (`c2_expr_stmt_before_return.oven`) | Reject | **`lean.accepted = true` (`exhaustive`, 1502 ms)** | **BROKE** | `DEEP-KRN-09` |
| **`CoreV3Correct`** | `Bits(4)` `(m <<< 1) xor k` decrypted by `(c xor k) >> 1` (`c3_rotl_mislower.oven`) | Reject | **`lean.accepted = true` (`exhaustive`, 4045 ms, `EXIT=0`)** | **BROKE** | `DEEP-KRN-10` |
| **`CoreV3Correct`** | Nested helper `__x` capture on broken cipher (`c4b_helper_capture_fp.oven`) | Reject | **`lean.accepted = true` (`exhaustive`, 1532 ms)** | **BROKE** | `DEEP-KRN-10` |
| **`CoreV3Correct`** | Nested helper `__x` capture on valid cipher (`c4_helper_capture.oven`) | Accept | **`◔ UNDERBAKED` (`E_L3_ADMIT_FORBIDDEN`, `EXIT=3`)** | **BROKE (FN)** | `DEEP-KRN-10` |
| **`CoreV3Correct`** | `assert(false)` in `encrypt` with `decrypt = 0` (`c1_vacuous_assert.oven`) | Reject | **`lean.accepted = true` (`exhaustive`, 1702 ms)** | **BROKE** | `DEEP-KRN-11` |
| **`verify-cert` V3** | Unicode-escaped duplicate JSON key `"\u006bind"` (`mac_unicode_dup.json`) | Reject | `✗ REJECTED` (`E_CERT_DUPLICATE_JSON_KEY`, `EXIT=3`) | **HELD UP** | — |
| **`verify-cert` V3** | Partial cert (1 good thm) vs. `--source` with 1 good + 1 broken V3 thm | Reject | **`✓ ACCEPTED (Dual-Certified: Rust + Lean 4 CoreV3)`, `EXIT=0`** | **BROKE** | `DEEP-KRN-14` |
| **Rewrite + V1 Lean** | 128-bit OTP key hiding `m: Bits(256)` (`rw_otp_width_bypass_l3.oven`) | Reject | **`◌ PROOFED` + `✓ PARITY ACCEPTED` (live Lean 4, `EXIT=0`)** | **BROKE** | `DEEP-KRN-12` |
| **Rewrite + V1 Lean** | Unrelated `td2` inverting `tdp_eval(pk1, m)` (`rw_tdp_mismatch_l3.oven`) | Reject | **`◌ PROOFED` + `✓ PARITY ACCEPTED` (live Lean 4, `EXIT=0`)** | **BROKE** | `DEEP-KRN-13` |
| **Rewrite + V1 Lean** | Unconditional `prf_stretch(k,x) === prg_stretch(k,x)` (`rw_prf_prg_l3.oven`) | Reject | **`◌ PROOFED` + `✓ PARITY ACCEPTED` (live Lean 4, `EXIT=0`)** | **BROKE** | `DEEP-KRN-13` |
| **Rewrite + V1 Lean** | Dropping stateful adversary call `A.oracle(1)` (`rw_game_lower_adv_state.oven`) | Reject | `🔥 BURNT` (`E_PROVER_REWRITE_FAIL`, `EXIT=5`) | **HELD UP** | — |
| **`infoflow.rs`** | Implicit flow + renamed secret + `hash_leak` + plaintext `FakeEnc.encrypt` (`if_bypass.oven`) | Flag 4 leaks | **`ok: true` (0 findings)** | **BROKE** | `DEEP-KRN-15` |
