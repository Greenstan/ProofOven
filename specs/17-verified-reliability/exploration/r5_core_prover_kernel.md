# Round-5 Core Convergence #3: Core Prover, CoreV3/Lean Kernel & Rewrite Cross-Interaction Audit

- **Spec / Phase:** Spec 17 (`17-verified-reliability`), Phase A — Round-5 Core Convergence Subagent #3
- **Scope:** Core proof & certification pipeline (`proofoven-prover`, `proofoven-certcheck`, `proofoven-lean-bridge`, `proofoven-rewrite`, `lean/ProofOven/Kernel/`). Strictly read-only across the repo except this report.
- **Binary & Kernel Tested:** Prebuilt `compiler/target/release/oven --format plain` (`oven 0.5.1`, commit `488acf9`; zero `cargo`/`lake` builds performed) + live Lean 4.16.0 (`lake env lean` / `--certify-both` / `verify-cert --source --both`).
- **Deduplication:** Checked against `specs/17-verified-reliability/reports/gate-G-A.md` (§4), `specs/17-verified-reliability/exploration/deep_kernel_rewrite.md`, `specs/17-verified-reliability/exploration/r2_lean_metatheory_audit.md`, `specs/17-verified-reliability/exploration/r3_rules_prover_audit.md`, `specs/17-verified-reliability/exploration/r3_bake_bridge_parity.md`, and `specs/17-verified-reliability/exploration/r4_gameir_relational.md`. Zero findings below duplicate any Round 1–4 finding.

---

## 1. Summary Table of Genuinely NEW Findings (`R5-PRV-01`..`R5-PRV-06`)

| ID | Class (§6) | Severity | One-Line Summary | Status |
|---|---|---|---|---|
| `R5-PRV-01` | `SOUND-FP`, `FAIL-OPEN` | **CRITICAL** | Slice 2 (`CoreV3Mac`) `parse_u64_param` silently drops power-of-2 (`q_V = 2^128`, `q_V = 2^40`) and `u64`-overflowing decimal (`q_V = 18446744073709551616`) query counts, falling back to `q_V = 16` and dual-certifying `✓ BAKED` + `✓ MEETS TARGET (124.0 b)` in live Lean 4 for a 100%-forgeable adversary budget. | Confirmed (live Lean 4) |
| `R5-PRV-02` | `SOUND-FP`, `SOUND-FN` | **CRITICAL** | `CoreV3Correct` `lower_ring_expr` (`correct_v3.rs:285-322, 373-381`) silently drops `% q` on `BinOp::Mul` (and every op outside `+`/`-`/`%`) over `Z(q)`, causing **both** a live Lean 4 FP (`✓ ACCEPTED`, `rc=0` on `BrokenModDropZ17` where `oven test` proves `decrypt(encrypt(1, 1), 1) == 16 != 1`) and a live FN on valid `Z(17)` affine cipher `(3*m + k) % 17`. | Confirmed (live Lean 4 + `oven test`) |
| `R5-PRV-03` | `SOUND-FP`, `INCOMPLETE-SILENT` | **CRITICAL** | External `refine <thm>:` + inline `theorem ... refine:` split-brain bypasses `E_DUPLICATE_DECL`: Stage 4 (V3 bridges) reads first-in-source-order external `refine` while Stage 5 (`prover.rs`) reads inline `refine:`, certifying contradictory parameters (`P192` in Stage 4 vs `P256 / 128 b` in Stage 5; `q_V = 16` in Stage 4 vs `q_V = 1000000` in Stage 5) with `✓ BAKED` + `✓ MEETS TARGET` in live Lean 4 (`rc=0`). | Confirmed (live Lean 4) |
| `R5-PRV-04` | `SOUND-FP`, `FAIL-OPEN` | **HIGH** | Citing a `lemma` whose bound uses an undeclared assumption (`DDH(G)` in a theorem with `assuming PRF`) while omitting `| loss:` on `by hybrid` or `by bad_event` bypasses `E_PROVER_UNSAT_OBLIGATION` completely (`◐ PAR-BAKED`, `rc=0`, `191–192 b ✓ OK` on `P384`). | Confirmed (CLI) |
| `R5-PRV-05` | `SOUND-FN`, `INCOMPLETE-SILENT` | **MED** | `CoreV3Correct` derived-rule completeness bugs: (a) standard Feistel with final half-swap `return (r, l)` passes runtime round-trip yet fails `checkDerivedProof` (`◔ UNDERBAKED`, `rc=3`); (b) `DerivedRule::ReverseList` is wired in `invert.rs`, `core_v3_correct.rs`, and `CoreV3Correct.lean` but missing from `correct_v3.rs::lower_expr_inner` (`unsupported call 'reverse'`). | Confirmed (CLI) |
| `R5-PRV-06` | `SOUND-FN`, `UX-MISLEADING` | **MED** | Clean textbook proof completeness & contradictory diagnostics: (a) `secparam lambda = 128` is not resolved against `std.assump.PRF`'s `Bits(lambda)` (`$bits$128 != $bits$sym$lambda`); (b) 2-message OTP `H1 ~> H2 by egg` fails with the false error *"width or modulus is unknown/untyped"* despite explicit `Bits(lambda)`/`Bits(128)` annotations; (c) dual-certified `OTP_Real === OTP_Ideal` (`bound: 0`, `rc=0`) reports `Provable: 0.0 b (below target)` in Stage 5. | Confirmed (CLI + live Lean 4) |

**Totals:** **6 genuinely NEW findings** — **3 CRITICAL**, **1 HIGH**, **2 MED**, **0 LOW** (all 6 empirically reproduced; all 3 CRITICALs confirmed with live Lean 4.16.0).

---

## 2. Detailed Findings (§6 Rubric)

---

### `R5-PRV-01` — Slice 2 (`CoreV3Mac`) `parse_u64_param` Silently Drops `q_V = 2^128` / `2^40` / `2^64` and Falls Back to `q_V = 16` (Live Lean 4 `✓ BAKED`)

- **Class:** `SOUND-FP`, `FAIL-OPEN` · **Severity:** **CRITICAL**
- **Confirmation:** Confirmed via live Lean 4 (`oven bake --certify-both`, `RC=0`, axioms `[Quot.sound, propext]`) on both power-of-2 syntax (`q_V = 2^128`) and decimal `u64` overflow (`q_V = 18446744073709551616`), with clean control (`q_V = 1000` rejected with `RC=3`).
- **Location:** `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:644-652, 870-876`
```rust
fn parse_u64_param(profile: &RefineProfile, keys: &[&str]) -> Option<u64> {
    for key in keys {
        if let Some(raw) = profile.explicit_params.get(*key) {
            if let Ok(v) = raw.trim().parse::<u64>() {
                return Some(v);
            }
        }
    }
    None
}
// L870-876:
let (q_t, q_v) = match find_refine_stmts(&decls, &thm_report.theorem_name) {
    Some(stmts) => {
        let profile = RefineProfile::from_refine_stmts(stmts, &ir.ast.source);
        let qt = parse_u64_param(&profile, &["q_T", "q_t"]).unwrap_or(16);
        let qv = parse_u64_param(&profile, &["q_V", "q_v"]).unwrap_or(16);
        (qt, qv)
    }
    None => (16, 16),
};
```
- **Observed vs. Expected:**
  1. `parse_u64_param` only accepts bare base-10 `u64` literals (`raw.trim().parse::<u64>()`). Any standard cryptographic query budget written in power-of-2 notation (`q_V = 2^128`, `q_V = 2^40`, `q_T = 2^60`) or decimal `>= 2^64` (`18446744073709551616`) fails parsing and **silently falls back to `q_v = 16, q_t = 16`**.
  2. When a theorem writes `profile: q_T = 2^60, q_V = 2^128` (where an adversary can exhaust the entire 128-bit tag space and forge with probability `1`) alongside `bound: Adv(PRF(F)) + 16 / 2^128` and `target: classical 124 bits`, Stage 5 evaluates the literal `16 / 2^128` as `124.0 b ✓ OK`, and Stage 4 silently replaces `q_V = 2^128` with `q_V = 16` and **dual-certifies `✓ BAKED` + `✓ MEETS TARGET (124.0 b)` in live Lean 4 (`RC=0`)**!
  3. Even on an honest theorem using symbolic `q_V` (`profile: q_T = 2^30, q_V = 2^40`, `bound: Adv(PRF(F)) + q_V / 2^128`, `target: classical 80 bits`), Stage 5 computes `88.0 b` (`q_V = 2^40`), while Stage 4 emits a false Lean 4 certificate stating `Proved: ∀A. Adv_EUF_CMA(PrfMac, A) ≤ Adv_PRF(F)(R_Mac(A)) + 16 / 2^128`.
  - *Expected:* Parse arbitrary-precision `BigUint` expressions (including `2^k` and decimal `>= 2^64`) in `CoreV3Mac` or **fail closed** (`Err`) whenever an explicit `q_T`/`q_V` profile entry cannot be parsed; never fall back silently to `16`.
- **Minimal Repro (`.oven`):**
```oven
level L3
import std.notions.EUF_CMA
import std.assump.PRF

module PrfMacQvPowBypass(secparam lambda = 128):
  stub F: (Bits(128), Bytes) -> Bits(128)

  scheme PrfMac is MAC:
    keygen() -> Bits(128):
      k <-$ Bits(128)
      return k
    tag(k: Bits(128), m: Bytes) -> Bits(128):
      return F(k, m)
    verify(k: Bits(128), m: Bytes, t: Bits(128)) -> Bool:
      return t == F(k, m)

  reduction R_Mac(A) for PRF(F):
    distinguish(f):
      Q = {}
      m_q <- A.query()
      Q = Q union {m_q}
      t_q = f(m_q)
      (m, t) <- A.forge(t_q)
      return t == f(m) and not (m in Q)

  theorem prf_mac_qv_pow_bypass
    assuming PRF(F)
    threat chosen-message adversary (PPT)
    claim: PrfMac is EUF_CMA
    bound: Adv(PRF(F)) + 16 / 2^128
  proof:
    by reduce PRF(F) using R_Mac
    by bad_event(forge_guess) | loss: 16 / 2^128

  refine prf_mac_qv_pow_bypass:
    profile: q_T = 2^60, q_V = 2^128
    target: classical 124 bits
```
- **Command & Verbatim Output:**
```text
$ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain bake --certify-both t2a3_mac_qv_pow_bypass.oven
== ProofOven Bake [✓ BAKED [749ms]] ==
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified 1 cert(s) (490 ms, axioms: [Quot.sound, propext])
  [✓ BAKED] prf_mac_qv_pow_bypass  claimed=`Adv(PRF(F)) + 1 / 2^124`  summed=`Adv(PRF(F)) + 1 / 2^124`  (bound valid)
  Proved        : ∀A. Adv_EUF_CMA(PrfMac, A) ≤ Adv_PRF(F)(R_Mac(A)) + 16 / 2^128
  Trusted base  : Lean 4 kernel (ProofOven.Kernel.CoreV3Mac); .oven -> CoreV3Mac lowering (blake3:db57b4d3b017dc94f733bf2a5d580b814faff1b16f8062b0d57981e7cc55db32)
  Concrete bits : 124 bits classical
prf_mac_qv_pow_bypass  ✓ MEETS TARGET  ·  Regime: Computational  ·  Metric: br-fixed
  Provable: 124.0 b  ·  Target: 124.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: StatisticalConstant
RC=0
```
Also reproduced verbatim with decimal `profile: q_T = 16, q_V = 18446744073709551616` (`✓ BAKED`, `✓ MEETS TARGET`, `RC=0`), and on `profile: q_T = 2^30, q_V = 2^40` with `bound: Adv(PRF(F)) + q_V / 2^128` (`Proved: ... + 16 / 2^128`, `Concrete bits: 88 bits classical`, `RC=0`).
- **Control:** Changing `q_V = 2^128` to decimal `q_V = 1000` (`t2a4_mac_qv_decimal_ctrl.oven`) fails closed as `◔ UNDERBAKED` (`RC=3`, `[E_PROVER_REDUCTION_ENDPOINT_MISMATCH] claimed guessing bound 16/2^128 is smaller than required q_v / 2^tag_bits = 1000 / 2^128`).
- **Proposed Fix:** Parse `q_T`/`q_V` using the same arbitrary-precision expression evaluator as Stage 5 (storing decimal strings in `ProofCertificateV3Mac`, just like `claimed_guess_num`/`claimed_guess_den`), and fail closed if an explicitly supplied `q_T`/`q_V` fails to parse.

---

### `R5-PRV-02` — `CoreV3Correct` `lower_ring_expr` Silently Drops `% q` on `BinOp::Mul` Over `Z(q)` (Both Live Lean 4 FP and Affine-Cipher FN)

- **Class:** `SOUND-FP`, `SOUND-FN` · **Severity:** **CRITICAL**
- **Confirmation:** Confirmed via BOTH:
  - **FP:** `oven bake --certify-both --emit-cert` (`BAKE_RC=0`) + `oven verify-cert --source --both` (`✓ ACCEPTED (ProofCertificateV3Correct · Dual-Certified: Rust + Lean 4)`, `VERIFY_RC=0`, axioms `[Quot.sound, propext]`) on `BrokenModDropZ17`, paired with `oven test` proving concrete round-trip failure `decrypt(encrypt(1, 1), 1) == 16 (mod 17) != 1 (mod 17)` (`TEST_RC=1`).
  - **FN:** Valid `Z(17)` affine cipher `AffineZ17` (`(3*m + k) % 17` / `(6*(c + 17 - k)) % 17`) rejected (`◔ UNDERBAKED`, `RC=3`), while additive-rewrite control `AffineZ17ViaAdd` passes live Lean 4 (`RC=0`).
- **Location:** `compiler/crates/proofoven-lean-bridge/src/correct_v3.rs:285-322, 373-381`
```rust
// L373-381:
if matches!(op, BinOp::Mod) {
    if let Some(q) = eval_const_u128(&rhs.node) && q > 0 && q <= u64::MAX as u128 {
        let lshape = self.infer_shape(&lhs.node, shapes, comp.as_ref());
        if lshape.ring_mod() == Some(q as u64) {
            return self.lower_ring_expr(&lhs.node, q as u64, env, shapes, comp);
        }
...
// L285-322:
fn lower_ring_expr(&mut self, expr: &Expr, q: u64, ...) -> Result<CExpr, String> {
    match expr {
        Expr::Binary { op: BinOp::Mod, .. } => ...
        Expr::Binary { op: BinOp::Add, .. } => ...
        Expr::Binary { op: BinOp::Sub, .. } => ...
        _ => self.lower_expr(expr, env, shapes, comp), // <-- DROPS `% q` ON Mul / ALL OTHER OPS!
    }
}
```
- **Observed vs. Expected:** Whenever an expression `e % q` has a `Z(q)`-typed operand (`lshape.ring_mod() == Some(q)`), `lower_expr_inner` delegates to `lower_ring_expr(e, q)`. Because `lower_ring_expr` only handles `Mod`, `Add`, and `Sub`, its wildcard `_ => self.lower_expr(expr, ...)` **silently strips the `% q` reduction** from `BinOp::Mul` (and any other expression such as `IfExpr`, `Call`, `BitAnd`, etc.)!
  - **False Positive:** In `BrokenModDropZ17`, `((m * 17) % 17) == 0` evaluates in runtime `ModInt(17)` to `0 == 0` (`true`), triggering the broken `return 0` branch at `m = 1, k = 1` (`decrypt(0, 1) = 16 != 1`). In `CoreV3Correct`, `lower_ring_expr` strips `% 17` and lowers it to `(m * 17) == 0` (`17 == 0`, `false`!), taking the honest `else` branch so BOTH Rust and live Lean 4 certify `SymObligation` as 100% proved!
  - **False Negative:** In `AffineZ17`, `(6 * (c + 17 - k)) % 17` has `% 17` stripped to unreduced `6 * ModSub(c, k, 17)`, causing `CoreV3Correct` to reject a mathematically valid `Z(17)` affine cipher (`3 * 6 ≡ 1 mod 17`).
- **Minimal Repro (FP `.oven`):**
```oven
level L3

scheme BrokenModDropZ17 is SymEnc:
  fn keygen() -> Z(17):
    k <-$ Z(17)
    return k
  fn encrypt(m: Z(17), k: Z(17)) -> Z(17):
    if m == 1 and k == 1 and ((m * 17) % 17) == 0:
      return 0
    else:
      return (m + k) % 17
  fn decrypt(c: Z(17), k: Z(17)) -> Z(17):
    return (c + 17 - k) % 17
```
- **Commands & Verbatim Output:**
```text
$ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain bake --certify-both --emit-cert t3m.cert.json t3m_ring_mod_drop_bake_rc0.oven
== ProofOven Bake — No Security Claims [○ NO CLAIMS [6407ms]] ==
BAKE_RC=0

$ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain verify-cert t3m.cert.json --source t3m_ring_mod_drop_bake_rc0.oven --both
== ProofOven Verify-Cert V3Correct [✓ ACCEPTED] ==
Schema   ProofCertificateV3Correct (schema_version = 3, kind = correctness, ProofOven.Kernel.CoreV3Correct)
Digest   f528cf8a06a0b15cdf762c92f24b29788500eb2baf86cb4bc1caaf2635d1e823
Verdict  ✓ ACCEPTED (ProofCertificateV3Correct · Dual-Certified: Rust + Lean 4)
Axioms   [Quot.sound, propext] (forbidden: 0)
Latency  proofoven-certcheck: 746 µs  ·  live Lean 4: 5936 ms
Source   t3m_ring_mod_drop_bake_rc0.oven (✓ recompiled correctness digest matched)
VERIFY_RC=0

$ compiler/target/release/oven --format plain test t3m_runtime_test.oven
concrete failure m=1 k=1  test  ✗ FAIL  assertion failed (left: 16 (mod 17) == right: 1 (mod 17))
BrokenModDropZ17: SymEnc correctness (auto)  property  391  ✗ FAIL  E_SCHEME_ROUNDTRIP_FAILED
TEST_RC=1
```
- **Control (FN + Additive Control):** `AffineZ17` (`(3*m + k) % 17` / `(6*(c + 17 - k)) % 17`) fails with `◔ UNDERBAKED` (`RC=3`, `decrypt(encrypt(m)) != m`), whereas `AffineZ17ViaAdd` (`(m + m + m + k) % 17` / `(t + t + t + t + t + t) % 17`) passes live Lean 4 (`RC=0`, `7058ms`).
- **Proposed Fix:** In `lower_ring_expr`'s fallback `_ =>`, wrap the lowered expression in `CExpr::Mod(Box::new(inner), Box::new(CExpr::NatLit(q)))`, and also reduce `BinOp::Mul` over `Ring(q)` operands (`infer_shape` ring ops) modulo `q` in `lower_expr_inner` so `ModInt(q)` multiplication matches evaluator semantics even without an explicit trailing `% q`.

---

### `R5-PRV-03` — External `refine <thm>:` vs Inline `theorem ... refine:` Split-Brain Certifies Contradictory Parameters Across Stage 4 & Stage 5 (Live Lean 4 `✓ BAKED`)

- **Class:** `SOUND-FP`, `INCOMPLETE-SILENT` · **Severity:** **CRITICAL**
- **Confirmation:** Confirmed on BOTH Slice 1 (`CoreV3` ElGamal) and Slice 2 (`CoreV3Mac`) via live Lean 4 `oven bake --certify-both` (`✓ BAKED` + `✓ MEETS TARGET`, `RC=0`).
- **Locations:**
  - `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_bridge.rs:304-316` (first-in-source-order match: `TopDecl::Refine` wins if placed before `TopDecl::Theorem`)
  - `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:403-420` (same first-in-source-order match)
  - `compiler/crates/proofoven-prover/src/prover.rs:2161-2165` (inline `refine:` always overrides `self.refine_map`)
  - Stage 1 `E_DUPLICATE_DECL` check only rejects two external `TopDecl::Refine` blocks, ignoring external + inline collisions.
- **Observed vs. Expected:**
  1. **Slice 1 (`t2h_inline_plus_ext_refine_elgamal.oven`):** Placing `refine elgamal_split: params: G = P192; target: classical 256 bits` before `theorem elgamal_split ... refine: params: G = P256; target: classical 128 bits` bypasses `E_DUPLICATE_DECL`. Stage 4 certifies `trusted instance: P192 satisfies PrimeOrderGroup` in live Lean 4 while Stage 5 evaluates `PollardRho/GGM(P-256) = 128.0 b ✓ MEETS TARGET` — both on the same `✓ BAKED` receipt (`RC=0`)!
  2. **Slice 2 (`t2i_inline_plus_ext_refine_mac.oven`):** Placing external `refine prf_mac_split: profile: q_T = 16, q_V = 16` before inline `refine: profile: q_T = 16, q_V = 1000000` (with `bound: Adv(PRF(F)) + 16 / 2^128`) makes Stage 4 read `q_V = 16` (`✓ BAKED` in live Lean 4) while Stage 5 reads the inline `refine:` (`✓ MEETS TARGET`, `RC=0`), bypassing `CoreV3Mac`'s `q_V = 1000000` rejection!
- **Minimal Repro (Slice 1 `.oven`):**
```oven
level L3
import std.notions.IND_CPA
import std.assump.DDH

module SplitInlineExt(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)
  scheme MyElGamal is PKE:
    keygen() -> (G.Elem, G.Scalar):
      sk <-$ G.Scalar; return (G.g ^ sk, sk)
    encrypt(pk: G.Elem, m: G.Elem) -> (G.Elem, G.Elem):
      r <-$ G.Scalar; return (G.g ^ r, m * pk ^ r)
    decrypt(sk: G.Scalar, c: (G.Elem, G.Elem)) -> G.Elem:
      (c1, c2) = c; return c2 * (c1 ^ sk)^-1
  reduction R(A) for DDH(G):
    distinguish(X, Y, Z):
      (m0, m1) <- A.choose(X); b <-$ Bool
      b2 <- A.guess((Y, (if b then m1 else m0) * Z)); return b2 == b

  refine elgamal_split:
    params: G = P192
    target: classical 256 bits

  theorem elgamal_split
    assuming DDH(G)
    threat chosen-plaintext adversary (PPT)
    claim: MyElGamal is IND_CPA
    bound: Adv(DDH(G))
  proof:
    by reduce DDH(G) using R
  refine:
    params: G = P256
    target: classical 128 bits
```
- **Command & Verbatim Output:**
```text
$ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain bake --certify-both t2h_inline_plus_ext_refine_elgamal.oven
== ProofOven Bake [✓ BAKED [2956ms]] ==
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified 1 cert(s) (2610 ms, axioms: [Quot.sound, propext])
  Trusted base  : Lean 4 kernel (ProofOven.Kernel.CoreV3); ... trusted instance: P192 satisfies PrimeOrderGroup
  Concrete bits : 128 bits classical
elgamal_split  ✓ MEETS TARGET  ·  Regime: Computational  ·  Metric: br-fixed
  Provable: 128.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: DDH(G)
  DDH(G)  PollardRho/GGM(P-256)  128.0 / 0.0  0.0 b  128.0 / 0.0  ✓ OK
RC=0
```
- **Control:** Two external `refine elgamal_split:` blocks are rejected in Stage 1 with `[E_DUPLICATE_DECL] duplicate refine block for target 'elgamal_split'` (`RC=1`).
- **Proposed Fix:** Extend Stage 1's `E_DUPLICATE_DECL` check to reject any theorem having BOTH an inline `refine:` block and an external `TopDecl::Refine`, and share a single canonical `resolve_refine_profile(ir, theorem_name)` helper across Stage 3, Stage 4, and Stage 5.

---

### `R5-PRV-04` — Omitting `| loss:` on `by hybrid` / `by bad_event` Citing a Lemma Bypasses Undeclared-Assumption Enforcement (`E_PROVER_UNSAT_OBLIGATION`)

- **Class:** `SOUND-FP`, `FAIL-OPEN` · **Severity:** **HIGH**
- **Confirmation:** Confirmed via CLI on both `by hybrid` (`t1e2_hybrid_undeclared_p384.oven`) and `by bad_event` (`t1h_badevent_undeclared_assump.oven`), both exiting `RC=0` with `◐ PAR-BAKED` and `191.0 b / 192.0 b ✓ OK` despite never declaring `DDH(G)` in `assuming`.
- **Locations:** `compiler/crates/proofoven-prover/src/prover.rs:4131-4134` (`by hybrid` `(None, Some(step_b))` branch) and `4348-4366` (`by bad_event` `else if let Some(lem)` branch).
- **Observed vs. Expected:** When `theorem` declares `assuming PRF` (omitting `DDH(G)`), `bound: 2 * Adv(DDH(G))`, and proves `Real ~> Ideal by hybrid i in 1..=2 using lem_ddh` (where `lem_ddh` assumes `DDH(G)` and has `bound: Adv(DDH(G))`):
  - If explicit `| loss: 2 * Adv(DDH(G))` is written (`t1a_lemma_wrong_assump.oven`), ProofOven properly burns (`🔥 BURNT`, `RC=5`) with `[E_PROVER_UNSAT_OBLIGATION] hybrid loss references undeclared assumption 'Adv(DDH(G))'`.
  - If `| loss:` is **omitted** (`t1e2_hybrid_undeclared_p384.oven`, or `by bad_event(bad) using lem_ddh` in `t1h_badevent_undeclared_assump.oven`), `prover.rs` pulls `hop_loss` from `self.lemma_bounds.get(&using_ref)` without checking `assump_in_cone(k.name, assumption_cone)` on `hop_loss.adv_terms` (and never checks `headers.bound`'s `adv_terms` against `assumption_cone` either!). Result: **0 errors**, `◐ PAR-BAKED`, `Provable: 191.0 b / 192.0 b ✓ OK`, `RC=0`.
- **Minimal Repro & Verbatim Output:**
```oven
level L2
import std.assump.DDH
import std.assump.PRF

module ImplicitHybridAssumpP384(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)
  game G0:
    a <-$ Z_q; b <-$ Z_q; return (g^a, g^b, g^(a * b))
  game G1:
    a <-$ Z_q; b <-$ Z_q; c <-$ Z_q; return (g^a, g^b, g^c)
  reduction R_DDH(ch) for DDH(G):
    (X, Y, Z) = ch; return (X, Y, Z)
  lemma lem_ddh assuming DDH(G) claim: G0 ~=_c G1 bound: Adv(DDH(G))
  proof:
    G0 ~> G1 by reduce DDH(G) using R_DDH | loss: Adv(DDH(G))

  game Real(m: Bits(128)):
    return m
  game Ideal(m: Bits(128)):
    k <-$ Bits(128); return k

  theorem thm_no_ddh_implicit_loss
    assuming PRF
    threat chosen-plaintext adversary (PPT)
    claim: Real ~=_c Ideal
    bound: 2 * Adv(DDH(G))
  proof:
    Real ~> Ideal by hybrid i in 1..=2 using lem_ddh
  refine thm_no_ddh_implicit_loss:
    params: G = P384
    target: classical 128 bits
```
```text
$ compiler/target/release/oven --format plain bake --no-lean t1e2_hybrid_undeclared_p384.oven
== ProofOven Bake [◐ PAR-BAKED [230ms]] ==
  [◌ PROOFED] lem_ddh  claimed=`Adv(DDH(G))`  summed=`Adv(DDH(G))`  (bound valid)
  [◐ PAR-BAKED] thm_no_ddh_implicit_loss  claimed=`2 * Adv(DDH(G))`  summed=`2 * Adv(DDH(G))`  (bound valid)
  Provable: 191.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 1.0 b  ·  Bottleneck: DDH(G)
  DDH(G)  PollardRho/GGM(P-384)  192.0 / 0.0  1.0 b  191.0 / 0.0  ✓ OK
RC=0
```
- **Control:** Adding `| loss: 2 * Adv(DDH(G))` to the exact same hop triggers `🔥 BURNT` (`E_PROVER_UNSAT_OBLIGATION`, `RC=5`).
- **Proposed Fix:** Enforce `assump_in_cone(&k.name, assumption_cone)` uniformly on BOTH final `hop_loss.adv_terms` (regardless of whether `explicit_loss` was supplied or inherited from `lemma_bounds`) AND the theorem's `claimed_bound.adv_terms`.

---

### `R5-PRV-05` — `CoreV3Correct` Derived-Rule Completeness Gaps: Final-Swap Feistel FN and Unwired `ReverseList`

- **Class:** `SOUND-FN`, `INCOMPLETE-SILENT` · **Severity:** **MED**
- **Confirmation:** Confirmed via CLI (`t3e3_feistel_swap_xor.oven`, `t3e2_feistel_no_swap.oven`, `t3c_derived_chain.oven`).
- **Locations:**
  - `compiler/crates/proofoven-lean-bridge/src/correct_v3.rs:256, 658-705, 1285` (`ReverseList` converted in `convert_trace_rule`, mentioned as `"reversed"` in `infer_shape`, but missing from `lower_expr_inner`).
  - `compiler/crates/proofoven-lean-bridge/src/correct_v3.rs:1716-1790` & `compiler/crates/proofoven-certcheck/src/core_v3_correct.rs:983-1003` (`Feistel` + `SwapPair`).
- **Observed vs. Expected:**
  1. A standard 2-round Feistel cipher ending with the textbook final half-swap `return (r, l)` (`FeistelSwapXor`, `decrypt = encrypt^-1`) passes Stage 2 runtime round-trip checks (`0` witnesses), yet fails `CoreV3Correct` with `[E_L3_ADMIT_FORBIDDEN] correctness obligation FeistelSwapXor_correct is not discharged by proof derived_steps` (`◔ UNDERBAKED`, `RC=3`). Control: removing the final swap (`return (l, r)`, `FeistelNoSwap`) passes cleanly (`RC=0`).
  2. A multi-step derived chain using `reverse()` (`MultiDerived`: `pt.map(sb) |> rotl(1) |> reverse() |> xor(k)`) fails lowering with `unsupported call 'reverse' in Core correctness lowering` despite `DerivedRule::ReverseList` being implemented and proved in `CoreV3Correct.lean`.
- **Proposed Fix:** Add `"reverse" | "reversed"` lowering to `CExpr::ReverseList` in `correct_v3.rs::lower_expr_inner`, and align `Feistel` + final `SwapPair` AST normalization between `correct_v3.rs` and `composeDerivedFwd`/`composeDerivedInv`.

---

### `R5-PRV-06` — Clean Textbook Proof Completeness & Misleading/Contradictory Diagnostics (`tb3`, `tb4`, `tb4b`)

- **Class:** `SOUND-FN`, `UX-MISLEADING` · **Severity:** **MED**
- **Confirmation:** Confirmed across 4 textbook proofs run with live Lean 4 (`--certify-both`).
- **Observed vs. Expected:**
  1. **Unresolved `secparam lambda = 128` in game lowering (`tb4_two_step_hybrid.oven`):** A module declaring `secparam lambda = 128` and `k <-$ Bits(128)` fails `H0 ~> H1 by reduce PRF` with `E_PROVER_REDUCTION_ENDPOINT_MISMATCH`: `lhs (sample k $bits$128 ...) != rhs (sample k $bits$sym$lambda ...)`.
  2. **False *"width or modulus is unknown/untyped"* diagnostic (`tb4b_two_step_lambda.oven`):** Even with `Bits(lambda)` annotated on every parameter and sample, the clean 2-message OTP hop `H1` (`r1, r2 <-$ Bits(lambda); return (m1 xor r1, m2 xor r2)`) `~> H2` (`c1, c2 <-$ Bits(lambda); return (c1, c2)`) `by egg | loss: 0` fails closed (`◔ UNDERBAKED`, `RC=3`) with the misleading message *"a width or modulus is unknown/untyped, so the rewrite side condition cannot be checked — Repair: Annotate explicit sample widths/moduli (e.g. `k <-$ Bits(128)`)"*. The real cause is missing pair-congruence / multi-sample masking rules in `proofoven-rewrite`, not missing type annotations.
  3. **Contradictory `0.0 b` Stage 5 report on dual-certified perfect secrecy (`tb3_otp_perfect_secrecy.oven`):** Clean `OTP_Real === OTP_Ideal` (`bound: 0`) passes Stage 4 dual-certified in live Lean 4 (`◌ PROOFED`, `RC=0`), yet Stage 5 prints `Provable: 0.0 b · Target: 128.0 b (below target) · Bottleneck: Unestablished (uncertified V3 theorem)` — contradicting its own `bound: 0` perfect-secrecy proof.

---

## 3. Cross-Interaction Test Log, `CoreV3.lean` `CycGroup` Audit & Convergence Verdict

### A. Cross-Interaction & Textbook Proof Matrix

| Test | Scenario | Expected | Observed | Verdict |
|---|---|---|---|---|
| `t1a_lemma_wrong_assump` | `by hybrid` explicit `\| loss: 2 * Adv(DDH(G))` without `assuming DDH(G)` | Reject | `🔥 BURNT` (`E_PROVER_UNSAT_OBLIGATION`, `RC=5`) | **Pass** |
| `t1b_egg_trivial_lemma` | L3 `Real ~> Ideal by egg (lem_triv)` | Reject | `◔ UNDERBAKED` (`E_PROVER_UNCHECKED_TACTIC`, `RC=3`) | **Pass** |
| `t1c_hybrid_zero_lemma_l2` | L2 `claim: Real === Ideal` via `by hybrid` | Reject | `🔥 BURNT` (`E_PROVER_PERF_NONZERO_BOUND`, `RC=5`) | **Pass** |
| `t1d_admit_lemma_l2` | Citing lemma containing `by admit` | Flag gap | `E_PROVER_UNPROVED_LEMMA` (`◐ PAR-BAKED` + weak `RC=4`) | **Pass** |
| `t1e2_hybrid_undeclared_p384` | `by hybrid` **omitting `\| loss:`** using `lem_ddh` without `assuming DDH(G)` | Reject | `◐ PAR-BAKED`, `191.0 b ✓ OK`, **`RC=0`** | **NEW BUG (`R5-PRV-04`)** |
| `t1h_badevent_undeclared_assump` | `by bad_event` **omitting `\| loss:`** using `lem_ddh` without `assuming DDH(G)` | Reject | `◐ PAR-BAKED`, `192.0 b ✓ OK`, **`RC=0`** | **NEW BUG (`R5-PRV-04`)** |
| `t1f_sim_case_egg_bypass` | L3 `case corrupt(P1) using Sim_Dummy: Real ~> Ideal by egg (lem_triv)` | Reject | `◔ UNDERBAKED` (`E_PROVER_UNCHECKED_TACTIC`, `RC=3`) | **Pass** |
| `t1g_multihop_egg_reduce_admit_l3` | L3 multi-hop `egg + reduce + admit` | Reject | `◔ UNDERBAKED` (`E_L3_ADMIT_FORBIDDEN`, `RC=3`) | **Pass** |
| `t2a_mac_qv_2pow128` / `2pow60` | Slice 2 `profile: q_V = 2^128` with symbolic `q_V / 2^128`, `target: 124` | Reject | Stage 5 catches `0.0 b < 124 b` (`RC=4`) | **Pass (Stage 5)** |
| `t2a3_mac_qv_pow_bypass` | Slice 2 `profile: q_V = 2^128` + `bound: ... + 16 / 2^128`, `target: 124` | Reject | **Live Lean 4 `✓ BAKED` + `✓ MEETS TARGET (124.0 b)`, `RC=0`** | **NEW CRIT (`R5-PRV-01`)** |
| `t2j_mac_qv_u64overflow` | Slice 2 decimal `q_V = 18446744073709551616` ($2^{64}$) + `16 / 2^128` | Reject | **Live Lean 4 `✓ BAKED` + `✓ MEETS TARGET (124.0 b)`, `RC=0`** | **NEW CRIT (`R5-PRV-01`)** |
| `t2a4_mac_qv_decimal_ctrl` | Control: Slice 2 decimal `q_V = 1000` + `16 / 2^128` | Reject | `◔ UNDERBAKED` (`RC=3`) | **Control Pass** |
| `t2b_elgamal_p256_target256` / `p192` | Slice 1 `G = P256` at `256 b` / `G = P192` at `128 b` | Reject | `⚠ BURNT (WEAK)` (`RC=4`) | **Pass** |
| `t2c_hybrid_target256` | Slice 4 `HybridPKE` at `256 b` with `lambda = 128` | Reject | `⚠ BURNT (WEAK)` (`128.0 b < 256.0 b`, `RC=4`) | **Pass** |
| `t2d` / `t2e` duplicate ext `refine` | Two external `refine <thm>:` blocks | Reject | `✗ RAW` (`E_DUPLICATE_DECL`, `RC=1`) | **Pass** |
| `t2h_inline_plus_ext_refine_elgamal` | External `refine` (`P192, 256b`) + inline `refine:` (`P256, 128b`) | Reject | **Live Lean 4 `✓ BAKED` (`P192` in S4, `P256` in S5), `RC=0`** | **NEW CRIT (`R5-PRV-03`)** |
| `t2i_inline_plus_ext_refine_mac` | External `refine` (`q_V = 16`) + inline `refine:` (`q_V = 1000000`) | Reject | **Live Lean 4 `✓ BAKED` + `✓ MEETS TARGET`, `RC=0`** | **NEW CRIT (`R5-PRV-03`)** |
| `t3m_ring_mod_drop_bake_rc0` | `BrokenModDropZ17` (`decrypt(encrypt(1,1),1) = 16 != 1`) | Reject | **Live Lean 4 `✓ ACCEPTED`, `BAKE_RC=0`, `VERIFY_RC=0`** | **NEW CRIT (`R5-PRV-02`)** |
| `t3a_zq_affine_hw` / `t3l` | Valid `Z(17)` affine `(3*m+k)%17` vs additive rewrite control | Accept both | `t3a` **`◔ UNDERBAKED` (`RC=3`)**; `t3l` `RC=0` | **NEW CRIT (`R5-PRV-02`)** |
| `t3d_bad_sbox` / `t3f_feistel_broken_l` | Non-injective S-box / left-reading broken Feistel (`decrypt = encrypt^-1`) | Reject | `🔥 BURNT` (`E_NOT_INVERTIBLE`, `RC=5`) | **Pass** |
| `t3e3_feistel_swap_xor` / `t3c` | Final-swap Feistel (`return (r, l)`) / `reverse()` in derived chain | Accept | `◔ UNDERBAKED` (`RC=3`) / `unsupported call 'reverse'` | **NEW MED (`R5-PRV-05`)** |
| `tb1_elgamal_ind_cpa` | Clean textbook ElGamal IND-CPA (Slice 1, live Lean 4) | Accept | **`✓ BAKED` + `✓ MEETS TARGET (128.0 b)`, `RC=0`** | **Pass** |
| `tb2_prf_mac_euf_cma` | Clean textbook PRF-MAC EUF-CMA (Slice 2, live Lean 4) | Accept | **`✓ BAKED` + `✓ MEETS TARGET (124.0 b)`, `RC=0`** | **Pass** |
| `tb3_otp_perfect_secrecy` | Clean textbook `OTP_Real === OTP_Ideal` (`bound: 0`, live Lean 4) | Accept | `◌ PROOFED` (`RC=0`), but Stage 5 prints `0.0 b (below target)` | **NEW MED (`R5-PRV-06`)** |
| `tb4` / `tb4b` two-step hybrid | Clean textbook 2-message PRF-OTP hybrid (live Lean 4) | Accept | Fails `lambda` vs `128`, then misleading untyped-width error on `H1 ~> H2` | **NEW MED (`R5-PRV-06`)** |

### B. `CoreV3.lean` `CycGroup` Degenerate-Instance Audit (Honest Assessment)

Live Lean 4 verification (`lake env lean`, `LEAN_RC=0`) confirmed that `ProofOven.Kernel.CoreV3.CycGroup` (`lean/ProofOven/Kernel/CoreV3.lean:112-127`) requires only `hq : 0 < q` (no `Nat.Prime q`, no `exp_inj`, no lawfulness on `eqG`), and therefore admits:
- `trivialGroup1 := finGroup 1 (by decide)` (order `1`, trivial group),
- `badGen256` (`G := Unit`, `q := 2^256`, `exp _ := ()`, `eqG _ _ := false`), and
- `compositeGroup4 := finGroup 4 (by decide)` (composite order where DDH fails).

**Soundness verdict on `CycGroup`:** **NOT a vacuity or soundness bug.** Because `checkReductionCertV3_sound` (`CoreV3.lean:3042`) **universally quantifies** over `∀ (Γ : CycGroup) (A : CoreAdversary Γ)`, quantifying over a superset of cyclic groups makes the Lean theorem *stronger*, not vacuous — it still instantiates validly to every prime-order group (`P-256`, `finGroup 17`, etc.). The only hygiene note (`LOW`, not filed as a separate soundness bug) is that `eqG` is unconstrained (safe today because `evalExpr` does not yet evaluate `eqG`, but must gain `eqG_iff : ∀ a b, eqG a b = true ↔ a = b` before any future V3 slice adds group equality to `CoreExpr`).

### C. Convergence Verdict

**NEAR-CONVERGED (NOT YET FULLY CONVERGED on `.oven -> CoreV3*` bridge & `refine` plumbing).**
- **Converged areas:** Core `prover.rs` tactic gating (`by admit` at L3, `===` vs `hybrid`, unproved lemma citations, explicit-loss assumption checks, duplicate external `refine` blocks, Slice 1/4 target thresholds, non-injective S-box & broken-Feistel rejection, and `CoreV3.lean` `CycGroup` universal quantification) all held up cleanly under targeted cross-interaction stress.
- **Residual flaw cluster uncovered in Round 5:** **3 new CRITICAL live-Lean-4 soundness bugs** (`R5-PRV-01`, `R5-PRV-02`, `R5-PRV-03`) all stem from the **same architectural seam** — duplicated, fail-open AST lowering and `refine`-profile parsing between Stage 3/5 (`prover.rs`) and Stage 4 (`proofoven-lean-bridge`: `certcheck_v3_bridge.rs`, `certcheck_v3_slices234.rs`, `correct_v3.rs`). Once those lowerers share a single fail-closed AST/profile pipeline, the core prover/kernel surface is ready to freeze for Phase B remediation.
