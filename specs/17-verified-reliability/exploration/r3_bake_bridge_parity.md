# Round-3 Deep Exploration #6: Bake Orchestration, CertCheck Rust-vs-Lean Parity & Bridge Emitters

- **Spec / Phase:** Spec 17 (`17-verified-reliability`), Phase A — Round-3 Deep Exploration Subagent #6
- **Scope:**
  1. Pure-Rust `compiler/crates/proofoven-certcheck/src/{cert,cert_v2,hop,hop_v2,game_ir,crypto_expr,rat,lrat,core_v3*}.rs` vs Lean 4 `lean/ProofOven/Kernel/{Cert,HopProof,HopProofV2,GameIr,CryptoExpr,Lrat,CoreV3*}.lean` 1-to-1 parity & `verify-cert --source`
  2. `compiler/crates/proofoven-lean-bridge/src/{emit,certcheck_bridge,certcheck_v2_bridge,certcheck_v3_bridge}.rs` (`cook --to lean`, `--export-lean`, differential emitters)
  3. `compiler/crates/proofoven-cli/src/{bake,scheme_correct,cook}.rs` & `compiler/crates/proofoven-cryptanalysis/src/plugin_registry.rs` (CLI flag matrix, multi-theorem / multi-module files, custom `--plugin` detectors/attack models)
- **Binary & Kernel Tested:** Prebuilt `compiler/target/release/oven --format plain` (`oven 0.5.1`, commit `488acf9`) + live Lean 4.16.0 (`lake env lean`) via `--certify-both`, `--certify-lean`, `verify-cert --both`, and `cook --to lean --verify` (zero rebuilds performed).
- **Deduplication:** Checked against `specs/17-verified-reliability/reports/gate-G-A.md` (§4), `deep_kernel_rewrite.md`, `r2_lean_metatheory_audit.md`, `r2_cryptographer_workflows.md`, and `r2_rust_security_robustness.md`. All 10 findings (`R3-BRG-01`..`R3-BRG-10`) are **new and empirically reproduced** (zero re-reports of `S17-A-01..12`, `DEEP-*-*`, `R2-*-*`).

---

## 1. Summary Table (`R3-BRG-01`..`R3-BRG-10`)

| ID | Class (§6) | Severity | One-Line Summary | Confirmation |
|---|---|---|---|---|
| `R3-BRG-01` | `SOUND-FP`, `INCOMPLETE-SILENT` | **CRITICAL** | Multi-module unqualified name shadowing breaks **both** V3 Slice 1 (`✓ BAKED` + `128.0 b ✓ MEETS TARGET` in live Lean 4 on plaintext-leaking `MyElGamal: return (G.g ^ r, m)`) and V1 (`Dual-Certified` on `return m === return k`). | Confirmed (live Lean 4) |
| `R3-BRG-02` | `SOUND-FP`, `PARITY` | **CRITICAL** | Rust vs Lean `CryptoExpr.substExpr` divergence causes **both** an unsound pure-Rust unbinding bug in `rw_sample_commute` (`rust_ok=true, lean_ok=false`) and an unsound live-Lean variable-capture acceptance in V2 `BijectiveSample` (`rust_ok=false, lean_ok=true`), plus rejecting valid capture-avoiding V2 `BijectiveSample` (`rust_ok=true, lean_ok=false`). | Confirmed (live Lean 4) |
| `R3-BRG-03` | `SOUND-FP`, `FAIL-OPEN` | **CRITICAL** | `verify-cert --source --both` (V1, V2, V3Correct) fails to reject `✗ RAW`/erroring `--source` files, `level L0` rigor downgrades, mutated `protocol_name`/`axioms`/`lrat_proofs`, forged `thm__suffix` names, and omitted broken theorems/schemes (`BrokenCipher: decrypt = 0`). | Confirmed (live Lean 4) |
| `R3-BRG-04` | `SOUND-FP`, `PARITY` | **HIGH** | Rust vs Lean `CoreV3Correct` shift/arithmetic overflow divergence: Rust `Shl` (`u128::checked_shl.unwrap_or(0)`) gives `1 << 128 == 0` (Rust accepts `rc=0`, Lean rejects `rc=3`) while Rust `Shr` (`x >> s`) wraps shift count mod 128 in release mode (`1 >> 128 == 1` vs Lean `0`). | Confirmed (live Lean 4) |
| `R3-BRG-05` | `SOUND-FP`, `FAIL-OPEN` | **HIGH** | `oven cook --to lean --verify` (`emit.rs`) vacuously certifies L3 0-theorem files (emitting `isStrictL3Valid = true := by decide` and `checkCryptoExprHopChain [] 0 = true := by decide` on a secret-leaking protocol) and L0/L1/L2 `🔥 BURNT` admitted files (`schemaVersion = 1 := by rfl`) in live Lean 4 (`rc=0`); `emit.rs` also diverges from `certcheck_bridge.rs` (`PRF-20`). | Confirmed (live Lean 4) |
| `R3-BRG-06` | `PARITY`, `ROBUSTNESS` | **HIGH** | Two additional live `E_CERTCHECK_LEAN_DIVERGENCE` parity bugs: (a) `ReductionV2` zero-coefficient `terms` (`hop_v2.rs:957` rejects; `HopProofV2.lean:425` accepts); (b) Unicode whitespace `"\u{00A0}"` NBSP rejected by Rust `.trim().is_empty()` but accepted by Lean `isBlankStr`/`isBlank` on both V1 and V2. | Confirmed (live Lean 4) |
| `R3-BRG-07` | `ROBUSTNESS`, `FAIL-OPEN` | **HIGH** | V1 `cmd_verify_cert` (`bake.rs:9223`) runs `serde_json::from_str::<ProofCertificateV1>` before `prescan_strict_json`, accepting duplicate JSON object keys inside `BTreeMap` fields (`claimed_bound.terms`) with `✓ PARITY ACCEPTED` (`rc=0`) while V2 rejects the same payload with `E_CERT_DUPLICATE_JSON_KEY`. | Confirmed (live Lean 4) |
| `R3-BRG-08` | `FAIL-OPEN`, `INCOMPLETE-SILENT` | **HIGH** | `oven bake --cert-v2` (and `--cert-v2 --certify-both`) fails open with `◌ PROOFED` (`rc=0`) when `emit_certcheck_v2` returns `[]`, despite Stage 4 explicitly printing `REJECTED certificate(s)` / `Both proofoven-certcheck V2 and live Lean 4 rejected certificate(s)`. | Confirmed (live Lean 4) |
| `R3-BRG-09` | `FAIL-OPEN`, `SOUND-FN` | **HIGH** | Custom `.oven` `detector`/`attack_model` plugins (`plugin_registry.rs`, `bake.rs:4054`): (a) `oven bake` validates schemas but **never executes** user plugins (`◌ PROOFED`, `rc=0` despite `severity = "error"` violation); (b) `ForbidPatterns` substring-matches raw `serde_json::to_string(decl)` AST JSON (FP on `"span"`, `rc=5`); (c) `decl_name_and_text` omits `Test`/`Theorem`/`Impl`/`Constant` (misses `MD5` in `test`, `rc=0`). | Confirmed |
| `R3-BRG-10` | `INCOMPLETE-SILENT`, `ROBUSTNESS` | **MED** | Multi-theorem `bake.rs` orchestration gaps: (a) `--export-lean` under V3 (`bake.rs:3016`) and `--cert-v2` (`bake.rs:3219`) exports only `certs.first()` and silently drops theorems #1..N; (b) mixed V3 + V1 L3 files (`bake.rs:3558`) route entirely to V3, leaving valid V1 theorems uncertified and omitted from `--emit-cert`. | Confirmed |

**Totals:** 10 new confirmed findings — **3 CRITICAL**, **6 HIGH**, **1 MED** (all 10 empirically reproduced against `oven 0.5.1`; 8 confirmed with live Lean 4.16.0).

---

## 2. Detailed Findings (§6 Rubric)

---

### `R3-BRG-01` — Multi-Module Unqualified Name Shadowing Certifies Plaintext-Leaking V3 ElGamal (`✓ BAKED`, live Lean 4) and Broken V1 Games (`return m === return k`)

- **Class:** `SOUND-FP`, `INCOMPLETE-SILENT` · **Severity:** **CRITICAL**
- **Locations:**
  - `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_bridge.rs:157-166`:
    ```rust
    fn find_scheme_methods<'a>(
        decls: &[&'a Spanned<TopDecl>],
        scheme_name: &str,
    ) -> Result<(&'a [Spanned<Stmt>], &'a [Spanned<Stmt>]), String> {
        let Some(body) = decls.iter().find_map(|d| match &d.node {
            TopDecl::Scheme { name, body, .. } if name == scheme_name => Some(body.as_slice()),
            _ => None,
        }) else { ... }
    ```
  - `compiler/crates/proofoven-prover/src/game_lower.rs:3362`: `collect_resolved_games` flattens all `TopDecl::Game` declarations across every `module` into a single unqualified `BTreeMap<String, ResolvedGame>` (last-write-wins).
- **Observed vs. Expected:**
  - *V3 Slice 1 (first-match-wins):* `certcheck_v3_bridge.rs` flattens all top-level declarations across modules and resolves `claim: MyElGamal is IND_CPA` via first-match `.find_map(...)` on the unqualified `scheme` name. When `ModHonestPKE` precedes `ModBrokenPKE` (whose `MyElGamal.encrypt` returns plaintext `(G.g ^ r, m)`), `broken_elgamal_cpa` silently borrows `ModHonestPKE.MyElGamal` and receives **`✓ BAKED` + `Dual-Certified (Rust + Lean 4)` + `128.0 b ✓ MEETS TARGET` (`rc=0`)**! (Note: `E_ADEQ_PROTOCOL_IDENTITY_MISMATCH` catches duplicate `protocol` names across modules, but neither `scheme` nor `game` has an equivalent check or module-scoped resolution.)
  - *V1/V2 Games (last-write-wins):* When `ModBroken` (`game G0: return m`, `game G1: k <-$ Bits(128); return k`, `theorem broken_leak_is_uniform: G0 === G1 by egg`) precedes `ModHonest` (defining its own valid `G0`/`G1`), `collect_resolved_games` overwrites `ModBroken`'s `G0`/`G1` with `ModHonest`'s, and **both `oven bake --certify-both` and `oven verify-cert --source --both` dual-certify `broken_leak_is_uniform` (`rc=0`)**!
  - *Expected:* All scheme, reduction, game, and protocol lookups must resolve strictly within the enclosing `module` scope (or use module-qualified names) and reject duplicate unqualified declarations in the same scope.
- **Minimal Repro A (V3 Slice 1 — plaintext-leaking `MyElGamal` awarded `✓ BAKED` in live Lean 4):**
  ```oven
  level L3
  import std.notions.IND_CPA
  import std.assump.DDH

  module ModHonestPKE(secparam lambda = 128):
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
    theorem honest_elgamal_cpa assuming DDH(G) threat chosen-plaintext (PPT)
      claim: MyElGamal is IND_CPA  bound: Adv(DDH(G))
    proof:
      by reduce DDH(G) using R

  module ModBrokenPKE(secparam lambda = 128):
    algebra G : PrimeOrderGroup(secparam = lambda)
    scheme MyElGamal is PKE:
      keygen() -> (G.Elem, G.Scalar):
        sk <-$ G.Scalar; return (G.g ^ sk, sk)
      encrypt(pk: G.Elem, m: G.Elem) -> (G.Elem, G.Elem):
        r <-$ G.Scalar; return (G.g ^ r, m)
      decrypt(sk: G.Scalar, c: (G.Elem, G.Elem)) -> G.Elem:
        (c1, c2) = c; return c2
    reduction R(A) for DDH(G):
      distinguish(X, Y, Z):
        (m0, m1) <- A.choose(X); b <-$ Bool
        b2 <- A.guess((Y, (if b then m1 else m0) * Z)); return b2 == b
    theorem broken_elgamal_cpa assuming DDH(G) threat chosen-plaintext (PPT)
      claim: MyElGamal is IND_CPA  bound: Adv(DDH(G))
    proof:
      by reduce DDH(G) using R
  ```
- **Command & Verbatim Output (Repro A + Control):**
  ```text
  $ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain bake --certify-both m_multimod_v3_elgamal_rev.oven
  == ProofOven Bake [✓ BAKED [3678ms]] ==
    • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified 2 cert(s) (3400 ms, axioms: [Quot.sound, propext])
    [✓ BAKED] honest_elgamal_cpa  claimed=`Adv(DDH(G))`  summed=`Adv(DDH(G))`  (bound valid)
    [✓ BAKED] broken_elgamal_cpa  claimed=`Adv(DDH(G))`  summed=`Adv(DDH(G))`  (bound valid)
  broken_elgamal_cpa  ✓ MEETS TARGET  ·  Regime: Computational  ·  Metric: br-fixed
    Provable: 128.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: DDH(G)
  EXIT=0
  ```
  - *Control A (reversing module order — `ModBrokenPKE` first):* Fails both theorems with `◔ UNDERBAKED` (`rc=3`, `MaskDropDistinguisher advantage across q=[5, 11, 23]: 0.500, 0.500, 0.500`), confirming first-match-wins shadowing.
- **Minimal Repro B (V1 — `return m === return k` dual-certified & passing `verify-cert --source --both`):**
  ```text
  $ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain bake --certify-both m_multimod_exploit.oven --emit-cert multimod_exploit.cert.json
  == ProofOven Bake [◌ PROOFED [4154ms]] ==
    • Stage 4 (Lean 4 Kernel): Dual-Certified (Rust + Lean 4) — 1-to-1 parity verified 2 cert(s) (proofoven-certcheck: 325 µs, live Lean 4: 3883 ms)
    [◌ PROOFED] broken_leak_is_uniform  claimed=`0`  summed=`0`  (bound valid)
      ✓ verified G0 ~> G1 by egg | loss: 0
  EXIT=0
  $ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain verify-cert multimod_exploit.cert.json --source m_multimod_exploit.oven --both
  Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)
    cert[0] rust_ok=true lean_ok=true agreed=true blake3=de217cce44d5cf29
    cert[1] rust_ok=true lean_ok=true agreed=true blake3=221d7ec2b10bec0a
  EXIT=0
  ```
  - *Control B (`ModBroken` alone):* `◔ UNDERBAKED` (`rc=3`, `E_PROVER_UNCHECKED_TACTIC`).
- **Family Search:** Affects all module-scoped lookups in `certcheck_v3_bridge.rs` (`find_scheme_methods`, `find_reduction_body`), `certcheck_v3_slices234.rs` (MAC/Sim/Hybrid scheme & simulator lookups), `game_lower.rs:3362` (`collect_resolved_games`), and `certcheck_v2_bridge.rs:401` (`source_game_ir_map`).
- **Proposed Fix:** Thread enclosing module qualification through IR and every bridge/prover lookup (`Module::Item`), never flattening distinct modules into a shared unqualified table, and reject conflicting unqualified names in the same scope during Stage 1.

---

### `R3-BRG-02` — Rust vs Lean `CryptoExpr.substExpr` Divergence: Unsound Pure-Rust Unbinding (`rw_sample_commute`) AND Unsound Live-Lean Variable Capture (`BijectiveSample`)

- **Class:** `SOUND-FP`, `PARITY` · **Severity:** **CRITICAL**
- **Locations:**
  - `compiler/crates/proofoven-certcheck/src/crypto_expr.rs:475-545`: `subst_expr` performs capture-avoiding alpha-renaming (`x` → `x_0`) even when applying rewrite rules whose `repl` explicitly re-binds pattern binders (`rw_sample_commute`: `sample x D1 (sample y D2 body)` → `sample y D2 (sample x D1 body)`).
  - `lean/ProofOven/Kernel/CryptoExpr.lean:183-196`: `substExpr` performs naive, non-capture-avoiding substitution underneath `letBind` and `sample` (neither alpha-renaming nor shadowing the binder variable `x`).
  - `lean/ProofOven/Kernel/GameIr.lean:511`: `GameIr.substVarInExpr` delegates directly to naive `CryptoExpr.substExpr`.
- **Observed vs. Expected:**
  1. **Unsound pure-Rust unbinding in V1 `rw_sample_commute` (`rust_ok=true, lean_ok=false`):** Given `lhs = sample x D1 (sample y D2 (x ^ y))`, Rust's `match_pat` binds `body ↦ (x ^ y)`, and then `subst_expr` into `sample y D2 (sample x D1 body)` sees `y` and `x` free in `body` and alpha-renames the outer binders to `y_0, x_0` — producing `rhs = sample y_0 D2 (sample x_0 D1 (x ^ y))` where `x` and `y` are now **unbound free variables** completely independent of the sampled `y_0, x_0`! Pure-Rust accepts this mathematically false rewrite (`rust_ok=true`), while live Lean 4 rejects (`lean_ok=false`) → `E_CERTCHECK_LEAN_DIVERGENCE` (`rc=5`). Conversely, the valid target `sample y D2 (sample x D1 (x ^ y))` is rejected by Rust (`rust_ok=false`).
  2. **Unsound live-Lean variable capture in V2 `BijectiveSample` (`rust_ok=false, lean_ok=true`):** In a V2 game with parameter `x`, `sample y Bits(128); assign z (let x = 0 in x ^ y); return z`, applying `BijectiveSample` with `fwd(p) = p ^ x, inv(p) = p ^ x`:
     - Rust computes the capture-avoiding `let x_0 = 0 in x_0 ^ (y ^ x)` → **Rust accepts (`rust_ok=true`), live Lean 4 rejects (`lean_ok=false`)**.
     - Lean computes the **unsound variable-capturing** `let x = 0 in x ^ (y ^ x)` (capturing outer parameter `x` inside `let x = 0`, collapsing `z` to `0 ^ (y ^ 0) = y` and erasing `x`!) → **Rust rejects (`rust_ok=false`), live Lean 4 accepts (`lean_ok=true`)**!
- **Commands & Verbatim Output:**
  ```text
  # 1. V1 rw_sample_commute: Rust accepts unsound unbinding (sample y_0 D2 (sample x_0 D1 (x ^ y))), Lean rejects
  $ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain verify-cert v1_commute_rust_rhs.json --both
  == ProofOven Verify-Cert (Dual-Certified: Rust + Lean 4) [E_CERTCHECK_LEAN_DIVERGENCE] ==
  Verdict  E_CERTCHECK_LEAN_DIVERGENCE
    cert[0] rust_ok=true lean_ok=false agreed=false blake3=8ec23762e8c7c36d
      reason: E_CERTCHECK_LEAN_DIVERGENCE: pure-Rust proofoven-certcheck returned rust_ok=true while live Lean 4 returned lean_ok=false for cert 8ec23762e8c7c36dc4f30db8a6a96d1b08bd0e6697d530c68889d30444e8dd0b
  EXIT=5

  # 2a. V2 BijectiveSample capture-avoiding target (let x_0 = 0 in x_0 ^ (y ^ x)): Rust accepts, Lean rejects
  $ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain verify-cert v2_bij_rust_safe.json --both
  == ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [E_CERTCHECK_LEAN_DIVERGENCE] ==
  Verdict  E_CERTCHECK_LEAN_DIVERGENCE
    cert[0] rust_ok=true lean_ok=false agreed=false blake3=684a2e6094daedf9
      reason: E_CERTCHECK_LEAN_DIVERGENCE: pure-Rust check_certificate_v2 returned rust_ok=true while live Lean 4 returned lean_ok=false for V2 cert 684a2e6094daedf97ee6bdb08d716d2044ab961a24d5361e8e801af79b491611
  EXIT=3

  # 2b. V2 BijectiveSample UNSOUND variable-capturing target (let x = 0 in x ^ (y ^ x)): Rust rejects, LIVE LEAN 4 ACCEPTS!
  $ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain verify-cert v2_bij_lean_capture.json --both
  == ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [E_CERTCHECK_LEAN_DIVERGENCE] ==
  Verdict  E_CERTCHECK_LEAN_DIVERGENCE
    cert[0] rust_ok=false lean_ok=true agreed=false blake3=3bcc89a678135b53
      reason: [E_CERT_V2_PRHL_REPLAY_FAILED] PrhlReplayFailed { hop_index: 0, step_index: None, detail: "pRHL replay mismatch: final game does not match target `G1`" }
      reason: E_CERTCHECK_LEAN_DIVERGENCE: pure-Rust check_certificate_v2 returned rust_ok=false while live Lean 4 returned lean_ok=true for V2 cert 3bcc89a678135b536a508c1bf97bb27555d1138fb2d29c8b9bcd87f4b3a0c6e2
  EXIT=3
  ```
- **Control:** A clean V1 `CryptoExprEquiv` (`rw_bv_xor_cancel_left` on `(m xor k) xor k`) passes `verify-cert --both` with `rust_ok=true lean_ok=true agreed=true` (`rc=0`).
- **Family Search:** Affects every V2 `PrhlStep` that calls `substVarInStmts` (`BijectiveSample`, `LoopUnroll`, `HybridLiftV2` template instantiation) and every binder-reordering rule in `canonical_rule_table` (`rw_sample_commute`).
- **Proposed Fix:** Separate **object-level capture-avoiding substitution** (used by `BijectiveSample`/`LoopUnroll`/`HybridLiftV2` and implemented identically in BOTH Rust and Lean with deterministic fresh-name generation) from **meta-level rule-schema instantiation** (where pattern-bound binders like `x, y` in `rw_sample_commute` are explicitly preserved rather than alpha-renamed away from `body`).

---

### `R3-BRG-03` — `verify-cert --source --both` (V1, V2, V3Correct) Accepts Erroring/`✗ RAW` Sources, `level L0` Rigor Downgrades, Mutated Metadata/LRAT, Forged Suffixes, and Omitted Broken Theorems/Schemes

- **Class:** `SOUND-FP`, `FAIL-OPEN` · **Severity:** **CRITICAL**
- **Locations:**
  - `compiler/crates/proofoven-cli/src/bake.rs:7711-7948` (`check_cert_source_binding` for V1, `check_cert_v2_source_binding` for V2), `bake.rs:7579` (`source_theorem_hops`), `bake.rs:8870` & `9311` (`cmd_verify_cert_v2` / `cmd_verify_cert` never inspect `compiled.diagnostics` for `Severity::Error`!).
  - `compiler/crates/proofoven-cli/src/scheme_correct.rs:515-575` (`verify_correct_source_binding` loops only over `certs`, never verifying all schemes in `--source`).
  - *(Note: `DEEP-KRN-14` documented missing-theorem omission for V3 only; this finding documents the distinct, broader V1, V2, and V3Correct failures.)*
- **Observed vs. Expected:**
  1. **Unchecked static/type errors (`✗ RAW`) on `--source` (V1 & V2):** Unlike V3 (`bake.rs:8086`), V1 and V2 `verify-cert --source` ignore `compiled.diagnostics` completely. A `--source` file that fails `oven check` with `✗ RAW` (`E_TYPE_MISMATCH`, `rc=1`) and uses `MD5` STILL passes `verify-cert --source --both` with **`✓ PARITY ACCEPTED` (`rc=0`)**!
  2. **Unchecked rigor-level upgrade (`level L0` source paired with `rigor_level: "L3"` cert):** Both `check_cert_source_binding` (`bake.rs:7733`) and `check_cert_v2_source_binding` (`bake.rs:7845`) only check `if ir.level == Level::L3 && cert.rigor_level != RigorLevel::L3`. When the source declares `level L0` (or `L1`/`L2`), a certificate claiming `"rigor_level": "L3"` passes `--source --both` (`rc=0`)!
  3. **Unchecked `protocol_name`, `axioms`, and `lrat_proofs` (V1 & V2):** Mutating `protocol_name` to `"COMPLETELY_FAKE_PROTOCOL"`, wiping `axioms` to `[]`, or attaching an unrelated tautological `lrat_proofs: [{"cnf": [[1], [-1]], ...}]` (and resealing `proof_pure_digest`) passes `verify-cert --source --both` (`rc=0`)!
  4. **Forged `thm__FORGED_SUFFIX` theorem name on 0-hop theorems (`bake.rs:7579, 7742`):** Because `matched_thm` accepts `starts_with("id_thm__")` and `source_theorem_hops` only rejects unknown suffixes when `!thm.hops.is_empty()`, a cert named `"id_thm__FORGED_SUFFIX"` passes `--source --both` (`rc=0`)!
  5. **Omitted broken theorems/schemes (V1, V2, AND V3Correct):** Passing a single-theorem V1/V2 cert against a `--source` containing a second broken `admit` theorem (`loss: 1, bound: 0`), OR passing a single-scheme `ProofCertificateV3Correct` (`ShiftCtrl_correct`) against a `--source` that also defines `BrokenCipher` (`decrypt = 0`), passes `verify-cert --source --both` with **`✓ ACCEPTED` (`rc=0`)**!
- **Commands & Verbatim Output:**
  ```text
  # Control: verify source fails `oven check` with E_TYPE_MISMATCH (RAW, rc=1)
  $ compiler/target/release/oven --format plain check src_l0_err_broken2.oven
  == ProofOven Check [✗ RAW] ==
  [E_TYPE_MISMATCH] (error · ✗ RAW) return statement in fn 'type_err' expects `Bool`, got `Int`
  EXIT=1

  # V1: L3 cert passes --source --both against the RAW L0 file with E_TYPE_MISMATCH + MD5 + broken 2nd theorem!
  $ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain verify-cert v1_for_badsrc.json --source src_l0_err_broken2.oven --both
  == ProofOven Verify-Cert (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
  Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)
  Source   src_l0_err_broken2.oven (✓ bound to TypedIR 6203c16623c0c78f)
    cert[0] rust_ok=true lean_ok=true agreed=true blake3=1594c42b0557c0ee
  EXIT=0

  # V1: mutated protocol_name + wiped axioms + injected tautological lrat_proofs passes --source --both!
  $ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain verify-cert v1_mutated_fields.json --source v1v2_valid.oven --both
  == ProofOven Verify-Cert (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
  Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)
    cert[0] rust_ok=true lean_ok=true agreed=true blake3=408011601130c549
  EXIT=0

  # V2: L3 cert with forged protocol_name, forged id_thm__FORGED_SUFFIX, injected lrat_proofs passes against L0 + MD5 + broken 2nd theorem!
  $ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain verify-cert v2_for_badsrc.json --source src_v2_bad.oven --both
  == ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
  Verdict  ✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)
  Source   src_v2_bad.oven (✓ bound to TypedIR 931cc73192411d6c)
    cert[0] rust_ok=true lean_ok=true agreed=true blake3=a38d4807d27614a5
  EXIT=0

  # V3Correct: single-scheme cert passes --source --both against file containing BrokenCipher (decrypt = 0)!
  $ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain verify-cert shift_ctrl.cert.json --source shift_ctrl_plus_broken.oven --both
  == ProofOven Verify-Cert V3Correct [✓ ACCEPTED] ==
  Verdict  ✓ ACCEPTED (ProofCertificateV3Correct · Dual-Certified: Rust + Lean 4)
  Axioms   [Quot.sound, propext] (forbidden: 0)
  Source   shift_ctrl_plus_broken.oven (✓ recompiled correctness digest matched)
  EXIT=0
  ```
- **Proposed Fix:** In all `--source` binding checks (V1, V2, V3, V3Correct): (1) reject whenever `compiled.diagnostics` has any `Severity::Error`; (2) enforce exact rigor-level equality (`cert.rigor_level == convert_level(ir.level)`); (3) bind `protocol_name`, `axioms`, and `lrat_proofs` (or forbid unrequested `lrat_proofs`); (4) forbid `__suffix` unless the theorem actually has multi-case hops matching that suffix; and (5) require complete 1-to-1 coverage of every theorem / scheme correctness obligation in `--source` (unless an explicit `--theorem <name>` filter is passed).

---

### `R3-BRG-04` — Rust vs Lean `CoreV3Correct` Integer Shift & Overflow Parity Divergence (`u128` vs Unbounded `Nat`)

- **Class:** `SOUND-FP`, `PARITY` · **Severity:** **HIGH**
- **Locations:**
  - `compiler/crates/proofoven-certcheck/src/core_v3_correct.rs:380-405`:
    ```rust
    CExpr::Add(a, b) => ... CVal::Nat(x.saturating_add(y)),
    CExpr::Mul(a, b) => ... CVal::Nat(x.saturating_mul(y)),
    CExpr::Shl(a, b) => ... u32::try_from(y).ok().and_then(|s| x.checked_shl(s)).unwrap_or(0),
    CExpr::Shr(a, b) => ... u32::try_from(y).ok().map(|s| x >> s).unwrap_or(0),
    ```
  - `lean/ProofOven/Kernel/CoreV3Correct.lean:212-235`: evaluates `add`, `mul`, `shl`, `shr` over exact unbounded `Nat` (`x + y`, `x * y`, `x <<< y`, `x >>> y`).
- **Observed vs. Expected:**
  - **Direction 1 (Rust ACCEPTS, Lean REJECTS):** For `if (1 << 128) == 0: return m else: return 0`, Rust's `1u128.checked_shl(128).unwrap_or(0)` yields `0` (so `encrypt(m, k) == m`), making `oven bake` and `oven verify-cert --rust` **ACCEPT (`rc=0`)** and emit `shift_diverge.cert.json`. Live Lean 4 evaluates `(1 : Nat) <<< 128 = 2^128 ≠ 0`, making `encrypt(1, 0) = 0 ≠ 1`, so `oven bake --certify-both` and `oven verify-cert --both` **REJECT (`rc=3`)** with Lean proving `checkProof ... = true is false`!
  - **Direction 2 (Rust REJECTS, Lean `Nat` accepts):** For `if (1 >> 128) == 0: return m else: return 0`, Rust's unchecked `x >> s` in `core_v3_correct.rs:398` **wraps shift count modulo 128 in release mode** (`1u128 >> 128u32 == 1 >> 0 == 1 != 0`), causing `oven bake` to reject (`rc=3`) even though `(1 : Nat) >>> 128 == 0` in Lean `CoreV3Correct.lean`!
  - Similarly, `Add`/`Mul` saturate at `u128::MAX` in Rust (`u128::saturating_*`) while remaining exact in Lean `Nat`, and `ModAdd` (`(x + y) % q` at `core_v3_correct.rs:429`) wraps `u128` on overflow.
- **Minimal Repro & Verbatim Output:**
  ```oven
  // shift_diverge.oven
  level L3
  scheme ShiftParityBug is SymEnc:
    fn encrypt(m: Z(4), k: Z(4)) -> Int:
      if (1 << 128) == 0:
        return m
      else:
        return 0
    fn decrypt(c: Int, k: Z(4)) -> Int:
      return c
  ```
  ```text
  $ compiler/target/release/oven --format plain bake shift_diverge.oven --emit-cert shift_diverge.cert.json
  == ProofOven Bake — No Security Claims [○ NO CLAIMS [272ms]] ==   (EXIT=0; emitted shift_diverge.cert.json!)

  $ compiler/target/release/oven --format plain verify-cert shift_diverge.cert.json --rust
  == ProofOven Verify-Cert V3Correct (Rust-Checked) [✓ ACCEPTED] ==
  Verdict  ✓ ACCEPTED (ProofCertificateV3Correct · Rust-Checked) (267 µs, 1 cert(s))
  EXIT=0

  $ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain verify-cert shift_diverge.cert.json --both
  == ProofOven Verify-Cert V3Correct [✗ REJECTED] ==
    Lean error: ... error: tactic 'decide' proved that the proposition
      checkProof ShiftParityBug_correct_core ShiftParityBug_correct_proof = true
    is false
  EXIT=3

  # Direction 2 (1 >> 128 == 0): Rust release shift-wrap rejects valid Lean Nat identity:
  $ compiler/target/release/oven --format plain bake shr_diverge.oven
  == ProofOven Bake — Burnt Forensics [◔ UNDERBAKED [155ms]] ==
  [E_L3_ADMIT_FORBIDDEN] ... decrypt(encrypt(m)) != m ...
  EXIT=3
  ```
- **Control (`shift_ctrl.oven` with `1 << 4 == 16`):** Both `bake --certify-both` and `verify-cert --both` accept (`rc=0`).
- **Proposed Fix:** Use `BigUint` (with an explicit shift/bit-width cap enforced identically in BOTH Rust `core_v3_correct.rs` and Lean `CoreV3Correct.lean`, or use `x.checked_shr(s).unwrap_or(0)` plus explicit `Err` on shift/overflow in both checkers) so Rust and Lean evaluate `CExpr` with bit-for-bit identical semantics.

---

### `R3-BRG-05` — `oven cook --to lean --verify` Vacuously Certifies L3 0-Theorem Files and L0/L1/L2 `🔥 BURNT` Admitted Files in Live Lean 4 (`rc=0`), and `emit.rs` Diverges from `certcheck_bridge.rs` (`PRF-20`)

- **Class:** `SOUND-FP`, `FAIL-OPEN` · **Severity:** **HIGH**
- **Locations:**
  - `compiler/crates/proofoven-lean-bridge/src/emit.rs:1705-1748` (emits `isStrictL3Valid = true := by decide` and `checkCryptoExprHopChain [] 0 = true := by decide` when `report.theorems.is_empty()` at `Level::L3`), `emit.rs:1857-1865` (emits `theorem ..._schema_valid : cert.schemaVersion = 1 := by rfl` for any `Level != L3`, regardless of admits/burns!), `emit.rs:1433-1568` vs `certcheck_bridge.rs:658-875` (`PRF-20` classification drift).
  - `compiler/crates/proofoven-cli/src/cook.rs:1161-1200` (`cook --to lean --verify` runs `emit_lean_certificate` and `verify_with_lean` without checking `prover_report.verdict`, `admit_count`, or whether any theorem exists).
- **Observed vs. Expected:**
  1. **L3 file with ZERO theorems (`cook_l3_notheorem.oven`, a secret-leaking protocol `Alice -> Bob: sk`):** `oven cook --to lean --verify` generates `theorem brokennoproof_cert_valid : cert_brokennoproof.isStrictL3Valid = true := by decide` and `theorem brokennoproof_hop_chain_valid : checkCryptoExprHopChain [] RatBound.zero = true := by decide`, elaborates it in live Lean 4, and **exits `0` (`verified: true`)**!
  2. **L2 file with a `🔥 BURNT` admitted theorem (`cook_l2_burnt.oven`, `bound: 0`, `by admit ("totally false") | loss: 1`):** `oven cook --to lean --verify` generates `theorem bogus_l2_schema_valid : cert_bogus_l2.schemaVersion = 1 := by rfl` (proving `1 = 1`!) and **exits `0` (`verified: true`)** in live Lean 4!
  3. **`emit.rs` vs `certcheck_bridge.rs` (`PRF-20`) code-level disagreements (affecting `bake --certify-lean` vs `bake --certify-both`):** For `HopStatus::Verified` hops, `emit.rs:1463` maps `fork`/`rewinding` to `.treeForking` (while `certcheck_bridge.rs:782` maps to `Reduction` or `Statistical`), `emit.rs:1563` maps untraceable zero-loss hops to `.equivStrategy` (while `certcheck_bridge.rs:856` maps to `Admit`), and `emit.rs` omits `checkStepBinderFresh`, `isZeroRatBound`, `assumptionsDeclared`, and `checkEndpoints` (`claim_start`/`claim_end`).
- **Commands & Verbatim Output:**
  ```text
  # Repro A: L3 plaintext-leaking protocol with 0 theorems passes `cook --to lean --verify` (rc=0)!
  $ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain cook --to lean --verify cook_l3_notheorem.oven --out cook_out1
  → cook_out1/cook_l3_notheorem.lean
  EXIT=0
  # Generated cook_l3_notheorem.lean contains:
  #   theorem brokennoproof_cert_valid : cert_brokennoproof.isStrictL3Valid = true := by decide
  #   theorem brokennoproof_hop_chain_valid : checkCryptoExprHopChain hops_brokennoproof claimed_brokennoproof = true := by decide

  # Repro B: L2 BURNT admitted theorem (bound: 0, loss: 1) passes `cook --to lean --verify` (rc=0)!
  $ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain cook --to lean --verify cook_l2_burnt.oven --out cook_out2
  → cook_out2/cook_l2_burnt.lean
  EXIT=0
  # Generated cook_l2_burnt.lean contains:
  #   theorem bogus_l2_schema_valid : cert_bogus_l2.schemaVersion = 1 := by rfl
  ```
- **Control (`v1_egg_nonzero_loss.oven` at `level L3`):** `cook --to lean --verify` fails (`rc=5`) when an L3 theorem fails Stage 3 (`admitHop` fails `isStrictL3Valid`).
- **Proposed Fix:** (1) Refuse `cook --to lean --verify` with non-zero exit whenever `report.theorems.is_empty()` or `report.verdict` is not clean (`Burnt`/`Underbaked`/`ParBaked`) or `level < L3` (never emit vacuous `schemaVersion = 1 := by rfl` or empty-hop `isStrictL3Valid` theorems); (2) unify `emit.rs` onto the single canonical `certcheck_bridge` / `certcheck_v2_bridge` / `core_v3` emission pipeline (`PRF-20`).

---

### `R3-BRG-06` — Live `E_CERTCHECK_LEAN_DIVERGENCE` on `ReductionV2` Zero-Coefficient Terms and Unicode Whitespace (`\u{00A0}`) in V1 & V2

- **Class:** `PARITY`, `ROBUSTNESS` · **Severity:** **HIGH**
- **Locations:**
  - `compiler/crates/proofoven-certcheck/src/hop_v2.rs:957` (`if !reduction_loss_term.terms.is_empty()`) vs `lean/ProofOven/Kernel/HopProofV2.lean:423-425` (`let posTerms := loss.symTerms.filter (fun p => p.2.num > 0); if posTerms.isEmpty then true`).
  - `compiler/crates/proofoven-certcheck/src/{cert,hop,cert_v2,game_ir,hop_v2}.rs` (uses Rust `.trim().is_empty()`, which strips all Unicode `White_Space` characters including `\u{00A0}`, `\u{000C}`, `\u{2003}`) vs `lean/ProofOven/Kernel/GameIr.lean:22` (`isBlankStr`) and `compiler/crates/proofoven-lean-bridge/src/certcheck_bridge.rs:1849` (`isBlank`), which check only `' ' | '\t' | '\n' | '\r'`.
- **Observed vs. Expected:**
  1. **`ReductionV2` zero-coefficient term:** When `reduction_loss_term` has `const_part = 1/1` and `terms = {"unrelated": {"num": "0", "den": "1"}}`, Rust checks `!terms.is_empty()` (true!) and rejects (`E_CERT_REDUCTION_INVALID`), whereas Lean filters `p.2.num > 0` (empty!) and **accepts (`lean_ok=true`)** → `E_CERTCHECK_LEAN_DIVERGENCE`.
  2. **Unicode NBSP `"\u{00A0}"` in V1 & V2:** Setting `GameStmt::Assign.var = "\u{00A0}"` (V2) or `ReductionEvidence.adversary_name = "\u{00A0}"` (V1) causes Rust to reject (`rust_ok=false`) while live Lean 4 **accepts (`lean_ok=true`)** → `E_CERTCHECK_LEAN_DIVERGENCE`.
- **Commands & Verbatim Output:**
  ```text
  # 1. ReductionV2 zero-coefficient term: rust_ok=false, lean_ok=true
  $ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain verify-cert v2_red_zero_term.json --both
  == ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [E_CERTCHECK_LEAN_DIVERGENCE] ==
    cert[0] rust_ok=false lean_ok=true agreed=false blake3=6e03506c9dcccf2a
      reason: [E_CERT_REDUCTION_INVALID] InvalidReductionEvidence { hop_index: 0, detail: "ReductionV2 symbolic terms do not include assumption `DDH`" }
  EXIT=3

  # 2a. V2 Unicode NBSP var: rust_ok=false, lean_ok=true
  $ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain verify-cert v2_nbsp_var.json --both
  == ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [E_CERTCHECK_LEAN_DIVERGENCE] ==
    cert[0] rust_ok=false lean_ok=true agreed=false blake3=8bf026e9a2d428ce
      reason: [E_CERT_V2_INVALID_GAME_IR] InvalidGameIr { game_name: "G0", detail: "game `G0` has empty Assign var" }
  EXIT=3

  # 2b. V1 Unicode NBSP adversary_name: rust_ok=false, lean_ok=true
  $ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain verify-cert v1_nbsp_adv.json --both
  == ProofOven Verify-Cert (Dual-Certified: Rust + Lean 4) [E_CERTCHECK_LEAN_DIVERGENCE] ==
    cert[0] rust_ok=false lean_ok=true agreed=false blake3=a5a42fb9fa266cc2
      reason: [E_CERT_REDUCTION_INVALID] InvalidReductionEvidence { hop_index: 0, detail: "reduction adversary_name must be non-empty" }
  EXIT=5
  ```
- **Proposed Fix:** (1) In `hop_v2.rs:957`, filter to positive terms `reduction_loss_term.terms.values().any(|v| !v.is_zero())` (or reject explicit zero-coefficient terms in both Rust and Lean); (2) define a shared ASCII-only `is_blank_ascii` helper (matching Lean's `' ' | '\t' | '\n' | '\r'`) or extend Lean's `isBlankStr` / Rust's identifier validation to the exact same character predicate (and note `CoreV3*.lean` also uses `!isEmpty` vs Rust `.trim().is_empty()`).

---

### `R3-BRG-07` — V1 `cmd_verify_cert` Bypasses `prescan_strict_json`, Accepting Duplicate JSON Keys in `BTreeMap` Fields (`✓ PARITY ACCEPTED`, `rc=0`)

- **Class:** `ROBUSTNESS`, `FAIL-OPEN` · **Severity:** **HIGH**
- **Location:** `compiler/crates/proofoven-cli/src/bake.rs:9220-9235`:
  ```rust
  let certs: Vec<ProofCertificateV1> = match serde_json::from_str::<ProofCertificateV1>(&raw) {
      Ok(single) => vec![single],
      Err(_) => match serde_json::from_str::<Vec<ProofCertificateV1>>(&raw) {
          Ok(list) if !list.is_empty() => list,
          _ => {
              let res = check_certificate_json(&raw); // prescan_strict_json ONLY runs on Err!
  ```
- **Observed vs. Expected:** `cmd_verify_cert` calls `serde_json::from_str::<ProofCertificateV1>(&raw)` **before** `check_certificate_json(&raw)` (which houses `prescan_strict_json`, enforcing duplicate-key rejection, `MAX_JSON_BYTES = 16 MiB`, and `MAX_JSON_DEPTH = 128`). While `serde`'s derived struct deserializer rejects duplicate struct fields, `serde_json` silently accepts duplicate keys in `BTreeMap<String, NonNegRat>` (`claimed_bound.terms`, `hop.loss.terms`) with last-key-wins semantics! Thus a V1 certificate containing `"terms": {"dup": {"num": "999999", "den": "1"}, "dup": {"num": "0", "den": "1"}}` bypasses `prescan_strict_json` and is **accepted by `oven verify-cert --both` (`rc=0`)**, enabling parser-differential attacks against external JSON consumers that use first-key-wins. Expected: `prescan_strict_json` must run unconditionally before deserialization for all V1 single certs and cert arrays (matching V2).
- **Command & Verbatim Output (Repro + Control):**
  ```text
  # Repro (V1 with duplicate "dup" key in claimed_bound.terms):
  $ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain verify-cert v1_dup_terms.json --both
  == ProofOven Verify-Cert (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
  Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)
    cert[0] rust_ok=true lean_ok=true agreed=true blake3=f19397e5ffa8c1b0
  EXIT=0

  # Control (identical duplicate "dup" key in V2 claimed_bound.terms):
  $ compiler/target/release/oven --format plain verify-cert v2_dup_terms.json --rust
  == ProofOven Verify-Cert (ProofCertificateV2) [✗ REJECTED] ==
  Verdict  ✗ REJECTED (143 µs)
  Reason   [E_CERT_DUPLICATE_JSON_KEY] DuplicateJsonKey { key: "dup" }
  EXIT=3
  ```
- **Proposed Fix:** Run `proofoven_certcheck::check_certificate_json` (or expose and call `prescan_strict_json(&raw)`) unconditionally at the top of `cmd_verify_cert` (for V1 single certs and arrays) and enforce `MAX_JSON_BYTES` / `MAX_JSON_DEPTH` on V2/V3 arrays as well.

---

### `R3-BRG-08` — `oven bake --cert-v2` (and `--cert-v2 --certify-both`) Fails Open with `◌ PROOFED` (`rc=0`) When `emit_certcheck_v2` Returns Empty `[]`

- **Class:** `FAIL-OPEN`, `INCOMPLETE-SILENT` · **Severity:** **HIGH**
- **Location:** `compiler/crates/proofoven-cli/src/bake.rs:3233-3395` (`certify_prover_report_v2`):
  ```rust
  let mut all_accepted = !canonical_certs.is_empty();
  for (idx, cert) in canonical_certs.iter().enumerate() { ... }
  // When canonical_certs is empty: loop runs 0 times, verdict_impact remains None,
  // diagnostics remains empty, and lean_stage_note prints "rejected certificate(s)"!
  ```
- **Observed vs. Expected:** Whenever `emit_certcheck_v2` declines to fabricate a V2 certificate and returns `[]` (as happens on both `v1v2_valid.oven` and `m_v3_ok.oven`), `certify_prover_report_v2` sets `all_accepted = false` and `certificates_failed = prover_report.theorems.len()`, prints `Rust-Checked REJECTED certificate(s) (0 µs)` or `Both proofoven-certcheck V2 and live Lean 4 rejected certificate(s)` (without even invoking Lean 4!), writes `[]` to `--emit-cert`, **adds zero error diagnostics, leaves `verdict_impact = None`, and returns `◌ PROOFED` with exit code `0`**! Expected: failing to emit or verify a requested `--cert-v2` certificate must emit an explicit error diagnostic and return `◔ UNDERBAKED` (non-zero exit), never `◌ PROOFED` (`rc=0`) with a contradictory `"REJECTED"` note.
- **Commands & Verbatim Output:**
  ```text
  $ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain bake --cert-v2 --certify-both v1v2_valid.oven --emit-cert valid_v2.cert.json
  == ProofOven Bake [◌ PROOFED [149ms]] ==
    • Stage 4 (ProofCertificateV2 · GameIr + pRHL Kernel): Both proofoven-certcheck V2 and live Lean 4 rejected certificate(s) [cert-v2: valid_v2.cert.json]
  EXIT=0
  # Contents of valid_v2.cert.json: []

  $ PATH="$HOME/.elan/bin:$PATH" compiler/target/release/oven --format plain bake --cert-v2 m_v3_ok.oven
  == ProofOven Bake [◌ PROOFED [143ms]] ==
    • Stage 4 (ProofCertificateV2 · GameIr + pRHL Kernel): ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel) Rust-Checked REJECTED certificate(s) (0 µs)
  EXIT=0
  ```
- **Control:** `bake --certify-both v1v2_valid.oven` (V1) emits 1 valid cert and runs live Lean 4 (2386 ms).
- **Family Search:** Identical empty-`canonical_certs` loop bug exists in V1 `certify_prover_report` (`bake.rs:3670-3815`).
- **Proposed Fix:** When `canonical_certs.is_empty()` and `!prover_report.theorems.is_empty()` in Stage 4 (V1 or V2), emit an explicit `DiagnosticEnvelope::error("E_CERT_EMIT_FAILED", OvenVerdict::Underbaked, ...)` and set `verdict_impact = Some(OvenVerdict::Underbaked)` rather than silently exiting `0` with a misleading `"Both ... rejected"` banner.

---

### `R3-BRG-09` — Custom `.oven` Attack Plugins: Ignored by `oven bake`, False Positives via Raw AST JSON Substring Matching (`"span"`), and Missed `MD5` in `test`/`theorem`/`impl`

- **Class:** `FAIL-OPEN`, `SOUND-FN`, `ROBUSTNESS` · **Severity:** **HIGH**
- **Locations:**
  - `compiler/crates/proofoven-cli/src/bake.rs:4054`: `cmd_bake` calls `DetectorRegistry::validate_oven_plugins(&loaded.ast)` (schema validation only) and **never calls `load_oven_plugins` / `run_filtered_many`**.
  - `compiler/crates/proofoven-cryptanalysis/src/plugin_registry.rs:1066-1111`:
    ```rust
    fn decl_name_and_text(decl: &TopDecl) -> Option<(String, String)> {
        let name = match decl {
            TopDecl::Protocol { name, .. } | TopDecl::Fn { name, .. } | TopDecl::Scheme { name, .. }
            | TopDecl::ZkTx { name, .. } | TopDecl::Stub { name, .. } | TopDecl::SBox { name, .. }
            | TopDecl::Functionality { name, .. } | TopDecl::Game { name, .. } | TopDecl::Reduction { name, .. } => name.clone(),
            _ => return None, // Silently drops Test, Theorem, Lemma, Impl, Constant!
        };
        let text = serde_json::to_string(decl).unwrap_or_default(); // Matches JSON keys like "span", "ident", "assign"!
    ```
- **Observed vs. Expected:**
  1. **`oven bake` never executes user plugins (fail-open):** On `plugin_bugs.oven` declaring `detector MustVerify on proto: severity = "error"; require_verify = true` against `CleanProto` (which has no `verify`), `oven attack --plugin MustVerify` reports `[E_MUST_VERIFY | error]` (`rc=5`), while `oven bake` ignores the plugin completely and returns **`◌ PROOFED` (`rc=0`)**! Likewise `oven bake examples/10_custom_attack_plugins.oven` returns `○ NO CLAIMS` (`rc=0`) without running `NoLegacyCrypto` or `MinSecurityPolicy`.
  2. **False positives on Rust AST JSON keys:** Because `ForbidPatterns` searches `serde_json::to_string(decl)` with `.contains(...)`, `forbid = ["span"]` (or `"assign"`, `"ident"`, `"int"`, `"call"`, `"node"`) falsely triggers `[E_AST_JSON_FP | error]` (`rc=5`) on a completely clean protocol!
  3. **False negatives on `test` / `theorem` / `impl` / `constant`:** Because `decl_name_and_text` returns `None` for `TopDecl::Test`, `TopDecl::Theorem`, `TopDecl::Impl`, and `TopDecl::Constant`, `attack_model BanMd5 on all: forbid = ["MD5"]` returns **`NO ATTACK FOUND WITHIN MODEL` (`rc=0`)** even though `test "hidden_md5": h = MD5(hex"00")` is in the same file (and `oven bake` itself prints `W_BROKEN_PRIMITIVE` for that exact line!).
- **Commands & Verbatim Output:**
  ```text
  # 1. False positive via serialized Rust AST JSON key "span":
  $ compiler/target/release/oven --format plain attack plugin_bugs.oven --plugin AstJsonFp
  == ProofOven Attack [FINDINGS DETECTED [254ms]] ==
    #1: [E_AST_JSON_FP | error | AstJsonFp | protocol | static] target=`CleanProto` — Plugin `AstJsonFp`: disallowed primitive/mode/pattern `span` detected in `CleanProto`.
  EXIT=5

  # 2. False negative: BanMd5 misses MD5(...) in test block:
  $ compiler/target/release/oven --format plain attack plugin_bugs.oven --plugin BanMd5
  == ProofOven Attack [NO WITNESS [255ms]] ==
  Result  NO ATTACK FOUND WITHIN MODEL
  EXIT=0

  # 3. Control (MustVerify triggers under attack, rc=5), yet `bake` ignores it (PROOFED, rc=0):
  $ compiler/target/release/oven --format plain attack plugin_bugs.oven --plugin MustVerify
  == ProofOven Attack [FINDINGS DETECTED [264ms]] ==
    #1: [E_MUST_VERIFY | error | MustVerify | protocol | static] target=`CleanProto` — Plugin `MustVerify`: protocol `CleanProto` is missing a `verify` check.
  EXIT=5
  $ compiler/target/release/oven --format plain bake plugin_bugs.oven
  == ProofOven Bake [◌ PROOFED [228ms]] ==
  EXIT=0
  ```
- **Proposed Fix:** (1) Walk structured AST identifiers, call targets, and string literals (never `serde_json::to_string(decl)`) across **all** `TopDecl` variants including `Test`/`Theorem`/`Impl`/`Constant`; (2) execute in-file `detector` / `attack_model` plugins during `oven bake` Stage 2 (or emit a clear diagnostic / `--plugin` flag on `oven bake` so users are not misled that declared policy plugins were enforced during baking).

---

### `R3-BRG-10` — Multi-Theorem `bake.rs` Orchestration Gaps: `--export-lean` Drops Theorems #1..N (V2/V3) and Mixed V3+V1 Files Drop V1 Certification

- **Class:** `INCOMPLETE-SILENT`, `ROBUSTNESS` · **Severity:** **MED**
- **Locations:**
  - `compiler/crates/proofoven-cli/src/bake.rs:3016-3028` (V3 `--export-lean`: `if let Some(first) = v3_certs.first()`) and `bake.rs:3212-3228` (V2 `--export-lean`: `if let Some(first) = canonical_certs.first()`).
  - `compiler/crates/proofoven-cli/src/bake.rs:3558-3560` (`if !opts.cert_v2 && prover_report.theorems.iter().any(theorem_targets_v3) { return certify_prover_report_v3(...); }`) and `bake.rs:2812` (`if !theorem_targets_v3(thm) { all_theorems_v3_certified = false; continue; }`).
- **Observed vs. Expected:**
  1. **`--export-lean` silently drops theorems #1..N:** On `multi_v3.oven` (two valid Slice-3 theorems `v3_thm_one` and `v3_thm_two`), `oven bake --export-lean exp_v3 --emit-cert multi_v3.json` emits **2 certificates** in `multi_v3.json` (`['v3_thm_one', 'v3_thm_two']`) and prints `verified 2 cert(s)`, yet `exp_v3/multi_v3.v3.lean` contains **only `v3_thm_one`** (`v3_thm_two` is silently dropped!). The same `.first()` truncation occurs for `--cert-v2 --export-lean`. (Control: V1 `--export-lean` emits both theorems.)
  2. **Mixed V3 + V1 L3 files skip V1 certification entirely:** On `mixed_v3_v1.oven` (containing one valid V3 Slice-3 theorem `v3_sim_thm` and one valid V1 `by egg` theorem `v1_egg_thm`), `bake.rs:3558` sees `.any(theorem_targets_v3)` and dispatches the **entire file** to `certify_prover_report_v3`, which skips `v1_egg_thm` completely (never running V1 `proofoven-certcheck` on it and omitting it from `--emit-cert`).
- **Commands & Verbatim Output:**
  ```text
  # 1. Multi-theorem V3 --export-lean drops v3_thm_two:
  $ compiler/target/release/oven --format plain bake multi_v3.oven --export-lean exp_v3 --emit-cert multi_v3.json
  == ProofOven Bake [✓ BAKED [171ms]] ==
    • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ... verified 2 cert(s) → exp_v3/multi_v3.v3.lean [cert-v3: multi_v3.json]
  EXIT=0
  # multi_v3.json has count=2: ['v3_thm_one', 'v3_thm_two']
  # exp_v3/multi_v3.v3.lean only contains: "Theorem: v3_thm_one (P_One realizes F_One)"

  # 2. Mixed V3 + V1 file leaves v1_egg_thm uncertified and absent from --emit-cert:
  $ compiler/target/release/oven --format plain bake mixed_v3_v1.oven --emit-cert mixed.cert.json
  == ProofOven Bake [◌ PROOFED [171ms]] ==
    • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): Not all theorems in file have V3 semantic certificates (Spec 15 F1) [cert-v3: mixed.cert.json]
  EXIT=0
  ```
- **Proposed Fix:** (1) Emit one `.lean` module per certificate (e.g., `<stem>_<thm>.v3.lean` or concatenated namespaced modules) in both V2 and V3 `--export-lean`; (2) dispatch Stage 4 certification **per theorem** (V3 for V3-targeted theorems, V1/V2 for game-hop theorems) so mixed files certify and emit certificates for every theorem.

---

## 3. Parity & CLI-Flag Matrix (What Held Up Cleanly vs. Diverged)

| Area / Flag / Check | Tested Input(s) | Outcome | Status |
|---|---|---|---|
| `NonNegRat` JSON parsing (`rat.rs`) | `"+1"`, `"-0"`, `"1/0"`, `" 1"`, `"1e2"`, `"00"/"01"` | All invalid forms cleanly rejected (`rc=1`); `"00"/"01"` canonicalized to `0/1` with Rust+Lean parity (`rc=0`) | **Solid** |
| `emit.rs` Lean injection hygiene | `sanitize_module_name`, `sanitize_ident` (55+ Lean keywords), `lean_string` (`\`, `"`, `\n`, `\r`, `\t`, `< 0x20`) | No block-comment (`/-`/`-/`) or identifier injection vector found in `emit.rs` | **Solid** |
| `CoreV3` / `CoreV3Mac` / `CoreV3Sim` / `CoreV3Hybrid` block-comment sanitization | `sanitize_lean_block_comment_field` in all 5 `core_v3*.rs` emitters | Properly strips/neutralizes `/-` and `-/` | **Solid** |
| `oven bake --quantum` on classical DDH V3 Slice 1 | `tests/phase11_slice1/elgamal_ind_cpa_v3.oven` | Classical: `✓ BAKED` (`rc=0`); `--quantum`: `🔥 BURNT` (`rc=5`, `0.0 b`, Shor diagnostic) | **Solid** |
| `oven bake --no-certify` & `--strict --no-certify` | `m_v3_ok.oven` (L3 V3 Slice 3) | `--no-certify`: `◌ PROOFED` (`rc=0`); `--strict --no-certify`: `◌ PROOFED` (`rc=2`) | **Solid** |
| `oven bake --strict` on valid L3 V3 | `m_v3_ok.oven` | Automatically invokes live Lean 4 (`Dual-Certified`, `rc=0`); `--strict --no-lean` stays Rust-only (`rc=0`) | **Solid** |
| `oven bake --level L0/L1/L2/L3` override | `m_v3_ok.oven` (`level L3`), `l1_admit.oven` (`level L1`) | Never downgrades a `level L3` file below L3 (`max(file, cli)`); `--level L3` upgrades `l1_admit.oven` from `◐ PAR-BAKED` to `◔ UNDERBAKED` | **Solid** |
| Multi-theorem mixed verdicts (`bake.rs`) | `BAKED+BURNT`, `BAKED+UNDERBAKED`, `OK+PAR-BAKED (L2)` | Correctly reports worst verdict: `🔥 BURNT` (`rc=5`), `◔ UNDERBAKED` (`rc=3`), `◐ PAR-BAKED` (`rc=0` / `--strict` `rc=2`) | **Solid** |
| Duplicate `protocol` across modules | `m_multimod_v3_elgamal` protocol twin (`m_multimod_v3_exploit.oven`) | Properly blocked by `E_ADEQ_PROTOCOL_IDENTITY_MISMATCH` (`◔ UNDERBAKED`, `rc=3`) | **Solid** |
| `examples/10_custom_attack_plugins.oven` under `oven attack --plugin` | `--plugin NoLegacyCrypto`, `--plugin MinSecurityPolicy` | Both plugins execute and detect `ECB_encrypt`, `MD5`, `lambda=80`, missing `verify` (`rc=5`) | **Solid (under `attack`)** |
| `CryptoExpr.substExpr` Rust vs Lean parity | V1 `rw_sample_commute`, V2 `BijectiveSample` | **DIVERGED** in both directions (unsound unbinding in Rust; unsound capture in Lean) | **`R3-BRG-02` (CRIT)** |
| `CoreV3Correct` shift/overflow parity | `1 << 128 == 0`, `1 >> 128 == 0` | **DIVERGED** in both directions (`u128` vs `Nat`) | **`R3-BRG-04` (HIGH)** |
| `ReductionV2` zero-coeff terms & Unicode NBSP parity | `terms: {"unrelated": 0/1}`, `"\u{00A0}"` | **DIVERGED** (`rust_ok=false, lean_ok=true`, `E_CERTCHECK_LEAN_DIVERGENCE`) | **`R3-BRG-06` (HIGH)** |
| `verify-cert --source --both` (V1, V2, V3Correct) | `✗ RAW` / `level L0` / mutated fields / omitted broken theorem or scheme | **FAIL-OPEN** (`✓ ACCEPTED`, `rc=0`) | **`R3-BRG-03` (CRIT)** |
| V1 `cmd_verify_cert` JSON duplicate-key prescan | Duplicate key in `claimed_bound.terms` | **FAIL-OPEN** (`✓ PARITY ACCEPTED`, `rc=0`; V2 rejects cleanly) | **`R3-BRG-07` (HIGH)** |
| `cook --to lean --verify` (`emit.rs`) | L3 0-theorem secret-leaking proto; L2 `🔥 BURNT` admit | **VACUOUSLY VERIFIED** in live Lean 4 (`rc=0`) | **`R3-BRG-05` (HIGH)** |
| `bake --cert-v2` / `--cert-v2 --certify-both` on empty certs | `v1v2_valid.oven`, `m_v3_ok.oven` | **FAIL-OPEN** (`◌ PROOFED`, `rc=0` while printing `REJECTED`) | **`R3-BRG-08` (HIGH)** |
| Multi-module `scheme` (V3) & `game` (V1) scoping | `m_multimod_v3_elgamal_rev.oven`, `m_multimod_exploit.oven` | **BROKEN** (`✓ BAKED` on plaintext-leaking ElGamal; `Dual-Certified` on `m === k`) | **`R3-BRG-01` (CRIT)** |
| Custom plugins under `bake` + AST JSON matching + `test` scope | `plugin_bugs.oven` (`AstJsonFp`, `BanMd5`, `MustVerify`) | **BROKEN** (`bake` ignores plugins; FP on `"span"`; misses `MD5` in `test`) | **`R3-BRG-09` (HIGH)** |
| Multi-theorem `--export-lean` (V2/V3) & mixed V3+V1 | `multi_v3.oven`, `mixed_v3_v1.oven` | Drops theorems #1..N in `--export-lean`; skips V1 certification in mixed files | **`R3-BRG-10` (MED)** |
