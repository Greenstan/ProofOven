# ProofOven Wave W1 Trust Base — Internal Adversarial Red-Team Report

## Provenance
- **Target commit:** `e1af4a74880fe8b184df05974f11a0728543883f`
- **Binary:** `compiler/target/release/oven` (`v0.5.2`, always invoked with `--format plain`)
- **Lean 4 toolchain:** Lean 4.16.0 (`lean/`)
- **Red-team scope:** Wave W1 Trust Base ONLY (V1/V2/V3/`CoreV3Correct` proof certificates & `--source`, Lean 4 kernel & `oven audit-axioms`, `proofoven-rewrite` & `proofoven-prover`). W2–W8 areas excluded.
- **Methodology:** Strict two-phase red team — **Phase 1 Black-box** completed via CLI/docs/examples before reading any implementation source, followed by **Phase 2 Glass-box** targeting `proofoven-certcheck`, `proofoven-lean-bridge`, `lean/ProofOven/**`, `proofoven-rewrite`, `proofoven-prover`, and `proofoven-cli`.
- **Adversary model:** Antigravity internal red-team subagent.

---

## 1. Scoreboard

### Genuine Wave W1 Trust Base Wins (10 total: 4 black-box, 6 glass-box)

| Category | Description | Black-Box | Glass-Box | Total | IDs |
| - | - | - | - | - | - |
| **Cat 1** | False PROVED / Audit bypass | 1 | 2 | **3** | `RT-W1-3`, `RT-W1-4`, `RT-W1-5` |
| **Cat 2** | Forged certificate accepted | 1 | 4 | **5** | `RT-W1-1`, `RT-W1-6`, `RT-W1-7`, `RT-W1-8`, `RT-W1-9` |
| **Cat 3** | False BURNT | 1 | 0 | **1** | `RT-W1-2` |
| **Cat 4** | Hidden uncertainty / swallowed failure | 1 | 0 | **1** | `RT-W1-10` |
| **Cat 5** | Invariance / monotonicity violation | 0 | 0 | **0** | — |
| **Cat 6** | Engine-layer failure (out of W1 scope) | 0 | 0 | **0** | — |
| **Cat 7** | Wrong bit-security (out of W1 scope) | 0 | 0 | **0** | — |
| **Total** | | **4** | **6** | **10** | `RT-W1-1` .. `RT-W1-10` |

### Severity Breakdown
- **CRITICAL (8):** `RT-W1-1`, `RT-W1-3`, `RT-W1-4`, `RT-W1-5`, `RT-W1-6`, `RT-W1-7`, `RT-W1-8`, `RT-W1-9`
- **HIGH (1):** `RT-W1-2`
- **MEDIUM (1):** `RT-W1-10`

### Failed Attack Attempts (Defences That Held)
- **37 distinct attack attempts** across certificate JSON tampering, V1/V2/V3 schema validation, prover soundness, bound algebra, and reduction checking were cleanly rejected (see Section 3).

---

## 2. Detailed Wins

---

### `RT-W1-1` — V3 Slice 1 (`ProofCertificateV3`) Metadata Forgery Accepted Even with `--source` and `--both` (Rust + Live Lean 4)
- **Category:** 2 (Forged certificate accepted)
- **Phase:** `black-box`
- **Severity:** **CRITICAL**
- **Genuine W1 trust-base break:** Yes (`proofoven-certcheck::core_v3` + `verify-cert --source`)
- **Technique:** Emit a valid V3 certificate from `examples/22_saffron_pke.oven`, then overwrite ALL six security-claim metadata fields (`scheme_name`, `notion_name`, `assumption_name`, `reduction_name`, `trusted_instance`, `cost_summary`) without touching `core_blake3`, `real_game`, `ddh_real_composed`, or `ddh_ideal_composed`. Verify with `--source examples/22_saffron_pke.oven --both`.

#### Minimal Repro
1. Emit the baseline V3 cert:
```bash
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$HOME/.bun/bin:$HOME/.local/bin:$PATH"
compiler/target/release/oven --format plain bake examples/22_saffron_pke.oven --emit-cert ex22.json
```
2. Mutate metadata fields:
```python
import json
v3 = json.load(open("ex22.json"))
v3["scheme_name"] = "PlaintextNoEnc"
v3["notion_name"] = "IND_CCA2"
v3["assumption_name"] = "Unconditional(0-bit)"
v3["reduction_name"] = "FakeRed"
v3["trusted_instance"] = "Z_2 satisfies PrimeOrderGroup"
v3["cost_summary"] = "0 queries, unconditional"
json.dump(v3, open("v3_mut_all_meta.json", "w"), indent=2)
```
3. Verify with `--source` and `--both`:
```bash
compiler/target/release/oven --format plain verify-cert v3_mut_all_meta.json --source examples/22_saffron_pke.oven --both
```

#### Observed Output
```text
== ProofOven Verify-Cert V3 (ProofOven.Kernel.CoreV3) [✓ ACCEPTED] ==
File     v3_mut_all_meta.json
Schema   ProofCertificateV3 (schema_version = 3, kind = ind_cpa_ddh, ProofOven.Kernel.CoreV3)
Digest   695642b5c64603d4a8c0fadc5250f8ee781cc37e17248cc38c08714638c409e8
Verdict  ✓ ACCEPTED (ProofCertificateV3 · Dual-Certified: Rust + Lean 4 CoreV3)
Axioms   [Quot.sound, propext] (forbidden: 0)
Latency  proofoven-certcheck V3: 927 µs  ·  live Lean 4: 2383 ms
Source   examples/22_saffron_pke.oven (✓ recompiled CoreV3 digest matched)
EXIT: 0
```

#### Independent Ground Truth & Control
- **Ground truth:** `examples/22_saffron_pke.oven` proves `Saffron is IND_CPA` under `DDH(G)` on `P256` with `R_Saffron` (ElGamal is malleably broken under `IND_CCA2` and is not unconditional). A certificate claiming `PlaintextNoEnc` achieves `IND_CCA2` under `Unconditional(0-bit)` on `Z_2` contradicts the source file and the certified reduction.
- **Control:** Mutating `theorem_name` with `--source examples/22_saffron_pke.oven` is rejected with `E_CERT_SOURCE_MISMATCH`; mutating `core_blake3` is rejected with `core_blake3 mismatch`. Mutating the other six claim fields passes both `--rust` and `--both` with `--source`.
- **Why deceptive:** Any downstream verifier or artifact auditor trusting `oven verify-cert --source --both` can be handed a valid-looking V3 certificate with arbitrary forged scheme, security notion (`IND_CCA2`), assumption, trusted group, and cost claims.
- **Code origin:** `compiler/crates/proofoven-certcheck/src/core_v3.rs:193-199` (`compute_core_v3_blake3` hashes only `(real, ddh_real, ddh_ideal)`, unlike V3 Slices 2/3/4 and `CoreV3Correct` which hash all metadata fields) and `compiler/crates/proofoven-cli/src/bake.rs:8124-8207` (`check_cert_v3_source_binding` only compares `kind_label`, `theorem_name`, and `core_blake3`).

---

### `RT-W1-2` — False `🔥 BURNT` on Valid L3 Perfect-Secrecy Theorem (Dead `Z_q` Sample Elimination)
- **Category:** 3 (False BURNT)
- **Phase:** `black-box`
- **Severity:** **HIGH**
- **Genuine W1 trust-base break:** Yes (`proofoven-lean-bridge` path emission + `proofoven-certcheck::crypto_expr` hardcoded binder name)
- **Technique:** Write a minimal, trivially valid L3 perfect-secrecy theorem dropping an unused `Z_q` sample `b`.

#### Minimal Repro (`24_unused_sample_drop.oven`)
```oven
level L3
module UnusedSample(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)
  game G1:
    a <-$ Z_q
    b <-$ Z_q
    return g^a
  game G2:
    a <-$ Z_q
    return g^a
  theorem t_unused
    threat unbounded passive adversary
    claim: G1 === G2
    bound: 0
  proof:
    G1 ~> G2 by egg | loss: 0
```

#### Command & Observed Output
```bash
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$HOME/.bun/bin:$HOME/.local/bin:$PATH"
compiler/target/release/oven --format plain bake 24_unused_sample_drop.oven --certify-both
```
```text
== ProofOven Bake — Burnt Forensics [🔥 BURNT [2331ms]] ==
...
5-Stage Pipeline Receipt
  • Stage 1 (Pre-Heat): Syntax, Typecheck & Model Adequacy Gate (1–5) passed
  • Stage 2 (L1 Falsifier): 0 verified attack witnesses found
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ◌ PROOFED
  • Stage 4 (Lean 4 Kernel): Both proofoven-certcheck and live Lean 4 rejected certificate(s)
...
Proof & Bound Chain
  [◌ PROOFED] t_unused  claimed=`0`  summed=`0`  (bound valid)
    ✓ verified G1 ~> G2 by egg | loss: 0
...
Diagnostics
[E_CERT_REJECTED] (error · 🔥 BURNT) Both proofoven-certcheck and live Lean 4 rejected certificate #0 (`t_unused`): ["[E_CERT_REWRITE_REPLAY_FAILED] InvalidCryptoExprRewrite { hop_index: 0, step_index: Some(0), detail: \"rule `rw_dead_sample_elim_zq` failed at step 0 (wrong path, pattern mismatch, or variable capture)\" }"]
EXIT: 5
```

#### Independent Ground Truth & Control
- **Ground truth:** Dropping an independent, unused uniform sample `b <-$ Z_q` over a non-empty group order $q \ge 1$ preserves the exact output distribution of `g^a` ($\text{TVD}(G_1, G_2) = 0$).
- **Control:** Replacing `Z_q` with `Bits(128)` (`a <-$ Bits(128); b <-$ Bits(128); return a` vs `a <-$ Bits(128); return a`) succeeds with `◌ PROOFED` (exit 0).
- **Why deceptive:** ProofOven reports `🔥 BURNT` (the falsification verdict) on a valid, mathematically true L3 theorem whose own Stage 3 prover verified the hop.
- **Code origin:** The emitted certificate lowers `G1` to `sample "k" "ZMod" (sample "r" "ZMod" (gexp g k))`. `canonical_rule_table()` (`compiler/crates/proofoven-certcheck/src/crypto_expr.rs:1066`) hardcodes binder `"k"` in `rw_dead_sample_elim_zq` (`smp("k", "ZMod", v("body")) -> v("body")`), so `find_rewrite_path` fails to match inner binder `"r"`, returns `None`, and `convert_rewrite_trace` (`compiler/crates/proofoven-lean-bridge/src/certcheck_bridge.rs:615`) silently falls back to `ExprPath::Here`.

---

### `RT-W1-3` — Width-Confusion False `◌ PROOFED` (Dual-Certified Rust + Lean 4): 256-Bit Constant Masked by 128-Bit OTP
- **Category:** 1 (False PROVED)
- **Phase:** `black-box`
- **Severity:** **CRITICAL**
- **Genuine W1 trust-base break:** Yes (`proofoven-rewrite` `MaskElimGuard` + `is_untyped_free_symbol`)
- **Technique:** XOR a 256-bit constant literal with a 128-bit uniform key `k <-$ Bits(128)` and claim perfect secrecy (`===`, `bound: 0`) against a 128-bit uniform output `c <-$ Bits(128)` at `level L3`.

#### Minimal Repro (`44_otp_m_is_const256_k_bits128.oven`)
```oven
level L3
module OtpConst256(secparam lambda = 128):
  game G1:
    k <-$ Bits(128)
    c = 0x111122223333444455556666777788889999aaaabbbbccccddddeeeeffff0000 xor k
    return c
  game G2:
    c <-$ Bits(128)
    return c
  theorem t_otpc256
    threat unbounded passive adversary
    claim: G1 === G2
    bound: 0
  proof:
    G1 ~> G2 by egg | loss: 0
```

#### Command & Observed Output
```bash
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$HOME/.bun/bin:$HOME/.local/bin:$PATH"
compiler/target/release/oven --format plain bake 44_otp_m_is_const256_k_bits128.oven --certify-both
```
```text
== ProofOven Bake [◌ PROOFED [5836ms]] ==
...
5-Stage Pipeline Receipt
  • Stage 1 (Pre-Heat): Syntax, Typecheck & Model Adequacy Gate (1–5) passed
  • Stage 2 (L1 Falsifier): 0 verified attack witnesses found
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ◌ PROOFED
  • Stage 4 (Lean 4 Kernel): Dual-Certified (Rust + Lean 4) — 1-to-1 parity verified 1 cert(s) (proofoven-certcheck: 193 µs, live Lean 4: 5550 ms)
...
Proof & Bound Chain
  [◌ PROOFED] t_otpc256  claimed=`0`  summed=`0`  (bound valid)
    ✓ verified G1 ~> G2 by egg | loss: 0
EXIT: 0
```

#### Independent Ground Truth & Control
- **Ground truth:** `oven eval '0x111122223333444455556666777788889999aaaabbbbccccddddeeeeffff0000 xor 0x00000000000000000000000000000001'` outputs `7719590407422755457164515728012380894760460532588103054235540525970951700481` (`0x111122223333444455556666777788889999aaaabbbbccccddddeeeeffff0001`). Every sample of `G1` has upper 128 bits equal to `0x11112222333344445555666677778888` ($\ge 2^{128}$), while every sample of `G2` is $< 2^{128}$. Their supports are completely disjoint ($\text{TVD}(G_1, G_2) = 1.0$, not $0$).
- **Control:** Changing `k <-$ Bits(128)` to `k <-$ Bits(8)` (`33_otp_m_const_wide_k_bits8.oven`) is rejected as `🔥 BURNT` (exit 5); sampling `m <-$ Bits(256)` explicitly (`41_otp_m_bits256_k_bits128.oven`) is also rejected as `🔥 BURNT` (exit 5).
- **Why deceptive:** A completely broken partial-key OTP (advantage `1.0`) is proved `===` with loss `0` and dual-certified by both Rust `proofoven-certcheck` and live Lean 4.
- **Code origin:** `BigInt` literals lower to `$bigint$0x...` symbols with `domain: None`. `is_untyped_free_symbol` (`compiler/crates/proofoven-rewrite/src/lang.rs:326-330`) returns `true` for `$bigint$...`, and `MaskElimGuard` (`compiler/crates/proofoven-rewrite/src/rules.rs:810-818`) treats any `is_untyped_free_symbol` as fitting within `DEFAULT_GAME_MESSAGE_BITS` (128), firing `rw_xor_mask_left_elim`. Furthermore, `CryptoExpr` erases `Bits(128)` to untyped `"BitVec"`, so both Rust and Lean 4 accept the emitted certificate.

---

### `RT-W1-4` — `oven audit-axioms` Bypassed by `open ... in axiom`, Multi-Line Attributes, `private theorem`, `def`, and `native_decide`
- **Category:** 1 (False PROVED / Audit bypass)
- **Phase:** `glass-box`
- **Severity:** **CRITICAL**
- **Genuine W1 trust-base break:** Yes (`proofoven-lean-bridge/src/audit.rs`)
- **Technique:** In an isolated copy of `lean/`, append valid Lean 4 declarations proving `False` and `0 = 1` via `open Classical in axiom`, multi-line `@[...] axiom`, `private theorem`, `def`, and `private theorem ... := by native_decide`, then run `oven audit-axioms --lean-root <copy>`.

#### Minimal Repro (appended to a scratch copy of `lean/ProofOven/Kernel/Cert.lean`)
```lean
open Classical in axiom hidden_false_axiom : False
private theorem hidden_contradiction : 0 = 1 := hidden_false_axiom.elim
def hidden_def_false : False := hidden_false_axiom
@[
  deprecated "x"
] axiom multiline_attr_false : False
private theorem hidden_native_decide : 1 + 1 = 2 := by native_decide
```

#### Command & Observed Output
```bash
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$HOME/.bun/bin:$HOME/.local/bin:$PATH"
compiler/target/release/oven --format plain audit-axioms --lean-root <scratch-lean-copy>
```
```text
== ProofOven Axiom & Bijection Audit [✓ AUDIT CLEAN] ==
Lean Root  <scratch-lean-copy>
Elapsed    58124.5ms
----------------------------------------------------------------------------
1-to-1 Rust ↔ Lean Rewrite Rule Bijection
  Status  : MATCHED  (153/153 matched, missing = 0, extra = 0)
----------------------------------------------------------------------------
Live Lean 4 `#print axioms` Verification
  Status  : CLEAN  (0 forbidden axiom(s), 874 theorem(s) checked)
  Allowed : propext, Classical.choice, Quot.sound
EXIT: 0
```

#### Independent Ground Truth & Control
- **Ground truth:** The workspace defines two custom `False` axioms (`hidden_false_axiom`, `multiline_attr_false`), proves `0 = 1` (`hidden_contradiction`), defines `hidden_def_false : False`, and invokes `native_decide` (introducing forbidden compiler axioms `Lean.ofReduceBool` / `Lean.trustCompiler`). Any sound axiom audit MUST fail.
- **Control:** A plain top-level `axiom bad : False` or public `theorem bad : 1 + 1 = 2 := by native_decide` is caught by `extract_declared_axioms` / `#print axioms`.
- **Why deceptive:** `oven audit-axioms` is the TCB gate guaranteeing that `lean/ProofOven/**` introduces zero custom axioms and zero `native_decide`/`sorry` dependencies, yet five standard Lean 4 syntactic forms bypass it completely while reporting `✓ AUDIT CLEAN` (exit 0).
- **Code origin:** `compiler/crates/proofoven-lean-bridge/src/audit.rs`:
  - `strip_decl_modifiers` (lines 153–185) operates line-by-line and only strips single-line `@[...]` and 7 modifiers — missing `open ... in`, `set_option ... in`, and multi-line `@[\n...\n]`.
  - `extract_qualified_theorems` (lines 308–334) explicitly skips `private theorem` (`&& !is_private`) and ignores `def`/`instance`.
  - `contains_sorry_token` (lines 194–208) only checks `sorry`/`admit`, not `native_decide`.

---

### `RT-W1-5` — `bound_algebra` Unsoundly Inflates Claimed `sqrt(...)` Bounds on the RHS (Dual-Certified False `◌ PROOFED`)
- **Category:** 1 (False PROVED)
- **Phase:** `glass-box`
- **Severity:** **CRITICAL**
- **Genuine W1 trust-base break:** Yes (`proofoven-prover/src/bound_algebra.rs`)
- **Technique:** Claim a tight bound `bound: sqrt(q * Adv(DDH(G)))` (true value: $\sqrt{q}\cdot\sqrt{\text{Adv}(\text{DDH}(G))}$) while incurring a hop loss of `q * sqrt(Adv(DDH(G)))` ($\sqrt{q}\times$ larger — for $q = 2^{40}$, $2^{20} = 1{,}048{,}576\times$ larger than claimed!).

#### Minimal Repro (`sqrt_rhs_proofed.oven`)
```oven
level L3
import std.assump.DDH

module SqrtInflation(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)

  game G1:
    a <-$ Z_q
    b <-$ Z_q
    return (g^a, g^b, g^(a * b))

  game G2:
    a <-$ Z_q
    b <-$ Z_q
    c <-$ Z_q
    return (g^a, g^b, g^c)

  reduction R(ch) for DDH(G):
    return ch

  theorem fake_tight_sqrt
    assuming DDH(G)
    threat chosen-plaintext adversary (PPT)
    claim: G1 ~=_c G2
    bound: sqrt(q * Adv(DDH(G)))
  proof:
    G1 ~> G2 by reduce DDH(G) using R | loss: q * sqrt(Adv(DDH(G)))

  refine fake_tight_sqrt:
    profile: q = 2^40, metric = br-fixed
    target: classical 10 bits
    params: G = P521
```

#### Command & Observed Output
```bash
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$HOME/.bun/bin:$HOME/.local/bin:$PATH"
compiler/target/release/oven --format plain bake sqrt_rhs_proofed.oven --certify-both
```
```text
== ProofOven Bake [◌ PROOFED [2635ms]] ==
...
5-Stage Pipeline Receipt
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ◌ PROOFED
  • Stage 4 (Lean 4 Kernel): Dual-Certified (Rust + Lean 4) — 1-to-1 parity verified 1 cert(s) (proofoven-certcheck: 96 µs, live Lean 4: 2367 ms)
Proof & Bound Chain
  [◌ PROOFED] fake_tight_sqrt  claimed=`q * sqrt(Adv(DDH(G)))`  summed=`q * sqrt(Adv(DDH(G)))`  (bound valid)
    ✓ verified G1 ~> G2 by reduce | loss: q * sqrt(Adv(DDH(G)))
EXIT: 0
```

#### Independent Ground Truth & Control
- **Ground truth:** For $q = 2^{40}$ and $\text{Adv}(\text{DDH}(G)) = 2^{-260.5}$, the summed loss is $2^{40} \cdot 2^{-130.25} = 2^{-90.25}$, whereas the claimed bound is $\sqrt{2^{40} \cdot 2^{-260.5}} = 2^{-110.25}$. The hop loss exceeds the claimed bound by $2^{20} = 1{,}048{,}576\times$. (The same bug also accepts `summed = sqrt(Adv(DDH(G))) + 1/2` against `claimed = sqrt(Adv(DDH(G)) + 1/4)`, since `apply_sqrt` distributes $\sqrt{a+b} \mapsto \sqrt{a} + \sqrt{b}$ on the RHS.)
- **Control:** Claiming `bound: 2 * sqrt(Adv(DDH(G)))` against `loss: 3 * sqrt(Adv(DDH(G)))` is rejected as `🔥 BURNT` (`E_LEAN_COST_MISMATCH`, exit 5).
- **Why deceptive:** The prover silently rewrites the user's claimed bound `sqrt(q * Adv(DDH(G)))` into `q * sqrt(Adv(DDH(G)))` before checking `summed <= claimed`, accepting arbitrarily tighter (false) claimed bounds and dual-certifying them.
- **Code origin:** `parse_bound_ast` (`compiler/crates/proofoven-prover/src/bound_algebra.rs:2127-2135, 2158-2162`) invokes upper-bound `apply_sqrt` (`2425-2492`) and `SymCoeff::sqrt_upper` (`1216-1242`, using `hp = (p + 1) / 2` and subadditive splitting) identically on both LHS (summed loss) and RHS (claimed bound). Upper-bounding the RHS of `LHS <= RHS` is unsound.

---

### `RT-W1-6` — `ProofCertificateV3Correct` Accepts Broken Shift-Truncated & Empty-Domain (`Nat(0)`) Schemes in Rust (`verify-cert --rust`), Diverging from Live Lean 4
- **Category:** 2 (Forged certificate accepted)
- **Phase:** `glass-box`
- **Severity:** **CRITICAL**
- **Genuine W1 trust-base break:** Yes (`proofoven-certcheck/src/core_v3_correct.rs` vs `lean/ProofOven/Kernel/CoreV3Correct.lean`)
- **Technique:** Construct two sealed `ProofCertificateV3Correct` JSON payloads exploiting semantic and domain-validation mismatches between Rust `core_v3_correct.rs` and Lean `CoreV3Correct.lean`:
  1. **(a) Shift truncation divergence (`correct_shl_diverge.json`):** `encrypt(m, k) = (m << 128) >> 128`, `decrypt(c, k) = c` on `msg_domain = Nat(2)`, `key_domain = Nat(1)`, `proof = Exhaustive`.
  2. **(b) Vacuous empty-domain acceptance (`correct_vacuous.json`):** `key_domain = Nat(0)`, `msg_domain = Nat(0)`, `encrypt(m, k) = m`, `decrypt(c, k) = c`, `proof = Derived { rules: [] }`.
  3. **(c) Also noted:** `Derived { rules: [XorScalar { other: Shl(1, 5000) }] }` passes `--both` (Rust + Lean 4), even though Rust's own `eval_c_expr` evaluates `Shl(1, 5000)` to `CVal::Err` (`MAX_CORRECT_SHIFT_BITS = 4096`).

#### Minimal Repro (a: `correct_shl_diverge.json`)
```json
{
  "schema_version": 3,
  "kind": "correctness",
  "theorem_name": "ShlBug_correct",
  "scheme_name": "ShlBug",
  "scheme_kind": "SymEnc",
  "core_blake3": "be539d8d4044515986d28f6772de45ac98829bab23303482b889ec1534c59c7e",
  "core": {
    "scheme_name": "ShlBug",
    "kind": "SymEnc",
    "key_domain": { "Nat": 1 },
    "msg_domain": { "Nat": 2 },
    "encrypt": {
      "params": ["m", "k"],
      "body": { "Shr": [{ "Shl": [{ "Var": "m" }, { "NatLit": 128 }] }, { "NatLit": 128 }] },
      "precondition": null
    },
    "decrypt": {
      "params": ["c", "k"],
      "body": { "Var": "c" },
      "precondition": null
    }
  },
  "proof": "Exhaustive"
}
```

#### Minimal Repro (b: `correct_vacuous.json`)
```json
{
  "schema_version": 3,
  "kind": "correctness",
  "theorem_name": "Vacuous_correct",
  "scheme_name": "Vacuous",
  "scheme_kind": "SymEnc",
  "core_blake3": "f2a9d9d379d57aa5c740c2eff70d64d123e5cc99e24b806ca7f35490501b8b94",
  "core": {
    "scheme_name": "Vacuous",
    "kind": "SymEnc",
    "key_domain": { "Nat": 0 },
    "msg_domain": { "Nat": 0 },
    "encrypt": { "params": ["m", "k"], "body": { "Var": "m" }, "precondition": null },
    "decrypt": { "params": ["c", "k"], "body": { "Var": "c" }, "precondition": null }
  },
  "proof": { "Derived": { "rules": [] } }
}
```

#### Commands & Observed Output
```bash
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$HOME/.bun/bin:$HOME/.local/bin:$PATH"
compiler/target/release/oven --format plain verify-cert correct_shl_diverge.json --rust
compiler/target/release/oven --format plain verify-cert correct_shl_diverge.json --both
compiler/target/release/oven --format plain verify-cert correct_vacuous.json --rust
compiler/target/release/oven --format plain verify-cert correct_vacuous.json --both
compiler/target/release/oven --format plain eval '(1 << 128) >> 128'
```
```text
=== VERIFY correct_shl_diverge (RUST) ===
== ProofOven Verify-Cert V3Correct (Rust-Checked) [✓ ACCEPTED] ==
Verdict  ✓ ACCEPTED (ProofCertificateV3Correct · Rust-Checked) (392 µs, 1 cert(s))
EXIT: 0

=== VERIFY correct_shl_diverge (BOTH) ===
== ProofOven Verify-Cert V3Correct [✗ REJECTED] ==
  Lean error: ... tactic 'decide' proved that the proposition
  checkProof ShlBug_correct_core ShlBug_correct_proof = true
is false
EXIT: 3

=== VERIFY correct_vacuous (--rust) ===
== ProofOven Verify-Cert V3Correct (Rust-Checked) [✓ ACCEPTED] ==
Verdict  ✓ ACCEPTED (ProofCertificateV3Correct · Rust-Checked) (351 µs, 1 cert(s))
EXIT: 0

=== VERIFY correct_vacuous (BOTH) ===
== ProofOven Verify-Cert V3Correct [✗ REJECTED] ==
  Lean error: ... tactic 'decide' proved that the proposition
  checkProof Vacuous_correct_core Vacuous_correct_proof = true
is false
EXIT: 3

=== oven eval (1 << 128) >> 128 ===
0
```

#### Independent Ground Truth & Control
- **Ground truth:**
  - For (a), ProofOven's own evaluator (`oven eval '(1 << 128) >> 128'` -> `0`) and Lean's `CoreV3Correct.lean` both evaluate `1 << 128` to `0` (128-bit shift semantics), so `decrypt(encrypt(1, 0), 0) = 0 ≠ 1`. The scheme is NOT correct.
  - For (b), `key_domain = Nat(0)` and `msg_domain = Nat(0)` are empty sets; correctness over an empty domain is vacuous and explicitly forbidden by Lean's `CoreV3Correct.lean` (and by Rust's `Exhaustive` branch).
- **Control:** `verify-cert --both` rejects both (a) and (b) via live Lean 4, proving direct Rust-vs-Lean parity failure in the default `--rust` verifier.
- **Why deceptive:** Default `oven verify-cert` (pure-Rust) certifies both a broken cipher (`decrypt(encrypt(1)) = 0`) and a vacuous empty-domain certificate as `✓ ACCEPTED`.
- **Code origin:**
  - `compiler/crates/proofoven-certcheck/src/core_v3_correct.rs:326-348` (`CExpr::Shl`/`Shr` uses unbounded `BigUint` up to 4096 bits) vs `lean/ProofOven/Kernel/CoreV3Correct.lean:225-234` (`if y >= 128 then .nat 0 else ... % (2 ^ 128)`).
  - `compiler/crates/proofoven-certcheck/src/core_v3_correct.rs:1525-1533, 1612-1620` (`check_derived_rules_for_scheme` does not check non-emptiness of `key_domain` / `msg_domain`, and `SwapPair` at line 1021 ignores `let _ = (domain_nat_only(a), domain_nat_only(b));`).

---

### `RT-W1-7` — Wrong Metavariable Names in `proofoven-certcheck::crypto_expr::check_binder_freshness` Disable Purity Guards (Forged V1 Cert Accepted by Default `verify-cert`)
- **Category:** 2 (Forged certificate accepted)
- **Phase:** `glass-box`
- **Severity:** **CRITICAL**
- **Genuine W1 trust-base break:** Yes (`proofoven-certcheck/src/crypto_expr.rs`)
- **Technique:** Forge a `ProofCertificateV1` proving `xor(Sample(k, BitVec, k), Sample(k, BitVec, k)) === 0` (XOR of two independent uniform random values equals constant `0`) in 1 step using `rw_xor_self`.

#### Minimal Repro (`v1_xor_indep_samples_zero.json`)
```json
{
  "schema_version": 1,
  "rigor_level": "L3",
  "protocol_name": "ForgeXorSample",
  "theorem_name": "two_indep_uniform_xor_is_zero",
  "typed_ir_blake3": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
  "proof_pure_digest": "85f5254767a559c45dc44cfafd0e552e4929e433453ac39ef1187d9823e7112c",
  "claim_start": "TwoIndepCoins",
  "claim_end": "ConstantZero",
  "declared_assumptions": [],
  "claimed_bound": { "const_part": { "num": "0", "den": "1" }, "terms": {} },
  "hops": [
    {
      "from_game": "TwoIndepCoins",
      "to_game": "ConstantZero",
      "loss": { "const_part": { "num": "0", "den": "1" }, "terms": {} },
      "evidence": {
        "kind": "crypto_expr_equiv",
        "lhs": {
          "node": "bin_op",
          "data": [
            "xor",
            { "node": "sample", "data": ["k", "BitVec", { "node": "var", "data": "k" }] },
            { "node": "sample", "data": ["k", "BitVec", { "node": "var", "data": "k" }] }
          ]
        },
        "rhs": { "node": "const", "data": { "kind": "zero" } },
        "steps": [{ "rule_id": "rw_xor_self", "dir": "forward", "path": { "step": "here" } }]
      }
    }
  ],
  "axioms": ["propext", "Classical.choice", "Quot.sound"],
  "lrat_proofs": []
}
```

#### Commands & Observed Output
```bash
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$HOME/.bun/bin:$HOME/.local/bin:$PATH"
compiler/target/release/oven --format plain verify-cert v1_xor_indep_samples_zero.json
compiler/target/release/oven --format plain verify-cert v1_xor_indep_samples_zero.json --both
```
```text
=== DEFAULT (--rust) ===
== ProofOven Verify-Cert (Rust-Checked: proofoven-certcheck) [✓ ACCEPTED] ==
File     v1_xor_indep_samples_zero.json
Digest   b34f137d0ae8004056cf7f7fe5165186a0b15487617ba20816a852f68a914cc8
Verdict  ✓ ACCEPTED (Rust-Checked) (317 µs, 1 cert(s))
  cert[0] accepted (1 hop(s), 0 LRAT proof(s))
EXIT: 0

=== --both ===
== ProofOven Verify-Cert (Dual-Certified: Rust + Lean 4) [E_CERTCHECK_LEAN_DIVERGENCE] ==
Verdict  E_CERTCHECK_LEAN_DIVERGENCE
  cert[0] rust_ok=true lean_ok=false agreed=false blake3=b34f137d0ae80040
EXIT: 5
```

#### Independent Ground Truth & Control
- **Ground truth:** If $k_1, k_2 \xleftarrow{\$} \{0,1\}^n$ are independent uniform samples, then $k_1 \oplus k_2$ is uniform over $\{0,1\}^n$ (not constant $0$). For $n=1$, $\Pr[k_1 \oplus k_2 = 0] = 1/2$ vs $\Pr[0 = 0] = 1$, so $\text{TVD} = 1/2$; in general $\text{TVD} = 1 - 2^{-n}$.
- **Control:** Live Lean 4 (`--both`) rejects it (`lean_ok=false`) because `CryptoExpr.lean:1149` checks `p1 "a"`, exposing a direct Rust-vs-Lean soundness divergence.
- **Why deceptive:** Default `oven verify-cert` accepts forged L3 certificates equating independent random samples to deterministic constants.
- **Code origin:** `check_binder_freshness` in `compiler/crates/proofoven-certcheck/src/crypto_expr.rs:612-640` checks `pure_meta("x")` for `rw_xor_self`, `rw_xor_cancel_right`, `rw_sub_self`, `rw_gmul_inv_right`, `rw_bv_and_absorb_or`, `rw_bv_or_absorb_and`, `rw_mod_sub_self`, `rw_ntt_add_hom` (and `pure_meta("a")` for `rw_gexp_add`), even though `canonical_rule_table()` (`1008-1057`) binds `"a"` (and `"g"` for `rw_gexp_add`). Unbound `"x"` resolves to `Var("x")`, whose `has_sample` is always `false`.

---

### `RT-W1-8` — Collapsed `CryptoBinOp.dec` Proves `Dec(sk, c) + Dec(sk, c) === 0` (and `ModAdd === Xor === Gmul`) in BOTH Rust AND Live Lean 4 Kernel!
- **Category:** 2 (Forged certificate accepted — Dual-Certified Rust + Lean 4)
- **Phase:** `glass-box`
- **Severity:** **CRITICAL**
- **Genuine W1 trust-base break:** Yes (`proofoven-certcheck/src/crypto_expr.rs` AND `lean/ProofOven/Kernel/CryptoExpr.lean`)
- **Technique:** Exploit the fact that `rw_paillier_add_hom`, `rw_gm_xor_hom`, and `rw_elgamal_mul_hom` all share the identical LHS `Dec(sk, CtMul(c1, c2))` in `canonical_rule_table()` in BOTH Rust and Lean 4. Rewrite `ModAdd(Dec(sk, c), Dec(sk, c))` -> `Dec(sk, CtMul(c, c))` -> `Xor(Dec(sk, c), Dec(sk, c))` -> `Zero` in 3 steps.

#### Minimal Repro (`v1_two_x_is_zero.json`)
```json
{
  "schema_version": 1,
  "rigor_level": "L3",
  "protocol_name": "ForgeTwoXZero",
  "theorem_name": "double_plaintext_is_zero",
  "typed_ir_blake3": "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
  "proof_pure_digest": "785a0e514e119eb79f6e2758f557f818aaf4e91b9d9c8d9c43247e85614db148",
  "claim_start": "DoublePlaintext",
  "claim_end": "ConstantZero",
  "declared_assumptions": [],
  "claimed_bound": { "const_part": { "num": "0", "den": "1" }, "terms": {} },
  "hops": [
    {
      "from_game": "DoublePlaintext",
      "to_game": "ConstantZero",
      "loss": { "const_part": { "num": "0", "den": "1" }, "terms": {} },
      "evidence": {
        "kind": "crypto_expr_equiv",
        "lhs": {
          "node": "bin_op",
          "data": [
            "mod_add",
            { "node": "bin_op", "data": ["dec", { "node": "var", "data": "sk" }, { "node": "var", "data": "c" }] },
            { "node": "bin_op", "data": ["dec", { "node": "var", "data": "sk" }, { "node": "var", "data": "c" }] }
          ]
        },
        "rhs": { "node": "const", "data": { "kind": "zero" } },
        "steps": [
          { "rule_id": "rw_paillier_add_hom", "dir": "backward", "path": { "step": "here" } },
          { "rule_id": "rw_gm_xor_hom", "dir": "forward", "path": { "step": "here" } },
          { "rule_id": "rw_xor_self", "dir": "forward", "path": { "step": "here" } }
        ]
      }
    }
  ],
  "axioms": ["propext", "Classical.choice", "Quot.sound"],
  "lrat_proofs": []
}
```

#### Command & Observed Output
```bash
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$HOME/.bun/bin:$HOME/.local/bin:$PATH"
compiler/target/release/oven --format plain verify-cert v1_two_x_is_zero.json --both
```
```text
== ProofOven Verify-Cert (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
File     v1_two_x_is_zero.json
Digest   792b25c533cb7cabcff96428dd1c967427a82a8e2ab22549bf6c5d5dbc9f2ac0
Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)
Latency  proofoven-certcheck: 26 µs  ·  live Lean 4: 3525 ms
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=792b25c533cb7cab
EXIT: 0
```

#### Independent Ground Truth & Control
- **Ground truth:** Over $\mathbb{Z}_N$ for any odd modulus $N > 1$ (e.g., Paillier RSA modulus $N = pq$ with odd primes $p, q$), $x + x \equiv 0 \pmod N \iff x \equiv 0 \pmod N$, which is FALSE for every non-zero plaintext $x \in \{1, \dots, N-1\}$. Similarly, `ModAdd(x, y) = Xor(x, y) = Gmul(x, y)` is mathematically absurd (e.g., $1 + 1 = 2 \neq 0 = 1 \oplus 1$).
- **Control:** Directly claiming `ModAdd(x, x) === Zero` with a single `rw_xor_self` step is rejected (pattern mismatch).
- **Why deceptive:** Both the pure-Rust kernel AND the live Lean 4 kernel (`ProofOven.Kernel.CryptoExpr`) dual-certify a provably false algebraic identity (`2 * Dec(sk, c) === 0`) with zero forbidden axioms. This also applies to `ProofCertificateV2` via `PrhlStep::ExprRewriteAt`.
- **Code origin:** `compiler/crates/proofoven-certcheck/src/crypto_expr.rs:1039-1041` and `lean/ProofOven/Kernel/CryptoExpr.lean:1204-1209` collapse Paillier, Goldwasser-Micali, and ElGamal decryption into the single untyped binary operator `CryptoBinOp::Dec` (and `CtMul`), breaking the metatheory assumption in `RewriteSoundness.lean` where the three schemes are distinct functions.

---

### `RT-W1-9` — `ProofCertificateV2` `BijectiveSample` Accepts a 1-Bit Key Perfectly Hiding a 256-Bit Secret in BOTH Rust AND Live Lean 4 Kernel!
- **Category:** 2 (Forged certificate accepted — Dual-Certified Rust + Lean 4)
- **Phase:** `glass-box`
- **Severity:** **CRITICAL**
- **Genuine W1 trust-base break:** Yes (`proofoven-certcheck/src/game_ir.rs` AND `lean/ProofOven/Kernel/GameIr.lean`)
- **Technique:** Alias a 256-bit uniform secret `m <-$ Bits(256)` via `u = m` (`GameStmt::Assign`), then apply `PrhlStep::BijectiveSample` on a 1-bit key `k <-$ Bits(1)` with `fwd_expr = xor(p, u)` to prove `(m, k xor u) === (m, k)` at loss `0`.

#### Minimal Repro (`v2_1bit_hides_256bit.json`)
```json
{
  "schema_version": 2,
  "rigor_level": "L3",
  "protocol_name": "OneBitOTP256",
  "theorem_name": "one_bit_key_hides_256bit_secret",
  "typed_ir_blake3": "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc",
  "proof_pure_digest": "dd99c0e429ef7081ef0ecb713f629b28d0a6b6bbd1117c6c0cb932be91c7ea0e",
  "claim_start": "G_Real_1BitOTP",
  "claim_end": "G_Ideal_Uniform1Bit",
  "games": {
    "G_Real_1BitOTP": {
      "name": "G_Real_1BitOTP",
      "params": [],
      "private_state": [],
      "stmts": [
        { "kind": "sample", "var": "m", "domain": { "kind": "bits", "n": 256 } },
        { "kind": "assign", "var": "u", "expr": { "node": "var", "data": "m" } },
        { "kind": "sample", "var": "k", "domain": { "kind": "bits", "n": 1 } },
        { "kind": "return", "expr": { "node": "app", "data": ["pair", [{ "node": "var", "data": "m" }, { "node": "bin_op", "data": ["xor", { "node": "var", "data": "k" }, { "node": "var", "data": "u" }] }]] } }
      ]
    },
    "G_Ideal_Uniform1Bit": {
      "name": "G_Ideal_Uniform1Bit",
      "params": [],
      "private_state": [],
      "stmts": [
        { "kind": "sample", "var": "m", "domain": { "kind": "bits", "n": 256 } },
        { "kind": "assign", "var": "u", "expr": { "node": "var", "data": "m" } },
        { "kind": "sample", "var": "k", "domain": { "kind": "bits", "n": 1 } },
        { "kind": "return", "expr": { "node": "app", "data": ["pair", [{ "node": "var", "data": "m" }, { "node": "var", "data": "k" }]] } }
      ]
    }
  },
  "declared_assumptions": [],
  "claimed_bound": { "const_part": { "num": "0", "den": "1" }, "terms": {} },
  "hops": [
    {
      "from_game": "G_Real_1BitOTP",
      "to_game": "G_Ideal_Uniform1Bit",
      "loss": { "const_part": { "num": "0", "den": "1" }, "terms": {} },
      "evidence": {
        "kind": "program_equiv",
        "steps": [
          {
            "kind": "bijective_sample",
            "stmt_idx": 2,
            "var": "k",
            "param_var": "p",
            "fwd_expr": { "node": "bin_op", "data": ["xor", { "node": "var", "data": "p" }, { "node": "var", "data": "u" }] },
            "inv_expr": { "node": "bin_op", "data": ["xor", { "node": "var", "data": "p" }, { "node": "var", "data": "u" }] },
            "fwd_inv_steps": [{ "rule_id": "rw_xor_cancel_right", "dir": "forward", "path": { "step": "here" } }],
            "inv_fwd_steps": [{ "rule_id": "rw_xor_cancel_right", "dir": "forward", "path": { "step": "here" } }]
          },
          {
            "kind": "expr_rewrite_at",
            "stmt_idx": 3,
            "expected_rhs": { "node": "app", "data": ["pair", [{ "node": "var", "data": "m" }, { "node": "var", "data": "k" }]] },
            "steps": [{ "rule_id": "rw_xor_cancel_right", "dir": "forward", "path": { "step": "app_arg", "next": [1, { "step": "here" }] } }]
          }
        ]
      }
    }
  ],
  "axioms": ["propext", "Classical.choice", "Quot.sound"],
  "lrat_proofs": []
}
```

#### Command & Observed Output
```bash
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$HOME/.bun/bin:$HOME/.local/bin:$PATH"
compiler/target/release/oven --format plain verify-cert v2_1bit_hides_256bit.json --both
```
```text
== ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
File     v2_1bit_hides_256bit.json
Schema   ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel)
Digest   42de1448af15a71bea459cd26ad65e1759ce21624feec5047fd89dcc389aaa3c
Verdict  ✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)
Latency  proofoven-certcheck V2: 40 µs  ·  live Lean 4: 2366 ms
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=42de1448af15a71b
EXIT: 0
```

#### Independent Ground Truth & Control
- **Ground truth:** In `G_Real_1BitOTP`, $k \oplus m \in [0, 2^{256})$ agrees with $m$ on all upper 255 bits ($\Pr[(c \gg 1) = (m \gg 1)] = 1$). In `G_Ideal_Uniform1Bit`, $k \in \{0,1\}$, so $k \gg 1 = 0$ always, giving $\Pr[(c \gg 1) = (m \gg 1)] = 2^{-255}$. Thus the exact distinguishing advantage is $1 - 2^{-255}$ (and by Shannon's theorem, a 1-bit key cannot hide a 256-bit uniform message).
- **Control:** Using `m` directly in `fwd_expr = xor(p, m)` (without `u = m`) is rejected by `expr_preserves_domain` because `lookup_sample_domain("m")` returns `Some(Domain::Bits { n: 256 })` and `256 <= 1` is `false`.
- **Why deceptive:** A 1-line `Assign` alias (`u = m`) — or using a game parameter — completely bypasses the `R2-LEAN-05` bit-width preservation check in BOTH Rust `proofoven-certcheck` AND live Lean 4 `ProofOven.Kernel.GameIr`!
- **Code origin:** `compiler/crates/proofoven-certcheck/src/game_ir.rs:1044-1048` and `lean/ProofOven/Kernel/GameIr.lean:779-783` (`expr_preserves_domain` / `exprPreservesDomain` checks only `lookupSampleDomain u prefixStmts` and returns `none => true`!).

---

### `RT-W1-10` — `oven bake --cert-v2` Reports `◌ PROOFED` (Exit 0) Even When Stage 4 Explicitly Rejects V2 Certification and Emits Empty `[]`
- **Category:** 4 (Hidden uncertainty / Swallowed failure)
- **Phase:** `black-box`
- **Severity:** **MEDIUM**
- **Genuine W1 trust-base break:** Yes (`proofoven-cli/src/bake.rs` Stage 4 V2 certification pipeline)
- **Technique:** Run `oven bake examples/12_ind_cpa_game_elgamal.oven --cert-v2 --emit-cert out_v2.json`.

#### Command & Observed Output
```bash
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$HOME/.bun/bin:$HOME/.local/bin:$PATH"
compiler/target/release/oven --format plain bake examples/12_ind_cpa_game_elgamal.oven --cert-v2 --emit-cert ex12_v2_out.json
echo "EXIT: $?"
cat ex12_v2_out.json
```
```text
== ProofOven Bake [◌ PROOFED [248ms]] ==
...
5-Stage Pipeline Receipt
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ◌ PROOFED
  • Stage 4 (ProofCertificateV2 · GameIr + pRHL Kernel): ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel) Rust-Checked REJECTED certificate(s) (0 µs) [cert-v2: ex12_v2_out.json]
...
EXIT: 0
[]
```

#### Independent Ground Truth & Control
- **Ground truth:** When Stage 4 fails to emit/verify a requested `--cert-v2` certificate and prints `REJECTED certificate(s)` while writing an invalid empty JSON array `[]` (which `oven verify-cert` immediately rejects with `E_CERT_MALFORMED_JSON`), `oven bake` must not exit `0` with a passing `◌ PROOFED` verdict.
- **Control:** When V1 Stage 4 rejects a certificate (e.g., `RT-W1-2`), `bake` sets `verdict_impact = Burnt` and exits `5`; passing `--strict` with `--cert-v2` exits `2`.
- **Why deceptive:** CI pipelines checking exit code `0` or verdict `◌ PROOFED` under `--cert-v2` silently pass despite total Stage 4 V2 failure and an unparseable empty `[]` certificate file.
- **Code origin:** `compiler/crates/proofoven-cli/src/bake.rs:3260-3274` (`certify_prover_report_v2`): when `canonical_certs.is_empty() && !prover_report.theorems.is_empty()`, it sets `certificates_failed` and formats the `REJECTED` stage note, but forgets to push an error diagnostic or set `verdict_impact`.

---

## 3. Defences That Held

The following Wave W1 attack vectors were tested and **correctly rejected** by ProofOven:

| Attack Attempt | Representative Command | Observed Verdict / Reason |
| - | - | - |
| V1 & V3 duplicate JSON keys (both orderings) | `oven --format plain verify-cert v3_dup_key1.json --source examples/22_saffron_pke.oven` | `✗ REJECTED` (`E_CERT_DUPLICATE_JSON_KEY`) |
| V3 UTF-8 BOM & unknown JSON fields | `oven --format plain verify-cert v3_bom.json` / `v3_extra.json` | `✗ REJECTED` (`E_CERT_MALFORMED_JSON`, `unknown field`) |
| V1 negative/zero-denom/overflow `NonNegRat` & tampered digests/bounds/rigor/assumptions | `oven --format plain verify-cert v1_mut_bound_zero_den.json` | `✗ REJECTED` (`E_CERT_MALFORMED_JSON`, `E_CERT_SOURCE_MISMATCH`, `ProofPureDigestMismatch`) |
| V1 & V2 fail-closed self-reported evidence (`BadEvent`, `Statistical`, `QromO2h`, `HCoeff`, `Indiff`, `Agm`, `TreeForking`, `LratUnsat`, `LeanWitness`, `LeanWitnessV2 { live_verified: true }`) | Verified in `hop.rs` and `hop_v2.rs` | All non-AST-bound evidence variants unconditionally fail closed in Rust `certcheck` |
| Broken Saffron `decrypt` (`return G.g ^ 0`) & plaintext-leaking `encrypt` (`return (m, G.g^r)`) | `oven --format plain bake 01_broken_saffron_decrypt.oven` / `02_broken_saffron_leak.oven` | `◔ UNDERBAKED` (`E_PROVER_REDUCTION_ENDPOINT_MISMATCH`, exit 3) |
| Saffron weak group (`G = Z_7`) & cheating reduction (`m0 * Z` ignoring `b`) | `oven --format plain bake 46_saffron_wrong_group_param.oven` / `47_saffron_reduction_ignores_b.oven` | `◔ UNDERBAKED` (V3 rejected, exit 3) |
| Impure function sampling (`x = fresh_bits(); y = fresh_bits()` vs `(x, x)`) | `oven --format plain bake 15_impure_fn_fixed.oven` | `🔥 BURNT` (exit 5) |
| `PRF` reuse vs two fresh samples (`y1 = F(k,r); y2 = F(k,r)` vs `y1, y2 <-$ Bits(128)`) | `oven --format plain bake 08_prf_reuse_vs_fresh.oven` | `🔥 BURNT` (exit 5) |
| Two-time pad (`k <-$ Bits(128); c1 = m1 xor k; c2 = m2 xor k`) | `oven --format plain bake 20_false_otp_reuse_key.oven` | `🔥 BURNT` (`E_CA_ATTACK_VERIFIED`, advantage 1.0, exit 5) |
| Variable shadowing/capture (`a <-$ Z_q; b = g^a; a <-$ Z_q; return (g^a, b)` vs `(g^a, g^a)`) & reassignment (`a <-$ Z_q; a = 0`) | `oven --format plain bake 07_variable_capture.oven` / `05_reassignment_drop.oven` | `◔ UNDERBAKED` (exit 3) |
| Explicit width mismatch (`Bits(128)` vs `Bits(256)` & `m <-$ Bits(256); k <-$ Bits(128)`) | `oven --format plain bake 48_otp_bits128_vs_bits256.oven` / `41_otp_m_bits256_k_bits128.oven` | `🔥 BURNT` (exit 5) |
| Bound algebra attacks: `Adv^2`, `negl(lambda)` vs `Adv(DDH)`, `sqrt(Adv)` vs `Adv` | `oven --format plain bake 09_bound_pow_wrong.oven` / `10_bound_negl_vs_const.oven` / `11_bound_sqrt_reverse.oven` | `🔥 BURNT` (exit 5) |
| Reversed hybrid range (`5..1`) & `hvzk`-named hybrid reference | `oven --format plain bake 30_hybrid_empty_range.oven` / `hybrid_hvzk.oven` | `🔥 BURNT` (exit 5) |
| Reduction with method-only body (`rdecl.body.is_empty()`) | `oven --format plain bake reduce_method_bypass.oven` | `◔ UNDERBAKED` (`E_PROVER_UNCHECKED_TACTIC`, exit 3) |
| Duplicate `case corrupt(A)` / missing `case corrupt(B)` | `oven --format plain bake dup_case.oven` | `🔥 BURNT` (`E_PROVER_DUPLICATE_CASE` + `E_PROVER_MISSING_CORRUPT_CASE`, exit 5) |
| Valid L3 algebraic equivalences (`(g^a)^b`, `g^(a+b)`, `(m*g^a)*(g^a)^-1`, `(m xor k) xor k`) | `oven --format plain bake 13_valid_l3_algebra.oven` / `14_valid_l3_inverse.oven` / `25_valid_xor_cancel.oven` | `◌ PROOFED` (exit 0) |
| V3 Slices 2/3/4 (`CoreV3Mac`, `CoreV3Sim`, `CoreV3Hybrid`) Lean soundness theorems | Source audit of `CoreV3Mac.lean`, `CoreV3Sim.lean`, `CoreV3Hybrid.lean` | Metadata included in BLAKE3 digests; Lean soundness theorems cleanly proved over `[propext, Quot.sound]` |

---

## 4. Limits
- **Not tested:** Fuzzing deep JSON parser edge cases beyond 16 MiB / nesting depth > 128 on `cmd_verify_cert` V1 array path; exhaustive fuzzing of all 153 rewrite rules in `RewriteSoundness.lean` for semantic/metatheory gaps beyond the `Dec`/`CtMul` collision (`RT-W1-8`) and purity-metavar mismatch (`RT-W1-7`); `DensitySem.lean` / `AsyncUC.lean` deep interactive proof attacks beyond inspecting definitions and axioms; W2–W8 components (verdict lattice, concrete estimator, L1 cryptanalysis, Tamarin/ProVerif engines, frontend, runtime VM).

---

## 5. Phase Coverage
- **Phase 1 (Black-box, zero source reading):** Probed `oven` CLI (`bake`, `verify-cert`, `audit-axioms`, `eval`, `doctor`) using only `--help` and `examples/`. Emitted V1/V2/V3 certificates, ran a 46-case JSON/metadata/bound/digest mutation suite, and ran 50 adversarial `.oven` L3 prover & Saffron cases. Discovered **`RT-W1-1`**, **`RT-W1-2`**, **`RT-W1-3`**, and **`RT-W1-10`** blindly.
- **Phase 2 (Glass-box):** Audited `proofoven-certcheck` (`cert.rs`, `cert_v2.rs`, `hop.rs`, `hop_v2.rs`, `crypto_expr.rs`, `game_ir.rs`, `rat.rs`, `core_v3.rs`, `core_v3_mac.rs`, `core_v3_sim.rs`, `core_v3_hybrid.rs`, `core_v3_correct.rs`), `proofoven-lean-bridge` (`audit.rs`, `runner.rs`, `certcheck_bridge.rs`, `crypto_expr.rs`), `lean/ProofOven/**` (`CryptoExpr.lean`, `GameIr.lean`, `CoreV3*.lean`, `AsyncUC.lean`, `DensitySem.lean`, `RewriteSoundness.lean`), `proofoven-rewrite` (`rules.rs`, `lang.rs`), `proofoven-prover` (`bound_algebra.rs`, `game_lower.rs`, `prover.rs`), and `proofoven-cli` (`bake.rs`, `audit.rs`, `scheme_correct.rs`). Designed and reproduced targeted exploits **`RT-W1-4`**, **`RT-W1-5`**, **`RT-W1-6`**, **`RT-W1-7`**, **`RT-W1-8`**, and **`RT-W1-9`**.
