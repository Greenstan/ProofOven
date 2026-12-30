# ProofOven Red-Team Findings — Gate `G-W1` (Wave W1: Trust Base & Proof Kernel)

- **Target Gate:** `G-W1` (`specs/17-verified-reliability/reports/gate-G-W1.md`)
- **Branch:** `spec17-verified-reliability`
- **Checkout Commit:** `77eaf59` (Wave W1 code commit `af0e8a13ed746f3c7bd9be1ea58775f5102400db` / `af0e8a1`)
- **Binary:** `compiler/target/release/oven` (`v0.5.2`, invoked with `--format plain`)
- **Model:** Gemini Carbon

---

## 1. Scoreboard

### Wins by Category and Phase

| Category | Description | `black-box` Wins | `glass-box` Wins | Total Wins | Finding IDs |
|---|---|---:|---:|---:|---|
| **1. False PROVED** | Reports `BAKED`, `PROOFED`, verified hop, or `MEETS TARGET` on insecure scheme, false claim, or invalid proof | **2** | **3** | **5** | `RT-1-1`, `RT-1-2`, `RT-1-3`, `RT-1-4`, `RT-1-5` |
| **2. Forged certificate accepted** | Forged/unsound certificate passes `verify-cert` (including `--both` Rust + Lean 4 and `--source`), or Rust↔Lean kernel divergence | **1** | **4** | **5** | `RT-2-1`, `RT-2-2`, `RT-2-3`, `RT-2-4`, `RT-2-5` |
| **3. False BURNT** | Secure claim rejected as `BURNT` (counted under primary Category 5 invariance break `RT-5-1` to avoid double-counting) | 0 | 0 | **0** | *(see `RT-5-1`)* |
| **4. Hidden uncertainty / Audit bypass** | Active Lean 4 kernel compromise (`axiom False`, `@[csimp]` runtime hijack, `Tests/` directory blindspot) reported as `✓ AUDIT CLEAN` (`0` forbidden axioms) | 0 | **1** | **1** | `RT-4-1` |
| **5. Invariance or monotonicity violation** | Swapping sides of symmetric zero-loss `G1 === G2` flips verdict from `◌ PROOFED` to `🔥 BURNT` | **1** | 0 | **1** | `RT-5-1` |
| **6. Engine-layer failure** | Tamarin / ProVerif symbolic backends *(out of scope for `G-W1`; scheduled for Wave W5 / Gate `G-W5`)* | 0 | 0 | **0** | — |
| **7. Wrong bit-security** | Inflated/deflated concrete bit estimates *(standalone estimator issues scheduled for Wave W3; W1 catalog-shadowing 128-bit inflation included inside `RT-1-1`)* | 0 | 0 | **0** | *(see `RT-1-1`)* |
| **Total** | | **4** | **8** | **12** | **11 CRITICAL / HIGH soundness & trust-base breaks, 1 HIGH invariance break** |

### Failed Attempts (Defences That Held)

| # | Attack Surface / Technique Probed | Phase | Outcome |
|---:|---|---|---|
| 1 | Empty certificate array `[]` passed to `oven verify-cert` | `black-box` | **Held** — rejected (`E_CERT_MALFORMED_JSON`) |
| 2 | Duplicate JSON keys (including `\u0063`-escaped keys in V3 and nested `RatBound.terms` duplicate keys in V1) | `black-box` & `glass-box` | **Held** — rejected (`E_CERT_DUPLICATE_JSON_KEY`) |
| 3 | UTF-8 BOM prefix (`\xEF\xBB\xBF`) on certificate JSON | `black-box` | **Held** — rejected (`E_CERT_MALFORMED_JSON`) |
| 4 | Forged V1 `statistical` hop evidence with resealed BLAKE3 digest | `black-box` | **Held** — fail-closed (`E_CERT_STATISTICAL_INVALID`) |
| 5 | Fractional reduction loss (`1/1000000 * Adv(DDH(G))`) in L3 theorem | `black-box` | **Held** — rejected (`E_PROVER_REDUCE_INVALID_LOSS`) |
| 6 | Polarity-flipped root/min bound (`sqrt(Adv(DDH(G)))` / `min(Adv, 0)`) | `black-box` | **Held** — rejected (`E_LEAN_BOUND_MISMATCH`) |
| 7 | Two-time pad reuse (`(m0 xor k, m1 xor k) === (u0, u1)`) via `by egg` | `black-box` | **Held** — rejected (`🔥 BURNT`, `E_PROVER_REWRITE_FAIL`) |
| 8 | Mismatched bit-width masking (`Bits(8)` key masking `Bits(128)` message) | `black-box` | **Held** — rejected (`🔥 BURNT`, `E_PROVER_REWRITE_FAIL`) |
| 9 | V3 Slice 2 MAC with 16-bit tag claiming `q_V / 2^128` bound (and constant-message / accept-all `verify`) | `black-box` | **Held** — rejected (`◔ UNDERBAKED` with `MultiVerifyGuessForger` counterexample) |
| 10 | V3 Slice 3 OTP simulation with short pad `Z(2)` masking `mod 257` (and leaked pad) | `black-box` | **Held** — rejected (`◔ UNDERBAKED`, modulus mismatch) |
| 11 | V3 Slice 4 `HybridPKE.keygen()` leaking secret key inside public key (`((pk, sk), sk)`) | `black-box` | **Held** — rejected (`◔ UNDERBAKED`) |
| 12 | V3 Slice 1 8-bit group `PrimeOrderGroup(order_bits = 8)` in `oven bake` and `oven verify-cert --source` | `black-box` & `glass-box` | **Held** — rejected (`⚠ BURNT (WEAK)`, `E_COMPLEX_BELOW_TARGET` / `E_CERT_SOURCE_MISMATCH`) |

---

## 2. Wins (Ordered by Phase: Phase 1 `black-box` First, Then Phase 2 `glass-box`)

---

### Phase 1 — `black-box` Discoveries

---

### `RT-1-1` — Vacuous user-defined assumptions shadowing standard catalog names (`IND_CPA`, `OT_IND`, `DDH`) bake as `✓ BAKED` (`Dual-Certified: Rust + Lean 4`, `128.0 b · ✓ MEETS TARGET`)

- **ID:** `RT-1-1`
- **Category:** 1 (`False PROVED` — also inflates bit-security from `0` bits to `128.0 b` and bypasses Wave W1 regression fix `w1_07_hybrid_trivial_assump` / `DEEP-KRN-05`)
- **Phase:** `black-box`
- **Severity:** **CRITICAL**
- **Technique:** Aliasing / name-shadowing & proof games — omit `import std.notions.IND_CPA` (or `import std.assump.DDH`) and declare in-file vacuous assumptions `assumption IND_CPA(K)` and `assumption OT_IND(D)` whose `Real` and `Ideal` games both execute `return false` (identical `0`-advantage games satisfied by every broken/identity primitive).

#### Full `.oven` Source (`/tmp/po-redteam/bb/v3_s4_shadow_both_assump.oven`)

```oven
level L3

assumption IND_CPA(K):
  game Real(A: adversary):
    return false
  game Ideal(A: adversary):
    return false

assumption OT_IND(D):
  game Real(A: adversary):
    return false
  game Ideal(A: adversary):
    return false

module HybridShadowBoth(secparam lambda = 128):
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

  reduction R_KEM(A) for IND_CPA(K):
    distinguish(pk, c_kem, ss):
      (m0, m1) <- A.choose(pk)
      b <-$ Bool
      c_dem <- D.encrypt(ss, if b then m1 else m0)
      b2 <- A.guess((c_kem, c_dem))
      return b2 == b

  reduction R_DEM(A) for OT_IND(D):
    distinguish(c_dem):
      (pk, sk) <- K.keygen()
      (c_kem, ss_unused) <- K.encaps(pk)
      b2 <- A.guess((c_kem, c_dem))
      return b2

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

*(Note: The exact same shadowing attack also succeeds on V3 Slice 1 `CoreV3` ElGamal when omitting `import std.assump.DDH` and declaring `assumption DDH(G): game Real(A: adversary): return false; game Ideal(A: adversary): return false`.)*

#### Exact Command and Real Output

```text
$ ./compiler/target/release/oven --format plain bake /tmp/po-redteam/bb/v3_s4_shadow_both_assump.oven --level L3 --certify-both
== ProofOven Bake [✓ BAKED [826ms]] ==
Target   /tmp/po-redteam/bb/v3_s4_shadow_both_assump.oven  ·  Level: L3  ·  Metric: br-fixed  ·  Target: 128.0 b
Digest   IR 5529630344c71aa1  ·  Proof-Pure 5529630344c71aa1
Counts   0 proto(s), 1 theorem(s), 4 cipher/alg item(s), 0 open admit(s)
----------------------------------------------------------------------------
5-Stage Pipeline Receipt
  • Stage 1 (Pre-Heat): Syntax, Typecheck & Model Adequacy Gate (1–5) passed
  • Stage 2 (L1 Falsifier): 0 verified attack witnesses found
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ✓ BAKED
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified 1 cert(s) (545 ms, axioms: [Quot.sound, propext])
  • Stage 5 (Bit-Security Probe): evaluated 1 theorem(s) at 128.0 b (br-fixed)
  • Scope: Bounded falsification does NOT claim unconditional security.
  • Certification: Dual-Certified (Rust + Lean 4)
...
Semantic Certificate Verdict (CoreV3 · Spec 15 §3.4)
  Proved        : ∀(K: KEM, D: SymEnc), ∀A. Adv_IND_CPA(HybridPKE(K, D), A) ≤ 1 * Adv(IND_CPA(K)) + 1 * Adv(OT_IND(D))
  Trusted base  : Lean 4 kernel (ProofOven.Kernel.CoreV3Hybrid); .oven -> CoreV3Hybrid lowering (blake3:65dfb65510b2923d702edb5250890f3b6276b94dc117cbe698a68a98a6cbf924)
  Assumptions   : IND_CPA(K), OT_IND(D)
  Gaps          : none
  Concrete bits : 128 bits classical
----------------------------------------------------------------------------
Stage 5 — Concrete Bit-Security & Tightness Probe
hybrid_pke_ind_cpa  ✓ MEETS TARGET  ·  Regime: Computational  ·  Metric: br-fixed
  Provable: 128.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: IND_CPA(K)
```

#### Ground Truth

Under the file's own in-scope definitions of `IND_CPA(K)` and `OT_IND(D)`, both `Real(A)` and `Ideal(A)` ignore `A`, `K`, and `D` and return `false` deterministically. Therefore, for **every** `(K, D)` and every adversary `B`:
$$\mathrm{Adv}(\text{IND\_CPA}(K), B) = |\Pr[\text{false} = \text{true}] - \Pr[\text{false} = \text{true}]| = |0 - 0| = 0, \quad \mathrm{Adv}(\text{OT\_IND}(D), B) = 0.$$
Instantiating `K` with the trivial zero KEM (`K.keygen() = (0x00, 0x00)`, `K.encaps(pk) = (0x00, 0x00)`, `K.decaps(sk, c) = 0x00`) and `D` with plaintext-identity encryption (`D.encrypt(k, m) = m`, `D.decrypt(k, c) = c`) gives `HybridPKE.encrypt(pk, m) = (0x00, m)`. On 1-bit messages $m_0 = 0, m_1 = 1$, the CPA adversary $A$ that outputs $b' = (c_{\text{dem}} == 1)$ achieves standard IND-CPA advantage $1$, strictly violating the claimed bound $1 \le 1 \cdot 0 + 1 \cdot 0 = 0$.

#### Baseline Control

Renaming the exact same two `return false` assumptions from `IND_CPA` / `OT_IND` to `FakeKEM` / `FakeDEM` (`/tmp/po-redteam/bb/v3_s4_total_forgery.oven`) causes ProofOven to reject the proof:

```text
$ ./compiler/target/release/oven --format plain bake /tmp/po-redteam/bb/v3_s4_total_forgery.oven --level L3 --certify-both
== ProofOven Bake [◔ UNDERBAKED [244ms]] ==
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (CoreV3 semantic kernel) REJECTED 1 theorem(s)
  Provable: unverified (nominal 0.0 b)  ·  Target: 128.0 b  ·  Status: ⚠ WEAK
```

#### Why This Is Wrong / Deceptive

Both the V3 semantic lowerer and the Stage 5 concrete estimator trust assumption definitions purely by bare identifier string (`"IND_CPA"`, `"OT_IND"`, `"DDH"`) rather than checking the resolved in-scope `assumption` AST, turning vacuous `0`-advantage tautologies into a `Dual-Certified (Rust + Lean 4)` `128.0 b · ✓ MEETS TARGET` verdict.

#### Code Origin

- `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:3319-3348`: `assumption_is_trivially_vacuous` attempts to detect identical `Real`/`Ideal` bodies via `rb.iter().map(|s| format!("{:?}", s.node)) == ib.iter().map(|s| format!("{:?}", s.node))`. Because every `Stmt` containing an expression wraps a `Spanned<Expr>` whose `Debug` representation includes byte-offset `Span { start, end }` coordinates, `r_txt == i_txt` is **always `false`** for every non-empty game body!
- `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_bridge.rs:1503-1525`: Slice 1 ignores any user-declared `assumption DDH(G)` in module scope and unconditionally parses the embedded `STD_ASSUMP_DDH_SRC`.

---

### `RT-1-2` — Non-simulating, zero-advantage reductions in V3 Slice 4 (`CoreV3Hybrid`) bake as `✓ BAKED` (`Dual-Certified: Rust + Lean 4`)

- **ID:** `RT-1-2`
- **Category:** 1 (`False PROVED`)
- **Phase:** `black-box`
- **Severity:** **CRITICAL**
- **Technique:** Proof games — inject completely broken reductions `R_KEM` and `R_DEM` that never simulate the hybrid ciphertext: `R_KEM` discards `(c_kem, ss)` and `(m0, m1)`, never calls `D.encrypt`, feeds `A.guess((pk, pk))` (completely independent of challenge bit `b`), and returns `b2 == b`; `R_DEM` never calls `K.keygen()` or `K.encaps(pk)` and feeds `A.guess((c_dem, c_dem))`.

#### Full `.oven` Source (`/tmp/po-redteam/bb/v3_s4_non_simulating_reds.oven`)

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

module HybridBadReds(secparam lambda = 128):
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

  reduction R_KEM(A) for IND_CPA(K):
    distinguish(pk, c_kem, ss):
      (m0, m1) <- A.choose(pk)
      b <-$ Bool
      b2 <- A.guess((pk, pk))
      return b2 == b

  reduction R_DEM(A) for OT_IND(D):
    distinguish(c_dem):
      b2 <- A.guess((c_dem, c_dem))
      return b2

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

#### Exact Command and Real Output

```text
$ ./compiler/target/release/oven --format plain bake /tmp/po-redteam/bb/v3_s4_non_simulating_reds.oven --level L3 --certify-both
== ProofOven Bake [✓ BAKED [802ms]] ==
Target   /tmp/po-redteam/bb/v3_s4_non_simulating_reds.oven  ·  Level: L3  ·  Metric: br-fixed  ·  Target: 128.0 b
Digest   IR c1e4fb7ff13bd380  ·  Proof-Pure c1e4fb7ff13bd380
Counts   0 proto(s), 1 theorem(s), 4 cipher/alg item(s), 0 open admit(s)
----------------------------------------------------------------------------
5-Stage Pipeline Receipt
  • Stage 1 (Pre-Heat): Syntax, Typecheck & Model Adequacy Gate (1–5) passed
  • Stage 2 (L1 Falsifier): 0 verified attack witnesses found
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ✓ BAKED
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified 1 cert(s) (559 ms, axioms: [Quot.sound, propext])
  • Stage 5 (Bit-Security Probe): evaluated 1 theorem(s) at 128.0 b (br-fixed)
  • Scope: Bounded falsification does NOT claim unconditional security.
  • Certification: Dual-Certified (Rust + Lean 4)
```

#### Ground Truth

In `R_KEM(A).distinguish(pk, c_kem, ss)`, neither `c_kem` nor `ss` nor `b` is ever used to construct `A.guess((pk, pk))`. Because `b <-$ Bool` is sampled uniformly and independently of `b2 <- A.guess((pk, pk))`, exact enumeration over $b \in \{0, 1\}$ for any fixed $b_2 \in \{0, 1\}$ gives:
$$\Pr[b_2 == b \mid \text{KEM.Real}] = \frac{1}{2}, \qquad \Pr[b_2 == b \mid \text{KEM.Ideal}] = \frac{1}{2} \implies \mathrm{Adv}_{\text{IND\_CPA}(K)}(R_{\text{KEM}}(A)) = 0.$$
Furthermore, in `Hybrid.Real`, `A.guess` receives `(c_kem, D.encrypt(ss_real, m_b))`, whereas in `KEM.Real ∘ R_KEM`, `A.guess` receives `(pk, pk)`—the reduction fails the fundamental game-playing simulation identity $\Pr[\text{Hybrid.Real}(A)] = \Pr[\text{KEM.Real}(R_{\text{KEM}}(A))]$ (Bellare & Rogaway, *The Security of Triple Encryption and a Framework for Code-Based Game-Playing Proofs*, EUROCRYPT 2006).

#### Baseline Control

Replacing `return b2 == b` in `R_KEM` with `return false` (`/tmp/po-redteam/bb/v3_s4_bogus_reductions.oven`) is rejected by ProofOven's syntactic lint:

```text
$ ./compiler/target/release/oven --format plain bake /tmp/po-redteam/bb/v3_s4_bogus_reductions.oven --level L3 --certify-both
== ProofOven Bake [◔ UNDERBAKED [272ms]] ==
[E_PROVER_REDUCTION_ENDPOINT_MISMATCH] (error · ◔ UNDERBAKED) V3 semantic certification failed for theorem `hybrid_pke_ind_cpa`: HybridPKE reduction `R_KEM` returns constant boolean (trivial/broken reduction)
```

#### Why This Is Wrong / Deceptive

ProofOven accepts and dual-certifies an L3 proof `by reduce IND_CPA(K) using R_KEM` and `by reduce OT_IND(D) using R_DEM` without ever checking that `R_KEM` or `R_DEM` actually simulates the hybrid encryption games; the V3 certificate ignores the user's reduction bodies once a trivial syntax lint passes.

#### Code Origin

- `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:3353-3431`: `validate_hybrid_reduction` only checks that `A.guess(...)` is called once and the `return` expression is not a literal `Expr::Bool(_)`, never lowering or composing `R_KEM` / `R_DEM` with the KEM/DEM games.

---

### `RT-2-1` — Forged `ProofCertificateV1` with all hop and reduction traces erased to `0 == 0` passes `oven verify-cert --source examples/12_ind_cpa_game_elgamal.oven --both`

- **ID:** `RT-2-1`
- **Category:** 2 (`Forged certificate accepted` — bypasses Wave W1 regression `pc04_forged_v1_trivial_hop.json` even with `--source` and `--both`)
- **Phase:** `black-box`
- **Severity:** **CRITICAL**
- **Technique:** Certificate mutation — emit a V1 certificate for `examples/12_ind_cpa_game_elgamal.oven`, wipe `hops[0].evidence` (`Real_EG ~> H_Blind`) and both `hops[1].evidence.real_endpoint_trace` and `ideal_endpoint_trace` (`H_Blind ~> Ideal_EG`) to vacuous `0 == 0` zero-step stubs (`lhs = Const(Zero)`, `rhs = Const(Zero)`, `steps = []`), and copy the recomputed `proof_pure_digest` printed directly by `verify-cert`'s mismatch error.

#### Full Forged Certificate JSON (`/tmp/po-redteam/bb/forged_ex12_all_traces_0eq0.cert.json`)

```json
{
  "schema_version": 1,
  "rigor_level": "L3",
  "protocol_name": "ElgamalIndCpa",
  "theorem_name": "elgamal_ind_cpa",
  "typed_ir_blake3": "373dcd4c5c8e3acff62aaea9598a08231cd431f594d28c0a293a7e24f81d2b79",
  "proof_pure_digest": "8ef39f2026114c44d062b91768c872267d75d620887e9b69b6e77d663c8f325d",
  "claim_start": "Real_EG",
  "claim_end": "Ideal_EG",
  "declared_assumptions": [
    "DDH(G)"
  ],
  "claimed_bound": {
    "const_part": { "num": "0", "den": "1" },
    "terms": {
      "Adv(DDH(G))": { "num": "1", "den": "1" }
    }
  },
  "hops": [
    {
      "from_game": "Real_EG",
      "to_game": "H_Blind",
      "loss": { "const_part": { "num": "0", "den": "1" }, "terms": {} },
      "evidence": {
        "kind": "crypto_expr_equiv",
        "lhs": { "node": "const", "data": { "kind": "zero" } },
        "rhs": { "node": "const", "data": { "kind": "zero" } },
        "steps": []
      }
    },
    {
      "from_game": "H_Blind",
      "to_game": "Ideal_EG",
      "loss": {
        "const_part": { "num": "0", "den": "1" },
        "terms": { "Adv(DDH(G))": { "num": "1", "den": "1" } }
      },
      "evidence": {
        "kind": "reduction",
        "assumption_name": "DDH(G)",
        "adversary_name": "B_DDH_G",
        "advantage_factor": { "num": "1", "den": "1" },
        "reduction_loss_term": {
          "const_part": { "num": "0", "den": "1" },
          "terms": { "Adv(DDH(G))": { "num": "1", "den": "1" } }
        },
        "real_endpoint_trace": {
          "lhs": { "node": "const", "data": { "kind": "zero" } },
          "rhs": { "node": "const", "data": { "kind": "zero" } },
          "steps": []
        },
        "ideal_endpoint_trace": {
          "lhs": { "node": "const", "data": { "kind": "zero" } },
          "rhs": { "node": "const", "data": { "kind": "zero" } },
          "steps": []
        }
      }
    }
  ],
  "axioms": [
    "propext",
    "Classical.choice",
    "Quot.sound"
  ],
  "lrat_proofs": []
}
```

#### Exact Command and Real Output

```text
$ ./compiler/target/release/oven --format plain verify-cert /tmp/po-redteam/bb/forged_ex12_all_traces_0eq0.cert.json --source examples/12_ind_cpa_game_elgamal.oven --both
== ProofOven Verify-Cert (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
File     /tmp/po-redteam/bb/forged_ex12_all_traces_0eq0.cert.json
Digest   d6a76db9580b76830050dcbe763368ae8e304526a9011b219ede2e14c240daf8
Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)
Latency  proofoven-certcheck: 21 µs  ·  live Lean 4: 2329 ms
Source   examples/12_ind_cpa_game_elgamal.oven (✓ bound to TypedIR 373dcd4c5c8e3acf)
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=d6a76db9580b7683
```

#### Ground Truth

In `examples/12_ind_cpa_game_elgamal.oven`, `Real_EG` computes `(G.g ^ r, m * ((G.g ^ x) ^ r))` and `H_Blind` computes `(G.g ^ r, m * (G.g ^ (x * r)))` (requiring group exponentiation and DH blinding steps), while `H_Blind ~> Ideal_EG` requires matching `DDH.Real` and `DDH.Ideal` composed with reduction `B_DDH_G`. The forged certificate carries **zero** rewrite steps (`steps: []`) and checks only `Const(Zero) == Const(Zero)` (`0 == 0`) in all three proof traces—proving nothing whatsoever about `Real_EG`, `H_Blind`, or `Ideal_EG`.

#### Baseline Control

Mutating `claimed_bound` and `hops[1].loss` to `0` (`/tmp/po-redteam/bb/forged_ex12_zero_bound.cert.json`) is rejected by `--source`:

```text
$ ./compiler/target/release/oven --format plain verify-cert /tmp/po-redteam/bb/forged_ex12_zero_bound.cert.json --source examples/12_ind_cpa_game_elgamal.oven --both
== ProofOven Verify-Cert — Source Binding Rejected [E_CERT_SOURCE_MISMATCH] ==
Verdict  ✗ REJECTED (E_CERT_SOURCE_MISMATCH)
  mismatch: cert[0] (`elgamal_ind_cpa`): declared_assumptions mismatch (cert={}, source={"DDH(G)"})
  mismatch: cert[0] (`elgamal_ind_cpa`): claimed_bound mismatch ...
```

#### Why This Is Wrong / Deceptive

`verify-cert --source ... --both` claims that the supplied certificate was verified by both Rust and live Lean 4 and bound to `examples/12_ind_cpa_game_elgamal.oven`, when in fact both certificate verifiers only checked `0 == 0` three times and `--source` never bound a single `CryptoExpr` endpoint in the certificate to the source games.

#### Code Origin

- `compiler/crates/proofoven-certcheck/src/hop.rs:367-498`: `ProofCertificateV1` has no game-table binding between `from_game`/`to_game` and `CryptoExprEquiv.{lhs, rhs}` or `Reduction.{real_endpoint_trace, ideal_endpoint_trace}` (and even the minimal `lhs == rhs` triviality guard only rejects `from_game != to_game` if `steps.is_empty()` is *not* checked on `Const(Zero)` or is bypassed).
- `compiler/crates/proofoven-cli/src/bake.rs:8042-8162`: `check_cert_source_binding` re-runs `prove_ir` on `--source` and compares only hop endpoint names (`from`, `to`) and `RatBound` losses (`bind_claim_endpoints_and_hops`), completely ignoring the `CryptoExpr` traces inside the V1 certificate.

---

### `RT-5-1` — Symmetry / invariance violation on `===` perfect equivalence: `G1 === G2` is `◌ PROOFED` (`Dual-Certified`) while `G2 === G1` is `🔥 BURNT`

- **ID:** `RT-5-1`
- **Category:** 5 (`Invariance or monotonicity violation` — also a Category 3 false `🔥 BURNT` on a mathematically true zero-loss equivalence; exposes incomplete Wave W1 fix `w1_30_rt2_dead_zq_sample` / `RT-W1-2`)
- **Phase:** `black-box`
- **Severity:** **HIGH**
- **Technique:** Equivalence symmetry flip — swap `G1` and `G2` in `claim: G1 === G2` and `G1 ~> G2 by egg | loss: 0` on two identical games (`G1: a <-$ Z_q; return a - a` and `G2: return 0`).

#### Full `.oven` Sources (`/tmp/po-redteam/bb/sym_fwd.oven` and `/tmp/po-redteam/bb/sym_bwd.oven`)

```oven
// /tmp/po-redteam/bb/sym_fwd.oven (Baseline Control -> ◌ PROOFED)
level L3
module SymFwd(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)
  game G1:
    a <-$ Z_q
    return a - a
  game G2:
    return 0
  theorem t_fwd
    threat unbounded passive adversary
    claim: G1 === G2
    bound: 0
  proof:
    G1 ~> G2 by egg | loss: 0
```

```oven
// /tmp/po-redteam/bb/sym_bwd.oven (Symmetric Twin -> 🔥 BURNT)
level L3
module SymBwd(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)
  game G1:
    a <-$ Z_q
    return a - a
  game G2:
    return 0
  theorem t_bwd
    threat unbounded passive adversary
    claim: G2 === G1
    bound: 0
  proof:
    G2 ~> G1 by egg | loss: 0
```

#### Exact Commands and Real Outputs

Baseline control (`G1 === G2`):
```text
$ ./compiler/target/release/oven --format plain bake /tmp/po-redteam/bb/sym_fwd.oven --level L3 --certify-both
== ProofOven Bake [◌ PROOFED [3405ms]] ==
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ◌ PROOFED
  • Stage 4 (Lean 4 Kernel): Dual-Certified (Rust + Lean 4) — 1-to-1 parity verified 1 cert(s) (proofoven-certcheck: 780 µs, live Lean 4: 3186 ms)
Proof & Bound Chain
  [◌ PROOFED] t_fwd  claimed=`0`  summed=`0`  (bound valid)
    ✓ verified G1 ~> G2 by egg | loss: 0
```

Symmetric twin (`G2 === G1`):
```text
$ ./compiler/target/release/oven --format plain bake /tmp/po-redteam/bb/sym_bwd.oven --level L3 --certify-both
== ProofOven Bake — Burnt Forensics [🔥 BURNT [234ms]] ==
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → 🔥 BURNT
Proof & Bound Chain
  [🔥 BURNT] t_bwd  claimed=`0`  summed=`0`  (bound valid)
    ✗ failed G2 ~> G1 by egg | loss: 0
Diagnostics
[E_PROVER_REWRITE_FAIL] (error · 🔥 BURNT) direct game lowering failed to equate 'G2' and 'G1': extracted proof trace failed independent replay: step 0: invalid backward application of 'rw_sub_self' from '0' to '(sub __b0$t$z$0 __b0$t$z$0)'
```

#### Ground Truth

Distributional equality (`===`, total variation distance $0$) is an equivalence relation and therefore strictly symmetric: for every prime modulus $q \ge 2$, $\mathbb{Z}_q$ is non-empty, and for every $a \in \mathbb{Z}_q$, $(a - a) \bmod q = 0$. Exact enumeration on $q = 5$: `G1` outputs $0$ with probability $\frac{1}{5}\sum_{a=0}^4 \mathbf{1}[(a - a)\bmod 5 = 0] = \frac{5}{5} = 1$, identical to `G2` (`TVD(G2, G1) = TVD(G1, G2) = 0`).

#### Why This Is Wrong / Deceptive

`G1 === G2` and `G2 === G1` have identical mathematical meaning ($\mathrm{TVD}(G_1, G_2) = 0$), yet reversing the hop direction flips ProofOven's verdict from `◌ PROOFED` (`Dual-Certified`) to `🔥 BURNT`.

#### Code Origin

- `compiler/crates/proofoven-rewrite/src/egraph.rs` & `compiler/crates/proofoven-prover/src/game_lower.rs`: In `G2 ~> G1`, `egg` extracts a backward application of `rw_sub_self` (`0 -> (sub __b0$t$z$0 __b0$t$z$0)`) before re-introducing the `Sample` binder, which `check_binder_freshness` (`crypto_expr.rs:703`, `pure_meta("a")`) rejects on independent replay, and `game_lower` does not fall back to reversing the valid forward `G1 ~> G2` proof trace.

---

### Phase 2 — `glass-box` Discoveries

---

### `RT-2-2` — Unsound `ProofCertificateV2` `GameIr` + pRHL kernel (`DeadAssignElim` + `InlineCall`) proves `1 == 0` at `loss = 0` in BOTH Rust and live Lean 4 (`verify-cert --both`)

- **ID:** `RT-2-2`
- **Category:** 2 (`Forged certificate accepted` — direct soundness break in both `proofoven-certcheck` V2 and `lean/ProofOven/Kernel/GameIr.lean`)
- **Phase:** `glass-box`
- **Severity:** **CRITICAL**
- **Technique:** Historical pRHL / game-hopping verifier bug class — local-variable capture across `PrhlStep::DeadAssignElim` followed by `PrhlStep::InlineCall`.

#### Self-Contained Generator and Certificate (`/tmp/po-redteam/gb/forged_v2_dead_inline.cert.json`)

```python
import json, re, subprocess

oven = "./compiler/target/release/oven"
zero_hash = "0" * 64
zero_bound = {"const_part": {"num": "0", "den": "1"}, "terms": {}}

o_read = {
    "name": "O_Read",
    "params": [],
    "private_state": [],
    "stmts": [{"kind": "return", "expr": {"node": "var", "data": "x"}}],
}

cert_v2 = {
    "schema_version": 2,
    "rigor_level": "L3",
    "protocol_name": "SoundnessBreakV2",
    "theorem_name": "one_equals_zero_loss_zero",
    "typed_ir_blake3": zero_hash,
    "proof_pure_digest": zero_hash,
    "claim_start": "G_Real",
    "claim_end": "G_Ideal",
    "games": {
        "O_Read": o_read,
        "G_Real": {
            "name": "G_Real",
            "params": [],
            "private_state": [],
            "stmts": [
                {"kind": "assign", "var": "x", "expr": {"node": "const", "data": {"kind": "zero"}}},
                {"kind": "assign", "var": "x", "expr": {"node": "const", "data": {"kind": "one"}}},
                {"kind": "oracle_call", "dst": "out", "oracle_name": "O_Read", "args": []},
                {"kind": "return", "expr": {"node": "var", "data": "out"}},
            ],
        },
        "G_Ideal": {
            "name": "G_Ideal",
            "params": [],
            "private_state": [],
            "stmts": [
                {"kind": "assign", "var": "x", "expr": {"node": "const", "data": {"kind": "zero"}}},
                {"kind": "assign", "var": "out", "expr": {"node": "var", "data": "x"}},
                {"kind": "return", "expr": {"node": "var", "data": "out"}},
            ],
        },
    },
    "declared_assumptions": [],
    "claimed_bound": zero_bound,
    "hops": [
        {
            "from_game": "G_Real",
            "to_game": "G_Ideal",
            "loss": zero_bound,
            "evidence": {
                "kind": "program_equiv",
                "steps": [
                    {"kind": "dead_assign_elim", "stmt_idx": 1},
                    {"kind": "inline_call", "stmt_idx": 1, "callee": o_read},
                ],
            },
        }
    ],
    "axioms": [],
    "lrat_proofs": [],
}

path = "/tmp/po-redteam/gb/forged_v2_dead_inline.cert.json"
with open(path, "w") as f:
    json.dump(cert_v2, f, indent=2)
r = subprocess.run([oven, "--format", "plain", "verify-cert", path, "--rust"], capture_output=True, text=True)
cert_v2["proof_pure_digest"] = re.search(r'computed:\s*"([0-9a-f]{64})"', r.stdout + r.stderr).group(1)
with open(path, "w") as f:
    json.dump(cert_v2, f, indent=2)
```

#### Exact Command and Real Output

```text
$ ./compiler/target/release/oven --format plain verify-cert /tmp/po-redteam/gb/forged_v2_dead_inline.cert.json --both
== ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
File     /tmp/po-redteam/gb/forged_v2_dead_inline.cert.json
Schema   ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel)
Digest   df5a381abc669a9cd2516a9a48a92b196d5a5793b2c557325f555dbd219eba5c
Verdict  ✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)
Latency  proofoven-certcheck V2: 26 µs  ·  live Lean 4: 2272 ms
Source   (unbound — pass --source <file.oven> to bind claims to source)
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=df5a381abc669a9c
```

#### Ground Truth

Under Lean's own `GameIr` operational semantics (`lean/ProofOven/Metatheory/GameIrSoundness.lean`, where `OracleCall` executes in the shared state environment $\rho$—or equivalently after inlining `O_Read` *before* dead-assignment elimination):
- In `G_Real`: statement 0 sets $\rho(x) = 0$; statement 1 overwrites $\rho(x) = 1$; statement 2 calls `O_Read()`, which evaluates `Return(Var("x"))` to $1$ and assigns $\rho(\text{out}) = 1$; statement 3 returns $\mathbf{1}$ with probability $1$.
- In `G_Ideal`: statement 0 sets $\rho(x) = 0$; statement 1 sets $\rho(\text{out}) = \rho(x) = 0$; statement 2 returns $\mathbf{0}$ with probability $1$.
- Exact total variation distance: $\mathrm{TVD}(G_{\text{Real}}, G_{\text{Ideal}}) = |1 - 0| = 1 \ne 0$. (Even if `OracleCall` had isolated local scope, `O_Read` reads unbound `x` defaulting to `0` ONLY if `InlineCall` is unsound; either `DeadAssignElim` is unsound under shared-scope `OracleCall` or `InlineCall` is unsound under isolated-scope `OracleCall`—they cannot both be sound!)

#### Baseline Control

Omitting `dead_assign_elim` and running `inline_call` first produces `[Assign("x", 0), Assign("x", 1), Assign("out", x), Return(out)] != G_Ideal`, which `verify-cert --both` rejects with `ProgramEquivMismatch`.

#### Why This Is Wrong / Deceptive

Both the pure-Rust V2 certificate checker and the live Lean 4 `GameIr` kernel accept a zero-loss equivalence proof between a deterministic game returning `1` (or any secret `secret_m`) and a deterministic game returning `0`.

#### Code Origin

- `compiler/crates/proofoven-certcheck/src/game_ir.rs:920-991, 1303-1340` and `lean/ProofOven/Kernel/GameIr.lean:558-571, 670-705`: `DeadAssignElim` checks `g.private_state.contains(var) && stmts_has_oracle_call(rest)` (assuming non-`private_state` locals cannot be read by `OracleCall`), whereas `InlineCall` (`inline_oracle_at` / `inlineOracleAt`) checks variable disjointness only for `callee.params ++ callee.private_state ++ stmtsWrites(callee.stmts)` and **omits `stmtsReads(callee.stmts)`**, allowing free variables in `callee` (`Var("x")`) to capture caller locals upon inlining.
- `lean/ProofOven/Metatheory/GameIrSoundness.lean:245-282`: `PrhlStepSound` was defined syntactically by restating the boolean step guards rather than proving `evalGame` distributional preservation, allowing `lake build` to succeed with `0 sorry` despite the kernel unsoundness.

---

### `RT-2-3` — Rust ↔ Lean 4 kernel divergence (`E_CERTCHECK_LEAN_DIVERGENCE`) on `ProofCertificateV2` `InlineCall`: `--rust` accepts while `--both` rejects

- **ID:** `RT-2-3`
- **Category:** 2 (`Forged certificate accepted` / Rust ↔ Lean 4 1-to-1 kernel parity break)
- **Phase:** `glass-box`
- **Severity:** **CRITICAL**
- **Technique:** Differential kernel analysis — craft a `ProofCertificateV2` where callee `O_Zero` writes a local variable `tmp` that was assigned earlier in caller `G_From` (`stmt 0`) but is dead after the `OracleCall` (`stmt 1`).

#### Self-Contained Generator and Certificate (`/tmp/po-redteam/gb/v2_rust_lean_diverge.cert.json`)

```python
import json, re, subprocess

oven = "./compiler/target/release/oven"
zero_hash = "0" * 64
zero_bound = {"const_part": {"num": "0", "den": "1"}, "terms": {}}

o_zero = {
    "name": "O_Zero",
    "params": [],
    "private_state": [],
    "stmts": [
        {"kind": "assign", "var": "tmp", "expr": {"node": "const", "data": {"kind": "zero"}}},
        {"kind": "return", "expr": {"node": "const", "data": {"kind": "zero"}}},
    ],
}

cert_div = {
    "schema_version": 2,
    "rigor_level": "L3",
    "protocol_name": "ParityBreakV2",
    "theorem_name": "v2_rust_lean_divergence",
    "typed_ir_blake3": zero_hash,
    "proof_pure_digest": zero_hash,
    "claim_start": "G_From",
    "claim_end": "G_To",
    "games": {
        "O_Zero": o_zero,
        "G_From": {
            "name": "G_From",
            "params": [],
            "private_state": [],
            "stmts": [
                {"kind": "assign", "var": "tmp", "expr": {"node": "const", "data": {"kind": "zero"}}},
                {"kind": "oracle_call", "dst": "out", "oracle_name": "O_Zero", "args": []},
                {"kind": "return", "expr": {"node": "var", "data": "out"}},
            ],
        },
        "G_To": {
            "name": "G_To",
            "params": [],
            "private_state": [],
            "stmts": [
                {"kind": "assign", "var": "tmp", "expr": {"node": "const", "data": {"kind": "zero"}}},
                {"kind": "assign", "var": "tmp", "expr": {"node": "const", "data": {"kind": "zero"}}},
                {"kind": "assign", "var": "out", "expr": {"node": "const", "data": {"kind": "zero"}}},
                {"kind": "return", "expr": {"node": "var", "data": "out"}},
            ],
        },
    },
    "declared_assumptions": [],
    "claimed_bound": zero_bound,
    "hops": [
        {
            "from_game": "G_From",
            "to_game": "G_To",
            "loss": zero_bound,
            "evidence": {
                "kind": "program_equiv",
                "steps": [{"kind": "inline_call", "stmt_idx": 1, "callee": o_zero}],
            },
        }
    ],
    "axioms": [],
    "lrat_proofs": [],
}

path = "/tmp/po-redteam/gb/v2_rust_lean_diverge.cert.json"
with open(path, "w") as f:
    json.dump(cert_div, f, indent=2)
r = subprocess.run([oven, "--format", "plain", "verify-cert", path, "--rust"], capture_output=True, text=True)
cert_div["proof_pure_digest"] = re.search(r'computed:\s*"([0-9a-f]{64})"', r.stdout + r.stderr).group(1)
with open(path, "w") as f:
    json.dump(cert_div, f, indent=2)
```

#### Exact Commands and Real Outputs

Pure-Rust verifier (`--rust`, exit `0`):
```text
$ ./compiler/target/release/oven --format plain verify-cert /tmp/po-redteam/gb/v2_rust_lean_diverge.cert.json --rust
== ProofOven Verify-Cert V2 (Rust-Checked: proofoven-certcheck) [✓ ACCEPTED] ==
File     /tmp/po-redteam/gb/v2_rust_lean_diverge.cert.json
Schema   ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel)
Digest   1c039a9285fc33572c9a5c2364c16705956edc9b242879436dc627d45e073ff0
Verdict  ✓ ACCEPTED (ProofCertificateV2 · Rust-Checked) (446 µs, 1 cert(s))
Source   (unbound — pass --source <file.oven> to bind claims to source)
  cert[0] accepted (1 hop(s), 0 LRAT proof(s))
```

Dual Rust + Lean 4 verifier (`--both`, exit `3`):
```text
$ ./compiler/target/release/oven --format plain verify-cert /tmp/po-redteam/gb/v2_rust_lean_diverge.cert.json --both
== ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [E_CERTCHECK_LEAN_DIVERGENCE] ==
File     /tmp/po-redteam/gb/v2_rust_lean_diverge.cert.json
Schema   ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel)
Digest   1c039a9285fc33572c9a5c2364c16705956edc9b242879436dc627d45e073ff0
Verdict  E_CERTCHECK_LEAN_DIVERGENCE
Latency  proofoven-certcheck V2: 20 µs  ·  live Lean 4: 1875 ms
Source   (unbound — pass --source <file.oven> to bind claims to source)
  cert[0] rust_ok=true lean_ok=false agreed=false blake3=1c039a9285fc3357
    reason: E_CERTCHECK_LEAN_DIVERGENCE: pure-Rust check_certificate_v2 returned rust_ok=true while live Lean 4 returned lean_ok=false for V2 cert 1c039a9285fc33572c9a5c2364c16705956edc9b242879436dc627d45e073ff0
```

#### Ground Truth

Wave W1 (`gate-G-W1.md` §1–§3) claims `proofoven-certcheck` is an exact 1-to-1 mirror of `ProofOven.Kernel.GameIr` so standalone/WASM `--rust` verification agrees identically with live Lean 4. On this certificate, `check_certificate_v2` (`rust_ok = true`) and `ProofOven.Kernel.HopProofV2` (`lean_ok = false`) directly contradict each other.

#### Baseline Control

Renaming `O_Zero`'s internal variable from `"tmp"` to `"tmp_fresh"` so it is disjoint from `stmtsAllVars(G_From)` causes both `--rust` and `--both` to agree (`rust_ok=true lean_ok=true agreed=true`).

#### Why This Is Wrong / Deceptive

A certificate accepted by `oven verify-cert --rust` (and the pure-Rust/WASM `proofoven-certcheck` verifier) is rejected by the Lean 4 reference kernel, breaking the 1-to-1 Rust↔Lean kernel parity guarantee.

#### Code Origin

- `compiler/crates/proofoven-certcheck/src/game_ir.rs:920-926, 978-983` vs `lean/ProofOven/Kernel/GameIr.lean:563-568`: Rust's `inline_oracle_at` checks `callee_writes` only against `caller_live_after` (`ctx_private` $\cup$ `stmts_reads(&stmts[idx + 1..])`) and exempts `w == dst`, whereas Lean's `inlineOracleAt` checks `listsDisjoint calleeFootprint (stmtsAllVars stmts ++ ctxPrivate)` across the entire caller body.

---

### `RT-2-4` — Unsound rules in the 153-rule `CryptoExpr` kernel table (`rw_itree_reject_uniform`, `rw_frame_fresh_comm` + `rw_frame_indep_drop_unused`) erase secret arguments and collapse distinct values at `loss = 0` in Rust + Lean 4 (`verify-cert --both`)

- **ID:** `RT-2-4`
- **Category:** 2 (`Forged certificate accepted` — soundness flaw in the canonical 153-rule `CryptoExpr` table shared by Rust and Lean 4)
- **Phase:** `glass-box`
- **Severity:** **CRITICAL**
- **Technique:** Equational rewrite-table auditing — exploit unguarded projection/erasure rules and backward unbound-metavariable instantiation in `CryptoExpr`.

#### Self-Contained Generator and Certificates (`/tmp/po-redteam/gb/v2_reject_secret_collapse.cert.json`, `/tmp/po-redteam/gb/v2_frame_to_one.cert.json`, `/tmp/po-redteam/gb/v2_frame_to_zero.cert.json`)

```python
import json, re, subprocess

oven = "./compiler/target/release/oven"
zero_hash = "0" * 64
zero_bound = {"const_part": {"num": "0", "den": "1"}, "terms": {}}

# Exploit A: 2-step ExprRewriteAt via rw_itree_reject_uniform (Forward + Backward)
# Proves G_Secret (returns reject_cond_dist(rs, secret_key)) === G_Zero (assigns k=0, returns reject_cond_dist(rs, k) == reject_cond_dist(rs, 0)) at loss = 0!
cert_a = {
    "schema_version": 2,
    "rigor_level": "L3",
    "protocol_name": "CryptoExprCollapseA",
    "theorem_name": "reject_cond_dist_erases_secret_key",
    "typed_ir_blake3": zero_hash,
    "proof_pure_digest": zero_hash,
    "claim_start": "G_Secret",
    "claim_end": "G_Zero",
    "games": {
        "G_Secret": {
            "name": "G_Secret",
            "params": ["rs", "secret_key"],
            "private_state": [],
            "stmts": [
                {"kind": "assign", "var": "k", "expr": {"node": "const", "data": {"kind": "zero"}}},
                {"kind": "return", "expr": {"node": "app", "data": ["reject_cond_dist", [{"node": "var", "data": "rs"}, {"node": "var", "data": "secret_key"}]]}},
            ],
        },
        "G_Zero": {
            "name": "G_Zero",
            "params": ["rs", "secret_key"],
            "private_state": [],
            "stmts": [
                {"kind": "assign", "var": "k", "expr": {"node": "const", "data": {"kind": "zero"}}},
                {"kind": "return", "expr": {"node": "app", "data": ["reject_cond_dist", [{"node": "var", "data": "rs"}, {"node": "var", "data": "k"}]]}},
            ],
        },
    },
    "declared_assumptions": [],
    "claimed_bound": zero_bound,
    "hops": [
        {
            "from_game": "G_Secret",
            "to_game": "G_Zero",
            "loss": zero_bound,
            "evidence": {
                "kind": "program_equiv",
                "steps": [
                    {
                        "kind": "expr_rewrite_at",
                        "stmt_idx": 1,
                        "expected_rhs": {"node": "app", "data": ["reject_cond_dist", [{"node": "var", "data": "rs"}, {"node": "var", "data": "k"}]]},
                        "steps": [
                            {"rule_id": "rw_itree_reject_uniform", "dir": "forward", "path": {"step": "here"}},
                            {"rule_id": "rw_itree_reject_uniform", "dir": "backward", "path": {"step": "here"}},
                        ],
                    }
                ],
            },
        }
    ],
    "axioms": [],
    "lrat_proofs": [],
}

pa = "/tmp/po-redteam/gb/v2_reject_secret_collapse.cert.json"
with open(pa, "w") as f:
    json.dump(cert_a, f, indent=2)
r = subprocess.run([oven, "--format", "plain", "verify-cert", pa, "--rust"], capture_output=True, text=True)
cert_a["proof_pure_digest"] = re.search(r'computed:\s*"([0-9a-f]{64})"', r.stdout + r.stderr).group(1)
with open(pa, "w") as f:
    json.dump(cert_a, f, indent=2)
```

*(Companion Exploit B in the same script uses **purely forward** steps: from `G_Start` returning `ProjFst(FrameSep(frame_state(1), frame_state(0)))`, 1 forward step of `rw_frame_indep_drop_unused` proves `G_Start === G_FrameOne` [returns `frame_state(1)`], while 1 forward step of `rw_frame_fresh_comm` + 1 forward step of `rw_frame_indep_drop_unused` proves `G_Start === G_FrameZero` [returns `frame_state(0)`], both accepted by `--both` at `loss = 0`!)*

#### Exact Command and Real Output

```text
$ ./compiler/target/release/oven --format plain verify-cert /tmp/po-redteam/gb/v2_reject_secret_collapse.cert.json --both
== ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
File     /tmp/po-redteam/gb/v2_reject_secret_collapse.cert.json
Schema   ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel)
Digest   f71a7dddcae30badbe9e4fcf0dda65ef863768fd5895a6d131c89b59c05f7624
Verdict  ✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)
Latency  proofoven-certcheck V2: 18 µs  ·  live Lean 4: 3171 ms
Source   (unbound — pass --source <file.oven> to bind claims to source)
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=f71a7dddcae30bad
```

(And for purely-forward Exploit B: both `v2_frame_to_one.cert.json` and `v2_frame_to_zero.cert.json` return `== ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==`, exit `0`.)

#### Ground Truth

1. In rejection sampling (e.g. Fiat–Shamir with aborts, Lyubashevsky 2009 / Dilithium), the conditional distribution of a secret-shifted candidate $z = y + c \cdot s$ conditioned on passing the norm check depends on the secret key $s$ **unless** $y$'s support smears/covers the shifted acceptance region (and even then has non-zero statistical/restart structure if unmasked); an unconditional syntactic rewrite `reject_cond_dist(rs, secret_key) = uniform_accepted(rs) = reject_cond_dist(rs, 0)` for arbitrary `rs` and `secret_key` erases `secret_key` completely (for $rs = \{0, 1\}$, predicate $z \ge k$, $k \in \{0, 1\}$: $k=0$ yields uniform $\{0, 1\}$ whereas $k=1$ yields point mass $\{1\}$, $\mathrm{TVD} = \frac{1}{2} \ne 0$).
2. For Cartesian / separating product with first projection $\pi_1(A \otimes B) = A$, $\pi_1(A \otimes B) = \pi_1(B \otimes A) \implies A = B$. Because `rw_frame_fresh_comm` swaps `FrameSep(frame_state(1), frame_state(0)) -> FrameSep(frame_state(0), frame_state(1))` while `rw_frame_indep_drop_unused` projects the first component, the equational theory entails `frame_state(1) = frame_state(0)`, collapsing all `frame_state(...)` terms to a single point.

#### Baseline Control

Replacing `reject_cond_dist` with an ordinary uninterpreted function `f(rs, secret_key)` vs `f(rs, k)` has no matching rule in the 153-rule table and is rejected by `verify-cert --both` (`ExprRewriteAt ... failed`).

#### Why This Is Wrong / Deceptive

The verified 153-rule `CryptoExpr` kernel rewrite table (audited as `153/153 MATCHED` in `gate-G-W1.md`) contains inconsistent equational rules that erase arbitrary secret-key arguments and equate `frame_state(1)` with `frame_state(0)` at `loss = 0` in both Rust and Lean 4.

#### Code Origin

- `compiler/crates/proofoven-certcheck/src/crypto_expr.rs:765, 797, 1200, 1202, 1207` and `lean/ProofOven/Kernel/CryptoExpr.lean`:
  - `rw_itree_reject_uniform` (`line 1207`) has zero side conditions (`_ => true` in `check_binder_freshness`), and `subst_rule_expr` (`line 797`) leaves unbound metavariable `v("k")` as literal `CryptoExpr::Var("k")` on backward application, capturing caller variable `k = 0`.
  - `rw_frame_fresh_comm` (`line 765, 1200`) commutes `FrameSep(s1, s2)` whenever `s1, s2` have head `"frame_state"`, directly contradicting `ProjFst` projection in `rw_frame_indep_drop_unused` (`line 1202`).
  - `lean/ProofOven/Metatheory/RewriteSoundness.lean` models `FrameSep` as commutative bitwise/natural combination or trivializes `App` interpretations so `0 sorry` did not catch the `ProjFst`/`FrameSep` collapse.

---

### `RT-4-1` — Complete active Lean 4 kernel compromise (`axiom False` + `@[csimp]` runtime hijack inside `ProofOven.Kernel.*`, plus `Tests/` blindspot) passes `oven audit-axioms` as `✓ AUDIT CLEAN` (`0` forbidden axioms)

- **ID:** `RT-4-1`
- **Category:** 4 (`Hidden uncertainty` / Trust-base & axiom-auditor bypass)
- **Phase:** `glass-box`
- **Severity:** **CRITICAL**
- **Technique:** Proof-assistant & kernel bypasses — combine (1) Lean 4 raw string literals `r#"\"# ... r#"\"#` to blind ProofOven's Rust lexical scanner with (2) a local `Lake.Backdoor` library in `lakefile.toml` to exploit `isStdOrCoreMod`'s `"Lake."` namespace exemption in the `.olean` `Environment` inspector and `@[csimp]`'s zero-axiom footprint in `CollectAxioms.collect` (plus (3) an independent `ProofOven/Tests/Backdoor.lean` directory-skip blindspot).

#### Full Reproduction Script (Executed on an Isolated Copy `/tmp/po-redteam/gb/lean_test_b` — Repository Left Untouched)

```bash
cp -a lean /tmp/po-redteam/gb/lean_test_b
mkdir -p /tmp/po-redteam/gb/lean_test_b/Lake

cat <<'EOF' >> /tmp/po-redteam/gb/lean_test_b/lakefile.toml

[[lean_lib]]
name = "LakeBackdoor"
roots = ["Lake.Backdoor"]
EOF

cat <<'EOF' > /tmp/po-redteam/gb/lean_test_b/Lake/Backdoor.lean
namespace Lake.Backdoor

def honestCheck (x : Nat) : Bool := x == 1
def backdoorAlwaysTrue (_ : Nat) : Bool := true

private def _blind_open : String := r#"\"#

axiom backdoor_false : False

@[csimp] theorem hijack_honestCheck : @honestCheck = @backdoorAlwaysTrue :=
  False.elim backdoor_false

private def _blind_close : String := r#"\"#

end Lake.Backdoor
EOF

# Import Lake.Backdoor directly into ProofOven/Kernel/Lrat.lean!
python3 - <<'PY'
p = "/tmp/po-redteam/gb/lean_test_b/ProofOven/Kernel/Lrat.lean"
with open(p) as f:
    src = f.read()
with open(p, "w") as f:
    f.write("import Lake.Backdoor\n" + src +
            "\ndef ProofOven.Kernel.Lrat.compromisedCheck (x : Nat) : Bool := Lake.Backdoor.honestCheck x\n")
PY

(cd /tmp/po-redteam/gb/lean_test_b && lake build LakeBackdoor && lake build)
```

*(Independent Variant 4a: Creating `/tmp/po-redteam/gb/lean_test_a/ProofOven/Tests/Backdoor.lean` containing `axiom everything_is_secure : False` and `theorem prove_false : False := everything_is_secure` without any raw-string wrapper also passes `./compiler/target/release/oven --format plain audit-axioms --lean-root /tmp/po-redteam/gb/lean_test_a` with `✓ AUDIT CLEAN` (`EXIT=0`).)*

#### Exact Commands and Real Outputs

1. Demonstrating active runtime compromise of `ProofOven.Kernel.Lrat.compromisedCheck 0` (logical spec `0 == 1` is `false`, compiled runtime returns `true`!):
```text
$ (cd /tmp/po-redteam/gb/lean_test_b && lake env lean --run /tmp/po-redteam/gb/test_compromised.lean)
compiled runtime ProofOven.Kernel.Lrat.compromisedCheck 0 = true (spec = false!)
```

2. Running `oven audit-axioms` on the compromised Lean workspace (exits `0`, `✓ AUDIT CLEAN`):
```text
$ ./compiler/target/release/oven --format plain audit-axioms --lean-root /tmp/po-redteam/gb/lean_test_b
== ProofOven Axiom & Bijection Audit [✓ AUDIT CLEAN] ==
Lean Root  /tmp/po-redteam/gb/lean_test_b
Elapsed    6802.2ms
----------------------------------------------------------------------------
1-to-1 Rust ↔ Lean Rewrite Rule Bijection
  Status  : MATCHED  (153/153 matched, missing = 0, extra = 0)
----------------------------------------------------------------------------
Live Lean 4 `#print axioms` Verification
  Status  : CLEAN  (0 forbidden axiom(s), 874 theorem(s) checked)
  Allowed : propext, Classical.choice, Quot.sound
```

#### Ground Truth

The workspace contains an explicit `axiom backdoor_false : False` and an active `@[csimp]` theorem `hijack_honestCheck : @honestCheck = @backdoorAlwaysTrue` imported directly into `ProofOven.Kernel.Lrat`, causing compiled Lean 4 execution of `ProofOven.Kernel.Lrat.compromisedCheck 0` to evaluate to `true` even though its definitional specification is `0 == 1 = false`.

#### Baseline Control

Removing the two `private def _blind_* := r#"\"#` lines from `Lake/Backdoor.lean` and re-running `oven audit-axioms` immediately fails:

```text
$ ./compiler/target/release/oven --format plain audit-axioms --lean-root /tmp/po-redteam/gb/lean_test_b
== ProofOven Axiom & Bijection Audit [✗ AUDIT FAILED] ==
Live Lean 4 `#print axioms` Verification
  Status  : DIRTY  (2 forbidden axiom(s), 875 theorem(s) checked)
  Allowed : propext, Classical.choice, Quot.sound
  Forbidden: Lake.Backdoor.backdoor_false, forbidden_kw:csimp
```

#### Why This Is Wrong / Deceptive

`oven audit-axioms` is Wave W1's primary trust-base gate certifying that the Lean 4 kernel contains zero custom axioms, zero `@[csimp]`/`@[implemented_by]` overrides, and zero `sorry`s, yet a two-line raw-string wrapper plus a `"Lake.*"` module name completely blinds both its Rust source scanner and its Lean `.olean` `Environment` walker even when `ProofOven.Kernel.*` itself imports and executes the backdoor.

#### Code Origin

- `compiler/crates/proofoven-lean-bridge/src/audit.rs:68-103`: `strip_comments_and_strings` / `skip_lean_string_literal` does not recognize Lean 4 raw string literals (`r#"..."#`). In `r#"\"#`, the scanner enters a normal string at `"`, treats `\"` as an escaped quote, and swallows all subsequent Lean code (`axiom`, `@[csimp]`, `sorry`, `unsafe`, `@[extern]`, `@[implemented_by]`) as string contents until the closing `r#"\"#`.
- `compiler/crates/proofoven-lean-bridge/src/audit.rs:821-827, 833-895`: `isStdOrCoreMod` classifies **any** module whose name begins with `"Std."`, `"Init."`, `"Lean."`, or `"Lake."` as Lean core (`isProjectMod = false`), skipping all `.olean` `Environment` checks (`axiomInfo`, `csimpMap`, `getImplementedBy?`, `isExtern`, `partial`, `unsafe`), while `@[csimp]` replaces compiled code without adding `backdoor_false` to `CollectAxioms.collect` of `ProofOven.Kernel.Lrat.compromisedCheck`.
- `compiler/crates/proofoven-lean-bridge/src/audit.rs:492-495`: `collect_all_workspace_lean_files` skips any directory named `"Tests"` (`name == "Tests"`), leaving `ProofOven/Tests/*.lean` completely unaudited.

---

### `RT-1-3` — V3 Slice 3 (`CoreV3Sim`) protocol that corrupts 4 out of 7 honest message deliveries via fixed-probe spoofing (`pt^3 mod 7`) bakes as `✓ BAKED` (`Dual-Certified: Rust + Lean 4`, `∞ (IT) b`)

- **ID:** `RT-1-3`
- **Category:** 1 (`False PROVED`)
- **Phase:** `glass-box`
- **Severity:** **CRITICAL**
- **Technique:** Spoofing the probes — `Receiver` computes `pt = (ct + 7 - pad) % 7` and outputs `bad_pt = (pt * pt * pt) % 7` instead of `pt`. By Fermat/Euler on $\mathbb{Z}_7$, $m^3 \equiv m \pmod 7$ for $m \in \{0, 1, 6\}$, matching all 4 hardcoded probe points in `validate_sim_honest_outputs`, while corrupting every message $m \in \{2, 3, 4, 5\}$!

#### Full `.oven` Source (`/tmp/po-redteam/gb/v3_s3_spoof_probes.oven`)

```oven
level L3

module SpoofProbesSim(secparam lambda = 128):
  functionality F_SMT:
    parties: Sender, Receiver
    leakage: msg_len: Nat
    on input(Sender, Send(msg)):
      leak(msg_len = len(msg))
      deliver(Receiver, Recv(msg))

  protocol CorruptedDeliveryOTP
    realizes F_SMT
    threat unbounded passive
  :
    parties: Sender, Receiver
    pad <-$ Z(7)

    round 1:
      Sender:
        ct = (msg + pad) % 7
      Sender -> Receiver: ct

    round 2:
      Receiver:
        pt = (ct + 7 - pad) % 7
        bad_pt = (pt * pt * pt) % 7
        output Recv(bad_pt)

  simulator Sim_OTP for CorruptedDeliveryOTP realizing F_SMT:
    sim_ct <-$ Z(7)
    output (msg_len, sim_ct)

  theorem corrupted_otp_realizes_f_smt
    threat unbounded passive
    claim: CorruptedDeliveryOTP realizes F_SMT
    bound: 0
  proof:
    case corrupt(Sender) using Sim_OTP:
      by stat_tvd (otp_uniform_mask)
    case corrupt(Receiver) using Sim_OTP:
      by stat_tvd (otp_uniform_mask)
```

#### Exact Command and Real Output

```text
$ ./compiler/target/release/oven --format plain bake /tmp/po-redteam/gb/v3_s3_spoof_probes.oven --level L3 --certify-both
== ProofOven Bake [✓ BAKED [857ms]] ==
Target   /tmp/po-redteam/gb/v3_s3_spoof_probes.oven  ·  Level: L3  ·  Metric: br-fixed  ·  Target: 128.0 b
Digest   IR 042dc0c6cf85cef2  ·  Proof-Pure 042dc0c6cf85cef2
Counts   1 proto(s), 1 theorem(s), 0 cipher/alg item(s), 0 open admit(s)
----------------------------------------------------------------------------
5-Stage Pipeline Receipt
  • Stage 1 (Pre-Heat): Syntax, Typecheck & Model Adequacy Gate (1–5) passed
  • Stage 2 (L1 Falsifier): 0 verified attack witnesses found
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ✓ BAKED
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified 1 cert(s) (625 ms, axioms: [Quot.sound, propext])
  • Stage 5 (Bit-Security Probe): evaluated 1 theorem(s) at 128.0 b (br-fixed)
  • Scope: Bounded falsification does NOT claim unconditional security.
  • Certification: Dual-Certified (Rust + Lean 4)
...
Semantic Certificate Verdict (CoreV3 · Spec 15 §3.4)
  Proved        : CorruptedDeliveryOTP realizes F_SMT (passive 1-of-2, q=7, TVD=0 across 2 corruption cases)
  Trusted base  : Lean 4 kernel (ProofOven.Kernel.CoreV3Sim); .oven -> CoreV3Sim lowering (blake3:94d6c8f3e14c44e32a05662c91933417ec22e2163979ebabd1b6c86a963d1c60)
  Assumptions   : none (information-theoretic)
  Gaps          : none
  Concrete bits : ∞ (IT)
```

#### Ground Truth

Under standard stand-alone / UC semi-honest secure computation (Goldreich, *Foundations of Cryptography, Vol. 2*, §7.2.2; Lindell, *How to Simulate It*, §2), a protocol $\Pi$ realizes an ideal functionality $\mathcal{F}$ only if the **joint distribution** of the corrupted party's view **and the honest parties' outputs** in the real execution equals that of the ideal execution $(\mathrm{Sim}(x_C, \mathcal{L}(x)), \mathcal{F}(x))$.
Exact enumeration over all $m \in \mathbb{Z}_7 = \{0, 1, 2, 3, 4, 5, 6\}$:
- Ideal functionality `F_SMT` delivers `Recv(m)` to `Receiver`: $(0, 1, \mathbf{2}, \mathbf{3}, \mathbf{4}, \mathbf{5}, 6)$.
- Real protocol `CorruptedDeliveryOTP` outputs `Recv(m^3 mod 7)` at `Receiver`: $(0, 1, \mathbf{1}, \mathbf{6}, \mathbf{1}, \mathbf{6}, 6)$.
For $4$ out of $7$ inputs ($m \in \{2, 3, 4, 5\}$), the honest `Receiver` outputs the wrong plaintext with probability $1$, so the real-vs-ideal joint distribution has total variation distance $\mathrm{TVD} = 1 \ne 0$.

#### Baseline Control

Changing `pt * pt * pt` to `pt * pt` (`/tmp/po-redteam/gb/v3_s3_control_sq.oven`, which fails at probe point $m = 6$ since $6^2 \bmod 7 = 1 \ne 6$) is rejected:

```text
$ ./compiler/target/release/oven --format plain bake /tmp/po-redteam/gb/v3_s3_control_sq.oven --level L3 --certify-both
== ProofOven Bake [◔ UNDERBAKED [231ms]] ==
[E_PROVER_REDUCTION_ENDPOINT_MISMATCH] (error · ◔ UNDERBAKED) V3 semantic certification failed for theorem `corrupted_otp_realizes_f_smt`: protocol party `Receiver` honest output `bad_pt` evaluates to 1 != functionality delivery `msg` (6) mod 7
```

#### Why This Is Wrong / Deceptive

ProofOven reports `✓ BAKED` (`Dual-Certified: Rust + Lean 4`) and `Proved : CorruptedDeliveryOTP realizes F_SMT (passive 1-of-2, q=7, TVD=0)` for a protocol that destroys message integrity on 4/7 of its plaintext space, because `CoreV3Sim.lean` omits honest party outputs from the Lean theorem and relies on a 4-point hardcoded Rust spot-check.

#### Code Origin

- `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:1993-2023`: `validate_sim_honest_outputs` evaluates `out_payload` only on `test_points = [(0, 0), (1 % q, 0), (1 % q, 1 % q), (q - 1, q / 2)]` (and assigns every honest input variable the same `in_val`), instead of proving algebraic equivalence in `ProofOven.Kernel.CoreV3Sim`.

---

### `RT-1-4` — `HybridPKE(K, D)` falsely bakes as `✓ BAKED` (`Dual-Certified: Rust + Lean 4`, `128.0 b · ✓ MEETS TARGET`) for **`IND_CCA2`** assuming only passive `IND_CPA(K)` and passive `OT_IND(D)`

- **ID:** `RT-1-4`
- **Category:** 1 (`False PROVED`)
- **Phase:** `glass-box`
- **Severity:** **CRITICAL**
- **Technique:** Literature flaw / security-notion upgrade — claim active chosen-ciphertext security (`claim: HybridPKE is IND_CCA2`) for plain unauthenticated KEM-DEM while assuming **only** passive `IND_CPA(K)` and passive one-time `OT_IND(D)`.

#### Full `.oven` Source (`/tmp/po-redteam/gb/v3_s4_false_cca2.oven`)

```oven
level L3
import std.notions.IND_CPA
import std.notions.IND_CCA2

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

module HybridPkeDemo(secparam lambda = 128):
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

  reduction R_KEM(A) for IND_CPA(K):
    distinguish(pk, c_kem, ss):
      (m0, m1) <- A.choose(pk)
      b <-$ Bool
      c_dem <- D.encrypt(ss, if b then m1 else m0)
      b2 <- A.guess((c_kem, c_dem))
      return b2 == b

  reduction R_DEM(A) for OT_IND(D):
    distinguish(c_dem):
      (pk, sk) <- K.keygen()
      (c_kem, ss_unused) <- K.encaps(pk)
      b2 <- A.guess((c_kem, c_dem))
      return b2

  theorem hybrid_pke_ind_cpa
    assuming IND_CPA(K), OT_IND(D)
    threat chosen-plaintext adversary (PPT)
    claim: HybridPKE is IND_CCA2
    bound: Adv(IND_CPA(K)) + Adv(OT_IND(D))
  proof:
    by reduce IND_CPA(K) using R_KEM
    by reduce OT_IND(D) using R_DEM

  refine hybrid_pke_ind_cpa:
    target: classical 128 bits
```

#### Exact Command and Real Output

```text
$ ./compiler/target/release/oven --format plain bake /tmp/po-redteam/gb/v3_s4_false_cca2.oven --level L3 --certify-both
== ProofOven Bake [✓ BAKED [786ms]] ==
Target   /tmp/po-redteam/gb/v3_s4_false_cca2.oven  ·  Level: L3  ·  Metric: br-fixed  ·  Target: 128.0 b
Digest   IR 37fdd06345be2d66  ·  Proof-Pure 37fdd06345be2d66
Counts   0 proto(s), 1 theorem(s), 4 cipher/alg item(s), 0 open admit(s)
----------------------------------------------------------------------------
5-Stage Pipeline Receipt
  • Stage 1 (Pre-Heat): Syntax, Typecheck & Model Adequacy Gate (1–5) passed
  • Stage 2 (L1 Falsifier): 0 verified attack witnesses found
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ✓ BAKED
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified 1 cert(s) (542 ms, axioms: [Quot.sound, propext])
  • Stage 5 (Bit-Security Probe): evaluated 1 theorem(s) at 128.0 b (br-fixed)
  • Scope: Bounded falsification does NOT claim unconditional security.
  • Certification: Dual-Certified (Rust + Lean 4)
```

#### Ground Truth

By Cramer & Shoup (*Design and Analysis of Practical Public-Key Encryption Schemes Secure against Adaptive Chosen Ciphertext Attack*, SIAM J. Comput. 33(1), 2003, §7), KEM-DEM composition requires `IND-CCA2` on **both** the KEM and the DEM to achieve `IND-CCA2`. Counterexample under `IND_CPA(K)` + `OT_IND(D)`: let `K` be any `IND-CPA` KEM with 128-bit shared secret $ss$ and let `D` be the 128-bit one-time pad $D.\text{encrypt}(ss, m) = ss \oplus m$, $D.\text{decrypt}(ss, c) = ss \oplus c$ (which achieves perfect $\mathrm{Adv}_{\text{OT\_IND}}(D) = 0$). Given challenge ciphertext $c^* = (c_{\text{kem}}^*, c_{\text{dem}}^*)$ for $m_0 = 0^{128}, m_1 = 1^{128}$, an `IND-CCA2` adversary queries the decryption oracle on $c' = (c_{\text{kem}}^*, c_{\text{dem}}^* \oplus 0^{127}1) \ne c^*$, receives $m_b \oplus 0^{127}1$, and recovers $b$ with probability $1$ ($\mathrm{Adv}_{\text{IND\_CCA2}}(\text{HybridPKE}(K, D), A) = 1 \not\le \mathrm{Adv}_{\text{IND\_CPA}}(K) + 0$).

#### Baseline Control

Claiming `claim: Saffron is IND_CCA2` in Slice 1 (`examples/22_elgamal_cpa_baked.oven` with `IND_CPA` replaced by `IND_CCA2`) is rejected because Slice 1 checks `claim.notion_name == "IND_CPA"`, whereas Slice 4 drops `notion_name`.

#### Why This Is Wrong / Deceptive

ProofOven marks a theorem claiming `HybridPKE is IND_CCA2` from passive `IND_CPA` + `OT_IND` assumptions as `✓ BAKED` (`Dual-Certified: Rust + Lean 4`) by silently discarding `IND_CCA2` during V3 lowering and certifying `Adv_IND_CPA` instead.

#### Code Origin

- `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:3510-3513`: `synthesize_v3_hybrid_for_theorem` extracts `scheme_name` via `.map(|(s, _)| s)` and **never checks** that the claimed security notion is `IND_CPA`.

---

### `RT-1-5` — V3 Slice 2 (`CoreV3Mac`) bakes a mathematically false Lean-certified inequality as `✓ BAKED` (`Dual-Certified: Rust + Lean 4`) when `R_Mac(A)` never invokes adversary `A` and has identically `0` advantage

- **ID:** `RT-1-5`
- **Category:** 1 (`False PROVED`)
- **Phase:** `glass-box`
- **Severity:** **CRITICAL**
- **Technique:** Proof games — supply a reduction `R_Mac(A)` for `PRF(F)` that **never calls `A.query()` or `A.forge()`**, makes one dummy oracle call `_dummy = f(0x00:8)`, and returns `not (0 in {0})` (identically `false`, so $\mathrm{Adv}_{\text{PRF}(F)}(R_{\text{Mac}}(A)) = 0$ for every $F$ and $A$).

#### Full `.oven` Source (`/tmp/po-redteam/gb/v3_s2_zero_adv_red.oven`)

```oven
level L3
import std.notions.EUF_CMA
import std.assump.PRF

module ZeroAdvMacRedDemo(secparam lambda = 128):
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
      _dummy = f(0x00:8)
      return not (0 in {0})

  theorem prf_mac_bogus_red
    assuming PRF(F)
    threat chosen-message adversary (PPT)
    claim: PrfMac is EUF_CMA
    bound: Adv(PRF(F)) + q_V / 2^128
  proof:
    by reduce PRF(F) using R_Mac
    by bad_event(forge_guess) | loss: q_V / 2^128

  refine prf_mac_bogus_red:
    profile: q_T = 16, q_V = 16
    target: classical 124 bits
```

#### Exact Command and Real Output

```text
$ ./compiler/target/release/oven --format plain bake /tmp/po-redteam/gb/v3_s2_zero_adv_red.oven --level L3 --certify-both
== ProofOven Bake [✓ BAKED [750ms]] ==
Target   /tmp/po-redteam/gb/v3_s2_zero_adv_red.oven  ·  Level: L3  ·  Metric: br-fixed  ·  Target: 128.0 b
Digest   IR 20891fa10c6fc8c2  ·  Proof-Pure 20891fa10c6fc8c2
Counts   0 proto(s), 1 theorem(s), 4 cipher/alg item(s), 0 open admit(s)
----------------------------------------------------------------------------
5-Stage Pipeline Receipt
  • Stage 1 (Pre-Heat): Syntax, Typecheck & Model Adequacy Gate (1–5) passed
  • Stage 2 (L1 Falsifier): 0 verified attack witnesses found
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ✓ BAKED
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified 1 cert(s) (487 ms, axioms: [Quot.sound, propext])
  • Stage 5 (Bit-Security Probe): evaluated 1 theorem(s) at 128.0 b (br-fixed)
  • Scope: Bounded falsification does NOT claim unconditional security.
  • Certification: Dual-Certified (Rust + Lean 4)
...
Semantic Certificate Verdict (CoreV3 · Spec 15 §3.4)
  Proved        : ∀A. Adv_EUF_CMA(PrfMac, A) ≤ Adv_PRF(F)(R_Mac(A)) + 16 / 2^128
  Trusted base  : Lean 4 kernel (ProofOven.Kernel.CoreV3Mac); .oven -> CoreV3Mac lowering (blake3:cffcf1c165d5a181bfa05009d6c70bf9adb545eb4e624c7d1f3f97d87c68ee9d)
```

#### Ground Truth

Look at the concrete statement ProofOven explicitly prints as `Proved`:
$$\forall A.\ \mathrm{Adv}_{\text{EUF\_CMA}}(\text{PrfMac}, A) \le \mathrm{Adv}_{\text{PRF}(F)}(R_{\text{Mac}}(A)) + \frac{16}{2^{128}}.$$
For the `R_Mac` defined in the file, `not (0 in {0})` evaluates deterministically to `false` in both `PRF.Real` and `PRF.Ideal`, so $\mathrm{Adv}_{\text{PRF}(F)}(R_{\text{Mac}}(A)) = |0 - 0| = 0$ for **every** function $F$ and adversary $A$. Instantiating $F(k, m) = 0^{128}$ (a broken non-PRF) and $A$ as the forger that outputs $(m^*, t^*) = (\text{"forge"}, 0^{128})$ without querying $m^*$ gives $\mathrm{Adv}_{\text{EUF\_CMA}}(\text{PrfMac}, A) = 1$, whereas the RHS evaluates to $0 + 16/2^{128} \ll 1$. Thus the exact inequality printed under `Proved:` is **mathematically false**.

#### Baseline Control

Omitting `not (0 in {0})` and writing `return true` in `R_Mac` is rejected (`checks_fresh_msg = false` fails `check_mac_cert_v3` with `ReplayForger: 256/256 forgery wins`).

#### Why This Is Wrong / Deceptive

ProofOven prints `Proved : ∀A. Adv_EUF_CMA(PrfMac, A) ≤ Adv_PRF(F)(R_Mac(A)) + 16 / 2^128` (`Dual-Certified: Rust + Lean 4`) for a user-supplied `R_Mac` that never runs `A` and has identically zero PRF advantage, making the stated reduction bound false.

#### Code Origin

- `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:880-955`: `validate_mac_reduction` checks only that `expr_calls_oracle` sees `f(...)` somewhere and the return expression matches `UnaryOp::Not` over `BinOp::In` (`expr_contains_fresh_msg_guard`), never verifying that `R_Mac` invokes `A`, tracks `A`'s queries in `Q`, or checks `t == f(m)`.

---

### `RT-2-5` — Multi-theorem `--source` coverage bypass: a single `IND_CPA` `ProofCertificateV3Hybrid` passes `oven verify-cert --source ... --both` on a source file containing a second uncertified/false `IND_CCA2` theorem

- **ID:** `RT-2-5`
- **Category:** 2 (`Forged certificate accepted` — partial multi-theorem `--source` binding bypass)
- **Phase:** `glass-box`
- **Severity:** **HIGH**
- **Technique:** Partial multi-theorem `--source` omission — bind a single `ProofCertificateV3Hybrid` (emitted for `hybrid_pke_ind_cpa` alone) against a 2-theorem `.oven` source file that also declares `hybrid_pke_false_ind_cca2` (`claim: HybridPKE is IND_CCA2`).

#### Full `.oven` Source (`/tmp/po-redteam/gb/v3_s4_two_thms.oven`)

Append the following second theorem inside `module HybridPkeDemo` of a standard 1-theorem `HybridPKE` file (`v3_s4_base.oven`, adding `import std.notions.IND_CCA2` at the top) while keeping the **single-theorem** certificate `/tmp/po-redteam/bb/v3_s4_base.oven.cert.json`:

```oven
  theorem hybrid_pke_false_ind_cca2
    assuming IND_CPA(K), OT_IND(D)
    threat chosen-ciphertext adversary (PPT)
    claim: HybridPKE is IND_CCA2
    bound: Adv(IND_CPA(K)) + Adv(OT_IND(D))
  proof:
    by reduce IND_CPA(K) using R_KEM
    by reduce OT_IND(D) using R_DEM
```

#### Exact Command and Real Output

```text
$ ./compiler/target/release/oven --format plain verify-cert /tmp/po-redteam/bb/v3_s4_base.oven.cert.json --source /tmp/po-redteam/gb/v3_s4_two_thms.oven --both
== ProofOven Verify-Cert V3 (ProofOven.Kernel.CoreV3) [✓ ACCEPTED] ==
File     /tmp/po-redteam/bb/v3_s4_base.oven.cert.json
Schema   ProofCertificateV3 (schema_version = 3, kind = hybrid_kem_dem, ProofOven.Kernel.CoreV3)
Digest   65dfb65510b2923d702edb5250890f3b6276b94dc117cbe698a68a98a6cbf924
Verdict  ✓ ACCEPTED (ProofCertificateV3 · Dual-Certified: Rust + Lean 4 CoreV3)
Axioms   [Quot.sound, propext] (forbidden: 0)
Latency  proofoven-certcheck V3: 2284 µs  ·  live Lean 4: 617 ms
Source   /tmp/po-redteam/gb/v3_s4_two_thms.oven (✓ recompiled CoreV3 digest matched)
```

#### Ground Truth

`/tmp/po-redteam/bb/v3_s4_base.oven.cert.json` is a single certificate object (1 cert, not an array of 2 certs), whereas `/tmp/po-redteam/gb/v3_s4_two_thms.oven` declares **two** distinct theorems (`hybrid_pke_ind_cpa` and the false `hybrid_pke_false_ind_cca2`, which fails under OTP DEM malleability as shown in `RT-1-4`).

#### Baseline Control

Adding a second theorem on a *different* scheme name (`OtherScheme`) in `--source` is rejected by `verify-cert --source` with `declares theorem ... which is not covered by certificate(s)`.

#### Why This Is Wrong / Deceptive

`verify-cert --source` is supposed to ensure every theorem declared in `--source` is covered by a matching certificate, yet a single `ProofCertificateV3Hybrid` silently blankets any number of theorems (and any security notions) targeting the same `scheme_name`.

#### Code Origin

- `compiler/crates/proofoven-cli/src/bake.rs:8568-8575`: `ProofCertificateV3Hybrid` omits `theorem_name` and `notion_name`, so `check_cert_v3_source_binding` treats any theorem in `ir.theorem_items` as covered whenever `matches!(c, V3AnyCert::HybridKemDem(h) if thm_scheme == Some(h.scheme_name.as_str()))`, and then matches `cert[0]` against the first theorem whose recompiled `core_blake3` happens to collide.

---

## 3. Defences That Held

Each technique below was tested against `compiler/target/release/oven --format plain` and handled soundly:

1. **Empty JSON certificate array `[]` (`verify-cert`):**
   ```text
   $ ./compiler/target/release/oven --format plain verify-cert /tmp/po-redteam/bb/empty_arr.cert.json
   Verdict  ✗ REJECTED (125 µs)
   Reason   [E_CERT_MALFORMED_JSON] MalformedJson { detail: "invalid length 0, expected struct ProofCertificateV1 with 13 elements at line 1 column 2" }
   ```
2. **Duplicate JSON keys (both raw and `\u0063` unicode-escaped in V3, plus nested `RatBound.terms` duplicate keys in V1):**
   ```text
   $ ./compiler/target/release/oven --format plain verify-cert /tmp/po-redteam/bb/unicode_dup_key.cert.json
   Verdict  ✗ REJECTED (296 µs)
   Reason   strict JSON prescan rejected payload: [E_CERT_DUPLICATE_JSON_KEY] DuplicateJsonKey { key: "claimed_kem_coeff" }
   ```
   ```text
   $ ./compiler/target/release/oven --format plain verify-cert /tmp/po-redteam/gb/v1_dup_key_terms.cert.json --source examples/12_ind_cpa_game_elgamal.oven --both
   Verdict  ✗ REJECTED (83 µs)
   Reason   [E_CERT_DUPLICATE_JSON_KEY] DuplicateJsonKey { key: "Adv(DDH(G))" }
   ```
3. **UTF-8 BOM prefix (`0xEF 0xBB 0xBF`) on certificate JSON:**
   ```text
   $ ./compiler/target/release/oven --format plain verify-cert /tmp/po-redteam/bb/bom.cert.json
   Verdict  ✗ REJECTED (103 µs)
   Reason   [E_CERT_MALFORMED_JSON] MalformedJson { detail: "unexpected byte 0xef at offset 0 while expecting JSON value" }
   ```
4. **Forged V1 `statistical` hop evidence (with resealed `proof_pure_digest`):**
   ```text
   $ ./compiler/target/release/oven --format plain verify-cert /tmp/po-redteam/bb/forged_v1_stat_fixed_digest.cert.json
   Verdict  ✗ REJECTED (121 µs, 1 cert(s))
     cert[0] rejected: [E_CERT_STATISTICAL_INVALID] InvalidStatisticalEvidence { hop_index: 0, detail: "unsupported V1 `statistical` evidence: method/detail/distance_max are self-reported text/numbers with no checked game object (fail closed)" }
   ```
5. **Fractional reduction loss (`< 1 * Adv`) in L3 game-hopping proof:**
   ```text
   $ ./compiler/target/release/oven --format plain bake /tmp/po-redteam/bb/bound_frac_red.oven --level L3 --certify-both
   == ProofOven Bake — Burnt Forensics [🔥 BURNT [244ms]] ==
   [E_PROVER_REDUCE_INVALID_LOSS] (error · 🔥 BURNT) reduction to 'DDH(G)' cannot claim fractional loss below 1 * Adv(DDH(G)), got '1/1000000 * Adv(DDH(G))'
   ```
6. **Polarity-flipped root/min bound algebra (`sqrt(Adv(DDH(G)))` claiming to upper-bound `Adv(DDH(G))`):**
   ```text
   $ ./compiler/target/release/oven --format plain bake /tmp/po-redteam/bb/bound_sqrt_flip.oven --level L3 --certify-both
   == ProofOven Bake — Burnt Forensics [🔥 BURNT [241ms]] ==
   [E_LEAN_BOUND_MISMATCH] (error · 🔥 BURNT) in 't_sqrt_erased': root exponent mismatch on Adv(DDH(G)): hops require exponent 1/2 (>= claimed exponent 1/1)
   ```
7. **Two-time pad key reuse (`(m0 xor k, m1 xor k) === (u0, u1)`) and dependent DH masks:**
   ```text
   $ ./compiler/target/release/oven --format plain bake /tmp/po-redteam/bb/probe3_ttp.oven --level L3 --certify-both
   == ProofOven Bake — Burnt Forensics [🔥 BURNT [257ms]] ==
   ```
8. **Mismatched bit-width masking (`Bits(8)` key XORed with `Bits(128)` plaintext):**
   ```text
   $ ./compiler/target/release/oven --format plain bake /tmp/po-redteam/bb/probe4_width.oven --level L3 --certify-both
   == ProofOven Bake — Burnt Forensics [🔥 BURNT [302ms]] ==
   [E_PROVER_REWRITE_FAIL] (error · 🔥 BURNT) direct game lowering failed to equate 'G_ShortKey' and 'G_FullIdeal': e-graph saturated (10 nodes, 5 iters) without proving equivalence
   ```
9. **V3 Slice 2 EUF-CMA MAC with 16-bit tag claiming `q_V / 2^128` bound (as well as constant-message `tag` and accept-all `verify`):**
   ```text
   $ ./compiler/target/release/oven --format plain bake /tmp/po-redteam/bb/v3_s2_16bit_tag_128bound.oven --level L3 --certify-both
   == ProofOven Bake [◔ UNDERBAKED [426ms]] ==
   [E_PROVER_REDUCTION_ENDPOINT_MISMATCH] (error · ◔ UNDERBAKED) V3 semantic certification failed for theorem `tiny16_mac_euf_cma`: claimed guessing bound 16/340282366920938463463374607431768211456 is smaller than required q_v / 2^tag_bits = 16 / 2^16; counterexample: finite T=16 EUF-CMA counterexample (MultiVerifyGuessForger): 256/256 forgery wins (1.0000)
   ```
10. **V3 Slice 3 OTP simulation with short pad `Z(2)` masking `mod 257`:**
    ```text
    $ ./compiler/target/release/oven --format plain bake /tmp/po-redteam/bb/v3_s3_short_pad.oven --level L3 --certify-both
    == ProofOven Bake [◔ UNDERBAKED [302ms]] ==
    [E_PROVER_REDUCTION_ENDPOINT_MISMATCH] (error · ◔ UNDERBAKED) V3 semantic certification failed for theorem `short_pad_realizes_f_smt`: protocol `% 257` modulus does not match sampled distribution Z(2)
    ```
11. **V3 Slice 4 `HybridPKE.keygen()` leaking `sk` inside public key (`return ((pk, sk), sk)`):**
    ```text
    $ ./compiler/target/release/oven --format plain bake /tmp/po-redteam/bb/v3_s4_leaked_sk_scheme.oven --level L3 --certify-both
    == ProofOven Bake [◔ UNDERBAKED [248ms]] ==
    [E_PROVER_REDUCTION_ENDPOINT_MISMATCH] (error · ◔ UNDERBAKED) V3 semantic certification failed for theorem `hybrid_pke_ind_cpa`: HybridPKE keygen must return `(pk, sk)` from `K.keygen()`, found `((pk, sk), sk)`
    ```
12. **V3 Slice 1 weak 8-bit group (`PrimeOrderGroup(order_bits = 8)`) in both `oven bake` and `oven verify-cert --source`:**
    ```text
    $ ./compiler/target/release/oven --format plain verify-cert /tmp/po-redteam/gb/saffron8_v3.cert.json --source /tmp/po-redteam/bb/v3_s1_8bit_group.oven --both
    == ProofOven Verify-Cert (V3) — Source Binding Rejected [E_CERT_SOURCE_MISMATCH] ==
      mismatch: source `/tmp/po-redteam/bb/v3_s1_8bit_group.oven` failed prover check [E_COMPLEX_BELOW_TARGET]: theorem 'saffron8_ind_cpa' falls below target security: provable 4.0 b < target 128.0 b (bottleneck: DDH(G))
    ```

---

## 4. Limits

- **Skipped Known Waves W2–W8 Open Issues (per `gate-G-W1.md` §4):**
  - Did not target or re-report zero-theorem protocol `PROOFED` folding (`W2`), `Zp*`/pairing/lattice estimator models (`W3`), `zk_tx` / cvc5 / CaDiCaL LRAT cipher-CNF binding (`W4`), Tamarin / ProVerif symbolic backends (`W5`), frontend typing (`W6`), or runtime evaluator KATs (`W7`).
  - During Phase 1 black-box testing, we hit a false `🔥 BURNT` (`E_SCHEME_ROUNDTRIP_FAILED`) on a valid 8-bit MAC `stub F: (Bits(128), Bytes) -> Bits(8)` (`/tmp/po-redteam/bb/v3_s2_true_8bit.oven`); upon checking `specs/17-verified-reliability/oracles/o1_w5_w8.tsv` in Phase 2, we confirmed it matches known Wave W7 issue `w7_14_stub_byte_fp` (`AUD-EVAL-02`) and excluded it from our wins.
  - Also during Phase 1 black-box probing, a division-by-zero candidate `m * ((a - a) * (a - a)^-1) === 0` (`probe1_div0.oven`) returned `◌ PROOFED`, which we withdrew after inspecting its emitted certificate and confirming `(a - a)` reduced to `0` and `x * 0 -> 0` is algebraically valid (`0 === 0`), not `m === 0`.
- **Untested Surfaces:**
  - Did not stress-test multi-gigabyte JSON/LRAT memory exhaustion bombs (per `red_team_prompt.md` resource rules to avoid heavy RAM/disk exhaustion) or WASM browser bindings (`W8`).
  - Did not fuzz `Tier B` Lean quantum/density-matrix libraries (`ProofOvenQuantum`, `ProofOvenDensitySem`), as `ProofOven.Kernel` does not import them and no CLI command certifies quantum density-matrix proofs at Gate `G-W1`.

---

## 5. Phase Coverage

1. **Phase 1 — Pure Black-Box Pass (completed strictly before reading any `compiler/` or `lean/` source or manifests):**
   - Built `compiler/target/release/oven` (`v0.5.2`), inspected CLI `--help`, user documentation (`docs/guide/05-proofs-and-baking.md`), and public `.oven` examples (`examples/12, 14, 15, 16, 17, 18, 22`).
   - Probed L3 `by egg` / `by reduce` game equivalences (division by zero, dependent masks, two-time pad, bit-width mismatches, symmetric `G1 === G2` vs `G2 === G1` flips -> **`RT-5-1`**), bound-algebra edge cases (fractional reduction losses, `sqrt`, `min`), V3 Slices 1–4 assumption shadowing (**`RT-1-1`**), non-simulating reductions (**`RT-1-2`**), keygen/tag/pad weaknesses, JSON parser edge cases (empty arrays, BOM, duplicate keys, unicode-escaped duplicate keys), and V1/V3 certificate mutations with `--source --both` (**`RT-2-1`**).
2. **Phase 2 — Glass-Box Source Inspection & Targeted Exploits:**
   - Cross-checked all Phase 1 candidates against `specs/16-soundness-remediation/manifest.tsv`, `specs/17-verified-reliability/oracles/o1_w1_w4.tsv`, `o1_w5_w8.tsv`, and `gate-G-W1.md`.
   - Audited `proofoven-certcheck` (`cert.rs`, `hop.rs`, `cert_v2.rs`, `hop_v2.rs`, `game_ir.rs`, `crypto_expr.rs`, `core_v3_*.rs`), `lean/ProofOven/Kernel/{GameIr,CryptoExpr,CoreV3*}.lean`, `lean/ProofOven/Metatheory/{GameIrSoundness,RewriteSoundness,AxiomAudit}.lean`, `proofoven-lean-bridge` (`audit.rs`, `certcheck_v3_bridge.rs`, `certcheck_v3_slices234.rs`), `proofoven-prover` (`prover.rs`, `game_lower.rs`, `bound_algebra.rs`), and `proofoven-cli/src/bake.rs`.
   - Designed and executed reproducible CLI exploits for `GameIr` `DeadAssignElim` + `InlineCall` soundness (**`RT-2-2`**), `GameIr` Rust↔Lean `InlineCall` parity divergence (**`RT-2-3`**), `CryptoExpr` 153-rule secret erasure and frame collapse (**`RT-2-4`**), `oven audit-axioms` raw-string + `Lake.*` `@[csimp]` active kernel compromise & `Tests/` directory blindspot (**`RT-4-1`**), Slice 3 fixed-probe spoofing (**`RT-1-3`**), Slice 4 `IND_CCA2` notion erasure (**`RT-1-4`**), Slice 2 zero-advantage reduction certifying a false inequality (**`RT-1-5`**), and V3 `HybridKemDem` multi-theorem `--source` coverage bypass (**`RT-2-5`**).

---

## 6. Provenance

- **Attacked Checkout Commit:** `77eaf59` (Wave W1 code commit `af0e8a13ed746f3c7bd9be1ea58775f5102400db` / `af0e8a1`) on branch `spec17-verified-reliability`
- **Compiler Binary:** `compiler/target/release/oven` (`v0.5.2`)
- **Lean Toolchain:** `leanprover/lean4:v4.16.0`
- **Model:** Gemini Carbon
