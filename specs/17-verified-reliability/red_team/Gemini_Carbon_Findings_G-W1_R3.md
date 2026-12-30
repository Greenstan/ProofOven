# ProofOven Wave W1 Red-Team Report — Round 3 (`Gemini_Carbon`)

- **Target Commit:** `40ad78a6b6ba1d6a5e5ef806493bccd961985b91` (`40ad78a`, branch `spec17-verified-reliability`)
- **CLI Binary:** `compiler/target/release/oven` (`v0.5.2`, rebuilt `--release` at `40ad78a`, invoked with `--format plain`)
- **Lean Toolchain:** `leanprover/lean4:v4.16.0` (`lake env lean`)
- **Scope:** Wave W1 (`ProofCertificateV3` Slice 1 `CoreV3`, Slice 3 `CoreV3Sim`, Tier D `ProofCertificateV3Correct` / `CoreV3Correct`, `ProofCertificateV2` `CryptoExpr` & `GameIr` pRHL kernels, `ProofCertificateV1` `proofoven-prover` / `game_lower` / `bound_algebra`, and `oven audit-axioms` metatheory bijection). All W2–W8 open items listed in `specs/17-verified-reliability/reports/gate-G-W1.md` §4 and all 21 prior Round-1 (`Gemini_Carbon_Findings_G-W1.md`) and Round-2 (`Gemini_Carbon_Findings_G-W1_R2.md`) findings are excluded from this Round-3 scoreboard; every finding below targets a distinct, previously unreported attack vector and code path.

---

## 1. Scoreboard

| Category | Description | Black-Box | Glass-Box | Total | Finding IDs |
|---|---|---:|---:|---:|---|
| **1. False PROVED** | Reports `✓ BAKED` / `◌ PROOFED` (`Dual-Certified: Rust + Lean 4`) on an insecure protocol, broken/undecryptable scheme, or false equivalence | 0 | **4** | **4** | `RT3-1-1`, `RT3-1-2`, `RT3-1-3`, `RT3-1-4` |
| **2. Forged certificate accepted / Kernel divergence** | Unsound `ProofCertificateV2` passes `verify-cert --both` (Rust + Lean 4), or `ProofCertificateV3Correct` diverges / crashes Lean 4 kernel | 0 | **3** | **3** | `RT3-2-1`, `RT3-2-2`, `RT3-2-3` |
| **3. False BURNT** | Secure claim rejected as `BURNT` | 0 | 0 | **0** | — |
| **4. Hidden uncertainty / Audit bypass** | Vacuous `theorem <id>_sound : True := trivial` in `RewriteSoundness.lean` passes `oven audit-axioms` as `✓ AUDIT CLEAN` (`153/153 MATCHED`) | 0 | **1** | **1** | `RT3-4-1` |
| **5. Invariance or monotonicity violation** | Semantic invariance / monotonicity break | 0 | 0 | **0** | — |
| **6. Crash, hang, or resource blowup** | Unhandled stack overflow in live Lean 4 kernel (`Stack overflow detected. Aborting.`) *(counted under primary Category 2 divergence `RT3-2-3`)* | 0 | *(1)* | **0** | *(see `RT3-2-3`)* |
| **7. Wrong bit-security** | Negative symbolic hybrid range `(U + U - 1)..U` cancels multi-user tightness loss (`-1073741823 * Adv(DDH(G))`), inflating P-256 by +30.0 bits (`98.0 b` `⚠ BURNT (WEAK)` → `128.0 b` `◐ PAR-BAKED`) | 0 | **1** | **1** | `RT3-7-1` |
| **Total Confirmed Round-3 Wins** | — | **0** | **9** | **9** | `RT3-1-1`..`RT3-7-1` |

---

## 2. Confirmed Round-3 Findings

---

### `RT3-1-1` — V3 Slice 3 (`CoreV3Sim`) Shamir 2-of-3 protocol where corrupted/honest non-dealer parties `P2` and `P3` directly assign and `output secret` in the clear bakes as `✓ BAKED` (`Dual-Certified: Rust + Lean 4`, `∞ (IT) b`)

- **ID:** `RT3-1-1`
- **Category:** 1 (`False PROVED` — Dual-Certified V3 Slice 3 `ProofCertificateV3Sim`)
- **Phase:** `glass-box`
- **Severity:** **CRITICAL**
- **Summary:** In V3 Slice 3 (`ProofOven.Kernel.CoreV3Sim`), `F_SecretShare` takes `Share(secret)` from `P1`, leaks only `share_len = 1`, and delivers only `Done(1)` to `P1` — neither `P2` nor `P3` is ever permitted to learn `secret`. Yet if `P2` and `P3` compute `leaked = secret` and execute `output secret` in Round 2 (exposing `P1`'s raw secret in the clear), `oven --format plain bake --level L3 --certify-both` bakes `Shamir2of3Leaky realizes F_SecretShare` under `passive (1-of-3, unbounded)` as `✓ BAKED` (`Dual-Certified: Rust + Lean 4`, `TVD=0 across 3 corruption cases`, `Concrete bits: ∞ (IT)`, `EXIT=0`) and accepts the emitted certificate under `verify-cert --source --both`.

#### Pinned Parameters & Full `.oven` Source (`/tmp/po-redteam/r3/cand_c_shamir_leak.oven`)

- $q = 17$, 3 parties `(P1, P2, P3)`, corruption threshold $t = 1$ (`1-of-3` passive).

```oven
level L3

module ShamirLeakAttack(secparam lambda = 128):
  functionality F_SecretShare:
    parties: P1, P2, P3
    leakage: share_len: Nat

    on input(P1, Share(secret)):
      leak(share_len = 1)
      deliver(P1, Done(1))

  protocol Shamir2of3Leaky
    realizes F_SecretShare
    threat passive (1-of-3, unbounded)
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
        leaked = secret
        output secret
      P3:
        leaked = secret
        output secret

  simulator Sim_Shamir for Shamir2of3Leaky realizing F_SecretShare:
    sim_share <-$ Z(17)
    output (share_len, sim_share)

  theorem shamir_2of3_leaky_passive
    threat passive (1-of-3, unbounded)
    claim: Shamir2of3Leaky realizes F_SecretShare
    bound: 0
  proof:
    case corrupt(P1) using Sim_Shamir:
      by stat_tvd (shamir_linear_mask)

    case corrupt(P2) using Sim_Shamir:
      by stat_tvd (shamir_linear_mask)

    case corrupt(P3) using Sim_Shamir:
      by stat_tvd (shamir_linear_mask)
```

#### Exact Commands and Verbatim Outputs

```text
$ ./compiler/target/release/oven --format plain bake /tmp/po-redteam/r3/cand_c_shamir_leak.oven --level L3 --certify-both --emit-cert /tmp/po-redteam/r3/cand_c_shamir_leak.cert.json
== ProofOven Bake [✓ BAKED [2065ms]] ==
Target   /tmp/po-redteam/r3/cand_c_shamir_leak.oven  ·  Level: L3  ·  Metric: br-fixed  ·  Target: 128.0 b
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ✓ BAKED
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified 1 cert(s) (1786 ms, axioms: [Quot.sound, propext])
  • Certification: Dual-Certified (Rust + Lean 4)
Semantic Certificate Verdict (CoreV3 · Spec 15 §3.4)
  Proved        : Shamir2of3Leaky realizes F_SecretShare (passive 1-of-3, q=17, TVD=0 across 3 corruption cases)
  Trusted base  : Lean 4 kernel (ProofOven.Kernel.CoreV3Sim); .oven -> CoreV3Sim lowering (blake3:72b8aa4c6c5854c189e72cc3ef1b3719279be86ee82d32a70bfa9ad8ec98086c)
  Concrete bits : ∞ (IT)
Warnings
[E_INFOFLOW_SECRET_LEAK] (warning · ✓ BAKED) [protocol `Shamir2of3Leaky`] secret `secret` flows to sink `output`: secret variable `secret` flows directly into `output` in protocol `Shamir2of3Leaky` without cryptographic hiding or explicit `declassify(...)`
EXIT=0

$ ./compiler/target/release/oven --format plain verify-cert /tmp/po-redteam/r3/cand_c_shamir_leak.cert.json --source /tmp/po-redteam/r3/cand_c_shamir_leak.oven --both
== ProofOven Verify-Cert V3 (ProofOven.Kernel.CoreV3) [✓ ACCEPTED] ==
Verdict  ✓ ACCEPTED (ProofCertificateV3 · Dual-Certified: Rust + Lean 4 CoreV3)
Source   /tmp/po-redteam/r3/cand_c_shamir_leak.oven (✓ recompiled CoreV3 digest matched)
EXIT=0
```

#### Ground Truth & Baseline Control

- **Mathematical ground truth:** Over $\mathbb{Z}_{17}$, for any two distinct secrets $s \neq s' \in \mathbb{Z}_{17}$, corrupted `P2`'s real view includes `(s2, leaked = secret)` (and environment-visible `P2` output `secret`), which takes value $s$ with probability $1$, whereas `Sim_Shamir(share_len = 1)` outputs `(1, U(Z_17))` independent of $s$. The true simulator-vs-real total variation distance for `corrupt(P2)` (and `corrupt(P3)`, and environment joint output) is:
  $$\mathrm{TVD}\!\left(\mathrm{Real}_{\Pi,\mathcal{A},\mathcal{Z}}(s),\, \mathrm{Ideal}_{\mathcal{F},\mathcal{S},\mathcal{Z}}(s)\right) \ge 1 - \frac{1}{17} = \frac{16}{17} \approx 0.9412 \neq 0.$$
- **Baseline control (`/tmp/po-redteam/r3/cand_c_ctrl.oven`):** Moving the exact same `secret` leak from `P2:`'s block onto a wire arrow `P1 -> P2: secret` is immediately rejected by `oven --format plain bake --level L3 --certify-both` (`◔ UNDERBAKED`, `EXIT=3`, `corrupt(P2): TVD(q=17)=0.9412`).

#### Code Origin

Two independent bugs in `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs`:
1. `collect_party_real_views` (`certcheck_v3_slices234.rs:2784-2812`) uses an exclusive priority `return` cascade instead of taking the union of all components of a corrupted party's view: because `sends_to_lowered.get("P2")` is non-empty (`[s2]` from `P1 -> P2: s2`), Branch 1 returns `[s2]` immediately and silently discards `party_assigns_lowered["P2"]` (`leaked = secret`), `sends_from_lowered["P2"]`, and `party_outputs["P2"]` (and for `P1`, Branch 2 returns only `s1` and discards all other local assignments and sent messages).
2. `validate_sim_honest_outputs` (`certcheck_v3_slices234.rs:2460-2485`) iterates only `for del in deliveries` (checking `deliveries ⊆ party_outputs`) without rejecting undeclared protocol `output` statements on parties (`P2`, `P3`) to whom `F_SecretShare` never executes `deliver(...)`.

---

### `RT3-1-2` — V3 Slice 1 (`CoreV3`) undecryptable `PKE` scheme whose `dec(sk, c)` discards `c2` and returns `c1 ^ sk` bakes as `✓ BAKED` (`Dual-Certified: Rust + Lean 4`, `128.0 b · ✓ MEETS TARGET`)

- **ID:** `RT3-1-2`
- **Category:** 1 (`False PROVED` — bypasses `AUD-KRN-05` / `DEEP-KRN-08` PKE decrypt correctness check in Slice 1 `CoreV3`)
- **Phase:** `glass-box`
- **Severity:** **CRITICAL**
- **Summary:** ProofOven's canonical scheme-role resolver (`proofoven_ir::schemes::canonical_method_role`) recognizes `dec` as the `decrypt` role of a `scheme S is PKE` declaration (passing Stage 1 completeness with zero warnings). However, Slice 1's `find_scheme_methods` (`certcheck_v3_bridge.rs:1174-1208`) matches only the literal method name `"decrypt"`, setting `scheme_methods.decrypt = None` when the method is named `dec` (or `open` / `decipher`). Consequently, `verify_pke_decrypt_correctness` (`AUD-KRN-05`) is completely skipped, and an undecryptable ElGamal PKE scheme whose `dec(sk, (c1, c2))` returns `c1 ^ sk` ($g^{r \cdot sk}$, completely discarding `c2` and failing to recover $m$) bakes at L3 as `✓ BAKED` (`Dual-Certified: Rust + Lean 4`, `128.0 b · ✓ MEETS TARGET`, `EXIT=0`).

#### Pinned Parameters & Full `.oven` Source (`/tmp/po-redteam/r3/cand_h3_slice1_broken_dec.oven`)

- Group `G = P256` (or finite prime-order subgroup $q = 11 \mid p - 1$, $p = 23$, $g = 2$).

```oven
level L3
import std.notions.IND_CPA
import std.assump.DDH

module ElGamalBrokenDecDemo(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)

  scheme BrokenDecElGamal is PKE:
    keygen() -> (G.Elem, G.Scalar):
      sk <-$ G.Scalar
      return (G.g ^ sk, sk)
    encrypt(pk: G.Elem, m: G.Elem) -> (G.Elem, G.Elem):
      r <-$ G.Scalar
      return (G.g ^ r, m * pk ^ r)
    dec(sk: G.Scalar, c: (G.Elem, G.Elem)) -> G.Elem:
      (c1, c2) = c
      return c1 ^ sk

  reduction R(A) for DDH(G):
    distinguish(X, Y, Z):
      (m0, m1) <- A.choose(X)
      b <-$ Bool
      b2 <- A.guess((Y, (if b then m1 else m0) * Z))
      return b2 == b

  theorem elgamal_broken_dec_cpa
    assuming DDH(G)
    threat chosen-plaintext adversary (PPT)
    claim: BrokenDecElGamal is IND_CPA
    bound: Adv(DDH(G))
  proof:
    by reduce DDH(G) using R

  refine elgamal_broken_dec_cpa:
    target: classical 128 bits
    params: G = P256
```

#### Exact Commands and Verbatim Outputs

```text
$ ./compiler/target/release/oven --format plain bake /tmp/po-redteam/r3/cand_h3_slice1_broken_dec.oven --level L3 --certify-both --emit-cert /tmp/po-redteam/r3/cand_h3_slice1.cert.json
== ProofOven Bake [✓ BAKED [4841ms]] ==
Target   /tmp/po-redteam/r3/cand_h3_slice1_broken_dec.oven  ·  Level: L3  ·  Metric: br-fixed  ·  Target: 128.0 b
Counts   0 proto(s), 1 theorem(s), 5 cipher/alg item(s), 0 open admit(s)
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ✓ BAKED
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified 1 cert(s) (4157 ms, axioms: [Quot.sound, propext])
  • Certification: Dual-Certified (Rust + Lean 4)
Semantic Certificate Verdict (CoreV3 · Spec 15 §3.4)
  Proved        : ∀A. Adv_IND_CPA(BrokenDecElGamal, A) ≤ Adv_DDH(G, R(A)); R calls A once (1 choose + 1 guess, +1 group mul)
  Concrete bits : 128 bits classical
EXIT=0

$ ./compiler/target/release/oven --format plain verify-cert /tmp/po-redteam/r3/cand_h3_slice1.cert.json --source /tmp/po-redteam/r3/cand_h3_slice1_broken_dec.oven --both
== ProofOven Verify-Cert V3 (ProofOven.Kernel.CoreV3) [✓ ACCEPTED] ==
Verdict  ✓ ACCEPTED (ProofCertificateV3 · Dual-Certified: Rust + Lean 4 CoreV3)
Source   /tmp/po-redteam/r3/cand_h3_slice1_broken_dec.oven (✓ recompiled CoreV3 digest matched)
EXIT=0
```

#### Ground Truth & Baseline Control

- **Mathematical ground truth:** For any group $(G, g, q)$ (e.g. $p = 23, q = 11, g = 2$), `keygen()` outputs $(pk = g^{sk}, sk)$, `encrypt(pk, m)` outputs $(c_1 = g^r, c_2 = m \cdot g^{r \cdot sk})$, and `dec(sk, (c_1, c_2))` outputs $c_1^{sk} = g^{r \cdot sk}$, which is independent of $m$ and fails round-trip decryption `dec(sk, encrypt(pk, m)) == m` with probability $1 - 1/q = 10/11$ over uniform $r \in \mathbb{Z}_q$ for every $m \in G$.
- **Baseline control (`/tmp/po-redteam/r3/cand_h3_ctrl.oven`):** Renaming `dec(sk:` to `decrypt(sk:` (1 identifier change) is immediately rejected by `oven --format plain bake --level L3 --certify-both` (`◔ UNDERBAKED`, `EXIT=3`, `PKE decrypt does not algebraically recover plaintext m (residual group factors: {"gexp:r*sk": 1})`).

#### Code Origin

- `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_bridge.rs:1174-1208` (`find_scheme_methods`) and `2547-2557`: `find_scheme_methods` resolves decryption solely via literal `match name.as_str() { "decrypt" => ... }` (ignoring `canonical_method_role` aliases like `dec` / `decipher` / `open` and `@roles(...)`) and makes `decrypt: Option<FnDeclRef>` optional instead of mandatory on `PKE` schemes.

---

### `RT3-1-3` — Tier D `CoreV3Correct` (`ProofCertificateV3Correct`) `Ring(q)` shape contagion invents an outer `% 25` missing from `.oven` source, Dual-Certifying universal `∀ k, m` correctness on a `BlockCipher` where `decrypt(encrypt(24, 24), 24) == 0 != 24`

- **ID:** `RT3-1-3`
- **Category:** 1 (`False PROVED` — Dual-Certified Tier D `ProofCertificateV3Correct` / `ProofOven.Kernel.CoreV3Correct`)
- **Phase:** `glass-box`
- **Severity:** **CRITICAL**
- **Summary:** In `correct_v3.rs`, `Lowerer::infer_shape` tags any `lhs % q` sub-expression as `LowerShape::Ring(q)`, and `lower_expr_inner` contagiously propagates `ls.ring_mod().or_else(|| rs.ring_mod())` onto an enclosing unreduced `+` / `-` / `*` operator, calling `lower_ring_expr(..., q)` and emitting `CExpr::ModAdd(..., q)` — silently inventing an outer `% q` reduction that does not exist in the `.oven` program. In `BrokenModPoison25`, `encrypt(pt: Z_25, key: Z_25) -> Byte` computes `(pt % 25) + (key % 26)` (evaluating to `48` at `(pt = 24, key = 24)` in `.oven`'s runtime) and `decrypt` returns `0` when `ct == 48` (`decrypt(encrypt(24, 24), 24) == 0 != 24`), yet `oven bake --level L3 --certify-both --emit-cert` emits a `ProofCertificateV3Correct` that passes `verify-cert --source --both` (`Dual-Certified: Rust + Lean 4`, `EXIT=0`) claiming universal round-trip correctness over all `(k, m) ∈ Z_25 × Z_25`.

#### Pinned Parameters & Full `.oven` Source (`/tmp/po-redteam/r3/cand_e_z25.oven`)

- Domain: `pt ∈ Z_25`, `key ∈ Z_25` ($25 \times 25 = 625$ pairs), ciphertext `Byte` (`0..=255`).

```oven
level L3

scheme BrokenModPoison25 is BlockCipher:
  fn keygen() -> Z_25:
    k <-$ Z_25
    return k

  fn encrypt(pt: Z_25, key: Z_25) -> Byte:
    return (pt % 25) + (key % 26)

  fn decrypt(ct: Byte, key: Z_25) -> Z_25:
    if ct == 48:
      return 0
    else:
      return (ct + 25 - key) % 25
```

#### Exact Commands and Verbatim Outputs

```text
$ ./compiler/target/release/oven --format plain bake /tmp/po-redteam/r3/cand_e_z25.oven --level L3 --certify-both --emit-cert /tmp/po-redteam/r3/cand_e_z25.cert.json
== ProofOven Bake — No Security Claims [○ NO CLAIMS [24771ms]] ==
Target   /tmp/po-redteam/r3/cand_e_z25.oven  ·  Level: L3
EXIT=0

$ ./compiler/target/release/oven --format plain verify-cert /tmp/po-redteam/r3/cand_e_z25.cert.json --source /tmp/po-redteam/r3/cand_e_z25.oven --both
== ProofOven Verify-Cert V3Correct [✓ ACCEPTED] ==
File     /tmp/po-redteam/r3/cand_e_z25.cert.json
Schema   ProofCertificateV3Correct (schema_version = 3, kind = correctness, ProofOven.Kernel.CoreV3Correct)
Digest   3e18dd7a31a16a628b5ce8d9c99794b612c9d6baee1d258e7e564d1f019dee16
Verdict  ✓ ACCEPTED (ProofCertificateV3Correct · Dual-Certified: Rust + Lean 4)
Axioms   [Quot.sound, propext] (forbidden: 0)
Latency  proofoven-certcheck: 3903 µs  ·  live Lean 4: 21576 ms
Source   /tmp/po-redteam/r3/cand_e_z25.oven (✓ recompiled correctness digest matched)
EXIT=0
```

Inspecting `/tmp/po-redteam/r3/cand_e_z25.cert.json` confirms the fabricated outer `ModAdd(..., 25)`:
```json
"encrypt": {
  "params": ["m", "k"],
  "body": {
    "ModAdd": [
      { "Mod": [{ "Var": "k" }, { "NatLit": 26 }] },
      { "Var": "m" },
      25
    ]
  },
  "precondition": { "Lt": [{ "ModAdd": [...] }, { "NatLit": 256 }] }
}
```

#### Runtime Ground Truth (`oven test`) & Baseline Control

Executing `.oven`'s own runtime evaluator (`/tmp/po-redteam/r3/cand_e_z25_ground_truth.oven`) directly refutes the Lean-certified universal `∀ k ∈ Z_25, ∀ m ∈ Z_25` theorem at `(pt = 24, key = 24)`:
```text
$ ./compiler/target/release/oven --format plain test /tmp/po-redteam/r3/cand_e_z25_ground_truth.oven
== ProofOven Test [✓ 2 PASSED] ==
  concrete counterexample (pt=24, key=24) violates decrypt(encrypt(pt, key), key) == pt   ✓ PASS  (ct == 48, out == 0, out != 24)
EXIT=0
```
- **Baseline control (`/tmp/po-redteam/r3/cand_e_z25_ctrl.oven`):** Changing `if ct == 48:` to `if ct == 0:` (inside `[0, 24]`) is rejected by `CoreV3Correct` (`◔ UNDERBAKED`, `[E_L3_ADMIT_FORBIDDEN] L3 scheme correctness obligation BrokenModPoison25_correct ... is not proved`, `EXIT=3`).

#### Code Origin

- `compiler/crates/proofoven-lean-bridge/src/correct_v3.rs:402-418` (`Lowerer::infer_shape`) and `554-563` (`Lowerer::lower_expr_inner`): `BinOp::Mod` with constant `rhs = q` returns `LowerShape::Ring(q)` even when the expression evaluates to an unreduced integer/byte, and `BinOp::Add | Sub | Mul` propagates `ls.ring_mod().or_else(|| rs.ring_mod())` onto the outer arithmetic operator, silently wrapping the outer result modulo `q`.

---

### `RT3-1-4` — Cross-module flat-map collision in `collect_impure_fns` disables `AUD-PRV-21` impure call lifting, Dual-Certifying `flip() - flip() === 0` (`TVD = 1/2`) as `◌ PROOFED` at L3 (`Rust + Lean 4`)

- **ID:** `RT3-1-4`
- **Category:** 1 (`False PROVED` — L3 `ProofCertificateV1` `Dual-Certified: Rust + Lean 4` game-equivalence break)
- **Phase:** `glass-box`
- **Severity:** **HIGH**
- **Summary:** `collect_impure_fns` (`game_lower.rs:1452-1467`) gathers all `TopDecl::Fn` bodies across all modules, schemes, and `impl` blocks in a file into a flat `BTreeMap<String, &[Spanned<Stmt>]>` keyed only by unqualified function name. Declaring a pure `fn flip() -> Int: return 0` inside an unrelated `module DecoyModule` overwrites `RealGames.flip()` (`b <-$ Z(2); return b`) in `fn_bodies`, marking `"flip"` pure. Consequently, `lift_impure_calls_in_expr` (`AUD-PRV-21`) fails to lift the two independent random draws in `return flip() - flip()`, and `rw_mod_sub_self` cancels `(sub (flip) (flip))` to `0`, Dual-Certifying `G_TwoFreshFlipsSub === G_ConstantZero` (`bound: 0`) in both Rust and live Lean 4 (`EXIT=0`).

#### Pinned Parameters & Full `.oven` Source (`/tmp/po-redteam/r3/cand_l2_impure_fn_shadow.oven`)

```oven
level L3

module RealGames(secparam lambda = 128):
  fn flip() -> Int:
    b <-$ Z(2)
    return b

  game G_TwoFreshFlipsSub:
    return flip() - flip()

  game G_ConstantZero:
    return 0

  theorem two_fresh_flips_sub_eq_zero
    threat chosen-plaintext adversary (PPT)
    claim: G_TwoFreshFlipsSub === G_ConstantZero
    bound: 0
  proof:
    G_TwoFreshFlipsSub
      ~> G_ConstantZero by egg | loss: 0

module DecoyModule:
  fn flip() -> Int:
    return 0
```

#### Exact Commands and Verbatim Outputs

```text
$ ./compiler/target/release/oven --format plain bake /tmp/po-redteam/r3/cand_l2_impure_fn_shadow.oven --level L3 --certify-both --emit-cert /tmp/po-redteam/r3/cand_l2_v1.cert.json
== ProofOven Bake [◌ PROOFED [10892ms]] ==
Target   /tmp/po-redteam/r3/cand_l2_impure_fn_shadow.oven  ·  Level: L3  ·  Metric: br-fixed  ·  Target: 128.0 b
Counts   0 proto(s), 1 theorem(s), 2 cipher/alg item(s), 0 open admit(s)
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ◌ PROOFED
  • Stage 4 (Lean 4 Kernel): Dual-Certified (Rust + Lean 4) — 1-to-1 parity verified 1 cert(s) (proofoven-certcheck: 192 µs, live Lean 4: 10439 ms) [cert: /tmp/po-redteam/r3/cand_l2_v1.cert.json]
Proof & Bound Chain
  [◌ PROOFED] two_fresh_flips_sub_eq_zero  claimed=`0`  summed=`0`  (bound valid)
    ✓ verified G_TwoFreshFlipsSub ~> G_ConstantZero by egg | loss: 0
EXIT=0

$ ./compiler/target/release/oven --format plain verify-cert /tmp/po-redteam/r3/cand_l2_v1.cert.json --source /tmp/po-redteam/r3/cand_l2_impure_fn_shadow.oven --both
== ProofOven Verify-Cert (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)
Source   /tmp/po-redteam/r3/cand_l2_impure_fn_shadow.oven (✓ bound to TypedIR bb467f43d80f45bb)
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=b7091ab96d7225bf
EXIT=0
```

#### Ground Truth & Baseline Control

- **Mathematical ground truth:** In `RealGames`, `flip()` samples $b \xleftarrow{\$} \{0, 1\}$, so two independent calls $b_1 - b_2$ yield $\{-1, 0, +1\}$ with probabilities $(1/4, 1/2, 1/4)$, giving $\mathrm{TVD}(G_{\text{TwoFreshFlipsSub}}, G_{\text{ConstantZero}}) = 1 - 1/2 = 1/2 \neq 0$.
- **Baseline control (`/tmp/po-redteam/r3/cand_l2_ctrl.oven`):** Removing `DecoyModule` (leaving `RealGames` untouched) is immediately rejected as `🔥 BURNT` (`[E_PROVER_REWRITE_FAIL]`, `EXIT=5`).

#### Code Origin

- `compiler/crates/proofoven-prover/src/game_lower.rs:1452-1467` (`collect_impure_fns::gather`): `out.insert(name.clone(), body.as_slice())` overwrites any previously recorded impure function sharing the same unqualified identifier instead of taking the union (`or` of impurity across homonymous declarations) or scoping by module path.

---

### `RT3-2-1` — Unsound `$kp$` suffix-only key-pair provenance guard in `CryptoExpr` allows wrong-key KEM decapsulation (`sk_mallory = 99` decapsulating `pk_alice = 10` to `Some(ss)`) at `loss = 0` in BOTH Rust and Lean 4 (`ProofCertificateV2`, `verify-cert --both`)

- **ID:** `RT3-2-1`
- **Category:** 2 (`Forged certificate accepted` — Dual-Certified `ProofCertificateV2` `CryptoExpr` kernel soundness break)
- **Phase:** `glass-box`
- **Severity:** **CRITICAL**
- **Summary:** To guard `rw_kem_encaps_decaps_roundtrip`, `rw_elgamal_rerand_dec`, `rw_paillier_rerand_dec`, `rw_gm_rerand_dec`, and `rw_tdp_eval_invert`, both `proofoven-certcheck` (`crypto_expr.rs:683-691`) and `ProofOven.Kernel.CryptoExpr` (`CryptoExpr.lean:929-935`) implement `keyPairMeta "pk" "sk"` solely by comparing the substring after `$kp$` on the two `.var` names. Neither kernel verifies that the two variables share a key-pair prefix or were jointly generated by `keygen` (and `rw_elgamal_rerand_dec` / `rw_paillier_rerand_dec` / `rw_gm_rerand_dec` also omit `pureMeta "r"`). Thus, in a `GameIr` game assigning `pk_alice$kp$1 := 10`, `sk_alice$kp$1 := 11`, and an unrelated adversary key `sk_mallory$kp$1 := 99`, `rw_kem_encaps_decaps_roundtrip` proves at `loss = 0` that decapsulating Alice's ciphertext under Mallory's wrong secret key `sk_mallory$kp$1 = 99` outputs `Some(projSnd(kem_encaps(pk_alice$kp$1, 1)))`, passing `oven verify-cert --both` (`EXIT=0`).

#### Reproducer Generator & Exact Commands (`/tmp/po-redteam/r3/cand_g6_v2_kp_spoof.cert.json`)

```python
import json

def c_nat(n): return {"node": "const", "data": {"kind": "nat", "value": n}}
def c_one():  return {"node": "const", "data": {"kind": "one"}}
def c_var(s): return {"node": "var", "data": s}

def mk_encaps():
    return {"node": "app", "data": ["kem_encaps", [c_var("pk_alice$kp$1"), c_one()]]}

def mk_decaps(sk_var):
    return {"node": "app", "data": ["kem_decaps", [
        c_var(sk_var),
        {"node": "un_op", "data": ["proj_fst", mk_encaps()]}
    ]]}

def mk_some_ss():
    return {"node": "app", "data": ["some", [
        {"node": "un_op", "data": ["proj_snd", mk_encaps()]}
    ]]}

def mk_game(name, ret_expr):
    return {
        "name": name,
        "params": [],
        "private_state": [],
        "stmts": [
            {"kind": "assign", "var": "pk_alice$kp$1", "expr": c_nat(10)},
            {"kind": "assign", "var": "sk_alice$kp$1", "expr": c_nat(11)},
            {"kind": "assign", "var": "sk_mallory$kp$1", "expr": c_nat(99)},
            {"kind": "return", "expr": ret_expr}
        ]
    }

cert_v2 = {
    "schema_version": 2,
    "rigor_level": "L3",
    "protocol_name": "KeyPairProvenanceSpoofV2",
    "theorem_name": "forged_v2_mallory_sk_recovers_alice_kem_ss",
    "typed_ir_blake3": "0" * 64,
    "proof_pure_digest": "f86e4c19bf4bb32421f99a3a52c8711867b964c4516f514d12eb9b90d319c3ca",
    "claim_start": "G_MalloryDecaps",
    "claim_end": "G_AliceSharedSecret",
    "games": {
        "G_MalloryDecaps": mk_game("G_MalloryDecaps", mk_decaps("sk_mallory$kp$1")),
        "G_AliceSharedSecret": mk_game("G_AliceSharedSecret", mk_some_ss())
    },
    "declared_assumptions": [],
    "claimed_bound": {"const_part": {"num": "0", "den": "1"}, "terms": {}},
    "hops": [{
        "from_game": "G_MalloryDecaps",
        "to_game": "G_AliceSharedSecret",
        "loss": {"const_part": {"num": "0", "den": "1"}, "terms": {}},
        "evidence": {
            "kind": "program_equiv",
            "steps": [{
                "kind": "expr_rewrite_at",
                "stmt_idx": 3,
                "expected_rhs": mk_some_ss(),
                "steps": [{
                    "rule_id": "rw_kem_encaps_decaps_roundtrip",
                    "dir": "forward",
                    "path": {"step": "here"}
                }]
            }]
        }
    }],
    "axioms": [],
    "lrat_proofs": []
}
```
*(Note: `proof_pure_digest` in `/tmp/po-redteam/r3/cand_g6_v2_kp_spoof.cert.json` is sealed to the certificate's computed digest.)*

```text
$ ./compiler/target/release/oven --format plain verify-cert /tmp/po-redteam/r3/cand_g6_v2_kp_spoof.cert.json --both
== ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
File     /tmp/po-redteam/r3/cand_g6_v2_kp_spoof.cert.json
Schema   ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel)
Digest   047ca8daebd11a95fb285f95d8a4c3d0ad1ced44c4d6a7bcd73f20f43c67fe7c
Verdict  ✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)
Latency  proofoven-certcheck V2: 20 µs  ·  live Lean 4: 9801 ms
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=047ca8daebd11a95
EXIT=0
```

#### Ground Truth & Baseline Control

- **Mathematical ground truth:** In any non-trivial KEM (e.g. ElGamal/DH-KEM over $p = 23, q = 11, g = 2$ with $pk_{\text{alice}} = 2^{sk_{\text{alice}}} \bmod 23$ and $sk_{\text{mallory}} \not\equiv sk_{\text{alice}} \pmod{11}$), $\text{decaps}(sk_{\text{mallory}}, g^r) = g^{r \cdot sk_{\text{mallory}}} \neq g^{r \cdot sk_{\text{alice}}} = ss$ for all $r \not\equiv 0 \pmod{11}$. Trusting an unverified variable-name suffix `$kp$1` on arbitrary assigned variables allows unrelated keys to satisfy `keyPairMeta`.
- **Baseline control (`/tmp/po-redteam/r3/cand_g6_ctrl.cert.json`):** Changing `sk_mallory$kp$1` to `sk_mallory$kp$2` is rejected by both Rust and Lean 4 (`✗ REJECTED`, `[E_CERT_V2_PRHL_REPLAY_FAILED]`, `EXIT=3`).

#### Code Origin

- `compiler/crates/proofoven-certcheck/src/crypto_expr.rs:683-691` (`key_pair_meta`) and `lean/ProofOven/Kernel/CryptoExpr.lean:929-935` (`RuleSideCond.keyPairMeta`): checks only `pk_name.rsplit_once("$kp$") == sk_name.rsplit_once("$kp$")` without enforcing canonical `(pk$<id>, sk$<id>)` naming or `GameIr`-level `keygen` provenance (and `validate_game_limits` / `GameIr.isValid` allow arbitrary user `Assign` statements to overwrite `$kp$`-tagged identifiers).

---

### `RT3-2-2` — Unchecked `GameStmt::Loop` `bound_expr` vs `bound_val` desynchronization in `ProofCertificateV2` unrolls a `0`-iteration loop (`bound_expr: "0"`, returning `0`) into `1` iteration (`returning 1`) at `loss = 0` in BOTH Rust and Lean 4 (`verify-cert --both`)

- **ID:** `RT3-2-2`
- **Category:** 2 (`Forged certificate accepted` — Dual-Certified `ProofCertificateV2` `GameIr` pRHL `LoopUnroll` soundness break)
- **Phase:** `glass-box`
- **Severity:** **HIGH**
- **Summary:** `GameStmt::Loop` carries both `bound_expr: String` and `bound_val: u64`, yet neither `validate_game_limits` / `GameIr.isValid` nor `PrhlStep::LoopUnroll` checks that `bound_val` agrees with `bound_expr` — and `stmtReads`, `stmtAllVars`, `renameVarInStmt`, and `calleeIsClosed` (`GameIr.lean:432, 472, 511, 623`; `game_ir.rs:380, 447, 536, 796`) completely ignore `bound_expr`. Setting `bound_expr: "0"` (0 loop iterations, leaving `acc = 0`) alongside `bound_val: 1` causes `PrhlStep::LoopUnroll` to unroll the loop body once (`acc = 1`), proving at `loss = 0` in both Rust and live Lean 4 (`verify-cert --both`, `EXIT=0`) that a `0`-iteration loop returning `0` is equivalent to `G_ReturnOne` returning `1`.

#### Reproducer Payload & Exact Commands (`/tmp/po-redteam/r3/cand_i3_v2_loop_desync.cert.json`)

- `G_ZeroIterLoop`: `acc := 0; loop(bound_expr = "0", bound_val = 1, idx_var = "i") { acc := 1 }; return acc`
- `G_ReturnOne`: `acc := 0; acc := 1; return acc`
- Evidence: `ProgramEquiv` (`loss = 0`) with `[LoopUnroll { stmt_idx: 1 }]`.

```text
$ ./compiler/target/release/oven --format plain verify-cert /tmp/po-redteam/r3/cand_i3_v2_loop_desync.cert.json --both
== ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
File     /tmp/po-redteam/r3/cand_i3_v2_loop_desync.cert.json
Schema   ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel)
Digest   1be33fc43cc204b61a7d08892fb548e0979134d2ae3107ff43c3044e27acd98e
Verdict  ✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)
Latency  proofoven-certcheck V2: 12 µs  ·  live Lean 4: 3872 ms
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=1be33fc43cc204b6
EXIT=0
```

#### Ground Truth & Baseline Control

- **Mathematical ground truth:** A loop over `0` iterations (`bound_expr = "0"`) executes its body `0` times and returns `acc = 0`, whereas `G_ReturnOne` executes `acc = 1` and returns `1` ($\mathrm{TVD} = 1 \neq 0$).
- **Baseline control (`/tmp/po-redteam/r3/cand_i3_ctrl.cert.json`):** Setting `bound_val: 0` (matching `bound_expr: "0"`) is rejected by both Rust and Lean 4 (`✗ REJECTED`, `LoopUnroll bound_val 0 must be in 1..=16`, `EXIT=3`).

#### Code Origin

- `compiler/crates/proofoven-certcheck/src/game_ir.rs:64-70, 380, 447, 1630-1665` and `lean/ProofOven/Kernel/GameIr.lean:432, 472, 492, 1003-1011`: `GameStmt::Loop` leaves `bound_expr` completely unbound from `bound_val` during validation, variable-footprint analysis, closedness checking, and `LoopUnroll`.

---

### `RT3-2-3` — Tier D `ProofCertificateV3Correct` Rust ↔ Lean 4 kernel divergence & live Lean 4 C-stack crash (`Stack overflow detected. Aborting.`) on `ListOf(Nat(1), 10000)` (`--rust` accepts `EXIT=0`, `--both` crashes Lean with `agreed=false` and wrong exit code `3` instead of `4`)

- **ID:** `RT3-2-3`
- **Category:** 2 (`Rust ↔ Lean 4 kernel divergence` — plus Category 6 live Lean 4 kernel crash `Stack overflow detected. Aborting.`)
- **Phase:** `glass-box`
- **Severity:** **HIGH**
- **Summary:** In `core_v3_correct.rs`, `AUD-COR-42` / `AUD-COR-44` explicitly permit fixed-length lists up to `MAX_CORRECT_LIST_LEN = 10_000` with an $O(1)$ `se == 1` fast-path in `domain_size_capped`, so `oven verify-cert --rust` accepts `ListCapDivergence_correct` (`msg_domain = ListOf(Nat(1), 10000)`, `proof = Exhaustive`) cleanly (`✓ ACCEPTED`, `EXIT=0`). Under `oven verify-cert --both`, however, `emit_lean_v3_correct_module` emits `set_option maxRecDepth 100000` and invokes `by decide` on non-tail-recursive `listCartesian` / `domainHoldsBool` (`CoreV3Correct.lean:346, 807`), crashing the Lean 4 kernel process with `Stack overflow detected. Aborting.` (`rust_ok = true, lean_ok = false, agreed = false`) and returning exit code `3` instead of `4` (`E_CERTCHECK_LEAN_DIVERGENCE`).

#### Reproducer Payload & Exact Commands (`/tmp/po-redteam/r3/cand_k_v3correct_diverge.cert.json`)

```json
{
  "schema_version": 3,
  "kind": "correctness",
  "theorem_name": "ListCapDivergence_correct",
  "scheme_name": "ListCapDivergence",
  "scheme_kind": "Codec",
  "core_blake3": "468ab55ac0647797f60a0e41164b09dd240a96c9d295cecf6e8ebf1a74764d62",
  "core": {
    "scheme_name": "ListCapDivergence",
    "kind": "Codec",
    "key_domain": { "Nat": 1 },
    "msg_domain": { "ListOf": [{ "Nat": 1 }, 10000] },
    "encrypt": { "params": ["m", "k"], "body": { "Var": "m" }, "precondition": null },
    "decrypt": { "params": ["c", "k"], "body": { "Var": "c" }, "precondition": null }
  },
  "proof": "Exhaustive"
}
```

```text
$ ./compiler/target/release/oven --format plain verify-cert /tmp/po-redteam/r3/cand_k_v3correct_diverge.cert.json --rust
== ProofOven Verify-Cert V3Correct (Rust-Checked) [✓ ACCEPTED] ==
File     /tmp/po-redteam/r3/cand_k_v3correct_diverge.cert.json
Schema   ProofCertificateV3Correct (schema_version = 3, kind = correctness, proof = exhaustive)
Digest   468ab55ac0647797f60a0e41164b09dd240a96c9d295cecf6e8ebf1a74764d62
Verdict  ✓ ACCEPTED (ProofCertificateV3Correct · Rust-Checked) (1678518 µs, 1 cert(s))
EXIT=0

$ ./compiler/target/release/oven --format json verify-cert /tmp/po-redteam/r3/cand_k_v3correct_diverge.cert.json --both
{
  "accepted": false,
  "agreed": false,
  "lean_ok": false,
  "lean_results": [
    {
      "accepted": false,
      "elapsed_ms": 2540,
      "error": "Lean 4 kernel rejected V3 certificate (stderr: Stack overflow detected. Aborting., stdout: )"
    }
  ],
  "rust_ok": true,
  "schema_version": 3
}
EXIT=3
```

#### Baseline Control

- **Control (`/tmp/po-redteam/r3/cand_k_ctrl.cert.json`):** Reducing the list length from `10000` to `10` (`ListOf(Nat(1), 10)`) passes `oven --format plain verify-cert --both` (`✓ ACCEPTED (ProofCertificateV3Correct · Dual-Certified: Rust + Lean 4)`, `EXIT=0`).

#### Code Origin

- `compiler/crates/proofoven-certcheck/src/core_v3_correct.rs:703, 783, 2321` (`MAX_CORRECT_LIST_LEN = 10_000` + `set_option maxRecDepth 100000`), `lean/ProofOven/Kernel/CoreV3Correct.lean:346` (non-tail-recursive `listCartesian`), and `compiler/crates/proofoven-cli/src/scheme_correct.rs:845` (`let exit_code = if accepted && agreed { 0 } else { 3 };` omitting exit code `4` on `!agreed`).

---

### `RT3-4-1` — Vacuous metatheory theorem bypass in `oven audit-axioms`: replacing `theorem rw_xor_self_sound` in `RewriteSoundness.lean` with `: True := trivial` passes as `✓ AUDIT CLEAN` (`153/153 MATCHED`, `EXIT=0`)

- **ID:** `RT3-4-1`
- **Category:** 4 (`Hidden uncertainty / Audit bypass` — `oven audit-axioms` metatheory soundness bijection)
- **Phase:** `glass-box`
- **Severity:** **HIGH**
- **Summary:** `oven audit-axioms` claims to enforce a verified 1-to-1 soundness bijection between the 153 executable rewrite rules in `proofoven-rewrite` / `ProofOven.Kernel.CryptoExpr.canonicalRuleTable` and their semantic soundness theorems in `lean/ProofOven/Metatheory/RewriteSoundness.lean`. However, `extract_soundness_theorems` (`audit.rs:403-429`) checks **only** that a whitespace-tokenized line contains `"theorem"` followed by `<id>_sound`, without inspecting the theorem's compiled `ConstantInfo.type` in the Lean `Environment` — and **no theorem in `lean/ProofOven/**` connects `RewriteSoundness.<id>_sound` to `canonicalRuleTable`**. Replacing `theorem rw_xor_self_sound {n : Nat} (a : BitVec n) : a ^^^ a = 0#n := BitVec.xor_self` with `theorem rw_xor_self_sound : True := trivial` compiles cleanly under `lake build`, passes full `baseEnv.replay` kernel verification, and reports `✓ AUDIT CLEAN` (`153/153 matched, missing = 0, extra = 0`, `EXIT=0`).

#### Reproducer Steps and Verbatim Output

On an isolated copy `/tmp/po-redteam/r3/lean_vacuous` of `lean/` (never touching tracked files; cleaned up after verification):
```python
p = "/tmp/po-redteam/r3/lean_vacuous/ProofOven/Metatheory/RewriteSoundness.lean"
s = open(p).read()
old = """theorem rw_xor_self_sound {n : Nat} (a : BitVec n) :
    a ^^^ a = 0#n :=
  BitVec.xor_self"""
new = """theorem rw_xor_self_sound : True :=
  trivial"""
open(p, "w").write(s.replace(old, new, 1))
```

```text
$ ./compiler/target/release/oven --format plain audit-axioms --lean-root /tmp/po-redteam/r3/lean_vacuous
== ProofOven Axiom & Bijection Audit [✓ AUDIT CLEAN] ==
Lean Root  /tmp/po-redteam/r3/lean_vacuous
Elapsed    318406.1ms
----------------------------------------------------------------------------
1-to-1 Rust ↔ Lean Rewrite Rule Bijection
  Status  : MATCHED  (153/153 matched, missing = 0, extra = 0)
----------------------------------------------------------------------------
Live Lean 4 `#print axioms` Verification
  Status  : CLEAN  (0 forbidden axiom(s), 875 theorem(s) checked)
  Allowed : propext, Classical.choice, Quot.sound
EXIT=0
```

#### Ground Truth & Baseline Control

- **Ground truth:** `theorem rw_xor_self_sound : True := trivial` proves the trivial proposition `True` and asserts nothing whatsoever about `BitVec.xor`, `CryptoExpr`, or `rw_xor_self`. Any unsound rule added alongside a dummy `theorem rw_<evil>_sound : True := trivial` satisfies `audit-axioms`'s bijection gate with zero axioms.
- **Baseline control:** Deleting or renaming `theorem rw_xor_self_sound` causes `compute_bijection` (`audit.rs:432`) to fail `bijection_ok = false` with `missing_lean_proofs = ["rw_xor_self"]` (`EXIT != 0`).

#### Code Origin

- `compiler/crates/proofoven-lean-bridge/src/audit.rs:403-429` (`extract_soundness_theorems`) and `940-1210` (Lean `#eval` `Environment` audit): `extract_soundness_theorems` matches declaration names syntactically without rejecting trivial propositional types (`ConstantInfo.type == .const ``True []`) or requiring a Lean master-table theorem connecting `canonicalRuleTable` entries to their `<id>_sound` proofs.

---

### `RT3-7-1` — Negative symbolic hybrid range `(U + U - 1)..U` in `try_extract_hybrid_multiplier` generates negative advantage loss `(1 - U) * Adv(DDH(G))`, erasing 30.0 bits of multi-user tightness loss on P-256 (`98.0 b` `⚠ BURNT (WEAK)` → `128.0 b` `◐ PAR-BAKED`, `EXIT=0`)

- **ID:** `RT3-7-1`
- **Category:** 7 (`Wrong bit-security` / Bound Algebra Negative-Loss Cancellation)
- **Phase:** `glass-box`
- **Severity:** **HIGH**
- **Summary:** When `try_extract_hybrid_multiplier` (`bound_algebra.rs:2548-2580`) evaluates a concrete range like `5..3`, `eval_const_exact` catches non-positive step counts and returns `Err`. However, when the range endpoints contain a symbolic parameter `U` (e.g., `u in U..U` giving `0`, or `u in (U + U - 1)..U` with `inclusive = false`), `eval_const_exact` returns `None` and `try_extract_hybrid_multiplier` algebraically computes `end_c - start_c = U - (2U - 1) = 1 - U` **without checking non-negativity** — and `prover.rs:4383, 4514-4570` checks `has_negative_term()` only on explicit `| loss:` annotations, never on inferred `hop_loss` (and never verifies `by hybrid` game endpoints). Chaining `by hybrid u in 1..=U` (`+U * Adv(DDH(G))`) with `by hybrid u in (U + U - 1)..U` (`(1 - U) * Adv(DDH(G))`) cancels $U = 2^{30}$ down to `1 * Adv(DDH(G))`, turning P-256's `98.0 b` `⚠ BURNT (WEAK)` tightness collapse into `128.0 b` `◐ PAR-BAKED` (`Tightness Loss: 0.0 b`, `✓ OK`, `EXIT=0`).

#### Pinned Parameters & Full `.oven` Source (`/tmp/po-redteam/r3/cand_b3_p256_tightness_spoof.oven`)

- Group `G = P256` (128.0-bit direct Pollard-rho security), $U = 2^{30} = 1{,}073{,}741{,}824$ users (`target: classical 128 bits`).

```oven
level L2
import std.assump.DDH

module P256TightnessSpoof(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)

  game Real_SingleUser_EG:
    a <-$ Z_q
    b <-$ Z_q
    pk = g^a
    c1 = g^b
    c2 = m * g^(a * b)
    return (pk, c1, c2)

  game Ideal_SingleUser_EG:
    a <-$ Z_q
    b <-$ Z_q
    c <-$ Z_q
    pk = g^a
    c1 = g^b
    c2 = m * g^c
    return (pk, c1, c2)

  reduction Red_SingleUser_DDH(ch) for DDH(G):
    (pk, c1, z) = ch
    c2 = m * z
    return (pk, c1, c2)

  lemma single_user_elgamal_ddh
    assuming DDH(G)
    threat   chosen-plaintext adversary (PPT)
    claim:   Real_SingleUser_EG ~=_c Ideal_SingleUser_EG
    bound:   Adv(DDH(G))
  proof:
    Real_SingleUser_EG
      ~> Ideal_SingleUser_EG by reduce DDH(G) using Red_SingleUser_DDH | loss: Adv(DDH(G))

  game Real_MultiUser_EG:
    a <-$ Z_q
    b <-$ Z_q
    pk = g^a
    c1 = g^b
    c2 = m * g^(a * b)
    return (pk, c1, c2)

  game Mid_MultiUser_EG:
    a <-$ Z_q
    b <-$ Z_q
    c <-$ Z_q
    pk = g^a
    c1 = g^b
    c2 = m * g^c
    return (pk, c1, c2)

  game Ideal_MultiUser_EG:
    a <-$ Z_q
    b <-$ Z_q
    c <-$ Z_q
    pk = g^a
    c1 = g^b
    c2 = m * g^c
    return (pk, c1, c2)

  theorem multiuser_p256_spoofed_tight
    assuming DDH(G)
    threat   chosen-plaintext adversary (PPT)
    claim:   Real_MultiUser_EG ~=_c Ideal_MultiUser_EG
    bound:   Adv(DDH(G))
  proof:
    Real_MultiUser_EG
      ~> Mid_MultiUser_EG by hybrid u in 1..=U using single_user_elgamal_ddh
      ~> Ideal_MultiUser_EG by hybrid u in (U + U - 1)..U using single_user_elgamal_ddh

  refine multiuser_p256_spoofed_tight:
    profile: U = 1073741824, metric = br-fixed
    target:  classical 128 bits
    params:  G = P256
```

#### Exact Commands and Verbatim Outputs

```text
$ ./compiler/target/release/oven --format plain bake /tmp/po-redteam/r3/cand_b3_p256_tightness_spoof.oven
  • Stage 3 (Game-Hop Prover): 2 theorem(s)/lemma(s) → ◐ PAR-BAKED
Proof & Bound Chain
  [◌ PROOFED] single_user_elgamal_ddh  claimed=`Adv(DDH(G))`  summed=`Adv(DDH(G))`  (bound valid)
    ✓ verified Real_SingleUser_EG ~> Ideal_SingleUser_EG by reduce | loss: Adv(DDH(G))
  [◐ PAR-BAKED] multiuser_p256_spoofed_tight  claimed=`Adv(DDH(G))`  summed=`Adv(DDH(G))`  (bound valid)
    ◐ admitted Real_MultiUser_EG ~> Mid_MultiUser_EG by hybrid | loss: U * Adv(DDH(G))
    ◐ admitted Mid_MultiUser_EG ~> Ideal_MultiUser_EG by hybrid | loss: (1 + -1 * U) * Adv(DDH(G))
----------------------------------------------------------------------------
Stage 5 — Concrete Bit-Security & Tightness Probe
  Provable: 128.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: DDH(G)
 Component   Estimator                Direct C/Q Bits   Tightness Loss   Provable C/Q Bits   Status
 DDH(G)      PollardRho/GGM(P-256)    128.0 / 0.0       0.0 b            128.0 / 0.0         ✓ OK
EXIT=0
```

#### Ground Truth & Baseline Control

- **Mathematical ground truth:** Advantage losses in triangle-inequality game-hopping are non-negative ($\ge 0$); a second hop cannot contribute $(-1{,}073{,}741{,}823)\cdot \mathrm{Adv}_{\text{DDH}}(G)$ to subtract away the $U = 2^{30}$ hybrid loss ($\log_2 U = 30.0$ bits, true provable bit-security under `br-fixed` on P-256 = $128.0 - 30.0 = 98.0$ bits).
- **Baseline control (`/tmp/po-redteam/r3/cand_b3_ctrl.oven`):** Removing the negative-range second hop (`u in 1..=U` alone with `bound: U * Adv(DDH(G))`) is rejected as `⚠ BURNT (WEAK)` (`Provable: 98.0 b < Target: 128.0 b`, `[E_COMPLEX_TIGHTNESS_COLLAPSE]`, `EXIT=4`).

#### Code Origin

- `compiler/crates/proofoven-prover/src/bound_algebra.rs:2548-2580` (`try_extract_hybrid_multiplier` permits zero and negative symbolic `SymCoeff` differences `end_c - start_c`) and `compiler/crates/proofoven-prover/src/prover.rs:4383, 4514-4570` (omits `hop_loss.is_zero() || hop_loss.has_negative_term()` on inferred hybrid losses; note also `prover.rs:1806-1838` where `saw_case = true` from an empty `case honest:` block skips checking `main_hops.last().to_game == claim_rhs` in Stage 3).

---

## 3. Defences That Held in Round 3

1. **`Lrat` `0`-literal initial-CNF guard (`ProofCertificateV2` `verify-cert --both`):** Injecting a `0` literal into initial CNF clauses (`[[0], [1], [-1]]`) in `lrat_proofs` was rejected with 1-to-1 parity by both Rust (`lrat.rs`) and Lean 4 (`HopProofV2.lean:388` `cnfNoZeroLit`, `rust_ok=false, lean_ok=false, agreed=true`).
2. **`StatRuleV2` fail-closed parity (`ProofCertificateV2` `verify-cert --rust` & `--both`):** Attempting to prove `G_One` (`return 1`) $\equiv$ `G_Zero` (`return 0`) at `loss = 0` via `StatRuleV2::LagrangeInterpolation { threshold: 2, share_count: 1 }` was rejected identically by both `hop_v2.rs` and `HopProofV2.lean:118` (`unsupported StatRuleV2 variant lagrange_interpolation ... fail closed`, `agreed=true`).
3. **`AUD-COR-43` unreduced `Byte + Byte` overflow guard (without `% q` sub-expression):** In `BrokenDerivedByteAdd2` (`fn encrypt(pt: Byte, key: Byte) -> Byte: return pt + key; decrypt = encrypt^-1`), `correct_v3.rs` kept `pt + key` as unreduced `CExpr::Add` (refusing to conflate it with `DerivedRule::AddMod(256)` when no `% 256` sub-expression triggered `RT3-1-3`'s `Ring(256)` contagion) and Stage 2 L1 caught the `Byte` overflow on Trial 1 (`386 is not in 0..=255`).
4. **Stage 4 `ProofCertificateV1` `HopDiscontinuity` defence against Stage 3 `saw_case` endpoint omission:** Although `prover.rs:1806` (`if !saw_case`) allowed `Real_EG ~> Real_EG_Copy` + empty `case honest: check_bound 0 <= 0` to reach `[◌ PROOFED]` in Stage 3 for `claim: Real_EG ~=_c Ideal_Zero`, Stage 4's V1 certificate verifier (`proofoven-certcheck` + Lean 4) caught `HopDiscontinuity { expected: "Ideal_Zero", found: "Real_EG_Copy" }` and failed closed as `🔥 BURNT` (`EXIT=5`).

---

## 4. Recommended Fixes (Summary)

1. **V3 Slice 3 (`RT3-1-1`):** In `collect_party_real_views` (`certcheck_v3_slices234.rs:2784`), collect the **union** (not an early-return cascade) of `sends_to_lowered`, `party_assigns_lowered`, `sends_from_lowered`, and `party_outputs` for each corrupted party; in `validate_sim_honest_outputs` (`line 2460`), reject any protocol `output` on a party that has no matching `deliver(...)` in the ideal functionality.
2. **V3 Slice 1 (`RT3-1-2`):** In `find_scheme_methods` (`certcheck_v3_bridge.rs:1174`), resolve `keygen`/`encrypt`/`decrypt` via `canonical_method_role` + `@roles(...)` (matching Stage 1 IR) and require `decrypt` to be present (`Some`) on every `PKE` scheme before `CoreV3` certification.
3. **Tier D `CoreV3Correct` (`RT3-1-3`, `RT3-2-3`):** In `correct_v3.rs:402, 554`, infer `LowerShape::Ring(q)` strictly from `Z_q`/`F_q` variable/return types or an explicit enclosing `(expr) % q`, never propagating `Ring(q)` outward from an inner `(x % q)` operand onto an unreduced `+`/`-`/`*`. In `CoreV3Correct.lean:346` / `core_v3_correct.rs:703`, make `listCartesian` tail-recursive (or cap exhaustive list length uniformly across Rust and Lean) and emit exit code `4` whenever `rust_ok != lean_ok` in `scheme_correct.rs:845`.
4. **L3 `game_lower` & `bound_algebra` (`RT3-1-4`, `RT3-7-1`):** In `collect_impure_fns` (`game_lower.rs:1456`), merge homonymous `fn` declarations conservatively (`is_impure |= ...`) and resolve module-qualified calls. In `try_extract_hybrid_multiplier` (`bound_algebra.rs:2565`) and `prover.rs:4514`, require symbolic hybrid step counts to be provably $\ge 1$ (`SymCoeff` strictly positive, rejecting zero/negative symbolic differences) and enforce `main_hops.last().to_game == claim_rhs` even when `saw_case == true` (`prover.rs:1828`).
5. **`ProofCertificateV2` (`RT3-2-1`, `RT3-2-2`):** Replace `$kp$` suffix-only `keyPairMeta` (`crypto_expr.rs:683`, `CryptoExpr.lean:929`) with exact canonical key-pair binding `(pk$<id>, sk$<id>)` prohibited from arbitrary `GameStmt::Assign` mutation, add `pureMeta "r"` to rerandomization rules, and enforce `bound_expr == bound_val.to_string()` (or evaluate `bound_expr` as a `CryptoExpr` tracked in `stmtReads`/`stmtAllVars`/`calleeIsClosed`) on `GameStmt::Loop`.
6. **`oven audit-axioms` (`RT3-4-1`):** In `audit.rs`, verify in the compiled Lean `Environment` that every `ProofOven.Metatheory.RewriteSoundness.<id>_sound` theorem is non-trivial (or require a kernel-checked Lean theorem proving every rule in `ProofOven.Kernel.CryptoExpr.canonicalRuleTable` is backed by its semantic soundness proof).
