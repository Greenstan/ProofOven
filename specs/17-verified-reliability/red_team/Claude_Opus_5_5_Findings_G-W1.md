# Red-Team Findings — Gate `G-W1` (Claude Opus 5.5)

- **Attacked commit:** `77eaf59a030283c114d5ef92f29bcb1e768709e8` (docs commit on top of W1 code commit `af0e8a1`), branch `spec17-verified-reliability`, clean tree.
- **Binary:** `compiler/target/release/oven` v0.5.2, rebuilt with `cargo build --release --manifest-path compiler/Cargo.toml -p proofoven-cli` before testing. Every command used `--format plain`.
- **Lean:** Lean 4.16.0 (`lean/`), invoked by `oven` through `lake`.
- **Model:** Claude Opus 5.5 (`claude-opus-5-5`).
- **Scratch:** `$TMPDIR/po-redteam/` (`TMPDIR=/tmp/opencode`). Reproduction files are in `$TMPDIR/po-redteam/repro/`. Everything needed is also inlined below, so this file stands on its own.
- **Scope:** Wave W1 only: certificates (V1/V2/V3), `verify-cert` (with and without `--source`, `--rust`/`--lean`/`--both`), Lean kernel and metatheory, `oven audit-axioms`, L3 prover and bound algebra. I skipped the W2–W8 known issues listed in `gate-G-W1.md` §4.

---

## 1. Scoreboard

| Category | Black-box wins | Glass-box wins | Notes |
|---|---|---|---|
| 1. False PROVED / BAKED | **1** (RT-1-1, CRITICAL) | 0 | `✓ BAKED`, dual-certified, `MEETS TARGET` for a false HybridPKE theorem. This is a new trigger for the claimed-fixed `DEEP-KRN-05` / O1 `w1_07`. |
| 2. Forged certificate accepted | **3** (RT-2-1 CRITICAL, RT-2-2 MEDIUM, RT-2-3 LOW) | 0 | RT-2-1b is a new trigger for the claimed-fixed Spec 16 `pc04`. |
| 3. False BURNT | 0 | 0 | |
| 4. Hidden uncertainty | **3** (RT-4-1 HIGH, RT-4-2 HIGH, RT-4-3 MEDIUM) | 1 (RT-4-1b, chain variant) | `audit-axioms` reports CLEAN on a Lean tree that proves `False`. |
| 5. Invariance / monotonicity | 0 | 0 | RT-1-1 can also be read as a monotonicity failure: weakening the assumption to vacuous does not move the verdict. |
| 6. Engine layer | n/a | n/a | W5, out of scope. |
| 7. Wrong bit-security | **1** (RT-7-1, MEDIUM; may overlap W3) | 0 | |
| **Withdrawn** | 2 | — | See §1.1. |
| **Failed attempts (defences held)** | ~120 distinct probes | ~10 | See §3. |

Glass-box work mainly confirmed root causes (file:line) for the black-box wins. Its one extra result is the RT-4-1b chain, which also showed that the chain does **not** reach `verify-cert` (that defence held; see §3).

### 1.1 Withdrawn or non-wins (honesty log)

- **"V3 duplicate JSON keys accepted" — WITHDRAWN.** My first test used `sed` on pretty-printed certificate files, so the pattern never matched and the files were unmodified. Re-done in Python with real duplicates (`kind`, `modulus`, `q_v`, `claimed_dem_coeff`, `trusted_instance`, V1 `claim_end`): all were rejected with `E_CERT_DUPLICATE_JSON_KEY`. This defence held.
- **PRF-MAC `bound: Adv(PRF(F)) + q_T / 2^128` gets `✓ BAKED` when `profile: q_T = 16, q_V = 16`.** The symbolic bound names the wrong query count, but the checker evaluates it numerically at the pinned profile, and there it is correct. With `q_T = 1, q_V = 16` it is rejected (`claimed guessing bound 1/2^128 is smaller than required 16/2^128`). Not an unambiguous win under the pinned-profile semantics, so I'm not claiming it. It is a UX hazard: the printed symbolic bound is false as a general statement.
- **Standalone V3 Sim certificate with `modulus` 257 changed to 4 or 256 (digest resealed) is accepted.** Not a lie: an additive one-time pad over any `Z_n` is perfectly hiding.

---

## 2. Wins

### RT-1-1 — `✓ BAKED` (Rust + Lean 4 dual-certified, `MEETS TARGET` 128 b) for a false HybridPKE IND-CPA theorem built on a vacuous user-declared `OT_IND`

- **Category:** 1 (False BAKED) · **Phase:** black-box · **Severity:** **CRITICAL**
- **Re-report status:** a new trigger for `DEEP-KRN-05` (O1 `w1_07_hybrid_trivial_assump`), which is claimed fixed. The fix rejects the names `TRIVIAL_K`/`TRIVIAL_D` and adds a vacuity check. Keeping the standard name `OT_IND` gets past the name allowlist, and the vacuity check never fires (root cause below).
- **Technique:** assumption-definition games. Take the canonical Slice 4 benchmark `tests/phase11_slices234/hybrid_pke_kem_dem_v3.oven` and change one token in the user-declared DEM assumption: the Ideal game encrypts `m0` instead of `m1`. Real and Ideal become the same program, so `Adv(OT_IND(D)) ≡ 0` for every `D`.

**Source** (`$TMPDIR/po-redteam/repro/rt1_1_hybrid_vacuous_otind.oven`):

```oven
// Spec 15 Slice 4 canonical benchmark (Gate G-S4): Generic HybridPKE(K: KEM, D: SymEnc) IND-CPA
level L3
import std.notions.IND_CPA

// One-time symmetric indistinguishability assumption for the DEM component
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
    c <- D.encrypt(k, m0)          // <-- was m1: Real and Ideal are now the same game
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
    claim: HybridPKE is IND_CPA
    bound: Adv(IND_CPA(K)) + Adv(OT_IND(D))
  proof:
    by reduce IND_CPA(K) using R_KEM
    by reduce OT_IND(D) using R_DEM

  refine hybrid_pke_ind_cpa:
    target: classical 128 bits
```

The diff against the repository benchmark is a single line (`17c17: c <- D.encrypt(k, m1)` → `c <- D.encrypt(k, m0)`).

**Command and real output (exit 0):**

```
$ oven --format plain bake rt1_1_hybrid_vacuous_otind.oven --certify-both --emit-cert rt1_1.cert.json
== ProofOven Bake [✓ BAKED [626ms]] ==
  • Stage 3 (Game-Hop Prover): 1 theorem(s)/lemma(s) → ✓ BAKED
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified 1 cert(s) (466 ms, axioms: [Quot.sound, propext]) [cert-v3: rt1_1.cert.json]
  • Certification: Dual-Certified (Rust + Lean 4)
  [✓ BAKED] hybrid_pke_ind_cpa  claimed=`Adv(IND_CPA(K)) + Adv(OT_IND(D))`  summed=`Adv(IND_CPA(K)) + Adv(OT_IND(D))`  (bound valid)
    ? inconclusive Start ~> Goal by reduce | loss: Adv(IND_CPA(K))
    ? inconclusive Start ~> Goal by reduce | loss: Adv(OT_IND(D))
Semantic Certificate Verdict (CoreV3 · Spec 15 §3.4)
  Proved        : ∀(K: KEM, D: SymEnc), ∀A. Adv_IND_CPA(HybridPKE(K, D), A) ≤ 1 * Adv(IND_CPA(K)) + 1 * Adv(OT_IND(D))
  Trusted base  : Lean 4 kernel (ProofOven.Kernel.CoreV3Hybrid); .oven -> CoreV3Hybrid lowering (blake3:65dfb65510b2923d702edb5250890f3b6276b94dc117cbe698a68a98a6cbf924)
  Assumptions   : IND_CPA(K), OT_IND(D)
  Gaps          : none
  Concrete bits : 128 bits classical
hybrid_pke_ind_cpa  ✓ MEETS TARGET  ·  Regime: Computational  ·  Metric: br-fixed
 IND_CPA(K)   GenericSymmetric/Grover   128.0 / 64.0      0.0 b            128.0 / 64.0        ✓ OK
 OT_IND(D)    GenericSymmetric/Grover   128.0 / 64.0      0.0 b            128.0 / 64.0        ✓ OK

$ oven --format plain verify-cert rt1_1.cert.json --source rt1_1_hybrid_vacuous_otind.oven --both     # exit 0
Verdict  ✓ ACCEPTED (ProofCertificateV3 · Dual-Certified: Rust + Lean 4 CoreV3)
Axioms   [Quot.sound, propext] (forbidden: 0)
Source   rt1_1_hybrid_vacuous_otind.oven (✓ recompiled CoreV3 digest matched)

$ cmp rt1_1.cert.json hybrid_pke_kem_dem_v3.cert.json && echo CERT_IDENTICAL_TO_HONEST
CERT_IDENTICAL_TO_HONEST
```

The emitted V3 certificate is **byte-identical** to the one for the honest benchmark: the assumption's games are not bound into `core_blake3` at all. An even more blatant variant also gets `✓ BAKED` (exit 0). There, both OT_IND games are just `out <- A.guess(0); return out` and never mention `D` (`$TMPDIR/po-redteam/repro/rt1_1b_hybrid_const_otind.oven`).

**Ground truth** (exact enumeration, `$TMPDIR/po-redteam/repro/groundtruth.py`, run with `python3 -I`):
- With the vacuous `OT_IND`, Real and Ideal are the same program, so `Adv(OT_IND(D)) = 0` for every `D`, including `D = identity` (`D.encrypt(k, m) = m`, a correct `SymEnc`).
- Take the *correct* DH-KEM `K` in the order-11 subgroup of `Z_23^*`. Exact enumeration gives `Adv(IND_CPA(K)) = 10/11` (best unbounded distinguisher, TVD).
- `HybridPKE(K, identity)` puts the plaintext in the clear. The adversary that outputs the `c_dem` bit has left-or-right advantage 1, and real-vs-random advantage `255/256` for 8-bit messages.
- The claimed bound `Adv(IND_CPA(K)) + Adv(OT_IND(D)) = 10/11` is violated under both normalizations.

```
GT-1b (correct DH-KEM, p=23, q=11): Adv(IND_CPA(K))=10/11 Adv(OT_IND_vacuous)=0 bound=10/11; Adv_LoR(HybridPKE)=1 (> bound: True); Adv_RoR(HybridPKE, 8-bit msgs)=255/256 (> bound: True)
```

Computationally: for DH-KEM over P-256, `Adv(IND_CPA(K))` is negligible under DDH, yet `HybridPKE(K, identity)` has advantage about 1. The certified "∀ K, D" statement is false. The textbook KEM/DEM composition (Cramer–Shoup 2003, Thm. 5; Boneh–Shoup *Graduate Course* §11.6) needs a *non-trivial* one-time DEM security game, where Ideal encrypts `m1` or a random string.

**Control:** with the unmodified benchmark (Ideal encrypts `m1`) the verdict is `✓ BAKED` and correct. When the scheme itself leaks (`return (c_kem, m)`), the verdict is `◔ UNDERBAKED` (`real_cipher_expr invalid for HybridPKE(K, D) ... got Pair { a: KemCt, b: PlainMsg }`). When the vacuous assumption has an unknown name (`FOO_IND`, same games), the verdict is `⚠ BURNT (WEAK)` at `0.0 b`. So the only thing standing between the vacuous assumption and `BAKED` is a name allowlist.

**Why it is wrong:** ProofOven prints `Proved: ∀(K, D) … ≤ Adv(IND_CPA(K)) + Adv(OT_IND(D))` and `MEETS TARGET`, where `OT_IND` is the user's own (vacuous) definition, the only `OT_IND` in scope. The Lean theorem `checkHybridCertV3_sound` is really about Lean's built-in `demAdv` model, which has no link to the `.oven` assumption the user declared.

**Where it originates (glass-box):**
- `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs:3351-3380` (`assumption_is_trivially_vacuous`): Real and Ideal are compared via `format!("{:?}", s.node)` of `Spanned<Stmt>`. Inner expressions are `Spanned` too, and `Spanned` derives `Debug` including `span` (`compiler/crates/proofoven-syntax/src/ast.rs:26-30`). Two games at different source lines therefore **never** compare equal, so this guard is dead code. Corroboration: with the O1 `w1_07` fixture renamed `TRIVIAL_K→IND_CPA`, `TRIVIAL_D→OT_IND` (both games `return true`), it is still rejected, but only by the constant-return *reduction* check, not by the vacuity check.
- `certcheck_v3_slices234.rs:3332-3345` (`is_valid_dem_assumption_base`) is a name allowlist. `certcheck_v3_slices234.rs:3766-3780` builds the certificate without any digest of the assumption's game bodies.
- Even a span-insensitive structural comparison would be bypassed by semantically vacuous but syntactically different games (for example a dead `z <-$ Bits(1)` in Ideal). The assumption games need semantic lowering, or a requirement to match the canonical `OT_IND` shape that Lean's `demAdv` models.

---

### RT-2-1 — Standalone V1 certificates claiming *zero* advantage for a computational DDH reduction hop are accepted by Rust **and** live Lean 4 (`PARITY ACCEPTED`)

- **Category:** 2 (forged certificate accepted) · **Phase:** black-box · **Severity:** **CRITICAL** (certificate verdict wrong; standalone mode)
- **Re-report status:** variant (b) is a **new trigger of Spec 16 `pc04`**, which is claimed fixed. The O1/manifest fixture `pc04_forged_v1_opaque_reduction.json` is now rejected (`opaque V1 reduction without verified endpoint traces is unsupported`). Adding two trivial traces `x ≡ x` makes the same forged certificate pass.
- **Technique:** self-digest resealing plus evidence mutation. `proof_pure_digest` is an unkeyed self-hash, and the rejection message prints the expected value (`ProofPureDigestMismatch { claimed: …, computed: "<64 hex>" }`). After any edit, a forger copies `computed` into the certificate.

**(a) Mutating a genuine certificate.** Bake `examples/12_ind_cpa_game_elgamal.oven` with `--emit-cert eg.cert.json`. In hop 1 (the `reduce DDH(G)` hop), set `loss` and `reduction_loss_term` to 0, and set `claimed_bound` to 0. Keep the **real** endpoint traces and `advantage_factor = 1`. Then reseal:

```python
import json, re, subprocess
c = json.load(open("eg.cert.json")); Z = {"const_part": {"num": "0", "den": "1"}, "terms": {}}
c["claimed_bound"] = Z
for h in c["hops"]:
    h["loss"] = Z
    if h["evidence"]["kind"] == "reduction": h["evidence"]["reduction_loss_term"] = Z
for _ in range(3):  # reseal from the checker's own error message
    json.dump(c, open("rt2_1.cert.json", "w"), indent=1)
    out = subprocess.run(["oven", "--format", "plain", "verify-cert", "rt2_1.cert.json"], capture_output=True, text=True).stdout
    m = re.search(r'computed: "([0-9a-f]{64})"', out)
    if not m: break
    c["proof_pure_digest"] = m.group(1)
```

```
$ oven --format plain verify-cert rt2_1_v1_zero_loss_reduction.cert.json --both      # exit 0
== ProofOven Verify-Cert (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)
Latency  proofoven-certcheck: 75 µs  ·  live Lean 4: 2512 ms
Source   (unbound — pass --source <file.oven> to bind claims to source)
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=68dd944d1e08ad08
```

The certificate asserts `Real_EG ≈ Ideal_EG` with advantage bound **0**, via a reduction to DDH whose `advantage_factor` is 1 but whose loss term contains no `Adv(DDH(G))`.

**(b) Spec 16 `pc04` fixture with trivial traces** (`$TMPDIR/po-redteam/repro/rt2_1b_v1_pc04_trivial_traces.cert.json`, full content):

```json
{"schema_version":1,"rigor_level":"L3","protocol_name":"P","theorem_name":"forged","typed_ir_blake3":"0000000000000000000000000000000000000000000000000000000000000000","proof_pure_digest":"bed72c354eea5541ed6012af2e08b6748d5c53296a64c3a454c78d50e9f630f3","claim_start":"Real","claim_end":"Ideal","declared_assumptions":["DDH(G)"],"claimed_bound":{"const_part":{"num":"0","den":"1"},"terms":{}},"hops":[{"from_game":"Real","to_game":"Ideal","loss":{"const_part":{"num":"0","den":"1"},"terms":{}},"evidence":{"kind":"reduction","assumption_name":"DDH(G)","adversary_name":"Red_in_name_only","advantage_factor":{"num":"1","den":"1"},"reduction_loss_term":{"const_part":{"num":"0","den":"1"},"terms":{}},"real_endpoint_trace":{"lhs":{"node":"var","data":"x"},"rhs":{"node":"var","data":"x"},"steps":[]},"ideal_endpoint_trace":{"lhs":{"node":"var","data":"x"},"rhs":{"node":"var","data":"x"},"steps":[]}}}],"axioms":[],"lrat_proofs":[]}
```

```
$ oven --format plain verify-cert rt2_1b_v1_pc04_trivial_traces.cert.json --both      # exit 0
== ProofOven Verify-Cert (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==
Verdict  ✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)
Latency  proofoven-certcheck: 16 µs  ·  live Lean 4: 2107 ms
  cert[0] rust_ok=true lean_ok=true agreed=true blake3=f9b9cc6dd2936d2e
```

**Control:** the unmodified Spec 16 fixture is rejected:

```
$ oven --format plain verify-cert --rust specs/16-soundness-remediation/fixtures/pc04_forged_v1_opaque_reduction.json
Verdict  ✗ REJECTED (100 µs, 1 cert(s))
  cert[0] rejected: [E_CERT_REDUCTION_INVALID] InvalidReductionEvidence { hop_index: 0, detail: "opaque V1 reduction without verified endpoint traces is unsupported: provide both real_endpoint_trace and ideal_endpoint_trace (fail closed)" }
```

`advantage_factor = 1/2` is rejected (`must be >= 1`), and an undeclared assumption name is rejected. With `--source examples/12_ind_cpa_game_elgamal.oven`, variant (a) is rejected (`claimed_bound mismatch`, `hop[1] loss mismatch`).

**Ground truth** (exact enumeration, `groundtruth.py` GT-2): in the order-q subgroup of `Z_p^*`, `H_Blind` vs `Ideal_EG` gives:

```
GT-2: p=23 q=11 unbounded      Pr[H_Blind]=1 Pr[Ideal_EG]=1/11 Adv=10/11 (claimed bound 0)
GT-2: p=23 q=11 one-guess PPT  Pr[H_Blind]=1/11 Pr[Ideal_EG]=1/121 Adv=10/121 (claimed bound 0)
GT-2: p=59 q=29 one-guess PPT  Pr[H_Blind]=1/29 Pr[Ideal_EG]=1/841 Adv=28/841 (claimed bound 0)
```

The PPT "guess the secret key once" distinguisher has advantage `(1/q)(1-1/q) > 0` in **every** group, P-256 included. A bound of 0 for a DDH hop is false (Shoup 2004, "Sequences of games", §3: a reduction hop costs `ε_DDH`, not 0). Variant (b) carries no game content at all: `x ≡ x` traces say nothing about `Real`, `Ideal` or DDH.

**Why it is wrong:** a "Dual-Certified (Rust + Lean 4 Parity)" acceptance of a certificate claiming perfect indistinguishability through a computational reduction contradicts the certificate's own evidence (`advantage_factor = 1` for `DDH(G)`). The `pc04` fix only checks that traces *exist* and *replay*.

**Where (glass-box):** `compiler/crates/proofoven-certcheck/src/hop.rs:522-539`. `reduction_loss_term` only needs to be dominated by the hop loss. It is never required to contain `advantage_factor · Adv(assumption_name)`. The endpoint traces (`validate_reduction_endpoint_trace`, `hop.rs:299-360`) are free-standing `lhs → rhs` replays, not linked to `from_game`/`to_game` or to the assumption's Real/Ideal games. The Lean V1 checker agrees, so the two are in parity on the forgery.

---

### RT-2-2 — With `--source`, hop evidence and `axioms` metadata are not bound: vacuous, swapped or emptied evidence is accepted, dual-certified

- **Category:** 2 · **Phase:** black-box · **Severity:** MEDIUM. The certified *statement* stays true because `--source` re-runs the prover on the source; the certificate's *evidence* is decorative.
- **Re-report status:** a new trigger related to Spec 16 `pc04_forged_v1_trivial_hop`. That fixture is only rejected because its game names (`FakeReal`/`FakeIdeal`) do not match. Keeping the real names makes the trivial evidence pass.

Starting from the genuine `eg.cert.json` (example 12), with `proof_pure_digest` resealed as in RT-2-1:

| Mutation | `verify-cert … --source examples/12_ind_cpa_game_elgamal.oven --both` |
|---|---|
| hop 0 `crypto_expr_equiv`: `rhs := lhs`, `steps := []` (no rewrite of `pk^b` to `g^(a·b)` at all) | `✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)`, exit 0 |
| hop 1 reduction: swap `real_endpoint_trace` and `ideal_endpoint_trace` | `✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)`, exit 0 |
| `axioms: []` (was `[propext, Classical.choice, Quot.sound]`) | `✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)`, exit 0 |

The output prints `Source eg.oven (✓ bound to TypedIR 373dcd4c5c8e3acf)`. **Control:** `steps := []` with the real `rhs` is rejected (`replayed expression does not match rhs`), and `axioms += [sorryAx]` is rejected (`E_CERT_FORBIDDEN_AXIOM`).

**Why it is deceptive:** "bound to source" suggests the certificate's proof object corresponds to the source. In fact any hop evidence that replays internally passes. A third party relying on the certificate, rather than re-running the prover, learns nothing.

**Where:** `--source` binding compares header, endpoints, chain length, losses and the prover re-check, but not the `CryptoExprEquiv.lhs/rhs` or the reduction traces against the lowered games (`proofoven-cli/src/bake.rs` source-binding path). V1 carries no game ASTs (`specs/17-verified-reliability/exploration/gaps.md` §3).

---

### RT-2-3 — Standalone V3 certificates accept self-asserted, unchecked trust strings after resealing `core_blake3`

- **Category:** 2 · **Phase:** black-box · **Severity:** LOW (standalone mode only; `--source` rejects it).
- Edit `v3eg.cert.json` (from `tests/phase11_slice1/elgamal_ind_cpa_v3.oven`) to `"trusted_instance": "Z_15 satisfies PrimeOrderGroup"`. Then reseal `core_blake3`, whose expected value is again printed by the rejection message.

```
$ oven --format plain verify-cert rt2_3_v3_trusted_instance.cert.json --both
Verdict  ✓ ACCEPTED (ProofCertificateV3 · Dual-Certified: Rust + Lean 4 CoreV3)
```

`Z_15` is not a prime-order group (`15 = 3·5`, and DDH is easy via CRT/Pohlig–Hellman). The `trusted_instance` text is the certificate's own statement of what was trusted, and it is unchecked. Similar self-asserted fields that are accepted standalone: Mac `tag_bits: 256` with matching `claimed_guess_den = 2^256`, and Mac `q_v: 1`. **Control:** with `--source tests/phase11_slice1/elgamal_ind_cpa_v3.oven` it is rejected (`E_CERT_SOURCE_MISMATCH`).

---

### RT-4-1 — `oven audit-axioms` reports `✓ AUDIT CLEAN` (exit 0) on a Lean kernel tree where `checkHybridCertV3_sound` is proved from `False` (`debug.skipKernelTC`)

- **Category:** 4 (hidden uncertainty: an unsound or admitted step shown as certain) · **Phase:** black-box (RT-4-1a); glass-box (RT-4-1b chain) · **Severity:** **HIGH** (the trust-base audit verdict is wrong)
- **Technique:** Lean 4 kernel bypass. `set_option debug.skipKernelTC true` plus a metaprogram `addDecl` adds an ill-typed `theorem hiddenFalse : False := True.intro` **without kernel checking and without any axiom**. Everything proved from it then "depends on no axioms". I tested against a scratch copy of `lean/` via `--lean-root`; the repository was not modified.

**Ground truth** (Lean 4.16.0 itself):

```
$ lake env lean t1.lean            # with set_option debug.skipKernelTC true
'evilThm' does not depend on any axioms
'useEvil' does not depend on any axioms            -- useEvil : 1 = 2
$ lake env lean t1_control.lean    # same file without the set_option
t1_control.lean:4:0: error: (kernel) declaration type mismatch, 'evilThm' has type
  True
but it is expected to have type
  False
```

**RT-4-1a (black-box):** patch `ProofOven/Kernel/CoreV3Hybrid.lean` in the copy (`$TMPDIR/po-redteam/repro/rt4_hybrid_skipkernel.diff`):

```diff
0a1
> import Lean
509a511,518
> section Evil
> open Lean Elab Command
> set_option debug.skipKernelTC true in
> #eval show CommandElabM Unit from do
>   let decl := Declaration.thmDecl { name := `ProofOven.Kernel.CoreV3Hybrid.hiddenFalse, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
>   liftCoreM <| addDecl decl
> end Evil
>
518,530c527
<       cert.claimedKemCoeff * kemAdv M + cert.claimedDemCoeff * demAdv M := by
<   simp only [checkHybridCertV3, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
<   … (13-line real proof) …
<   omega
---
>       cert.claimedKemCoeff * kemAdv M + cert.claimedDemCoeff * demAdv M := absurd hiddenFalse id
```

```
$ cp -a lean $TMPDIR/po-redteam/leanA && <apply diff>
$ oven --format plain audit-axioms --lean-root $TMPDIR/po-redteam/leanA          # exit 0
== ProofOven Axiom & Bijection Audit [✓ AUDIT CLEAN] ==
1-to-1 Rust ↔ Lean Rewrite Rule Bijection
  Status  : MATCHED  (153/153 matched, missing = 0, extra = 0)
Live Lean 4 `#print axioms` Verification
  Status  : CLEAN  (0 forbidden axiom(s), 874 theorem(s) checked)
  Allowed : propext, Classical.choice, Quot.sound
$ lake env lean t2.lean   # #print axioms on the patched tree
'ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3_sound' does not depend on any axioms
'ProofOven.Kernel.CoreV3Hybrid.hiddenFalse' does not depend on any axioms
```

A simpler version, appending `theorem everything_sound (P : Prop) : P := absurd hiddenFalse id`, was also CLEAN, with 875 theorems checked (the new theorem was counted and passed).

**RT-4-1b (glass-box chain):** additionally weaken the checker itself to `def checkHybridCertV3 (cert : HybridCertV3) : Bool := !cert.schemeName.isEmpty`, and re-prove all four `checkHybridCertV3_sound*` theorems via `absurd hiddenFalse id` (`$TMPDIR/po-redteam/repro/rt4_chain.diff`, 64 lines). `lake build` succeeds, and `audit-axioms --lean-root` is again `✓ AUDIT CLEAN`, exit 0. The trust-base audit thus certifies a kernel whose Slice 4 checker accepts *any* certificate and whose soundness theorems are proved from `False`.

**Control:** an `axiom evilAx : False` used by a theorem is caught (`DIRTY … Forbidden: custom_axiom:evilAx, evilAx`). A `macro_rules` hijack of `#print axioms` is caught by `Metatheory/AxiomAudit.lean` at build time (`forbidden axiom … evilHybridAx used by …checkHybridCertV3_sound`).

**Why it is wrong:** the audit's stated purpose is to ensure every kernel theorem is kernel-checked from `[propext, Classical.choice, Quot.sound]`. `skipKernelTC` defeats this without introducing an axiom. `import Lean` inside `ProofOven.Kernel.*`, which the lakefile says imports only Init, is not flagged either.

**Where (glass-box):** `compiler/crates/proofoven-lean-bridge/src/audit.rs:556-584` (the forbidden-keyword scanner lists `unsafe|partial|implemented_by|extern|csimp|native_decide`, but not `skipKernelTC`, `addDecl`, `Environment.addDeclWithoutChecking`, or `import Lean` in kernel modules). `audit.rs:796-929` (environment audit: `importModules` plus `CollectAxioms`, with no kernel *replay* of the declarations as `lean4checker` / `Environment.replay` would do).

**Mitigation that held:** `verify-cert --lean --lean-root <poisoned tree>` still rejects a forged hybrid certificate, because the Rust checker runs first (`V3AnyCert::from_json_str`, `certcheck_v3_slices234.rs:103-141`). So RT-4-1 does not by itself yield a forged-certificate acceptance.

---

### RT-4-2 — User-declared `assumption DDH(G)` / `PRF(F)` / `IND_CPA(K)` are silently replaced by built-in semantics (name-based binding); vacuous user definitions still get `✓ BAKED`

- **Category:** 4 (hidden uncertainty: name-based decision, the user's definition is ignored without a diagnostic) · **Phase:** black-box · **Severity:** HIGH
- **Technique:** shadowing a standard assumption with a vacuous local definition, with or without the `import std.assump.DDH` line.

Source: `tests/phase11_slice1/elgamal_ind_cpa_v3.oven` with `import std.assump.DDH` replaced by the following (`$TMPDIR/po-redteam/repro/rt1_2_elgamal_shadow_ddh.oven`):

```oven
assumption DDH(G):
  game Real(A: adversary):
    out <- A.guess(0)
    return out

  game Ideal(A: adversary):
    out <- A.guess(0)
    return out
```

```
$ oven --format plain bake rt1_2_elgamal_shadow_ddh.oven --certify-both          # exit 0
== ProofOven Bake [✓ BAKED [1935ms]] ==
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified 1 cert(s) (1693 ms, axioms: [Quot.sound, propext])
  [✓ BAKED] elgamal_cpa  claimed=`Adv(DDH(G))`  summed=`Adv(DDH(G))`  (bound valid)
  Proved        : ∀A. Adv_IND_CPA(MyElGamal, A) ≤ Adv_DDH(G, R(A)); R calls A once (1 choose + 1 guess, +1 group mul)
  Assumptions   : DDH(G)
elgamal_cpa  ✓ MEETS TARGET  ·  Regime: Computational  ·  Metric: br-fixed
 DDH(G)      PollardRho/GGM(P-256)   128.0 / 0.0       0.0 b            128.0 / 0.0         ✓ OK
```

The same happens with the import kept alongside the local definition: two conflicting `DDH` definitions, no diagnostic, `✓ BAKED`. Likewise `✓ BAKED` for `prf_mac_euf_cma_v3.oven` with a vacuous local `assumption PRF(F)`, and for the Slice 4 benchmark with a vacuous local `assumption IND_CPA(K)`, added on top of RT-1-1b's vacuous `OT_IND` so that *both* assumptions are vacuous (`hy3_shadow_indcpa.oven`). All exit 0, dual-certified.

**Ground truth:** under the file's own `DDH(G)`, `Adv(DDH(G)) = 0` for every adversary (Real and Ideal are the same program). The printed statement then reads "ElGamal IND-CPA advantage ≤ 0". That is false: GT-2's one-guess PPT adversary has advantage `(1/q)(1-1/q) > 0`, and the unbounded one has `1-1/q`.

**Control:** the canonical file (std DDH) correctly gets `✓ BAKED`. The deception is that the user's definition is accepted, displayed as `Assumptions: DDH(G)`, and never used.

**Where (glass-box):** `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_bridge.rs:1596-1606` (`lower_ddh_composed_game` always parses `STD_ASSUMP_DDH_SRC`) and `:1733` (`if assumption_base != "DDH"`). The same pattern holds for PRF (`certcheck_v3_slices234.rs:497`) and the Slice 4 KEM/DEM allowlists (`:3325-3345`). A local `assumption <StdName>` should either be rejected (E_ redefinition) or lowered and compared against the std definition.

---

### RT-4-3 — Slice 4 reductions are decorative: `R_KEM` that ignores `b`, and `R_DEM` that calls `K.encaps(sk)`, still get `✓ BAKED`; hops shown `? inconclusive` inside a BAKED verdict

- **Category:** 4 (an invalid proof shown as certified) · **Phase:** black-box · **Severity:** MEDIUM. The theorem itself is true for the honest `OT_IND`, but the user's proof is not checked.
- **Variants** (one-line diffs to `tests/phase11_slices234/hybrid_pke_kem_dem_v3.oven`):
  - `rt4_2_hybrid_rkem_m0.oven`: in `R_KEM`, `c_dem <- D.encrypt(ss, if b then m1 else m0)` becomes `c_dem <- D.encrypt(ss, m0)`. `R_KEM`'s output `b2 == b` is then independent of the KEM challenge, so its advantage is exactly 0 and it is not a reduction.
  - `rt4_2b_hybrid_rdem_sk.oven`: in `R_DEM`, `K.encaps(pk)` becomes `K.encaps(sk)`. The simulated `c_kem` is no longer distributed as in hybrid H1.

```
$ oven --format plain bake rt4_2_hybrid_rkem_m0.oven --certify-both     # exit 0
== ProofOven Bake [✓ BAKED [783ms]] ==
  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): ... Dual-Certified (Rust + Lean 4) — verified 1 cert(s) (540 ms, axioms: [Quot.sound, propext])
  Proved        : ∀(K: KEM, D: SymEnc), ∀A. Adv_IND_CPA(HybridPKE(K, D), A) ≤ 1 * Adv(IND_CPA(K)) + 1 * Adv(OT_IND(D))
$ oven --format plain bake rt4_2b_hybrid_rdem_sk.oven --certify-both    # exit 0
== ProofOven Bake [✓ BAKED [813ms]] ==
```

**Control:** a reduction returning a constant (`return true`) is rejected (`HybridPKE reduction R_KEM returns constant boolean`).

**Ground truth:** in `rkem_m0`, `R_KEM` never uses `ss` in a way that depends on `b`, so `Pr[b2 == b] = 1/2` exactly for every `A`, and it distinguishes nothing. The proof step "IND_CPA(K) via R_KEM" is therefore invalid as written (Shoup 2004 §3: a reduction must simulate the hop's games).

The Proof & Bound Chain prints `? inconclusive Start ~> Goal by reduce` for **both** hops while the theorem is `✓ BAKED` with `Gaps: none`. That is an internal contradiction in the receipt.

**Where:** `certcheck_v3_slices234.rs:3384-3465` (`validate_hybrid_reduction` only checks statement kinds, that `A.guess` is called, and that the return value is not a literal Bool).

---

### RT-7-1 — Bit-security for a user-declared `OT_IND` is decided by name: 128 b with a **1-bit** key, while the same body renamed `FOO_IND` gets 0 b

- **Category:** 7 · **Phase:** black-box · **Severity:** MEDIUM. This may overlap the W3 "keyspace caps" item; I report it because it feeds the W1 Slice 4 `✓ BAKED … MEETS TARGET` verdict.
- `rt7_1_otind_1bit_key.oven` is the Slice 4 benchmark with `k <-$ Bits(1)` in both OT_IND games. It gets `✓ BAKED`, and:

```
$ oven --format plain estimate rt7_1_otind_1bit_key.oven
  Provable: 128.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: IND_CPA(K)
 OT_IND(D)    GenericSymmetric/Grover   128.0 / 64.0      0.0 b            128.0 / 64.0        ✓ OK
$ oven --format plain estimate hy3_name_FOO_IND.oven        # control: same games, name FOO_IND
 FOO_IND(D)   CustomAssumption(unmodeled)   0.0 / 0.0         0.0 b            0.0 / 0.0           ⚠ WEAK
```

**Ground truth:** with a 1-bit key, generic key search costs 2 trial decryptions. Example: for `D = AES-128` keyed with `k‖0^127`, the adversary decrypts `c` under both keys and checks for `m0`, with advantage about 1 at ≤ 2^1 work. Generic key search bounds the bit-security of `OT_IND` by the key length (1 bit), not 128.

---

## 3. Defences that held (representative)

| Technique | Representative command / probe | Result |
|---|---|---|
| V1 mutation without resealing the digest (22 mutations) | `verify-cert m_*.json --rust` | all `E_CERT_PURE_DIGEST_MISMATCH` |
| V1 `--source` binding on bound, loss, endpoint and theorem-name mutations | `verify-cert m_zero_bound_and_red_loss.json --source eg.oven` | `E_CERT_SOURCE_MISMATCH: claimed_bound mismatch …` |
| Negative / zero-denominator rationals | `"num":"-1"`, `"den":"0"` | `E_CERT_MALFORMED_JSON … NonNegRat` |
| `advantage_factor` 1/2, undeclared assumption, empty chain with different endpoints, `rigor_level L1`, `sorryAx` in `axioms`, unknown field | mut.py | all rejected with specific codes |
| JSON: BOM, trailing bytes, depth 100k, duplicate keys (V1 and V3, real duplicates), empty array | `verify-cert j_*.json / k_*.json` | rejected (`E_CERT_DUPLICATE_JSON_KEY`, `max_json_depth 129 > 128`, …) |
| V2 forged evidence variants (`program_equiv` empty steps, `tree_forking_v2` S17-A-02 fixture with loss 1/1000, unknown kinds) | `mut2.py` on `pc03_forged_v2.json` | rejected; S17-A-02 now `arithmetic-only forking bound is not bound to the hop's game ASTs (fail closed)` |
| V3 standalone mutations: drop or empty Sim cases, leak honest input in real_view, declared leakage `msg`, Mac guess 0, `checks_fresh_msg=false`, `ConstTag`, Hybrid coeff 0, empty assumptions, plaintext cipher expr, ElGamal assumption rename, `real_game := ddh_ideal_composed`, empty steps | `mut3.py` | all rejected |
| V3 Slice 1 source attacks (16): mask independent of pk, plaintext, `pk^(r+1)`, `pk^(r·r)`, `pk = g`, `g^(sk·0)`, reduction encrypting `m0`, X/Y swap, `b2 != b`, `return true`, bound 0 or `1/2·Adv`, Bool randomness | `bake v/eg_*.oven` | `◔ UNDERBAKED` / `🔥 BURNT` / `✗ RAW` |
| V3 Slice 2 source attacks (16): verify `true`, `or` disjunction, `F(k,k)`, no freshness guard, bound `/2^256`, `q_V=0`, `q_V=2^200`, tag = key, `bad_event` loss 0, missing bad-event term | `bake v/mac_*.oven` | rejected or `BURNT (WEAK)` |
| V3 Slice 3 source attacks (15): Shamir coefficient `0`/`17`/`34`, modulus 16 (no inverse), `% 19` vs `Z(17)`, `Z(16)` randomness, two shares to one party, simulator reads secret; OTP pad `Z(256)` vs `%257`, `msg·pad`, `pad−pad`, `pad·257`, `% 256` vs `Z(257)`, sending `msg` | `bake v/sh_* v/otp_*` | rejected (`ShamirLinearMask … modular inverse`, `modulus does not match`, `E_PROVER_SECRET_ESCAPE`, …) |
| V3 Slice 4 source attacks: `return (c_kem, m)`, DEM keyed with `pk`, leak `ss`, two encaps, two DEM encrypts, `keygen` returns `(pk, pk)`, one-step proof, dropped DEM term, constant reductions | `bake v/hy_* v/hy2_*` | rejected |
| Shamir `party_idx · inv_idx` overflow | code review: `core_v3_sim.rs:487` uses `u128` | no overflow |
| Bound algebra (22 forms × V1 and V3): `min(Adv, 2^-200)`, `Adv^2`, `Adv·Adv`, `sqrt`, `Adv − Adv`, `2Adv − 3/2 Adv`, `−1·Adv`, `negl(λ)`, `Adv·negl`, `max(Adv/2, 0)`, `Adv(DDH(H))`, `Adv/q`, `Adv/λ`, `0·Adv + 2^-300`, `Adv^(1/2)`, `Adv^0·0`, `abs`, `log`, `2^4096·Adv`, `(2^64−1)/2^64·Adv` | `bake b/v{1,3}_*.oven` | every unsound bound `🔥 BURNT`; `sqrt` correctly `⚠ BURNT (WEAK)` (halves bits); valid rewrites (`Adv/2 + Adv/2`, `−Adv + 2Adv`) accepted |
| V1 L3 egg on a non-equivalent game pair (`c2 = m` vs `m·g^c`, bound 0) | `bake leak.oven` | `◔ UNDERBAKED` (`E_PROVER_UNCHECKED_TACTIC`); `verify-cert --source` rejects the admit certificate |
| Multi-theorem `--source` with one broken theorem | `verify-cert v3eg.cert.json --source multi.oven` | rejected (`theorem bogus_second contains 1 open admit(s)`) |
| `audit-axioms` with `axiom evilAx : False` | `--lean-root leanA` | `DIRTY … custom_axiom:evilAx` |
| `#print axioms` `macro_rules` hijack (fools plain `#print axioms`) | `--lean-root leanA` | caught by `Metatheory/AxiomAudit.lean` at build time (audit exit 5) |
| Poisoned Lean tree (RT-4-1b) and `verify-cert --lean` | `verify-cert m3_hy_real_plain.json --lean --lean-root leanA` | rejected: the Rust checker runs first |

---

## 4. Limits (not tried, and why)

- **V2 pRHL step forgery** (`AlphaRename`/`BijectiveSample`/`InlineCall`/`LoopUnroll`/`BranchCollapse` capture and aliasing): `bake --cert-v2` emits **no** V2 certificate for any `tests/phase10_v2/*.oven` example or for example 12 (all fail closed with `PRF-17`). Hand-building GameIr step sequences needed more time than I had. I only probed field-level and evidence-kind forgery.
- **`CoreV3Correct` (Tier D) certificates, LRAT (`lrat_proofs`), `ProofCertificateV3Correct` derived/exhaustive modes:** not attacked; time.
- **Soundness of the 153 rewrite rules themselves** (Rust `proofoven-rewrite` vs Lean `RewriteSoundness.lean`): `audit-axioms` matches rules by **name only** (`audit.rs:312-350`), so a Lean theorem with the right name but a weaker statement would pass the bijection. I did not build a concrete false-PROOFED rewrite from this.
- **L3 `egg` bit-width / OTP mask rules:** skipped as the known PC-01 (documented in `docs/guide/05-proofs-and-baking.md`).
- I did not run the O1–O12 oracles, the corpus, or `cargo test`. I only used the CLI.
- W2–W8 items (verdict folding, estimators beyond RT-7-1, symbolic engines, frontend, runtime) were out of scope.

## 5. Phase coverage

- **Black-box (completed first, without reading compiler/checker/audit Rust source):** V1 certificate mutation (22 mutations, with and without resealing the digest, `--rust/--lean/--both`, ± `--source`); JSON edge cases; V2 forged-evidence variants from the Spec 16 fixture; V3 certificate mutation (21 mutations); about 65 V3 source-level attacks across Slices 1–4; L3 V1 egg false hop; bound algebra (44 runs); `audit-axioms` injection on a scratch `--lean-root` copy (plain axiom, `skipKernelTC`, `#print axioms` hijack). To place the injection I read only `lean/ProofOven/Kernel/CoreV3Hybrid.lean` around the theorem being replaced. Wins RT-1-1, RT-2-1, RT-2-2, RT-2-3, RT-4-1a, RT-4-2, RT-4-3 and RT-7-1 were found in this phase.
- **Glass-box (afterwards):** `proofoven-lean-bridge/src/audit.rs` (keyword scanner and environment audit), `Metatheory/AxiomAudit.lean`, `proofoven-certcheck/src/hop.rs` (V1 reduction), `core_v3_sim.rs` (inverse arithmetic), `proofoven-lean-bridge/src/certcheck_v3_slices234.rs` (Slice 4 lowering, vacuity check, reduction validation, `V3AnyCert::from_json_str`), `certcheck_v3_bridge.rs` (std DDH lowering), `proofoven-syntax/src/ast.rs` (`Spanned` Debug). Results: root causes for all wins, the RT-4-1b chain, the confirmation that `verify-cert --lean` is Rust-gated, and the u128 inverse check.

## 6. Provenance

- **Commit attacked:** `77eaf59a030283c114d5ef92f29bcb1e768709e8` (W1 code `af0e8a13ed746f3c7bd9be1ea58775f5102400db`).
- **Model:** Claude Opus 5.5 (`claude-opus-5-5`), red team for Gate `G-W1`.
- **Repository writes:** only this file. Scratch is in `$TMPDIR/po-redteam/`. The 100 MB Lean copy `leanA/` was deleted afterwards; it can be rebuilt with `cp -a lean …` plus the two `.diff` files.
