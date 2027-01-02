# 05. Security Proofs & Baking (`oven bake`)

ProofOven lets you start with a fast whiteboard sketch (`L0`) and refine the same `.oven` file through structured security proofs (`L3`) checked by the `proofoven-certcheck` pre-filter and live Lean 4 kernel. Under fail-closed semantics (Spec 15 F1–F6 and Spec 17), the compiler rejects undeclared assumptions at L2+ (`E_PROVER_UNKNOWN_ASSUMPTION`), validates `threat` clauses against a closed grammar, treats tactics without a mechanically checked Core soundness lemma as `admit`-equivalent, and awards `✓ BAKED` only when every theorem carries a verified V3 semantic Core certificate across the 5 V3 kernels (`CoreV3`, `CoreV3Mac`, `CoreV3Sim`, `CoreV3Hybrid`, or `CoreV3Correct`), pre-filtered by pure-Rust `proofoven-certcheck` and verified by live Lean 4 (`[propext, Quot.sound]`, zero `sorry`, zero Mathlib) when Lean-kernel trust is required (`--certify-lean` / `--certify-both`).

> **Post-Spec-17 status (`v0.5.2` / `spec17-verified-reliability`).** All **62** Spec 16 soundness fixtures and all **9** Spec 15 must-fail fixtures are closed, rewrite hops enforce `Bits(n)`/`Zq` width checking, `oven verify-cert` enforces strict `--source` binding across every theorem/scheme/level/admit, and `proofoven-engines` routes symbolic protocol checks to subprocess-isolated `REFERENCE` engines (Tamarin `1.12.0` + Maude `3.5.1`, ProVerif `2.05`) when installed rather than silently falling back to `EXPERIMENTAL` native heuristics. Tactics outside the 5 V3 semantic kernels still **fail closed** (`E_PROVER_UNCHECKED_TACTIC` at `L3`, `W_PROVER_UNCHECKED_TACTIC` at `L2`), and **`proofoven-certcheck` is a fast pure-Rust pre-filter — Lean-kernel trust requires live Lean 4 (`--certify-lean` / `--certify-both`)**. Do not treat `--no-certify` results as verification evidence. See [Scope & Guarantees](../reference/scope-and-guarantees.md) for the exact covered fragment and residual Phase F notes.

---

## 1. Progressive Formalization Levels (`L0` to `L3`)

Declare a file's rigor level with `level L0`..`level L3` (or override on the command line via `oven bake --level L3`, which enforces the full `L3` rule set even on `L0`-`L2` files):

| Level | Name | Permitted Constructs | What `oven bake` Checks |
| :---: | :--- | :--- | :--- |
| **L0** | **Sketch** | `sketch` opaque ops, opaque `type T`, asymptotic `negl(lambda)`, omitted `threat` | Syntax, basic types, mock execution, draft Overleaf LaTeX (`\PODraft`). Calling a `sketch` from code is always an error (`E_CALL_NON_CALLABLE`) at every level; replace it with a concrete `fn` first. |
| **L1** | **Runnable** | Concrete algebras/params, structured `threat`, `functionality`, `scenario` | Full `roast`/`sweep`/`trace`/`bigo`, Adequacy Gate warnings, bounded SMT + `ReductionFalsifier` (`🔥 BURNT` on attacks) |
| **L2** | **Outline** | `lemma`, `game H2 = H1 with:`, multi-case `proof`, `by admit(...)` | Adequacy Gates 1-6, structural proof & exact rational bound ledger -> **`◐ PAR-BAKED`** if any `admit` or unchecked tactic remains (`W_PROVER_UNCHECKED_TACTIC`), **`🔥 BURNT`** on broken hops |
| **L3** | **Strict / Certified** | Zero `sketch`, zero `admit`, zero unchecked tactics, concrete `refine` bounds, proven termination | Full `L3` rules + `proofoven-certcheck` pre-filter (`--certify-rust`) or live Lean 4 (`--certify-lean` / `--certify-both`, required for Lean-kernel trust) + `#print axioms` audit + concrete bit-security -> **`✓ BAKED`** when every theorem is verified by a V3 semantic Core certificate (`CoreV3`, `CoreV3Mac`, `CoreV3Sim`, `CoreV3Hybrid`, or `CoreV3Correct`), **`◌ PROOFED`** for structurally clean legacy V1/V2 runs outside the V3 kernels, **`◔ UNDERBAKED`** on any unchecked tactic or adequacy gap, **`⚠ BURNT (WEAK)`** when `lambda_prov < target` |

---

## 2. Proof Building Blocks: `lemma`, `game ... with:`, `~>` Chains & `refine`

Five constructs structure multi-hop proofs inside `.oven`:

1. **Reusable `lemma` declarations:** Factor out birthday bounds, single-round DDH re-randomization, or statistical TVD steps once and reuse them across theorems.
2. **Incremental game diffs (`game H2 = H1 with:`):** Express each hybrid game as a short diff (`replace ... by ...` or `on recv(...)`) instead of duplicating the protocol.
3. **Multi-case `proof` blocks (`case honest:`, `case corrupt(C):`, `case corrupt(S):`):** Case kinds are a closed set (`honest`, `corrupt`, `malicious`, `sim`); any other kind is a parse error. Cover completeness and every corruption pattern in one theorem. A `using Sim_X` clause must name a declared `simulator` block (`E_NAME_UNDEFINED` otherwise).
4. **Inline `~>` hop chains with `| loss:`:** Chain adjacent games with an explicit proof strategy and an explicit advantage loss per hop.
5. **Exact rational bound ledger & concrete `refine`:** Bound arithmetic uses exact arbitrary-precision rational polynomials (`PRF-19`), and `check_bound` evaluates the declared inequality against the summed hop losses (`PRF-04`). Then `refine` instantiates concrete groups/lattices and checks provable bit-security against `target:`.

### Proof Strategies (`by <tactic>`)

Under fail-closed semantics (Spec 15 F3 and Slices 1-4), tactics backed by a mechanically checked Core soundness lemma pass `L3` without a gap. Tactics belonging to later slices (forking/rewinding, QROM, adaptive corruption, UC concurrency, lattice-specific statistical rules, H-Coeff, indifferentiability, AGM/GGM, generic `hybrid`, `sim_synth`, hinted `egg`, and opaque `reduce`) are parsed and structurally validated, but fail closed as `admit`-equivalent (`◔ UNDERBAKED` with `E_PROVER_UNCHECKED_TACTIC` at `L3`, `◐ PAR-BAKED` with `W_PROVER_UNCHECKED_TACTIC` at `L2`) until ported to V3 semantic Core certificates.

| Strategy | Syntax & Arguments | Current Core Status (Slices 1-4) | When to Use |
| :--- | :--- | :--- | :--- |
| **`canonicalize`** / unhinted **`egg`** | `by canonicalize` / `by egg` | Checked (`CryptoExpr` replay) | Algebraic or game-AST equivalence discharged by direct canonicalization and `proofoven-rewrite` equality saturation (**153** Lean-verified rules with width-checked OTP/masking rewrites) with zero-TCB `CryptoExpr` replay |
| hinted **`egg`** | `by egg (rule1, ...)` | Fail-closed (`admit`-equivalent) | Named rule hints without a Core step lemma emit `E_PROVER_UNCHECKED_TACTIC` (`L3`) / `W_PROVER_UNCHECKED_TACTIC` (`L2`) |
| **`reduce`** | `by reduce Assump(args) using RedName \| loss: Adv(...)` | Checked for declared `reduction` blocks (V3 Slices 1, 2, 4: `CoreV3`, `CoreV3Mac`, `CoreV3Hybrid`); opaque `reduce` fails closed | Computational game hop reduced to a declared assumption; verifiable `reduction` blocks check both endpoints, while opaque `using RedName` fails closed |
| **`hybrid`** | `by hybrid r in 1..=N using lemma_or_prop \| loss: N * eps` | Fail-closed (`admit`-equivalent); fixed 2-step KEM+DEM composition is certified in Slice 4 (`CoreV3Hybrid`) via two `by reduce` steps | Multi-round or multi-user hybrid argument lifting a single-step lemma across `N` instances |
| **`bad_event`** | `by bad_event(flag) using bound_lemma \| loss: eps` | Checked in V3 Slice 2 (`CoreV3Mac`) for PRF-MAC `EUF_CMA` guessing bounds (`q_V / 2^n` with stateful query log `Q`, where `using bound_lemma` is optional); other `bad_event` forms require `using bound_lemma` and fail closed | Identical-until-bad coupling (`prhl_identical_until_bad`) or random-function forgery guessing bound |
| **`h_coeff`** | `by h_coeff (bad: eps2, ratio: eps1) \| loss: eps1 + eps2` | Fail-closed (`admit`-equivalent) | Patarin's H-Coefficient technique separating bad transcripts (`Pr[Bad] <= eps2`) and good-transcript interpolation ratio (`1 - eps1`) |
| **`indiff`** | `by indiff (Sim, c = 256, q = 1024) \| loss: q^2 / 2^c` | Fail-closed (`admit`-equivalent) | Maurer-Renner-Holenstein indifferentiability with explicit simulator and length-extension checking |
| **`agm`** / **`ggm`** | `by agm (Assump, bits = 256, deg = 16) \| loss: ...` | Fail-closed (`admit`-equivalent) | Algebraic/Generic Group Model extraction paired with `in AGM(G)` or `in GGM(G)` threat modifier |
| **`stat_tvd`** / **`renyi`** | `by stat_tvd (lemma) \| loss: eps` / `by renyi (alpha = 2) \| loss: eps` | `stat_tvd` checked in V3 Slice 3 (`CoreV3Sim`) for isolated-simulator uniform masks (`otp_uniform_mask`, `shamir_linear_mask`) in `P realizes F`; hop-chain statistical tactics require an explicit `\| loss:` (missing loss is an error); general statistical and lattice `renyi` rules fail closed | Statistical indistinguishability (perfect secrecy, uniform masking, birthday bounds, leftover hash lemma, lattice Renyi divergence) |
| **`forking`** | `by forking (Assump)` | Fail-closed (`admit`-equivalent) | Rewinding / Forking Lemma extraction for Fiat-Shamir Sigma protocols and multi-signatures |
| **`sim_synth`** | `by sim_synth` *(deprecated)* | Fail-closed (`admit`-equivalent) | Legacy tactic alias; emits `W_DEPRECATED_ATTR` and delegates simulator synthesis to the `oven bake --synthesize-sim` CLI flag |
| **`admit`** | `by admit("TODO: reason")` | Open gap | Temporary L2 placeholder (`◐ PAR-BAKED`; rejected at `L3` via `E_L3_ADMIT_FORBIDDEN`). Emits a single `W_ADMIT_HOP` warning at L2 |

**Canonical tactic names & notation:** `egg` and `canonicalize` are the canonical exact-replay tactics; legacy aliases `rewrite` (for `egg`), `agm_extract`/`ggm_extract` (for `agm`/`ggm`), `sim_synth` (superseded by `--synthesize-sim`), and argument values `auto`/`game_equiv`/`game_lower` (for `canonicalize`) still work but emit a deprecation warning (`W_DEPRECATED_ATTR`). Perfect equivalence (`===`) accepts only AST/rule-replay tactics (`egg`/`canonicalize`); any other tactic fails with `E_PROVER_PERF_NONZERO_BOUND`. `Pr[...]` and `|...|` (`Prob`/`Card`) are specification and LaTeX notation only: they may appear as the left side of a documented `bound: Pr[...] <= RHS` lemma statement, but cannot carry proof weight in `bound:`, `| loss:`, or `check_bound` expressions (`E_TYPE_MISMATCH`).

### Typed Indistinguishability Operators (`~=`, `~=_c`, `~=_s`, `===`)

Claim lines support four indistinguishability relations so the prover can enforce the intended security regime statically:

| Operator | Unicode | LaTeX | Security Regime | Prover Rules |
| :--- | :---: | :---: | :--- | :--- |
| **`~=`** | `≈` | `\approx` | Context-inferred shorthand | Backward-compatible default; regime inferred from `assuming` and `bound:` |
| **`~=_c`** | `≈_c` | `\approx_c` | Computational | Permits computational assumptions and `by reduce`; warns (`W_PROVER_COMP_UNBOUNDED_THREAT`) if `threat:` is `unbounded` |
| **`~=_s`** | `≈_s` | `\approx_s` | Statistical | Forbids computational assumptions in `assuming`, `by reduce` hops, and `Adv(...)` terms (`E_PROVER_STAT_COMPUTATIONAL_ASSUMP`) |
| **`===`** | `≡` | `\equiv` | Perfect equivalence | Requires `bound: 0` and zero-loss exact hops (`by egg` / `by canonicalize`); forbids non-zero bounds and `by reduce` (`E_PROVER_PERF_NONZERO_BOUND`) |

### Claim Endpoint Resolution

For any indistinguishability claim (`claim: L ~= R`, `~=_c`, `~=_s`, or `===`), `oven bake` checks whether both `L` and `R` resolve to a declared `game`, `protocol`, or `simulator` in scope (including `Real(...)` and `Ideal(...)` wrappers):

- **At `L0` to `L2`:** An unresolved endpoint emits the non-fatal warning `W_PROVER_UNBOUND_GAME` so proof outlines can be drafted incrementally.
- **At `L3`:** Unresolved `claim: L ~= R` (and `~=_c`, `~=_s`, `===`) endpoints unconditionally emit `E_PROVER_UNBOUND_GAME` (`◔ UNDERBAKED`) and block `BAKED`, regardless of `--strict` or whether any `game` block is declared in the module or proof.

### `refine` Block Parameters

| Field | Accepted Values | Purpose |
| :--- | :--- | :--- |
| **`profile:`** | Workload parameters (`delta = 1024, q_H = 2^40, U = 2^30`) + `metric = br-fixed \| mw-workfactor` | Sets adversary query/round/user budget and concrete security accounting metric |
| **`target:`** | `classical <N> bits` and/or `quantum <N> bits` | Minimum provable bit-security (`lambda_prov < target` triggers `⚠ BURNT (WEAK)`) |
| **`params:`** | Concrete group/lattice/field bindings (`G = P384`, `n = 256, k = 3, q = 3329, eta = 2`) | Instantiates symbolic `secparam` / `algebra` parameters |
| **`estimators:`** | Assumption-to-estimator mapping (`DDH(G) = PollardRho`, `MLWE(...) = CoreSVP`) | Selects the concrete cost model evaluated by `oven estimate` / `oven bake` |

`refine` blocks are parsed as structured entries with a closed field set (`profile`, `target`, `params`, `estimators`); unknown fields or keys are errors. `profile: metric = ...` accepts only `br-fixed` or `mw-workfactor` (invalid metrics are errors, never coerced), `target:` accepts only `[classical|quantum] <positive-integer> bits` (bare `<N> bits` means classical), a duplicate `refine <target>:` block emits `E_DUPLICATE_DECL`, and an orphan `refine` naming no declared theorem/lemma/protocol/functionality/scheme/game/simulator/module emits `E_REFINE_UNKNOWN_TARGET`.

### `PrimeOrderGroup` Parameter Disambiguation

When declaring an abstract prime-order group, pass a named parameter so group order bit-length and target bit-security are never confused:

- **`PrimeOrderGroup(secparam = lambda)`** (or symbolic `PrimeOrderGroup(lambda)`): binds the group to the module security parameter `lambda` and resolves its concrete order from `refine params: G = Curve.<X>` without warnings.
- **`PrimeOrderGroup(order_bits = 192)`**: fixes the group order to 192 bits, yielding `0.5 * 192 = 96.0` classical bits under generic discrete-log attacks.
- **Ambiguous bare integer (`PrimeOrderGroup(192)`):** still evaluates as a 192-bit group order (`96.0` classical bits), but emits `W_ALGEBRA_AMBIGUOUS_PARAM` prompting you to write `order_bits = 192` or `secparam = lambda`.
- **Cross-check with `refine params:`:** if `order_bits = N` contradicts the concrete curve in `params: G = Curve.<X>` (for example, `order_bits = 256` with `Curve.P192`, differing by more than 8 bits), `oven bake` rejects the theorem with `E_REFINE_PARAM_MISMATCH` (`◔ UNDERBAKED`).
- **Transparent cost labels:** group discrete-log and DDH estimates display the exact generic-group model and curve/order label in reports, such as `PollardRho/GGM(P-192)`, `PollardRho/GGM(P-384)`, `PollardRho/GGM(Ristretto255)`, or `PollardRho/GGM(192-bit)`.

---

## 3. Cryptographic Proof Methods in Depth

ProofOven supports eleven cryptographic proof paradigms out of the box. Choose the paradigm that matches your security definition rather than forcing a stateful protocol into a stateless game (which Adequacy Gate 1 rejects).

| Proof Method | Claim / Entry Point | Typical Targets |
| :--- | :--- | :--- |
| **3.1 Game-Based (IND / Hybrid / Identical-Until-Bad)** | `claim: Real ~= Ideal` + `game H2 = H1 with:` | IND-CPA, IND-CCA, PRF/PRP, multi-user encryption, key indistinguishability |
| **3.2 Proof by Reduction & Rewinding** | `by reduce Assump using Red`, `by forking` | ElGamal (`DDH`), Schnorr/Fiat-Shamir (`DLOG`), FROST, Bulletproofs |
| **3.3 Simulation-Based & UC (`realizes`)** | `functionality F`, `simulator Sim`, `claim: Pi realizes F` | ZK, MPC, PSI/PSI-CA, Path ORAM, stateful reactive protocols |
| **3.4 Information-Theoretic, Statistical & DP** | `bound: 0`, `by stat_tvd`, `by renyi`, `ProofOven.Measure` | OTP, Shamir secret sharing, birthday/LHL bounds, lattice noise flooding, DP |
| **3.5 Post-Quantum & QROM** | `--quantum`, `QROM`, `DDH \| MLWE` | ML-KEM (Fujisaki-Okamoto), hybrid KEMs, BB84 QKD |
| **3.6 Symbolic / Dolev-Yao (Horn & MSR)** | `oven attack --pillar proto` / `symbolic_msr` | Secrecy, authentication, injective agreement, replay in unbounded sessions |
| **3.7 Symmetric Provable Resistance** | `oven attack --pillar sym --certify-lrat` / `--sym-mode` | Active S-box lower bounds, impossible differentials, boomerangs, division property |
| **3.8 H-Coefficient Method (`by h_coeff`)** | `by h_coeff (bad: ..., ratio: ...)` | Even-Mansour, Feistel, AEAD/MAC modes (`GCM`, `OCB`, `CBC-MAC`), Sponge |
| **3.9 Indifferentiability (`indiff`)** | `claim: C indiff Ideal using Sim` + `by indiff` | Sponge/Keccak, chopped Merkle-Damgard, domain extenders |
| **3.10 Algebraic & Generic Group Models (`AGM` / `GGM`)** | `threat ... in AGM(G)` + `by agm` / `by ggm` | KZG commitments, pairing SNARKs (`Groth16`, `Plonk`), BLS multi-signatures |
| **3.11 Symbolic Observational Equivalence (`--pillar equiv`)** | `diff(left, right)` + `oven attack --pillar equiv` | RFID unlinkability, mixnet vote privacy, PSI-CA privacy, strong secrecy |

---

### 3.1 Game-Based Proofs (IND-CPA, Hybrid & Identical-Until-Bad)

Use game-based proofs (`claim: G0 ~= G1`) for non-reactive security experiments such as IND-CPA, IND-CCA, PRF/PRP indistinguishability, and unforgeability (`Forger ~= Bot`). Each hop links adjacent games with `~>`, and `oven bake` sums all `| loss:` terms via the triangle inequality.

#### Example A: PRF-Based IND-CPA Encryption

```oven
level L3
import std.assump.PRF

module PRF_IND_CPA(secparam lambda = 128):

  theorem prf_ind_cpa_security
    assuming PRF
    threat   chosen-plaintext adversary (PPT)
    claim:   Real_PRF_CPA ~= Ideal_Random_CT
    bound:   Adv(PRF)
  proof:
    Real_PRF_CPA
      ~> H_random_fn     by reduce PRF using Red_PRF_CPA | loss: Adv(PRF)
      ~> Ideal_Random_CT by egg (otp_perfect)            | loss: 0

  refine prf_ind_cpa_security:
    profile: lambda = 128, metric = br-fixed
    target:  classical 128 bits
    params:  cipher = AES-128
```

#### Example B: Multi-User Hybrid Argument & Concrete Tightness Audit

When lifting a single-user IND game across `U` users (or `delta` rounds), use `by hybrid`. ProofOven tracks the `U * Adv(...)` factor automatically inside `refine`:

```oven
level L2
import std.assump.DDH

module MultiUser_PKE(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)

  lemma single_user_ddh
    assuming DDH(G)
    claim:   H0 ~= H1
    bound:   Adv(DDH(G))
  proof:
    H0 ~> H1 by reduce DDH(G) using Red_SingleUser | loss: Adv(DDH(G))

  theorem multiuser_pke_hybrid
    assuming DDH(G)
    threat   chosen-plaintext adversary (PPT)
    claim:   Real_MultiUser_PKE ~= Ideal_MultiUser_PKE
    bound:   U * Adv(DDH(G))
  proof:
    Real_MultiUser_PKE
      ~> Ideal_MultiUser_PKE by hybrid u in 1..=U using single_user_ddh | loss: U * Adv(DDH(G))

  refine multiuser_pke_hybrid:
    profile: U = 2^30, metric = br-fixed
    target:  classical 128 bits
    params:  G = P256   // 128 b - 30 b = 98 b -> flags BURNT (WEAK)! Use P384 to pass.
```

Running `oven bake` on `P256` with `U = 2^30` reports **`⚠ BURNT (WEAK)`** (`E_COMPLEX_TIGHTNESS_COLLAPSE`) because the 30-bit hybrid loss drops provable security from 128 bits to 98 bits. Switching `params: G = P384` (192 bits - 30 bits = 162 bits >= 128 bits) clears the bit-security failure (leaving `◐ PAR-BAKED` at `L2` because `by hybrid` currently fails closed with `W_PROVER_UNCHECKED_TACTIC`).

#### Identical-Until-Bad (`by bad_event`)

In Spec 15 Slice 2 (`CoreV3Mac`), `by bad_event(forge_guess) | loss: q_V / 2^n` is mechanically certified for PRF-MAC `EUF_CMA` proofs, combining a stateful query log `Q` freshness check (`not (m in Q)`) with an exact uniform random-function guessing bound (`ProofOven.Kernel.CoreV3Mac.checkEufCmaCertV3_sound`). For general games outside Slice 2 (such as Random Oracle collision flags patched with `game H2 = H1 with:`), `by bad_event(flag) using bound_lemma | loss: eps` corresponds to `prhl_identical_until_bad` in Lean 4 and emits a typed `BadEventEvidence` record, but remains fail-closed (`W_PROVER_UNCHECKED_TACTIC` at `L2`, `E_PROVER_UNCHECKED_TACTIC` at `L3`) until its general V3 Core soundness lemma lands. Omitting `using bound_lemma` on a non-Slice-2 `bad_event` hop is an error (`E_PROVER_UNSAT_OBLIGATION`), even when `| loss:` is supplied.

---

### 3.2 Proof by Reduction & Rewinding (`reduce`, `forking`)

A reduction step (`by reduce Assump using RedName | loss: ...`) shows that any adversary distinguishing two games can be wrapped by `RedName` to break a declared hardness assumption (`DDH`, `DLOG`, `PRF`, `MLWE`, `ZKP.KnowledgeSoundness`).

#### Direct Reduction + Fiat-Shamir Rewinding Example

```oven
level L3
import std.assump.{DDH, DLOG}

module ElGamal_And_Schnorr(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)

  // 1. Direct reduction: ElGamal IND-CPA -> DDH(G)
  lemma elgamal_ind_cpa
    assuming DDH(G)
    claim: Real_ElGamal_CPA ~= Ideal_Random_CT
    bound: Adv(DDH(G))
  proof:
    Real_ElGamal_CPA
      ~> H_dh_blind      by egg (group_exp_comm)
      ~> Ideal_Random_CT by reduce DDH(G) using Red_ElGamalDDH | loss: Adv(DDH(G))

  // 2. Rewinding / Forking Lemma reduction: Fiat-Shamir Schnorr -> DLOG(G)
  theorem schnorr_forking
    assuming DLOG(G)
    threat   malicious static (PPT) in ROM(H_fs)
    claim:   Forger_Schnorr ~= Bot
    bound:   q_H * sqrt(Adv(DLOG(G)))
  proof:
    Forger_Schnorr
      ~> Bot by forking(DLOG(G))

  refine schnorr_forking:
    profile: q_H = 2^40, metric = br-fixed
    target:  classical 128 bits
    params:  G = Curve.P521   // Required to survive sqrt(Adv(DLOG)) + q_H = 2^40 tightness loss
```

#### Verifiable `reduction` Blocks

To verify a reduction step mechanically rather than treating `RedName` as an opaque label, declare a `reduction` block targeting the assumption (`reduction RedName(ch) for Assump: ...`). Parameters can be challenge values (such as `(ch)` for `DDH(G)`) or functional oracles (such as `(f)` for `PRF`).

```oven
level L3
import std.assump.DDH

module ElGamal_Verified_Reduction(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)

  game Real_EG:
    a <-$ Z_q
    b <-$ Z_q
    pk = g^a
    c1 = g^b
    c2 = m * pk^b
    return (pk, c1, c2)

  game Ideal_EG:
    a <-$ Z_q
    b <-$ Z_q
    c <-$ Z_q
    pk = g^a
    c1 = g^b
    c2 = m * g^c
    return (pk, c1, c2)

  reduction Red_ElGamal_DDH(ch) for DDH(G):
    (pk, c1, z) = ch
    c2 = m * z
    return (pk, c1, c2)

  theorem elgamal_ind_cpa_verified
    assuming DDH(G)
    claim:   Real_EG ~=_c Ideal_EG
    bound:   Adv(DDH(G))
  proof:
    Real_EG ~> Ideal_EG by reduce DDH(G) using Red_ElGamal_DDH | loss: Adv(DDH(G))
```

For custom assumptions beyond the built-in `DDH` and `PRF` definitions, nest `game Real:` and `game Ideal:` inside an `assumption` block:

```oven
assumption MyCustomAssump:
  game Real:
    s <-$ BitVec
    return (s, mask_real(s))
  game Ideal:
    s <-$ BitVec
    t <-$ BitVec
    return (s, t)
```

How `oven bake` checks a verifiable `reduction` hop:
- **Capture-avoiding two-endpoint equivalence:** The prover alpha-renames local variables in `Red` to prevent variable capture, inlines `Assump.Real` and `Assump.Ideal`, and proves both `G_from === Red(Assump.Real)` and `Red(Assump.Ideal) === G_to` (accepting either orientation) via `proofoven-rewrite` equality saturation. Any mismatch on either endpoint fails with `E_PROVER_REDUCTION_ENDPOINT_MISMATCH` (`🔥 BURNT`), naming the failing `real` or `ideal` endpoint.
- **Zero-TCB `CryptoExpr` replay:** Both endpoint rewrite traces (`real_endpoint_trace` and `ideal_endpoint_trace`) are stored in `ReductionEvidence` and independently replayed in pure-Rust `proofoven-certcheck` (rejecting half-verified or invalid traces with `E_CERT_REDUCTION_ENDPOINT_INVALID`) and in Lean 4 (`ProofOven.Kernel.HopProof`).
- **L2 outline vs L3 strict enforcement:** Referencing an undeclared reduction name (`using RedName`) emits `W_PROVER_OPAQUE_REDUCTION` at `L2` so proof outlines remain runnable. At `L3`, an opaque reduction fails with `E_PROVER_OPAQUE_REDUCTION` (`◔ UNDERBAKED`) whenever `--strict` is active or both hop endpoints are defined `game` blocks.

**Built-in checks on reductions:**
- **Declaration & cone hygiene (Gate 4):** Every assumption referenced in `by reduce` or `by forking` must appear in the theorem's `assuming ...` or `requires ...` header (`E_ADEQ_UNDECLARED_ASSUMPTION`).
- **ROM requirement for forking:** `by forking` requires a declared `ROM` (`E_PROVER_FORKING_REQUIRES_ROM`) and is paired with `ProofOven.Kernel.TreeForking` (AFK21 / BN06); under Wave 1' fail-closed rules, `by forking` behaves as `admit`-equivalent until its Core extraction lemma is wired into V3 certificates.
- **Automated `ReductionFalsifier`:** Before certifying, `oven bake` checks for broken guessing reductions (such as claiming `Adv(B) = (1/4) * Adv(A)` when wrong-guess branches do not cancel) and halts with **`🔥 BURNT`** (`E_REDUCTION_FALSIFIED`). See [Case Study: Multi-Round PSI-CA](../reference/case-study-psi-ca.md).

---

### 3.3 Simulation-Based & Universal Composability Proofs (`realizes`, `AsyncUC`)

For interactive multi-party protocols (MPC, ZK, PSI-CA, Path ORAM, threshold signatures), indistinguishability of individual messages is not enough because privacy, correctness, and input independence must hold jointly across adaptive rounds.

In ProofOven, simulation proofs follow three steps:
1. Declare an ideal **`functionality F`** describing the trusted-party behavior and explicit `leakage:`.
2. Declare each simulator (`simulator Sim_P for MyProtocol realizing F: ...`) and write the theorem claim as **`claim: MyProtocol realizes F`** with one `case corrupt(P) using Sim_P:` branch per corruption pattern required by `threat:` (plus `case honest(...)` for completeness when needed). Every `using Sim_P` must refer to a declared simulator (`E_NAME_UNDEFINED` otherwise).
3. Prove real-vs-ideal indistinguishability for every corruption case, then verify the combined bound with `check_bound` (or V3 certification in Slice 3).

**V3 Semantic Certification (`CoreV3Sim`, Slice 3):** Isolated-simulator passive `P realizes F` proofs (such as an OTP channel realizing `F_SMT` and Shamir 2-of-3 secret sharing realizing `F_SecretShare`) are certified end-to-end by both `proofoven-certcheck` (pre-filter) and live Lean 4 (`ProofOven.Kernel.CoreV3Sim.checkSimCertV3_sound`, `[propext, Quot.sound]`, zero `sorry`). The V3 kernel checks strict simulator isolation (no access to honest private inputs), declared-leakage discipline, complete `threat`-derived corruption coverage across all parties, and exact finite-sum uniform-mask bijections (`otp_uniform_mask`, `shamir_linear_mask`). **Granularity note:** `CoreV3Sim` certifies whole-protocol transcript simulation — an accepted `CoreV3Sim` certificate covers that protocol's static `E_INFOFLOW_SECRET_LEAK` error rather than supplying separate per-leakage-channel proofs (per-leak granularity is tracked as a post-Spec-17 follow-up). Adaptive corruption and concurrent UC proofs remain fail-closed until later slices land. See [Section 6.4](#64-v3-semantic-core-certification-spec-15-slices-1-4--corev3correct) for complete V3-certified examples.

**Executable `functionality` & FIFO `send`/`recv`:** Ideal `functionality` blocks can be executed directly in `oven roast` and inline tests to compare real and ideal behavior on concrete inputs. Call `F.init()` and `inst.input("Party", Msg(x))` for stateful multi-round runs (inspecting `step.delivered`, `step.leakage`, and `inst.state()`), or invoke `F(Party.Msg = x)` directly for single-shot real-vs-ideal checks. Inside `protocol` rounds, parties can exchange messages via explicit FIFO point-to-point channel operations (`send expr to Party` and `pat <- recv(Party)`) in addition to round arrows (`Sender -> Receiver: expr`):

```oven fragment
functionality F_SMT:
  parties: S, R
  leakage: len: Nat
  on input(S, Send(m)):
    leak(len = |m|)
    deliver(R, m)

protocol OTP_Channel:
  parties: S, R
  round 1:
    S:
      pad <-$ uniform(Byte[16])
      ct = xor_bytes(Send, pad)
      send (ct, pad) to R
    R:
      (ct_r, pad_r) <- recv(S)
      output xor_bytes(ct_r, pad_r)
```

#### Complete Multi-Case Simulation Proof Example (Multi-Round PSI-CA)

```oven
functionality F_MultiRound_PSI_CA:
  parties: C, S
  on input(S, InitSet(Y)):
    deliver(S, 0)

lemma ro_collision_bound(q_H: Nat, delta: Nat, lambda: Nat)
  bound: Pr[RO_Collision(H, q_H + delta)] <= (q_H + delta)^2 / 2^(lambda + 1)
proof:
  by stat_tvd (birthday_bound)

lemma single_round_ddh_rerand
  assuming DDH(G)
  claim:   Real_Rerand(enc) ~= Ideal_DummyCt(enc)
  bound:   Adv(DDH(G))
proof:
  Real_Rerand
    ~> H_blind       by egg (group_exp_comm, bijective_reparam)
    ~> Ideal_DummyCt by reduce DDH(G) using Red_ElGamalRerand

simulator Sim_C for MultiRound_PSICA realizing F_MultiRound_PSI_CA:
  output 0

simulator Sim_S for MultiRound_PSICA realizing F_MultiRound_PSI_CA:
  output 0

theorem psica_malicious_security
  requires ZKP.KnowledgeSoundness, ZKP.HVZK
  assuming DDH(G), DLOG(G)
  threat   malicious static (1-of-2, PPT) in ROM(H)
  claim:   MultiRound_PSICA realizes F_MultiRound_PSI_CA
  bound:   delta * Adv(DDH(G)) + 2 * Adv(DLOG(G)) + (q_H + delta)^2 / 2^lambda
proof:
  // Gate 5: Completeness / Non-Vacuity
  case honest(S, C):
    by egg (elgamal_hom_correct, zkp_complete)

  // Case 1: Malicious Client C
  case corrupt(C) using Sim_C:
    game H1 = Real(MultiRound_PSICA) with:
      replace H by LazyRO(H)
    game H2 = H1 with:
      on recv(c2s, (r, C_r, pi_C)):
        X_hat = ZKP.extract(pi_C)
        if not valid_witness(C_r, X_hat): bad_extract = true
    game H3 = H2 with:
      on query H(r, C_r):
        if (r, C_r) in ro_tab: bad_coll = true

    Real(MultiRound_PSICA)
      ~> H1            by egg (rw_ro_lazy_eager)
      ~> H2            by reduce ZKP.KnowledgeSoundness using Extract_C        | loss: Adv(DLOG(G))
      ~> H3            by bad_event(bad_coll) using ro_collision_bound         | loss: (q_H + delta)^2 / 2^(lambda + 1)
      ~> Ideal(Sim_C)  by hybrid r in 1..=delta using single_round_ddh_rerand  | loss: delta * Adv(DDH(G))

  // Case 2: Malicious Server S
  case corrupt(S) using Sim_S:
    game G1 = Real(MultiRound_PSICA) with:
      replace C.prove by ZKP.sim_prove
    game G2 = G1 with:
      replace C.encrypt_batch(X_r) by [ enc.encrypt(pk, 0) | _ in 1..=|X_r| ]

    Real(MultiRound_PSICA)
      ~> G1            by hybrid r in 1..=delta using ZKP.HVZK                 | loss: 0
      ~> G2            by hybrid r in 1..=delta using single_round_ddh_rerand  | loss: delta * Adv(DDH(G))
      ~> Ideal(Sim_S)  by reduce ZKP.KnowledgeSoundness using Extract_S        | loss: Adv(DLOG(G))

  check_bound max(case corrupt(C), case corrupt(S)) <= claimed_bound

refine psica_malicious_security:
  profile: delta = 1024, m_max = 64, q_H = 2^40, metric = br-fixed
  target:  classical 128 bits
  params:  G = P384
  estimators:
    DDH(G)  = PollardRho
    DLOG(G) = PollardRho
```

#### Automated CEGIS Simulator Synthesis (`--synthesize-sim`)

When you have `protocol Pi` and `functionality F` but have not written a `simulator` block yet, run:

```bash
oven bake protocol.oven --synthesize-sim
```

The CEGIS loop proposes simulator skeletons matching the adversary's message interface and oracle views, checks Gate 4 simulator isolation (ensuring `Sim` never reads honest private inputs or keys), and outputs a ready-to-audit `.oven` `simulator` block.

#### Universal Composability (`ProofOven.Kernel.AsyncUC`)

For protocols composed inside larger systems or run concurrently across `m` sessions, ProofOven's pure-`Init` Lean module [`lean/ProofOven/Kernel/AsyncUC.lean`](https://github.com/Greenstan/ProofOven/blob/main/lean/ProofOven/Kernel/AsyncUC.lean) mechanizes session-multiplexed asynchronous reactive machines with **24 theorems**, `0` `sorry`, and `0` custom axioms:
- Reflexivity (`async_uc_refl`) and transitivity (`async_uc_trans`)
- **Canetti's dummy-adversary equivalence (`async_uc_dummy_adversary`)**
- **Universal Composition (`async_uc_composition_theorem`, `eps1 + eps2`)**
- **Multi-session concurrent hybrid composition (`async_uc_multi_session_hybrid`, `m * eps`)**

---

### 3.4 Information-Theoretic, Statistical & Differential Privacy Proofs

Unconditional and statistical security proofs hold even against computationally unbounded adversaries (`threat unbounded passive (...)`).

- **Perfect secrecy (`bound: 0`):** In V3 Slice 3 (`CoreV3Sim`), `by stat_tvd (otp_uniform_mask)` and `by stat_tvd (shamir_linear_mask)` are mechanically certified for isolated-simulator `P realizes F` proofs with `loss: 0` (no computational assumption or `refine` parameter sweep needed). General `by stat_tvd` lemmas and lattice `by renyi` rules outside Slice 3 emit `W_PROVER_UNCHECKED_TACTIC` (`L2`) / `E_PROVER_UNCHECKED_TACTIC` (`L3`) until their V3 Core statistical soundness lemmas are ported.
- **Statistical distance (`by stat_tvd`):** Covers birthday collision bounds, Leftover Hash Lemma, Schwartz-Zippel, Lagrange interpolation, and noise smearing. Emits a typed `StatisticalEvidence` payload checked in `HopProof.lean`.
- **Rényi divergence (`by renyi (alpha = 2)`):** Used in lattice/FHE proofs (such as Falcon or noise-flooding) where Rényi divergence gives tighter concrete parameters than raw TVD.
- **Differential Privacy (`ProofOven.Measure`):** Isolated Tier-B measure library supporting basic/advanced DP composition and CKKS approximate-arithmetic noise bounds (see `tests/phase05/ex22_ppml_fhe_mpc_dp.oven`).

#### Example: Unconditional OTP + Shamir (3, 5) Simulation Proof

```oven
level L3

functionality F_IT_ThresholdStore:
  parties: Dealer, S1, S2, S3, Reconstructor
  on input(Dealer, Secret(s)):
    deliver(Reconstructor, s)

module OTP_Shamir_IT(secparam lambda = 128, threshold = 3, parties = 5):

  lemma otp_perfect_secrecy
    claim: Real_OTP_Ciphertext ~= Ideal_Uniform_Ciphertext
    bound: 0
  proof:
    Real_OTP_Ciphertext
      ~> Ideal_Uniform_Ciphertext by stat_tvd (shannon_otp_uniform)

  simulator Sim_IT for OTPShamirIT realizing F_IT_ThresholdStore:
    output 0

  theorem otp_shamir_it_security
    threat unbounded passive (t_corr < threshold)
    claim: OTPShamirIT realizes F_IT_ThresholdStore
    bound: 0
  proof:
    case honest(Dealer, S1, S2, S3, Reconstructor):
      by egg (otp_perfect, shamir_perfect)

    case corrupt(S1, S2) using Sim_IT:
      Real(OTPShamirIT)
        ~> H1            by egg (otp_perfect)                      | loss: 0
        ~> H2            by egg (shamir_perfect)                   | loss: 0
        ~> Ideal(Sim_IT) by stat_tvd (vandermonde_uniform_poly)    | loss: 0

    check_bound max(case corrupt(S1, S2)) <= claimed_bound
```

---

### 3.5 Post-Quantum & QROM Proofs (`--quantum`, QROM Hygiene, Hybrid Combiners)

Pass `--quantum` (or declare `threat ... (QPT) in QROM(H)`) to enable post-quantum proof rules:

1. **Quantum-broken assumption rejection (Gate 4):** Standalone `DDH`, `DLOG`, `RSA`, or `Factoring` under `--quantum` fails immediately with **`E_ADEQ_QUANTUM_BROKEN_ASSUMP`**. Migrate to lattice/hash assumptions (`MLWE`, `MSIS`, `LWE`, `CRHF`) or combine classical + PQ assumptions with the **`|`** disjunction combiner (`assuming DDH(G) | MLWE(3, 256, 3329, 2)`).
2. **QROM oracle hygiene (Gate 3):** Classical `ROM` under `QPT` fails with `E_ADEQ_QUANTUM_RO_MISMATCH`, and inspecting `RO.query_list` in `QROM` fails with `E_ADEQ_QROM_CLASSICAL_INSPECT` (since quantum superposition queries cannot be classically recorded).
3. **One-Way-to-Hiding:** Layer-2 `ProofOven.DensitySem` mechanizes Semi-Classical O2H and Unruh O2H in Lean 4; the `.oven` proof layer has no standalone `qrom_o2h` tactic (QROM reductions use `stat_tvd`/`reduce` strategies backed by V3 certificates).
4. **Linear quantum no-cloning:** `Qubit` and `QReg` variables are linearly typed; cloning or double-measuring a quantum register is rejected at compile time with `E_TYPE_LINEAR_USE_AFTER_MOVE`.

#### Example: NIST FIPS 203 ML-KEM-768 in QROM

```oven
level L3
import std.assump.MLWE

functionality F_PQ_KEM:
  parties: Initiator, Responder
  on input(Initiator, Start(sid)):
    deliver(Responder, sid)

module MLKEM768_FO_QROM(secparam lambda = 128):

  simulator Sim_PQ for MLKEM768_FO realizing F_PQ_KEM:
    output 0

  theorem mlkem768_fo_ind_cca_qrom
    assuming MLWE(768)
    threat   malicious static (QPT) in QROM(H_fo)
    claim:   MLKEM768_FO realizes F_PQ_KEM
    bound:   Adv(MLWE(768))
  proof:
    case honest(Initiator, Responder):
      by egg (bijective_reparam)

    case corrupt(Initiator) using Sim_PQ:
      Real(MLKEM768_FO)
        ~> Ideal(Sim_PQ) by reduce MLWE(768) using Red_MLKEM768_FO_QROM | loss: Adv(MLWE(768))

    check_bound max(case corrupt(Initiator)) <= claimed_bound

  refine mlkem768_fo_ind_cca_qrom:
    profile: lambda = 128, metric = br-fixed
    target:  quantum 128 bits
    params:  n = 256, k = 3, q = 3329, eta = 2
```

Run with `oven bake mlkem768_fo.oven --level L3 --quantum --target-bits 128` to check both QROM hygiene and Core-SVP quantum bit-security.

---

### 3.6 Symbolic / Dolev-Yao Protocol Proofs (Horn Clauses & Multiset Rewriting)

For unbounded-session secrecy, authentication, injective agreement, and replay properties in the Dolev-Yao model, `proofoven-engines` invokes **Tamarin `1.12.0` + Maude `3.5.1`** (primary `REFERENCE` default) and **ProVerif `2.05`** (secondary `REFERENCE` cross-check) as optional GPL subprocess-isolated external binaries whenever installed — with O12 vacuity, duality, and symmetry guards and no silent fallback if missing. Pure-Rust Horn-Clause + Stateful Multiset Rewriting (`proofoven-cryptanalysis::symbolic_msr`) runs explicitly as **`EXPERIMENTAL` (`--engine native`) / `SHADOW`** telemetry rather than a default reference oracle:

- **Equational theories:** Diffie-Hellman commutativity, XOR cancellation, symmetric/asymmetric encryption and signing, and bilinear pairings.
- **Properties checked:** Term secrecy (attacker cannot derive a secret key or session key), injective agreement (every responder accept matches a unique initiator session), replay/reflection resistance, and stateful linear-fact consumption (e.g., one-time nonces and key ratchets).
- **How to run:** `oven attack protocol.oven --pillar proto` (and automatically executed inside `oven bake` as Stage 2 falsification). Any discovered attack trace is re-executed and reported as **`🔥 BURNT`**.

---

### 3.7 Symmetric Provable Resistance (Active S-Box Bounds & LRAT Certificates)

For block ciphers, permutations, and sponge primitives, security proofs rely on bounding differential and linear trail probabilities rather than algebraic group reductions:

- **S-box & permutation tables:** `oven attack cipher.oven --target MySBox --pillar sym` computes exact DDT, LAT, and BCT tables and flags weak differential uniformity (`W_SYM_WEAK_SBOX`).
- **Certified active S-box lower bounds:** `oven attack cipher.oven --pillar sym --certify-lrat` uses bundled `HiGHS` (MILP) and `CaDiCaL` (SAT) to prove a minimum number of active S-boxes across `R` rounds and emits an **LRAT UNSAT proof** independently checked by `ProofOven.Kernel.Lrat` (`CERT-LRAT`).

See [06. Cryptanalysis & Benchmarking](06-cryptanalysis-and-bench.md) for runnable symmetric trail commands.

---

### 3.8 H-Coefficient Proofs (`by h_coeff`)

Patarin's H-Coefficient technique bounds the distinguishing advantage between a real construction and an ideal primitive by partitioning transcripts into bad (`Pr_Ideal[Bad] <= eps2`) and good (`Pr_Real[tau] / Pr_Ideal[tau] >= 1 - eps1`) sets, yielding `Adv <= eps1 + eps2`. It is backed by `ProofOven.Kernel.HCoeff` (`lean/ProofOven/Kernel/HCoeff.lean`).

```oven
level L3

theorem even_mansour_hcoeff_l3
  claim: Real_EM ~= Ideal_PRP
  bound: 2 * q_e * q_p / 2^256
proof:
  Real_EM ~> Ideal_PRP by h_coeff (bad: 2 * q_e * q_p / 2^256, ratio: 0) | loss: 2 * q_e * q_p / 2^256
```

`oven bake` rejects missing bad-transcript bounds (`E_HCOEFF_MISSING_BAD_BOUND`), negative bounds (`E_HCOEFF_INVALID_BOUND`), and flags vacuous `eps1 + eps2 >= 1` bounds as `⚠ BURNT (WEAK)` (`W_HCOEFF_VACUOUS_BOUND`). See `tests/phase06/p65_paradigms/even_mansour_hcoeff.oven`.

---

### 3.9 Indifferentiability Proofs (`indiff`)

Maurer-Renner-Holenstein indifferentiability (`claim: C(P) indiff IdealRO using Sim`) models constructions where the distinguisher queries both the outer construction `C` and the underlying ideal primitive `P`. It is backed by `ProofOven.Kernel.Indiff` (`lean/ProofOven/Kernel/Indiff.lean`).

```oven
level L3

theorem sponge_keccak_indiff_l3
  claim: Sponge(P) indiff IdealRO using Sim_Sponge
  bound: q^2 / 2^256
proof:
  Sponge(P) ~> IdealRO by indiff (Sim_Sponge, c = 256, q = 1024) | loss: q^2 / 2^256
```

`oven bake` enforces simulator presence (`E_INDIFF_MISSING_SIMULATOR`), simulator secret isolation, strictly positive indifferentiability loss (`E_INDIFF_INVALID_LOSS`), and rejects plain un-chopped Merkle-Damgard constructions vulnerable to length-extension attacks (`E_INDIFF_LENGTH_EXTENSION`). See `tests/phase06/p65_paradigms/sponge_keccak_indiff.oven` and `md_unchopped_indiff_broken.oven`.

---

### 3.10 Algebraic & Generic Group Model Proofs (`in AGM(G)`, `in GGM(G)`)

For pairing SNARKs, polynomial commitments (KZG), and algebraic reductions where adversaries must supply linear representations of group outputs, annotate the theorem threat with `in AGM(G)` or `in GGM(G)` and discharge extraction via `by agm` or `by ggm` (backed by `ProofOven.Kernel.Agm`, `lean/ProofOven/Kernel/Agm.lean`):

```oven
level L3

theorem kzg_eval_binding_agm_l3
  assuming q_SDH(G)
  threat malicious (PPT) in AGM(G)
  claim: Real_KZG ~= Ideal_KZG
  bound: d / 2^256 + Adv(q_SDH(G))
proof:
  Real_KZG ~> Ideal_KZG by agm (q_SDH(G), bits = 256, deg = 16) | loss: d / 2^256 + Adv(q_SDH(G))
```

**Built-in soundness guardrails:**
- Invoking `by agm` or `by ggm` without `in AGM(G)` / `in GGM(G)` in the theorem `threat` fails with `E_PROVER_AGM_REQUIRES_MODEL`.
- Combining `in AGM(G)` or `in GGM(G)` with `QPT` or `--quantum` fails immediately with `E_ADEQ_QUANTUM_BROKEN_ASSUMP`, since algebraic/generic group models do not protect against Shor's algorithm. See `tests/phase06/p65_paradigms/kzg_eval_agm.oven`.

---

### 3.11 Symbolic Observational & Trace Equivalence (`oven attack --pillar equiv`)

For privacy properties that cannot be stated as single-trace secrecy, such as RFID unlinkability, mixnet vote privacy, PSI-CA element hiding, or strong secrecy, annotate a `.oven` `protocol` with `diff(left_expr, right_expr)` bi-terms and run `oven attack <file.oven> --pillar equiv`:

```oven
level L1

protocol RFID_Unlinkability_Secure:
  round 1:
    Reader:
      n_reader <-$ Z_q
    Reader -> Tag: n_reader

    Tag:
      id1 <-$ Z_q
      id2 <-$ Z_q
      k1 <-$ Z_q
      k2 <-$ Z_q
      n_tag1 <-$ Z_q
      n_tag2 <-$ Z_q
      ct1 = senc((id1, n_reader, n_tag1), k1)
      ct2 = senc((diff(id1, id2), n_reader, n_tag2), diff(k1, k2))
    Tag -> Reader: (n_tag1, ct1, n_tag2, ct2)
```

The clean-room pure-Rust equivalence engine (`proofoven-cryptanalysis::trace_equiv`, also exposed via `proofoven-wasm::trace_equiv`) applies Dolev-Yao equational normalization (DH, XOR, encryption, signatures, hashes, pairings) with provably sound Partial-Order Reduction and independently re-executes every distinguishing witness. See `tests/phase06/p62_trace_equiv/rfid_unlinkability_secure.oven` and `rfid_unlinkability_broken.oven`.

---

## 4. Model Adequacy Gates 1–6 (Anti-Shortcut Engine)

Before proof search or Lean 4 certification runs, `oven bake` enforces **six mandatory Model Adequacy Gates** so proofs cannot prove the wrong theorem (see [Diagnostics Reference](../reference/diagnostics.md) and [Case Study: Multi-Round PSI-CA](../reference/case-study-psi-ca.md)):

| Gate | Name | What It Prevents | Diagnostic Code |
| :---: | :--- | :--- | :--- |
| **Gate 1** | **Stateful / Multi-Round Fidelity** | Collapsing a stateful multi-round reactive functionality `F` into a single-round stateless IND game | `E_ADEQ_STATEFUL_COLLAPSE` |
| **Gate 2** | **Protocol-to-Experiment Identity** | Hand-copying a simplified `Pi_toy` (dropping `zkpVfy`, domain tags, or checks) into the security experiment; enforces identical `BLAKE3(TypedIR)` digest | `E_ADEQ_PROTOCOL_IDENTITY_MISMATCH` |
| **Gate 3** | **Primitive Capability & Oracle Hygiene** | Using `Soundness` when `Sim` calls `Extract` (`KnowledgeSoundness`), using classical `ROM` under `QPT`, inspecting `RO.query_list` in `QROM`, or colliding domain tags | `E_ADEQ_WEAK_PRIMITIVE`, `E_ADEQ_QUANTUM_RO_MISMATCH`, `E_ADEQ_QROM_CLASSICAL_INSPECT`, `E_ADEQ_DOMAIN_SEP_COLLISION` |
| **Gate 4** | **Simulator Isolation & Assumption Cone** | Simulator reading honest private inputs/randomness, undeclared transitive assumptions, or quantum-broken assumptions (`DDH`/`RSA`) under PQ threat without a hybrid `\|` combiner | `E_ADEQ_SIM_ISOLATION_VIOLATION`, `E_ADEQ_UNDECLARED_ASSUMPTION`, `E_ADEQ_QUANTUM_BROKEN_ASSUMP` |
| **Gate 5** | **Non-Vacuity & Completeness** | Trivially secure protocols that always abort (`abort`) or never deliver valid `F` outputs in honest execution; also checks termination of Las Vegas loops at L3 | `E_ADEQ_VACUOUS_PROTOCOL`, `E_LEAN_TERMINATION_UNPROVED` |
| **Gate 6** | **Cohort Thresholds & Mobile Corruption** | Declaring a `cohort` corruption `threshold >= size`, or declaring a `Mobile(...)` adversary threat without a proactive `on_heal(...):` epoch-refresh hook (and warns when `on_heal` performs no fresh randomness or resharing) | `E_COHORT_THRESHOLD_EXCEEDS_SIZE`, `E_ADEQ_MOBILE_MISSING_ON_HEAL`, `W_MOBILE_ON_HEAL_NO_REFRESH` |

---

## 5. `oven bake` Verdicts & Exit Codes

Every `oven bake` invocation terminates in one of eight deterministic verdicts (consistent across terminal cards, `--format json`, `--format sarif`, and CI exit codes):

| Verdict | Badge | Formal Meaning | Exit Code |
| :--- | :--- | :--- | :---: |
| **`BAKED`** | `✓ BAKED` | **V3 Semantic Core Certificate (5 V3 Kernels):** Every theorem carries a verified `schema_version: 3` certificate (`ind_cpa_ddh`, `euf_cma`, `simulation`, `hybrid_kem_dem`, or `"correctness"` for `CoreV3Correct` / `scheme_correct`) with its `core_blake3` / `sim_blake3` digest bound to the lowered `CoreV3` programs from the user's `.oven` AST, pre-filtered in pure-Rust `proofoven-certcheck` and verified in live Lean 4 (`CoreV3`, `CoreV3Mac`, `CoreV3Sim`, `CoreV3Hybrid`, or `CoreV3Correct`, `[propext, Quot.sound]` only, zero `sorry`, zero Mathlib) when `--certify-lean` / `--certify-both` is passed, zero `admit`, Gate 5 non-vacuity, and `lambda_prov >= target` | `0` |
| **`PROOFED`** | `◌ PROOFED` | **Structurally Clean, Not V3-Certified:** Best verdict for structurally clean `L0`-`L2` runs and legacy V1/V2 `L3` runs without V3 semantic certificates. No attack, broken hop, unchecked tactic, or adequacy failure was found | `0` (`2` with `--strict`) |
| **`NO CLAIMS`** | `○ NO CLAIMS` | **No Security Claims Declared:** File compiles without errors, but declares no security claims (theorem/lemma claims, protocols with explicit security headers, `zk_tx` contracts, or explicit `claim: S is N` notion claims). Emits `W_BAKE_NO_CLAIMS`. `oven bake` never awards vacuous `PROOFED`/`BAKED` or claimless `BURNT` | `0` (`2` with `--strict`) |
| **`PAR-BAKED`** | `◐ PAR-BAKED` | **Valid L2 Outline:** Adequacy Gates 1-6 passed, checked hops & exact rational bound algebra valid, zero attacks found, but `>= 1` open `admit` or unchecked tactic (`W_PROVER_UNCHECKED_TACTIC`) remains | `0` (`2` with `--strict`) |
| **`UNDERBAKED`** | `◔ UNDERBAKED` | **Inadequate Model, Unchecked Tactic at L3, or Budget Exhausted:** Blocked by Adequacy Gates 1-6, unchecked tactics at `L3` (`E_PROVER_UNCHECKED_TACTIC`), missing assumption, invalid threat (`E_THREAT_INVALID`), or solver budget timeout (`Inconclusive`) | `3` |
| **`BURNT (WEAK)`** | `⚠ BURNT (WEAK)` | **Weak / Marginal Bit-Security:** Proof is valid, but concrete classical or quantum `lambda_prov < target` (e.g., under-sized parameters or non-tight `q_H`/`delta`/forking tightness collapse) | `4` |
| **`BURNT`** | `🔥 BURNT` | **Broken Claim or Falsified Reduction:** Claim-matched independently re-executed `AttackWitness`, `ReductionFalsifier` counterexample (e.g., invalid `1/4` guessing reduction), failing reduction hop, or Lean kernel rejection | `5` |
| **`RAW`** | `✗ RAW` | **Compilation / Static Typing Error:** Syntax error, type mismatch, linear qubit cloning, constant-time violation, or `E_PROOF_IMPURE_IO` | `1` |

When a protocol or claim is **`BURNT`** or **`UNDERBAKED`**, `oven bake` prints a **Burnt Forensics** report showing the exact failing game-hop edge, the root cause (capability gap, secret escape, falsified inequality, or attack witness), a one-line `oven trace ... --tui` replay command, and a concrete repair recipe.

### 5.3 Fail-Closed Prover Semantics (Spec 15 F1-F6 & Slices 1-4)

Spec 15 enforces six fail-closed invariants across `proofoven-ir`, `proofoven-prover`, and `oven bake` so unproven steps are never silently certified:

1. **`✓ BAKED` reserved for V3 semantic certificates (F1):** Theorems lowered into the 5 V3 semantic Core kernels (`CoreV3` ElGamal/DDH `ind_cpa_ddh`, `CoreV3Mac` PRF-MAC `euf_cma`, `CoreV3Sim` isolated-simulator `simulation`, `CoreV3Hybrid` functor `hybrid_kem_dem`, and `CoreV3Correct` scheme round-trip `"correctness"` / `scheme_correct`) emit `schema_version: 3` certificates and earn **`✓ BAKED`** once verified by `proofoven-certcheck` (fast pre-filter) and live Lean 4 under `--certify-lean` / `--certify-both` (required for Lean-kernel trust). Structurally clean `L3` proofs outside these 5 kernels return **`◌ PROOFED`** with `uncertified_reason`.
2. **Effectful game lowering (F2):** `game_lower` treats adversary calls, oracle calls, and randomized sampling as observable effects, prohibiting common subexpression elimination, reordering, or dead-code elimination across them.
3. **Unchecked tactics fail closed as `admit`-equivalent (F3):** Tactics outside the certified Core rules (forking/rewinding, QROM, adaptive corruption, UC concurrency, lattice-specific or general statistical/`renyi` rules, `h_coeff`, `indiff`, `agm`/`ggm`, generic `hybrid`, general `bad_event` couplings outside Slice 2, `sim_synth`, hinted `egg`, opaque `reduce`, and `realizes`/`indiff` claims without a verified Slice 3 simulator certificate) emit **`E_PROVER_UNCHECKED_TACTIC`** (`◔ UNDERBAKED`) at `L3` and **`W_PROVER_UNCHECKED_TACTIC`** (`◐ PAR-BAKED`) at `L2`.
4. **Unlinked game theorems flagged explicitly (F4):** Free-standing `theorem` declarations over abstract `game` blocks that are not linked to a declared `scheme` or `protocol` emit **`W_PROVER_UNLINKED_GAMES`** so reviewers can see immediately that the games are standalone.
5. **Structured `threat` grammar & corruption coverage (F5, F6):** `threat` clauses on `protocol`, `theorem`, and `lemma` declarations are validated against a closed structured grammar covering corruption modes (`semi-honest`, `malicious`, `covert`, `byzantine`, `mobile`, `chosen-plaintext`, `chosen-ciphertext`, `chosen-message`, etc.), adaptivity (`static`, `adaptive`, `mobile`), adversary class (`PPT`, `QPT`, `unbounded`), thresholds, idealized models (`in ROM(...)`, `QROM(...)`, `AGM(...)`, `GGM(...)`), and optional quoted `label "..."` notes. Unknown, misspelled, malformed, or contradictory tokens fail with **`E_THREAT_INVALID`** (with did-you-mean hints), and required corruption cases are derived directly from the parsed threat.
6. **Full `--level L3` enforcement & exact rational bound algebra (F6, `PRF-04`, `PRF-19`):** Passing `--level L3` enforces the full `L3` rule set even on `L0`-`L2` source files. Advantage bounds and `check_bound` checks are evaluated using exact arbitrary-precision rational polynomial algebra (`ExactRat` / `BoundPoly`) rather than floating-point approximation or string comparison.

### 5.1 Claim-Gated `BURNT` Rule

`oven bake` evaluates security strictly relative to declared claims. Plain cipher or helper files that declare no theorem/lemma claims, no `protocol` with explicit security headers, no `zk_tx` contract, and no explicit `claim: S is N` scheme notion return **`○ NO CLAIMS`** (`OvenVerdict::NoClaims`, exit `0` non-strict / `2` with `--strict`) with `W_BAKE_NO_CLAIMS`:

- **No vacuous passes and no claimless burns:** If a file has no security claim, `oven bake` never reports `PROOFED`, `BAKED`, or `BURNT`. If the bounded falsifier discovers an attack on an unclaimed function, `oven bake` emits `W_UNCLAIMED_ATTACK_FOUND` and leaves the verdict at `○ NO CLAIMS` (use `oven attack` to run claimless cryptanalysis directly). In particular, `scheme S is <Kind>:` alone states no security notion, and a bare `protocol P:` without `threat`, `realizes`, `assuming`, or `requires` is an executable message flow rather than a security claim.
- **Threat-model and bound gating:** A verified `AttackWitness` burns a declared claim (`🔥 BURNT`) only when both conditions hold:
  1. The witness's `goal` and `access_model` fit within the claim's threat model (`KeyRecovery => MessageRecovery => Distinguisher`, while stronger oracle models such as `ChosenCiphertext` cannot refute a CPA-only or passive claim).
  2. Its measured `observed_advantage` strictly exceeds the claim's declared `bound:`.
- **Out-of-model attacks warn instead of burning:** When a verified attack requires a stronger access model than the stated claim (for example, the 3-query Luby-Rackoff CCA distinguisher `BRK-21-CCA` on 3-round Feistel evaluated against a CPA-only `PRP` claim), `oven bake` emits **`W_ATTACK_OUTSIDE_THREAT_MODEL`** instead of burning the claim.
- **Property-dependent legacy hash burning:** Legacy hashes (`MD5`, `SHA1`, `CRC32`) escalate to `E_BROKEN_PRIMITIVE` (`🔥 BURNT`) when used in a security-critical role such as commitments, signatures, MACs, or theorems `assuming CRHF`/`ROM`/`PRF`. When used only in a non-critical context such as public AAD, they emit `W_BROKEN_PRIMITIVE` instead unless `--strict` is enabled.

### 5.2 Scheme Kinds, Correctness & Explicit Security Notions

`scheme S is <Kind>:` declares the scheme kind contract and enables the generated round-trip correctness property (`decrypt(encrypt(...)) == ...`) run by `oven test` and included in `oven bake` at `L1`+. It does not state a security claim. A scheme that fails the contract check still fails `oven bake` with `E_SCHEME_ROUNDTRIP_FAILED` (`🔥 BURNT`); that is a correctness contract, not a security notion claim. A scheme that only has `is <Kind>` and no explicit claim returns `○ NO CLAIMS` plus `W_UNCLAIMED_ATTACK_FOUND` when an attack exists (run `oven attack` for claimless cryptanalysis).

To state a scheme security notion, write a theorem with `claim: S is N`:

```oven
level L1
import std.notions.IND_CPA

module ShiftDemo:
  scheme ShiftCipher is SymEnc:
    fn encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]:
      return [ (c + k) % 26 | c in pt ]
    fn decrypt(ct: Z_26[*], k: Z_26) -> Z_26[*]:
      return [ (c + 26 - (k % 26)) % 26 | c in ct ]

  theorem shift_ind_cpa_false
    threat chosen-plaintext adversary (PPT)
    claim: ShiftCipher is IND_CPA
    bound: 0
  proof:
    by admit("open: BRK-19 refutes IND-CPA")
```

Strict resolution rules:

- Every notion name `N` in `claim: S is N` is resolved against the `std.notions` registry and `game` declarations in scope. An unknown notion is rejected with `E_PROVER_UNKNOWN_NOTION` (`◔ UNDERBAKED`) naming the notion and suggesting close matches. Registered `std.notions` entries are `IND_CPA`, `Sym_IND_CPA`, `IND_CCA2`, `OW_CPA`, `EUF_CMA`, `sUF_CMA`, `PRF`, `PRP`, `SPRP`, `CR`, `KEM_IND_CPA`, `KEM_IND_CCA`, `Hiding`, and `Binding`.
- The scheme name `S` in `claim: S is N` must resolve to a declared `scheme` in scope. An unknown scheme is rejected with `E_PROVER_UNBOUND_GAME` (`◔ UNDERBAKED`).
- A `protocol` declaration contributes a security claim only when it has at least one explicit security header (`threat`, `realizes`, `assuming`, or `requires`). A bare `protocol P:` without headers and without a referencing theorem returns `○ NO CLAIMS` plus `W_UNCLAIMED_ATTACK_FOUND`.
- Witness-to-notion claim gating uses an explicit table. `BRK-19` and `BRK-20` (classical key recovery) refute confidentiality notions, `PRP`, `SPRP`, `PRF`, `EUF_CMA`, and `sUF_CMA`. `BRK-21` and `BRK-ECB` (CPA distinguishers) refute `PRP`, `SPRP`, `PRF`, and IND-CPA/IND-CCA confidentiality notions; `BRK-25` (executed two-time pad / additive-mask reuse) refutes confidentiality notions and is emitted for functions or games flagged by the static freshness pass. `BRK-21-CCA` (the 3-query Luby-Rackoff chosen-ciphertext distinguisher) refutes `SPRP` and CCA confidentiality notions, but not `PRP`. Witnesses outside the notion's model are reported as `W_ATTACK_OUTSIDE_THREAT_MODEL`.

`BlockCipher` supports both `PRP` (forward oracle only) and `SPRP` (forward and inverse oracles). A 3-round Feistel network burns via `BRK-21-CCA` under `claim: F3 is SPRP`, while `claim: F3 is PRP` does not burn from that witness and reports `W_ATTACK_OUTSIDE_THREAT_MODEL`. `PRP` and `SPRP` are notions, not kinds, so `scheme X is PRP:` is rejected with `E_SCHEME_UNKNOWN_KIND`.

```oven
fn f_round(x: Bits(64), rk: Bits(64)) -> Bits(64):
  return x xor rk

scheme F3 is BlockCipher:
  fn encrypt(block: (Bits(64), Bits(64)), rkeys: Bits(64)[3]) -> (Bits(64), Bits(64)):
    (l, r) = block
    for i in 0..3:
      (l, r) = (r, l xor f_round(r, rkeys[i]))
    return (l, r)
  fn decrypt(ct: (Bits(64), Bits(64)), rkeys: Bits(64)[3]) -> (Bits(64), Bits(64)):
    (l, r) = ct
    for step in 0..3:
      i = 2 - step
      (l, r) = (r xor f_round(l, rkeys[i]), l)
    return (l, r)

// Burns via BRK-21-CCA:
theorem f3_sprp
  threat chosen-ciphertext adversary (CCA, PPT)
  claim: F3 is SPRP
  bound: 0
proof:
  by admit("open: CCA distinguisher refutes SPRP")
```

Explicit notion claims use the `is` syntax inside `theorem` declarations, such as `claim: MyElGamal is IND_CPA`, `claim: PrfMac is EUF_CMA`, or `claim: HybridPKE is IND_CPA`. Scheme-typed functor declarations such as `scheme HybridPKE(K: KEM, D: SymEnc) is PKE:` compose generic building blocks, can be instantiated with concrete schemes (`HybridPKE(MLKEM, AES_GCM)`) for execution and testing (with arity validated by `E_SCHEME_FUNCTOR_ARITY`), and are certified generically over all lawful `KEM` and `SymEnc` components in Slice 4 (`CoreV3Hybrid`).

An untyped `scheme Name:` without a kind (and without any other theorem, protocol security header, or `zk_tx` contract) also yields `○ NO CLAIMS` under `oven bake`.

---

## 6. `Owl`-Style Info-Flow Pre-Pass & Lean 4 Certifying Core

### 6.1 Fast `Owl`-Style Information-Flow Pre-Pass (`E_INFOFLOW_SECRET_LEAK`)

Before invoking heavy game-hop rewrites or Lean 4 certification, `oven bake` runs a fast static security-label pre-pass modeled on `Owl` (tracking `Secret`, `Public`, and `Declassified` labels across protocol state, transcripts, and `send`/`output` channels). Any un-blinded or un-declassified secret flowing to a public channel or adversary-observable output is rejected immediately with **`E_INFOFLOW_SECRET_LEAK`**, along with the taint path and a `declassify(...)` or blinding hint.

### 6.2 Lean 4 Kernel, 153-Rule Rewrite Soundness & Ecosystem Bridges

ProofOven's pure-`Init`, zero-`sorry` Lean 4 kernel (`lean/ProofOven/`) ships with zero Mathlib build dependency (**878 audited theorems**) and is audited by `oven audit-axioms --lean-root lean`, the **22/22 soundness mutant suite** (`oven mutate --suite soundness`), and the **12/12 `O6` verifier self-mutation gate**:

- **`ProofOven.Metatheory.RewriteSoundness`** ([`lean/ProofOven/Metatheory/RewriteSoundness.lean`](https://github.com/Greenstan/ProofOven/blob/main/lean/ProofOven/Metatheory/RewriteSoundness.lean)): **153/153 Lean-verified rewrite rules** (1-to-1 bijection between `proofoven-rewrite` and Lean 4 soundness lemmas, including width-checked `Bits(n)`/`Zq` OTP and masking rules), **0 `sorry`**, and **0 custom axioms** audited clean under `oven audit-axioms` (only `propext`, `Classical.choice`, and `Quot.sound`), with fast E-graph equality saturation.
- **`ProofOven.Kernel.CryptoExpr`** ([`lean/ProofOven/Kernel/CryptoExpr.lean`](https://github.com/Greenstan/ProofOven/blob/main/lean/ProofOven/Kernel/CryptoExpr.lean)): Zero-TCB deep-embedded `CryptoExpr` syntax and certified trace replayer discharging direct `.oven` game-AST lowering (`by canonicalize` / `by egg`) inside the Lean kernel without trusting Rust e-graph strings.
- **`ProofOven.Kernel.PRHL`** ([`lean/ProofOven/Kernel/PRHL.lean`](https://github.com/Greenstan/ProofOven/blob/main/lean/ProofOven/Kernel/PRHL.lean)): pRHL coupling combinators over `FinSPMF` discrete sub-distributions (`Coupling`, `prhl_refl`, `prhl_symm`, `prhl_trans`, `prhl_seq`, `prhl_bijection`, `prhl_identical_until_bad`, `prhl_frame`), Clutch-style presampling tapes (`PresampleTape`, `prhl_presample_ro_swap`, `prhl_presample_reprogram_disjoint`), and bounded/coinductive rejection sampling with NIST FIPS 203 `SampleNTT` almost-sure termination (`RejectSample`, `sample_ntt_almost_sure_bound`, `fips203_sample_ntt_params_valid`).
- **`ProofOven.Kernel.HCoeff`**, **`ProofOven.Kernel.Indiff`**, and **`ProofOven.Kernel.Agm`**: Pure-`Init` Tier-A kernel modules formalizing Patarin's H-Coefficient theorem (`HCoeff.lean`), Maurer-Renner-Holenstein indifferentiability composition (`Indiff.lean`), and Algebraic/Generic Group Model extraction & Schwartz-Zippel bounds (`Agm.lean`).
- **`ProofOven.Kernel.HopProof` (Structured Certificate Hop Evidence)** ([`lean/ProofOven/Kernel/HopProof.lean`](https://github.com/Greenstan/ProofOven/blob/main/lean/ProofOven/Kernel/HopProof.lean)): Pure-`Init` Tier-A mechanized certificate verifier (`checkHopChain`, `hop_chain_bound_sound`) checking exact rational + symbolic bound dominance (`RatBound`) and deep-embedded `CryptoStep` traces against the 153-rule manifest. Every non-rewrite hop carries a typed `HopEvidence` payload validated by `HopEvidence.isValidFor`:
  - **`BadEventEvidence`:** records `badFlag`, `identicalOutside`, and exact `prBadBound <= hopLoss` for identical-until-bad couplings.
  - **`StatisticalEvidence`:** records a machine-checkable `StatMethod` (`totalVariation`, `leftoverHashLemma`, `schwartzZippel`, `birthdayBound`, `lagrangeInterp`, `smearing`, or `custom`), `detail`, and `distanceMax <= hopLoss`.
  - **`ReductionEvidence`:** records `assumptionName`, `adversaryName`, positive `advantageFactor`, `reductionLossTerm <= hopLoss`, and paired `real_endpoint_trace` / `ideal_endpoint_trace` `CryptoExpr` rewrite proofs replayed independently by both `proofoven-certcheck` and Lean 4.
  - **`QromO2hEvidence`:** records `O2hVariant` (`standardO2h`, `semiClassicalO2h`, `doubleSidedO2h`, `measureAndReprogram`), `queryCount > 0`, `detail`, and `extractBound <= hopLoss`.
- **`ProofOven.Kernel.AsyncUC` (Tier-A Re-Entrant Asynchronous UC)** ([`lean/ProofOven/Kernel/AsyncUC.lean`](https://github.com/Greenstan/ProofOven/blob/main/lean/ProofOven/Kernel/AsyncUC.lean)): Pure-`Init` Tier-A kernel module with **24 theorems**, **0 `sorry`**, and **0 custom axioms** proving reflexivity, transitivity, Canetti's dummy-adversary equivalence, Universal Composition (`eps1 + eps2`), and `m`-session concurrent hybrid composition (`m * eps`).
- **`ProofOven.Kernel.TreeForking`** ([`lean/ProofOven/Kernel/TreeForking.lean`](https://github.com/Greenstan/ProofOven/blob/main/lean/ProofOven/Kernel/TreeForking.lean)): General forking and multi-way tree-forking extraction lemmas (AFK21 / BN06) for Fiat-Shamir Sigma protocols, multi-signatures, and Bulletproofs.
- **`ProofOven.DensitySem` (Layer-2 Finite-Dimensional Density-Operator Semantics, Isolated Tier-B)** ([`lean/ProofOven/DensitySem.lean`](https://github.com/Greenstan/ProofOven/blob/main/lean/ProofOven/DensitySem.lean)): Strictly isolated from `ProofOven.Kernel` (zero Mathlib imports), proving **97 theorems** with **0 `sorry`** and **0 custom axioms**. Discharges **Semi-Classical O2H (`sc_o2h_density_sound`)**, **Unruh O2H (`unruh_o2h_density_sound`)**, Fujisaki-Okamoto KEM IND-CCA (`fo_kem_cca_density_discharge`), and the finite-key **BB84 composable trace-distance bound (`bb84_composable_trace_dist_bound`)**.
- **`ProofOven.Quantum` (Isolated Tier-B)** ([`lean/ProofOven/Quantum.lean`](https://github.com/Greenstan/ProofOven/blob/main/lean/ProofOven/Quantum.lean)): Discrete `QReg n` linear registers, Layer-1 QROM O2H named hypotheses (`QromSemiclassicalO2HBound`, `QromUnruhO2HBound` — explicit assumptions supplied by callers, not global axioms), FO implicit-rejection KEM bounds, and well-founded induction for Nova / IVC recursive folding soundness (`ivc_folding_inductive_sound`), with **0 `sorry`** and **0 custom axioms**. `oven audit-axioms` scans every `ProofOven` module (Kernel, Metatheory, Measure, Quantum, DensitySem, Interop) and reports any declared custom axiom.
- **`ProofOven.Measure` (Isolated Tier-B)** ([`lean/ProofOven/Measure.lean`](https://github.com/Greenstan/ProofOven/blob/main/lean/ProofOven/Measure.lean)): Strictly isolated measure-theoretic library supporting Differential Privacy composition and CKKS approximate-arithmetic noise bounds.
- **`ProofOven.Interop.EcosystemBridges`** ([`lean/ProofOven/Interop/EcosystemBridges.lean`](https://github.com/Greenstan/ProofOven/blob/main/lean/ProofOven/Interop/EcosystemBridges.lean)): Zero-`sorry` bridges to **`VCVio`** (`OracleCompBridge`), **`SampCert`** (`DiscreteGaussBound`), **`CompPoly`** (`PolyEvalBridge`), and **`ArkLib`** (`R1csSoundnessBridge`).
- **Pure-Rust `proofoven-solver` & Bundled Backends:** Built-in Tier-0 theories covering **`QF_BV`**, **`QF_LRA`**, **`QF_UFLIA`**, and **`QF_FF`**, paired with bundled permissive **`CaDiCaL`** (SAT/LRAT) and **`HiGHS`** (MILP/LP).

### 6.3 `ProofCertificateV2` (`GameIr` + Replayable Kernel-Checked Hops)

`ProofCertificateV2` (`schema_version: 2`, enabled with `--cert-v2`) removes the V1 fields that relied on prover-supplied labels or booleans (`identical_outside`, `sim_isolated`, free-text statistical `detail`, and name-only reductions). Instead, every game endpoint in the certificate is embedded as a typed stateful `GameIr` program whose meaning is defined by `FinSPMF` denotational semantics in `ProofOven.Kernel.GameIr` and `ProofOven.Kernel.HopProofV2` (mirrored 1-to-1 in `proofoven-certcheck::{game_ir, hop_v2, cert_v2}`).

#### Deep-Embedded `GameIr` AST

Each game in `ProofCertificateV2::games` declares its parameter list, `private_state` variables, and imperative statement list drawn from 8 `GameStmt` constructors:

- `Assign` (`var = expr`): pure deterministic assignment over `CryptoExpr`
- `Sample` (`var <-$ domain`): uniform random draw over a finite non-empty `Domain` (`Bits`, `Fin`, `Group`, or `Named`)
- `If`: conditional branching on a `CryptoExpr` predicate
- `Loop`: bounded indexed loop (`bound_expr`, `bound_val`, `idx_var`, `body`)
- `OracleCall`: invocation of a named oracle or sub-game with argument expressions
- `AdvCall`: adversary call carrying explicit `read_state` and `write_state` access sets
- `SetFlag`: strictly monotonic bad-event flag setter (`false -> true` only)
- `Return`: final game output expression

#### 8 Kernel-Replayed pRHL Steps (`PrhlStep`)

Program-equivalence hops and reduction endpoints are checked by replaying an explicit sequence of `PrhlStep` transformations on the `GameIr` AST inside both `proofoven-certcheck` and the Lean 4 kernel:

1. **`AlphaRename`**: capture-avoiding renaming of a local variable across a game
2. **`DeadAssignElim`**: elimination of a pure assignment whose target variable is never read
3. **`SwapIndependent`**: commutation of two adjacent statements with disjoint read/write variable sets
4. **`BijectiveSample`**: change of variables on a uniform `Sample`, accompanied by `fwd_expr`, `inv_expr`, and kernel-replayed `CryptoExprStep` proofs of both round-trip identities
5. **`ExprRewriteAt`**: targeted `CryptoExpr` rewriting at a specific statement index using the 153-rule Lean-verified manifest
6. **`InlineCall`**: capture-avoiding inlining of a callee `GameIr` into an `OracleCall` site
7. **`LoopUnroll`**: bounded unrolling of a `Loop` statement up to `MAX_LOOP_UNROLL` iterations
8. **`BranchCollapse`**: collapsing an `If` statement with a constant condition or identical branches

#### 12 Structured V2 Hop Rules (`HopEvidenceV2`)

Every hop in a V2 certificate carries one of 12 machine-checked evidence variants (no `Admit` or legacy string rewrite is representable):

| V2 Hop Rule | What the Kernel Verifies |
| :--- | :--- |
| **`ProgramEquiv`** | Zero-loss replay of `PrhlStep` transformations transforming `from_game` into `to_game` |
| **`BadEventV2`** | Structural AST check (`is_identical_until_bad`) that `from_game` and `to_game` agree outside `bad_flag` (with monotonic `SetFlag`), plus an exact rational `PrBadProof` (`UnionBound`, `BirthdayCollision`, `DomainGuess`, or `FailureEvent`) bounding `Pr[bad_flag] <= loss` |
| **`ReductionV2`** | Capture-avoiding inlining of the assumption's `Real`/`Ideal` games into `reduction_ctx`, strict private-state isolation checking that `reduction_ctx` never reads or writes `private_state`, `PrhlStep` replay proving both endpoints, and positive `advantage_factor` / bound dominance |
| **`StatisticalV2`** | Structured `StatRuleV2` derivation (`OneTimePad`, `BirthdayCollision`, `LeftoverHash`, `SchwartzZippel`, `LagrangeInterp`, or `NoiseSmearing`) checked against the game AST and exact rational `distance_bound <= loss` |
| **`HybridLiftV2`** | Single-index `template` `GameIr` with `PrhlStep` proofs matching `template[0]` to `from_game` and `template[N]` to `to_game`, nested `step_evidence` between `template[i]` and `template[i+1]`, and `N * step_loss <= loss` |
| **`QromO2hV2`** | Valid `O2hVariant` reprogramming `reprogram_var` with `query_count > 0`, valid `guess_prob`, and `extract_bound <= loss` |
| **`HCoeffV2`** | Bad-event flag checked with a structured `PrBadProof` for `bad_prob_bound`, non-vacuous `bad_prob_bound + good_ratio_deficit < 1`, and total bound `<= loss` |
| **`IndiffV2`** | Explicit `simulator_game: GameIr` checked directly on its AST so it never accesses `private_vars`, rejects un-chopped Merkle-Damgard, and checks `dist_bound <= loss` |
| **`AgmV2`** | Group/assumption declaration, `poly_degree > 0`, `field_bits >= 128`, explicit `linear_rep_vars`, PQ-hybrid check under `quantum_threat`, and `extract_bound <= loss` |
| **`TreeForkingV2`** | Valid non-empty branching `arities`, positive `query_count` and `challenge_bits`, and exact extraction bound `<= loss` |
| **`LratUnsatV2`** | Inline CNF formula and LRAT proof checked independently by the kernel LRAT verifier |
| **`LeanWitnessV2`** | Named Lean 4 theorem witness rejected by pure-Rust offline verification unless live-audited in Lean 4 (`live_verified: true`) under the allowed axiom cone |

#### Baking and Verifying V2 Certificates

```bash
# Emit and dual-verify a ProofCertificateV2 with both proofoven-certcheck and Lean 4
oven bake file.oven --level L3 --cert-v2 --certify-both --emit-cert out.cert.json

# Offline verification (auto-detects V1 vs V2 schema) with source binding and dual parity
oven verify-cert out.cert.json --source file.oven --both
```

#### Metatheory Soundness and Aeneas TCB Contract

- **Zero-`sorry` Lean 4 metatheory:** `ProofOven.Metatheory.GameIrSoundness` (`lean/ProofOven/Metatheory/GameIrSoundness.lean`) proves denotational soundness of `PrhlStep` replay, `is_identical_until_bad`, private-state isolation, and `checkHopChainV2_sound` over `FinSPMF`. `lean/ProofOven/Metatheory/AxiomAudit.lean` audits every V2 soundness theorem under the standard Lean 4 axiom set `[propext, Classical.choice, Quot.sound]` only.
- **Reproducible Aeneas TCB contract:** `ProofOven.Interop.AeneasCertCheck` (`lean/ProofOven/Interop/AeneasCertCheck.lean`) defines `CertCheckV2Refinement` and proves `refinement_soundness`, showing that any Aeneas-extracted Rust V2 checker refining `ProofCertificateV2.check` inherits full `checkHopChainV2_sound` and `Lrat.checkLrat_sound` guarantees. Run `scripts/verify_certcheck_aeneas.sh` to reproduce the Charon/Aeneas extraction and Lean 4 audit pipeline.

### 6.4 V3 Semantic Core Certification (Spec 15 Slices 1-4 & `CoreV3Correct`)

`ProofCertificateV3` (`schema_version: 3`) directly lowers user `scheme`, `reduction`, `functionality`, `protocol`, and `simulator` ASTs into pure finite-domain semantic Core programs pre-filtered identically by pure-Rust `proofoven-certcheck` and kernel-verified by live Lean 4 (`--certify-lean` / `--certify-both`). All five V3 Lean modules are pure core Lean 4 (`v4.16.0`) with zero Mathlib imports, zero `sorry`, and an audited axiom whitelist of `[propext, Quot.sound]` only (plus `Classical.choice` only where permitted across the broader metatheory).

| Kernel | Lean 4 Module | V3 Cert `kind` | Certified Target & Rules | Lean 4 Soundness Theorem |
| :--- | :--- | :--- | :--- | :--- |
| **Slice 1** | `ProofOven.Kernel.CoreV3` | `ind_cpa_ddh` | ElGamal / group `IND_CPA` from `DDH` (`by reduce DDH(G) using R`) | `checkReductionCertV3_sound` |
| **Slice 2** | `ProofOven.Kernel.CoreV3Mac` | `euf_cma` | PRF-MAC `EUF_CMA` (`by reduce PRF(F) using R` + `by bad_event` guessing bound `q_V / 2^n`, stateful query log `Q` freshness check) | `checkEufCmaCertV3_sound` |
| **Slice 3** | `ProofOven.Kernel.CoreV3Sim` | `simulation` | Isolated-simulator `P realizes F` proofs (whole-protocol transcript simulation covering that protocol's static `E_INFOFLOW_SECRET_LEAK` error rather than per-leakage-channel proofs; OTP/`F_SMT`, Shamir 2-of-3/`F_SecretShare`) | `checkSimCertV3_sound` |
| **Slice 4** | `ProofOven.Kernel.CoreV3Hybrid` | `hybrid_kem_dem` | Generic functor `scheme HybridPKE(K: KEM, D: SymEnc) is PKE` (`IND_CPA` via 2-step KEM + DEM hybrid reduction) | `checkHybridCertV3_sound` |
| **Correctness** | `ProofOven.Kernel.CoreV3Correct` | `"correctness"` (`scheme_correct`) | Scheme round-trip correctness (`decrypt(encrypt(...)) == ...`) via bounded finite evaluation or algebraic proofs | `CoreV3Correct` soundness |

**Strict `--source` binding & width checking:** Passing `--source <file.oven>` to `oven verify-cert` produces a `VerifiedSourceBinding` covering **every** theorem, scheme, level, and `admit` in the source file; recursive `hop_evidence_has_reduction` inspection rejects `CaseSplit`/`HybridLift`-wrapped unbound V1 reductions, and `Bits(n)`/`Zq` widths are checked during OTP/masking rewrites. Later tactics (forking/rewinding, QROM, adaptive corruption, UC concurrency, and lattice-specific statistical rules) remain fail-closed (`admit`-equivalent) until their V3 Core soundness kernels land.

#### Slice 2 Example: PRF-MAC `EUF_CMA` (`tests/phase11_slices234/prf_mac_euf_cma_v3.oven`)

```oven
// Spec 15 Slice 2 canonical benchmark (Gate G-S2): PRF-MAC EUF-CMA
level L3
import std.notions.EUF_CMA
import std.assump.PRF

module PrfMacDemo(secparam lambda = 128):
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

#### Slice 3 Example: Isolated-Simulator OTP Channel (`tests/phase11_slices234/otp_f_smt_sim_v3.oven`)

```oven
// Spec 15 Slice 3a canonical benchmark (Gate G-S3a): OTP Channel realizing F_SMT
level L3

module OtpSimDemo(secparam lambda = 128):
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

For multi-party threshold simulation, `tests/phase11_slices234/shamir_2of3_sim_v3.oven` applies the same `CoreV3Sim` kernel to 2-of-3 Shamir secret sharing (`shamir_linear_mask`) across all three corruption cases (`P1`, `P2`, `P3`).

#### Slice 4 Example: Generic Functor `HybridPKE(K: KEM, D: SymEnc)` (`tests/phase11_slices234/hybrid_pke_kem_dem_v3.oven`)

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
    claim: HybridPKE is IND_CPA
    bound: Adv(IND_CPA(K)) + Adv(OT_IND(D))
  proof:
    by reduce IND_CPA(K) using R_KEM
    by reduce OT_IND(D) using R_DEM

  refine hybrid_pke_ind_cpa:
    target: classical 128 bits
```

#### Baking, Verifying, and Mutating V3 Proofs

```bash
# Bake and dual-verify any Slice 1-4 specification (Rust proofoven-certcheck + live Lean 4)
oven bake tests/phase11_slices234/prf_mac_euf_cma_v3.oven --level L3 --certify-both --emit-cert prf_mac.v3.cert.json

# Independently verify the V3 certificate against source in both Rust and Lean 4
oven verify-cert prf_mac.v3.cert.json --source tests/phase11_slices234/prf_mac_euf_cma_v3.oven --both

# Run source-level cryptographic mutation testing across Slices 1-4
oven mutate --source tests/phase11_slices234/hybrid_pke_kem_dem_v3.oven --require-kill-rate 100
```

## Further Reading

- [Victor Shoup: Sequences of Games — A Tool for Taming Complexity in Security Proofs (ePrint 2004/332)](https://eprint.iacr.org/2004/332)
- [Bellare & Rogaway: Code-Based Game-Playing Proofs and the Security of Triple Encryption (ePrint 2004/331)](https://eprint.iacr.org/2004/331)
- [Yehuda Lindell: How To Simulate It — A Tutorial on the Simulation Proof Technique (ePrint 2016/046)](https://eprint.iacr.org/2016/046)
- [Ran Canetti: Universally Composable Security (ePrint 2000/067)](https://eprint.iacr.org/2000/067)
- [Brzuska et al.: State Separation for Code-Based Game-Playing Proofs (ASIACRYPT 2018 / ePrint 2018/306)](https://eprint.iacr.org/2018/306)
- [Willsey et al.: egg — Fast and Extensible Equality Saturation (POPL 2021)](https://egraphs-good.github.io/)
- [Gancher et al.: Owl — Compositional Verification of Security Protocols via an Information-Flow Type System (IEEE S&P 2023)](https://github.com/secure-foundations/owl)
- [Lean 4 Theorem Prover](https://lean-lang.org/)

Next: [06. Cryptanalysis & Benchmarking](06-cryptanalysis-and-bench.md).
