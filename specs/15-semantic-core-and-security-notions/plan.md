# Semantic Core & Security Notions

> **Status:** Implemented through Slice 4 and fail-closed F1–F6 (2026-12-29): `CoreV3`, `CoreV3Mac`, `CoreV3Sim`, and `CoreV3Hybrid` plus their Rust `proofoven-certcheck` mirrors are covered by `tests/phase11_slice1`, `tests/phase11_slices234`, and differential Lean tests; F1–F6 fail-closed behavior is covered by Wave 1' tests. Later slices and unported tactics in §4.5/§5 remain explicit gaps. See §8 for the unified order.
> **Evidence in this folder:**
> - `spike/ElGamalSpike.lean`: a checked Lean proof (§1). `spike/adv_curve.py`: advantage curves.
> - `fixtures/must_fail/`: 9 programs the current tool wrongly certifies.
> - `tools/run_must_fail.sh`: bakes the fixtures and exits non-zero if any is `BAKED`; wired into CI and currently passes (0/9 baked).
> - `tools/verdict_impact.py`: reproduces every corpus number in §0, §5 and §6.
>
> **Working tree note:** `main` carries large uncommitted changes (`prover.rs`, `game_lower.rs`, `parser.rs`, `ast.rs`, `eval.rs`, `typecheck.rs`, cryptanalysis, LaTeX). Don't revert or reformat them.

---

## 0. Why this spec exists

Spec 14 fixes ~250 concrete defects, and spec 13 adds schemes. Neither defines what a verdict *means*, nor ties a proof to the code the user wrote. A sweep of the 11:48 release build (2026-12-28) showed the consequences. Every row was re-confirmed on the 12:19 build (HEAD `509681f` "claim-gated bake … unconditional L3 endpoints", plus the working tree), and again on the 12:35 build.
- The 12:35 build adds `E_TYPE_CROSS_PARTY_READ`, part of spec 14 PRO-07.
- That error made the old `mf09` RAW for an unrelated reason, so `mf04` and `mf09` were re-derived from the updated `a01`. Both bake again.

| Observation | Fixture |
|---|---|
| "A game returning 1 ≈ₛ a game returning 0" is `✓ BAKED`: with `--strict`, with `--cert-v2`, **and through the live Lean 4 kernel**. `verify-artifact` awards "L3 Certified". | `mf01` |
| ElGamal edited to send `sk`, or to send the plaintext, is `✓ BAKED`: the theorem is about free-standing games, unconnected to the protocol. | `mf02`, `mf03` |
| An OTP with no pad is `✓ BAKED`. | `mf04` |
| PSI-CA with a whole corruption case deleted is `✓ BAKED`. | `mf05` |
| "Two adversary calls ≡ one call reused" and "reorder two stateful adversary calls" are `✓ BAKED`: the prover treats adversary calls as pure functions. | `mf06`, `mf07` |
| Undefined names, a misspelled threat and unknown parties give 0 diagnostics at L1–L3, and bake to `✓ BAKED` at L3. | `mf08` |
| `threat banana` is `✓ BAKED`. | `mf09` |
| Strong-suite `a07` claims a game returning `(pk, R, e)` ≈ a game returning `0`, which is false. It bakes. | `benchmarks/v2/correctness_suite/cases/strong/a07_schnorr_strong_fs.oven` |
| The flagship L3 ElGamal proof shows `Real_ElGamal ~=_c Ideal_ElGamal` for a **free variable `m`**. No adversary chooses messages or guesses, and no scheme is referenced. It is not an IND-CPA statement. | `tests/phase09/elgamal_ddh_verified_reduction.oven` |
| `oven mutate` reports a **100% kill rate** (`soundness` 22/22, `v2-soundness` 12/12) while all of the above bake. Each built-in mutant is paired with the one check that kills it, so the rate measures those checks, not soundness. | `compiler/crates/proofoven-prover/src/mutants.rs`, `proofoven-cli/src/mutate.rs` |

Root causes, beyond the spec 14 list:

- **C1. No semantics behind certificates.** The emitted Lean (V1) proves facts about *strings and numbers*: hop labels, a sum of losses. The V2 kernel has a denotational semantics (`GameIr.evalGame`), but **no theorem connects any proof step to it**: `HopEvidenceV2.isValidFor` is a boolean checker. The semantics is also unfit as a target:
  - It caps every sampling domain at ≤16 values (`Domain.sampleSize`), so `Bits(128)` means 16 values.
  - Group operations are placeholders: `gexp a b = a + b` (`defaultNatAlgebra`).
  - `evalAdv` receives **and returns the whole game environment** (`GameIr.lean:285`), so the adversary can read and overwrite `sk`. No security theorem is provable against it.
- **C2. No linkage.** Theorems name games. Nothing requires those games to be derived from the scheme or protocol under study.
- **C3. No adversary in the surface language.** None of the 355 games in `tests/` and `benchmarks/` takes a parameter, oracles inside games don't parse, and 27 proof cases cite simulators that are never declared.
- **C4. Levels don't gate anything below L3**, and `--level L3` on an L0 file doesn't apply L3 rules.

## 1. What the prototype established (and what it didn't)

`spike/ElGamalSpike.lean` checks in **≈2 s** on the repo's toolchain (Lean 4.16, core only, no Mathlib). `#print axioms` shows only `propext` and `Quot.sound`, and there is no `sorry`. Run it with `cd lean && lake env lean ../specs/15-semantic-core-and-security-notions/spike/ElGamalSpike.lean`. It proves:

- **`real_eq`:** the real IND-CPA experiment *is* the reduction run on DDH-real.
- **`ideal_half`:** on DDH-ideal the reduction outputs 1 with probability exactly ½.

Hence, for **every** cyclic group (an abstract interface with laws) and **every** stateful randomized adversary, `|Pr[A wins] − ½| = Adv_DDH(R(A))`: a tight reduction. The reduction is a program over the group interface. It *cannot* take discrete logs, which is what makes "leak `sk`" unprovable rather than accidentally provable. The same file refutes the mutants concretely:

- no-mask and leaked-`sk`: an adversary wins 50/50;
- merged adversary calls: 2/4 vs 2/2.

It also confirms the honest scheme's numbers: 30/50 real, 125/250 = ½ ideal.

`spike/adv_curve.py` shows the advantage of a fixed simple adversary as the group grows. Honest ElGamal gives 0.100, 0.045, 0.022, 0.011, 0.005 for q = 5…97. The two mutants stay at 0.500 at every size.

**Established:** the semantic target exists on this kernel, and real security theorems are short when built from four generic lemmas:

1. Uniform translation (the group one-time pad).
2. Fubini (sampling order).
3. Coin pairing.
4. Program equivalence by rewriting with algebra laws.

The theorems quantify over adversaries correctly (stateful, randomized, isolated). They check fast.

**Not established (risk, gated in §7):**

- Generating such proofs from `.oven` automatically.
- A generic soundness theorem for the step replayer.
- Oracles with query logs (EUF-CMA).
- Simulation proofs.
- Rewinding (forking), and QROM/quantum adversaries.

## 2. Target properties → mechanisms → acceptance tests

This table is the contract. A property counts as met only when its acceptance test is in CI.

| Property | Mechanism (section) | Acceptance test |
|---|---|---|
| **Soundness** | `BAKED` ⇔ a Lean theorem whose *statement* is the security claim about Core programs compiled from the user's source (§3.1, §3.4). No label-only evidence. | `tools/run_must_fail.sh` exits 0 in CI. A new **source-level** mutation mode, `oven mutate --source <file>`, applies the §4.1 operators to the user's scheme, protocol, reduction and games; every `BAKED` file in the corpus has a 100% kill rate. The existing fixed suites (`soundness`, `v2-soundness`) stay, but they are not soundness evidence (§0). The statement embeds the Core digest, and `verify-cert --source` recompiles and compares it. |
| **Correctness** | Phase 11 kind contracts and correctness properties. Notion experiments run exactly on small instances (§3.5). Each tactic's soundness lemma is proved once in Lean (§3.4). | The scheme round-trip properties pass. Differential tests: the Rust evaluator and Lean `#eval` of the same Core program agree on ≥10k random programs. |
| **Completeness** | (a) Every standard notion and assumption in §3.3 is expressible. (b) Proof incompleteness is *explicit*: every unproved obligation is named in the verdict, never silently dropped. | The notion catalog compiles. For every corpus file, the verdict lists either "no gaps" or a non-empty gap list. A threat with *t*-of-*n* generates every required corruption case (`mf05` reports the missing case). |
| **Robustness** | One Core, so no divergent re-implementations (§3.1). Fail-closed defaults (§6). Fuzzing. Resource limits. | Parser and Core fuzzing with zero panics. Every unknown name, attribute, key, tactic or threat token is a diagnostic. Exact small-instance runs respect a budget, then report "estimate" instead of guessing. |
| **Performance** | Lean proofs are parametric (no enumeration) and built from pre-compiled kernel lemmas. Small-instance enumeration is budgeted. | `check` < 50 ms per 1k lines. `test` small-instance runs < 1 s per notion. `bake` on slice programs < 5 s *including* Lean (prototype: 2 s from scratch). |
| **Elegance** | One Core for schemes, games, oracles, adversaries, reductions, functionalities and simulators (packages). Notions, assumptions and kinds are **library declarations**, not hard-coded keywords or Rust tables. | No hard-coded assumption-game table in Rust or Lean (today: `canonicalAssumptionGames` and `builtin_assumption_games`). Net keyword count does not grow; spec 14 RED/REM removals land. |
| **Practicality** | You write the creative parts: the scheme, the reduction, and non-trivial hops. The tool derives endpoint equivalences, uniform-mask steps and bound arithmetic. Each level is a usable mode. Migration of the existing corpus is classified (§6). | The slice 1 program (§4.1) is ≤ 40 lines, and its proof is one line (`by reduce DDH(G) using R`). Every existing corpus file gets an explicit new verdict and reason. |
| **Expressibility** | Adversary parameters, randomized calls, oracles inside games with query bounds, multi-stage stateful adversaries, generic (functor) schemes, user-defined notions, real/ideal packages (§3.2, §3.7). | Slices 1–4 (§4) compile and prove: IND-CPA, EUF-CMA with an oracle, a simulation proof, and KEM-DEM composition. |
| **Intuitive** | Paper notation: `<-$` samples, `<-` runs a randomized algorithm, `A.f(...)` calls the adversary. A failed proof shows a concrete distinguishing adversary when one exists (§3.5). Errors carry spans. | A user study script: the spike's mutants each produce a diagnostic that names the broken line *and* shows an attack with its advantage curve. |
| **Frictionless** | L0 accepts unresolved names as listed `sketch` gaps. Types are inferred. The adversary interface is inferred from its uses. Notions and assumptions come from `std`. | `fixtures/beginner/` (6 programs today, grow to 26) each run, or give a one-line actionable error with file:line. Today f1–f4 fail at runtime with **no location** (`undefined identifier: random_bytes`, `expected integer/bytes, got Map`, `undefined identifier: g`, `exponent too large for non-modular pow`). |
| **Level enforcement** | The level contract in §3.6. `--level` applies the full rule set of the requested level. | A matrix test: each rule × each level × each verdict ceiling. |

## 3. Design

### 3.1 One Core

All of these lower to **Core packages** (state + handlers + imported interfaces): schemes, games, oracles, adversaries, reductions, functionalities, protocols and simulators. This is the state-separating-proofs model. The kernel already has the shallow version (`StatePkg`, `GradedComp`, `SSP_Realizes` in `StatePkg.lean`). Core is its deep embedding, replacing today's `GameIr`, `CanonGame` and AST-walker paths for anything that a proof talks about.

- **Values:** `Bool`, `Bits(n)`, `Z(q)`, tuples, bounded lists, sets and maps, and **abstract algebra elements** (`G.Elem`, `G.Scalar`) given by an algebra interface with laws. The interfaces are the existing algebra bounds (`PrimeOrderGroup`, `std.lattice.Lattice`), plus `PrimeField`, `Ring` and `Module`. Each bound gets a Lean law structure; the spike's `CycGroup` is the one `PrimeOrderGroup` needs. Native builtins (AES, SHA-256, ML-KEM) are abstract functions in proofs. A proof can only *assume* their properties (PRP, PRF, CR), via named assumptions.
- **Effects:** uniform sampling over full domains; calls into imported interfaces (adversary, oracle, sub-scheme); `abort`; bounded loops.
  - Calls are effects: never deduplicated, never reordered across each other, never deleted unless proved terminating and unobserved. This is the `mf06`/`mf07` fix.
  - Adversaries see **only their arguments and their own state**, which is the C1 fix.
- **Semantics (Lean):** exact sub-distributions; parametric in a lawful algebra instance. The ≤16 truncation is removed from anything proof-relevant; small domains exist only for the §3.5 test runs.
- **Execution (Rust):** the evaluator executes Core. `oven test`, `roast`, `scenario` and `bake`'s small-instance runs therefore execute *the same program that is proved*. There is one lowering, and its output is digest-bound into the Lean statement.
- **Differential check:** the Lean semantics is executable (`#eval` on small instances), and CI compares it against the Rust evaluator on random Core programs.

### 3.2 Surface syntax (no new hard keywords)

This is the rewrite of today's flagship `tests/phase09/elgamal_ddh_verified_reduction.oven` (§0). `module … (secparam …)`, `algebra G : PrimeOrderGroup(…)`, `reduction … for`, `threat`, `refine` and `<-` are existing syntax. New are the `A: adversary` parameter, `G.Elem`/`G.Scalar`/`G.g` member access on an algebra, and `is` in a claim.

```oven
level L3
import std.notions.IND_CPA            // game IND_CPA(S: PKE, A: adversary)
import std.assump.DDH                 // games DDH_Real(G, B), DDH_Ideal(G, B)

module ElGamalDemo(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)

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

  reduction R(A) for DDH(G):          // a DDH adversary built from any CPA adversary A
    distinguish(X, Y, Z):
      (m0, m1) <- A.choose(X)
      b <-$ Bool
      b2 <- A.guess((Y, (if b then m1 else m0) * Z))
      return b2 == b

  theorem elgamal_cpa
    assuming DDH(G)
    threat chosen-plaintext adversary (PPT)
    claim: MyElGamal is IND_CPA       // ∀A. Adv[IND_CPA(MyElGamal, A)] ≤ Adv[DDH(G, R(A))]
    bound: Adv(DDH(G))
  proof:
    by reduce DDH(G) using R          // endpoints and the uniform-mask step are derived

  refine elgamal_cpa:
    target: classical 128 bits
    params: G = Curve.P256            // trusted instance: "P-256 satisfies PrimeOrderGroup"
```

- **`x <- f(...)`** runs a randomized or stateful procedure: adversary, oracle, or a probabilistic scheme method. The statement already parses, as `Stmt::Recv { from_recv: false }` (`parser.rs:4689`); today it only evaluates `f(...)` (spec 14 PRO-15). Core gives it the effect meaning, and `x <- recv …` stays the protocol form. `=` is for deterministic pure calls. At L1+, `=` on a randomized call is an error (`E_RANDOMIZED_CALL_NEEDS_ARROW`). This new diagnostic is registered in the shared diagnostic registry (spec 14 J.7-5, Wave 0). Randomness is therefore visible in the source, and the merge/reorder bugs can't be written silently.
- **`A: adversary`** is a parameter type, a contextual keyword. Its procedures are the ones the game calls; their types are inferred from use and shown on hover. Its state persists between its calls and is invisible to the game.
- **Oracles in games** (slice 2):
  ```oven
  game EUF_CMA(S: MAC, A: adversary):
    k <- S.keygen()
    Q = {}
    oracle Tag(m):
      Q = Q union {m}
      return S.tag(k, m)
    (m, t) <- A.forge() with Tag[q_T]      // A gets oracle access, at most q_T queries
    return S.verify(k, m, t) and not (m in Q)
  ```
- **Advantage:** `advantage IND_CPA = |Pr[IND_CPA(S, A)] - 1/2|` or `|Pr[Real(A)] - Pr[Ideal(A)]|`, declared next to the game. `Pr[...]` becomes proof/spec-only (spec 14 DEM-01).
- **`claim: S is N`** elaborates to `∀ A. Adv[N(S, A)] ≤ bound[Adv(assumption, R(A))]`, plus a **cost statement** for `R`: how many calls to `A`, and how much extra work. This extends Phase 11's `is` position rule to claims.
- **Generic schemes** (slice 4): `scheme HybridPKE(K: KEM, D: SymEnc) is PKE: ...`. Instantiation `HybridPKE(MLKEM, AES_GCM)` is brought forward from spec 13's deferred list.
- **Existing hop chains stay** (`~>`, `by tactic`, `| loss:`). Each tactic now produces Core steps with a proved soundness lemma (§3.4).

### 3.3 Notions & assumptions library (`std.notions`, `std.assump`)

Ordinary `.oven` declarations: game(s) + advantage + adversary interface, plus standard implications proved once in Lean.

- **v1:** IND-CPA (SymEnc, PKE), IND-CCA2, OW-CPA, EUF-CMA and sUF-CMA (Sig, MAC), PRF, PRP/SPRP, CR (Hash), KEM IND-CPA/CCA, commitment hiding/binding; DDH, CDH, DLOG, LWE/MLWE, RSA, PRF/PRP assumptions as games.
- **v2:** ZK (simulation), soundness, knowledge soundness, ROM as an oracle package, real/ideal for functionalities.
- `std.assump` also fixes the "missing namespace" imports used by ~75 corpus files (spec 14 §K.2).
- A kind (spec 13 §4) states which notions apply: PKE ↔ IND-CPA/CCA/OW. Scheme roles (spec 13 §6.2) bind notion arguments.

### 3.4 Proof checking and certificates (V3)

- **Steps.** Each proof step kind has one Lean theorem stating that if the step's check succeeds, the two Core programs are equivalent (or ε-close) for every lawful algebra and every adversary. Examples of step kinds: α-rename, dead code, swap independent, uniform translation / bijective sample, rewrite by algebra law, inline call, loop unroll, identical-until-bad, statistical rule, reduction.
- **Reduction hop.** Two program equivalences (`N(S, A) ≡ Assump.Real(R(A))`, `Assump.Ideal(R(A)) ≡ target`) plus the assumption, exactly as in the spike.
- **Certificate V3.** It contains:
  - the Core programs (or their digests, with source recompilation);
  - the claim as a Lean proposition over them;
  - the step list;
  - a Lean proof assembled from the per-step soundness lemmas.

  `BAKED` requires the live Lean check *or* the Rust checker. The Rust checker is accepted only for step kinds whose Lean soundness lemma exists; it replays the identical checks.
- **Fallback (gate G-S1b):** if the generic replayer-soundness theorem is too costly, the tactic layer emits a per-theorem Lean proof script built from the same lemmas, as in the spike. Checking is slower but equally sound.
- **Linkage (C2).** A claim must be derived from a declared scheme, protocol or functionality (`S is N`, `P realizes F`). A theorem about free-standing games is allowed, but its verdict says *"about games X, Y only — not linked to any scheme or protocol"*, and it can't produce a scheme or protocol badge.
- **Verdict text** states:
  - what was proved, e.g. `∀A. Adv_IND_CPA(MyElGamal, A) ≤ Adv_DDH(P-256, R(A)); R calls A once (+2 group ops)`;
  - the trusted base: Lean kernel, Core lowering, the "P-256 satisfies `PrimeOrderGroup`" instance;
  - the assumptions;
  - the gaps;
  - the concrete bits.

### 3.5 Small-instance execution and counterexamples (feedback, never verdicts)

- Notion experiments run with **exact counting** on small instances: q ∈ {5, 11, 23, 47}, `Bits(1..4)`, small *n* for lattices.
- The adversaries come from a strategy library (replay, compare ciphertexts, test the mask, decrypt with leaked values, length tests) plus bounded enumeration for tiny interfaces.
- **Attack signal:** advantage that doesn't shrink as instances grow (`spike/adv_curve.py`: honest ≈ 1/(2q); mutants 0.5 at all sizes). The tool reports the adversary, the curve and the source lines involved.
- Zero-loss and statistical hops are checked **exactly** on small instances *before* proof search, which rejects `mf01` and `a07` immediately with a distinguishing input.
- Computational hops are **not** checked this way: a valid DDH step differs by 0.80–0.96 in total variation on tiny groups.
- None of this ever affects `BAKED`. It only improves diagnostics and the PAR-BAKED → BAKED loop.

### 3.6 Level contract and verdict ceilings

| Rule | L0 sketch | L1 runnable | L2 outline | L3 certified |
|---|---|---|---|---|
| Names | Unresolved → auto-`sketch` gaps, listed. A near-miss of a declared name is an error | Must resolve | Must resolve | Must resolve |
| Types | Inferred; warnings | Checked; errors | Checked | Checked |
| `threat` | Optional; must parse if present | Required on protocols and theorems | Required | Required |
| Execution | Mock | Tests, correctness properties, small-instance notion runs | + exact small-instance check of zero-loss/statistical hops | Same |
| Proof | — | Claims allowed and stated, unproved | Every corruption case from `threat`, every hop has a tactic or `admit`; gaps listed | No gaps; V3 certificate |
| Best verdict (existing verdict set, no new ones) | `◌ PROOFED`, with the gap list | `◌ PROOFED` (tests and small-instance runs pass) | `◐ PAR-BAKED` while gaps remain; `◌ PROOFED` with none | `✓ BAKED`. Any gap gives `◔ UNDERBAKED` |

`--level Lk` applies every rule of `Lk` (fixes C4). A kitchen profile can raise but never lower a file's level.

### 3.7 Protocols, functionalities, simulators (slice 3)

- Functionality, protocol and simulator lower to Core packages. `P realizes F` elaborates to the real/ideal experiments for each corruption set required by the structured `threat` (spec 14 PRO-01). Symmetric cases can be merged by a declared symmetry, checked.
- A simulator is a package that imports only `F`'s leakage interface (`IsolatedSimulator` in `StatePkg.lean`).
- Both experiments are executable on small instances (§3.5).
- Prerequisites, landing just before this slice: spec 14 PRO-07 (party isolation), PRO-13 (executable functionalities) and PRO-15 (`send`/`recv` semantics). Slice 3 absorbs PRO-12 (cosmetic simulators) and PRO-14 (dead handlers), because functionality and simulator handlers become Core package handlers.

## 4. Slices (built end to end, in order)

Each slice is complete only when its program compiles, it proves, every listed mutant fails with a located diagnostic, and the timing budget holds.

### 4.1 Slice 1: ElGamal IND-CPA ⇐ DDH (gate G-S1)

- **Program:** §3.2. **Proof:** `by reduce DDH(G) using R`. Endpoints come from `inline` + algebra rewriting, and the ideal side from uniform translation + coin pairing.
- **Must fail:**
  - the mask dropped;
  - `sk` leaked to `A`;
  - a reduction that drops `m`;
  - `a*b` replaced by `a+b`;
  - two `A.guess` calls merged;
  - `A.choose`/`A.guess` swapped;
  - a typo'd variable;
  - plus `mf01`–`mf04`, `mf06`–`mf09`.
- **Deliverables:**
  - Core IR, its lowering and its Rust executor;
  - the fixed Lean semantics (no truncation, isolated adversary, lawful algebra);
  - the four generic lemmas from §1 moved into the kernel;
  - soundness lemmas for the step kinds used;
  - V3 certificate, linkage and verdict text;
  - the Lean law structure for `PrimeOrderGroup` (the spike's `CycGroup`), plus the trusted P-256 instance declaration;
  - `std.notions.IND_CPA` and `std.assump.DDH`.
- **Gate:**
  - **G-S1a:** all of the above pass.
  - **G-S1b** (fallback if the generic replayer theorem stalls): per-theorem generated Lean proofs.
  - If neither is reachable, stop: L3 stops claiming certification, and ProofOven ships as an executable-spec, attack-finding and proof-outline tool (decided in advance: §9, D13).

### 4.2 Slice 2: PRF-MAC EUF-CMA (gate G-S2)

- **Exercises:** oracles with state and query logs, query bounds, identical-until-bad, the guessing bound `q/2^n`, and a PRF assumption with oracle access.
- **Must fail:** a MAC with a constant tag; an oracle that leaks `k`; a forgery check missing `not (m in Q)`; a wrong bound (`1/2^n` instead of `q/2^n`).

### 4.3 Slice 3: simulation (gate G-S3)

- **Programs:** OTP channel realizes `F_SMT` (leakage = length), and Shamir 2-of-3 passive.
- **Must fail:** `mf04`, `mf05`; a simulator reading the honest input; leakage larger than declared.

### 4.4 Slice 4: generic composition (gate G-S4)

- **Program:** `HybridPKE(K: KEM, D: SymEnc)` is IND-CPA from KEM IND-CPA + DEM one-time security. This needs a two-step hybrid and functor instantiation.

### 4.5 Later slices (each a gap until it lands, never silently accepted)

Forking/rewinding (Schnorr), QROM, adaptive corruption, UC composition and concurrency, lattice-specific statistical rules. Claims needing them are capped at PAR-BAKED with a named gap.

## 5. Tactic porting order

These follow corpus usage among the 74 currently-`BAKED` L3 files. Each port adds Core steps plus a Lean soundness lemma; until then the tactic is an `admit`-equivalent:

1. `reduce` with a declared reduction, and `egg` without hints (slice 1). Two files use `reduce` with an *undeclared* reduction; they must declare it.
2. `egg (hints)`: 27 files. 10 files rely only on hinted `egg`; 7 of them re-bake with the hints stripped, and 3 don't (`basic_04_traitor_tracing_and_broadcast`, `a05_prf_ind_cpa`, `a11_traitor_tracing_broadcast`).
3. `stat_tvd`: 23 files.
4. `realizes` claims and simulators: 12 and 15 files (slice 3).
5. `bad_event`: 8 files (slice 2).
6. `hybrid`: 7 files (slice 4).
7. `h_coeff` (3), `indiff` (3), `LazyRO` (3), `ZKP` (3), `agm` (2), `forking` (1).

The counts come from `tools/verdict_impact.py`, a source-level scan. A file can appear in several rows.

## 6. Fail-closed now (before any slice)

The verdict stays honest while the slices are built:

- **F1.** `BAKED` is reserved for V3 semantic certificates. Until slice 1 lands, the best L3 verdict is `◌ PROOFED` with the reason "structurally checked; no semantic certificate". This is the existing PROOFED meaning (guide 05 §5: "runs clean, not certified"). A live Lean run doesn't change it. See decision D8.
- **F2.** `game_lower` treats adversary, oracle and randomized calls as effects: no CSE, no reordering, no deletion. This fixes `mf06`/`mf07`.
- **F3.** Tactics without a checked precondition behave as `admit`: PAR-BAKED at L2, UNDERBAKED at L3.
- **F4.** The linkage label (§3.4) appears on every theorem not derived from a scheme or protocol.
- **F5.** Corruption-case coverage is derived from `threat`; a missing case is a gap (`mf05`).
- **F6.** `--level` applies full rules; unknown threat tokens are errors (`mf08`, `mf09`).

**Measured impact** (`tools/verdict_impact.py`: a source scan plus a re-bake on the 12:19 build, 2026-12-28):

- 81 L3 files have theorems, and 74 bake today.
- 47 of those 74 use at least one tactic or claim whose precondition isn't checked (§5). F3 makes them `◔ UNDERBAKED` with named gaps.
- The other 27 use only checked steps. F1 makes them `◌ PROOFED`.
- No file is `BAKED` until slice 1 lands. Each file returns to `BAKED` once all of its tactics are ported (§5).

Re-baseline the correctness suite with spec 14 K.4-1 classifications. Expectations for Category A ("test PASS + bake BAKED") change. That is intended, and each change gets a reason.

## 7. Risks and fallbacks

| Risk | Mitigation / fallback |
|---|---|
| Meta-theory effort (soundness of every step kind) | Slice-driven: prove only the steps each slice needs. Fallback G-S1b: per-theorem generated proofs |
| Proof automation for real proofs | The user supplies reductions and non-trivial hops; the tool derives the bookkeeping. Counterexamples (§3.5) shorten the loop. No claim of push-button proofs |
| Trusted lowering `.oven → Core` | One Core executed by both the evaluator and the prover, digest-bound statements, Lean `#eval` differential tests. Listed in the trusted base |
| Concrete algebra instances (P-256, BLS12-381, ML-KEM rings) | Declared trusted instances, listed in every verdict. Optional later: proofs of group laws for specific curves |
| Small-instance runs mislead (tiny groups are weak) | Used only as feedback, with trend analysis; never verdicts |
| Expressibility gaps (forking, QROM, UC) | §4.5: capped at PAR-BAKED with named gaps, never accepted silently |
| Corpus disruption | F1–F6 land as one change with the re-baseline and per-file reasons (spec 14 §K) |

## 8. Integration with specs 13 and 14 (new unified order)

Wave names are spec 14 §J.6's. That section has been amended to match this list.

1. **Wave 0** (unchanged): registries, keyword table, corpus harness, CI.
2. **Wave 1'** (replaces Wave 1):
   - F1–F6;
   - the P0 items that need no name resolution: PRF-03, -04, -12, -13, -15, -19, DCL-22, TOOL-02, TOOL-03;
   - PRO-01 + PRF-09, the structured threat grammar that F5 and F6 need;
   - interim fail-closed for PRF-01, PRF-02, PRF-16, PRF-17, PRF-18, PRF-22;
   - the stdlib P0 security fixes STD-01…07, 13, 20, 21;
   - `tools/run_must_fail.sh` in CI.
3. **Wave 2:** the static-check core, which Core lowering needs (names and types). It now also contains:
   - EVL-28, EVL-29 (`Z_q` is a fixed global domain; `<-$ Z(n)` doesn't sample), because Core sampling needs real domains;
   - PRF-05, PRF-06 and PRO-05, after CHK-04. They depend on name resolution, which the original Wave 1 placement ignored.
4. **Wave 3:** Phase 11 Steps 0–1 (scoping, parser).
5. **Slice 1**, gated by G-S1. This is the go/no-go point (D13).
6. **Wave 4:** Phase 11 Steps 2–3 (kinds with their notions, correctness properties), plus the `std.notions`/`std.assump` v1 library and `is` in claims (D12).
7. **Slices 2 → 3 → 4**, with the tactic ports in §5:
   - PRO-07, -13 and -15 move off Track B and land before slice 3.
   - Slice 4 brings forward instantiation of scheme-typed parameters.
8. **Waves 5–9** (Phase 11 Steps 4–9 and the §K sweeps):
   - Step 7 is also gated on G-S1, and emits Core steps with Lean soundness lemmas instead of V2 `BijectiveSample` chains.
   - Step 8b's argument-order change uses named arguments plus `E_AMBIGUOUS_ARG_ORDER` for same-typed parameters. A runtime shim can't tell `AES128.encrypt(pt, key)` from `(key, pt)`, since both are `Byte[16]`, and the repo has callers of both orders.

**Spec 14 items superseded or absorbed:**

- Superseded by semantic certificates and linkage: PRF-01, -02, -14, -16, -17, -18, -21, -22. Their repro fixtures stay as regression tests, and Wave 1' carries interim fail-closed fixes for them.
- PRF-11a–k become tactic ports (§5). Until a tactic is ported, F3 treats it as `admit`.
- PRO-12 and PRO-14 are absorbed by slice 3. PRO-07, PRO-13 and PRO-15 are slice 3 prerequisites.
- EVL-12, -13, -25, -26 and DEM-01, -02 become proof-only.
- New findings from this review, now in spec 14:
  - EVL-28 and EVL-29;
  - the PRF-18 note (a live Lean check is insufficient);
  - the STD-25 / Step 8b note (same-typed argument order).
- New findings in this spec:
  - `oven mutate`'s 100% kill rate is not soundness evidence (§0);
  - `fixtures/beginner/` (runtime errors without locations).

## 9. Decisions needed

| # | Question | Recommendation |
|---|---|---|
| D8 | Reserve `BAKED` for semantic certificates, with the best interim L3 verdict `PROOFED`? | **Yes.** Any other choice keeps `mf01` certified |
| D9 | Syntax for randomized calls | **`x <- f(...)`**: paper notation, and it already parses (`Stmt::Recv`), so no new token. `<@` (EasyCrypt) is the alternative, but it would be a new token |
| D10 | Oracle access syntax | **`A.f(...) with O[q]`** |
| D11 | Notions as `game … (A: adversary)` + `advantage`, or a new `notion` keyword? | **No new keyword** |
| D12 | Extend `is` to claims (`claim: S is IND_CPA`)? | **Yes** |
| D13 | If G-S1 fails both ways, drop the "certified" claim from L3? | **Yes**, decided in advance |

## 10. What this plan does not guarantee

- It does not make every true theorem provable. Incompleteness is made explicit (gaps), not removed.
- It does not verify native code (AES, SHA, ML-KEM implementations) against their specs. Proofs assume named properties of builtins.
- It does not verify concrete curve or group parameters; they are trusted instances.
- Asymptotic statements are derived from exact concrete bounds plus reduction costs. Adversary *classes* (PPT/QPT) are expressed through costs, not proved as complexity-theoretic facts.
