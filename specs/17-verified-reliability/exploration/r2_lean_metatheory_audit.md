# Round-2 Deep Exploration: Lean 4 Kernel & Metatheory Statement Soundness Audit

**Spec:** 17-verified-reliability (Phase A, Round 2 — Subagent #3: Lean 4 Kernel & Metatheory Statement Soundness Auditor)  
**Scope:** Complete line-by-line formal-methods mathematical audit of all 30 Lean 4 modules under `lean/ProofOven/**/*.lean`, focusing on theorem statement fidelity, vacuous hypotheses, equational collapse, tautological wrappers, semantic decoupling, and `Nat` arithmetic traps.  
**Verification Method:** Static review of all 30 modules + live single-file `lake env lean` (Lean 4.16.0) witness/counterexample proofs checked with `#print axioms` (zero `sorryAx`, zero `lake build` / `cargo` invocations, all scratch files deleted after execution).  
**Deduplication:** Strictly excludes previously logged issues (`S17-A-02`, `S17-A-12`, `DEEP-KRN-01..15`, `DEEP-KRN-RO1`, `DEEP-SLV-01`, and `GameIr.lean` `gexp = a + b` / `sampleSize <= 16` / `evalAdv`) except where presenting a **new** mathematical or logical flaw inside the Lean 4 modules themselves.

---

## Executive Summary

Auditing all 30 Lean 4 modules as mathematical statements (not merely checking for zero `sorry`) reveals **11 new findings** (**7 CRITICAL**, **2 HIGH**, **2 MED**), of which **9 (all 7 CRITICAL + both HIGH)** are **empirically confirmed via live Lean 4.16.0 counterexample/vacuity proofs with zero `sorryAx`**.

The most severe discovery is that **the flagship "zero-TCB" soundness theorems across `CryptoExpr.lean`, `HopProof.lean`, `HopProofV2.lean`, `GameIrSoundness.lean`, `CoreV3.lean`, `CoreV3Sim.lean`, `CoreV3Correct.lean`, and `AsyncUC.lean` are mathematically broken**:

1. **`CryptoExpr.CanonicalTableValid` is inconsistent with any non-trivial semantics (`R2-LEAN-01`):** Any congruence `E` satisfying `CanonicalTableValid E` collapses ALL expressions (`∀ e₁ e₂, E.equiv e₁ e₂`, including `0 ≡ 1`), making all **14 top-level soundness theorems** parameterized by `(hE : CanonicalTableValid E)` vacuously trivial.
2. **10 advertised soundness theorems discharge arbitrary conclusions from `false = true` (`R2-LEAN-02`):** `HopEvidence.isValidFor` and `HopEvidenceV2.isValidFor` hard-code `false` on 8 evidence variants; 4 of these vacuous theorems are explicitly audited in `Metatheory/AxiomAudit.lean` as if they were real soundness guarantees.
3. **`CoreV3.checkReductionCertV3` certifies a 100%-broken `return true` game (`R2-LEAN-03`):** It never verifies that `ddhRealComposed` and `ddhIdealComposed` arise from composing the same reduction `R` with DDH-Real vs DDH-Ideal.
4. **`CoreV3Sim.checkSimCertV3` certifies 3-of-3 all-corrupted Shamir (`R2-LEAN-04`):** `checkCaseCert` never reads `corruptedParties`, `SimCertV3` contains no protocol AST, and `SimCertHolds` omits honest-party outputs.
5. **`GameIrSoundness.lean` never mentions `GameIr.evalGame` (`R2-LEAN-05`):** Five distinct semantic breaks (`bijectiveSample` domain escape, `loopUnroll` index divergence, `reductionV2` custom-assumption/empty-term bypass, `leanWitnessV2` self-asserted `true`, and `deadAssignElim` stateful oracle deletion) pass `ProofCertificateV2.check = true` in live Lean 4.
6. **`CoreV3Correct.lean` certifies `encrypt = .err, decrypt = .err` on `.nat 0` and overflows bit-vector shifts over unbounded `Nat` (`R2-LEAN-06`).**
7. **`AsyncUC.lean`'s `AsyncUC_Realizes` is trivially satisfied at loss `0` by ANY protocol (including one that leaks all honest inputs) via an unconstrained outer simulator, and shares one `CoinTape` between `Z` and `π` (`R2-LEAN-07`).**

Conversely, several mathematical sub-libraries are genuinely well-proved and mathematically solid: `Lrat.lean`, `PRHL.lean` (Strassen/KR coupling, IUB, `PresampleTape`, `RejectSample`), `TreeForking.lean` (BN06 + AFK21), `Agm.lean`'s core algebra (Ruffini/Schwartz-Zippel/SRS/KZG/BLS), `CostExpr.lean`, `Cert.lean`, and `CoreV3.lean`'s single-step algebraic/masking semantics (`applySteps_sound`, `evalProg_uniformGroupMask`).

---

## 1. Summary Table of New Findings

| ID | Class (§6) | Severity | One-Line Summary | Confirmation |
|----|------------|----------|------------------|--------------|
| `R2-LEAN-01` | `SOUND-FP` | **CRITICAL** | `CryptoExpr.CanonicalTableValid E` collapses ALL expressions (`∀ e₁ e₂, E.equiv e₁ e₂`), trivializing 14 zero-TCB soundness theorems across 4 modules. | Confirmed (live Lean 4: `[propext]`) |
| `R2-LEAN-02` | `SOUND-FP` | **CRITICAL** | 10 advertised soundness theorems (`hop_chain_*`, `hcoeff/indiff/agm_evidence_bound_sound`, `bad_event_v2_sound`) are vacuously proved by `cases` on `false = true` — 4 audited in `AxiomAudit.lean`. | Confirmed (live Lean 4: `[propext]`) |
| `R2-LEAN-03` | `SOUND-FP` | **CRITICAL** | `CoreV3.checkReductionCertV3` never links `ddhRealComposed` to `ddhIdealComposed` via a shared reduction `R`, certifying `realGame = [return true]` (100% adversary win rate). | Confirmed (live Lean 4: `[propext, Quot.sound]`) |
| `R2-LEAN-04` | `SOUND-FP` | **CRITICAL** | `CoreV3Sim.checkSimCertV3` never binds `corruptedParties` or a protocol AST and omits honest outputs from `SimCertHolds`, certifying 3-of-3 all-corrupted Shamir. | Confirmed (live Lean 4: `[propext, Quot.sound]`) |
| `R2-LEAN-05` | `SOUND-FP` / `SELF-ASSERTED` | **CRITICAL** | `GameIrSoundness.lean` never mentions `GameIr.evalGame`; 5 distinct semantic soundness breaks (`bijectiveSample`, `loopUnroll`, `reductionV2`, `leanWitnessV2`, `deadAssignElim`) pass `ProofCertificateV2.check = true`. | Confirmed (live Lean 4: no axioms / `[propext, Quot.sound]`) |
| `R2-LEAN-06` | `SOUND-FP` / `TYPE-ERASURE` | **CRITICAL** | `CoreV3Correct.lean` vacuously certifies `encrypt = .err, decrypt = .err` on `CDomain.nat 0` and evaluates `shl`/`shr`/`add`/`mul` over unbounded `Nat` without bit-width truncation. | Confirmed (live Lean 4: `[propext]`) |
| `R2-LEAN-07` | `SOUND-FP` | **CRITICAL** | `AsyncUC.lean`: `AsyncAdapter` wraps the entire outer `(EnvIn, EnvOut)` interface so ANY protocol realizes ANY ideal functionality with loss `0`; `Z` and `π` also share one `CoinTape`. | Confirmed (live Lean 4: `[propext, Quot.sound]`) |
| `R2-LEAN-08` | `SOUND-FP` | **HIGH** | `CoreV3Hybrid.lean`: `checkHybridCertV3_sound` mixes `[0, 1/2]` bit-guessing advantage with `[0, 1]` KEM/DEM advantage (factor-of-2 / 1-bit loss) and accepts duplicate `kemParam = demParam`. | Confirmed (live Lean 4: `[propext, Quot.sound]`) |
| `R2-LEAN-09` | `LABEL-ONLY` / `SOUND-FP` | **HIGH** | `DensitySem.lean` models only diagonal classical probability vectors (`traceDist = 0` on orthogonal pure quantum states); O2H/FO/BB84 theorems in `DensitySem.lean` & `Quantum.lean` assume their reduction bounds as structure fields. | Confirmed (live Lean 4: no axioms) |
| `R2-LEAN-10` | `SELF-ASSERTED` / `LABEL-ONLY` | **MED** | Abstract/tautological theorem wrappers & `DiscreteGaussBound.compose` silent-drop bug across `Indiff.lean`, `HCoeff.lean`, `Measure.lean`, `RewriteSoundness.lean`, `AeneasCertCheck.lean`, and `EcosystemBridges.lean`. | `(read-only)` |
| `R2-LEAN-11` | `INCOMPLETE-SILENT` | **MED** | `CoreV3Mac.lean`: `checkEufCmaCertV3` leaves `coreDigest` unchecked, `OracleForgeAdv` models only non-adaptive batch verification, and `checkEufCmaCertV3_sound` leaves PRF and guessing clauses disconnected. | `(read-only)` |

---

## 2. Detailed Findings (§6 Rubric)

---

### `R2-LEAN-01` — Total Equational Collapse of `CryptoExpr.CanonicalTableValid`

- **Class:** `SOUND-FP`
- **Severity:** **CRITICAL**
- **Confirmation:** Confirmed via live Lean 4.16.0 proof (`canonicalTableValid_collapses_all` depends only on `[propext]`; `replay_otp_self_to_zero`, `replay_otp_self_to_k`, `replay_aead_some_eq_bot` verified with zero `sorryAx`).
- **Locations:**
  - `lean/ProofOven/Kernel/CryptoExpr.lean:1169-1244` (`canonicalRuleTable`), `1303-1324` (`RuleValidIn`, `CanonicalTableValid`), `1363-1474` (`replayCryptoExprSteps_sound`, `replayCryptoExprSteps_trans_sound`, etc.)
  - Downstream consumers parameterized by `(hE : CryptoExpr.CanonicalTableValid E)`:
    - `lean/ProofOven/Kernel/HopProof.lean:486-510, 622-662, 681-710` (`hop_chain_rewrites_sound`, `cert_soundness_rewrite_chain`, etc.)
    - `lean/ProofOven/Metatheory/GameIrSoundness.lean:428-505` (`replay_prhl_steps_sound`, `program_equiv_sound`, `checkHopChainV2_sound`, `certV2_sound`)
    - `lean/ProofOven/Interop/AeneasCertCheck.lean:87-105` (`refinement_soundness`)

#### Quoted Definitions
In `lean/ProofOven/Kernel/CryptoExpr.lean:1169-1244, 1303-1315`:
```lean
  -- Selected rules in `canonicalRuleTable` (all purely syntactic, NO side conditions):
  ⟨"rw_dead_sample_elim",
   .sample "k" "BitVec" (.var "body"),
   .var "body"⟩,
  ⟨"rw_otp_mask_elim",
   .sample "k" "BitVec" (.binOp .xor (.var "k") (.var "m")),
   .sample "k" "BitVec" (.var "k")⟩,
  ⟨"rw_xor_mask_left_elim",
   .sample "k" "BitVec" (.binOp .xor (.var "m") (.var "k")),
   .sample "k" "BitVec" (.var "k")⟩,
  ⟨"rw_aead_aad_mismatch_reject",
   .app "aead_dec" [.var "k", .var "n", .var "ad1",
     .app "aead_enc" [.var "k", .var "n", .var "ad2", .var "m"]],
   .const .bot⟩,
  ⟨"rw_game_dead_assign_elim",
   .letBind "x" (.var "r") (.var "body"),
   .var "body"⟩,
  ⟨"rw_game_alpha_rename",
   .letBind "x" (.var "r") (.var "body"),
   .letBind "y" (.var "r") (.var "body")⟩,
  ⟨"rw_mul_mask_left_elim",
   .sample "k" "Zq" (.binOp .mul (.var "m") (.var "k")),
   .sample "k" "Zq" (.var "k")⟩,
...
def RuleValidIn (E : CryptoCongruence) (rule : RewriteRule) : Prop :=
  ∀ (σ : List (String × CryptoExpr)),
    E.equiv (substExpr σ rule.lhs) (substExpr σ rule.rhs)

def CanonicalTableValid (E : CryptoCongruence) : Prop :=
  ∀ rule ∈ canonicalRuleTable, RuleValidIn E rule
```

#### Mathematical Analysis
`RuleValidIn E rule` quantifies universally over **all** substitutions `σ : List (String × CryptoExpr)` with **no freshness, non-occurrence, distinctness, or non-zero side conditions**:
1. Instantiating `rw_dead_sample_elim` with `body ↦ e` gives `sample "k" "BitVec" e ≡ e` **even when `"k"` occurs free in `e`**!
2. Instantiating `rw_otp_mask_elim` with `m ↦ var "k"` gives `sample "k" "BitVec" (k ⊕ k) ≡ sample "k" "BitVec" k`, while `rw_xor_self` + congruence gives `sample "k" "BitVec" (k ⊕ k) ≡ sample "k" "BitVec" 0 ≡ 0`. Combining these yields **`0 ≡ var "k"`**.
3. For **any** expression `e : CryptoExpr`:
   $$e \equiv \text{sample } k.\ e \equiv \text{sample } k.\ (e \oplus 0) \equiv \text{sample } k.\ (e \oplus k) \equiv \text{sample } k.\ k \equiv k.$$
   By transitivity and symmetry, **`E.equiv e₁ e₂` holds for EVERY pair `e₁, e₂ : CryptoExpr`** (including `0 ≡ 1` and `m ≡ ⊥`).
4. Independently, `rw_aead_aad_mismatch_reject` omits `ad1 ≠ ad2`, so instantiating `ad1 ↦ ad, ad2 ↦ ad` proves `aead_dec k n ad (aead_enc k n ad m) ≡ ⊥` directly via `replayCryptoExprSteps`.
5. Consequently, **the only `CryptoCongruence` satisfying `CanonicalTableValid E` is the trivial total relation `E.equiv _ _ := True`**. All **14** top-level soundness theorems across `CryptoExpr.lean`, `HopProof.lean`, `GameIrSoundness.lean`, and `AeneasCertCheck.lean` that assume `(hE : CryptoExpr.CanonicalTableValid E)` assert nothing beyond `True`.

#### Live Lean 4 Witness (Executed via `lake env lean`, Exit Code 0)
```lean
theorem canonicalTableValid_collapses_all (E : CryptoExpr.CryptoCongruence)
    (hE : CryptoExpr.CanonicalTableValid E) :
    ∀ e₁ e₂ : CryptoExpr, E.equiv e₁ e₂ := by
  ... -- proved using rw_dead_sample_elim, rw_otp_mask_elim, rw_xor_mask_left_elim,
      -- rw_xor_self, rw_xor_zero_right

-- Executable replay witnesses (both reduce to `true` by `decide` / `simp`):
theorem replay_otp_self_to_zero : ... = true := by decide
theorem replay_otp_self_to_k    : ... = true := by decide
theorem replay_aead_some_eq_bot (m : CryptoExpr) : ... = true := by simp [...]
-- Output of `#print axioms canonicalTableValid_collapses_all`:
-- 'canonicalTableValid_collapses_all' depends on axioms: [propext]
```

#### Proposed Fix
1. Extend `RewriteRule` with an explicit executable `sideCond : List (String × CryptoExpr) → Bool` (checking capture-avoiding freshness `!freeVars body |>.contains "k"`, `ad1 ≠ ad2`, `m ≠ 0` / invertibility in `Zq`, etc.) checked in `applyRuleRoot` and required in `RuleValidIn`.
2. Prove a **non-triviality / adequacy theorem** by constructing a concrete semantic `CryptoCongruence` (e.g., over finite `FinSPMF` distributions) that satisfies `CanonicalTableValid E` AND `¬ E.equiv (.const .zero) (.const .one)` — making equational collapse impossible in CI.

---

### `R2-LEAN-02` — 10 Vacuous "Soundness" Theorems Proved by `cases` on `false = true` (4 Audited in `AxiomAudit.lean`)

- **Class:** `SOUND-FP`
- **Severity:** **CRITICAL**
- **Confirmation:** Confirmed via live Lean 4.16.0 proofs (`vacuous_hcoeff_evidence`, `vacuous_indiff_evidence`, `vacuous_agm_evidence`, `vacuous_bad_event_v1`, `vacuous_statistical_v1`, `vacuous_qrom_o2h_v1`, `vacuous_bad_event_v2`, `vacuous_hcoeff_v2` all prove `False`; `#print axioms vacuous_bad_event_v2` = `[propext]`).
- **Locations:**
  - `lean/ProofOven/Kernel/HopProof.lean:511-534, 699-742, 782-814` (`HopEvidence.isValidFor`, `hop_chain_bad_event_sound`, `hop_chain_statistical_sound`, `hop_chain_qrom_o2h_sound`, `hop_chain_hcoeff_sound`, `hop_chain_indiff_sound`, `hop_chain_agm_sound`)
  - `lean/ProofOven/Kernel/HCoeff.lean:600-605` (`hcoeff_evidence_bound_sound`)
  - `lean/ProofOven/Kernel/Indiff.lean:222-227` (`indiff_evidence_bound_sound`)
  - `lean/ProofOven/Kernel/Agm.lean:692-697` (`agm_evidence_bound_sound`)
  - `lean/ProofOven/Kernel/HopProofV2.lean:453, 519` (`HopEvidenceV2.isValidFor` on `.badEventV2` and `.hCoeffV2`)
  - `lean/ProofOven/Metatheory/GameIrSoundness.lean:511-530` (`bad_event_v2_sound`)
  - `lean/ProofOven/Metatheory/AxiomAudit.lean:281-283, 328` (explicitly `#print axioms`-auditing `hcoeff_evidence_bound_sound`, `indiff_evidence_bound_sound`, `agm_evidence_bound_sound`, and `bad_event_v2_sound`!)

#### Quoted Definitions
In `lean/ProofOven/Kernel/HopProof.lean:511-534`:
```lean
def HopEvidence.isValidFor : HopEvidence → RatBound → Bool
  | .badEvent _, _    => false
  | .statistical _, _ => false
  | .qromO2h _, _     => false
  | .hCoeff _, _      => false
  | .indiff _, _      => false
  | .agm _, _         => false
```
In `lean/ProofOven/Kernel/HCoeff.lean:600-605` (identical pattern in `Indiff.lean:222-227`, `Agm.lean:692-697`, `GameIrSoundness.lean:511-530`):
```lean
theorem hcoeff_evidence_bound_sound (ev : HCoeffEvidence) (loss : RatBound)
    (h : (HopEvidence.hCoeff ev).isValidFor loss = true) :
    ev.badProbBound.add ev.goodRatioDefect ≤ loss := by
  simp [HopEvidence.isValidFor] at h
```
And in `lean/ProofOven/Kernel/HopProofV2.lean:453, 519`:
```lean
  | .badEventV2 _ _ _ => false
  | .hCoeffV2 _ _ _ _ => false
```
With `lean/ProofOven/Metatheory/GameIrSoundness.lean:511-530`:
```lean
theorem bad_event_v2_sound ...
    (h : (HopEvidenceV2.badEventV2 badFlag prBadProof bound).isValidFor
           games assumps gFrom gTo loss = true) :
    gFrom.stmts.length = gTo.stmts.length ∧ bound ≤ loss := by
  simp [HopEvidenceV2.isValidFor] at h
```

#### Mathematical Analysis
All 10 theorems have hypothesis `false = true` (which is provably equivalent to `False`) and discharge their conclusions by `ex falso quodlibet` (`simp [...] at h`). Worse, `Metatheory/AxiomAudit.lean` explicitly registers four of these vacuous theorems (`hcoeff_evidence_bound_sound`, `indiff_evidence_bound_sound`, `agm_evidence_bound_sound`, `bad_event_v2_sound`) in the zero-axiom audit gate, creating a false signal that these 6 proof techniques are kernel-verified when in fact **no certificate can ever satisfy their hypotheses** and their proofs never inspect any mathematical property of `ev` or `prBadProof`.

#### Live Lean 4 Witness (Executed via `lake env lean`, Exit Code 0)
```lean
theorem vacuous_bad_event_v2 (games : List (String × GameIr)) (assumps : List String)
    (gFrom gTo : GameIr) (loss : RatBound) (flag : String) (p : PrBadProof) (b : RatBound)
    (h : (HopEvidenceV2.badEventV2 flag p b).isValidFor games assumps gFrom gTo loss = true) :
    False := by
  simp [HopEvidenceV2.isValidFor] at h
-- Output of `#print axioms vacuous_bad_event_v2`:
-- 'vacuous_bad_event_v2' depends on axioms: [propext]
```
All 8 variants (`vacuous_hcoeff_evidence`, `vacuous_indiff_evidence`, `vacuous_agm_evidence`, `vacuous_bad_event_v1`, `vacuous_statistical_v1`, `vacuous_qrom_o2h_v1`, `vacuous_bad_event_v2`, `vacuous_hcoeff_v2`) compile cleanly to `False`.

#### Proposed Fix
1. Either implement real executable checkers for `.badEventV2` / `.hCoeffV2` / `.indiff` / `.agm` / `.qromO2h` (paired with a non-vacuity witness theorem `∃ cert, isValidFor cert = true`) OR delete these 10 vacuous theorems and remove them from `AxiomAudit.lean` until real checkers exist.
2. Add a CI/audit invariant: every soundness theorem `checker x = true → P x` audited by `AxiomAudit.lean` must be paired with an inhabited witness `∃ x, checker x = true` proving non-vacuity.

---

### `R2-LEAN-03` — `CoreV3.checkReductionCertV3` Decouples `ddhRealComposed` from `ddhIdealComposed`, Certifying `return true`

- **Class:** `SOUND-FP`
- **Severity:** **CRITICAL**
- **Confirmation:** Confirmed via live Lean 4.16.0 proof (`forged_reduction_cert_accepted` = `true` and `forged_reduction_realGame_wins_100pct` = `rfl`; `#print axioms forged_reduction_cert_accepted` = `[propext, Quot.sound]`).
- **Location:** `lean/ProofOven/Kernel/CoreV3.lean:3018-3050` (`ReductionCertV3`, `checkReductionCertV3`, `checkReductionCertV3_sound`).

#### Quoted Definitions
In `lean/ProofOven/Kernel/CoreV3.lean:3018-3050`:
```lean
structure ReductionCertV3 where
  realGame : CoreProg
  ddhRealComposed : CoreProg
  ddhIdealComposed : CoreProg
  realSteps : List EquivStepV3
  idealSteps : List IdealStepV3
  coreDigest : String
  deriving Repr, DecidableEq

def checkReductionCertV3 (cert : ReductionCertV3) : Bool :=
  checkEquivSteps cert.realGame cert.ddhRealComposed cert.realSteps &&
  checkIdealHalf cert.ddhIdealComposed cert.idealSteps

theorem checkReductionCertV3_sound (cert : ReductionCertV3)
    (h : checkReductionCertV3 cert = true) :
    ∀ (Γ : CycGroup) (A : CoreAdversary Γ),
      evalProg Γ A emptyEnv cert.realGame =
        evalProg Γ A emptyEnv cert.ddhRealComposed ∧
      2 * evalProg Γ A emptyEnv cert.ddhIdealComposed =
        totalOutcomes Γ A cert.ddhIdealComposed := by ...
```

#### Mathematical Analysis
A DDH reduction security proof for a real game $G_{\text{real}}$ requires **three** facts:
1. $G_{\text{real}} \equiv R(\text{DDH}_{\text{real}})$
2. $R(\text{DDH}_{\text{ideal}}) \equiv G_{\text{ideal}}$ (with $\Pr[G_{\text{ideal}} = 1] = 1/2$)
3. **The same reduction $R$** is plugged into $\text{DDH}_{\text{real}} = (g^a, g^b, g^{ab})$ in (1) and into $\text{DDH}_{\text{ideal}} = (g^a, g^b, g^c)$ in (2), so that $|\Pr[G_{\text{real}} = 1] - 1/2| = |\Pr[R(\text{DDH}_{\text{real}}) = 1] - \Pr[R(\text{DDH}_{\text{ideal}}) = 1]| \le \text{Adv}_{\text{DDH}}(R \circ A)$.

`checkReductionCertV3` checks (1) and (2) on two **completely independent, unconstrained fields** `cert.ddhRealComposed` and `cert.ddhIdealComposed`, and **never checks (3)**! It also never checks `!cert.coreDigest.isEmpty`. As a result, setting `realGame = ddhRealComposed = [.returnBool (.boolLit true)]` (where every adversary wins with probability **100%**) and setting `ddhIdealComposed` to an unrelated coin-flip game passes `checkReductionCertV3 = true` and satisfies `checkReductionCertV3_sound`!

*(Note: `CoreV3.lean`'s individual algebraic/masking steps `applySteps_sound` and `evalProg_uniformGroupMask` are mathematically genuine; the soundness break is specifically in the top-level `ReductionCertV3` reduction composition interface. Also note: `CoreAdversary.choose` and `guess` are deterministic functions of group elements/messages, which is weaker than stateful randomized adversaries unless randomness is threaded via extra coins.)*

#### Live Lean 4 Witness (Executed via `lake env lean`, Exit Code 0)
```lean
def brokenRealGame : CoreProg := [.returnBool (.boolLit true)]
def unrelatedIdealGame : CoreProg :=
  [.letBind "g" (.boolLit false), .sampleBool "b", .returnBool (.eqBool (.var "g") (.var "b"))]

def forgedReductionCert : ReductionCertV3 where
  realGame := brokenRealGame
  ddhRealComposed := brokenRealGame
  ddhIdealComposed := unrelatedIdealGame
  realSteps := []
  idealSteps := []
  coreDigest := ""

theorem forged_reduction_cert_accepted :
    checkReductionCertV3 forgedReductionCert = true := by decide

theorem forged_reduction_realGame_wins_100pct (Γ : CycGroup) (A : CoreAdversary Γ) :
    evalProg Γ A emptyEnv forgedReductionCert.realGame =
    totalOutcomes Γ A forgedReductionCert.realGame := rfl
-- Output of `#print axioms forged_reduction_cert_accepted`:
-- 'forged_reduction_cert_accepted' depends on axioms: [propext, Quot.sound]
```

#### Proposed Fix
Replace the two separate fields `ddhRealComposed` / `ddhIdealComposed` with a single `reduction : CoreReduction` (a program parameterized by DDH challenge variables `(X, Y, Z)` with no direct access to exponents `(a, b, c)`), compute `ddhRealComposed := composeDdhReal cert.reduction` and `ddhIdealComposed := composeDdhIdeal cert.reduction` inside the Lean kernel, enforce `!cert.coreDigest.isEmpty`, and prove the end-to-end bound `natDist (2 * evalProg realGame) total ≤ 2 * ddhAdv Γ (wrapAdv reduction A)`.

---

### `R2-LEAN-04` — `CoreV3Sim.checkSimCertV3` Never Binds `corruptedParties` or a Protocol AST and Omits Honest Outputs

- **Class:** `SOUND-FP`
- **Severity:** **CRITICAL**
- **Confirmation:** Confirmed via live Lean 4.16.0 proof (`forged_all_corrupt_sim_accepted` = `true` and `forged_all_corrupt_sim_holds : SimCertHolds forgedAllCorruptSimCert`; `#print axioms forged_all_corrupt_sim_holds` = `[propext, Quot.sound]`).
- **Location:** `lean/ProofOven/Kernel/CoreV3Sim.lean:503-645` (`SimCaseCert`, `SimCertV3`, `checkCaseCert`, `checkSimCertV3`, `SimCertHolds`, `checkSimCertV3_sound`).

*(Deduplication note: `DEEP-KRN-01..03` documented Rust lowering bugs in `core_v3_sim.rs`. This finding documents a **new Lean-kernel statement soundness flaw** inside `CoreV3Sim.lean` itself that persists even if the Rust lowering were fixed.)*

#### Quoted Definitions
In `lean/ProofOven/Kernel/CoreV3Sim.lean:585-623`:
```lean
def checkCaseCert (p : Nat) (c : SimCaseCert) : Bool :=
  (p > 1) &&
  !c.caseName.isEmpty &&
  !c.realSampleVar.isEmpty &&
  !c.simSampleVar.isEmpty &&
  checkSimStep p c.realSampleVar c.simSampleVar c.realView c.simView c.step

def checkSimCertV3 (cert : SimCertV3) : Bool :=
  (cert.modulus > 1) &&
  !cert.protocolName.isEmpty &&
  !cert.functionalityName.isEmpty &&
  !cert.simDigest.isEmpty &&
  !cert.cases.isEmpty &&
  cert.cases.all (checkCaseCert cert.modulus)

def SimCertHolds (cert : SimCertV3) : Prop :=
  cert.modulus > 1 ∧
  ∀ c ∈ cert.cases,
    (∀ (env : SimEnv) (dist : List Nat → Bool),
      evalDist cert.modulus c.realSampleVar env c.realView dist =
      evalDist cert.modulus c.simSampleVar env c.simView dist) ∨ ...
```

#### Mathematical Analysis
Inside `CoreV3Sim.lean` itself, there are three fundamental specification flaws:
1. **`corruptedParties`, `threshold`, and `totalParties` are completely unused metadata:** `checkCaseCert` never reads `c.corruptedParties`, and `checkSimCertV3` never checks `cert.threshold < cert.totalParties`, `c.corruptedParties.length ≤ cert.threshold`, or that every corrupted subset `|C| ≤ t` is covered. Even a **3-of-3 all-corrupted Shamir** certificate (`totalParties = 3, threshold = 3, corruptedParties = [1, 2, 3]`) passes `checkSimCertV3 = true` and `SimCertHolds` by providing a single-share `realView`.
2. **No protocol AST or multi-party view extraction:** `SimCertV3` does not contain a protocol program `π`, so the Lean kernel has no proof that `c.realView` is actually the adversary's view in `π` for `c.corruptedParties`.
3. **Missing joint `(View, Output_honest)` distribution:** By Lindell (2017, §4.1), semi-honest simulation security for randomized functionalities (and multi-party protocols with correlated honest outputs) requires indistinguishability of the **joint** distribution $(\text{View}_C^{\pi}(x), \text{Output}_{\text{honest}}^{\pi}(x)) \approx (\text{Sim}(x_C, f_C(x)), f_{\text{honest}}(x))$. `SimCertHolds` only checks marginal equality of `realView` vs `simView`, which fails to detect protocols where honest outputs correlate with the simulated transcript (e.g., Shamir reconstruction with an inconsistent share).

#### Live Lean 4 Witness (Executed via `lake env lean`, Exit Code 0)
```lean
def forgedAllCorruptSimCert : SimCertV3 where
  protocolName := "BrokenShamir3of3"
  functionalityName := "F_SecretShare"
  modulus := 17
  totalParties := 3
  threshold := 3
  declaredLeakage := []
  cases := [
    { caseName := "all_3_corrupted"
      corruptedParties := [1, 2, 3]
      realSampleVar := "r"
      simSampleVar := "sim_r"
      realView := .modAdd (.honestInput "P1") (.modMul (.sampleVar "r") (.constNat 1))
      simView := .sampleVar "sim_r"
      step := .shamirLinearMask "P1" 1 1 }
  ]
  simDigest := "deadbeef"

theorem forged_all_corrupt_sim_accepted :
    checkSimCertV3 forgedAllCorruptSimCert = true := by decide

theorem forged_all_corrupt_sim_holds :
    SimCertHolds forgedAllCorruptSimCert :=
  checkSimCertV3_sound forgedAllCorruptSimCert forged_all_corrupt_sim_accepted
-- Output of `#print axioms forged_all_corrupt_sim_holds`:
-- 'forged_all_corrupt_sim_holds' depends on axioms: [propext, Quot.sound]
```

#### Proposed Fix
1. Enforce `cert.threshold < cert.totalParties`, `c.corruptedParties.length ≤ cert.threshold`, distinct valid party IDs in `1..totalParties`, and full subset coverage (or symmetry reduction) inside `checkSimCertV3`.
2. Represent the multi-party protocol AST inside `SimCertV3`, derive `realView` and `honestOutputs` directly from executing the protocol for each corruption set `C`, and strengthen `SimCertHolds` to equate the **joint** `(View_C, Output_honest)` distribution.

---

### `R2-LEAN-05` — `GameIrSoundness.lean` Never Mentions `evalGame` + 5 Live `ProofCertificateV2.check = true` Semantic Breaks

- **Class:** `SOUND-FP` / `SELF-ASSERTED`
- **Severity:** **CRITICAL**
- **Confirmation:** Confirmed via 5 live Lean 4.16.0 proofs (`bijCert_accepted` + `bijCert_disjoint_supports`, `loopCert_accepted` + `loopCert_semantic_divergence`, `forgedRedV2Cert_accepted`, `forgedLeanWitnessCert_accepted`, `deadAssignElim_oracle_break`; zero `sorryAx`).
- **Locations:**
  - `lean/ProofOven/Metatheory/GameIrSoundness.lean:169-723` (entire file never calls `GameIr.evalGame`, `evalStmts`, or `evalStmt`!)
  - `lean/ProofOven/Kernel/GameIr.lean:670-677` (`deadAssignElim`), `690-715` (`bijectiveSample`), `778-790` (`loopUnroll`)
  - `lean/ProofOven/Kernel/HopProofV2.lean:350-355` (`HopWitnessStatement` dead code), `408-433` (`resolveAssumptionGames`, `reductionSymTermsOk`), `454-479` (`reductionV2`), `568-571` (`leanWitnessV2`)

#### Mathematical Analysis
`Metatheory/GameIrSoundness.lean` defines `GameIr.evalGame` as its advertised operational semantics, yet **not a single theorem in `GameIrSoundness.lean` ever mentions `evalGame`, `evalStmts`, or `evalStmt`**. Instead, `program_equiv_sound`, `checkHopChainV2_sound`, and `certV2_sound` merely restate syntactic checker preconditions (plus `CanonicalTableValid E`, which is collapsed by `R2-LEAN-01`). Because no semantic soundness proof connects `ProofCertificateV2.check` to `evalGame`, **five distinct semantic soundness breaks** pass `ProofCertificateV2.check = true` (and hence also satisfy `AeneasCertCheck.refinement_soundness`!):

1. **`bijectiveSample` domain escape (`GameIr.lean:690-715`):** Checks only that `inv(fwd(p)) = p` and `fwd(inv(p)) = p` via `CryptoExpr` rewrites, **never checking that `fwd` maps the sampled domain `dom` into `dom`** (nor checking variable capture when substituting `varName ↦ fwdExpr` under `letBind`/`sample`). For `dom = .fin 3` (`{0, 1, 2}`), `p ↦ p ⊕ 5` is a self-inverse involution on `Nat`, yet maps `{0, 1, 2}` onto `{5, 4, 7}` — completely **disjoint** from `{0, 1, 2}` (true TVD = `1.0`, certified loss = `0`)!
2. **`loopUnroll` loop-index variable divergence (`GameIr.lean:778-790`):** `evalLoop` (`GameIr.lean:451-462`) binds `idxVar` in the runtime environment `ρ` (`ρ.set idxVar i`) at each iteration, whereas `applyPrhlStep (.loopUnroll ...)` substitutes `idxVar` syntactically inside the body without writing `idxVar` to `ρ`. After the loop, `ret (var "i")` evaluates to `0` in `gLoopFrom` (`evalGame`) vs `99` in `gLoopTo`, yet `loopCert.check = true` with loss `0`!
3. **`reductionV2` custom-assumption override + empty symbolic term bypass (`HopProofV2.lean:408-433, 454-479`):**
   - `resolveAssumptionGames` prioritizes `customAssumptionGames : Option (GameIr × GameIr)` **over** the canonical table, allowing any certificate declaring `"DDH"` to substitute `customAssumptionGames := some ([ret 0], [ret 1])`!
   - Even worse, `reductionSymTermsOk` (`L429-433`) returns `true` whenever `posTerms.isEmpty` (i.e., when `loss` is a tiny constant `1/2^128` with **zero** `Adv(DDH)` symbolic term!), certifying `[ret 0] ~_{1/2^128} [ret 1]` under `"DDH"` with no `Adv(DDH)` in the claimed bound!
4. **`leanWitnessV2` self-asserted boolean bypass (`HopProofV2.lean:568-571`):**
   ```lean
   | .leanWitnessV2 _ liveVerified =>
       liveVerified
   ```
   `HopWitnessStatement` (`L350-355`) is completely unused dead code; passing `liveVerified := true` with any bogus theorem name `"NonExistentTheorem"` certifies `[ret 0] ≡ [ret 1]` with loss `0`!
5. **`deadAssignElim` unsoundness with stateful oracles (`GameIr.lean:670-677`):** `stmtReads (.oracleCall _ _ args)` collects only variables in `args`, ignoring state variables read/written by `evalOracle`. Deleting `s := 42` before `y := O()` passes `replayPrhlSteps = true` while changing `evalGame` output from `42` to `0`!

#### Live Lean 4 Witnesses (Executed via `lake env lean`, Exit Code 0)
```lean
theorem bijCert_accepted : bijCert.check = true := by decide
theorem bijCert_disjoint_supports :
    (GameIr.evalGame 10 emptyOracleSem gBijFrom GameEnv.empty).weight (fun r => r.1 < 3) = 3 ∧
    (GameIr.evalGame 10 emptyOracleSem gBijTo GameEnv.empty).weight (fun r => r.1 < 3) = 0 := by decide

theorem loopCert_accepted : loopCert.check = true := by decide
theorem loopCert_semantic_divergence :
    (GameIr.evalGame 10 emptyOracleSem gLoopFrom GameEnv.empty).weight (fun r => r.1 == 0) = 1 ∧
    (GameIr.evalGame 10 emptyOracleSem gLoopTo GameEnv.empty).weight (fun r => r.1 == 99) = 1 := by decide

theorem forgedRedV2Cert_accepted : forgedRedV2Cert.check = true := by decide
theorem forgedLeanWitnessCert_accepted : forgedLeanWitnessCert.check = true := by decide

theorem deadAssignElim_oracle_break :
    GameIr.replayPrhlSteps gDeadFrom gDeadTo [.deadAssignElim 0] = true ∧
    (GameIr.evalGame 10 oracleReadsS gDeadFrom GameEnv.empty).weight (fun r => r.1 == 42) = 1 ∧
    (GameIr.evalGame 10 oracleReadsS gDeadTo GameEnv.empty).weight (fun r => r.1 == 0) = 1 := by decide
-- `#print axioms`: first 4 depend on NO axioms; `deadAssignElim_oracle_break` depends on [propext, Quot.sound].
```

#### Proposed Fix
1. Prove genuine **denotational soundness** in `GameIrSoundness.lean` directly over `GameIr.evalGame` (`TVD (evalGame gFrom) (evalGame gTo) ≤ loss`).
2. Fix all 5 checker bugs:
   - `bijectiveSample`: require a verified proof/check that `fwdExpr` preserves `dom` (e.g., `mod m`, XOR on `BitVec k` with `mask < 2^k`) and capture-avoiding substitution.
   - `loopUnroll`: preserve final `idxVar` binding (or require `idxVar` is not read after the loop).
   - `reductionV2`: remove `customAssumptionGames` override for canonical assumptions (or bind custom assumptions explicitly in the theorem statement) AND require `posTerms` to contain `adv (assumptionName)` with coefficient ≥ `mult` (reject empty `posTerms`!).
   - `leanWitnessV2`: remove the self-asserted `liveVerified : Bool` bypass; require a genuine Lean proof term (or reject in the standalone certificate checker).
   - `deadAssignElim`: forbid eliminating assignments to variables in an explicit oracle state-footprint set (or any variable live across `.oracleCall`/`.advCall`).

---

### `R2-LEAN-06` — `CoreV3Correct.lean` Empty-Domain Vacuity (`nat 0`) & Unbounded-`Nat` Shift/Mul Overflow

- **Class:** `SOUND-FP` / `TYPE-ERASURE`
- **Severity:** **CRITICAL**
- **Confirmation:** Confirmed via live Lean 4.16.0 proofs (`emptyDomain_certifies_err_cipher`, `broken4BitShift_certifies_exhaustive`, `broken4BitShift_fails_on_bitvec4`; `#print axioms` = `[propext]`).
- **Location:** `lean/ProofOven/Kernel/CoreV3Correct.lean:146-190` (`CDomain.finiteValues`, `domainHolds`), `240-310` (`evalExpr`), `825-835` (`exhaustiveCheck`), `1058-1088` (`checkProof`, `checkProof_sound`).

*(Deduplication note: `DEEP-KRN-08..11` documented `modMul`/`xorScalar` pattern issues and `addMod` missing modulus checks. This finding documents two **new** flaws in `CoreV3Correct.lean`'s core domain & arithmetic semantics.)*

#### Quoted Definitions
In `lean/ProofOven/Kernel/CoreV3Correct.lean:146-190, 260-285, 825-835`:
```lean
def CDomain.finiteValues : CDomain → Option (List CVal)
  | .nat n => some ((List.range n).map CVal.nat)
  | .listOf elem (some len) => ... -- returns `some []` if `elem = .nat 0` and `len > 0`
...
-- Inside `evalExpr`:
  | .shl a b => ... CVal.nat (va <<< vb)   -- UNBOUNDED Nat left shift!
  | .shr a b => ... CVal.nat (va >>> vb)
  | .sub a b => ... CVal.nat (va - vb)     -- TRUNCATED Nat subtraction!
  | .mul a b => ... CVal.nat (va * vb)     -- UNBOUNDED Nat multiplication!
...
def exhaustiveCheck (s : CCScheme) : Bool :=
  ...
  vals.all (fun (m, k) => ... )   -- vacuously `true` when `vals = []`!
```

#### Mathematical Analysis
1. **Empty-domain vacuity:** When `keyDomain := .nat 0` (or `msgDomain := .nat 0`, or `listOf (.nat 0) (some n)` for `n > 0`), `finiteValues = some []` and `domainHolds (.nat 0) v` is `False` (`v < 0`). Consequently, `exhaustiveCheck` iterates over `[]` and returns `true`, certifying a completely broken cipher with `encrypt := .err, decrypt := .err` as `CorrectObligation`! The same vacuity affects `addMod*` and `xor*` proofs when `msgDomain` or `keyDomain` is `.nat 0`.
2. **Unbounded-`Nat` arithmetic & missing bit-width preservation:** `evalExpr` interprets `shl`, `shr`, `add`, `mul`, `xor` over unbounded mathematical `Nat` (and `sub` as Lean truncated `Nat` subtraction where `a - b = 0` for `a < b`), and `SymObligation` never enforces that ciphertexts remain inside a fixed `w`-bit word (`< 2^w`). Thus `encrypt(m, k) = m <<< 1`, `decrypt(c, k) = c >>> 1` on 4-bit messages `msgDomain = .nat 16` passes `checkProof ... .exhaustive = true` because in unbounded `Nat`, `(m <<< 1) >>> 1 = m` for all `m < 16` — even though on 4-bit words `BitVec 4`, `((8#4) <<< 1) >>> 1 = 0#4 ≠ 8#4` (loses the MSB)!

#### Live Lean 4 Witnesses (Executed via `lake env lean`, Exit Code 0)
```lean
def emptyDomainBrokenCipher : CCScheme where
  schemeName := "AllErrorCipher"; kind := .symEnc
  keyDomain := .nat 0; msgDomain := .nat 256
  encrypt := { params := ["m", "k"], body := .err, precondition := none }
  decrypt := { params := ["c", "k"], body := .err, precondition := none }

theorem emptyDomain_certifies_err_cipher :
    checkProof emptyDomainBrokenCipher .exhaustive = true := by decide

def broken4BitShiftCipher : CCScheme where
  schemeName := "Broken4BitShift"; kind := .symEnc
  keyDomain := .nat 1; msgDomain := .nat 16
  encrypt := { params := ["m", "k"], body := .shl (.var "m") (.natLit 1), precondition := none }
  decrypt := { params := ["c", "k"], body := .shr (.var "c") (.natLit 1), precondition := none }

theorem broken4BitShift_certifies_exhaustive :
    checkProof broken4BitShiftCipher .exhaustive = true := by decide

theorem broken4BitShift_fails_on_bitvec4 :
    ((8#4) <<< 1) >>> 1 ≠ (8#4) := by decide
-- `#print axioms`: both depend only on [propext].
```

#### Proposed Fix
1. Add a non-emptiness guard `CDomain.nonEmpty : CDomain → Bool` (requiring `n > 0` for `.nat n`, `n ≥ 2` for `keyDomain` in non-trivial schemes, and checking `nonEmpty` on every domain in `checkProof` before accepting ANY proof constructor).
2. Add explicit bit-width parameters to `shl`/`shr`/`add`/`sub`/`mul` (or explicit `bvMask w` / `BitVec w` value semantics) so fixed-width overflow cannot silently succeed over unbounded `Nat`.

---

### `R2-LEAN-07` — `AsyncUC.lean`: Unconstrained Outer `Sim` Makes `AsyncUC_Realizes` Trivially True for ANY Protocol + Shared `CoinTape`

- **Class:** `SOUND-FP`
- **Severity:** **CRITICAL**
- **Confirmation:** Confirmed via live Lean 4.16.0 proofs (`async_uc_realizes_trivial_any_protocol`, `broken_proto_realizes_ideal_null_zero_loss`, `env_reads_protocol_secret_coins`; `#print axioms` = `[propext, Quot.sound]` / `[propext]`).
- **Location:** `lean/ProofOven/Kernel/AsyncUC.lean:138-158` (`AsyncAdapter`, `AsyncComp`), `189-203` (`runAsyncLoop`), `434-439` (`AsyncUC_Realizes`).

#### Quoted Definitions
In `lean/ProofOven/Kernel/AsyncUC.lean:138-158, 189-203, 434-439`:
```lean
structure AsyncAdapter (EnvIn EnvOut FIn FOut : Type) where
  State : Type
  init  : State
  onIn  : State → CoinTape → Sched → AsyncMsg EnvIn → State × Option (AsyncMsg FIn)
  onOut : State → CoinTape → Sched → FOut → State × Option EnvOut

def AsyncComp (Sim : AsyncAdapter EnvIn EnvOut FIn FOut)
    (F : AsyncMachine FIn FOut) : AsyncMachine EnvIn EnvOut where
  ...
  step := fun (sSt, fSt) coins sched budget msg =>
    let (sSt1, optToF) := Sim.onIn sSt coins sched msg
    match optToF with
    | none => ((sSt1, fSt), none)
    | some fMsg =>
        let (fSt', optFromF) := F.step fSt coins sched budget fMsg
        match optFromF with
        | none => ((sSt1, fSt'), none)
        | some fOut =>
            let (sSt2, optToEnv) := Sim.onOut sSt1 coins sched fOut
            ((sSt2, fSt'), optToEnv)

def runAsyncLoop (M : AsyncMachine EnvIn EnvOut) (Z : AsyncEnv EnvIn EnvOut)
    (sched : Sched) (coins : CoinTape) ... :=
  ... let (zSt', optMsg) := Z.next zSt coins sched lastOut ...
  ... let (mSt', optOut) := M.step mSt coins sched tok'.budget msg ...

def AsyncUC_Realizes (π : AsyncMachine EnvIn EnvOut) (F : AsyncMachine FIn FOut)
    (Sim : AsyncAdapter EnvIn EnvOut FIn FOut) (eps : NonNegRat) : Prop :=
  ∀ (Z : AsyncEnv EnvIn EnvOut) (sched : Sched) (N coinBits : Nat),
    distAdv (runAsync π Z sched N) (runAsync (AsyncComp Sim F) Z sched N) coinBits ≤ eps
```

#### Mathematical Analysis
There are **two independent foundational breaks** in `AsyncUC.lean`'s UC model:
1. **Unconstrained outer `Sim` trivializes `AsyncUC_Realizes`:** In Canetti's UC framework, honest parties' I/O ports connect **directly** between `Z` and `F` (`Dummy` parties); the simulator `Sim` sits **only** on the adversarial/network port and cannot intercept honest inputs or forge honest outputs. In `AsyncUC.lean`, `Sim : AsyncAdapter EnvIn EnvOut FIn FOut` sits **directly in front of the entire `(EnvIn, EnvOut)` interface**! Therefore, for **EVERY** budget-independent protocol `π` (including `brokenSecretLeakProto`, which leaks every honest party's secret input verbatim) and **EVERY** responsive ideal functionality `F` (including `idealNullFunc : AsyncMachine Unit Unit`), a `cheatingSim π` simply runs `π` internally inside `onIn`, sends a dummy trigger to `F`, ignores `F`'s response in `onOut`, and returns `π`'s cached output — achieving **`AsyncUC_Realizes π F (cheatingSim π) 0` with ZERO distinguishing advantage!** Consequently, `async_uc_universal_composition` composes a vacuous security notion.
2. **Environment `Z` and protocol `π` share the exact same `CoinTape`:** In `runAsyncLoop` (`L193-201`), the **same** `coins : CoinTape` is passed to both `Z.next` and `M.step`. Thus `Z` can directly read `π`'s secret random coins (`coins 0`, `coins 1`, ...), breaking even a one-time pad (`otpProto` with `coinSniffingEnv` wins with probability `1` for EVERY `sched` and `coins`).

#### Live Lean 4 Witnesses (Executed via `lake env lean`, Exit Code 0)
```lean
theorem async_uc_realizes_trivial_any_protocol {EnvIn EnvOut FIn FOut : Type}
    (π : AsyncMachine EnvIn EnvOut)
    (hπ_no_bud : ∀ s c sc b₁ b₂ m, π.step s c sc b₁ m = π.step s c sc b₂ m)
    (F : AsyncMachine FIn FOut) (dummyIn : FIn)
    (hF_resp : ∀ fSt c sc bud m, (F.step fSt c sc bud m).2.isSome = true) :
    AsyncUC_Realizes π F (cheatingSim π dummyIn) NonNegRat.zero := ...

theorem broken_proto_realizes_ideal_null_zero_loss :
    AsyncUC_Realizes brokenSecretLeakProto idealNullFunc
      (cheatingSim brokenSecretLeakProto ()) NonNegRat.zero := ...

theorem env_reads_protocol_secret_coins (sched : Sched) (coins : CoinTape) :
    runAsync otpProto coinSniffingEnv sched 2 coins = true := ...
-- `#print axioms`: [propext, Quot.sound] and [propext].
```

#### Proposed Fix
1. Split the interface into explicit **honest I/O ports** (`HonIn / HonOut`, routed directly between `Z` and `F` via transparent dummy parties) and **adversarial/network ports** (`AdvIn / AdvOut`, the only port `Sim` is allowed to wrap).
2. Partition `CoinTape` into disjoint coin tapes (`coinsZ` for `Z`, `coinsM` for `π`/`F`, `coinsSim` for `Sim`) so `Z` cannot inspect protocol randomness.

---

### `R2-LEAN-08` — `CoreV3Hybrid.lean`: Factor-of-2 IND-CPA Advantage Scale Mismatch & Duplicate Assumption Acceptance

- **Class:** `SOUND-FP`
- **Severity:** **HIGH**
- **Confirmation:** Confirmed via live Lean 4.16.0 proofs (`hybrid_factor_of_2_witness` and `dupAssumpHybridCert_accepted`; `#print axioms hybrid_factor_of_2_witness` = `[propext, Quot.sound]`).
- **Location:** `lean/ProofOven/Kernel/CoreV3Hybrid.lean:254-305` (`hybridReal`, `hybridIdeal`, `kemAdv`, `demAdv`, `hybrid_kem_dem_ind_cpa_bound`), `456-487` (`checkHybridCertV3`, `checkHybridCertV3_sound`).

#### Quoted Definitions
In `lean/ProofOven/Kernel/CoreV3Hybrid.lean:294-305, 456-487`:
```lean
theorem hybrid_kem_dem_ind_cpa_bound (M : KemDemModel) :
    natDist (hybridReal M) (hybridIdeal M) ≤ kemAdv M + demAdv M := ...

def checkHybridCertV3 (cert : HybridCertV3) : Bool :=
  !cert.protocolName.isEmpty &&
  !cert.kemParam.isEmpty &&
  !cert.demParam.isEmpty &&
  !cert.coreDigest.isEmpty &&
  cert.assumptions.contains cert.kemParam &&
  cert.assumptions.contains cert.demParam &&
  (cert.claimedKemCoeff >= 1) &&
  (cert.claimedDemCoeff >= 1)

theorem checkHybridCertV3_sound (cert : HybridCertV3)
    (h : checkHybridCertV3 cert = true) :
    ∀ (M : KemDemModel),
      natDist (hybridReal M) (hybridIdeal M) ≤
        cert.claimedKemCoeff * kemAdv M + cert.claimedDemCoeff * demAdv M := ...
```

#### Mathematical Analysis
First, to be clear on our audit check: **`kemAdv` and `demAdv` ARE genuinely defined semantically** from real KEM-IND and DEM-IND games (`evalHybridG0`, `evalHybridG1`, `evalHybridG2`), NOT tautological structure fields! The triangle inequality `natDist (hybridReal M) (hybridIdeal M) ≤ kemAdv M + demAdv M` is algebraically valid.

However, there are **two subtle soundness flaws** in the statement & checker:
1. **Factor-of-2 (1-bit) advantage-scaling mismatch:**
   - The LHS `natDist (hybridReal M) (hybridIdeal M) / total` equals $|\Pr[\text{Win}_{G_0}] - \tfrac{1}{2}| = \tfrac{1}{2}\,\text{Adv}^{\text{IND-CPA}}_{\text{bit}}(A)$ (range $[0, \tfrac{1}{2}]$), where $\text{Adv}^{\text{IND-CPA}}_{\text{bit}}(A) = |2\Pr[\text{Win}_{G_0}] - 1| \in [0, 1]$.
   - Meanwhile, on the RHS, `kemAdv M / total` = $|\Pr[G_0 = 1] - \Pr[G_1 = 1]|$ and `demAdv M / total` = $|\Pr[G_1 = 1] - \Pr[G_2 = 1]|$ are distinguishing advantages in $[0, 1]$ (where $G_0, G_1$ are bit-guessing games whose win rates lie in $[0, 1]$, so `natDist G0 G1 / total` can be at most `1/2` when `G1` is ideal at `1/2` and `G0` is `1`!).
   - In standard IND-CPA hybrid composition (Cramer–Shoup 2003, Thm 5), $\text{Adv}^{\text{IND-CPA}}_{\text{bit}}(\text{Hybrid}) \le 2\,\text{Adv}^{\text{IND-CPA}}_{\text{KEM}} + \text{Adv}^{\text{IND-CPA}}_{\text{DEM}}$ (or `2 * kemAdv + 2 * demAdv` under the `[0, 1]` bit-guessing convention). Because `checkHybridCertV3` accepts `claimedKemCoeff := 1, claimedDemCoeff := 1` (and `instantiateHybridPKE` sets both to `1`), any downstream tool interpreting `claimedKemCoeff = 1` as $\text{Adv}^{\text{IND-CPA}}_{\text{bit}} \le 1 \cdot \text{Adv}_{\text{KEM}} + 1 \cdot \text{Adv}_{\text{DEM}}$ understates the true advantage by a **factor of 2** (witnessed by `factor2Model`: `Pr[Win] = 1` so $\text{Adv}^{\text{IND-CPA}}_{\text{bit}} = 1$, while `kemAdv / total = 1/2` and `demAdv = 0`!).
2. **Duplicate assumption acceptance & discarded metadata:** `checkHybridCertV3` checks `assumptions.contains kemParam && assumptions.contains demParam` without checking `cert.kemParam != cert.demParam`, accepting a single assumption `["SAME_ASSUMP"]` for both KEM and DEM. Moreover, `checkHybridCertV3_sound` completely discards `cert.assumptions`, `cert.kemParam`, `cert.demParam`, and `cert.coreDigest` from its conclusion.

#### Live Lean 4 Witnesses (Executed via `lake env lean`, Exit Code 0)
```lean
-- Broken KEM that leaks key in ciphertext + perfect OTP DEM:
-- Pr[G0 = 1] = 1  =>  Adv_{IND-CPA}^{bit} = |2*1 - 1| = 1
-- yet kemAdv / total = 1/2 and demAdv = 0!
theorem hybrid_factor_of_2_witness :
    hybridReal factor2Model = totalHybridOutcomes factor2Model ∧
    2 * hybridIdeal factor2Model = totalHybridOutcomes factor2Model ∧
    2 * kemAdv factor2Model = totalHybridOutcomes factor2Model ∧
    demAdv factor2Model = 0 := by decide

theorem dupAssumpHybridCert_accepted :
    checkHybridCertV3 { dupAssumpHybridCert with assumptions := ["SAME_ASSUMP"] } = true := by decide
-- `#print axioms hybrid_factor_of_2_witness`: [propext, Quot.sound].
```

#### Proposed Fix
1. Standardize the advantage convention explicitly in `CoreV3Hybrid.lean`: either express the theorem in `[0, 1]` bit-guessing advantage (`natDist (2 * hybridReal M) total ≤ 2 * kemAdv M + 2 * demAdv M` requiring `claimedKemCoeff ≥ 2` for `[0, 1]` KEM distinguishing advantage) or rename/type-tag the bound as `HalfBitGuessAdv` so callers cannot confuse `[0, 1/2]` with `[0, 1]`.
2. Require `cert.kemParam != cert.demParam` (or an explicit joint-assumption flag) in `checkHybridCertV3`.

---

### `R2-LEAN-09` — `DensitySem.lean` Models Only Classical Diagonal Distributions (`traceDist = 0` on Orthogonal Quantum States) & Tautological O2H/FO/BB84 Wrappers

- **Class:** `LABEL-ONLY` / `SOUND-FP`
- **Severity:** **HIGH**
- **Confirmation:** Confirmed via live Lean 4.16.0 proof (`orthogonal_pure_states_zero_traceDist`: zero axioms!).
- **Locations:**
  - `lean/ProofOven/DensitySem.lean:947` (`DensityState`), `1053` (`KrausOp`), `1197` (`traceDist`), `1284-1310` (`densityOfPure`), `1666-1710` (`DensityO2hChain`, `sc_o2h_density_sound`, `unruh_o2h_density_sound`), `1730-1804` (`FoKemCcaDensityInstance`, `fo_kem_cca_density_discharge`, `Bb84ComposableInstance`, `bb84_composable_trace_dist_bound`)
  - `lean/ProofOven/Quantum.lean:314-354` (`FoQromIndCcaModel`, `fo_qrom_ind_cca_bound`)

#### Quoted Definitions
In `lean/ProofOven/DensitySem.lean:947-952, 1197-1202, 1284-1305, 1740-1790`:
```lean
structure DensityState (d : Nat) where
  prob : Fin d → NonNegRat
  trace_eq_one : sumRatFin prob = NonNegRat.one

def traceDist {d : Nat} (ρ σ : DensityState d) : NonNegRat :=
  (sumRatFin (fun i => NonNegRat.absDiff (ρ.prob i) (σ.prob i))).mul NonNegRat.half

def densityOfPure {d : Nat} (ψ : PureState d) : DensityState d where
  prob := fun i => (ψ.amp i).sqAbs   -- DISCARDS ALL OFF-DIAGONAL PHASES/COHERENCES!
  ...
```
And in `DensitySem.lean:1740-1804` (and identically in `Quantum.lean:314-354`):
```lean
structure FoKemCcaDensityInstance (d : Nat) where
  ...
  hTriangle   : traceDist ρ_real ρ_ideal ≤ traceDist ρ_real ρ_mid + traceDist ρ_mid ρ_ideal -- (or Adv fields)
  hO2hUpper   : ...
  hFindToOwCpa : ...
-- Theorem proof is 2 lines of transitivity/monotonicity over the assumed fields!
```

#### Mathematical Analysis
1. **Classical-only density semantics (complete loss of quantum phase & coherence):** Despite the module name `DensitySem` and docstrings claiming quantum density-matrix semantics, `DensityState d` is a classical probability vector `Fin d → NonNegRat`, `KrausOp d` is a classical stochastic transition matrix (not $\sum_k E_k^\dagger E_k = I$ on $\mathbb{C}^{d \times d}$), and `traceDist` is classical total variation distance $\frac{1}{2}\sum_i |p_i - q_i|$ — NOT quantum trace distance $\frac{1}{2}\|\rho - \sigma\|_1$. Applying `densityOfPure` immediately dephases $|\psi\rangle\langle\psi|$ to its diagonal $|a_i|^2$: two **orthogonal** normalized pure states $|+\rangle = \frac{1}{2}(1, 1, 1, 1)$ and $|\psi_\perp\rangle = \frac{1}{2}(1, -1, 1, -1)$ (inner product `0`, true quantum trace distance `1`) map to the **exact same `DensityState 4`** with `DensitySem.traceDist = 0`! Thus `DensitySem` cannot express quantum superposition queries, QROM phase kickback, or BB84 X-basis vs Z-basis disturbance.
2. **Tautological O2H, FO-QROM, and BB84 wrappers:**
   - `DensityO2hChain` (`DensitySem.lean:1666-1710`) assumes the per-step gentle-measurement inequality `hGentle` directly as a structure field without modeling quantum oracle queries or measuring the puncture event `S` in superposition.
   - `FoQromIndCcaModel` (`Quantum.lean:314-354`), `FoKemCcaDensityInstance` (`DensitySem.lean:1730-1765`), and `Bb84ComposableInstance` (`DensitySem.lean:1767-1804`) bundle the exact cryptographic reduction inequalities (`hTriangle`, `hFindToOwCpa`, `hO2hUpper`, `hCorr`, `hSec`) as structure fields; the resulting theorems (`fo_qrom_ind_cca_bound`, `fo_kem_cca_density_discharge`, `bb84_composable_trace_dist_bound`) are 1–4 line rational monotonicity tautologies.

#### Live Lean 4 Witness (Executed via `lake env lean`, Exit Code 0)
```lean
def halfPos : IntRat := ⟨1, 2, by decide⟩
def halfNeg : IntRat := ⟨-1, 2, by decide⟩
def purePlus : PureState 4 where amp := fun _ => halfPos; normalized := by rfl
def pureOrth : PureState 4 where amp := fun i => if i.val % 2 == 0 then halfPos else halfNeg; normalized := by rfl

theorem orthogonal_pure_states_zero_traceDist :
    (SqMatrix.sumIntFin (fun i : Fin 4 => (purePlus.amp i).mul (pureOrth.amp i))).num = 0 ∧
    traceDist (densityOfPure purePlus) (densityOfPure pureOrth) = NonNegRat.zero := by
  constructor <;> rfl
-- `#print axioms orthogonal_pure_states_zero_traceDist`: does not depend on any axioms!
```

#### Proposed Fix
1. Relabel `DensityState` / `KrausOp` honestly as diagonal classical-dephased distributions (or upgrade `DensityState d` to actual Hermitian PSD matrices `Fin d → Fin d → ComplexRat` with Schatten-1 trace norm and Kraus operators satisfying $\sum_k K_k^\dagger K_k = I$).
2. Do not present field-projection tautologies (`fo_qrom_ind_cca_bound`, `fo_kem_cca_density_discharge`, `bb84_composable_trace_dist_bound`) as proved QROM/BB84 reductions; either derive the O2H / FO / BB84 inequalities from actual quantum oracle models or explicitly mark them as axiomatized composition templates.

---

### `R2-LEAN-10` — Abstract/Tautological Theorem Wrappers & `DiscreteGaussBound.compose` Silent-Drop Bug Across 6 Modules

- **Class:** `SELF-ASSERTED` / `LABEL-ONLY`
- **Severity:** **MED**
- **Confirmation:** `(read-only)` (directly verifiable by inspecting 1–4 line proofs in the quoted files).
- **Locations:**
  - `lean/ProofOven/Interop/EcosystemBridges.lean:226-234, 290-338`
  - `lean/ProofOven/Interop/AeneasCertCheck.lean:24-106`
  - `lean/ProofOven/Kernel/Indiff.lean:68-82, 146-163, 202-219`
  - `lean/ProofOven/Kernel/HCoeff.lean:558-597`
  - `lean/ProofOven/Measure.lean:457-468, 572-607`
  - `lean/ProofOven/Metatheory/RewriteSoundness.lean:830-848, 1277-1284, 1730-1770`

#### Detailed Audit Breakdown
1. **`EcosystemBridges.lean:226-234` (`DiscreteGaussBound.compose` math bug):**
   ```lean
   def compose (b₁ b₂ : DiscreteGaussBound) (_hprec : b₁.precBits = b₂.precBits) :
       DiscreteGaussBound where
     sigmaNum := b₁.sigmaNum * b₂.sigmaDen
     sigmaDen := b₁.sigmaDen * b₂.sigmaDen
   ```
   Multiplying both numerator and denominator of `b₁` by `b₂.sigmaDen` produces `(b₁.sigmaNum * b₂.sigmaDen) / (b₁.sigmaDen * b₂.sigmaDen) = b₁.sigmaNum / b₁.sigmaDen` — **silently dropping `b₂.sigmaNum`** instead of combining variances ($\sigma = \sqrt{\sigma_1^2 + \sigma_2^2}$ or summing standard deviations). Additionally, `PolyEvalBridge.sz_bound_valid` (`L290-293`) proves only `p.degree ≤ p.fieldOrder → p.degree * 1 ≤ 1 * p.fieldOrder` (by `omega`, never relating to roots of `p.eval`), and `R1csSoundnessBridge.combine_*` (`L333-338`) are `rfl` on struct fields.
2. **`AeneasCertCheck.lean:24-106` (zero Aeneas code):** Contains zero Aeneas-extracted Rust definitions; the sole inhabitant of `CertCheckRefinement` is `leanReferenceRefinement := id`, and `refinement_soundness` inherits both `R2-LEAN-01` and `R2-LEAN-05`.
3. **`Indiff.lean:68-82, 146-163, 202-219`:** `indiff_composition` is a 2-line application of a structure field `SingleStageContext.lift_indist`; `sponge_capacity_indiff_bound` (`L146-163`) and `merkle_damgard_chop_indiff_bound` (`L202-219`) take `IndiffRealizes` at the tighter bound as an assumption and weaken it (neither formalizes Sponge nor Merkle–Damgård).
4. **`HCoeff.lean:558-597`:** While the abstract `hcoeff_fundamental` theorem (`L220-340`) is genuinely proved over finite transcript spaces, `even_mansour_hcoeff_bound` (`L558-576`) and `aes_gcm_hcoeff_bound` (`L579-597`) assume `S.idealBadProb ≤ p.advBound` and `S.GoodRatioBound` directly as hypotheses — neither formalizes Even–Mansour nor AES-GCM.
5. **`Measure.lean:457-468, 572-607`:** `dp_basic_composition` proves only `SatisfiesRectDP` (product rectangle events `A × B`, weaker than standard differential privacy over arbitrary measurable events `S ⊆ α × β`, and non-adaptive); `laplace_scale_sufficient` and `gaussian_sigma_sufficient` (`L572-607`) are pure rational cross-multiplications with zero connection to `SatisfiesDP` or Laplace/Gaussian distributions.
6. **`RewriteSoundness.lean:830-848, 1277-1284, 1730-1770`:** `rw_dead_sample_elim_zq_sound` (`L830`) and `rw_sample_unused_elim_sound` (`L1277`) lack `0 < q` / `xs ≠ []` preconditions (when `q = 0` or `xs = []`, `uniformZq 0 = []` equates an empty/aborting distribution with `pointWeight 0`, which is only hidden because `FinSPMF.equiv` compares normalized mass or scales by `0`); several Phase 4B/6 theorems (`rw_prf_prg_stretch_equiv_sound`, `rw_aead_aad_mismatch_reject_sound`, `rw_indiff_sim_lazy_perm_sound`, `rw_fo_derand_enc_equiv_sound`, `rw_ro_presample_sound`, `rw_ro_domain_sep_comm_sound`) are 1-line `rfl` / field projections rather than semantic distribution proofs.

#### Proposed Fix
- Fix `DiscreteGaussBound.compose` to combine variances/parameters properly (or remove the misleading `sigmaNum`/`sigmaDen` arithmetic).
- Clearly separate genuine algebraic/measure lemmas from uninstantiated composition templates, add `0 < q` / `xs ≠ []` guards in `RewriteSoundness.lean`, and upgrade `dp_basic_composition` in `Measure.lean` to arbitrary joint events `S : α × β → Bool` (with adaptive second mechanism `M₂ : D → α → FinSPMF β`).

---

### `R2-LEAN-11` — `CoreV3Mac.lean`: Unchecked `coreDigest`, Non-Adaptive Batch Verification Adversary, and Disconnected Soundness Clauses

- **Class:** `INCOMPLETE-SILENT`
- **Severity:** **MED**
- **Confirmation:** `(read-only)`
- **Location:** `lean/ProofOven/Kernel/CoreV3Mac.lean:187-194` (`OracleForgeAdv`), `852-885` (`checkEufCmaCertV3`, `checkEufCmaCertV3_sound`).

#### Quoted Definitions
In `lean/ProofOven/Kernel/CoreV3Mac.lean:187-194, 852-885`:
```lean
structure OracleForgeAdv (D T : Nat) where
  S : Type
  initState : S
  nextQuery : Nat → S → Nat
  onTag : Nat → S → Nat → S
  forgeAttempts : S → List (Nat × Nat)   -- Non-adaptive batch of forgeries AFTER all Tag queries!

def checkEufCmaCertV3 (cert : EufCmaCertV3) : Bool :=
  (cert.tagExpr == .prfEval .key .msg) &&
  !usesKeyOutsidePrf cert.tagExpr &&
  (cert.verifyExpr == .eqTag .tagArg (.prfEval .key .msg)) &&
  cert.checksFreshMsg &&
  (cert.qV > 0) &&
  (cert.claimedGuessDen > 0) &&
  (cert.claimedGuessNum * (2 ^ cert.tagBits) >= cert.claimedGuessDen * cert.qV)
```

#### Mathematical Analysis
`CoreV3Mac.lean`'s internal union-bound and tag-isolation proofs (`evalRealEufCma = evalPrfRealComposed` and `evalIdealRfEufCma ≤ qV / 2^tagBits`) are mathematically genuine (no vacuity or collapse; note `tagBits = 0` yields bound `qV / 1 ≥ 1`, which is loose but mathematically sound, and `evalIdealRfEufCma` filters out `m ∈ Q` via `isFresh`). However, three statement-fidelity gaps remain:
1. **Unchecked `coreDigest`:** `checkEufCmaCertV3` never checks `!cert.coreDigest.isEmpty`, unlike `CoreV3Sim` and `CoreV3Hybrid`.
2. **Non-adaptive verification model:** `OracleForgeAdv` allows adaptive `Tag` queries (`nextQuery`/`onTag`), but **all `qV` verification/forgery attempts are submitted as a single non-adaptive batch `forgeAttempts : S → List (Nat × Nat)`** at the end, with no interleaved `Verify` oracle responses (so an adversary cannot adapt future `Tag` or `Verify` queries based on prior `Verify` accept/reject bits; standard strong EUF-CMA with multiple verification queries allows adaptive interleaving).
3. **Disconnected clauses in `checkEufCmaCertV3_sound`:** Clause 1 quantifies over arbitrary `(F : PrfFamily)` with tag space `F.T`, while Clause 2 fixes tag space `2 ^ cert.tagBits`, and the theorem never combines them into the unified EUF-CMA inequality $\Pr[\text{EUF-CMA}_F(A)] \le \text{Adv}_{\text{PRF}}(F, B_A) + q_V / 2^{\text{tagBits}}$ linking `F.T = 2 ^ cert.tagBits`.

#### Proposed Fix
1. Enforce `!cert.coreDigest.isEmpty` in `checkEufCmaCertV3`.
2. Add a unified corollary in `checkEufCmaCertV3_sound` for `(F : PrfFamily) (hT : F.T = 2 ^ cert.tagBits)` directly bounding `evalRealEufCma` by `prfAdv F + qV / 2^tagBits`.
3. Extend `OracleForgeAdv` to allow interleaved adaptive `Tag` and `Verify` oracle queries (or explicitly document the model as single-phase / non-adaptive-verify EUF-CMA).

---

## 3. Complete 30-Module Lean Soundness Scorecard

Posture legend:
- **Genuine:** Main theorems prove mathematically meaningful statements directly over concrete semantics without vacuity, collapse, or tautological field assumptions.
- **Partial:** Core mathematical lemmas are genuine, but top-level certificate checkers, model fidelity, or specialized corollaries have concrete soundness gaps.
- **Vacuous:** Main advertised soundness theorems depend on contradictory/inconsistent hypotheses (`False` or collapsed `CanonicalTableValid`) and discharge arbitrary conclusions.
- **Tautological:** Advertised cryptographic theorems merely project or weaken inequalities assumed directly as structure fields / hypotheses, or are pure syntactic restatements disconnected from operational semantics.
- **Unwired:** Umbrellas, re-exports, or uninstantiated interop stubs with no live semantics/extraction backing them.

| # | Module (`lean/ProofOven/...`) | Key Definitions / Theorems | Posture | Audit Summary |
|---|-------------------------------|----------------------------|---------|---------------|
| 1 | `Kernel.lean` | Umbrella re-export of `Kernel/*` | **Unwired** (umbrella) | Pure import aggregator; no theorems. |
| 2 | `Kernel/CostExpr.lean` | `CostExpr`, `evalCost`, `CostBound`, monotonicity/linearity lemmas | **Genuine** | Clean exact `Nat` polynomial/cost-expression algebra; no `Nat` subtraction traps. |
| 3 | `Kernel/Cert.lean` | `Alpha26`, `ProofCertificate` v1 parser/checker structures | **Genuine** | Clean data structures and decidable serialization helpers; v1 soundness lives in `HopProof.lean`. |
| 4 | `Kernel/StatePkg.lean` | `StatePkg`, `PkgComp`, `PkgDist`, composition triangle inequality | **Partial** | Generic abstract package composition lemmas are sound, but `Pkg` transition/state equivalence is abstract without concrete game wiring. |
| 5 | `Kernel/PRHL.lean` | `FinSPMF`, Strassen/KR coupling, `iub_fundamental`, `PresampleTape`, `RejectSample` | **Genuine** | Mathematically sound finite sub-probability distribution & pRHL coupling theory; `Nat` arithmetic carefully guarded (`totalWeight > 0`, cross-multiplied inequalities). |
| 6 | `Kernel/Lrat.lean` | `checkLrat`, `checkLrat_sound` | **Genuine** | Soundness over CNF truth assignments genuinely proved; empty CNF, duplicate clause IDs, 0-literals, and unit propagation handled cleanly. |
| 7 | `Kernel/CryptoExpr.lean` | `canonicalRuleTable`, `CanonicalTableValid`, `replayCryptoExprSteps_sound` | **Vacuous** | **`R2-LEAN-01` (CRITICAL):** `CanonicalTableValid E` collapses ALL expressions (`∀ e₁ e₂, E.equiv e₁ e₂`); `replayCryptoExprSteps` proves `aead_dec (aead_enc m) = ⊥` and `0 = k`. |
| 8 | `Kernel/HopProof.lean` | `HopEvidence.isValidFor`, `hop_chain_*_sound` (6 variants) | **Vacuous** | **`R2-LEAN-01` + `R2-LEAN-02` (CRITICAL):** 6 evidence variants hard-code `isValidFor = false` (vacuous `cases`); rewrite chain inherits collapsed `CanonicalTableValid`. |
| 9 | `Kernel/HopProofV2.lean` | `ProofCertificateV2.check`, `HopEvidenceV2.isValidFor` | **Partial / Broken** | **`R2-LEAN-02` + `R2-LEAN-05` (CRITICAL):** `.badEventV2`/`.hCoeffV2` hard-code `false`; `.reductionV2` allows `customAssumptionGames` override + empty `posTerms`; `.leanWitnessV2` trusts `liveVerified : Bool`. |
| 10 | `Kernel/GameIr.lean` | `GameIr`, `evalGame`, `applyPrhlStep`, `replayPrhlSteps` | **Partial / Broken** | **`R2-LEAN-05` (CRITICAL):** `bijectiveSample` (domain escape), `loopUnroll` (index divergence), `deadAssignElim` (stateful oracle deletion) all diverge from `evalGame` (beyond prior `gexp`/`sampleSize`/`evalAdv` findings). |
| 11 | `Kernel/TreeForking.lean` | `bn06_forking_lemma`, `afk21_tree_forking_lemma`, `tree_error_bound` | **Genuine** | Genuine Cauchy–Schwarz BN06 forking lemma and AFK21 generalized tree-forking error bound; `k = 1 → κ = 0` is mathematically valid. |
| 12 | `Kernel/AsyncUC.lean` | `AsyncAdapter`, `AsyncComp`, `AsyncUC_Realizes`, `async_uc_universal_composition` | **Vacuous / Broken** | **`R2-LEAN-07` (CRITICAL):** Unconstrained outer `Sim` makes `AsyncUC_Realizes π F Sim 0` trivially true for ANY protocol `π`; `Z` and `π` share one `CoinTape`. |
| 13 | `Kernel/HCoeff.lean` | `hcoeff_fundamental`, `even_mansour_hcoeff_bound`, `aes_gcm_hcoeff_bound`, `hcoeff_evidence_bound_sound` | **Partial** | Core `hcoeff_fundamental` is **Genuine**; `even_mansour_*`/`aes_gcm_*` are **Tautological** (`R2-LEAN-10`); `hcoeff_evidence_bound_sound` is **Vacuous** (`R2-LEAN-02`). |
| 14 | `Kernel/Indiff.lean` | `IndiffRealizes`, `indiff_composition`, `sponge_*`, `merkle_damgard_*`, `indiff_evidence_bound_sound` | **Tautological / Vacuous** | **`R2-LEAN-02` + `R2-LEAN-10`:** Composition/Sponge/MD bounds merely weaken assumed `IndiffRealizes`; `indiff_evidence_bound_sound` is vacuous (`false = true`). |
| 15 | `Kernel/Agm.lean` | Ruffini, Schwartz–Zippel, `srs_dlog_reduction`, KZG/BLS algebraic bounds, `agm_evidence_bound_sound` | **Partial** | Core polynomial/AGM algebra (Ruffini, SZ, SRS, KZG, BLS) is **Genuine**; `agm_evidence_bound_sound` (`L692`) is **Vacuous** (`R2-LEAN-02`). |
| 16 | `Kernel/CoreV3.lean` | `CycGroup`, `evalProg`, `applySteps_sound`, `checkReductionCertV3`, `checkReductionCertV3_sound` | **Partial / Broken** | **`R2-LEAN-03` (CRITICAL):** Algebraic/masking steps (`applySteps_sound`, `evalProg_uniformGroupMask`) are **Genuine**, but `checkReductionCertV3` decouples `ddhRealComposed` from `ddhIdealComposed`, certifying `return true`. |
| 17 | `Kernel/CoreV3Mac.lean` | `PrfFamily`, `OracleForgeAdv`, `checkEufCmaCertV3`, `checkEufCmaCertV3_sound` | **Partial** | **`R2-LEAN-11` (MED):** Internal tag-isolation & union-bound proofs are **Genuine**, but `coreDigest` is unchecked, verification is non-adaptive batch-only, and clauses 1 & 2 aren't linked on `F.T = 2^tagBits`. |
| 18 | `Kernel/CoreV3Sim.lean` | `SimCertV3`, `checkSimCertV3`, `SimCertHolds`, `checkSimCertV3_sound` | **Partial / Broken** | **`R2-LEAN-04` (CRITICAL):** Modular masking algebra is sound, but `checkSimCertV3` ignores `corruptedParties`/`threshold`/protocol AST and omits honest outputs, certifying 3-of-3 all-corrupted Shamir. |
| 19 | `Kernel/CoreV3Hybrid.lean` | `KemDemModel`, `hybrid_kem_dem_ind_cpa_bound`, `checkHybridCertV3`, `checkHybridCertV3_sound` | **Partial** | **`R2-LEAN-08` (HIGH):** `kemAdv`/`demAdv` are genuinely semantic (not abstract fields), but LHS `[0, 1/2]` vs RHS `[0, 1]` scaling loses a factor of 2, and `kemParam = demParam` is accepted. |
| 20 | `Kernel/CoreV3Correct.lean` | `CDomain`, `evalExpr`, `exhaustiveCheck`, `checkProof`, `checkProof_sound` | **Partial / Broken** | **`R2-LEAN-06` (CRITICAL):** `.nat 0` empty-domain vacuity certifies `encrypt = .err, decrypt = .err`; `shl`/`shr`/`add`/`mul` use unbounded `Nat` without bit-width truncation (in addition to `DEEP-KRN-08..11`). |
| 21 | `Quantum.lean` | `O2hBound`, `QromBound`, `fo_qrom_ind_cca_bound` | **Tautological** | **`R2-LEAN-09` (HIGH):** Abstract rational inequality wrappers; `fo_qrom_ind_cca_bound` assumes its reduction inequalities in `FoQromIndCcaModel` without a quantum oracle model. |
| 22 | `DensitySem.lean` | `DensityState`, `KrausOp`, `traceDist`, `densityOfPure`, `sc_o2h_density_sound`, `fo_kem_cca_density_discharge`, `bb84_composable_trace_dist_bound` | **Tautological / Misleading** | **`R2-LEAN-09` (HIGH):** Models only diagonal classical probability vectors (`traceDist = 0` on orthogonal pure states); O2H/FO/BB84 theorems assume their key bounds as structure fields. |
| 23 | `Measure.lean` | `FinDist`, `SatisfiesDP`, `SatisfiesRectDP`, `dp_basic_composition`, `laplace/gaussian_sigma_sufficient` | **Partial / Tautological** | **`R2-LEAN-10` (MED):** Basic finite-measure arithmetic is sound, but `dp_basic_composition` only proves rectangular product DP, and Laplace/Gaussian lemmas are disconnected rational inequalities. |
| 24 | `Metatheory.lean` | Umbrella re-export of `Metatheory/*` | **Unwired** (umbrella) | Pure import aggregator; no theorems. |
| 25 | `Metatheory/AxiomAudit.lean` | `#print axioms` gate over kernel/metatheory theorems | **Partial / Misleading** | **`R2-LEAN-02` (CRITICAL):** Correctly checks zero `sorryAx`, but explicitly audits 4 vacuous `false = true` theorems (`hcoeff/indiff/agm_evidence_bound_sound`, `bad_event_v2_sound`) and collapsed `CanonicalTableValid` theorems. |
| 26 | `Metatheory/GameIrSoundness.lean` | `replay_prhl_steps_sound`, `program_equiv_sound`, `bad_event_v2_sound`, `certV2_sound` | **Tautological / Vacuous** | **`R2-LEAN-01`, `R2-LEAN-02`, `R2-LEAN-05` (CRITICAL):** Never mentions `GameIr.evalGame`; rests on collapsed `CanonicalTableValid` and vacuous `bad_event_v2_sound`. |
| 27 | `Metatheory/RewriteSoundness.lean` | Per-rule soundness lemmas over `FinSPMF` / `CryptoExpr` | **Partial** | **`R2-LEAN-10` (MED):** Many core algebraic/XOR/OTP `FinSPMF` lemmas are genuine, but `rw_dead_sample_elim_zq_sound`/`rw_sample_unused_elim_sound` omit `0 < q`/`xs ≠ []`, several Phase 4B/6 lemmas are 1-line projections, and the module is disconnected from `CryptoExpr.CanonicalTableValid`. |
| 28 | `Interop.lean` | Umbrella re-export of `Interop/*` | **Unwired** (umbrella) | Pure import aggregator; no theorems. |
| 29 | `Interop/AeneasCertCheck.lean` | `CertCheckRefinement`, `leanReferenceRefinement`, `refinement_soundness` | **Unwired / Vacuous** | **`R2-LEAN-01`, `R2-LEAN-05`, `R2-LEAN-10`:** Zero Aeneas-extracted Rust code (only `id`); `refinement_soundness` inherits `certV2_sound`'s vacuity and semantic breaks. |
| 30 | `Interop/EcosystemBridges.lean` | `DiscreteGaussBound`, `PolyEvalBridge`, `R1csSoundnessBridge` | **Unwired / Tautological** | **`R2-LEAN-10` (MED):** `DiscreteGaussBound.compose` silently drops `b₂.sigmaNum`; `sz_bound_valid` is `omega` on `deg ≤ p`; `R1csSoundnessBridge.combine_*` are `rfl`. |

---

## 4. Consolidated Live Lean 4 Verification Transcript

All 9 confirmed findings (`R2-LEAN-01` through `R2-LEAN-09`) were compiled in a single consolidated file against the workspace Lean 4.16.0 environment (`cd lean && lake env lean <scratch>.lean`), exiting with **code 0**, **zero warnings**, and **zero `sorryAx`**:

```text
'canonicalTableValid_collapses_all' depends on axioms: [propext]
'vacuous_bad_event_v2' depends on axioms: [propext]
'forged_reduction_cert_accepted' depends on axioms: [propext, Quot.sound]
'forged_all_corrupt_sim_holds' depends on axioms: [propext, Quot.sound]
'bijCert_accepted' does not depend on any axioms
'loopCert_accepted' does not depend on any axioms
'forgedRedV2Cert_accepted' does not depend on any axioms
'forgedLeanWitnessCert_accepted' does not depend on any axioms
'deadAssignElim_oracle_break' depends on axioms: [propext, Quot.sound]
'emptyDomain_certifies_err_cipher' depends on axioms: [propext]
'broken4BitShift_certifies_exhaustive' depends on axioms: [propext]
'hybrid_factor_of_2_witness' depends on axioms: [propext, Quot.sound]
'orthogonal_pure_states_zero_traceDist' does not depend on any axioms
'broken_proto_realizes_ideal_null_zero_loss' depends on axioms: [propext, Quot.sound]
'env_reads_protocol_secret_coins' depends on axioms: [propext]
```
