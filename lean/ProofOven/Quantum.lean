/-
  ProofOven.Quantum
  Isolated Tier-B module for:
    1. Discrete Quantum Register (`QReg n`), linear no-cloning consumption, and
       projective measurement (`QMeasureProjective`) probability conservation.
    2. Layer-1 QROM One-Way-to-Hiding (SC-O2H & Unruh O2H) named hypothesis predicates
       and parameterized Fujisaki–Okamoto (FO) implicit-rejection algebraic bound
       composition templates (`fo_qrom_ind_cca_bound`, `mlkem_fo_qrom_depth_monotone`).
       Note: `FoQromReduction` accepts the O2H, find-to-OW-CPA, and triangle-inequality
       bounds as explicit structure fields — it is an algebraic bound-composition template,
       not a standalone quantum-oracle QROM execution semantics.
    3. Well-Founded Induction for Nova / IVC recursive folding soundness
       (`WellFoundedInduction.ivc_folding_inductive_sound`, `ivc_check_bound_sound`)
       with 0 `sorry` and 0 custom axioms.

  Strict Tier-A / Tier-B isolation: `ProofOven.Kernel` NEVER imports `ProofOven.Quantum`.
  Zero Mathlib imports, zero `sorry`, zero custom axioms. Layer-1 QROM O2H bounds
  (`QromSemiclassicalO2HBound`, `QromUnruhO2HBound`) are explicit named hypotheses supplied
  by callers / reductions, never global axioms.
-/

import ProofOven.Kernel.HopProof

namespace ProofOven.Quantum

open ProofOven.Kernel

/-!
## 0. Exact Non-Negative Rational Arithmetic Helpers (0 `sorry`, 0 custom axioms)
-/

/-- Exact rational equality relation on `NonNegRat` (up to unreduced fractions). -/
def ratEq (a b : NonNegRat) : Prop :=
  a ≤ b ∧ b ≤ a

theorem rat_le_add_right (a b : NonNegRat) : a ≤ a.add b := by
  change a.num * (a.den * b.den) ≤ (a.num * b.den + b.num * a.den) * a.den
  have h : a.num * (a.den * b.den) = (a.num * b.den) * a.den := by ac_rfl
  rw [h, Nat.add_mul]
  exact Nat.le_add_right _ _

theorem rat_le_add_left (a b : NonNegRat) : b ≤ a.add b := by
  change b.num * (a.den * b.den) ≤ (a.num * b.den + b.num * a.den) * b.den
  have h : b.num * (a.den * b.den) = (b.num * a.den) * b.den := by ac_rfl
  rw [h, Nat.add_mul]
  exact Nat.le_add_left _ _

theorem rat_add_assoc_le (a b c : NonNegRat) : (a.add b).add c ≤ a.add (b.add c) := by
  change ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) *
           (a.den * (b.den * c.den)) ≤
         (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) *
           ((a.den * b.den) * c.den)
  have hden : a.den * (b.den * c.den) = (a.den * b.den) * c.den := (Nat.mul_assoc _ _ _).symm
  have hnum : (a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den) =
              a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den := by
    simp only [Nat.add_mul]
    have t1 : a.num * b.den * c.den = a.num * (b.den * c.den) := Nat.mul_assoc _ _ _
    have t2 : b.num * a.den * c.den = b.num * c.den * a.den := by ac_rfl
    have t3 : c.num * (a.den * b.den) = c.num * b.den * a.den := by ac_rfl
    omega
  rw [hden, hnum]
  exact Nat.le_refl _

theorem rat_mul_le_mul {a₁ a₂ b₁ b₂ : NonNegRat} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    a₁.mul a₂ ≤ b₁.mul b₂ := by
  change a₁.num * b₁.den ≤ b₁.num * a₁.den at h₁
  change a₂.num * b₂.den ≤ b₂.num * a₂.den at h₂
  change (a₁.num * a₂.num) * (b₁.den * b₂.den) ≤ (b₁.num * b₂.num) * (a₁.den * a₂.den)
  calc (a₁.num * a₂.num) * (b₁.den * b₂.den)
      = (a₁.num * b₁.den) * (a₂.num * b₂.den) := by ac_rfl
    _ ≤ (b₁.num * a₁.den) * (b₂.num * a₂.den) := Nat.mul_le_mul h₁ h₂
    _ = (b₁.num * b₂.num) * (a₁.den * a₂.den) := by ac_rfl

theorem rat_ofNat_le {m n : Nat} (h : m ≤ n) :
    NonNegRat.ofNat m ≤ NonNegRat.ofNat n := by
  change m * 1 ≤ n * 1
  simpa using h

theorem rat_ofNat_succ_mul_ge (n : Nat) (x : NonNegRat) :
    ((NonNegRat.ofNat n).mul x).add x ≤ (NonNegRat.ofNat (n + 1)).mul x := by
  change ((n * x.num) * x.den + x.num * (1 * x.den)) * (1 * x.den) ≤
         ((n + 1) * x.num) * ((1 * x.den) * x.den)
  have h : ((n * x.num) * x.den + x.num * (1 * x.den)) * (1 * x.den) =
           ((n + 1) * x.num) * ((1 * x.den) * x.den) := by
    simp only [Nat.one_mul, Nat.add_mul]
    have t1 : n * x.num * x.den * x.den = n * x.num * (x.den * x.den) := by ac_rfl
    have t2 : x.num * x.den * x.den = x.num * (x.den * x.den) := by ac_rfl
    omega
  exact Nat.le_of_eq h

/-!
## 1. Discrete Quantum Register (`QReg n`), No-Cloning & Projective Measurement
-/

/-- Discrete `n`-qubit quantum register with Hilbert-space dimension `2^n` and
    a linear ownership token (`consumed`) enforcing no-cloning / single consumption. -/
structure QReg (n : Nat) where
  regId    : Nat
  consumed : Bool := false
  deriving DecidableEq, Repr

namespace QReg

/-- Hilbert-space computational-basis dimension of an `n`-qubit register (`2^n`). -/
def basisStates {n : Nat} (_ : QReg n) : Nat := 2 ^ n

/-- Returns `true` iff the register has not yet been linearly consumed. -/
def isLive {n : Nat} (r : QReg n) : Bool := !r.consumed

/-- Linearly consume a quantum register (e.g., via measurement, send, or discard).
    Returns `none` if the register was already consumed (no-cloning enforcement). -/
def consume {n : Nat} (r : QReg n) : Option (QReg n) :=
  if r.consumed then none else some { r with consumed := true }

/-- Tensor two live registers of widths `m` and `n` into a composite `(m + n)`-qubit register. -/
def tensor {m n : Nat} (r₁ : QReg m) (r₂ : QReg n) (newId : Nat) : Option (QReg (m + n)) :=
  if r₁.consumed || r₂.consumed then none else some ⟨newId, false⟩

end QReg

/-- Every `n`-qubit register has strictly positive Hilbert-space dimension `2^n > 0`. -/
theorem qreg_dim_pos (n : Nat) : 0 < 2 ^ n :=
  Nat.pow_pos (by decide : 0 < 2)

/-- Tensor-product Hilbert-space dimension law: `2^m * 2^n = 2^(m + n)`. -/
theorem qreg_tensor_dim (m n : Nat) : 2 ^ m * 2 ^ n = 2 ^ (m + n) :=
  (Nat.pow_add 2 m n).symm

/-- Linear no-cloning theorem at the register-token level:
    once a `QReg n` has been consumed into `r'`, any second consumption fails (`none`). -/
theorem qreg_no_double_consume {n : Nat} (r r' : QReg n) (h : r.consume = some r') :
    r'.consume = none := by
  unfold QReg.consume at h ⊢
  cases hc : r.consumed with
  | true =>
      rw [hc] at h
      cases h
  | false =>
      rw [hc] at h
      cases h
      rfl

/-- Exact sum of a list of non-negative rational outcome probabilities. -/
def sumProbs : List NonNegRat → NonNegRat
  | []      => NonNegRat.zero
  | p :: ps => p.add (sumProbs ps)

theorem mem_le_sumProbs {p : NonNegRat} {ps : List NonNegRat} (h : p ∈ ps) :
    p ≤ sumProbs ps := by
  induction ps with
  | nil => cases h
  | cons q rest ih =>
      simp only [sumProbs]
      cases h with
      | head => exact rat_le_add_right p (sumProbs rest)
      | tail _ htail =>
          exact NonNegRat.le_trans (ih htail) (rat_le_add_left q (sumProbs rest))

theorem sumProbs_append_le (xs ys : List NonNegRat) :
    sumProbs (xs ++ ys) ≤ (sumProbs xs).add (sumProbs ys) := by
  induction xs with
  | nil =>
      simp only [List.nil_append, sumProbs]
      exact rat_le_add_left NonNegRat.zero (sumProbs ys)
  | cons x rest ih =>
      simp only [List.cons_append, sumProbs]
      have h1 : x.add (sumProbs (rest ++ ys)) ≤ x.add ((sumProbs rest).add (sumProbs ys)) :=
        NonNegRat.add_le_add (NonNegRat.le_refl x) ih
      -- Commute/re-associate `x + (A + B) ≤ (x + A) + B`
      have h2 : x.add ((sumProbs rest).add (sumProbs ys)) ≤
                (x.add (sumProbs rest)).add (sumProbs ys) := by
        change (x.num * ((sumProbs rest).den * (sumProbs ys).den) +
                ((sumProbs rest).num * (sumProbs ys).den +
                 (sumProbs ys).num * (sumProbs rest).den) * x.den) *
                 ((x.den * (sumProbs rest).den) * (sumProbs ys).den) ≤
               ((x.num * (sumProbs rest).den + (sumProbs rest).num * x.den) * (sumProbs ys).den +
                (sumProbs ys).num * (x.den * (sumProbs rest).den)) *
                 (x.den * ((sumProbs rest).den * (sumProbs ys).den))
        have hden : (x.den * (sumProbs rest).den) * (sumProbs ys).den =
                    x.den * ((sumProbs rest).den * (sumProbs ys).den) := Nat.mul_assoc _ _ _
        have hnum : x.num * ((sumProbs rest).den * (sumProbs ys).den) +
                    ((sumProbs rest).num * (sumProbs ys).den +
                     (sumProbs ys).num * (sumProbs rest).den) * x.den =
                    (x.num * (sumProbs rest).den + (sumProbs rest).num * x.den) * (sumProbs ys).den +
                    (sumProbs ys).num * (x.den * (sumProbs rest).den) := by
          simp only [Nat.add_mul]
          have t1 : x.num * ((sumProbs rest).den * (sumProbs ys).den) =
                    x.num * (sumProbs rest).den * (sumProbs ys).den := (Nat.mul_assoc _ _ _).symm
          have t2 : (sumProbs rest).num * (sumProbs ys).den * x.den =
                    (sumProbs rest).num * x.den * (sumProbs ys).den := by ac_rfl
          have t3 : (sumProbs ys).num * (sumProbs rest).den * x.den =
                    (sumProbs ys).num * (x.den * (sumProbs rest).den) := by ac_rfl
          omega
        rw [hden, hnum]
        exact Nat.le_refl _
      exact NonNegRat.le_trans h1 h2

/-- Projective measurement (`POVM` / orthogonal projector family) on an `n`-qubit register,
    carrying exact rational outcome probabilities that sum to `1`. -/
structure QMeasureProjective (n : Nat) where
  probs      : List NonNegRat
  numBound   : probs.length ≤ 2 ^ n
  normalized : ratEq (sumProbs probs) NonNegRat.one

/-- Measurement probability conservation: every outcome probability `p` of a projective
    measurement on `QReg n` satisfies `0 ≤ p ≤ 1`, and the total mass equals `1`. -/
theorem qmeasure_prob_conservation {n : Nat} (m : QMeasureProjective n)
    (p : NonNegRat) (hp : p ∈ m.probs) :
    NonNegRat.zero ≤ p ∧ p ≤ NonNegRat.one := by
  refine ⟨NonNegRat.zero_le p, ?_⟩
  exact NonNegRat.le_trans (mem_le_sumProbs hp) m.normalized.1

/-- Executing a projective measurement on a live register linearly consumes it. -/
def QMeasureProjective.apply {n : Nat} (_ : QMeasureProjective n) (r : QReg n) :
    Option (QReg n) :=
  r.consume

theorem qmeasure_consumes_register {n : Nat} (m : QMeasureProjective n)
    (r r' : QReg n) (h : m.apply r = some r') :
    r'.isLive = false ∧ r'.consume = none := by
  unfold QMeasureProjective.apply at h
  have hno := qreg_no_double_consume r r' h
  unfold QReg.consume at h
  cases hc : r.consumed with
  | true =>
      rw [hc] at h
      cases h
  | false =>
      rw [hc] at h
      cases h
      exact ⟨rfl, hno⟩

/-!
## 2. Audited QROM Layer-1 (`namespace AuditedQromLayer1`)

Matches `specs/04-security-prover-and-complexity/lean-kernel-plan.md` Layer-1 QROM
architecture. The two Layer-1 O2H bounds are explicit named hypotheses
(`QromSemiclassicalO2HBound`, `QromUnruhO2HBound`), not global axioms; reductions must
supply them (or use Layer-2 `DensitySem.lean` density-chain theorems).
-/

namespace AuditedQromLayer1

/-- Quantum Random Oracle Model (QROM) adversary query budget and depth parameters. -/
structure QromQueryParams where
  qH       : Nat
  qD       : Nat
  maxDepth : Nat
  hq       : qH ≥ 1
  deriving DecidableEq, Repr

/-- Pair of QROM oracle games (`H` vs. reprogrammed `G`) with distinguishing gap
    and extraction/find probability `P_find`. -/
structure QromGamePair where
  label          : String
  distinguishGap : NonNegRat
  findProb       : NonNegRat
  deriving DecidableEq, Repr

/-- **Layer-1 QROM Semi-Classical O2H named hypothesis:**
    Ambainis–Hamburg–Unruh (CRYPTO 2019) Semi-Classical One-Way-to-Hiding bound in
    exact squared non-negative rational form:
      `distinguishGap² ≤ 4 * (qH + 1) * findProb`
    (algebraically equivalent to `distinguishGap ≤ 2 * sqrt((qH + 1) * findProb)`).
    Callers must supply a proof of this proposition explicitly (or discharge it via
    Layer-2 `ProofOven.DensitySem.sc_o2h_density_sound`); it is never a global axiom. -/
def QromSemiclassicalO2HBound (params : QromQueryParams) (game : QromGamePair) : Prop :=
  game.distinguishGap.mul game.distinguishGap ≤
    (NonNegRat.ofNat (4 * (params.qH + 1))).mul game.findProb

/-- **Layer-1 QROM Unruh O2H named hypothesis:**
    Unruh (EUROCRYPT 2015) One-Way-to-Hiding bound in exact squared rational form:
      `distinguishGap² ≤ 4 * qH² * findProb`
    (algebraically equivalent to `distinguishGap ≤ 2 * qH * sqrt(findProb)`).
    Callers must supply a proof explicitly (or discharge via Layer-2
    `ProofOven.DensitySem.unruh_o2h_density_sound`); it is never a global axiom. -/
def QromUnruhO2HBound (params : QromQueryParams) (game : QromGamePair) : Prop :=
  game.distinguishGap.mul game.distinguishGap ≤
    (NonNegRat.ofNat (4 * (params.qH * params.qH))).mul game.findProb

/-- Concrete Fujisaki–Okamoto (FO) implicit-rejection KEM QROM IND-CCA advantage bound
    combining OW-CPA, O2H reprogramming gap, implicit-rejection PRF gap, and
    query/depth-scaled decryption failure error `δ`. -/
def foQromBound (params : QromQueryParams)
    (owCpaAdv o2hUpper prfGap correctnessErr : NonNegRat) : NonNegRat :=
  (owCpaAdv.add o2hUpper).add
    (prfGap.add ((NonNegRat.ofNat (params.qH + params.maxDepth)).mul correctnessErr))

/-- Structured Fujisaki–Okamoto (FO) implicit-rejection QROM reduction witness. -/
structure FoQromReduction where
  params         : QromQueryParams
  owCpaAdv       : NonNegRat
  o2hGame        : QromGamePair
  o2hUpper       : NonNegRat
  prfGap         : NonNegRat
  correctnessErr : NonNegRat
  indCcaAdv      : NonNegRat
  hFindToOwCpa   : o2hGame.findProb ≤ owCpaAdv
  hScO2h         : QromSemiclassicalO2HBound params o2hGame
  hO2hUpper      : o2hGame.distinguishGap ≤ o2hUpper
  hTriangle      :
    indCcaAdv ≤
      (owCpaAdv.add o2hGame.distinguishGap).add
        (prfGap.add ((NonNegRat.ofNat (params.qH + params.maxDepth)).mul correctnessErr))

/-- **Theorem (`fo_qrom_ind_cca_bound`):**
    Parameterized algebraic bound-composition template for Fujisaki–Okamoto (FO)
    implicit-rejection KEM IND-CCA security in QROM: given a caller-supplied reduction
    witness (`red : FoQromReduction`) discharging `hFindToOwCpa`, `hScO2h`, `hO2hUpper`,
    and `hTriangle`, combines them in exact rational form. -/
theorem fo_qrom_ind_cca_bound (red : FoQromReduction) :
    red.indCcaAdv ≤
      foQromBound red.params red.owCpaAdv red.o2hUpper red.prfGap red.correctnessErr ∧
    red.o2hGame.distinguishGap.mul red.o2hGame.distinguishGap ≤
      (NonNegRat.ofNat (4 * (red.params.qH + 1))).mul red.owCpaAdv := by
  constructor
  · unfold foQromBound
    have hLeft : red.owCpaAdv.add red.o2hGame.distinguishGap ≤ red.owCpaAdv.add red.o2hUpper :=
      NonNegRat.add_le_add (NonNegRat.le_refl red.owCpaAdv) red.hO2hUpper
    have hSum :
        (red.owCpaAdv.add red.o2hGame.distinguishGap).add
          (red.prfGap.add ((NonNegRat.ofNat (red.params.qH + red.params.maxDepth)).mul red.correctnessErr)) ≤
        (red.owCpaAdv.add red.o2hUpper).add
          (red.prfGap.add ((NonNegRat.ofNat (red.params.qH + red.params.maxDepth)).mul red.correctnessErr)) :=
      NonNegRat.add_le_add hLeft (NonNegRat.le_refl _)
    exact NonNegRat.le_trans red.hTriangle hSum
  · have hSc := red.hScO2h
    have hMono :=
      rat_mul_le_mul (NonNegRat.le_refl (NonNegRat.ofNat (4 * (red.params.qH + 1)))) red.hFindToOwCpa
    exact NonNegRat.le_trans hSc hMono

/-- **Theorem (`mlkem_fo_qrom_depth_monotone`):**
    Increasing the QROM query budget `qH` or quantum query depth `maxDepth`
    monotonically increases both the FO QROM IND-CCA advantage bound and the
    Semi-Classical O2H squared factor. -/
theorem mlkem_fo_qrom_depth_monotone
    (p₁ p₂ : QromQueryParams)
    (hqH : p₁.qH ≤ p₂.qH)
    (hDepth : p₁.maxDepth ≤ p₂.maxDepth)
    (owCpaAdv o2hUpper prfGap correctnessErr findProb : NonNegRat) :
    foQromBound p₁ owCpaAdv o2hUpper prfGap correctnessErr ≤
      foQromBound p₂ owCpaAdv o2hUpper prfGap correctnessErr ∧
    (NonNegRat.ofNat (4 * (p₁.qH + 1))).mul findProb ≤
      (NonNegRat.ofNat (4 * (p₂.qH + 1))).mul findProb := by
  constructor
  · unfold foQromBound
    have hNat : p₁.qH + p₁.maxDepth ≤ p₂.qH + p₂.maxDepth := Nat.add_le_add hqH hDepth
    have hRat : NonNegRat.ofNat (p₁.qH + p₁.maxDepth) ≤ NonNegRat.ofNat (p₂.qH + p₂.maxDepth) :=
      rat_ofNat_le hNat
    have hErr :
        (NonNegRat.ofNat (p₁.qH + p₁.maxDepth)).mul correctnessErr ≤
        (NonNegRat.ofNat (p₂.qH + p₂.maxDepth)).mul correctnessErr :=
      rat_mul_le_mul hRat (NonNegRat.le_refl correctnessErr)
    have hRight :
        prfGap.add ((NonNegRat.ofNat (p₁.qH + p₁.maxDepth)).mul correctnessErr) ≤
        prfGap.add ((NonNegRat.ofNat (p₂.qH + p₂.maxDepth)).mul correctnessErr) :=
      NonNegRat.add_le_add (NonNegRat.le_refl prfGap) hErr
    exact NonNegRat.add_le_add (NonNegRat.le_refl (owCpaAdv.add o2hUpper)) hRight
  · have hFactor : 4 * (p₁.qH + 1) ≤ 4 * (p₂.qH + 1) :=
      Nat.mul_le_mul_left 4 (Nat.add_le_add_right hqH 1)
    exact rat_mul_le_mul (rat_ofNat_le hFactor) (NonNegRat.le_refl findProb)

end AuditedQromLayer1

/-!
## 3. Well-Founded Induction for IVC / Nova Folding (`namespace WellFoundedInduction`)

Purely constructive induction on `N` with **0 `sorry`** and **0 custom axioms**
(does not reference `AuditedQromLayer1`).
-/

namespace WellFoundedInduction

/-- Specification of an `N`-step Incrementally Verifiable Computation (IVC / Nova)
    folding proof with base verification error `epsBase` and per-step folding
    knowledge-soundness error `epsFold`. -/
structure IvcStepSpec where
  steps   : Nat
  epsFold : NonNegRat
  epsBase : NonNegRat
  deriving DecidableEq, Repr

/-- Exact recursive cumulative knowledge-soundness error after `N` IVC folding steps. -/
def ivcCumulativeError (epsBase epsFold : NonNegRat) : Nat → NonNegRat
  | 0     => epsBase
  | n + 1 => (ivcCumulativeError epsBase epsFold n).add epsFold

/-- Closed-form additive IVC soundness bound `epsBase + N * epsFold`. -/
def ivcClosedBound (spec : IvcStepSpec) : NonNegRat :=
  spec.epsBase.add ((NonNegRat.ofNat spec.steps).mul spec.epsFold)

/-- **Theorem (`ivc_folding_inductive_sound`):**
    By well-founded induction on step count `N` (0 `sorry`, 0 custom axioms):
    after `N` recursive Nova/IVC folding steps, the cumulative knowledge-soundness
    error is bounded by `epsBase + N * epsFold`. -/
theorem ivc_folding_inductive_sound (epsBase epsFold : NonNegRat) (N : Nat) :
    ivcCumulativeError epsBase epsFold N ≤
      epsBase.add ((NonNegRat.ofNat N).mul epsFold) := by
  induction N with
  | zero =>
      simp only [ivcCumulativeError]
      exact rat_le_add_right epsBase ((NonNegRat.ofNat 0).mul epsFold)
  | succ n ih =>
      simp only [ivcCumulativeError]
      have hStep :
          (ivcCumulativeError epsBase epsFold n).add epsFold ≤
          (epsBase.add ((NonNegRat.ofNat n).mul epsFold)).add epsFold :=
        NonNegRat.add_le_add ih (NonNegRat.le_refl epsFold)
      have hAssoc :
          (epsBase.add ((NonNegRat.ofNat n).mul epsFold)).add epsFold ≤
          epsBase.add (((NonNegRat.ofNat n).mul epsFold).add epsFold) :=
        rat_add_assoc_le epsBase ((NonNegRat.ofNat n).mul epsFold) epsFold
      have hFold :
          epsBase.add (((NonNegRat.ofNat n).mul epsFold).add epsFold) ≤
          epsBase.add ((NonNegRat.ofNat (n + 1)).mul epsFold) :=
        NonNegRat.add_le_add (NonNegRat.le_refl epsBase) (rat_ofNat_succ_mul_ge n epsFold)
      exact NonNegRat.le_trans hStep (NonNegRat.le_trans hAssoc hFold)

/-- Executable rational bound checker for `N`-step IVC / Nova proofs. -/
def ivcCheckBound (spec : IvcStepSpec) (claimed : NonNegRat) : Bool :=
  (ivcClosedBound spec).leBool claimed

/-- **Theorem (`ivc_check_bound_sound`):**
    Soundness of the executable IVC bound checker: whenever `ivcCheckBound spec claimed = true`,
    the cumulative `N`-step folding soundness error is guaranteed `≤ claimed`. -/
theorem ivc_check_bound_sound (spec : IvcStepSpec) (claimed : NonNegRat)
    (h : ivcCheckBound spec claimed = true) :
    ivcCumulativeError spec.epsBase spec.epsFold spec.steps ≤ claimed := by
  exact NonNegRat.le_trans
    (ivc_folding_inductive_sound spec.epsBase spec.epsFold spec.steps)
    (NonNegRat.leBool_sound h)

end WellFoundedInduction

end ProofOven.Quantum
