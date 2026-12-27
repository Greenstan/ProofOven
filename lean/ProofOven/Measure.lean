/-
  ProofOven.Measure
  Isolated Tier-B module for continuous-mechanism specifications, Differential Privacy
  `(ε, δ)`-DP composition (post-processing, basic sequential composition, parallel
  composition, Laplace & Gaussian mechanism sufficiency), and CKKS leveled FHE
  multiplicative-depth noise budgets.

  Strict Tier-A / Tier-B isolation: `ProofOven.Kernel` NEVER imports `ProofOven.Measure`.
  Zero Mathlib imports, zero `sorry`, standard Lean 4 axioms only.
-/

import ProofOven.Kernel.HopProof

namespace ProofOven.Measure

open ProofOven.Kernel

/-!
## 1. Exact Non-Negative Rational Arithmetic Extensions
-/

/-- Exact `NonNegRat` maximum. -/
def ratMax (a b : NonNegRat) : NonNegRat :=
  if a.leBool b then b else a

/-- Exact `NonNegRat` minimum. -/
def ratMin (a b : NonNegRat) : NonNegRat :=
  if a.leBool b then a else b

/-- Exact positive rational division `a / b` when `0 < b.num`. -/
def ratDivPos (a b : NonNegRat) (hb : 0 < b.num) : NonNegRat where
  num    := a.num * b.den
  den    := a.den * b.num
  denPos := Nat.mul_pos a.denPos hb

/-- Exact rational natural-number power `a^n`. -/
def ratPow (a : NonNegRat) : Nat → NonNegRat
  | 0     => NonNegRat.one
  | n + 1 => a.mul (ratPow a n)

theorem rat_le_total (a b : NonNegRat) : a ≤ b ∨ b ≤ a := by
  change a.num * b.den ≤ b.num * a.den ∨ b.num * a.den ≤ a.num * b.den
  omega

theorem rat_le_max_left (a b : NonNegRat) : a ≤ ratMax a b := by
  unfold ratMax
  cases h : a.leBool b with
  | true  => exact NonNegRat.leBool_sound h
  | false => exact NonNegRat.le_refl a

theorem rat_le_max_right (a b : NonNegRat) : b ≤ ratMax a b := by
  unfold ratMax
  cases h : a.leBool b with
  | true  => exact NonNegRat.le_refl b
  | false =>
      have hnot : ¬ (a ≤ b) := fun hle => by
        have ht := (NonNegRat.leBool_iff a b).mpr hle
        rw [ht] at h
        cases h
      cases rat_le_total a b with
      | inl hle => exact absurd hle hnot
      | inr hge => exact hge

theorem rat_min_le_left (a b : NonNegRat) : ratMin a b ≤ a := by
  unfold ratMin
  cases h : a.leBool b with
  | true  => exact NonNegRat.le_refl a
  | false =>
      have hnot : ¬ (a ≤ b) := fun hle => by
        have ht := (NonNegRat.leBool_iff a b).mpr hle
        rw [ht] at h
        cases h
      cases rat_le_total a b with
      | inl hle => exact absurd hle hnot
      | inr hge => exact hge

theorem rat_min_le_right (a b : NonNegRat) : ratMin a b ≤ b := by
  unfold ratMin
  cases h : a.leBool b with
  | true  => exact NonNegRat.leBool_sound h
  | false => exact NonNegRat.le_refl b

theorem rat_mul_le_mul {a₁ a₂ b₁ b₂ : NonNegRat} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    a₁.mul a₂ ≤ b₁.mul b₂ := by
  change a₁.num * b₁.den ≤ b₁.num * a₁.den at h₁
  change a₂.num * b₂.den ≤ b₂.num * a₂.den at h₂
  change (a₁.num * a₂.num) * (b₁.den * b₂.den) ≤ (b₁.num * b₂.num) * (a₁.den * a₂.den)
  calc (a₁.num * a₂.num) * (b₁.den * b₂.den)
      = (a₁.num * b₁.den) * (a₂.num * b₂.den) := by ac_rfl
    _ ≤ (b₁.num * a₁.den) * (b₂.num * a₂.den) := Nat.mul_le_mul h₁ h₂
    _ = (b₁.num * b₂.num) * (a₁.den * a₂.den) := by ac_rfl

theorem rat_mul_one_le (a : NonNegRat) : a.mul NonNegRat.one ≤ a := by
  change (a.num * 1) * a.den ≤ a.num * (a.den * 1)
  simp

theorem rat_one_mul_le (a : NonNegRat) : NonNegRat.one.mul a ≤ a := by
  change (1 * a.num) * a.den ≤ a.num * (1 * a.den)
  simp

theorem rat_le_one_mul (a : NonNegRat) : a ≤ NonNegRat.one.mul a := by
  change a.num * (1 * a.den) ≤ (1 * a.num) * a.den
  simp

theorem rat_le_add_right (a b : NonNegRat) : a ≤ a.add b := by
  change a.num * (a.den * b.den) ≤ (a.num * b.den + b.num * a.den) * a.den
  have h : a.num * (a.den * b.den) = (a.num * b.den) * a.den := by ac_rfl
  rw [h, Nat.add_mul]
  exact Nat.le_add_right _ _

theorem rat_add_comm_le (a b : NonNegRat) : a.add b ≤ b.add a := by
  change (a.num * b.den + b.num * a.den) * (b.den * a.den) ≤
         (b.num * a.den + a.num * b.den) * (a.den * b.den)
  have h1 : a.num * b.den + b.num * a.den = b.num * a.den + a.num * b.den := Nat.add_comm _ _
  have h2 : b.den * a.den = a.den * b.den := Nat.mul_comm _ _
  rw [h1, h2]
  exact Nat.le_refl _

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

theorem rat_add_mul_le (a b c : NonNegRat) :
    (a.add b).mul c ≤ (a.mul c).add (b.mul c) := by
  change ((a.num * b.den + b.num * a.den) * c.num) * ((a.den * c.den) * (b.den * c.den)) ≤
         ((a.num * c.num) * (b.den * c.den) + (b.num * c.num) * (a.den * c.den)) *
           ((a.den * b.den) * c.den)
  have heq :
      ((a.num * b.den + b.num * a.den) * c.num) * ((a.den * c.den) * (b.den * c.den)) =
      ((a.num * c.num) * (b.den * c.den) + (b.num * c.num) * (a.den * c.den)) *
        ((a.den * b.den) * c.den) := by
    simp only [Nat.add_mul]
    have t1 : a.num * b.den * c.num * (a.den * c.den * (b.den * c.den)) =
              a.num * c.num * (b.den * c.den) * (a.den * b.den * c.den) := by ac_rfl
    have t2 : b.num * a.den * c.num * (a.den * c.den * (b.den * c.den)) =
              b.num * c.num * (a.den * c.den) * (a.den * b.den * c.den) := by ac_rfl
    omega
  exact Nat.le_of_eq heq

theorem rat_mul_add_le (a b c : NonNegRat) :
    a.mul (b.add c) ≤ (a.mul b).add (a.mul c) := by
  change (a.num * (b.num * c.den + c.num * b.den)) * ((a.den * b.den) * (a.den * c.den)) ≤
         ((a.num * b.num) * (a.den * c.den) + (a.num * c.num) * (a.den * b.den)) *
           (a.den * (b.den * c.den))
  have heq :
      (a.num * (b.num * c.den + c.num * b.den)) * ((a.den * b.den) * (a.den * c.den)) =
      ((a.num * b.num) * (a.den * c.den) + (a.num * c.num) * (a.den * b.den)) *
        (a.den * (b.den * c.den)) := by
    simp only [Nat.mul_add, Nat.add_mul]
    have t1 : a.num * (b.num * c.den) * (a.den * b.den * (a.den * c.den)) =
              a.num * b.num * (a.den * c.den) * (a.den * (b.den * c.den)) := by ac_rfl
    have t2 : a.num * (c.num * b.den) * (a.den * b.den * (a.den * c.den)) =
              a.num * c.num * (a.den * b.den) * (a.den * (b.den * c.den)) := by ac_rfl
    omega
  exact Nat.le_of_eq heq

theorem rat_mul_add_ge (a b c : NonNegRat) :
    (a.mul b).add (a.mul c) ≤ a.mul (b.add c) := by
  change ((a.num * b.num) * (a.den * c.den) + (a.num * c.num) * (a.den * b.den)) *
           (a.den * (b.den * c.den)) ≤
         (a.num * (b.num * c.den + c.num * b.den)) * ((a.den * b.den) * (a.den * c.den))
  have heq :
      ((a.num * b.num) * (a.den * c.den) + (a.num * c.num) * (a.den * b.den)) *
        (a.den * (b.den * c.den)) =
      (a.num * (b.num * c.den + c.num * b.den)) * ((a.den * b.den) * (a.den * c.den)) := by
    simp only [Nat.mul_add, Nat.add_mul]
    have t1 : a.num * b.num * (a.den * c.den) * (a.den * (b.den * c.den)) =
              a.num * (b.num * c.den) * (a.den * b.den * (a.den * c.den)) := by ac_rfl
    have t2 : a.num * c.num * (a.den * b.den) * (a.den * (b.den * c.den)) =
              a.num * (c.num * b.den) * (a.den * b.den * (a.den * c.den)) := by ac_rfl
    omega
  exact Nat.le_of_eq heq

theorem rat_mul_assoc_le (a b c : NonNegRat) : (a.mul b).mul c ≤ a.mul (b.mul c) := by
  change ((a.num * b.num) * c.num) * (a.den * (b.den * c.den)) ≤
         (a.num * (b.num * c.num)) * ((a.den * b.den) * c.den)
  have heq : ((a.num * b.num) * c.num) * (a.den * (b.den * c.den)) =
             (a.num * (b.num * c.num)) * ((a.den * b.den) * c.den) := by ac_rfl
  exact Nat.le_of_eq heq

theorem rat_mul_rearrange_le (a b c d : NonNegRat) :
    (a.mul b).mul (c.mul d) ≤ (a.mul c).mul (b.mul d) := by
  change ((a.num * b.num) * (c.num * d.num)) * ((a.den * c.den) * (b.den * d.den)) ≤
         ((a.num * c.num) * (b.num * d.num)) * ((a.den * b.den) * (c.den * d.den))
  have heq : ((a.num * b.num) * (c.num * d.num)) * ((a.den * c.den) * (b.den * d.den)) =
             ((a.num * c.num) * (b.num * d.num)) * ((a.den * b.den) * (c.den * d.den)) := by ac_rfl
  exact Nat.le_of_eq heq

theorem ratPow_one_le (a : NonNegRat) (ha : NonNegRat.one ≤ a) (n : Nat) :
    NonNegRat.one ≤ ratPow a n := by
  induction n with
  | zero => exact NonNegRat.le_refl NonNegRat.one
  | succ k ih =>
      simp only [ratPow]
      exact NonNegRat.le_trans (rat_le_one_mul NonNegRat.one) (rat_mul_le_mul ha ih)

theorem ratPow_mono (a : NonNegRat) (ha : NonNegRat.one ≤ a) {m n : Nat} (h : m ≤ n) :
    ratPow a m ≤ ratPow a n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact NonNegRat.le_refl _
  | succ k ih =>
      have hstep : ratPow a (m + k) ≤ ratPow a (m + k + 1) := by
        simp only [ratPow]
        exact NonNegRat.le_trans (rat_le_one_mul (ratPow a (m + k)))
          (rat_mul_le_mul ha (NonNegRat.le_refl _))
      exact NonNegRat.le_trans ih hstep

theorem ratPow_add_le (a : NonNegRat) (m n : Nat) :
    (ratPow a m).mul (ratPow a n) ≤ ratPow a (m + n) := by
  induction m with
  | zero =>
      simp only [ratPow, Nat.zero_add]
      exact rat_one_mul_le (ratPow a n)
  | succ k ih =>
      have hstep : (a.mul (ratPow a k)).mul (ratPow a n) ≤ a.mul ((ratPow a k).mul (ratPow a n)) :=
        rat_mul_assoc_le a (ratPow a k) (ratPow a n)
      have hrec : a.mul ((ratPow a k).mul (ratPow a n)) ≤ a.mul (ratPow a (k + n)) :=
        rat_mul_le_mul (NonNegRat.le_refl a) ih
      have hidx : k + 1 + n = (k + n) + 1 := by omega
      rw [hidx]
      exact NonNegRat.le_trans hstep hrec

/-!
## 2. Dyadic-Precision Exponential Envelope (`ExpEnvelope`)
-/

/-- Exact algebraic specification of the multiplicative privacy-loss factor `e^ε`
    over non-negative rationals without introducing real-number axioms. -/
structure ExpEnvelope where
  eval   : NonNegRat → NonNegRat
  one_le : ∀ x, NonNegRat.one ≤ eval x
  mono   : ∀ {a b}, a ≤ b → eval a ≤ eval b
  mul_le : ∀ a b, (eval a).mul (eval b) ≤ eval (a.add b)

/-- Dyadic grid index `⌊2^prec · x⌋` for rational `x`. -/
def dyadicGridIdx (prec : Nat) (x : NonNegRat) : Nat :=
  (2 ^ prec * x.num) / x.den

private theorem dyadicGridIdx_mono (prec : Nat) {a b : NonNegRat} (h : a ≤ b) :
    dyadicGridIdx prec a ≤ dyadicGridIdx prec b := by
  unfold dyadicGridIdx
  change a.num * b.den ≤ b.num * a.den at h
  have hq : ((2 ^ prec * a.num) / a.den) * a.den ≤ 2 ^ prec * a.num :=
    Nat.div_mul_le_self (2 ^ prec * a.num) a.den
  have h1 : ((2 ^ prec * a.num) / a.den) * (a.den * b.den) ≤ (2 ^ prec * b.num) * a.den := by
    calc ((2 ^ prec * a.num) / a.den) * (a.den * b.den)
        = (((2 ^ prec * a.num) / a.den) * a.den) * b.den := (Nat.mul_assoc _ _ _).symm
      _ ≤ (2 ^ prec * a.num) * b.den := Nat.mul_le_mul_right b.den hq
      _ = 2 ^ prec * (a.num * b.den) := Nat.mul_assoc _ _ _
      _ ≤ 2 ^ prec * (b.num * a.den) := Nat.mul_le_mul_left _ h
      _ = (2 ^ prec * b.num) * a.den := (Nat.mul_assoc _ _ _).symm
  have h2 : ((2 ^ prec * a.num) / a.den) * b.den * a.den ≤ (2 ^ prec * b.num) * a.den := by
    have hr : ((2 ^ prec * a.num) / a.den) * b.den * a.den =
              ((2 ^ prec * a.num) / a.den) * (a.den * b.den) := by ac_rfl
    rw [hr]
    exact h1
  have h3 : ((2 ^ prec * a.num) / a.den) * b.den ≤ 2 ^ prec * b.num :=
    Nat.le_of_not_lt fun hlt =>
      Nat.not_lt_of_ge h2 (Nat.mul_lt_mul_of_pos_right hlt a.denPos)
  exact (Nat.le_div_iff_mul_le b.denPos).mpr h3

private theorem dyadicGridIdx_add_ge (prec : Nat) (a b : NonNegRat) :
    dyadicGridIdx prec a + dyadicGridIdx prec b ≤ dyadicGridIdx prec (a.add b) := by
  unfold dyadicGridIdx NonNegRat.add
  dsimp only
  have ha : ((2 ^ prec * a.num) / a.den) * a.den ≤ 2 ^ prec * a.num :=
    Nat.div_mul_le_self _ _
  have hb : ((2 ^ prec * b.num) / b.den) * b.den ≤ 2 ^ prec * b.num :=
    Nat.div_mul_le_self _ _
  have hsum :
      (((2 ^ prec * a.num) / a.den) + ((2 ^ prec * b.num) / b.den)) * (a.den * b.den) ≤
      2 ^ prec * (a.num * b.den + b.num * a.den) := by
    rw [Nat.add_mul, Nat.mul_add]
    have t1 : ((2 ^ prec * a.num) / a.den) * (a.den * b.den) ≤ 2 ^ prec * (a.num * b.den) := by
      calc ((2 ^ prec * a.num) / a.den) * (a.den * b.den)
          = (((2 ^ prec * a.num) / a.den) * a.den) * b.den := (Nat.mul_assoc _ _ _).symm
        _ ≤ (2 ^ prec * a.num) * b.den := Nat.mul_le_mul_right b.den ha
        _ = 2 ^ prec * (a.num * b.den) := Nat.mul_assoc _ _ _
    have t2 : ((2 ^ prec * b.num) / b.den) * (a.den * b.den) ≤ 2 ^ prec * (b.num * a.den) := by
      calc ((2 ^ prec * b.num) / b.den) * (a.den * b.den)
          = (((2 ^ prec * b.num) / b.den) * b.den) * a.den := by ac_rfl
        _ ≤ (2 ^ prec * b.num) * a.den := Nat.mul_le_mul_right a.den hb
        _ = 2 ^ prec * (b.num * a.den) := Nat.mul_assoc _ _ _
    exact Nat.add_le_add t1 t2
  exact (Nat.le_div_iff_mul_le (Nat.mul_pos a.denPos b.denPos)).mpr hsum

/-- Constructive dyadic-precision exponential envelope `(1 + 2^{-prec})^{⌊2^{prec} · ε⌋}`. -/
def dyadicExpEnvelope (prec : Nat) : ExpEnvelope where
  eval x :=
    let step : NonNegRat := ⟨2 ^ prec + 1, 2 ^ prec, Nat.pow_pos (by decide : 0 < 2)⟩
    ratPow step (dyadicGridIdx prec x)
  one_le x := by
    let step : NonNegRat := ⟨2 ^ prec + 1, 2 ^ prec, Nat.pow_pos (by decide : 0 < 2)⟩
    have hstep : NonNegRat.one ≤ step := by
      change 1 * 2 ^ prec ≤ (2 ^ prec + 1) * 1
      omega
    exact ratPow_one_le step hstep (dyadicGridIdx prec x)
  mono {a b} hab := by
    let step : NonNegRat := ⟨2 ^ prec + 1, 2 ^ prec, Nat.pow_pos (by decide : 0 < 2)⟩
    have hstep : NonNegRat.one ≤ step := by
      change 1 * 2 ^ prec ≤ (2 ^ prec + 1) * 1
      omega
    exact ratPow_mono step hstep (dyadicGridIdx_mono prec hab)
  mul_le a b := by
    let step : NonNegRat := ⟨2 ^ prec + 1, 2 ^ prec, Nat.pow_pos (by decide : 0 < 2)⟩
    have hstep : NonNegRat.one ≤ step := by
      change 1 * 2 ^ prec ≤ (2 ^ prec + 1) * 1
      omega
    exact NonNegRat.le_trans
      (ratPow_add_le step (dyadicGridIdx prec a) (dyadicGridIdx prec b))
      (ratPow_mono step hstep (dyadicGridIdx_add_ge prec a b))

/-!
## 3. Abstract Sub-Probability Measures (`SMeasure`) & Pushforward
-/

/-- Abstract sub-probability measure over space `Ω` with rational event mass,
    monotonicity, sub-probability upper bound `≤ 1`, and finite disjoint additivity. -/
structure SMeasure (Ω : Type) where
  mass                 : (Ω → Prop) → NonNegRat
  mass_empty           : mass (fun _ => False) = NonNegRat.zero
  mass_le_one          : ∀ A, mass A ≤ NonNegRat.one
  mass_mono            : ∀ A B, (∀ x, A x → B x) → mass A ≤ mass B
  mass_disjoint_add    : ∀ A B, (∀ x, ¬ (A x ∧ B x)) →
    mass (fun x => A x ∨ B x) ≤ (mass A).add (mass B)
  mass_disjoint_add_ge : ∀ A B, (∀ x, ¬ (A x ∧ B x)) →
    (mass A).add (mass B) ≤ mass (fun x => A x ∨ B x)

namespace SMeasure

/-- Pushforward measure `f_* μ` along any post-processing map `f : α → β`. -/
def pushforward {α β : Type} (f : α → β) (μ : SMeasure α) : SMeasure β where
  mass B := μ.mass (fun x => B (f x))
  mass_empty := μ.mass_empty
  mass_le_one B := μ.mass_le_one (fun x => B (f x))
  mass_mono A B h := μ.mass_mono (fun x => A (f x)) (fun x => B (f x)) (fun x ha => h (f x) ha)
  mass_disjoint_add A B h :=
    μ.mass_disjoint_add (fun x => A (f x)) (fun x => B (f x)) (fun x hab => h (f x) hab)
  mass_disjoint_add_ge A B h :=
    μ.mass_disjoint_add_ge (fun x => A (f x)) (fun x => B (f x)) (fun x hab => h (f x) hab)

/-- Independent product event mass on a measurable rectangle `A × B`. -/
def rectMass {α β : Type} (μ₁ : SMeasure α) (μ₂ : SMeasure β)
    (A : α → Prop) (B : β → Prop) : NonNegRat :=
  (μ₁.mass A).mul (μ₂.mass B)

end SMeasure

/-!
## 4. Differential Privacy (`DPGuarantee`), Post-Processing & Composition Theorems
-/

/-- Differential privacy `(ε, δ)` budget in exact non-negative rationals, with canonical
    lifting to `RatBound` for integration with ProofOven advantage accumulators. -/
structure DPGuarantee where
  eps   : NonNegRat
  delta : NonNegRat
  deriving DecidableEq, Repr

namespace DPGuarantee

def epsBound (g : DPGuarantee) : RatBound := RatBound.ofRat g.eps
def deltaBound (g : DPGuarantee) : RatBound := RatBound.ofRat g.delta

/-- Basic sequential composition budget `(ε₁ + ε₂, δ₁ + δ₂)`. -/
def seqAdd (g₁ g₂ : DPGuarantee) : DPGuarantee where
  eps   := g₁.eps.add g₂.eps
  delta := g₁.delta.add g₂.delta

/-- Parallel disjoint-partition composition budget `(max ε₁ ε₂, max δ₁ δ₂)`. -/
def parMax (g₁ g₂ : DPGuarantee) : DPGuarantee where
  eps   := ratMax g₁.eps g₂.eps
  delta := ratMax g₁.delta g₂.delta

end DPGuarantee

/-- `(ε, δ)`-Differential Privacy predicate for a randomized mechanism `M : D → SMeasure Ω`
    under dataset adjacency relation `Adj : D → D → Prop` and exponential envelope `E`. -/
def SatisfiesDP {D Ω : Type} (E : ExpEnvelope) (Adj : D → D → Prop)
    (M : D → SMeasure Ω) (g : DPGuarantee) : Prop :=
  ∀ d₁ d₂, Adj d₁ d₂ → ∀ S : Ω → Prop,
    (M d₁).mass S ≤ ((E.eval g.eps).mul ((M d₂).mass S)).add g.delta

/-- Product-event `(ε, δ)`-DP predicate for composed mechanisms `(M₁, M₂)` evaluated on
    measurable product rectangles `A × B`. -/
def SatisfiesRectDP {D α β : Type} (E : ExpEnvelope) (Adj : D → D → Prop)
    (M₁ : D → SMeasure α) (M₂ : D → SMeasure β) (g : DPGuarantee) : Prop :=
  ∀ d₁ d₂, Adj d₁ d₂ → ∀ (A : α → Prop) (B : β → Prop),
    SMeasure.rectMass (M₁ d₁) (M₂ d₁) A B ≤
      ((E.eval g.eps).mul (SMeasure.rectMass (M₁ d₂) (M₂ d₂) A B)).add g.delta

/-- **DP Post-Processing Theorem**: if mechanism `M` satisfies `(ε, δ)`-DP, then for any
    post-processing function `f : α → β`, `f ∘ M` satisfies `(ε, δ)`-DP. -/
theorem dp_post_processing {D α β : Type} (E : ExpEnvelope) (Adj : D → D → Prop)
    (M : D → SMeasure α) (f : α → β) (g : DPGuarantee)
    (hM : SatisfiesDP E Adj M g) :
    SatisfiesDP E Adj (fun d => (M d).pushforward f) g := by
  intro d₁ d₂ hadj S
  exact hM d₁ d₂ hadj (fun x => S (f x))

private theorem dp_tight_product_step
    {p₁ q₁ p₂ q₂ E₁ E₂ E₁₂ δ₁ δ₂ : NonNegRat}
    (hp₁ : p₁ ≤ NonNegRat.one) (hp₂ : p₂ ≤ NonNegRat.one)
    (h₁ : p₁ ≤ (E₁.mul q₁).add δ₁)
    (h₂ : p₂ ≤ (E₂.mul q₂).add δ₂)
    (hE : E₁.mul E₂ ≤ E₁₂) :
    p₁.mul p₂ ≤ (E₁₂.mul (q₁.mul q₂)).add (δ₁.add δ₂) := by
  let m := ratMin (E₁.mul q₁) NonNegRat.one
  have hm_le_eq : m ≤ E₁.mul q₁ := rat_min_le_left (E₁.mul q₁) NonNegRat.one
  have hm_le_one : m ≤ NonNegRat.one := rat_min_le_right (E₁.mul q₁) NonNegRat.one
  have hp₁_tight : p₁ ≤ m.add δ₁ := by
    unfold m ratMin
    cases hcmp : (E₁.mul q₁).leBool NonNegRat.one with
    | true => exact h₁
    | false => exact NonNegRat.le_trans hp₁ (rat_le_add_right NonNegRat.one δ₁)
  have s1 : p₁.mul p₂ ≤ (m.add δ₁).mul p₂ :=
    rat_mul_le_mul hp₁_tight (NonNegRat.le_refl p₂)
  have s2 : (m.add δ₁).mul p₂ ≤ (m.mul p₂).add (δ₁.mul p₂) :=
    rat_add_mul_le m δ₁ p₂
  have s3_left : m.mul p₂ ≤ (m.mul (E₂.mul q₂)).add (m.mul δ₂) :=
    NonNegRat.le_trans (rat_mul_le_mul (NonNegRat.le_refl m) h₂)
      (rat_mul_add_le m (E₂.mul q₂) δ₂)
  have s3_main : m.mul (E₂.mul q₂) ≤ E₁₂.mul (q₁.mul q₂) :=
    NonNegRat.le_trans (rat_mul_le_mul hm_le_eq (NonNegRat.le_refl _))
      (NonNegRat.le_trans (rat_mul_rearrange_le E₁ q₁ E₂ q₂)
        (rat_mul_le_mul hE (NonNegRat.le_refl _)))
  have s3_d2 : m.mul δ₂ ≤ δ₂ :=
    NonNegRat.le_trans (rat_mul_le_mul hm_le_one (NonNegRat.le_refl δ₂)) (rat_one_mul_le δ₂)
  have s3_d1 : δ₁.mul p₂ ≤ δ₁ :=
    NonNegRat.le_trans (rat_mul_le_mul (NonNegRat.le_refl δ₁) hp₂) (rat_mul_one_le δ₁)
  have s4 : (m.mul p₂).add (δ₁.mul p₂) ≤ ((E₁₂.mul (q₁.mul q₂)).add δ₂).add δ₁ :=
    NonNegRat.add_le_add
      (NonNegRat.le_trans s3_left (NonNegRat.add_le_add s3_main s3_d2))
      s3_d1
  have s5 : ((E₁₂.mul (q₁.mul q₂)).add δ₂).add δ₁ ≤ (E₁₂.mul (q₁.mul q₂)).add (δ₁.add δ₂) :=
    NonNegRat.le_trans (rat_add_assoc_le (E₁₂.mul (q₁.mul q₂)) δ₂ δ₁)
      (NonNegRat.add_le_add (NonNegRat.le_refl _) (rat_add_comm_le δ₂ δ₁))
  exact NonNegRat.le_trans s1 (NonNegRat.le_trans s2 (NonNegRat.le_trans s4 s5))

/-- **DP Basic Sequential Composition Theorem**:
    sequential composition of an `(ε₁, δ₁)`-DP mechanism `M₁` and an `(ε₂, δ₂)`-DP
    mechanism `M₂` satisfies `(ε₁ + ε₂, δ₁ + δ₂)`-DP (tight `δ₁ + δ₂` additive bound). -/
theorem dp_basic_composition {D α β : Type} (E : ExpEnvelope) (Adj : D → D → Prop)
    (M₁ : D → SMeasure α) (M₂ : D → SMeasure β) (g₁ g₂ : DPGuarantee)
    (h₁ : SatisfiesDP E Adj M₁ g₁) (h₂ : SatisfiesDP E Adj M₂ g₂) :
    SatisfiesRectDP E Adj M₁ M₂ (DPGuarantee.seqAdd g₁ g₂) := by
  intro d₁ d₂ hadj A B
  exact dp_tight_product_step
    ((M₁ d₁).mass_le_one A)
    ((M₂ d₁).mass_le_one B)
    (h₁ d₁ d₂ hadj A)
    (h₂ d₁ d₂ hadj B)
    (E.mul_le g₁.eps g₂.eps)

/-- Disjoint-partition dataset adjacency: two partitioned datasets `(x₁, x₂)` and `(y₁, y₂)`
    are adjacent iff they differ on at most one partition component. -/
def PartitionAdj {D₁ D₂ : Type} (Adj₁ : D₁ → D₁ → Prop) (Adj₂ : D₂ → D₂ → Prop) :
    (D₁ × D₂) → (D₁ × D₂) → Prop :=
  fun x y => (Adj₁ x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ Adj₂ x.2 y.2)

/-- **DP Parallel Composition Theorem** (McSherry 2009):
    running `(ε₁, δ₁)`-DP mechanism `M₁` and `(ε₂, δ₂)`-DP mechanism `M₂` on disjoint
    dataset partitions satisfies `(max ε₁ ε₂, max δ₁ δ₂)`-DP. -/
theorem dp_parallel_composition {D₁ D₂ α β : Type} (E : ExpEnvelope)
    (Adj₁ : D₁ → D₁ → Prop) (Adj₂ : D₂ → D₂ → Prop)
    (M₁ : D₁ → SMeasure α) (M₂ : D₂ → SMeasure β) (g₁ g₂ : DPGuarantee)
    (h₁ : SatisfiesDP E Adj₁ M₁ g₁) (h₂ : SatisfiesDP E Adj₂ M₂ g₂) :
    SatisfiesRectDP E (PartitionAdj Adj₁ Adj₂)
      (fun d => M₁ d.1) (fun d => M₂ d.2) (DPGuarantee.parMax g₁ g₂) := by
  intro x y hadj A B
  unfold SMeasure.rectMass DPGuarantee.parMax
  dsimp only
  cases hadj with
  | inl hleft =>
      rcases hleft with ⟨hadj1, heq2⟩
      rw [heq2]
      have hdp1 := h₁ x.1 y.1 hadj1 A
      have hm2 : (M₂ y.2).mass B ≤ NonNegRat.one := (M₂ y.2).mass_le_one B
      have hE : E.eval g₁.eps ≤ E.eval (ratMax g₁.eps g₂.eps) :=
        E.mono (rat_le_max_left g₁.eps g₂.eps)
      have hd : g₁.delta ≤ ratMax g₁.delta g₂.delta := rat_le_max_left g₁.delta g₂.delta
      have s1 : ((M₁ x.1).mass A).mul ((M₂ y.2).mass B) ≤
          (((E.eval g₁.eps).mul ((M₁ y.1).mass A)).add g₁.delta).mul ((M₂ y.2).mass B) :=
        rat_mul_le_mul hdp1 (NonNegRat.le_refl _)
      have s2 : (((E.eval g₁.eps).mul ((M₁ y.1).mass A)).add g₁.delta).mul ((M₂ y.2).mass B) ≤
          (((E.eval g₁.eps).mul ((M₁ y.1).mass A)).mul ((M₂ y.2).mass B)).add
            (g₁.delta.mul ((M₂ y.2).mass B)) :=
        rat_add_mul_le _ _ _
      have s3a : ((E.eval g₁.eps).mul ((M₁ y.1).mass A)).mul ((M₂ y.2).mass B) ≤
          (E.eval (ratMax g₁.eps g₂.eps)).mul (((M₁ y.1).mass A).mul ((M₂ y.2).mass B)) :=
        NonNegRat.le_trans (rat_mul_assoc_le _ _ _)
          (rat_mul_le_mul hE (NonNegRat.le_refl _))
      have s3b : g₁.delta.mul ((M₂ y.2).mass B) ≤ ratMax g₁.delta g₂.delta :=
        NonNegRat.le_trans (rat_mul_le_mul (NonNegRat.le_refl _) hm2)
          (NonNegRat.le_trans (rat_mul_one_le _) hd)
      exact NonNegRat.le_trans s1 (NonNegRat.le_trans s2 (NonNegRat.add_le_add s3a s3b))
  | inr hright =>
      rcases hright with ⟨heq1, hadj2⟩
      rw [heq1]
      have hdp2 := h₂ x.2 y.2 hadj2 B
      have hm1 : (M₁ y.1).mass A ≤ NonNegRat.one := (M₁ y.1).mass_le_one A
      have hE : E.eval g₂.eps ≤ E.eval (ratMax g₁.eps g₂.eps) :=
        E.mono (rat_le_max_right g₁.eps g₂.eps)
      have hd : g₂.delta ≤ ratMax g₁.delta g₂.delta := rat_le_max_right g₁.delta g₂.delta
      have s1 : ((M₁ y.1).mass A).mul ((M₂ x.2).mass B) ≤
          ((M₁ y.1).mass A).mul (((E.eval g₂.eps).mul ((M₂ y.2).mass B)).add g₂.delta) :=
        rat_mul_le_mul (NonNegRat.le_refl _) hdp2
      have s2 : ((M₁ y.1).mass A).mul (((E.eval g₂.eps).mul ((M₂ y.2).mass B)).add g₂.delta) ≤
          (((M₁ y.1).mass A).mul ((E.eval g₂.eps).mul ((M₂ y.2).mass B))).add
            (((M₁ y.1).mass A).mul g₂.delta) :=
        rat_mul_add_le _ _ _
      have s3a : ((M₁ y.1).mass A).mul ((E.eval g₂.eps).mul ((M₂ y.2).mass B)) ≤
          (E.eval (ratMax g₁.eps g₂.eps)).mul (((M₁ y.1).mass A).mul ((M₂ y.2).mass B)) := by
        have hcomm :
            ((M₁ y.1).mass A).mul ((E.eval g₂.eps).mul ((M₂ y.2).mass B)) ≤
            (E.eval g₂.eps).mul (((M₁ y.1).mass A).mul ((M₂ y.2).mass B)) := by
          change (((M₁ y.1).mass A).num * ((E.eval g₂.eps).num * ((M₂ y.2).mass B).num)) *
                   ((E.eval g₂.eps).den * (((M₁ y.1).mass A).den * ((M₂ y.2).mass B).den)) ≤
                 ((E.eval g₂.eps).num * (((M₁ y.1).mass A).num * ((M₂ y.2).mass B).num)) *
                   (((M₁ y.1).mass A).den * ((E.eval g₂.eps).den * ((M₂ y.2).mass B).den))
          have heq :
              (((M₁ y.1).mass A).num * ((E.eval g₂.eps).num * ((M₂ y.2).mass B).num)) *
                ((E.eval g₂.eps).den * (((M₁ y.1).mass A).den * ((M₂ y.2).mass B).den)) =
              ((E.eval g₂.eps).num * (((M₁ y.1).mass A).num * ((M₂ y.2).mass B).num)) *
                (((M₁ y.1).mass A).den * ((E.eval g₂.eps).den * ((M₂ y.2).mass B).den)) := by
            ac_rfl
          exact Nat.le_of_eq heq
        exact NonNegRat.le_trans hcomm (rat_mul_le_mul hE (NonNegRat.le_refl _))
      have s3b : ((M₁ y.1).mass A).mul g₂.delta ≤ ratMax g₁.delta g₂.delta :=
        NonNegRat.le_trans (rat_mul_le_mul hm1 (NonNegRat.le_refl _))
          (NonNegRat.le_trans (rat_one_mul_le _) hd)
      exact NonNegRat.le_trans s1 (NonNegRat.le_trans s2 (NonNegRat.add_le_add s3a s3b))

/-!
## 5. Laplace & Gaussian Mechanism Specifications
-/

/-- Laplace mechanism specification: L1-sensitivity `Δ` and positive noise scale `b`. -/
structure LaplaceMech where
  sensitivity : NonNegRat
  scale       : NonNegRat
  scalePos    : 0 < scale.num
  deriving DecidableEq, Repr

/-- Exact privacy loss `Δ / b` of a `LaplaceMech`. -/
def LaplaceMech.privacyLoss (m : LaplaceMech) : NonNegRat :=
  ratDivPos m.sensitivity m.scale m.scalePos

/-- Gaussian mechanism specification: L2-sensitivity `Δ₂`, standard deviation `σ > 0`,
    and failure probability `δ` with rational log-factor `logBound ≥ 2 ln(1.25 / δ)`. -/
structure GaussianMech where
  l2Sensitivity : NonNegRat
  sigma         : NonNegRat
  sigmaPos      : 0 < sigma.num
  delta         : NonNegRat
  logBound      : NonNegRat
  deriving DecidableEq, Repr

/-- **Laplace Scale Sufficiency Theorem**:
    for L1-sensitivity `Δ` and privacy budget `ε > 0`, choosing noise scale `b ≥ Δ / ε`
    satisfies the exact Laplace DP inequality `Δ ≤ b * ε`. -/
theorem laplace_scale_sufficient (Δ ε b : NonNegRat) (hε : 0 < ε.num)
    (hb : ratDivPos Δ ε hε ≤ b) :
    Δ ≤ b.mul ε := by
  change (Δ.num * ε.den) * b.den ≤ b.num * (Δ.den * ε.num) at hb
  change Δ.num * (b.den * ε.den) ≤ (b.num * ε.num) * Δ.den
  have hlhs : Δ.num * (b.den * ε.den) = (Δ.num * ε.den) * b.den := by ac_rfl
  have hrhs : (b.num * ε.num) * Δ.den = b.num * (Δ.den * ε.num) := by ac_rfl
  rw [hlhs, hrhs]
  exact hb

/-- Corollary for `LaplaceMech`: if `m.scale ≥ m.sensitivity / ε`, then `m.privacyLoss ≤ ε`. -/
theorem laplace_mech_budget_sound (m : LaplaceMech) (ε : NonNegRat) (hε : 0 < ε.num)
    (hb : ratDivPos m.sensitivity ε hε ≤ m.scale) :
    m.privacyLoss ≤ ε := by
  have hmul := laplace_scale_sufficient m.sensitivity ε m.scale hε hb
  change m.sensitivity.num * (m.scale.den * ε.den) ≤ (m.scale.num * ε.num) * m.sensitivity.den at hmul
  change (m.sensitivity.num * m.scale.den) * ε.den ≤ ε.num * (m.sensitivity.den * m.scale.num)
  have hlhs : (m.sensitivity.num * m.scale.den) * ε.den =
      m.sensitivity.num * (m.scale.den * ε.den) := by ac_rfl
  have hrhs : ε.num * (m.sensitivity.den * m.scale.num) =
      (m.scale.num * ε.num) * m.sensitivity.den := by ac_rfl
  rw [hlhs, hrhs]
  exact hmul

/-- **Gaussian Variance Sufficiency Theorem**:
    if `σ^2 ≥ (logBound * Δ₂^2) / ε^2` (where `logBound ≥ 2 ln(1.25 / δ)`),
    then `logBound * Δ₂^2 ≤ σ^2 * ε^2`. -/
theorem gaussian_sigma_sufficient (m : GaussianMech) (ε : NonNegRat) (hε : 0 < ε.num)
    (hσ : ratDivPos (m.logBound.mul (m.l2Sensitivity.mul m.l2Sensitivity)) (ε.mul ε)
            (Nat.mul_pos hε hε) ≤ m.sigma.mul m.sigma) :
    m.logBound.mul (m.l2Sensitivity.mul m.l2Sensitivity) ≤
      (m.sigma.mul m.sigma).mul (ε.mul ε) :=
  laplace_scale_sufficient
    (m.logBound.mul (m.l2Sensitivity.mul m.l2Sensitivity))
    (ε.mul ε)
    (m.sigma.mul m.sigma)
    (Nat.mul_pos hε hε)
    hσ

/-!
## 6. CKKS Leveled Homomorphic Encryption Noise Budget
-/

/-- CKKS leveled homomorphic encryption noise-budget parameters across `depth` rescaled
    multiplicative levels under decryption modulus `modulusQ`. -/
structure CkksNoiseBudget where
  modulusQ     : NonNegRat
  initNoise    : NonNegRat
  levelFactor  : NonNegRat
  rescaleNoise : NonNegRat
  depth        : Nat
  deriving DecidableEq, Repr

namespace CkksNoiseBudget

/-- Decryption threshold `Q / 2` below which CKKS approximate decryption succeeds. -/
def decryptionThreshold (b : CkksNoiseBudget) : NonNegRat :=
  b.modulusQ.mul ⟨1, 2, by decide⟩

/-- Recursive noise upper bound after `ℓ` rescaled multiplicative levels:
    `e_0 = initNoise`, `e_{ℓ+1} = levelFactor * e_ℓ + rescaleNoise`. -/
def noiseAtLevel (b : CkksNoiseBudget) : Nat → NonNegRat
  | 0     => b.initNoise
  | ℓ + 1 => (b.levelFactor.mul (noiseAtLevel b ℓ)).add b.rescaleNoise

/-- Closed-form noise envelope `α^ℓ * (B_0 + ℓ * B_scale)`. -/
def closedFormNoise (b : CkksNoiseBudget) (ℓ : Nat) : NonNegRat :=
  (ratPow b.levelFactor ℓ).mul (b.initNoise.add ((NonNegRat.ofNat ℓ).mul b.rescaleNoise))

/-- Executable checker verifying `1 ≤ levelFactor` and `noiseAtLevel depth ≤ Q / 2`. -/
def checkBudget (b : CkksNoiseBudget) : Bool :=
  NonNegRat.one.leBool b.levelFactor &&
  (b.noiseAtLevel b.depth).leBool b.decryptionThreshold

theorem noiseAtLevel_mono (b : CkksNoiseBudget) (hα : NonNegRat.one ≤ b.levelFactor)
    {ℓ₁ ℓ₂ : Nat} (h : ℓ₁ ≤ ℓ₂) :
    b.noiseAtLevel ℓ₁ ≤ b.noiseAtLevel ℓ₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact NonNegRat.le_refl _
  | succ k ih =>
      have hstep : b.noiseAtLevel (ℓ₁ + k) ≤ b.noiseAtLevel (ℓ₁ + k + 1) := by
        simp only [noiseAtLevel]
        have hmul : b.noiseAtLevel (ℓ₁ + k) ≤ b.levelFactor.mul (b.noiseAtLevel (ℓ₁ + k)) :=
          NonNegRat.le_trans (rat_le_one_mul _) (rat_mul_le_mul hα (NonNegRat.le_refl _))
        exact NonNegRat.le_trans hmul (rat_le_add_right _ b.rescaleNoise)
      exact NonNegRat.le_trans ih hstep

/-- Closed-form inductive upper bound: for `levelFactor ≥ 1`,
    `noiseAtLevel b ℓ ≤ levelFactor^ℓ * (initNoise + ℓ * rescaleNoise)`. -/
theorem noiseAtLevel_le_closedForm (b : CkksNoiseBudget) (hα : NonNegRat.one ≤ b.levelFactor)
    (ℓ : Nat) :
    b.noiseAtLevel ℓ ≤ b.closedFormNoise ℓ := by
  induction ℓ with
  | zero =>
      simp only [noiseAtLevel, closedFormNoise, ratPow]
      have h0 : b.initNoise ≤ b.initNoise.add ((NonNegRat.ofNat 0).mul b.rescaleNoise) :=
        rat_le_add_right b.initNoise _
      exact NonNegRat.le_trans (rat_le_one_mul _) (rat_mul_le_mul (NonNegRat.le_refl _) h0)
  | succ k ih =>
      simp only [noiseAtLevel, closedFormNoise, ratPow]
      have s1 : b.levelFactor.mul (b.noiseAtLevel k) ≤
          (b.levelFactor.mul (ratPow b.levelFactor k)).mul
            (b.initNoise.add ((NonNegRat.ofNat k).mul b.rescaleNoise)) := by
        have hrec := rat_mul_le_mul (NonNegRat.le_refl b.levelFactor) ih
        have hassoc :
            b.levelFactor.mul
              ((ratPow b.levelFactor k).mul
                (b.initNoise.add ((NonNegRat.ofNat k).mul b.rescaleNoise))) ≤
            (b.levelFactor.mul (ratPow b.levelFactor k)).mul
              (b.initNoise.add ((NonNegRat.ofNat k).mul b.rescaleNoise)) := by
          change (b.levelFactor.num * ((ratPow b.levelFactor k).num * _)) *
                   ((b.levelFactor.den * (ratPow b.levelFactor k).den) * _) ≤
                 ((b.levelFactor.num * (ratPow b.levelFactor k).num) * _) *
                   (b.levelFactor.den * ((ratPow b.levelFactor k).den * _))
          have heq :
              (b.levelFactor.num * ((ratPow b.levelFactor k).num *
                (b.initNoise.add ((NonNegRat.ofNat k).mul b.rescaleNoise)).num)) *
                ((b.levelFactor.den * (ratPow b.levelFactor k).den) *
                  (b.initNoise.add ((NonNegRat.ofNat k).mul b.rescaleNoise)).den) =
              ((b.levelFactor.num * (ratPow b.levelFactor k).num) *
                (b.initNoise.add ((NonNegRat.ofNat k).mul b.rescaleNoise)).num) *
                (b.levelFactor.den * ((ratPow b.levelFactor k).den *
                  (b.initNoise.add ((NonNegRat.ofNat k).mul b.rescaleNoise)).den)) := by
            ac_rfl
          exact Nat.le_of_eq heq
        exact NonNegRat.le_trans hrec hassoc
      have hpow_ge_one : NonNegRat.one ≤ b.levelFactor.mul (ratPow b.levelFactor k) :=
        ratPow_one_le b.levelFactor hα (k + 1)
      have s2 : b.rescaleNoise ≤ (b.levelFactor.mul (ratPow b.levelFactor k)).mul b.rescaleNoise :=
        NonNegRat.le_trans (rat_le_one_mul b.rescaleNoise)
          (rat_mul_le_mul hpow_ge_one (NonNegRat.le_refl _))
      have s3 :
          ((b.levelFactor.mul (ratPow b.levelFactor k)).mul
            (b.initNoise.add ((NonNegRat.ofNat k).mul b.rescaleNoise))).add
          ((b.levelFactor.mul (ratPow b.levelFactor k)).mul b.rescaleNoise) ≤
          (b.levelFactor.mul (ratPow b.levelFactor k)).mul
            ((b.initNoise.add ((NonNegRat.ofNat k).mul b.rescaleNoise)).add b.rescaleNoise) :=
        rat_mul_add_ge _ _ _
      have hinner :
          (b.initNoise.add ((NonNegRat.ofNat k).mul b.rescaleNoise)).add b.rescaleNoise ≤
          b.initNoise.add ((NonNegRat.ofNat (k + 1)).mul b.rescaleNoise) := by
        have hstep :
            ((NonNegRat.ofNat k).mul b.rescaleNoise).add b.rescaleNoise ≤
            (NonNegRat.ofNat (k + 1)).mul b.rescaleNoise := by
          change ((k * b.rescaleNoise.num) * b.rescaleNoise.den +
                   b.rescaleNoise.num * (1 * b.rescaleNoise.den)) * (1 * b.rescaleNoise.den) ≤
                 ((k + 1) * b.rescaleNoise.num) * ((1 * b.rescaleNoise.den) * b.rescaleNoise.den)
          have heq :
              ((k * b.rescaleNoise.num) * b.rescaleNoise.den +
                b.rescaleNoise.num * (1 * b.rescaleNoise.den)) * (1 * b.rescaleNoise.den) =
              ((k + 1) * b.rescaleNoise.num) * ((1 * b.rescaleNoise.den) * b.rescaleNoise.den) := by
            simp only [Nat.one_mul, Nat.add_mul]
            have h1 : k * b.rescaleNoise.num * b.rescaleNoise.den * b.rescaleNoise.den =
                      k * b.rescaleNoise.num * (b.rescaleNoise.den * b.rescaleNoise.den) := by ac_rfl
            have h2 : b.rescaleNoise.num * b.rescaleNoise.den * b.rescaleNoise.den =
                      b.rescaleNoise.num * (b.rescaleNoise.den * b.rescaleNoise.den) := by ac_rfl
            omega
          exact Nat.le_of_eq heq
        exact NonNegRat.le_trans (rat_add_assoc_le _ _ _)
          (NonNegRat.add_le_add (NonNegRat.le_refl _) hstep)
      exact NonNegRat.le_trans (NonNegRat.add_le_add s1 s2)
        (NonNegRat.le_trans s3 (rat_mul_le_mul (NonNegRat.le_refl _) hinner))

end CkksNoiseBudget

/-- **CKKS Multiplicative-Depth Noise Soundness Theorem**:
    whenever `b.checkBudget = true`, the noise bound stays below the decryption
    threshold `Q / 2` across EVERY rescaled level `0 ≤ ℓ ≤ b.depth`. -/
theorem ckks_depth_noise_sound (b : CkksNoiseBudget) (h : b.checkBudget = true) :
    ∀ ℓ, ℓ ≤ b.depth → b.noiseAtLevel ℓ ≤ b.decryptionThreshold := by
  unfold CkksNoiseBudget.checkBudget at h
  simp only [Bool.and_eq_true] at h
  have hα : NonNegRat.one ≤ b.levelFactor := NonNegRat.leBool_sound h.1
  have htop : b.noiseAtLevel b.depth ≤ b.decryptionThreshold := NonNegRat.leBool_sound h.2
  intro ℓ hℓ
  exact NonNegRat.le_trans (b.noiseAtLevel_mono hα hℓ) htop

/-- **CKKS Closed-Form Noise-Budget Soundness Theorem**:
    if `1 ≤ levelFactor` and the closed-form envelope `α^L * (B_0 + L * B_scale) ≤ Q / 2`,
    then every rescaled level `0 ≤ ℓ ≤ L` stays safely below `Q / 2`. -/
theorem ckks_depth_noise_closed_form_sound (b : CkksNoiseBudget)
    (hα : NonNegRat.one ≤ b.levelFactor)
    (hclosed : b.closedFormNoise b.depth ≤ b.decryptionThreshold) :
    ∀ ℓ, ℓ ≤ b.depth → b.noiseAtLevel ℓ ≤ b.decryptionThreshold := by
  intro ℓ hℓ
  exact NonNegRat.le_trans
    (b.noiseAtLevel_mono hα hℓ)
    (NonNegRat.le_trans (b.noiseAtLevel_le_closedForm hα b.depth) hclosed)

end ProofOven.Measure
