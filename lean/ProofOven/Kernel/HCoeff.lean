/-
  ProofOven.Kernel.HCoeff
  Patarin's H-Coefficient Technique (`h_coeff_bound`), Chi-Squared Total Variation
  Distance bound (`chi_squared_tvd_bound`), and concrete Even–Mansour & AES-GCM
  specialization lemmas in exact `Nat` / `NonNegRat` / `RatBound` arithmetic.
  Tier-A kernel module (zero Mathlib imports, zero `sorry`, standard axioms only).
-/

import ProofOven.Kernel.HopProof
import ProofOven.Kernel.PRHL

namespace ProofOven.Kernel.HCoeff

open ProofOven.Kernel

/-!
## 1. Finite Transcript Space & Exact Weight Helpers
-/

/-- Finite sum of `Nat`-valued weights over a list of transcripts. -/
def sumWeight {τ : Type} (ts : List τ) (w : τ → Nat) : Nat :=
  match ts with
  | []      => 0
  | t :: rs => w t + sumWeight rs w

theorem sumWeight_mono {τ : Type} (ts : List τ) (f g : τ → Nat)
    (h : ∀ t, t ∈ ts → f t ≤ g t) :
    sumWeight ts f ≤ sumWeight ts g := by
  induction ts with
  | nil => exact Nat.le_refl 0
  | cons t rs ih =>
      simp only [sumWeight]
      exact Nat.add_le_add (h t (List.Mem.head rs))
        (ih (fun x hx => h x (List.Mem.tail t hx)))

theorem sumWeight_add {τ : Type} (ts : List τ) (f g : τ → Nat) :
    sumWeight ts (fun t => f t + g t) = sumWeight ts f + sumWeight ts g := by
  induction ts with
  | nil => rfl
  | cons t rs ih =>
      simp only [sumWeight, ih]
      omega

theorem sumWeight_mul_right {τ : Type} (ts : List τ) (f : τ → Nat) (c : Nat) :
    sumWeight ts (fun t => f t * c) = sumWeight ts f * c := by
  induction ts with
  | nil => simp [sumWeight]
  | cons t rs ih =>
      simp only [sumWeight, ih, Nat.add_mul]

/-- Good/bad transcript partition identity: any event weight splits cleanly into its
    good-transcript part and bad-transcript part. -/
theorem sumWeight_good_bad_split {τ : Type} (ts : List τ) (w : τ → Nat) (isBad E : τ → Bool) :
    sumWeight ts (fun t => if E t then w t else 0) =
    sumWeight ts (fun t => if !isBad t && E t then w t else 0) +
    sumWeight ts (fun t => if isBad t && E t then w t else 0) := by
  rw [← sumWeight_add]
  induction ts with
  | nil => rfl
  | cons t rs ih =>
      simp only [sumWeight]
      have hpt : (if E t then w t else 0) =
          (if !isBad t && E t then w t else 0) + (if isBad t && E t then w t else 0) := by
        cases isBad t <;> cases E t <;> simp
      omega

/-- Exact complement identity: `weight E + weight (¬E) = totalWeight`. -/
theorem sumWeight_event_add_not {τ : Type} (ts : List τ) (w : τ → Nat) (E : τ → Bool) :
    sumWeight ts (fun t => if E t then w t else 0) +
    sumWeight ts (fun t => if !E t then w t else 0) =
    sumWeight ts w := by
  rw [← sumWeight_add]
  induction ts with
  | nil => rfl
  | cons t rs ih =>
      simp only [sumWeight]
      have hpt : (if E t then w t else 0) + (if !E t then w t else 0) = w t := by
        cases E t <;> simp
      omega

/-!
## 2. Patarin's H-Coefficient Theorem (`h_coeff_bound`)
-/

/-- Finite real-vs-ideal transcript experiment for Patarin's H-Coefficient technique. -/
structure TranscriptSystem (τ : Type) where
  transcripts : List τ
  realW       : τ → Nat
  idealW      : τ → Nat
  realDenom   : Nat
  idealDenom  : Nat
  realDenPos  : 0 < realDenom
  idealDenPos : 0 < idealDenom
  realTotalLe : sumWeight transcripts realW ≤ realDenom
  idealTotalLe : sumWeight transcripts idealW ≤ idealDenom
  isBad       : τ → Bool

namespace TranscriptSystem

/-- Unnormalized ideal probability weight of event `E`. -/
def idealEventW {τ : Type} (S : TranscriptSystem τ) (E : τ → Bool) : Nat :=
  sumWeight S.transcripts (fun t => if E t then S.idealW t else 0)

/-- Unnormalized real probability weight of event `E`. -/
def realEventW {τ : Type} (S : TranscriptSystem τ) (E : τ → Bool) : Nat :=
  sumWeight S.transcripts (fun t => if E t then S.realW t else 0)

/-- Unnormalized ideal probability weight of the bad transcript set `Bad`. -/
def idealBadW {τ : Type} (S : TranscriptSystem τ) : Nat :=
  sumWeight S.transcripts (fun t => if S.isBad t then S.idealW t else 0)

/-- Exact rational ideal event probability `Pr[T_ideal ∈ E]`. -/
def idealEventProb {τ : Type} (S : TranscriptSystem τ) (E : τ → Bool) : NonNegRat :=
  ⟨S.idealEventW E, S.idealDenom, S.idealDenPos⟩

/-- Exact rational real event probability `Pr[T_real ∈ E]`. -/
def realEventProb {τ : Type} (S : TranscriptSystem τ) (E : τ → Bool) : NonNegRat :=
  ⟨S.realEventW E, S.realDenom, S.realDenPos⟩

/-- Exact rational ideal bad-transcript probability `Pr[T_ideal ∈ Bad]`. -/
def idealBadProb {τ : Type} (S : TranscriptSystem τ) : NonNegRat :=
  ⟨S.idealBadW, S.idealDenom, S.idealDenPos⟩

/-- Good-transcript ratio hypothesis (`Pr_real[t] / Pr_ideal[t] ≥ 1 - ε₁` for all good `t`):
    written exactly without division or negative numbers as
    `(ε₁.den - ε₁.num) * idealW t * realDenom ≤ ε₁.den * realW t * idealDenom`. -/
def GoodRatioBound {τ : Type} (S : TranscriptSystem τ) (eps1 : NonNegRat) : Prop :=
  eps1.num ≤ eps1.den ∧
  ∀ t, t ∈ S.transcripts → S.isBad t = false →
    (eps1.den - eps1.num) * S.idealW t * S.realDenom ≤
    eps1.den * S.realW t * S.idealDenom

end TranscriptSystem

/-- Exact cross-multiplied Patarin H-Coefficient inequality:
    when every good transcript satisfies `Pr_real[t] / Pr_ideal[t] ≥ 1 - ε₁`,
    for EVERY distinguisher event `E`:
      `Pr[T_ideal ∈ E] ≤ Pr[T_real ∈ E] + Pr[T_ideal ∈ Bad] + ε₁`. -/
theorem h_coeff_bound_nat {τ : Type} (S : TranscriptSystem τ) (eps1 : NonNegRat)
    (hgood : S.GoodRatioBound eps1) (E : τ → Bool) :
    S.idealEventW E * S.realDenom * eps1.den ≤
    S.realEventW E * S.idealDenom * eps1.den +
    S.idealBadW * S.realDenom * eps1.den +
    S.idealDenom * S.realDenom * eps1.num := by
  have hle1 : eps1.num ≤ eps1.den := hgood.1
  have hpt : ∀ t, t ∈ S.transcripts →
      (if E t then S.idealW t else 0) * S.realDenom * eps1.den ≤
      (if E t then S.realW t else 0) * S.idealDenom * eps1.den +
      (if S.isBad t then S.idealW t else 0) * S.realDenom * eps1.den +
      S.idealW t * S.realDenom * eps1.num := by
    intro t ht
    cases hbad : S.isBad t with
    | true =>
        cases hE : E t with
        | false => simp
        | true =>
            simp only [↓reduceIte]
            omega
    | false =>
        cases hE : E t with
        | false => simp
        | true =>
            simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_mul, Nat.add_zero]
            have hratio := hgood.2 t ht hbad
            have hdecomp : S.idealW t * S.realDenom * eps1.den =
                (eps1.den - eps1.num) * S.idealW t * S.realDenom +
                S.idealW t * S.realDenom * eps1.num := by
              calc S.idealW t * S.realDenom * eps1.den
                  = S.idealW t * S.realDenom * ((eps1.den - eps1.num) + eps1.num) := by
                      rw [Nat.sub_add_cancel hle1]
                _ = S.idealW t * S.realDenom * (eps1.den - eps1.num) +
                    S.idealW t * S.realDenom * eps1.num := Nat.mul_add _ _ _
                _ = (eps1.den - eps1.num) * S.idealW t * S.realDenom +
                    S.idealW t * S.realDenom * eps1.num := by
                      congr 1; ac_rfl
            have hcomm : eps1.den * S.realW t * S.idealDenom =
                S.realW t * S.idealDenom * eps1.den := by ac_rfl
            rw [hdecomp]
            rw [hcomm] at hratio
            exact Nat.add_le_add_right hratio _
  have hsum := sumWeight_mono S.transcripts _ _ hpt
  rw [sumWeight_mul_right, sumWeight_mul_right,
      sumWeight_add, sumWeight_add,
      sumWeight_mul_right, sumWeight_mul_right,
      sumWeight_mul_right, sumWeight_mul_right,
      sumWeight_mul_right, sumWeight_mul_right] at hsum
  have htot : sumWeight S.transcripts S.idealW * S.realDenom * eps1.num ≤
      S.idealDenom * S.realDenom * eps1.num :=
    Nat.mul_le_mul_right eps1.num (Nat.mul_le_mul_right S.realDenom S.idealTotalLe)
  exact Nat.le_trans hsum (Nat.add_le_add_left htot _)

/-- Patarin's H-Coefficient Theorem (`h_coeff_bound`) in exact `NonNegRat` arithmetic:
    whenever every good transcript has ratio `Pr_real[t] / Pr_ideal[t] ≥ 1 - ε₁`,
    for EVERY distinguisher event `E`:
      `Pr[T_ideal ∈ E] ≤ Pr[T_real ∈ E] + Pr[T_ideal ∈ Bad] + ε₁`. -/
theorem h_coeff_bound {τ : Type} (S : TranscriptSystem τ) (eps1 : NonNegRat)
    (hgood : S.GoodRatioBound eps1) (E : τ → Bool) :
    S.idealEventProb E ≤ (S.realEventProb E).add (S.idealBadProb.add eps1) := by
  change S.idealEventW E * (S.realDenom * (S.idealDenom * eps1.den)) ≤
    (S.realEventW E * (S.idealDenom * eps1.den) +
     (S.idealBadW * eps1.den + eps1.num * S.idealDenom) * S.realDenom) * S.idealDenom
  have hnat := h_coeff_bound_nat S eps1 hgood E
  have hmul := Nat.mul_le_mul_right S.idealDenom hnat
  calc S.idealEventW E * (S.realDenom * (S.idealDenom * eps1.den))
      = S.idealEventW E * S.realDenom * eps1.den * S.idealDenom := by ac_rfl
    _ ≤ (S.realEventW E * S.idealDenom * eps1.den +
         S.idealBadW * S.realDenom * eps1.den +
         S.idealDenom * S.realDenom * eps1.num) * S.idealDenom := hmul
    _ = (S.realEventW E * (S.idealDenom * eps1.den) +
         (S.idealBadW * eps1.den + eps1.num * S.idealDenom) * S.realDenom) * S.idealDenom := by
          congr 1
          rw [Nat.add_mul]
          simp only [Nat.add_assoc]
          congr 1
          · ac_rfl
          · congr 1 <;> ac_rfl

/-- Two-sided H-Coefficient advantage bound for normalized (total-mass-1) distributions:
    both `Pr_ideal[E] - Pr_real[E]` AND `Pr_real[E] - Pr_ideal[E]` are bounded by
    `Pr_ideal[Bad] + ε₁` (applying `h_coeff_bound_nat` to both `E` and `!E`). -/
theorem h_coeff_two_sided_bound {τ : Type} (S : TranscriptSystem τ) (eps1 : NonNegRat)
    (hgood : S.GoodRatioBound eps1)
    (hfullR : sumWeight S.transcripts S.realW = S.realDenom)
    (hfullI : sumWeight S.transcripts S.idealW = S.idealDenom)
    (E : τ → Bool) :
    S.idealEventProb E ≤ (S.realEventProb E).add (S.idealBadProb.add eps1) ∧
    S.realEventProb E ≤ (S.idealEventProb E).add (S.idealBadProb.add eps1) := by
  refine ⟨h_coeff_bound S eps1 hgood E, ?_⟩
  have hcomp := h_coeff_bound_nat S eps1 hgood (fun t => !E t)
  have hI : S.idealEventW E + S.idealEventW (fun t => !E t) = S.idealDenom := by
    unfold TranscriptSystem.idealEventW
    rw [sumWeight_event_add_not, hfullI]
  have hR : S.realEventW E + S.realEventW (fun t => !E t) = S.realDenom := by
    unfold TranscriptSystem.realEventW
    rw [sumWeight_event_add_not, hfullR]
  have hrev :
      S.realEventW E * S.idealDenom * eps1.den ≤
      S.idealEventW E * S.realDenom * eps1.den +
      S.idealBadW * S.realDenom * eps1.den +
      S.idealDenom * S.realDenom * eps1.num := by
    have hsumI : S.idealEventW E * S.realDenom * eps1.den +
        S.idealEventW (fun t => !E t) * S.realDenom * eps1.den =
        S.idealDenom * S.realDenom * eps1.den := by
      rw [← Nat.add_mul, ← Nat.add_mul, hI]
    have hsumR : S.realEventW E * S.idealDenom * eps1.den +
        S.realEventW (fun t => !E t) * S.idealDenom * eps1.den =
        S.idealDenom * S.realDenom * eps1.den := by
      rw [← Nat.add_mul, ← Nat.add_mul, hR]
      ac_rfl
    omega
  change S.realEventW E * (S.idealDenom * (S.idealDenom * eps1.den)) ≤
    (S.idealEventW E * (S.idealDenom * eps1.den) +
     (S.idealBadW * eps1.den + eps1.num * S.idealDenom) * S.idealDenom) * S.realDenom
  have hmul := Nat.mul_le_mul_right S.idealDenom hrev
  calc S.realEventW E * (S.idealDenom * (S.idealDenom * eps1.den))
      = S.realEventW E * S.idealDenom * eps1.den * S.idealDenom := by ac_rfl
    _ ≤ (S.idealEventW E * S.realDenom * eps1.den +
         S.idealBadW * S.realDenom * eps1.den +
         S.idealDenom * S.realDenom * eps1.num) * S.idealDenom := hmul
    _ = (S.idealEventW E * (S.idealDenom * eps1.den) +
         (S.idealBadW * eps1.den + eps1.num * S.idealDenom) * S.idealDenom) * S.realDenom := by
          simp only [Nat.add_mul, Nat.add_assoc]
          congr 1
          · ac_rfl
          · congr 1 <;> ac_rfl

/-!
## 3. Chi-Squared Method (`chi_squared_tvd_bound`)
-/

/-- A single outcome entry `(d, q)` for Chi-Squared divergence: `d = |p_i - q_i|` is the
    unnormalized absolute deviation and `q > 0` is the positive ideal weight. -/
structure ChiEntry where
  dev  : Nat
  qW   : Nat
  qPos : 0 < qW
  deriving DecidableEq, Repr

def sumDev : List ChiEntry → Nat
  | []      => 0
  | e :: rs => e.dev + sumDev rs

def sumQW : List ChiEntry → Nat
  | []      => 0
  | e :: rs => e.qW + sumQW rs

/-- Exact rational unnormalized Chi-Squared divergence `∑ d_i^2 / q_i`. -/
def sumChiSq : List ChiEntry → NonNegRat
  | []      => NonNegRat.zero
  | e :: rs => NonNegRat.add ⟨e.dev * e.dev, e.qW, e.qPos⟩ (sumChiSq rs)

private theorem nat_two_mul_le_sq_add_sq (a b : Nat) : 2 * a * b ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have heq : a * a + (a + k) * (a + k) = 2 * a * (a + k) + k * k := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul]
      have hc : k * a = a * k := Nat.mul_comm k a
      omega
    omega
  · have h' : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_ge h)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h'
    have heq : (b + k) * (b + k) + b * b = 2 * (b + k) * b + k * k := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul]
      have hc : b * k = k * b := Nat.mul_comm b k
      omega
    omega

private theorem rat_ofNat_add (a b : Nat) :
    NonNegRat.ofNat (a + b) = (NonNegRat.ofNat a).add (NonNegRat.ofNat b) := by
  simp [NonNegRat.ofNat, NonNegRat.add]

private theorem rat_ofNat_mul (a b : Nat) :
    NonNegRat.ofNat (a * b) = (NonNegRat.ofNat a).mul (NonNegRat.ofNat b) := by
  simp [NonNegRat.ofNat, NonNegRat.mul]

private theorem rat_mul_add_left (a b c : NonNegRat) :
    a.mul (b.add c) ≤ (a.mul b).add (a.mul c) ∧
    (a.mul b).add (a.mul c) ≤ a.mul (b.add c) := by
  constructor
  · change a.num * (b.num * c.den + c.num * b.den) * (a.den * b.den * (a.den * c.den)) ≤
      (a.num * b.num * (a.den * c.den) + a.num * c.num * (a.den * b.den)) * (a.den * (b.den * c.den))
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add (Nat.le_of_eq (by ac_rfl)) (Nat.le_of_eq (by ac_rfl))
  · change (a.num * b.num * (a.den * c.den) + a.num * c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) ≤
      a.num * (b.num * c.den + c.num * b.den) * (a.den * b.den * (a.den * c.den))
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add (Nat.le_of_eq (by ac_rfl)) (Nat.le_of_eq (by ac_rfl))

private theorem rat_mul_le_mul {a₁ a₂ b₁ b₂ : NonNegRat} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    a₁.mul a₂ ≤ b₁.mul b₂ := by
  change a₁.num * b₁.den ≤ b₁.num * a₁.den at h₁
  change a₂.num * b₂.den ≤ b₂.num * a₂.den at h₂
  change a₁.num * a₂.num * (b₁.den * b₂.den) ≤ b₁.num * b₂.num * (a₁.den * a₂.den)
  calc a₁.num * a₂.num * (b₁.den * b₂.den)
      = (a₁.num * b₁.den) * (a₂.num * b₂.den) := by ac_rfl
    _ ≤ (b₁.num * a₁.den) * (b₂.num * a₂.den) := Nat.mul_le_mul h₁ h₂
    _ = b₁.num * b₂.num * (a₁.den * a₂.den) := by ac_rfl

/-- Cross-term AM-GM inequality over `ChiEntry` lists:
    `2 * d * sumDev rs ≤ q * sumChiSq rs + sumQW rs * (d^2 / q)`. -/
private theorem chi_cross_term (e : ChiEntry) (rs : List ChiEntry) :
    NonNegRat.ofNat (2 * e.dev * sumDev rs) ≤
      ((NonNegRat.ofNat e.qW).mul (sumChiSq rs)).add
      ((NonNegRat.ofNat (sumQW rs)).mul ⟨e.dev * e.dev, e.qW, e.qPos⟩) := by
  induction rs with
  | nil =>
      simp only [sumDev, sumQW, sumChiSq, Nat.mul_zero]
      exact NonNegRat.zero_le _
  | cons r rest ih =>
      simp only [sumDev, sumQW, sumChiSq]
      have hpair : NonNegRat.ofNat (2 * e.dev * r.dev) ≤
          ((NonNegRat.ofNat e.qW).mul ⟨r.dev * r.dev, r.qW, r.qPos⟩).add
          ((NonNegRat.ofNat r.qW).mul ⟨e.dev * e.dev, e.qW, e.qPos⟩) := by
        change (2 * e.dev * r.dev) * (1 * r.qW * (1 * e.qW)) ≤
          (e.qW * (r.dev * r.dev) * (1 * e.qW) + r.qW * (e.dev * e.dev) * (1 * r.qW)) * 1
        have hamgm := nat_two_mul_le_sq_add_sq (e.dev * r.qW) (r.dev * e.qW)
        calc 2 * e.dev * r.dev * (1 * r.qW * (1 * e.qW))
            = 2 * (e.dev * r.qW) * (r.dev * e.qW) := by ac_rfl
          _ ≤ (e.dev * r.qW) * (e.dev * r.qW) + (r.dev * e.qW) * (r.dev * e.qW) := hamgm
          _ = (e.qW * (r.dev * r.dev) * (1 * e.qW) + r.qW * (e.dev * e.dev) * (1 * r.qW)) * 1 := by
                rw [Nat.mul_one, Nat.add_comm]
                congr 1 <;> ac_rfl
      have hsplit : NonNegRat.ofNat (2 * e.dev * (r.dev + sumDev rest)) =
          (NonNegRat.ofNat (2 * e.dev * r.dev)).add (NonNegRat.ofNat (2 * e.dev * sumDev rest)) := by
        rw [Nat.mul_add, rat_ofNat_add]
      rw [hsplit]
      have hsum := NonNegRat.add_le_add hpair ih
      have hdist1 := (rat_mul_add_left (NonNegRat.ofNat e.qW)
        ⟨r.dev * r.dev, r.qW, r.qPos⟩ (sumChiSq rest)).2
      have hdist2 :
          ((NonNegRat.ofNat r.qW).mul ⟨e.dev * e.dev, e.qW, e.qPos⟩).add
          ((NonNegRat.ofNat (sumQW rest)).mul ⟨e.dev * e.dev, e.qW, e.qPos⟩) ≤
          (NonNegRat.ofNat (r.qW + sumQW rest)).mul ⟨e.dev * e.dev, e.qW, e.qPos⟩ := by
        change (r.qW * (e.dev * e.dev) * (1 * e.qW) +
                sumQW rest * (e.dev * e.dev) * (1 * e.qW)) * (1 * e.qW) ≤
               (r.qW + sumQW rest) * (e.dev * e.dev) * (1 * e.qW * (1 * e.qW))
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
        exact Nat.add_le_add (Nat.le_of_eq (by ac_rfl)) (Nat.le_of_eq (by ac_rfl))
      have hreassoc :
          (((NonNegRat.ofNat e.qW).mul ⟨r.dev * r.dev, r.qW, r.qPos⟩).add
           ((NonNegRat.ofNat r.qW).mul ⟨e.dev * e.dev, e.qW, e.qPos⟩)).add
          (((NonNegRat.ofNat e.qW).mul (sumChiSq rest)).add
           ((NonNegRat.ofNat (sumQW rest)).mul ⟨e.dev * e.dev, e.qW, e.qPos⟩)) ≤
          (((NonNegRat.ofNat e.qW).mul ⟨r.dev * r.dev, r.qW, r.qPos⟩).add
           ((NonNegRat.ofNat e.qW).mul (sumChiSq rest))).add
          (((NonNegRat.ofNat r.qW).mul ⟨e.dev * e.dev, e.qW, e.qPos⟩).add
           ((NonNegRat.ofNat (sumQW rest)).mul ⟨e.dev * e.dev, e.qW, e.qPos⟩)) := by
        -- Pure rational addition associativity + commutativity
        let a := (NonNegRat.ofNat e.qW).mul ⟨r.dev * r.dev, r.qW, r.qPos⟩
        let b := (NonNegRat.ofNat r.qW).mul ⟨e.dev * e.dev, e.qW, e.qPos⟩
        let c := (NonNegRat.ofNat e.qW).mul (sumChiSq rest)
        let d := (NonNegRat.ofNat (sumQW rest)).mul ⟨e.dev * e.dev, e.qW, e.qPos⟩
        change ((a.num * b.den + b.num * a.den) * (c.den * d.den) +
                (c.num * d.den + d.num * c.den) * (a.den * b.den)) *
               ((a.den * c.den) * (b.den * d.den)) ≤
               ((a.num * c.den + c.num * a.den) * (b.den * d.den) +
                (b.num * d.den + d.num * b.den) * (a.den * c.den)) *
               ((a.den * b.den) * (c.den * d.den))
        simp only [Nat.add_mul]
        have t1 : a.num * b.den * (c.den * d.den) * (a.den * c.den * (b.den * d.den)) =
                  a.num * c.den * (b.den * d.den) * (a.den * b.den * (c.den * d.den)) := by ac_rfl
        have t2 : b.num * a.den * (c.den * d.den) * (a.den * c.den * (b.den * d.den)) =
                  b.num * d.den * (a.den * c.den) * (a.den * b.den * (c.den * d.den)) := by ac_rfl
        have t3 : c.num * d.den * (a.den * b.den) * (a.den * c.den * (b.den * d.den)) =
                  c.num * a.den * (b.den * d.den) * (a.den * b.den * (c.den * d.den)) := by ac_rfl
        have t4 : d.num * c.den * (a.den * b.den) * (a.den * c.den * (b.den * d.den)) =
                  d.num * b.den * (a.den * c.den) * (a.den * b.den * (c.den * d.den)) := by ac_rfl
        omega
      exact NonNegRat.le_trans hsum
        (NonNegRat.le_trans hreassoc (NonNegRat.add_le_add hdist1 hdist2))

/-- Core Cauchy–Schwarz Chi-Squared L1 inequality:
    `(∑ |p_i - q_i|)^2 ≤ (∑ q_i) * (∑ (p_i - q_i)^2 / q_i)`. -/
theorem chi_squared_l1_bound (xs : List ChiEntry) :
    NonNegRat.ofNat (sumDev xs * sumDev xs) ≤
    (NonNegRat.ofNat (sumQW xs)).mul (sumChiSq xs) := by
  induction xs with
  | nil =>
      simp [sumDev, sumQW, sumChiSq, NonNegRat.ofNat, NonNegRat.mul]
      exact NonNegRat.le_refl _
  | cons e rest ih =>
      simp only [sumDev, sumQW, sumChiSq]
      have hlhs : (e.dev + sumDev rest) * (e.dev + sumDev rest) =
          e.dev * e.dev + 2 * e.dev * sumDev rest + sumDev rest * sumDev rest := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul]
        have hc : sumDev rest * e.dev = e.dev * sumDev rest := Nat.mul_comm _ _
        omega
      rw [hlhs, rat_ofNat_add, rat_ofNat_add]
      have hhead : NonNegRat.ofNat (e.dev * e.dev) ≤
          (NonNegRat.ofNat e.qW).mul ⟨e.dev * e.dev, e.qW, e.qPos⟩ := by
        change (e.dev * e.dev) * (1 * e.qW) ≤ (e.qW * (e.dev * e.dev)) * 1
        exact Nat.le_of_eq (by ac_rfl)
      have hcross := chi_cross_term e rest
      have hstep :
          ((NonNegRat.ofNat (e.dev * e.dev)).add (NonNegRat.ofNat (2 * e.dev * sumDev rest))).add
          (NonNegRat.ofNat (sumDev rest * sumDev rest)) ≤
          (((NonNegRat.ofNat e.qW).mul ⟨e.dev * e.dev, e.qW, e.qPos⟩).add
           (((NonNegRat.ofNat e.qW).mul (sumChiSq rest)).add
            ((NonNegRat.ofNat (sumQW rest)).mul ⟨e.dev * e.dev, e.qW, e.qPos⟩))).add
          ((NonNegRat.ofNat (sumQW rest)).mul (sumChiSq rest)) :=
        NonNegRat.add_le_add (NonNegRat.add_le_add hhead hcross) ih
      -- Regroup the 4 terms into `(e.qW + sumQW rest) * (e.dev^2 / e.qW + sumChiSq rest)`
      have hregroup :
          (((NonNegRat.ofNat e.qW).mul ⟨e.dev * e.dev, e.qW, e.qPos⟩).add
           (((NonNegRat.ofNat e.qW).mul (sumChiSq rest)).add
            ((NonNegRat.ofNat (sumQW rest)).mul ⟨e.dev * e.dev, e.qW, e.qPos⟩))).add
          ((NonNegRat.ofNat (sumQW rest)).mul (sumChiSq rest)) ≤
          (NonNegRat.ofNat (e.qW + sumQW rest)).mul
          (NonNegRat.add ⟨e.dev * e.dev, e.qW, e.qPos⟩ (sumChiSq rest)) := by
        let q1 := NonNegRat.ofNat e.qW
        let q2 := NonNegRat.ofNat (sumQW rest)
        let c1 : NonNegRat := ⟨e.dev * e.dev, e.qW, e.qPos⟩
        let c2 := sumChiSq rest
        have h1 : (q1.mul c1).add ((q1.mul c2).add (q2.mul c1)) ≤
            ((q1.mul c1).add (q1.mul c2)).add (q2.mul c1) := by
          let a := q1.mul c1; let b := q1.mul c2; let c := q2.mul c1
          change (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) *
                 ((a.den * b.den) * c.den) ≤
                 ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) *
                 (a.den * (b.den * c.den))
          simp only [Nat.add_mul, Nat.mul_add]
          have e1 : a.num * (b.den * c.den) * (a.den * b.den * c.den) =
                    a.num * b.den * c.den * (a.den * (b.den * c.den)) := by ac_rfl
          have e2 : b.num * c.den * a.den * (a.den * b.den * c.den) =
                    b.num * a.den * c.den * (a.den * (b.den * c.den)) := by ac_rfl
          have e3 : c.num * b.den * a.den * (a.den * b.den * c.den) =
                    c.num * (a.den * b.den) * (a.den * (b.den * c.den)) := by ac_rfl
          omega
        have h2 : (((q1.mul c1).add (q1.mul c2)).add (q2.mul c1)).add (q2.mul c2) ≤
            ((q1.mul c1).add (q1.mul c2)).add ((q2.mul c1).add (q2.mul c2)) := by
          let a := (q1.mul c1).add (q1.mul c2); let b := q2.mul c1; let c := q2.mul c2
          change ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) *
                 (a.den * (b.den * c.den)) ≤
                 (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) *
                 ((a.den * b.den) * c.den)
          simp only [Nat.add_mul, Nat.mul_add]
          have e1 : a.num * b.den * c.den * (a.den * (b.den * c.den)) =
                    a.num * (b.den * c.den) * (a.den * b.den * c.den) := by ac_rfl
          have e2 : b.num * a.den * c.den * (a.den * (b.den * c.den)) =
                    b.num * c.den * a.den * (a.den * b.den * c.den) := by ac_rfl
          have e3 : c.num * (a.den * b.den) * (a.den * (b.den * c.den)) =
                    c.num * b.den * a.den * (a.den * b.den * c.den) := by ac_rfl
          omega
        have h3 : ((q1.mul c1).add (q1.mul c2)).add ((q2.mul c1).add (q2.mul c2)) ≤
            (q1.mul (c1.add c2)).add (q2.mul (c1.add c2)) :=
          NonNegRat.add_le_add (rat_mul_add_left q1 c1 c2).2 (rat_mul_add_left q2 c1 c2).2
        have h4 : (q1.mul (c1.add c2)).add (q2.mul (c1.add c2)) ≤
            (NonNegRat.ofNat (e.qW + sumQW rest)).mul (c1.add c2) := by
          let s := c1.add c2
          change (e.qW * s.num * (1 * s.den) + sumQW rest * s.num * (1 * s.den)) * (1 * s.den) ≤
                 (e.qW + sumQW rest) * s.num * (1 * s.den * (1 * s.den))
          rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
          exact Nat.add_le_add (Nat.le_of_eq (by ac_rfl)) (Nat.le_of_eq (by ac_rfl))
        exact NonNegRat.le_trans (NonNegRat.add_le_add h1 (NonNegRat.le_refl _))
          (NonNegRat.le_trans h2 (NonNegRat.le_trans h3 h4))
      exact NonNegRat.le_trans hstep hregroup

/-- Chi-Squared Total Variation Distance Bound (`chi_squared_tvd_bound`):
    for normalized total variation distance `tvd = (sumDev xs) / (2 * D)` where `sumQW xs ≤ D`,
    `tvd^2 ≤ (1 / 4) * χ²(P || Q)` where `χ²(P || Q) = (sumChiSq xs) / D`. -/
theorem chi_squared_tvd_bound (xs : List ChiEntry) (D : Nat) (hD : 0 < D)
    (hsumQ : sumQW xs ≤ D) :
    let tvd : NonNegRat := ⟨sumDev xs, 2 * D, Nat.mul_pos (by decide) hD⟩
    let chiSqNorm : NonNegRat := (sumChiSq xs).mul ⟨1, D, hD⟩
    let quarter : NonNegRat := ⟨1, 4, by decide⟩
    tvd.mul tvd ≤ quarter.mul chiSqNorm := by
  have hcs := chi_squared_l1_bound xs
  have hle : NonNegRat.ofNat (sumQW xs) ≤ NonNegRat.ofNat D := by
    change sumQW xs * 1 ≤ D * 1
    simpa using hsumQ
  have h1 : NonNegRat.ofNat (sumDev xs * sumDev xs) ≤
      (NonNegRat.ofNat D).mul (sumChiSq xs) :=
    NonNegRat.le_trans hcs (rat_mul_le_mul hle (NonNegRat.le_refl _))
  -- Clear denominators to compare `tvd^2` with `(1/4) * (sumChiSq / D)`
  change (sumDev xs * sumDev xs) * (4 * ((sumChiSq xs).den * D)) ≤
         (1 * ((sumChiSq xs).num * 1)) * ((2 * D) * (2 * D))
  change (sumDev xs * sumDev xs) * (1 * (sumChiSq xs).den) ≤
         (D * (sumChiSq xs).num) * 1 at h1
  have h1' : sumDev xs * sumDev xs * (sumChiSq xs).den ≤ D * (sumChiSq xs).num := by
    simpa using h1
  calc sumDev xs * sumDev xs * (4 * ((sumChiSq xs).den * D))
      = (sumDev xs * sumDev xs * (sumChiSq xs).den) * (4 * D) := by ac_rfl
    _ ≤ (D * (sumChiSq xs).num) * (4 * D) := Nat.mul_le_mul_right (4 * D) h1'
    _ = 1 * ((sumChiSq xs).num * 1) * (2 * D * (2 * D)) := by
          simp only [Nat.one_mul, Nat.mul_one]
          calc D * (sumChiSq xs).num * (4 * D)
              = (sumChiSq xs).num * (2 * 2 * D * D) := by
                  have h4 : (4 : Nat) = 2 * 2 := rfl
                  rw [h4]; ac_rfl
            _ = (sumChiSq xs).num * (2 * D * (2 * D)) := by ac_rfl

/-!
## 4. Concrete Mode Specializations: Even–Mansour & AES-GCM
-/

/-- Parameters for the 2-key Even–Mansour cipher `E_{k₁,k₂}(x) = P(x ⊕ k₁) ⊕ k₂`
    over an `n`-bit block domain `N = 2^n`, with `q_e` encryption queries and `q_p`
    ideal-permutation queries. -/
structure EvenMansourParams where
  domainSize : Nat
  qe         : Nat
  qp         : Nat
  domPos     : 0 < domainSize
  deriving DecidableEq, Repr

/-- Standard H-Coefficient Even–Mansour advantage bound `(2 * q_e * q_p) / N`. -/
def EvenMansourParams.advBound (p : EvenMansourParams) : NonNegRat :=
  ⟨2 * p.qe * p.qp, p.domainSize, p.domPos⟩

/-- Concrete Even–Mansour H-Coefficient specialization (`even_mansour_hcoeff_bound`):
    when bad-transcript probability (key-mask collision `x_i ⊕ u_j = k₁ ∨ y_i ⊕ v_j = k₂`)
    satisfies `Pr[T_ideal ∈ Bad] ≤ (2 * q_e * q_p) / N` and good-transcript ratio is at least `1`
    (`ε₁ = 0`), any distinguisher's advantage is bounded by `(2 * q_e * q_p) / N`. -/
theorem even_mansour_hcoeff_bound {τ : Type} (p : EvenMansourParams)
    (S : TranscriptSystem τ)
    (hbad : S.idealBadProb ≤ p.advBound)
    (hgood : S.GoodRatioBound NonNegRat.zero)
    (E : τ → Bool) :
    S.idealEventProb E ≤ (S.realEventProb E).add p.advBound := by
  have hhc := h_coeff_bound S NonNegRat.zero hgood E
  have hzero : S.idealBadProb.add NonNegRat.zero ≤ p.advBound := by
    have h1 : S.idealBadProb.add NonNegRat.zero ≤ S.idealBadProb := by
      change (S.idealBadW * 1 + 0 * S.idealDenom) * S.idealDenom ≤
             S.idealBadW * (S.idealDenom * 1)
      simp
    exact NonNegRat.le_trans h1 hbad
  exact NonNegRat.le_trans hhc (NonNegRat.add_le_add (NonNegRat.le_refl _) hzero)

/-- Parameters for nonce-respecting AES-GCM over block domain `N = 2^n`, with total
    encrypted block count `sigma`, forgery attempts `q_v`, and max tag polynomial degree `maxLen`. -/
structure AesGcmParams where
  domainSize : Nat
  sigma      : Nat
  qv         : Nat
  maxLen     : Nat
  domPos     : 0 < domainSize
  deriving DecidableEq, Repr

/-- Standard H-Coefficient AES-GCM AEAD security bound:
    `sigma * (sigma - 1) / (2 * N) + (q_v * maxLen) / N` (PRP/PRF switching + GHASH universality). -/
def AesGcmParams.advBound (p : AesGcmParams) : NonNegRat :=
  NonNegRat.add
    ⟨p.sigma * (p.sigma - 1), 2 * p.domainSize, Nat.mul_pos (by decide) p.domPos⟩
    ⟨p.qv * p.maxLen, p.domainSize, p.domPos⟩

/-- Concrete AES-GCM H-Coefficient specialization (`aes_gcm_hcoeff_bound`):
    when bad-transcript probability (CTR counter-block / PRP collision + GHASH forgery collision)
    is bounded by `p.advBound` and good-transcript ratio satisfies `≥ 1 - ε₁`,
    distinguishing advantage is bounded by `p.advBound + ε₁`. -/
theorem aes_gcm_hcoeff_bound {τ : Type} (p : AesGcmParams)
    (S : TranscriptSystem τ) (eps1 : NonNegRat)
    (hbad : S.idealBadProb ≤ p.advBound)
    (hgood : S.GoodRatioBound eps1)
    (E : τ → Bool) :
    S.idealEventProb E ≤ (S.realEventProb E).add (p.advBound.add eps1) := by
  have hhc := h_coeff_bound S eps1 hgood E
  have hsum := NonNegRat.add_le_add hbad (NonNegRat.le_refl eps1)
  exact NonNegRat.le_trans hhc (NonNegRat.add_le_add (NonNegRat.le_refl _) hsum)

/-- Bridge from `HCoeffEvidence` accepted in `HopProof` to exact `RatBound` dominance. -/
theorem hcoeff_evidence_bound_sound (ev : HCoeffEvidence) (hopLoss : RatBound)
    (h : (HopEvidence.hCoeff ev).isValidFor hopLoss = true) :
    ev.badTranscriptBound.add ev.goodRatioDeficit ≤ hopLoss := by
  simp only [HopEvidence.isValidFor, Bool.and_eq_true] at h
  exact RatBound.le_trans (RatBound.leBool_sound _ _ h.1.2) (RatBound.leBool_sound _ _ h.2)

end ProofOven.Kernel.HCoeff
