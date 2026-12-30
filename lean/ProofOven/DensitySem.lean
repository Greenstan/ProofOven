/-
  ProofOven.DensitySem
  Isolated Tier-B Lean 4 module providing Layer-2 finite-dimensional density-operator
  semantics over exact signed/non-negative rationals (`IntRat`, `NonNegRat`):
    1. Exact signed rational arithmetic (`IntRat`), `NonNegRat` metric helpers (`absDiff`,
       `intAbsDiff`, `half`, `minRat`), finite sums (`sumFin`), and exact rational
       Cauchy–Schwarz inequality.
    2. Finite-dimensional density states (`DensityState d`) carrying BOTH diagonal
       probabilities `probs i = ρ_{i,i}` and off-diagonal real coherences
       `offDiag i j = ρ_{i,j}`, general square matrices (`SqMatrix d`), and classical /
       c-q trace-preserving `KrausChannel d` stochastic transition channels.
    3. Exact coherence-sensitive trace distance (`traceDist`) combining diagonal and
       off-diagonal differences (capped at `1`), satisfying metric laws (`traceDist_self`,
       `traceDist_symm`, `traceDist_triangle`), c-q post-processing contractivity
       (`cq_post_processing_non_expansive`), and assigning exact distance `1` to
       orthogonal pure quantum states (`orthogonal_pure_states_traceDist_one`).
    4. Parameterized algebraic composition templates for finite-key BB84
       (`bb84_composable_trace_dist_bound`), pure/cq gentle-measurement bounds
       (`pure_state_gentle_measurement_sq`, `cq_gentle_measurement_sq`), QROM O2H chains
       (`sc_o2h_density_sound`, `unruh_o2h_density_sound`), and Fujisaki–Okamoto KEM
       (`fo_kem_cca_density_discharge`). Note: these templates take explicit per-step
       gentle-measurement / reduction hypotheses as structure fields rather than modeling
       a full quantum-oracle execution semantics.

  Strict Tier-A / Tier-B isolation: `ProofOven.Kernel` NEVER imports `ProofOven.DensitySem`.
  Zero Mathlib imports, ZERO `sorry`, ZERO custom `axiom` declarations (standard Lean 4
  axioms only).
-/

import ProofOven.Kernel.HopProof

namespace ProofOven.DensitySem

open ProofOven.Kernel

/-!
## 1. Exact Rational Arithmetic Extensions (`NonNegRat` & `IntRat`)
-/

/-- Exact rational equality on `NonNegRat` (up to unreduced fractions). -/
def ratEq (a b : NonNegRat) : Prop :=
  a.num * b.den = b.num * a.den

theorem ratEq_refl (a : NonNegRat) : ratEq a a := rfl

theorem ratEq_symm {a b : NonNegRat} (h : ratEq a b) : ratEq b a := h.symm

theorem rat_le_of_mul_le_mul_right {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b :=
  Nat.le_of_not_lt fun hlt => Nat.not_lt_of_ge h (Nat.mul_lt_mul_of_pos_right hlt hc)

theorem ratEq_trans {a b c : NonNegRat} (hab : ratEq a b) (hbc : ratEq b c) : ratEq a c := by
  unfold ratEq at *
  have h1 : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by ac_rfl
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = c.num * a.den * b.den := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right b.denPos h1

theorem ratEq_le {a b : NonNegRat} (h : ratEq a b) : a ≤ b :=
  Nat.le_of_eq h

theorem ratEq_ge {a b : NonNegRat} (h : ratEq a b) : b ≤ a :=
  Nat.le_of_eq h.symm

theorem ratEq_of_le_antisymm {a b : NonNegRat} (h1 : a ≤ b) (h2 : b ≤ a) : ratEq a b :=
  Nat.le_antisymm h1 h2

theorem rat_le_total (a b : NonNegRat) : a ≤ b ∨ b ≤ a := by
  change a.num * b.den ≤ b.num * a.den ∨ b.num * a.den ≤ a.num * b.den
  omega

theorem rat_add_comm (a b : NonNegRat) : ratEq (a.add b) (b.add a) := by
  unfold ratEq NonNegRat.add
  dsimp only
  have h1 : a.num * b.den + b.num * a.den = b.num * a.den + a.num * b.den := Nat.add_comm _ _
  have h2 : b.den * a.den = a.den * b.den := Nat.mul_comm _ _
  rw [h1, h2]

theorem rat_add_assoc (a b c : NonNegRat) : ratEq ((a.add b).add c) (a.add (b.add c)) := by
  unfold ratEq NonNegRat.add
  dsimp only
  have hden : a.den * (b.den * c.den) = (a.den * b.den) * c.den := (Nat.mul_assoc _ _ _).symm
  have hnum : (a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den) =
              a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den := by
    simp only [Nat.add_mul]
    have t1 : a.num * b.den * c.den = a.num * (b.den * c.den) := Nat.mul_assoc _ _ _
    have t2 : b.num * a.den * c.den = b.num * c.den * a.den := by ac_rfl
    have t3 : c.num * (a.den * b.den) = c.num * b.den * a.den := by ac_rfl
    omega
  rw [hden, hnum]

theorem rat_zero_add (a : NonNegRat) : ratEq (NonNegRat.zero.add a) a := by
  unfold ratEq NonNegRat.add NonNegRat.zero
  simp

theorem rat_add_zero (a : NonNegRat) : ratEq (a.add NonNegRat.zero) a := by
  unfold ratEq NonNegRat.add NonNegRat.zero
  simp

theorem rat_mul_comm (a b : NonNegRat) : ratEq (a.mul b) (b.mul a) := by
  unfold ratEq NonNegRat.mul
  dsimp only
  ac_rfl

theorem rat_mul_assoc (a b c : NonNegRat) : ratEq ((a.mul b).mul c) (a.mul (b.mul c)) := by
  unfold ratEq NonNegRat.mul
  dsimp only
  ac_rfl

theorem rat_one_mul (a : NonNegRat) : ratEq (NonNegRat.one.mul a) a := by
  unfold ratEq NonNegRat.mul NonNegRat.one
  simp

theorem rat_mul_one (a : NonNegRat) : ratEq (a.mul NonNegRat.one) a := by
  unfold ratEq NonNegRat.mul NonNegRat.one
  simp

theorem rat_zero_mul (a : NonNegRat) : ratEq (NonNegRat.zero.mul a) NonNegRat.zero := by
  unfold ratEq NonNegRat.mul NonNegRat.zero
  simp

theorem rat_mul_zero (a : NonNegRat) : ratEq (a.mul NonNegRat.zero) NonNegRat.zero := by
  unfold ratEq NonNegRat.mul NonNegRat.zero
  simp

theorem rat_mul_add (a b c : NonNegRat) :
    ratEq (a.mul (b.add c)) ((a.mul b).add (a.mul c)) := by
  unfold ratEq NonNegRat.mul NonNegRat.add
  dsimp only
  simp only [Nat.mul_add, Nat.add_mul]
  have t1 : a.num * (b.num * c.den) * (a.den * b.den * (a.den * c.den)) =
            a.num * b.num * (a.den * c.den) * (a.den * (b.den * c.den)) := by ac_rfl
  have t2 : a.num * (c.num * b.den) * (a.den * b.den * (a.den * c.den)) =
            a.num * c.num * (a.den * b.den) * (a.den * (b.den * c.den)) := by ac_rfl
  rw [t1, t2]

theorem rat_add_mul (a b c : NonNegRat) :
    ratEq ((a.add b).mul c) ((a.mul c).add (b.mul c)) := by
  have h1 := rat_mul_comm (a.add b) c
  have h2 := rat_mul_add c a b
  have h3 : ratEq ((c.mul a).add (c.mul b)) ((a.mul c).add (b.mul c)) := by
    apply ratEq_of_le_antisymm
    · exact NonNegRat.add_le_add (ratEq_le (rat_mul_comm c a)) (ratEq_le (rat_mul_comm c b))
    · exact NonNegRat.add_le_add (ratEq_ge (rat_mul_comm c a)) (ratEq_ge (rat_mul_comm c b))
  exact ratEq_trans h1 (ratEq_trans h2 h3)

theorem rat_mul_le_mul {a₁ a₂ b₁ b₂ : NonNegRat} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    a₁.mul a₂ ≤ b₁.mul b₂ := by
  change a₁.num * b₁.den ≤ b₁.num * a₁.den at h₁
  change a₂.num * b₂.den ≤ b₂.num * a₂.den at h₂
  change (a₁.num * a₂.num) * (b₁.den * b₂.den) ≤ (b₁.num * b₂.num) * (a₁.den * a₂.den)
  calc (a₁.num * a₂.num) * (b₁.den * b₂.den)
      = (a₁.num * b₁.den) * (a₂.num * b₂.den) := by ac_rfl
    _ ≤ (b₁.num * a₁.den) * (b₂.num * a₂.den) := Nat.mul_le_mul h₁ h₂
    _ = (b₁.num * b₂.num) * (a₁.den * a₂.den) := by ac_rfl

theorem rat_add_congr {a₁ a₂ b₁ b₂ : NonNegRat} (h₁ : ratEq a₁ b₁) (h₂ : ratEq a₂ b₂) :
    ratEq (a₁.add a₂) (b₁.add b₂) :=
  ratEq_of_le_antisymm
    (NonNegRat.add_le_add (ratEq_le h₁) (ratEq_le h₂))
    (NonNegRat.add_le_add (ratEq_ge h₁) (ratEq_ge h₂))

theorem rat_mul_congr {a₁ a₂ b₁ b₂ : NonNegRat} (h₁ : ratEq a₁ b₁) (h₂ : ratEq a₂ b₂) :
    ratEq (a₁.mul a₂) (b₁.mul b₂) :=
  ratEq_of_le_antisymm
    (rat_mul_le_mul (ratEq_le h₁) (ratEq_le h₂))
    (rat_mul_le_mul (ratEq_ge h₁) (ratEq_ge h₂))

theorem rat_ofNat_le {m n : Nat} (h : m ≤ n) :
    NonNegRat.ofNat m ≤ NonNegRat.ofNat n := by
  change m * 1 ≤ n * 1
  simpa using h

theorem rat_ofNat_mul (m n : Nat) :
    ratEq ((NonNegRat.ofNat m).mul (NonNegRat.ofNat n)) (NonNegRat.ofNat (m * n)) := by
  unfold ratEq NonNegRat.mul NonNegRat.ofNat
  simp

theorem rat_ofNat_add (m n : Nat) :
    ratEq ((NonNegRat.ofNat m).add (NonNegRat.ofNat n)) (NonNegRat.ofNat (m + n)) := by
  unfold ratEq NonNegRat.add NonNegRat.ofNat
  simp

theorem rat_le_add_right (a b : NonNegRat) : a ≤ a.add b := by
  change a.num * (a.den * b.den) ≤ (a.num * b.den + b.num * a.den) * a.den
  have h : a.num * (a.den * b.den) = (a.num * b.den) * a.den := by ac_rfl
  rw [h, Nat.add_mul]
  exact Nat.le_add_right _ _

theorem rat_le_add_left (a b : NonNegRat) : b ≤ a.add b :=
  NonNegRat.le_trans (rat_le_add_right b a) (ratEq_le (rat_add_comm b a))

theorem rat_add_cancel_right {a b c : NonNegRat} (h : ratEq (a.add c) (b.add c)) :
    ratEq a b := by
  unfold ratEq NonNegRat.add at h
  dsimp only at h
  unfold ratEq
  have h1 : (a.num * c.den + c.num * a.den) * (b.den * c.den) =
            (a.num * b.den) * (c.den * c.den) + c.num * c.den * (a.den * b.den) := by
    rw [Nat.add_mul]
    have t1 : a.num * c.den * (b.den * c.den) = a.num * b.den * (c.den * c.den) := by ac_rfl
    have t2 : c.num * a.den * (b.den * c.den) = c.num * c.den * (a.den * b.den) := by ac_rfl
    rw [t1, t2]
  have h2 : (b.num * c.den + c.num * b.den) * (a.den * c.den) =
            (b.num * a.den) * (c.den * c.den) + c.num * c.den * (a.den * b.den) := by
    rw [Nat.add_mul]
    have t1 : b.num * c.den * (a.den * c.den) = b.num * a.den * (c.den * c.den) := by ac_rfl
    have t2 : c.num * b.den * (a.den * c.den) = c.num * c.den * (a.den * b.den) := by ac_rfl
    rw [t1, t2]
  rw [h1, h2] at h
  have h3 := Nat.add_right_cancel h
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos c.denPos c.denPos) h3

theorem rat_le_of_sq_le {p q : NonNegRat} (h : p.mul p ≤ q.mul q) : p ≤ q := by
  change (p.num * p.num) * (q.den * q.den) ≤ (q.num * q.num) * (p.den * p.den) at h
  change p.num * q.den ≤ q.num * p.den
  have hsq : (p.num * q.den) * (p.num * q.den) ≤ (q.num * p.den) * (q.num * p.den) := by
    have hL : (p.num * q.den) * (p.num * q.den) = (p.num * p.num) * (q.den * q.den) := by ac_rfl
    have hR : (q.num * p.den) * (q.num * p.den) = (q.num * q.num) * (p.den * p.den) := by ac_rfl
    rw [hL, hR]
    exact h
  exact Nat.le_of_not_lt fun hlt => by
    have hmul : (q.num * p.den) * (q.num * p.den) < (p.num * q.den) * (p.num * q.den) := by
      have h1 : (q.num * p.den) * (q.num * p.den) ≤ (q.num * p.den) * (p.num * q.den) :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt hlt)
      have hpos : 0 < p.num * q.den := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
      have h2 : (q.num * p.den) * (p.num * q.den) < (p.num * q.den) * (p.num * q.den) :=
        Nat.mul_lt_mul_of_pos_right hlt hpos
      exact Nat.lt_of_le_of_lt h1 h2
    exact Nat.not_lt_of_ge hsq hmul

theorem nat_four_mul_le_sq_add (m n : Nat) : 4 * m * n ≤ (m + n) * (m + n) := by
  by_cases h : m ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have heq : (m + (m + k)) * (m + (m + k)) = 4 * m * (m + k) + k * k := by
      have h4 : 4 * m = m + m + m + m := by omega
      rw [h4]
      simp only [Nat.add_mul, Nat.mul_add]
      have hkm : k * m = m * k := Nat.mul_comm k m
      rw [hkm]
      omega
    rw [heq]
    exact Nat.le_add_right _ _
  · have hle : n ≤ m := Nat.le_of_not_le h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    have heq : ((n + k) + n) * ((n + k) + n) = 4 * (n + k) * n + k * k := by
      have h4 : 4 * (n + k) = n + n + n + n + k + k + k + k := by omega
      rw [h4]
      simp only [Nat.add_mul, Nat.mul_add]
      have hkn : k * n = n * k := Nat.mul_comm k n
      rw [hkn]
      omega
    rw [heq]
    exact Nat.le_add_right _ _

theorem rat_four_mul_le_sq_add (u v : NonNegRat) :
    (NonNegRat.ofNat 4).mul (u.mul v) ≤ (u.add v).mul (u.add v) := by
  change (4 * (u.num * v.num)) * ((u.den * v.den) * (u.den * v.den)) ≤
         ((u.num * v.den + v.num * u.den) * (u.num * v.den + v.num * u.den)) *
           (1 * (u.den * v.den))
  have hL : (4 * (u.num * v.num)) * ((u.den * v.den) * (u.den * v.den)) =
            (4 * (u.num * v.den) * (v.num * u.den)) * (u.den * v.den) := by ac_rfl
  have hR : ((u.num * v.den + v.num * u.den) * (u.num * v.den + v.num * u.den)) *
              (1 * (u.den * v.den)) =
            ((u.num * v.den + v.num * u.den) * (u.num * v.den + v.num * u.den)) *
              (u.den * v.den) := by simp
  rw [hL, hR]
  exact Nat.mul_le_mul_right _ (nat_four_mul_le_sq_add (u.num * v.den) (v.num * u.den))

/-- Exact halving `x / 2` on `NonNegRat`, preserving canonical `NonNegRat.zero`. -/
def half (x : NonNegRat) : NonNegRat :=
  if x.num = 0 then NonNegRat.zero
  else ⟨x.num, 2 * x.den, Nat.mul_pos (by decide : 0 < 2) x.denPos⟩

theorem half_zero : half NonNegRat.zero = NonNegRat.zero := rfl

theorem two_mul_half (x : NonNegRat) : ratEq ((NonNegRat.ofNat 2).mul (half x)) x := by
  unfold half
  split
  · next h =>
      unfold ratEq NonNegRat.mul NonNegRat.ofNat NonNegRat.zero
      simp [h]
  · unfold ratEq NonNegRat.mul NonNegRat.ofNat
    dsimp only
    ac_rfl

theorem half_le_half {a b : NonNegRat} (h : a ≤ b) : half a ≤ half b := by
  have h1 : (NonNegRat.ofNat 2).mul (half a) ≤ (NonNegRat.ofNat 2).mul (half b) :=
    NonNegRat.le_trans (ratEq_le (two_mul_half a))
      (NonNegRat.le_trans h (ratEq_ge (two_mul_half b)))
  change (2 * (half a).num) * (1 * (half b).den) ≤ (2 * (half b).num) * (1 * (half a).den) at h1
  change (half a).num * (half b).den ≤ (half b).num * (half a).den
  have h2 : ((half a).num * (half b).den) * 2 ≤ ((half b).num * (half a).den) * 2 := by
    have hL : ((half a).num * (half b).den) * 2 = (2 * (half a).num) * (1 * (half b).den) := by
      simp only [Nat.one_mul]; ac_rfl
    have hR : ((half b).num * (half a).den) * 2 = (2 * (half b).num) * (1 * (half a).den) := by
      simp only [Nat.one_mul]; ac_rfl
    rw [hL, hR]
    exact h1
  exact rat_le_of_mul_le_mul_right h2 (by decide : 0 < 2)

theorem half_add (a b : NonNegRat) : ratEq (half (a.add b)) ((half a).add (half b)) := by
  have h2 : ratEq ((NonNegRat.ofNat 2).mul (half (a.add b)))
                  ((NonNegRat.ofNat 2).mul ((half a).add (half b))) := by
    have hL := two_mul_half (a.add b)
    have hR := ratEq_trans (rat_mul_add (NonNegRat.ofNat 2) (half a) (half b))
      (rat_add_congr (two_mul_half a) (two_mul_half b))
    exact ratEq_trans hL (ratEq_symm hR)
  unfold ratEq NonNegRat.mul NonNegRat.ofNat at h2
  dsimp only at h2
  unfold ratEq
  have h3 : (half (a.add b)).num * ((half a).add (half b)).den * 2 =
            ((half a).add (half b)).num * (half (a.add b)).den * 2 := by
    have t1 : (half (a.add b)).num * ((half a).add (half b)).den * 2 =
              2 * (half (a.add b)).num * (1 * ((half a).add (half b)).den) := by
      simp only [Nat.one_mul]; ac_rfl
    have t2 : ((half a).add (half b)).num * (half (a.add b)).den * 2 =
              2 * ((half a).add (half b)).num * (1 * (half (a.add b)).den) := by
      simp only [Nat.one_mul]; ac_rfl
    rw [t1, t2]
    exact h2
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) h3

theorem four_mul_half_sq (x : NonNegRat) :
    ratEq ((NonNegRat.ofNat 4).mul ((half x).mul (half x))) (x.mul x) := by
  have h2 := rat_mul_congr (two_mul_half x) (two_mul_half x)
  have h4 : ratEq ((NonNegRat.ofNat 4).mul ((half x).mul (half x)))
                  (((NonNegRat.ofNat 2).mul (half x)).mul ((NonNegRat.ofNat 2).mul (half x))) := by
    unfold ratEq NonNegRat.mul NonNegRat.ofNat
    dsimp only
    have h22 : 2 * 2 = 4 := rfl
    calc 4 * ((half x).num * (half x).num) * (1 * (half x).den * (1 * (half x).den))
        = (2 * 2) * ((half x).num * (half x).num) * ((half x).den * (half x).den) := by
            simp only [Nat.one_mul, h22]
      _ = 2 * (half x).num * (2 * (half x).num) * (1 * ((half x).den * (half x).den)) := by
            simp only [Nat.one_mul]; ac_rfl
  exact ratEq_trans h4 h2

/-- Exact non-negative rational absolute difference `|a - b|` returning canonical
    `NonNegRat.zero` when `ratEq a b`, and propositionally symmetric (`absDiff a b = absDiff b a`). -/
def absDiff (a b : NonNegRat) : NonNegRat :=
  let lhs := a.num * b.den
  let rhs := b.num * a.den
  if lhs = rhs then NonNegRat.zero
  else if lhs < rhs then ⟨rhs - lhs, a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩
  else ⟨lhs - rhs, a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩

theorem absDiff_self (a : NonNegRat) : absDiff a a = NonNegRat.zero := by
  unfold absDiff
  simp

theorem absDiff_symm (a b : NonNegRat) : absDiff a b = absDiff b a := by
  unfold absDiff
  dsimp only
  by_cases heq : a.num * b.den = b.num * a.den
  · simp [heq]
  · have hne : b.num * a.den ≠ a.num * b.den := Ne.symm heq
    by_cases hlt : a.num * b.den < b.num * a.den
    · have hnot : ¬ (b.num * a.den < a.num * b.den) := Nat.not_lt_of_ge (Nat.le_of_lt hlt)
      simp only [heq, hne, hlt, hnot, ↓reduceIte]
      congr 1
      exact Nat.mul_comm a.den b.den
    · have hgt : b.num * a.den < a.num * b.den := by omega
      simp only [heq, hne, hlt, hgt, ↓reduceIte]
      congr 1
      exact Nat.mul_comm a.den b.den

theorem absDiff_eq_zero_of_ratEq {a b : NonNegRat} (h : ratEq a b) :
    absDiff a b = NonNegRat.zero := by
  unfold absDiff
  unfold ratEq at h
  simp [h]

private theorem nat_sub_mul_distrib (a b c : Nat) : (a - b) * c = a * c - b * c := by
  by_cases h : b ≤ a
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, Nat.add_mul, Nat.add_sub_cancel_left]
  · have h1 : a - b = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_le h)
    have h2 : a * c - b * c = 0 :=
      Nat.sub_eq_zero_of_le (Nat.mul_le_mul_right c (Nat.le_of_not_le h))
    rw [h1, h2, Nat.zero_mul]

theorem absDiff_le_of_le {a b c : NonNegRat}
    (h1 : a ≤ b.add c) (h2 : b ≤ a.add c) : absDiff a b ≤ c := by
  unfold absDiff
  dsimp only
  split
  · exact NonNegRat.zero_le c
  · split
    · next hne hlt =>
        change (b.num * a.den - a.num * b.den) * c.den ≤ c.num * (a.den * b.den)
        change b.num * (a.den * c.den) ≤ (a.num * c.den + c.num * a.den) * b.den at h2
        rw [nat_sub_mul_distrib]
        have t1 : b.num * a.den * c.den = b.num * (a.den * c.den) := Nat.mul_assoc _ _ _
        have t2 : a.num * b.den * c.den = a.num * c.den * b.den := by ac_rfl
        have t3 : c.num * (a.den * b.den) = c.num * a.den * b.den := by ac_rfl
        rw [Nat.add_mul] at h2
        omega
    · next hne hnot =>
        change (a.num * b.den - b.num * a.den) * c.den ≤ c.num * (a.den * b.den)
        change a.num * (b.den * c.den) ≤ (b.num * c.den + c.num * b.den) * a.den at h1
        rw [nat_sub_mul_distrib]
        have t1 : a.num * b.den * c.den = a.num * (b.den * c.den) := Nat.mul_assoc _ _ _
        have t2 : b.num * a.den * c.den = b.num * c.den * a.den := by ac_rfl
        have t3 : c.num * (a.den * b.den) = c.num * b.den * a.den := by ac_rfl
        rw [Nat.add_mul] at h1
        omega

theorem le_add_absDiff (a b : NonNegRat) : a ≤ b.add (absDiff a b) := by
  unfold absDiff
  dsimp only
  split
  · next heq =>
      exact NonNegRat.le_trans (ratEq_le heq) (rat_le_add_right b NonNegRat.zero)
  · split
    · next hne hlt =>
        exact NonNegRat.le_trans (Nat.le_of_lt hlt) (rat_le_add_right b _)
    · next hne hnot =>
        change a.num * (b.den * (a.den * b.den)) ≤
               (b.num * (a.den * b.den) + (a.num * b.den - b.num * a.den) * b.den) * a.den
        have hle : b.num * a.den ≤ a.num * b.den := by omega
        have h1 : b.num * (a.den * b.den) = (b.num * a.den) * b.den := by ac_rfl
        rw [h1, ← Nat.add_mul, Nat.add_sub_of_le hle]
        have h2 : a.num * (b.den * (a.den * b.den)) = a.num * b.den * b.den * a.den := by ac_rfl
        rw [h2]
        exact Nat.le_refl _

theorem absDiff_triangle (a b c : NonNegRat) :
    absDiff a c ≤ (absDiff a b).add (absDiff b c) := by
  apply absDiff_le_of_le
  · have h1 : a ≤ b.add (absDiff a b) := le_add_absDiff a b
    have h2 : b ≤ c.add (absDiff b c) := le_add_absDiff b c
    have h3 : b.add (absDiff a b) ≤ (c.add (absDiff b c)).add (absDiff a b) :=
      NonNegRat.add_le_add h2 (NonNegRat.le_refl _)
    have h4 : (c.add (absDiff b c)).add (absDiff a b) ≤
              c.add ((absDiff a b).add (absDiff b c)) := by
      have ha := ratEq_le (rat_add_assoc c (absDiff b c) (absDiff a b))
      have hc := NonNegRat.add_le_add (NonNegRat.le_refl c) (ratEq_le (rat_add_comm (absDiff b c) (absDiff a b)))
      exact NonNegRat.le_trans ha hc
    exact NonNegRat.le_trans h1 (NonNegRat.le_trans h3 h4)
  · have h1 : c ≤ b.add (absDiff c b) := le_add_absDiff c b
    have h2 : b ≤ a.add (absDiff b a) := le_add_absDiff b a
    rw [absDiff_symm c b] at h1
    rw [absDiff_symm b a] at h2
    have h3 : b.add (absDiff b c) ≤ (a.add (absDiff a b)).add (absDiff b c) :=
      NonNegRat.add_le_add h2 (NonNegRat.le_refl _)
    have h4 : (a.add (absDiff a b)).add (absDiff b c) ≤
              a.add ((absDiff a b).add (absDiff b c)) :=
      ratEq_le (rat_add_assoc a (absDiff a b) (absDiff b c))
    exact NonNegRat.le_trans h1 (NonNegRat.le_trans h3 h4)

theorem absDiff_add_le (a₁ a₂ b₁ b₂ : NonNegRat) :
    absDiff (a₁.add a₂) (b₁.add b₂) ≤ (absDiff a₁ b₁).add (absDiff a₂ b₂) := by
  apply absDiff_le_of_le
  · have h1 := NonNegRat.add_le_add (le_add_absDiff a₁ b₁) (le_add_absDiff a₂ b₂)
    have hrearr : ratEq ((b₁.add (absDiff a₁ b₁)).add (b₂.add (absDiff a₂ b₂)))
                        ((b₁.add b₂).add ((absDiff a₁ b₁).add (absDiff a₂ b₂))) := by
      have s1 := rat_add_assoc b₁ (absDiff a₁ b₁) (b₂.add (absDiff a₂ b₂))
      have s2 := rat_add_congr (ratEq_refl b₁) (ratEq_symm (rat_add_assoc (absDiff a₁ b₁) b₂ (absDiff a₂ b₂)))
      have s3 := rat_add_congr (ratEq_refl b₁) (rat_add_congr (rat_add_comm (absDiff a₁ b₁) b₂) (ratEq_refl (absDiff a₂ b₂)))
      have s4 := rat_add_congr (ratEq_refl b₁) (rat_add_assoc b₂ (absDiff a₁ b₁) (absDiff a₂ b₂))
      have s5 := ratEq_symm (rat_add_assoc b₁ b₂ ((absDiff a₁ b₁).add (absDiff a₂ b₂)))
      exact ratEq_trans s1 (ratEq_trans s2 (ratEq_trans s3 (ratEq_trans s4 s5)))
    exact NonNegRat.le_trans h1 (ratEq_le hrearr)
  · have h1 := NonNegRat.add_le_add (le_add_absDiff b₁ a₁) (le_add_absDiff b₂ a₂)
    rw [absDiff_symm b₁ a₁, absDiff_symm b₂ a₂] at h1
    have hrearr : ratEq ((a₁.add (absDiff a₁ b₁)).add (a₂.add (absDiff a₂ b₂)))
                        ((a₁.add a₂).add ((absDiff a₁ b₁).add (absDiff a₂ b₂))) := by
      have s1 := rat_add_assoc a₁ (absDiff a₁ b₁) (a₂.add (absDiff a₂ b₂))
      have s2 := rat_add_congr (ratEq_refl a₁) (ratEq_symm (rat_add_assoc (absDiff a₁ b₁) a₂ (absDiff a₂ b₂)))
      have s3 := rat_add_congr (ratEq_refl a₁) (rat_add_congr (rat_add_comm (absDiff a₁ b₁) a₂) (ratEq_refl (absDiff a₂ b₂)))
      have s4 := rat_add_congr (ratEq_refl a₁) (rat_add_assoc a₂ (absDiff a₁ b₁) (absDiff a₂ b₂))
      have s5 := ratEq_symm (rat_add_assoc a₁ a₂ ((absDiff a₁ b₁).add (absDiff a₂ b₂)))
      exact ratEq_trans s1 (ratEq_trans s2 (ratEq_trans s3 (ratEq_trans s4 s5)))
    exact NonNegRat.le_trans h1 (ratEq_le hrearr)

theorem absDiff_mul_left_le (c a b : NonNegRat) :
    absDiff (c.mul a) (c.mul b) ≤ c.mul (absDiff a b) := by
  apply absDiff_le_of_le
  · have h1 := rat_mul_le_mul (NonNegRat.le_refl c) (le_add_absDiff a b)
    exact NonNegRat.le_trans h1 (ratEq_le (rat_mul_add c b (absDiff a b)))
  · have h1 := rat_mul_le_mul (NonNegRat.le_refl c) (le_add_absDiff b a)
    rw [absDiff_symm b a] at h1
    exact NonNegRat.le_trans h1 (ratEq_le (rat_mul_add c a (absDiff a b)))

theorem absDiff_le_add (a b : NonNegRat) : absDiff a b ≤ a.add b := by
  apply absDiff_le_of_le
  · exact NonNegRat.le_trans (rat_le_add_right a b) (rat_le_add_left b (a.add b))
  · exact NonNegRat.le_trans (rat_le_add_left a b) (rat_le_add_left a (a.add b))

theorem absDiff_congr {a₁ a₂ b₁ b₂ : NonNegRat} (h₁ : ratEq a₁ b₁) (h₂ : ratEq a₂ b₂) :
    ratEq (absDiff a₁ a₂) (absDiff b₁ b₂) := by
  have h1 : absDiff a₁ a₂ ≤ absDiff b₁ b₂ := by
    have t1 := absDiff_triangle a₁ b₁ a₂
    have t2 := absDiff_triangle b₁ b₂ a₂
    rw [absDiff_eq_zero_of_ratEq h₁] at t1
    rw [absDiff_eq_zero_of_ratEq (ratEq_symm h₂)] at t2
    have s1 := NonNegRat.le_trans t1 (ratEq_le (rat_zero_add (absDiff b₁ a₂)))
    have s2 := NonNegRat.le_trans t2 (ratEq_le (rat_add_zero (absDiff b₁ b₂)))
    exact NonNegRat.le_trans s1 s2
  have h2 : absDiff b₁ b₂ ≤ absDiff a₁ a₂ := by
    have t1 := absDiff_triangle b₁ a₁ b₂
    have t2 := absDiff_triangle a₁ a₂ b₂
    rw [absDiff_eq_zero_of_ratEq (ratEq_symm h₁)] at t1
    rw [absDiff_eq_zero_of_ratEq h₂] at t2
    have s1 := NonNegRat.le_trans t1 (ratEq_le (rat_zero_add (absDiff a₁ b₂)))
    have s2 := NonNegRat.le_trans t2 (ratEq_le (rat_add_zero (absDiff a₁ a₂)))
    exact NonNegRat.le_trans s1 s2
  exact ratEq_of_le_antisymm h1 h2

/-- Exact rational minimum `min(a, b)` on `NonNegRat`. -/
def minRat (a b : NonNegRat) : NonNegRat :=
  if a.leBool b then a else b

theorem minRat_le_left (a b : NonNegRat) : minRat a b ≤ a := by
  unfold minRat
  cases h : a.leBool b with
  | true => simp; exact NonNegRat.le_refl a
  | false =>
      simp
      unfold NonNegRat.leBool at h
      have hgt : ¬ (a.num * b.den ≤ b.num * a.den) := by
        intro hle; simp [hle] at h
      change b.num * a.den ≤ a.num * b.den
      omega

theorem minRat_le_right (a b : NonNegRat) : minRat a b ≤ b := by
  unfold minRat
  cases h : a.leBool b with
  | true => simp; exact NonNegRat.leBool_sound h
  | false => simp; exact NonNegRat.le_refl b

theorem minRat_mono {a b c : NonNegRat} (h : a ≤ b) : minRat c a ≤ minRat c b := by
  unfold minRat
  cases h1 : c.leBool a with
  | true =>
      have hca : c ≤ a := NonNegRat.leBool_sound h1
      have hcb : c ≤ b := NonNegRat.le_trans hca h
      have h2 : c.leBool b = true := by
        unfold NonNegRat.leBool; exact decide_eq_true hcb
      simp [h2]; exact NonNegRat.le_refl c
  | false =>
      cases h2 : c.leBool b with
      | true =>
          simp
          unfold NonNegRat.leBool at h1
          have hgt : ¬ (c.num * a.den ≤ a.num * c.den) := by
            intro hle; simp [hle] at h1
          change a.num * c.den ≤ c.num * a.den
          omega
      | false =>
          simp; exact h

theorem minRat_eq_left {a b : NonNegRat} (h : a ≤ b) : minRat a b = a := by
  unfold minRat
  have hb : a.leBool b = true := by
    unfold NonNegRat.leBool; exact decide_eq_true h
  simp [hb]

theorem minRat_one_zero : minRat NonNegRat.one NonNegRat.zero = NonNegRat.zero := rfl

theorem minRat_one_add_le {a b c : NonNegRat} (h : a ≤ b.add c) :
    minRat NonNegRat.one a ≤ (minRat NonNegRat.one b).add (minRat NonNegRat.one c) := by
  by_cases hb : NonNegRat.one.leBool b = true
  · have hmb : minRat NonNegRat.one b = NonNegRat.one := by simp [minRat, hb]
    rw [hmb]
    exact NonNegRat.le_trans (minRat_le_left NonNegRat.one a) (rat_le_add_right _ _)
  · by_cases hc : NonNegRat.one.leBool c = true
    · have hmc : minRat NonNegRat.one c = NonNegRat.one := by simp [minRat, hc]
      rw [hmc]
      exact NonNegRat.le_trans (minRat_le_left NonNegRat.one a) (rat_le_add_left _ _)
    · have hmb : minRat NonNegRat.one b = b := by simp [minRat, hb]
      have hmc : minRat NonNegRat.one c = c := by simp [minRat, hc]
      rw [hmb, hmc]
      exact NonNegRat.le_trans (minRat_le_right NonNegRat.one a) h

/-!
### Signed Exact Rationals (`IntRat`)
-/

/-- Exact signed rational number `num / den` with `den > 0`. -/
structure IntRat where
  num    : Int
  den    : Nat
  denPos : 0 < den
  deriving DecidableEq, Repr

namespace IntRat

def zero : IntRat := ⟨0, 1, Nat.zero_lt_one⟩
def one  : IntRat := ⟨1, 1, Nat.zero_lt_one⟩
def ofInt (z : Int) : IntRat := ⟨z, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : IntRat := ⟨Int.ofNat n, 1, Nat.zero_lt_one⟩
def ofNonNeg (r : NonNegRat) : IntRat := ⟨Int.ofNat r.num, r.den, r.denPos⟩

def neg (a : IntRat) : IntRat := ⟨-a.num, a.den, a.denPos⟩

def add (a b : IntRat) : IntRat where
  num    := a.num * Int.ofNat b.den + b.num * Int.ofNat a.den
  den    := a.den * b.den
  denPos := Nat.mul_pos a.denPos b.denPos

def sub (a b : IntRat) : IntRat := a.add b.neg

def mul (a b : IntRat) : IntRat where
  num    := a.num * b.num
  den    := a.den * b.den
  denPos := Nat.mul_pos a.denPos b.denPos

/-- Exact non-negative magnitude `|a|` as a `NonNegRat`. -/
def abs (a : IntRat) : NonNegRat := ⟨a.num.natAbs, a.den, a.denPos⟩

/-- Exact square `a² = |a|²` as a `NonNegRat`. -/
def sq (a : IntRat) : NonNegRat := a.abs.mul a.abs

/-- Exact signed rational equivalence `a = b` iff `a.num * b.den = b.num * a.den`. -/
def equiv (a b : IntRat) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

/-- Exact signed rational order `a ≤ b` iff `a.num * b.den ≤ b.num * a.den`. -/
def le (a b : IntRat) : Prop :=
  a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

theorem equiv_refl (a : IntRat) : equiv a a := rfl
theorem equiv_symm {a b : IntRat} (h : equiv a b) : equiv b a := h.symm

theorem abs_ofNonNeg (r : NonNegRat) : (ofNonNeg r).abs = r := by
  cases r
  rfl

private theorem int_ofNat_natAbs_sq (z : Int) :
    Int.ofNat (z.natAbs * z.natAbs) = z * z := by
  cases z with
  | ofNat n => rfl
  | negSucc n =>
      change Int.ofNat ((n + 1) * (n + 1)) = Int.negSucc n * Int.negSucc n
      rw [Int.negSucc_mul_negSucc]
      rfl

private theorem int_natAbs_ofNat_eq (n : Nat) : (Int.ofNat n).natAbs = n := rfl

private theorem int_ofNat_mul_eq (a b : Nat) :
    Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

private theorem int_ofNat_add_eq (a b : Nat) :
    Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl

private theorem int_sq_sub_le_two_sq_add (x y : Int) :
    (x - y).natAbs * (x - y).natAbs ≤ 2 * (x.natAbs * x.natAbs + y.natAbs * y.natAbs) := by
  have hnonneg : (0 : Int) ≤ (x + y) * (x + y) := by
    cases Int.le_total 0 (x + y) with
    | inl h => exact Int.mul_nonneg h h
    | inr h =>
        have h' : 0 ≤ -(x + y) := Int.neg_nonneg_of_nonpos h
        have heq : (x + y) * (x + y) = (-(x + y)) * (-(x + y)) := by
          rw [Int.neg_mul_neg]
        rw [heq]
        exact Int.mul_nonneg h' h'
  have hid : 2 * (x * x + y * y) - (x - y) * (x - y) = (x + y) * (x + y) := by
    have e1 : (x - y) * (x - y) = x * x - x * y - y * x + y * y := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have e2 : (x + y) * (x + y) = x * x + x * y + y * x + y * y := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have hxy : y * x = x * y := Int.mul_comm y x
    omega
  have hle : (x - y) * (x - y) ≤ 2 * (x * x + y * y) := by omega
  have hcast : Int.ofNat ((x - y).natAbs * (x - y).natAbs) ≤
               Int.ofNat (2 * (x.natAbs * x.natAbs + y.natAbs * y.natAbs)) := by
    rw [int_ofNat_natAbs_sq (x - y)]
    rw [int_ofNat_mul_eq, int_ofNat_add_eq, int_ofNat_natAbs_sq x, int_ofNat_natAbs_sq y]
    exact hle
  exact Int.ofNat_le.mp hcast

private theorem int_sq_add_le_two_sq_add (x y : Int) :
    (x + y).natAbs * (x + y).natAbs ≤ 2 * (x.natAbs * x.natAbs + y.natAbs * y.natAbs) := by
  have h := int_sq_sub_le_two_sq_add x (-y)
  have h1 : x - -y = x + y := by omega
  have h2 : (-y).natAbs = y.natAbs := Int.natAbs_neg y
  rw [h1, h2] at h
  exact h

/-- Exact squared difference bound for signed rationals: `(a - b)² ≤ 2 * (a² + b²)`. -/
theorem sq_sub_le_two_sq_add (a b : IntRat) :
    (a.sub b).sq ≤ (NonNegRat.ofNat 2).mul (a.sq.add b.sq) := by
  unfold sq abs sub add neg NonNegRat.mul NonNegRat.add NonNegRat.ofNat
  dsimp only
  change ((a.num * Int.ofNat b.den + -b.num * Int.ofNat a.den).natAbs *
          (a.num * Int.ofNat b.den + -b.num * Int.ofNat a.den).natAbs) *
           (1 * ((a.den * a.den) * (b.den * b.den))) ≤
         (2 * ((a.num.natAbs * a.num.natAbs) * (b.den * b.den) +
               (b.num.natAbs * b.num.natAbs) * (a.den * a.den))) *
           ((a.den * b.den) * (a.den * b.den))
  have hden : 1 * ((a.den * a.den) * (b.den * b.den)) = (a.den * b.den) * (a.den * b.den) := by
    simp only [Nat.one_mul]; ac_rfl
  rw [hden]
  apply Nat.mul_le_mul_right
  have hsub : a.num * Int.ofNat b.den + -b.num * Int.ofNat a.den =
              a.num * Int.ofNat b.den - b.num * Int.ofNat a.den := by
    rw [Int.neg_mul]; omega
  rw [hsub]
  have hcore := int_sq_sub_le_two_sq_add (a.num * Int.ofNat b.den) (b.num * Int.ofNat a.den)
  have hn1 : (a.num * Int.ofNat b.den).natAbs = a.num.natAbs * b.den := by
    rw [Int.natAbs_mul, int_natAbs_ofNat_eq]
  have hn2 : (b.num * Int.ofNat a.den).natAbs = b.num.natAbs * a.den := by
    rw [Int.natAbs_mul, int_natAbs_ofNat_eq]
  rw [hn1, hn2] at hcore
  have hr1 : a.num.natAbs * b.den * (a.num.natAbs * b.den) =
             a.num.natAbs * a.num.natAbs * (b.den * b.den) := by ac_rfl
  have hr2 : b.num.natAbs * a.den * (b.num.natAbs * a.den) =
             b.num.natAbs * b.num.natAbs * (a.den * a.den) := by ac_rfl
  rw [hr1, hr2] at hcore
  exact hcore

/-- Exact squared sum bound for signed rationals: `(a + b)² ≤ 2 * (a² + b²)`. -/
theorem sq_add_le_two_sq_add (a b : IntRat) :
    (a.add b).sq ≤ (NonNegRat.ofNat 2).mul (a.sq.add b.sq) := by
  unfold sq abs add NonNegRat.mul NonNegRat.add NonNegRat.ofNat
  dsimp only
  change ((a.num * Int.ofNat b.den + b.num * Int.ofNat a.den).natAbs *
          (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den).natAbs) *
           (1 * ((a.den * a.den) * (b.den * b.den))) ≤
         (2 * ((a.num.natAbs * a.num.natAbs) * (b.den * b.den) +
               (b.num.natAbs * b.num.natAbs) * (a.den * a.den))) *
           ((a.den * b.den) * (a.den * b.den))
  have hden : 1 * ((a.den * a.den) * (b.den * b.den)) = (a.den * b.den) * (a.den * b.den) := by
    simp only [Nat.one_mul]; ac_rfl
  rw [hden]
  apply Nat.mul_le_mul_right
  have hcore := int_sq_add_le_two_sq_add (a.num * Int.ofNat b.den) (b.num * Int.ofNat a.den)
  have hn1 : (a.num * Int.ofNat b.den).natAbs = a.num.natAbs * b.den := by
    rw [Int.natAbs_mul, int_natAbs_ofNat_eq]
  have hn2 : (b.num * Int.ofNat a.den).natAbs = b.num.natAbs * a.den := by
    rw [Int.natAbs_mul, int_natAbs_ofNat_eq]
  rw [hn1, hn2] at hcore
  have hr1 : a.num.natAbs * b.den * (a.num.natAbs * b.den) =
             a.num.natAbs * a.num.natAbs * (b.den * b.den) := by ac_rfl
  have hr2 : b.num.natAbs * a.den * (b.num.natAbs * a.den) =
             b.num.natAbs * b.num.natAbs * (a.den * a.den) := by ac_rfl
  rw [hr1, hr2] at hcore
  exact hcore

/-- Exact difference-of-squares identity `|a² - b²| ≤ |a - b| * |a + b|` (in fact exact equality). -/
theorem absDiff_sq_le_mul (a b : IntRat) :
    absDiff a.sq b.sq ≤ (a.sub b).abs.mul (a.add b).abs := by
  have hfactor : ∀ x y : Int,
      (if x.natAbs * x.natAbs ≤ y.natAbs * y.natAbs
       then y.natAbs * y.natAbs - x.natAbs * x.natAbs
       else x.natAbs * x.natAbs - y.natAbs * y.natAbs) =
      (x - y).natAbs * (x + y).natAbs := fun x y => by
    have hmul : (x - y) * (x + y) = x * x - y * y := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]
      have hxy : y * x = x * y := Int.mul_comm y x
      omega
    have habs : (x - y).natAbs * (x + y).natAbs = (x * x - y * y).natAbs := by
      rw [← Int.natAbs_mul, hmul]
    rw [habs]
    have hnx : Int.ofNat (x.natAbs * x.natAbs) = x * x := int_ofNat_natAbs_sq x
    have hny : Int.ofNat (y.natAbs * y.natAbs) = y * y := int_ofNat_natAbs_sq y
    rw [← hnx, ← hny]
    split
    · next hle =>
        have h1 : Int.ofNat (x.natAbs * x.natAbs) - Int.ofNat (y.natAbs * y.natAbs) =
                  -(Int.ofNat (y.natAbs * y.natAbs - x.natAbs * x.natAbs)) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
          rw [hk, Nat.add_sub_cancel_left, int_ofNat_add_eq]
          omega
        rw [h1, Int.natAbs_neg, int_natAbs_ofNat_eq]
    · next hnot =>
        have hlt : y.natAbs * y.natAbs ≤ x.natAbs * x.natAbs := Nat.le_of_not_le hnot
        have h1 : Int.ofNat (x.natAbs * x.natAbs) - Int.ofNat (y.natAbs * y.natAbs) =
                  Int.ofNat (x.natAbs * x.natAbs - y.natAbs * y.natAbs) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hlt
          rw [hk, Nat.add_sub_cancel_left, int_ofNat_add_eq]
          omega
        rw [h1, int_natAbs_ofNat_eq]
  unfold absDiff sq abs sub add neg NonNegRat.mul
  dsimp only
  have hn1 : (a.num * Int.ofNat b.den).natAbs = a.num.natAbs * b.den := by
    rw [Int.natAbs_mul, int_natAbs_ofNat_eq]
  have hn2 : (b.num * Int.ofNat a.den).natAbs = b.num.natAbs * a.den := by
    rw [Int.natAbs_mul, int_natAbs_ofNat_eq]
  have hsub : a.num * Int.ofNat b.den + -b.num * Int.ofNat a.den =
              a.num * Int.ofNat b.den - b.num * Int.ofNat a.den := by
    rw [Int.neg_mul]; omega
  have hf := hfactor (a.num * Int.ofNat b.den) (b.num * Int.ofNat a.den)
  rw [hn1, hn2] at hf
  have hs1 : a.num.natAbs * b.den * (a.num.natAbs * b.den) =
             a.num.natAbs * a.num.natAbs * (b.den * b.den) := by ac_rfl
  have hs2 : b.num.natAbs * a.den * (b.num.natAbs * a.den) =
             b.num.natAbs * b.num.natAbs * (a.den * a.den) := by ac_rfl
  rw [hs1, hs2] at hf
  split
  · exact NonNegRat.zero_le _
  · split
    · next hne hlt =>
        have hle : a.num.natAbs * a.num.natAbs * (b.den * b.den) ≤
                   b.num.natAbs * b.num.natAbs * (a.den * a.den) := Nat.le_of_lt hlt
        simp only [hle, ↓reduceIte] at hf
        change (b.num.natAbs * b.num.natAbs * (a.den * a.den) -
                a.num.natAbs * a.num.natAbs * (b.den * b.den)) *
                 ((a.den * b.den) * (a.den * b.den)) ≤
               ((a.num * Int.ofNat b.den + -b.num * Int.ofNat a.den).natAbs *
                (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den).natAbs) *
                 ((a.den * a.den) * (b.den * b.den))
        rw [hsub, ← hf]
        have hden : (a.den * b.den) * (a.den * b.den) = (a.den * a.den) * (b.den * b.den) := by
          ac_rfl
        rw [hden]
        exact Nat.le_refl _
    · next hne hnot =>
        have hgt : ¬ (a.num.natAbs * a.num.natAbs * (b.den * b.den) ≤
                      b.num.natAbs * b.num.natAbs * (a.den * a.den)) := by omega
        simp only [hgt, ↓reduceIte] at hf
        change (a.num.natAbs * a.num.natAbs * (b.den * b.den) -
                b.num.natAbs * b.num.natAbs * (a.den * a.den)) *
                 ((a.den * b.den) * (a.den * b.den)) ≤
               ((a.num * Int.ofNat b.den + -b.num * Int.ofNat a.den).natAbs *
                (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den).natAbs) *
                 ((a.den * a.den) * (b.den * b.den))
        rw [hsub, ← hf]
        have hden : (a.den * b.den) * (a.den * b.den) = (a.den * a.den) * (b.den * b.den) := by
          ac_rfl
        rw [hden]
        exact Nat.le_refl _

/-- Exact non-negative rational distance `|a - b|` between signed rationals `IntRat`,
    returning canonical `NonNegRat.zero` when `a.equiv b` and propositionally symmetric. -/
def intAbsDiff (a b : IntRat) : NonNegRat :=
  let lhs := a.num * Int.ofNat b.den
  let rhs := b.num * Int.ofNat a.den
  if lhs = rhs then NonNegRat.zero
  else ⟨(lhs - rhs).natAbs, a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩

theorem intAbsDiff_self (a : IntRat) : intAbsDiff a a = NonNegRat.zero := by
  unfold intAbsDiff
  simp

theorem intAbsDiff_symm (a b : IntRat) : intAbsDiff a b = intAbsDiff b a := by
  unfold intAbsDiff
  dsimp only
  by_cases heq : a.num * Int.ofNat b.den = b.num * Int.ofNat a.den
  · rw [if_pos heq, if_pos heq.symm]
  · have hne : b.num * Int.ofNat a.den ≠ a.num * Int.ofNat b.den := Ne.symm heq
    simp only [heq, hne, ↓reduceIte]
    have hneg : (a.num * Int.ofNat b.den - b.num * Int.ofNat a.den).natAbs =
                (b.num * Int.ofNat a.den - a.num * Int.ofNat b.den).natAbs := by
      have h1 : a.num * Int.ofNat b.den - b.num * Int.ofNat a.den =
                -(b.num * Int.ofNat a.den - a.num * Int.ofNat b.den) := by omega
      rw [h1, Int.natAbs_neg]
    have hden : a.den * b.den = b.den * a.den := Nat.mul_comm a.den b.den
    congr 1

theorem intAbsDiff_triangle (a b c : IntRat) :
    intAbsDiff a c ≤ (intAbsDiff a b).add (intAbsDiff b c) := by
  have hcore :
      (a.num * Int.ofNat c.den - c.num * Int.ofNat a.den).natAbs * b.den ≤
      (a.num * Int.ofNat b.den - b.num * Int.ofNat a.den).natAbs * c.den +
      (b.num * Int.ofNat c.den - c.num * Int.ofNat b.den).natAbs * a.den := by
    have hid :
        (a.num * Int.ofNat c.den - c.num * Int.ofNat a.den) * Int.ofNat b.den =
        (a.num * Int.ofNat b.den - b.num * Int.ofNat a.den) * Int.ofNat c.den +
        (b.num * Int.ofNat c.den - c.num * Int.ofNat b.den) * Int.ofNat a.den := by
      rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]
      have t1 : a.num * Int.ofNat c.den * Int.ofNat b.den =
                a.num * Int.ofNat b.den * Int.ofNat c.den := by ac_rfl
      have t2 : c.num * Int.ofNat a.den * Int.ofNat b.den =
                c.num * Int.ofNat b.den * Int.ofNat a.den := by ac_rfl
      have t3 : b.num * Int.ofNat a.den * Int.ofNat c.den =
                b.num * Int.ofNat c.den * Int.ofNat a.den := by ac_rfl
      omega
    have hle := Int.natAbs_add_le
      ((a.num * Int.ofNat b.den - b.num * Int.ofNat a.den) * Int.ofNat c.den)
      ((b.num * Int.ofNat c.den - c.num * Int.ofNat b.den) * Int.ofNat a.den)
    rw [← hid] at hle
    simpa [Int.natAbs_mul, int_natAbs_ofNat_eq] using hle
  unfold intAbsDiff
  dsimp only
  split
  · exact NonNegRat.zero_le _
  · next hne_ac =>
      split
      · next h_ab =>
          split
          · next h_bc =>
              -- Both `a = b` and `b = c` contradict `a ≠ c`
              have h1 : (a.num * Int.ofNat b.den - b.num * Int.ofNat a.den) = 0 := by omega
              have h2 : (b.num * Int.ofNat c.den - c.num * Int.ofNat b.den) = 0 := by omega
              rw [h1, h2] at hcore
              simp only [Int.natAbs_zero, Nat.zero_mul, Nat.add_zero] at hcore
              have hz : (a.num * Int.ofNat c.den - c.num * Int.ofNat a.den).natAbs = 0 := by
                have := Nat.eq_zero_of_le_zero hcore
                cases Nat.mul_eq_zero.mp this with
                | inl h => exact h
                | inr h => exact absurd h (Nat.ne_of_gt b.denPos)
              have heq : a.num * Int.ofNat c.den = c.num * Int.ofNat a.den := by
                have := Int.natAbs_eq_zero.mp hz
                omega
              exact absurd heq hne_ac
          · next h_bc =>
              have h1 : (a.num * Int.ofNat b.den - b.num * Int.ofNat a.den) = 0 := by omega
              rw [h1] at hcore
              simp only [Int.natAbs_zero, Nat.zero_mul, Nat.zero_add] at hcore
              change (a.num * Int.ofNat c.den - c.num * Int.ofNat a.den).natAbs * (1 * (b.den * c.den)) ≤
                     (0 * (b.den * c.den) +
                      (b.num * Int.ofNat c.den - c.num * Int.ofNat b.den).natAbs * 1) * (a.den * c.den)
              simp only [Nat.one_mul, Nat.zero_mul, Nat.zero_add, Nat.mul_one]
              have hL : (a.num * Int.ofNat c.den - c.num * Int.ofNat a.den).natAbs * (b.den * c.den) =
                        ((a.num * Int.ofNat c.den - c.num * Int.ofNat a.den).natAbs * b.den) * c.den := by ac_rfl
              have hR : (b.num * Int.ofNat c.den - c.num * Int.ofNat b.den).natAbs * (a.den * c.den) =
                        ((b.num * Int.ofNat c.den - c.num * Int.ofNat b.den).natAbs * a.den) * c.den := by ac_rfl
              rw [hL, hR]
              exact Nat.mul_le_mul_right c.den hcore
      · next h_ab =>
          split
          · next h_bc =>
              have h2 : (b.num * Int.ofNat c.den - c.num * Int.ofNat b.den) = 0 := by omega
              rw [h2] at hcore
              simp only [Int.natAbs_zero, Nat.zero_mul, Nat.add_zero] at hcore
              change (a.num * Int.ofNat c.den - c.num * Int.ofNat a.den).natAbs * ((a.den * b.den) * 1) ≤
                     ((a.num * Int.ofNat b.den - b.num * Int.ofNat a.den).natAbs * 1 +
                      0 * (a.den * b.den)) * (a.den * c.den)
              simp only [Nat.mul_one, Nat.zero_mul, Nat.add_zero]
              have hL : (a.num * Int.ofNat c.den - c.num * Int.ofNat a.den).natAbs * (a.den * b.den) =
                        ((a.num * Int.ofNat c.den - c.num * Int.ofNat a.den).natAbs * b.den) * a.den := by ac_rfl
              have hR : (a.num * Int.ofNat b.den - b.num * Int.ofNat a.den).natAbs * (a.den * c.den) =
                        ((a.num * Int.ofNat b.den - b.num * Int.ofNat a.den).natAbs * c.den) * a.den := by ac_rfl
              rw [hL, hR]
              exact Nat.mul_le_mul_right a.den hcore
          · next h_bc =>
              change (a.num * Int.ofNat c.den - c.num * Int.ofNat a.den).natAbs *
                       ((a.den * b.den) * (b.den * c.den)) ≤
                     ((a.num * Int.ofNat b.den - b.num * Int.ofNat a.den).natAbs * (b.den * c.den) +
                      (b.num * Int.ofNat c.den - c.num * Int.ofNat b.den).natAbs * (a.den * b.den)) *
                       (a.den * c.den)
              have hL : (a.num * Int.ofNat c.den - c.num * Int.ofNat a.den).natAbs *
                          ((a.den * b.den) * (b.den * c.den)) =
                        ((a.num * Int.ofNat c.den - c.num * Int.ofNat a.den).natAbs * b.den) *
                          (a.den * b.den * c.den) := by ac_rfl
              have hR : ((a.num * Int.ofNat b.den - b.num * Int.ofNat a.den).natAbs * (b.den * c.den) +
                         (b.num * Int.ofNat c.den - c.num * Int.ofNat b.den).natAbs * (a.den * b.den)) *
                          (a.den * c.den) =
                        ((a.num * Int.ofNat b.den - b.num * Int.ofNat a.den).natAbs * c.den +
                         (b.num * Int.ofNat c.den - c.num * Int.ofNat b.den).natAbs * a.den) *
                          (a.den * b.den * c.den) := by
                simp only [Nat.add_mul]
                have t1 : (a.num * Int.ofNat b.den - b.num * Int.ofNat a.den).natAbs * (b.den * c.den) * (a.den * c.den) =
                          (a.num * Int.ofNat b.den - b.num * Int.ofNat a.den).natAbs * c.den * (a.den * b.den * c.den) := by ac_rfl
                have t2 : (b.num * Int.ofNat c.den - c.num * Int.ofNat b.den).natAbs * (a.den * b.den) * (a.den * c.den) =
                          (b.num * Int.ofNat c.den - c.num * Int.ofNat b.den).natAbs * a.den * (a.den * b.den * c.den) := by ac_rfl
                rw [t1, t2]
              rw [hL, hR]
              exact Nat.mul_le_mul_right _ hcore

end IntRat

/-!
## 2. Finite Sums (`sumFin`) & Exact Rational Cauchy–Schwarz Inequality
-/

/-- Exact finite sum over `Fin d` in `NonNegRat`. -/
def sumFin : {d : Nat} → (Fin d → NonNegRat) → NonNegRat
  | 0, _     => NonNegRat.zero
  | _ + 1, f => (f ⟨0, Nat.zero_lt_succ _⟩).add (sumFin (fun i => f i.succ))

theorem sumFin_zero (d : Nat) :
    sumFin (fun (_ : Fin d) => NonNegRat.zero) = NonNegRat.zero := by
  induction d with
  | zero => rfl
  | succ n ih =>
      simp only [sumFin, ih]
      rfl

theorem sumFin_congr {d : Nat} {f g : Fin d → NonNegRat} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction d with
  | zero => rfl
  | succ n ih =>
      simp only [sumFin, h ⟨0, Nat.zero_lt_succ n⟩]
      congr 1
      exact ih (fun i => h i.succ)

theorem sumFin_le_sumFin {d : Nat} {f g : Fin d → NonNegRat} (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction d with
  | zero => exact NonNegRat.le_refl _
  | succ n ih =>
      simp only [sumFin]
      exact NonNegRat.add_le_add (h ⟨0, Nat.zero_lt_succ n⟩) (ih (fun i => h i.succ))

theorem sumFin_ratEq {d : Nat} {f g : Fin d → NonNegRat} (h : ∀ i, ratEq (f i) (g i)) :
    ratEq (sumFin f) (sumFin g) :=
  ratEq_of_le_antisymm
    (sumFin_le_sumFin (fun i => ratEq_le (h i)))
    (sumFin_le_sumFin (fun i => ratEq_ge (h i)))

theorem sumFin_add {d : Nat} (f g : Fin d → NonNegRat) :
    ratEq (sumFin (fun i => (f i).add (g i))) ((sumFin f).add (sumFin g)) := by
  induction d with
  | zero => exact ratEq_refl _
  | succ n ih =>
      simp only [sumFin]
      have htail := ih (fun i => f i.succ) (fun i => g i.succ)
      have h1 := rat_add_congr (ratEq_refl ((f ⟨0, Nat.zero_lt_succ n⟩).add (g ⟨0, Nat.zero_lt_succ n⟩))) htail
      have h2 : ratEq
          (((f ⟨0, Nat.zero_lt_succ n⟩).add (g ⟨0, Nat.zero_lt_succ n⟩)).add
            ((sumFin (fun i => f i.succ)).add (sumFin (fun i => g i.succ))))
          (((f ⟨0, Nat.zero_lt_succ n⟩).add (sumFin (fun i => f i.succ))).add
            ((g ⟨0, Nat.zero_lt_succ n⟩).add (sumFin (fun i => g i.succ)))) := by
        have s1 := rat_add_assoc (f ⟨0, Nat.zero_lt_succ n⟩) (g ⟨0, Nat.zero_lt_succ n⟩)
                     ((sumFin (fun i => f i.succ)).add (sumFin (fun i => g i.succ)))
        have s2 := rat_add_congr (ratEq_refl (f ⟨0, Nat.zero_lt_succ n⟩))
                     (ratEq_symm (rat_add_assoc (g ⟨0, Nat.zero_lt_succ n⟩)
                       (sumFin (fun i => f i.succ)) (sumFin (fun i => g i.succ))))
        have s3 := rat_add_congr (ratEq_refl (f ⟨0, Nat.zero_lt_succ n⟩))
                     (rat_add_congr (rat_add_comm (g ⟨0, Nat.zero_lt_succ n⟩) (sumFin (fun i => f i.succ)))
                       (ratEq_refl (sumFin (fun i => g i.succ))))
        have s4 := rat_add_congr (ratEq_refl (f ⟨0, Nat.zero_lt_succ n⟩))
                     (rat_add_assoc (sumFin (fun i => f i.succ))
                       (g ⟨0, Nat.zero_lt_succ n⟩) (sumFin (fun i => g i.succ)))
        have s5 := ratEq_symm (rat_add_assoc (f ⟨0, Nat.zero_lt_succ n⟩)
                     (sumFin (fun i => f i.succ))
                     ((g ⟨0, Nat.zero_lt_succ n⟩).add (sumFin (fun i => g i.succ))))
        exact ratEq_trans s1 (ratEq_trans s2 (ratEq_trans s3 (ratEq_trans s4 s5)))
      exact ratEq_trans h1 h2

theorem sumFin_mul_left {d : Nat} (c : NonNegRat) (f : Fin d → NonNegRat) :
    ratEq (c.mul (sumFin f)) (sumFin (fun i => c.mul (f i))) := by
  induction d with
  | zero => exact rat_mul_zero c
  | succ n ih =>
      simp only [sumFin]
      exact ratEq_trans
        (rat_mul_add c (f ⟨0, Nat.zero_lt_succ n⟩) (sumFin (fun i => f i.succ)))
        (rat_add_congr (ratEq_refl _) (ih (fun i => f i.succ)))

theorem sumFin_mul_right {d : Nat} (f : Fin d → NonNegRat) (c : NonNegRat) :
    ratEq ((sumFin f).mul c) (sumFin (fun i => (f i).mul c)) := by
  have h1 := rat_mul_comm (sumFin f) c
  have h2 := sumFin_mul_left c f
  have h3 := sumFin_ratEq (fun i => rat_mul_comm c (f i))
  exact ratEq_trans h1 (ratEq_trans h2 h3)

theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → NonNegRat) :
    ratEq (sumFin (fun i => sumFin (fun j => f i j)))
          (sumFin (fun j => sumFin (fun i => f i j))) := by
  induction m with
  | zero =>
      simp only [sumFin, sumFin_zero]
      exact ratEq_refl _
  | succ k ih =>
      simp only [sumFin]
      have h1 := rat_add_congr (ratEq_refl (sumFin (fun j => f ⟨0, Nat.zero_lt_succ k⟩ j))) (ih (fun i j => f i.succ j))
      have h2 := ratEq_symm (sumFin_add (fun j => f ⟨0, Nat.zero_lt_succ k⟩ j)
                                        (fun j => sumFin (fun i => f i.succ j)))
      exact ratEq_trans h1 h2

theorem sumFin_const (d : Nat) (c : NonNegRat) :
    ratEq (sumFin (fun (_ : Fin d) => c)) ((NonNegRat.ofNat d).mul c) := by
  induction d with
  | zero =>
      simp only [sumFin]
      exact ratEq_symm (rat_zero_mul c)
  | succ n ih =>
      simp only [sumFin]
      have h1 := rat_add_congr (ratEq_refl c) ih
      have h2 : ratEq (c.add ((NonNegRat.ofNat n).mul c)) ((NonNegRat.ofNat (n + 1)).mul c) := by
        have s1 := rat_add_congr (ratEq_symm (rat_one_mul c)) (ratEq_refl ((NonNegRat.ofNat n).mul c))
        have s2 := ratEq_symm (rat_add_mul NonNegRat.one (NonNegRat.ofNat n) c)
        have s3 : ratEq (NonNegRat.one.add (NonNegRat.ofNat n)) (NonNegRat.ofNat (n + 1)) := by
          unfold ratEq NonNegRat.add NonNegRat.one NonNegRat.ofNat
          simp; omega
        exact ratEq_trans s1 (ratEq_trans s2 (rat_mul_congr s3 (ratEq_refl c)))
      exact ratEq_trans h1 h2

theorem sumFin_split {d : Nat} (p : Fin d → Bool) (f : Fin d → NonNegRat) :
    ratEq (sumFin f)
          ((sumFin (fun i => if p i then f i else NonNegRat.zero)).add
           (sumFin (fun i => if p i then NonNegRat.zero else f i))) := by
  have hpoint : ∀ i : Fin d,
      ratEq (f i) ((if p i then f i else NonNegRat.zero).add
                   (if p i then NonNegRat.zero else f i)) := fun i => by
    cases hpi : p i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ratEq_symm (rat_zero_add (f i))
    · simp only [↓reduceIte]
      exact ratEq_symm (rat_add_zero (f i))
  exact ratEq_trans (sumFin_ratEq hpoint) (sumFin_add _ _)

theorem absDiff_sumFin_le {d : Nat} (f g : Fin d → NonNegRat) :
    absDiff (sumFin f) (sumFin g) ≤ sumFin (fun i => absDiff (f i) (g i)) := by
  induction d with
  | zero =>
      simp only [sumFin, absDiff_self]
      exact NonNegRat.le_refl _
  | succ n ih =>
      simp only [sumFin]
      exact NonNegRat.le_trans
        (absDiff_add_le (f ⟨0, Nat.zero_lt_succ n⟩) (sumFin (fun i => f i.succ))
                        (g ⟨0, Nat.zero_lt_succ n⟩) (sumFin (fun i => g i.succ)))
        (NonNegRat.add_le_add (NonNegRat.le_refl _) (ih (fun i => f i.succ) (fun i => g i.succ)))

/-- **Exact Rational Cauchy–Schwarz Inequality (`sumFin_cauchy_schwarz`):**
    For all `a, b : Fin d → NonNegRat`:
      `(∑ᵢ aᵢ bᵢ)² ≤ (∑ᵢ aᵢ²) · (∑ᵢ bᵢ²)`.
    Proved purely constructively over `NonNegRat` (0 `sorry`, 0 custom axioms). -/
theorem sumFin_cauchy_schwarz {d : Nat} (a b : Fin d → NonNegRat) :
    (sumFin (fun i => (a i).mul (b i))).mul (sumFin (fun i => (a i).mul (b i))) ≤
    (sumFin (fun i => (a i).mul (a i))).mul (sumFin (fun i => (b i).mul (b i))) := by
  induction d with
  | zero =>
      simp only [sumFin]
      exact NonNegRat.le_refl _
  | succ n ih =>
      simp only [sumFin]
      let x := a ⟨0, Nat.zero_lt_succ n⟩
      let y := b ⟨0, Nat.zero_lt_succ n⟩
      let A := sumFin (fun i : Fin n => (a i.succ).mul (a i.succ))
      let B := sumFin (fun i : Fin n => (b i.succ).mul (b i.succ))
      let C := sumFin (fun i : Fin n => (a i.succ).mul (b i.succ))
      change ((x.mul y).add C).mul ((x.mul y).add C) ≤ ((x.mul x).add A).mul ((y.mul y).add B)
      have hIH : C.mul C ≤ A.mul B := ih (fun i => a i.succ) (fun i => b i.succ)
      -- Cross-term bound: `2 * (x*y) * C ≤ (x² * B) + (A * y²)` via squaring + `4uv ≤ (u+v)²`
      have hCross :
          (NonNegRat.ofNat 2).mul ((x.mul y).mul C) ≤
          ((x.mul x).mul B).add (A.mul (y.mul y)) := by
        apply rat_le_of_sq_le
        have hLsq : ratEq
            (((NonNegRat.ofNat 2).mul ((x.mul y).mul C)).mul
             ((NonNegRat.ofNat 2).mul ((x.mul y).mul C)))
            ((NonNegRat.ofNat 4).mul ((((x.mul x).mul (y.mul y)).mul (C.mul C)))) := by
          unfold ratEq NonNegRat.mul NonNegRat.ofNat
          dsimp only
          have h22 : 2 * 2 = 4 := rfl
          calc 2 * (x.num * y.num * C.num) * (2 * (x.num * y.num * C.num)) *
                 (1 * (x.den * x.den * (y.den * y.den) * (C.den * C.den)))
              = (2 * 2) * (x.num * x.num * (y.num * y.num) * (C.num * C.num)) *
                  (1 * (x.den * y.den * C.den) * (1 * (x.den * y.den * C.den))) := by
                  simp only [Nat.one_mul]; ac_rfl
            _ = 4 * (x.num * x.num * (y.num * y.num) * (C.num * C.num)) *
                  (1 * (x.den * y.den * C.den) * (1 * (x.den * y.den * C.den))) := by
                  rw [h22]
        have hStep1 :
            (NonNegRat.ofNat 4).mul ((((x.mul x).mul (y.mul y)).mul (C.mul C))) ≤
            (NonNegRat.ofNat 4).mul ((((x.mul x).mul (y.mul y)).mul (A.mul B))) :=
          rat_mul_le_mul (NonNegRat.le_refl _)
            (rat_mul_le_mul (NonNegRat.le_refl _) hIH)
        have hRearr : ratEq
            ((NonNegRat.ofNat 4).mul ((((x.mul x).mul (y.mul y)).mul (A.mul B))))
            ((NonNegRat.ofNat 4).mul (((x.mul x).mul B).mul (A.mul (y.mul y)))) := by
          unfold ratEq NonNegRat.mul NonNegRat.ofNat
          dsimp only
          ac_rfl
        have h4uv := rat_four_mul_le_sq_add ((x.mul x).mul B) (A.mul (y.mul y))
        exact NonNegRat.le_trans (ratEq_le hLsq)
          (NonNegRat.le_trans hStep1 (NonNegRat.le_trans (ratEq_le hRearr) h4uv))
      -- Expand `(xy + C)² = x²y² + 2xyC + C²` and `(x² + A)(y² + B) = x²y² + (x²B + Ay²) + AB`
      have hExpandL : ratEq
          (((x.mul y).add C).mul ((x.mul y).add C))
          ((((x.mul x).mul (y.mul y)).add ((NonNegRat.ofNat 2).mul ((x.mul y).mul C))).add (C.mul C)) := by
        have e1 := rat_add_mul (x.mul y) C ((x.mul y).add C)
        have e2 := rat_add_congr
          (rat_mul_add (x.mul y) (x.mul y) C)
          (rat_mul_add C (x.mul y) C)
        have hxy2 : ratEq ((x.mul y).mul (x.mul y)) ((x.mul x).mul (y.mul y)) := by
          unfold ratEq NonNegRat.mul; dsimp only; ac_rfl
        have h2c : ratEq (((x.mul y).mul C).add (C.mul (x.mul y)))
                         ((NonNegRat.ofNat 2).mul ((x.mul y).mul C)) := by
          have s1 := rat_add_congr (ratEq_refl ((x.mul y).mul C)) (rat_mul_comm C (x.mul y))
          have s2 : ratEq (((x.mul y).mul C).add ((x.mul y).mul C))
                          ((NonNegRat.ofNat 2).mul ((x.mul y).mul C)) := by
            unfold ratEq NonNegRat.add NonNegRat.mul NonNegRat.ofNat
            dsimp only
            let z := (x.mul y).mul C
            change (z.num * z.den + z.num * z.den) * (1 * z.den) =
                   2 * z.num * (z.den * z.den)
            simp only [Nat.one_mul]
            have hz : (z.num * z.den + z.num * z.den) * z.den = 2 * z.num * (z.den * z.den) := by
              rw [Nat.add_mul]
              have hzm : z.num * z.den * z.den = z.num * (z.den * z.den) := Nat.mul_assoc _ _ _
              have h12 : z.num + z.num = 2 * z.num := by omega
              rw [hzm, ← Nat.add_mul, h12]
            exact hz
          exact ratEq_trans s1 s2
        have e3 : ratEq
            ((((x.mul y).mul (x.mul y)).add ((x.mul y).mul C)).add
              ((C.mul (x.mul y)).add (C.mul C)))
            ((((x.mul y).mul (x.mul y)).add (((x.mul y).mul C).add (C.mul (x.mul y)))).add
              (C.mul C)) := by
          have s1 := rat_add_assoc ((x.mul y).mul (x.mul y)) ((x.mul y).mul C)
                       ((C.mul (x.mul y)).add (C.mul C))
          have s2 := rat_add_congr (ratEq_refl ((x.mul y).mul (x.mul y)))
                       (ratEq_symm (rat_add_assoc ((x.mul y).mul C) (C.mul (x.mul y)) (C.mul C)))
          have s3 := ratEq_symm (rat_add_assoc ((x.mul y).mul (x.mul y))
                       (((x.mul y).mul C).add (C.mul (x.mul y))) (C.mul C))
          exact ratEq_trans s1 (ratEq_trans s2 s3)
        exact ratEq_trans e1 (ratEq_trans e2 (ratEq_trans e3
          (rat_add_congr (rat_add_congr hxy2 h2c) (ratEq_refl (C.mul C)))))
      have hExpandR : ratEq
          ((((x.mul x).mul (y.mul y)).add (((x.mul x).mul B).add (A.mul (y.mul y)))).add (A.mul B))
          (((x.mul x).add A).mul ((y.mul y).add B)) := by
        have e1 := rat_add_mul (x.mul x) A ((y.mul y).add B)
        have e2 := rat_add_congr (rat_mul_add (x.mul x) (y.mul y) B) (rat_mul_add A (y.mul y) B)
        have e3 : ratEq
            ((((x.mul x).mul (y.mul y)).add ((x.mul x).mul B)).add
              ((A.mul (y.mul y)).add (A.mul B)))
            ((((x.mul x).mul (y.mul y)).add (((x.mul x).mul B).add (A.mul (y.mul y)))).add
              (A.mul B)) := by
          have s1 := rat_add_assoc ((x.mul x).mul (y.mul y)) ((x.mul x).mul B)
                       ((A.mul (y.mul y)).add (A.mul B))
          have s2 := rat_add_congr (ratEq_refl ((x.mul x).mul (y.mul y)))
                       (ratEq_symm (rat_add_assoc ((x.mul x).mul B) (A.mul (y.mul y)) (A.mul B)))
          have s3 := ratEq_symm (rat_add_assoc ((x.mul x).mul (y.mul y))
                       (((x.mul x).mul B).add (A.mul (y.mul y))) (A.mul B))
          exact ratEq_trans s1 (ratEq_trans s2 s3)
        exact ratEq_symm (ratEq_trans e1 (ratEq_trans e2 e3))
      have hMid := NonNegRat.add_le_add
        (NonNegRat.add_le_add (NonNegRat.le_refl ((x.mul x).mul (y.mul y))) hCross)
        hIH
      exact NonNegRat.le_trans (ratEq_le hExpandL) (NonNegRat.le_trans hMid (ratEq_le hExpandR))

/-- Special case of Cauchy–Schwarz (`bᵢ = 1`): `(∑ᵢ aᵢ)² ≤ d · ∑ᵢ aᵢ²`. -/
theorem sumFin_sq_le_mul_sumFin_sq {d : Nat} (a : Fin d → NonNegRat) :
    (sumFin a).mul (sumFin a) ≤
    (NonNegRat.ofNat d).mul (sumFin (fun i => (a i).mul (a i))) := by
  have hCS := sumFin_cauchy_schwarz a (fun _ => NonNegRat.one)
  have hL : ratEq (sumFin a) (sumFin (fun i => (a i).mul NonNegRat.one)) :=
    sumFin_ratEq (fun i => ratEq_symm (rat_mul_one (a i)))
  have hOnes : ratEq (sumFin (fun (_ : Fin d) => NonNegRat.one.mul NonNegRat.one))
                     (NonNegRat.ofNat d) := by
    have s1 := sumFin_ratEq (fun (_ : Fin d) => rat_one_mul NonNegRat.one)
    have s2 := sumFin_const d NonNegRat.one
    have s3 := rat_mul_one (NonNegRat.ofNat d)
    exact ratEq_trans s1 (ratEq_trans s2 s3)
  have hR : ratEq
      ((sumFin (fun i => (a i).mul (a i))).mul
       (sumFin (fun (_ : Fin d) => NonNegRat.one.mul NonNegRat.one)))
      ((NonNegRat.ofNat d).mul (sumFin (fun i => (a i).mul (a i)))) :=
    ratEq_trans (rat_mul_congr (ratEq_refl _) hOnes) (rat_mul_comm _ _)
  exact NonNegRat.le_trans (ratEq_le (rat_mul_congr hL hL))
    (NonNegRat.le_trans hCS (ratEq_le hR))

/-!
## 3. Finite-Dimensional Density States, Square Matrices & Kraus Channels
-/

/-- Finite-dimensional density-operator state over `Fin d` with diagonal probabilities
    `probs i = ρ_{i,i}` and off-diagonal real coherence entries `offDiag i j = ρ_{i,j}`
    (defaulting to `0` for classical / diagonal c-q states). -/
structure DensityState (d : Nat) where
  probs   : Fin d → NonNegRat
  offDiag : Fin d → Fin d → IntRat := fun _ _ => IntRat.zero

/-- Exact trace `Tr(ρ) = ∑ᵢ ρᵢ` of a `DensityState d`. -/
def traceState {d : Nat} (ρ : DensityState d) : NonNegRat :=
  sumFin ρ.probs

/-- Normalization invariant `Tr(ρ) = 1` for a valid density operator. -/
def IsNormalized {d : Nat} (ρ : DensityState d) : Prop :=
  ratEq (traceState ρ) NonNegRat.one

/-- General `d × d` square matrix over exact signed rationals `IntRat` (for unitary,
    projector, and Kraus operator representations). -/
structure SqMatrix (d : Nat) where
  entries : Fin d → Fin d → IntRat

namespace SqMatrix

/-- Exact `IntRat` finite sum over `Fin d`. -/
def sumIntFin : {d : Nat} → (Fin d → IntRat) → IntRat
  | 0, _     => IntRat.zero
  | _ + 1, f => (f ⟨0, Nat.zero_lt_succ _⟩).add (sumIntFin (fun i => f i.succ))

/-- Identity matrix `I_d`. -/
def matId (d : Nat) : SqMatrix d where
  entries i j := if i = j then IntRat.one else IntRat.zero

/-- Matrix addition `A + B`. -/
def matAdd {d : Nat} (A B : SqMatrix d) : SqMatrix d where
  entries i j := (A.entries i j).add (B.entries i j)

/-- Matrix multiplication `A · B`. -/
def matMul {d : Nat} (A B : SqMatrix d) : SqMatrix d where
  entries i j := sumIntFin (fun k => (A.entries i k).mul (B.entries k j))

/-- Matrix transpose `Aᵀ`. -/
def matTranspose {d : Nat} (A : SqMatrix d) : SqMatrix d where
  entries i j := A.entries j i

/-- Matrix trace `Tr(A) = ∑ᵢ A_{i,i}`. -/
def matTrace {d : Nat} (A : SqMatrix d) : IntRat :=
  sumIntFin (fun i => A.entries i i)

/-- Embed a `DensityState d` (diagonal + off-diagonal coherences) into a `SqMatrix d`. -/
def fromDensity {d : Nat} (ρ : DensityState d) : SqMatrix d where
  entries i j := if i = j then IntRat.ofNonNeg (ρ.probs i) else ρ.offDiag i j

/-- Real-orthogonal / unitary predicate `Uᵀ · U = I_d`. -/
def IsUnitary {d : Nat} (U : SqMatrix d) : Prop :=
  ∀ i j : Fin d, IntRat.equiv ((matMul (matTranspose U) U).entries i j) ((matId d).entries i j)

private theorem sumIntFin_ofNonNeg {d : Nat} (f : Fin d → NonNegRat) :
    sumIntFin (fun i => IntRat.ofNonNeg (f i)) = IntRat.ofNonNeg (sumFin f) := by
  induction d with
  | zero => rfl
  | succ n ih =>
      simp only [sumIntFin, sumFin, ih]
      rfl

/-- Embedding a `DensityState d` as a `SqMatrix d` preserves its exact trace. -/
theorem matTrace_fromDensity {d : Nat} (ρ : DensityState d) :
    matTrace (fromDensity ρ) = IntRat.ofNonNeg (traceState ρ) := by
  unfold matTrace fromDensity traceState
  have hdiag : (fun i : Fin d => if i = i then IntRat.ofNonNeg (ρ.probs i) else ρ.offDiag i i) =
               (fun i : Fin d => IntRat.ofNonNeg (ρ.probs i)) := by
    funext i; simp
  rw [hdiag]
  exact sumIntFin_ofNonNeg ρ.probs

end SqMatrix

/-- Single Kraus / stochastic transition kernel `W(i, j) = |(K)_{i,j}|²` mapping
    basis state `j` to basis state `i` with non-negative rational weight `weight i j`. -/
structure KrausOp (d : Nat) where
  weight : Fin d → Fin d → NonNegRat

/-- Extract the squared-amplitude transition kernel from a general `SqMatrix d` Kraus operator. -/
def krausOpOfMatrix {d : Nat} (K : SqMatrix d) : KrausOp d where
  weight i j := (K.entries i j).sq

/-- Sum of a list of `NonNegRat` values. -/
def sumList : List NonNegRat → NonNegRat
  | []      => NonNegRat.zero
  | x :: xs => x.add (sumList xs)

theorem sumList_ratEq_map {α : Type} (xs : List α) (f g : α → NonNegRat)
    (h : ∀ x, ratEq (f x) (g x)) :
    ratEq (sumList (xs.map f)) (sumList (xs.map g)) := by
  induction xs with
  | nil => exact ratEq_refl _
  | cons a rest ih =>
      simp only [List.map_cons, sumList]
      exact rat_add_congr (h a) ih

theorem sumList_le_map {α : Type} (xs : List α) (f g : α → NonNegRat)
    (h : ∀ x, f x ≤ g x) :
    sumList (xs.map f) ≤ sumList (xs.map g) := by
  induction xs with
  | nil => exact NonNegRat.le_refl _
  | cons a rest ih =>
      simp only [List.map_cons, sumList]
      exact NonNegRat.add_le_add (h a) ih

theorem sumList_add_map {α : Type} (xs : List α) (f g : α → NonNegRat) :
    ratEq (sumList (xs.map (fun x => (f x).add (g x))))
          ((sumList (xs.map f)).add (sumList (xs.map g))) := by
  induction xs with
  | nil => exact ratEq_refl _
  | cons a rest ih =>
      simp only [List.map_cons, sumList]
      have h1 := rat_add_congr (ratEq_refl ((f a).add (g a))) ih
      have h2 : ratEq
          (((f a).add (g a)).add ((sumList (rest.map f)).add (sumList (rest.map g))))
          (((f a).add (sumList (rest.map f))).add ((g a).add (sumList (rest.map g)))) := by
        have s1 := rat_add_assoc (f a) (g a) ((sumList (rest.map f)).add (sumList (rest.map g)))
        have s2 := rat_add_congr (ratEq_refl (f a))
                     (ratEq_symm (rat_add_assoc (g a) (sumList (rest.map f)) (sumList (rest.map g))))
        have s3 := rat_add_congr (ratEq_refl (f a))
                     (rat_add_congr (rat_add_comm (g a) (sumList (rest.map f))) (ratEq_refl (sumList (rest.map g))))
        have s4 := rat_add_congr (ratEq_refl (f a))
                     (rat_add_assoc (sumList (rest.map f)) (g a) (sumList (rest.map g)))
        have s5 := ratEq_symm (rat_add_assoc (f a) (sumList (rest.map f))
                     ((g a).add (sumList (rest.map g))))
        exact ratEq_trans s1 (ratEq_trans s2 (ratEq_trans s3 (ratEq_trans s4 s5)))
      exact ratEq_trans h1 h2

theorem sumList_mul_right_map {α : Type} (xs : List α) (f : α → NonNegRat) (c : NonNegRat) :
    ratEq ((sumList (xs.map f)).mul c) (sumList (xs.map (fun x => (f x).mul c))) := by
  induction xs with
  | nil => exact rat_zero_mul c
  | cons a rest ih =>
      simp only [List.map_cons, sumList]
      exact ratEq_trans (rat_add_mul (f a) (sumList (rest.map f)) c)
        (rat_add_congr (ratEq_refl _) ih)

theorem sumFin_sumList_swap {α : Type} {d : Nat} (xs : List α) (f : α → Fin d → NonNegRat) :
    ratEq (sumFin (fun i => sumList (xs.map (fun x => f x i))))
          (sumList (xs.map (fun x => sumFin (fun i => f x i)))) := by
  induction xs with
  | nil =>
      simp only [List.map_nil, sumList, sumFin_zero]
      exact ratEq_refl _
  | cons a rest ih =>
      simp only [List.map_cons, sumList]
      exact ratEq_trans
        (sumFin_add (fun i => f a i) (fun i => sumList (rest.map (fun x => f x i))))
        (rat_add_congr (ratEq_refl _) ih)

theorem absDiff_sumList_map_le {α : Type} (xs : List α) (f g : α → NonNegRat) :
    absDiff (sumList (xs.map f)) (sumList (xs.map g)) ≤
    sumList (xs.map (fun x => absDiff (f x) (g x))) := by
  induction xs with
  | nil =>
      simp only [List.map_nil, sumList, absDiff_self]
      exact NonNegRat.le_refl _
  | cons a rest ih =>
      simp only [List.map_cons, sumList]
      exact NonNegRat.le_trans
        (absDiff_add_le (f a) (sumList (rest.map f)) (g a) (sumList (rest.map g)))
        (NonNegRat.add_le_add (NonNegRat.le_refl _) ih)

/-- Trace-preserving Kraus quantum/cq channel `ℰ(ρ) = ∑_k K_k ρ K_k†` represented by a
    list of Kraus transition kernels satisfying column-sum normalization `∑_k ∑_i W_k(i, j) = 1`. -/
structure KrausChannel (d : Nat) where
  ops : List (KrausOp d)
  tracePreserving :
    ∀ j : Fin d, ratEq (sumList (ops.map (fun K => sumFin (fun i => K.weight i j)))) NonNegRat.one

/-- Apply a `KrausChannel d` to a `DensityState d`:
    `(ℰ(ρ))_i = ∑_k ∑_j W_k(i, j) · ρ_j`. -/
def KrausChannel.apply {d : Nat} (ch : KrausChannel d) (ρ : DensityState d) : DensityState d where
  probs i := sumList (ch.ops.map (fun K => sumFin (fun j => (K.weight i j).mul (ρ.probs j))))

/-- **Trace Preservation (`kraus_trace_preserving`):**
    Every `KrausChannel d` preserves the exact trace `Tr(ℰ(ρ)) = Tr(ρ)`. -/
theorem kraus_trace_preserving {d : Nat} (ch : KrausChannel d) (ρ : DensityState d) :
    ratEq (traceState (ch.apply ρ)) (traceState ρ) := by
  unfold traceState KrausChannel.apply
  dsimp only
  -- Swap `∑_i` with `∑_k`
  have s1 := sumFin_sumList_swap ch.ops (fun K i => sumFin (fun j => (K.weight i j).mul (ρ.probs j)))
  -- Inside each `K`, swap `∑_i` with `∑_j` and factor `ρ.probs j`
  have s2 := sumList_ratEq_map ch.ops
    (fun K => sumFin (fun i => sumFin (fun j => (K.weight i j).mul (ρ.probs j))))
    (fun K => sumFin (fun j => (sumFin (fun i => K.weight i j)).mul (ρ.probs j)))
    (fun K => ratEq_trans
      (sumFin_swap (fun i j => (K.weight i j).mul (ρ.probs j)))
      (sumFin_ratEq (fun j => ratEq_symm (sumFin_mul_right (fun i => K.weight i j) (ρ.probs j)))))
  -- Swap `∑_k` with `∑_j`
  have s3 := ratEq_symm (sumFin_sumList_swap ch.ops
    (fun K j => (sumFin (fun i => K.weight i j)).mul (ρ.probs j)))
  -- Factor `ρ.probs j` out of `∑_k` and use `ch.tracePreserving j`
  have s4 := sumFin_ratEq (fun j =>
    ratEq_trans
      (ratEq_symm (sumList_mul_right_map ch.ops (fun K => sumFin (fun i => K.weight i j)) (ρ.probs j)))
      (ratEq_trans
        (rat_mul_congr (ch.tracePreserving j) (ratEq_refl (ρ.probs j)))
        (rat_one_mul (ρ.probs j))))
  exact ratEq_trans s1 (ratEq_trans s2 (ratEq_trans s3 s4))

/-- Corollary: every `KrausChannel d` preserves density-state normalization `Tr(ρ) = 1`. -/
theorem kraus_preserves_normalized {d : Nat} (ch : KrausChannel d) (ρ : DensityState d)
    (h : IsNormalized ρ) : IsNormalized (ch.apply ρ) :=
  ratEq_trans (kraus_trace_preserving ch ρ) h

/-- Classical / computational-basis diagonal L₁ trace distance
    `Δ_diag(ρ, σ) = (1/2) ∑ᵢ |ρᵢᵢ - σᵢᵢ|` on `DensityState d`. -/
def diagTraceDist {d : Nat} (ρ σ : DensityState d) : NonNegRat :=
  half (sumFin (fun i => absDiff (ρ.probs i) (σ.probs i)))

/-- Off-diagonal quantum coherence L₁ distance
    `Δ_off(ρ, σ) = (1/2) ∑_{i ≠ j} |ρᵢⱼ - σᵢⱼ|` on `DensityState d`. -/
def offDiagDist {d : Nat} (ρ σ : DensityState d) : NonNegRat :=
  half (sumFin (fun i => sumFin (fun j =>
    if i = j then NonNegRat.zero else IntRat.intAbsDiff (ρ.offDiag i j) (σ.offDiag i j))))

/-- Coherence-sensitive trace distance on `DensityState d`:
      `Δ(ρ, σ) = min(1, Δ_diag(ρ, σ) + Δ_off(ρ, σ))`.
    - Reduces to exact classical TVD `(1/2) ∑ᵢ |ρᵢᵢ - σᵢᵢ|` on normalized diagonal states.
    - Distinguishes orthogonal pure states with identical computational-basis diagonals
      (e.g., `|+⟩ = (1/2, 1/2, 1/2, 1/2)` vs `|ψ_⊥⟩ = (1/2, -1/2, 1/2, -1/2)` have
      `traceDist = 1`, never `0`).
    - Satisfies all metric laws and c-q channel post-processing contractivity. -/
def traceDist {d : Nat} (ρ σ : DensityState d) : NonNegRat :=
  minRat NonNegRat.one ((diagTraceDist ρ σ).add (offDiagDist ρ σ))

theorem diagTraceDist_self {d : Nat} (ρ : DensityState d) :
    diagTraceDist ρ ρ = NonNegRat.zero := by
  unfold diagTraceDist
  have h0 : (fun i : Fin d => absDiff (ρ.probs i) (ρ.probs i)) =
            (fun _ => NonNegRat.zero) := by
    funext i; exact absDiff_self (ρ.probs i)
  rw [h0, sumFin_zero, half_zero]

theorem offDiagDist_self {d : Nat} (ρ : DensityState d) :
    offDiagDist ρ ρ = NonNegRat.zero := by
  unfold offDiagDist
  have h0 : (fun i : Fin d => sumFin (fun j : Fin d =>
              if i = j then NonNegRat.zero else IntRat.intAbsDiff (ρ.offDiag i j) (ρ.offDiag i j))) =
            (fun _ => NonNegRat.zero) := by
    funext i
    have hj : (fun j : Fin d =>
                if i = j then NonNegRat.zero else IntRat.intAbsDiff (ρ.offDiag i j) (ρ.offDiag i j)) =
              (fun _ => NonNegRat.zero) := by
      funext j
      split
      · rfl
      · exact IntRat.intAbsDiff_self _
    rw [hj, sumFin_zero]
  rw [h0, sumFin_zero, half_zero]

theorem offDiagDist_zero_of_diag {d : Nat} (ρ σ : DensityState d)
    (hρ : ∀ i j, ρ.offDiag i j = IntRat.zero) (hσ : ∀ i j, σ.offDiag i j = IntRat.zero) :
    offDiagDist ρ σ = NonNegRat.zero := by
  unfold offDiagDist
  have h0 : (fun i : Fin d => sumFin (fun j : Fin d =>
              if i = j then NonNegRat.zero else IntRat.intAbsDiff (ρ.offDiag i j) (σ.offDiag i j))) =
            (fun _ => NonNegRat.zero) := by
    funext i
    have hj : (fun j : Fin d =>
                if i = j then NonNegRat.zero else IntRat.intAbsDiff (ρ.offDiag i j) (σ.offDiag i j)) =
              (fun _ => NonNegRat.zero) := by
      funext j
      split
      · rfl
      · rw [hρ i j, hσ i j]; exact IntRat.intAbsDiff_self _
    rw [hj, sumFin_zero]
  rw [h0, sumFin_zero, half_zero]

theorem diagTraceDist_symm {d : Nat} (ρ σ : DensityState d) :
    diagTraceDist ρ σ = diagTraceDist σ ρ := by
  unfold diagTraceDist
  congr 1
  exact sumFin_congr (fun i => absDiff_symm (ρ.probs i) (σ.probs i))

theorem offDiagDist_symm {d : Nat} (ρ σ : DensityState d) :
    offDiagDist ρ σ = offDiagDist σ ρ := by
  unfold offDiagDist
  congr 1
  apply sumFin_congr
  intro i
  apply sumFin_congr
  intro j
  split
  · rfl
  · exact IntRat.intAbsDiff_symm _ _

theorem diagTraceDist_triangle {d : Nat} (ρ σ τ : DensityState d) :
    diagTraceDist ρ τ ≤ (diagTraceDist ρ σ).add (diagTraceDist σ τ) := by
  unfold diagTraceDist
  have h1 : sumFin (fun i => absDiff (ρ.probs i) (τ.probs i)) ≤
            (sumFin (fun i => absDiff (ρ.probs i) (σ.probs i))).add
            (sumFin (fun i => absDiff (σ.probs i) (τ.probs i))) :=
    NonNegRat.le_trans
      (sumFin_le_sumFin (fun i => absDiff_triangle (ρ.probs i) (σ.probs i) (τ.probs i)))
      (ratEq_le (sumFin_add _ _))
  exact NonNegRat.le_trans (half_le_half h1) (ratEq_le (half_add _ _))

theorem offDiagDist_triangle {d : Nat} (ρ σ τ : DensityState d) :
    offDiagDist ρ τ ≤ (offDiagDist ρ σ).add (offDiagDist σ τ) := by
  unfold offDiagDist
  have h1 :
      sumFin (fun i => sumFin (fun j =>
        if i = j then NonNegRat.zero else IntRat.intAbsDiff (ρ.offDiag i j) (τ.offDiag i j))) ≤
      (sumFin (fun i => sumFin (fun j =>
        if i = j then NonNegRat.zero else IntRat.intAbsDiff (ρ.offDiag i j) (σ.offDiag i j)))).add
      (sumFin (fun i => sumFin (fun j =>
        if i = j then NonNegRat.zero else IntRat.intAbsDiff (σ.offDiag i j) (τ.offDiag i j)))) := by
    have hinner : ∀ i : Fin d,
        sumFin (fun j =>
          if i = j then NonNegRat.zero else IntRat.intAbsDiff (ρ.offDiag i j) (τ.offDiag i j)) ≤
        (sumFin (fun j =>
          if i = j then NonNegRat.zero else IntRat.intAbsDiff (ρ.offDiag i j) (σ.offDiag i j))).add
        (sumFin (fun j =>
          if i = j then NonNegRat.zero else IntRat.intAbsDiff (σ.offDiag i j) (τ.offDiag i j))) := by
      intro i
      refine NonNegRat.le_trans (sumFin_le_sumFin (fun j => ?_)) (ratEq_le (sumFin_add _ _))
      split
      · exact NonNegRat.zero_le _
      · exact IntRat.intAbsDiff_triangle _ _ _
    exact NonNegRat.le_trans (sumFin_le_sumFin hinner) (ratEq_le (sumFin_add _ _))
  exact NonNegRat.le_trans (half_le_half h1) (ratEq_le (half_add _ _))

/-- **Theorem 1 (`traceDist_self`):** `Δ(ρ, ρ) = 0`. -/
theorem traceDist_self {d : Nat} (ρ : DensityState d) :
    traceDist ρ ρ = NonNegRat.zero := by
  unfold traceDist
  rw [diagTraceDist_self, offDiagDist_self]
  rfl

/-- **Theorem 2 (`traceDist_symm`):** `Δ(ρ, σ) = Δ(σ, ρ)`. -/
theorem traceDist_symm {d : Nat} (ρ σ : DensityState d) :
    traceDist ρ σ = traceDist σ ρ := by
  unfold traceDist
  rw [diagTraceDist_symm, offDiagDist_symm]

/-- **Theorem 3 (`traceDist_triangle`):** `Δ(ρ, τ) ≤ Δ(ρ, σ) + Δ(σ, τ)`. -/
theorem traceDist_triangle {d : Nat} (ρ σ τ : DensityState d) :
    traceDist ρ τ ≤ (traceDist ρ σ).add (traceDist σ τ) := by
  unfold traceDist
  apply minRat_one_add_le
  have hd := diagTraceDist_triangle ρ σ τ
  have ho := offDiagDist_triangle ρ σ τ
  have hsum := NonNegRat.add_le_add hd ho
  have hrearr : ratEq
      (((diagTraceDist ρ σ).add (diagTraceDist σ τ)).add ((offDiagDist ρ σ).add (offDiagDist σ τ)))
      (((diagTraceDist ρ σ).add (offDiagDist ρ σ)).add ((diagTraceDist σ τ).add (offDiagDist σ τ))) := by
    have s1 := rat_add_assoc (diagTraceDist ρ σ) (diagTraceDist σ τ) ((offDiagDist ρ σ).add (offDiagDist σ τ))
    have s2 := rat_add_congr (ratEq_refl (diagTraceDist ρ σ))
                 (ratEq_symm (rat_add_assoc (diagTraceDist σ τ) (offDiagDist ρ σ) (offDiagDist σ τ)))
    have s3 := rat_add_congr (ratEq_refl (diagTraceDist ρ σ))
                 (rat_add_congr (rat_add_comm (diagTraceDist σ τ) (offDiagDist ρ σ)) (ratEq_refl (offDiagDist σ τ)))
    have s4 := rat_add_congr (ratEq_refl (diagTraceDist ρ σ))
                 (rat_add_assoc (offDiagDist ρ σ) (diagTraceDist σ τ) (offDiagDist σ τ))
    have s5 := ratEq_symm (rat_add_assoc (diagTraceDist ρ σ) (offDiagDist ρ σ) ((diagTraceDist σ τ).add (offDiagDist σ τ)))
    exact ratEq_trans s1 (ratEq_trans s2 (ratEq_trans s3 (ratEq_trans s4 s5)))
  exact NonNegRat.le_trans hsum (ratEq_le hrearr)

/-- **Theorem 4 (`cq_post_processing_non_expansive`):**
    Classical-quantum / Kraus stochastic post-processing cannot increase trace distance:
      `Δ(ℰ(ρ), ℰ(σ)) ≤ Δ(ρ, σ)`. -/
theorem cq_post_processing_non_expansive {d : Nat} (ch : KrausChannel d)
    (ρ σ : DensityState d) :
    traceDist (ch.apply ρ) (ch.apply σ) ≤ traceDist ρ σ := by
  unfold traceDist
  apply minRat_mono
  have hoff : offDiagDist (ch.apply ρ) (ch.apply σ) = NonNegRat.zero :=
    offDiagDist_zero_of_diag _ _ (fun _ _ => rfl) (fun _ _ => rfl)
  rw [hoff]
  have hdiag : diagTraceDist (ch.apply ρ) (ch.apply σ) ≤ diagTraceDist ρ σ := by
    unfold diagTraceDist
    apply half_le_half
    have hpoint : ∀ i : Fin d,
        absDiff ((ch.apply ρ).probs i) ((ch.apply σ).probs i) ≤
        sumList (ch.ops.map (fun K => sumFin (fun j => (K.weight i j).mul (absDiff (ρ.probs j) (σ.probs j))))) := by
      intro i
      unfold KrausChannel.apply
      dsimp only
      have h1 := absDiff_sumList_map_le ch.ops
        (fun K => sumFin (fun j => (K.weight i j).mul (ρ.probs j)))
        (fun K => sumFin (fun j => (K.weight i j).mul (σ.probs j)))
      have h2 := sumList_le_map ch.ops
        (fun K => absDiff (sumFin (fun j => (K.weight i j).mul (ρ.probs j)))
                          (sumFin (fun j => (K.weight i j).mul (σ.probs j))))
        (fun K => sumFin (fun j => (K.weight i j).mul (absDiff (ρ.probs j) (σ.probs j))))
        (fun K => NonNegRat.le_trans
          (absDiff_sumFin_le _ _)
          (sumFin_le_sumFin (fun j => absDiff_mul_left_le (K.weight i j) (ρ.probs j) (σ.probs j))))
      exact NonNegRat.le_trans h1 h2
    have hsum := sumFin_le_sumFin hpoint
    have s1 := sumFin_sumList_swap ch.ops
      (fun K i => sumFin (fun j => (K.weight i j).mul (absDiff (ρ.probs j) (σ.probs j))))
    have s2 := sumList_ratEq_map ch.ops
      (fun K => sumFin (fun i => sumFin (fun j => (K.weight i j).mul (absDiff (ρ.probs j) (σ.probs j)))))
      (fun K => sumFin (fun j => (sumFin (fun i => K.weight i j)).mul (absDiff (ρ.probs j) (σ.probs j))))
      (fun K => ratEq_trans
        (sumFin_swap (fun i j => (K.weight i j).mul (absDiff (ρ.probs j) (σ.probs j))))
        (sumFin_ratEq (fun j => ratEq_symm (sumFin_mul_right (fun i => K.weight i j) (absDiff (ρ.probs j) (σ.probs j))))))
    have s3 := ratEq_symm (sumFin_sumList_swap ch.ops
      (fun K j => (sumFin (fun i => K.weight i j)).mul (absDiff (ρ.probs j) (σ.probs j))))
    have s4 := sumFin_ratEq (fun j =>
      ratEq_trans
        (ratEq_symm (sumList_mul_right_map ch.ops
          (fun K => sumFin (fun i => K.weight i j)) (absDiff (ρ.probs j) (σ.probs j))))
        (ratEq_trans
          (rat_mul_congr (ch.tracePreserving j) (ratEq_refl _))
          (rat_one_mul _)))
    exact NonNegRat.le_trans hsum (ratEq_le (ratEq_trans s1 (ratEq_trans s2 (ratEq_trans s3 s4))))
  exact NonNegRat.le_trans (ratEq_le (rat_add_zero _))
    (NonNegRat.le_trans hdiag (rat_le_add_right _ _))

/-!
## 4. Concrete Finite-Key BB84 Composable QKD Security Bound
-/

/-- Concrete finite-key BB84 QKD composable security witness combining:
    - Correctness / error-correction leakage error `epsCorr`,
    - Privacy-amplification smoothing + leftover-hash error `epsSec` (`epsPA + 2 * epsSmooth`),
    - Real protocol c-q state `rhoReal`, error-corrected intermediate state `rhoCorr`,
      and ideal uniform-independent key state `rhoIdeal`. -/
structure BB84ComposableWitness (d : Nat) where
  rhoReal   : DensityState d
  rhoCorr   : DensityState d
  rhoIdeal  : DensityState d
  epsCorr   : NonNegRat
  epsPA     : NonNegRat
  epsSmooth : NonNegRat
  hCorr     : traceDist rhoReal rhoCorr ≤ epsCorr
  hSec      : traceDist rhoCorr rhoIdeal ≤ epsPA.add ((NonNegRat.ofNat 2).mul epsSmooth)

/-- Secrecy parameter `ε_sec = ε_PA + 2 · ε_smooth` of finite-key BB84 privacy amplification. -/
def BB84ComposableWitness.epsSec {d : Nat} (w : BB84ComposableWitness d) : NonNegRat :=
  w.epsPA.add ((NonNegRat.ofNat 2).mul w.epsSmooth)

/-- **Theorem 5 (`bb84_composable_trace_dist_bound`):**
    Finite-key BB84 composable security bound:
      `Δ(ρ_real, ρ_ideal) ≤ ε_corr + ε_sec`
    and for EVERY downstream cryptographic protocol / distinguisher channel `ch : KrausChannel d`:
      `Δ(ℰ(ρ_real), ℰ(ρ_ideal)) ≤ ε_corr + ε_sec`. -/
theorem bb84_composable_trace_dist_bound {d : Nat} (w : BB84ComposableWitness d) :
    traceDist w.rhoReal w.rhoIdeal ≤ w.epsCorr.add w.epsSec ∧
    ∀ ch : KrausChannel d,
      traceDist (ch.apply w.rhoReal) (ch.apply w.rhoIdeal) ≤ w.epsCorr.add w.epsSec := by
  have hBase : traceDist w.rhoReal w.rhoIdeal ≤ w.epsCorr.add w.epsSec :=
    NonNegRat.le_trans
      (traceDist_triangle w.rhoReal w.rhoCorr w.rhoIdeal)
      (NonNegRat.add_le_add w.hCorr w.hSec)
  refine ⟨hBase, fun ch => ?_⟩
  exact NonNegRat.le_trans (cq_post_processing_non_expansive ch w.rhoReal w.rhoIdeal) hBase

/-!
## 5. Pure-State & CQ Gentle Measurement + Layer-2 QROM O2H Discharge
    (ZERO Custom Axioms, ZERO `sorry`)
-/

/-- Exact squared Euclidean norm `‖u‖₂² = ∑ᵢ uᵢ²` of an `IntRat` state vector. -/
def vecNormSq {d : Nat} (u : Fin d → IntRat) : NonNegRat :=
  sumFin (fun i => (u i).sq)

/-- Exact squared Euclidean distance `‖u - v‖₂² = ∑ᵢ (uᵢ - vᵢ)²`. -/
def vecDistSq {d : Nat} (u v : Fin d → IntRat) : NonNegRat :=
  sumFin (fun i => ((u i).sub (v i)).sq)

/-- Normalized pure quantum state vector `|ψ⟩ ∈ ℚ^d` with `‖ψ‖₂² = 1`. -/
structure PureState (d : Nat) where
  amp        : Fin d → IntRat
  normalized : ratEq (vecNormSq amp) NonNegRat.one

/-- Density operator `|ψ⟩⟨ψ|` induced by a normalized pure state `|ψ⟩ ∈ ℚ^d`,
    retaining BOTH diagonal measurement probabilities `ψᵢ²` AND off-diagonal quantum
    coherences `ψᵢ ψⱼ` (`i ≠ j`). -/
def densityOfPure {d : Nat} (ψ : PureState d) : DensityState d where
  probs i     := (ψ.amp i).sq
  offDiag i j := if i = j then IntRat.zero else (ψ.amp i).mul (ψ.amp j)

theorem densityOfPure_normalized {d : Nat} (ψ : PureState d) :
    IsNormalized (densityOfPure ψ) :=
  ψ.normalized

/-- Exact squared quantum trace distance between two normalized pure states `|u⟩, |v⟩`:
    `D_Q(|u⟩⟨u|, |v⟩⟨v|)² = (1/2) ‖|u⟩⟨u| - |v⟩⟨v|‖_F² = (1/2) ∑_{i,j} (uᵢ uⱼ - vᵢ vⱼ)²`. -/
def pureQuantumTraceDistSq {d : Nat} (u v : PureState d) : NonNegRat :=
  half (sumFin (fun i => sumFin (fun j =>
    (((u.amp i).mul (u.amp j)).sub ((v.amp i).mul (v.amp j))).sq)))

/-- Concrete 4-dimensional uniform superposition pure state `|+⟩ = (1/2, 1/2, 1/2, 1/2)`. -/
def purePlus4 : PureState 4 where
  amp _ := ⟨1, 2, by decide⟩
  normalized := by unfold ratEq; decide

/-- Concrete 4-dimensional orthogonal pure state `|ψ_⊥⟩ = (1/2, -1/2, 1/2, -1/2)`.
    Shares identical computational-basis probabilities `(1/4, 1/4, 1/4, 1/4)` with `purePlus4`,
    yet has inner product `⟨+|ψ_⊥⟩ = 0` and true quantum trace distance `1`. -/
def pureOrth4 : PureState 4 where
  amp i := if i.val % 2 = 0 then ⟨1, 2, by decide⟩ else ⟨-1, 2, by decide⟩
  normalized := by unfold ratEq; decide

/-- **Non-Triviality Witness (`orthogonal_pure_states_traceDist_one`, fixes `R2-LEAN-09`):**
    The orthogonal pure states `purePlus4` and `pureOrth4` have exact trace distance `1`
    (both under `traceDist` and under `pureQuantumTraceDistSq`), NOT `0`. -/
theorem orthogonal_pure_states_traceDist_one :
    traceDist (densityOfPure purePlus4) (densityOfPure pureOrth4) = NonNegRat.one ∧
    ratEq (pureQuantumTraceDistSq purePlus4 pureOrth4) NonNegRat.one := by
  constructor
  · decide
  · unfold ratEq; decide

/-- **Pure-State Diagonal Trace-Distance / Euclidean-Distance Bound (`pure_state_traceDist_sq_le_vecDistSq`):**
    For any two normalized pure quantum states `|u⟩, |v⟩`, their computational-basis
    diagonal trace distance satisfies `Δ_diag(ρ_u, ρ_v)² ≤ ‖u - v‖₂²`.
    Proved constructively from `sumFin_cauchy_schwarz` and `(uᵢ + vᵢ)² ≤ 2(uᵢ² + vᵢ²)`. -/
theorem pure_state_traceDist_sq_le_vecDistSq {d : Nat} (u v : PureState d) :
    (diagTraceDist (densityOfPure u) (densityOfPure v)).mul
      (diagTraceDist (densityOfPure u) (densityOfPure v)) ≤
    vecDistSq u.amp v.amp := by
  let S := sumFin (fun i => absDiff ((u.amp i).sq) ((v.amp i).sq))
  -- Step 1: `S ≤ ∑ |u_i - v_i| · |u_i + v_i|`
  have hS : S ≤ sumFin (fun i => ((u.amp i).sub (v.amp i)).abs.mul ((u.amp i).add (v.amp i)).abs) :=
    sumFin_le_sumFin (fun i => IntRat.absDiff_sq_le_mul (u.amp i) (v.amp i))
  -- Step 2: Square and apply exact rational Cauchy–Schwarz
  have hS2 : S.mul S ≤
      (vecDistSq u.amp v.amp).mul (sumFin (fun i => ((u.amp i).add (v.amp i)).sq)) := by
    have hsq := rat_mul_le_mul hS hS
    have hCS := sumFin_cauchy_schwarz
      (fun i => ((u.amp i).sub (v.amp i)).abs)
      (fun i => ((u.amp i).add (v.amp i)).abs)
    exact NonNegRat.le_trans hsq hCS
  -- Step 3: `∑ (u_i + v_i)² ≤ 2 * (‖u‖² + ‖v‖²) = 4`
  have hSumAdd : sumFin (fun i => ((u.amp i).add (v.amp i)).sq) ≤ NonNegRat.ofNat 4 := by
    have h1 : sumFin (fun i => ((u.amp i).add (v.amp i)).sq) ≤
              sumFin (fun i => (NonNegRat.ofNat 2).mul (((u.amp i).sq).add ((v.amp i).sq))) :=
      sumFin_le_sumFin (fun i => IntRat.sq_add_le_two_sq_add (u.amp i) (v.amp i))
    have h2 := ratEq_symm (sumFin_mul_left (NonNegRat.ofNat 2)
      (fun i => ((u.amp i).sq).add ((v.amp i).sq)))
    have h3 := rat_mul_congr (ratEq_refl (NonNegRat.ofNat 2))
      (ratEq_trans (sumFin_add (fun i => (u.amp i).sq) (fun i => (v.amp i).sq))
        (rat_add_congr u.normalized v.normalized))
    have h4 : ratEq ((NonNegRat.ofNat 2).mul (NonNegRat.one.add NonNegRat.one))
                    (NonNegRat.ofNat 4) := by
      unfold ratEq NonNegRat.mul NonNegRat.add NonNegRat.one NonNegRat.ofNat
      simp
    exact NonNegRat.le_trans h1 (ratEq_le (ratEq_trans h2 (ratEq_trans h3 h4)))
  -- Step 4: `4 · Δ² = S² ≤ vecDistSq * 4`, cancel `4`
  have h4Delta :
      (NonNegRat.ofNat 4).mul ((diagTraceDist (densityOfPure u) (densityOfPure v)).mul
                               (diagTraceDist (densityOfPure u) (densityOfPure v))) ≤
      (NonNegRat.ofNat 4).mul (vecDistSq u.amp v.amp) := by
    unfold diagTraceDist
    have hEqL := four_mul_half_sq S
    have hR := NonNegRat.le_trans hS2 (rat_mul_le_mul (NonNegRat.le_refl _) hSumAdd)
    have hComm := rat_mul_comm (vecDistSq u.amp v.amp) (NonNegRat.ofNat 4)
    exact NonNegRat.le_trans (ratEq_le hEqL) (NonNegRat.le_trans hR (ratEq_le hComm))
  change (4 * ((diagTraceDist (densityOfPure u) (densityOfPure v)).mul
               (diagTraceDist (densityOfPure u) (densityOfPure v))).num) *
           (1 * (vecDistSq u.amp v.amp).den) ≤
         (4 * (vecDistSq u.amp v.amp).num) *
           (1 * ((diagTraceDist (densityOfPure u) (densityOfPure v)).mul
                 (diagTraceDist (densityOfPure u) (densityOfPure v))).den) at h4Delta
  change ((diagTraceDist (densityOfPure u) (densityOfPure v)).mul
          (diagTraceDist (densityOfPure u) (densityOfPure v))).num *
           (vecDistSq u.amp v.amp).den ≤
         (vecDistSq u.amp v.amp).num *
           ((diagTraceDist (densityOfPure u) (densityOfPure v)).mul
            (diagTraceDist (densityOfPure u) (densityOfPure v))).den
  have hscaled :
      (((diagTraceDist (densityOfPure u) (densityOfPure v)).mul
        (diagTraceDist (densityOfPure u) (densityOfPure v))).num * (vecDistSq u.amp v.amp).den) * 4 ≤
      ((vecDistSq u.amp v.amp).num *
        ((diagTraceDist (densityOfPure u) (densityOfPure v)).mul
         (diagTraceDist (densityOfPure u) (densityOfPure v))).den) * 4 := by
    simp only [Nat.one_mul] at h4Delta
    have hL : (((diagTraceDist (densityOfPure u) (densityOfPure v)).mul
                (diagTraceDist (densityOfPure u) (densityOfPure v))).num * (vecDistSq u.amp v.amp).den) * 4 =
              4 * ((diagTraceDist (densityOfPure u) (densityOfPure v)).mul
                   (diagTraceDist (densityOfPure u) (densityOfPure v))).num * (vecDistSq u.amp v.amp).den := by
      ac_rfl
    have hR : ((vecDistSq u.amp v.amp).num *
                ((diagTraceDist (densityOfPure u) (densityOfPure v)).mul
                 (diagTraceDist (densityOfPure u) (densityOfPure v))).den) * 4 =
              4 * (vecDistSq u.amp v.amp).num *
                ((diagTraceDist (densityOfPure u) (densityOfPure v)).mul
                 (diagTraceDist (densityOfPure u) (densityOfPure v))).den := by
      ac_rfl
    rw [hL, hR]
    exact h4Delta
  exact rat_le_of_mul_le_mul_right hscaled (by decide : 0 < 4)

/-- Probability mass of a density state `ρ` on a subset predicate `inS : Fin d → Bool`. -/
def subsetMass {d : Nat} (inS : Fin d → Bool) (ρ : DensityState d) : NonNegRat :=
  sumFin (fun i => if inS i then ρ.probs i else NonNegRat.zero)

/-- **Pure-State Gentle Measurement Lemma (`pure_state_gentle_measurement_sq`):**
    If two normalized pure states `|u⟩, |v⟩` agree outside a reprogrammed subset `S`
    (`∀ i, inS i = false → u i = v i`), then with query weight `p_S = ∑_{i ∈ S} uᵢ²`:
      `Δ_diag(ρ_u, ρ_v)² ≤ 4 · p_S`.
    Proved with ZERO custom axioms and ZERO `sorry`! -/
theorem pure_state_gentle_measurement_sq {d : Nat} (inS : Fin d → Bool)
    (u v : PureState d) (hAgree : ∀ i : Fin d, inS i = false → u.amp i = v.amp i) :
    (diagTraceDist (densityOfPure u) (densityOfPure v)).mul
      (diagTraceDist (densityOfPure u) (densityOfPure v)) ≤
    (NonNegRat.ofNat 4).mul (subsetMass inS (densityOfPure u)) := by
  have h1 := pure_state_traceDist_sq_le_vecDistSq u v
  -- Equal outside-S mass implies equal inside-S mass: `mass_S(v) = mass_S(u)`
  have hOutEq :
      sumFin (fun i => if inS i then NonNegRat.zero else (u.amp i).sq) =
      sumFin (fun i => if inS i then NonNegRat.zero else (v.amp i).sq) := by
    apply sumFin_congr
    intro i
    cases hpi : inS i with
    | true => rfl
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hAgree i hpi]
  have hMassEq : ratEq (subsetMass inS (densityOfPure v)) (subsetMass inS (densityOfPure u)) := by
    apply rat_add_cancel_right (c := sumFin (fun i => if inS i then NonNegRat.zero else (u.amp i).sq))
    have hU := ratEq_trans (ratEq_symm (sumFin_split inS (fun i => (u.amp i).sq))) u.normalized
    have hV := ratEq_trans (ratEq_symm (sumFin_split inS (fun i => (v.amp i).sq))) v.normalized
    rw [← hOutEq] at hV
    exact ratEq_trans hV (ratEq_symm hU)
  -- Bound `vecDistSq u v ≤ 2 * (mass_S u + mass_S v) = 4 * mass_S u`
  have hDist : vecDistSq u.amp v.amp ≤
      (NonNegRat.ofNat 4).mul (subsetMass inS (densityOfPure u)) := by
    have hpt : ∀ i : Fin d,
        ((u.amp i).sub (v.amp i)).sq ≤
        (NonNegRat.ofNat 2).mul
          ((if inS i then (u.amp i).sq else NonNegRat.zero).add
           (if inS i then (v.amp i).sq else NonNegRat.zero)) := by
      intro i
      cases hpi : inS i with
      | true =>
          simp only [↓reduceIte]
          exact IntRat.sq_sub_le_two_sq_add (u.amp i) (v.amp i)
      | false =>
          rw [hAgree i hpi]
          have hz : ((v.amp i).sub (v.amp i)).sq.num = 0 := by
            unfold IntRat.sq IntRat.abs IntRat.sub IntRat.add IntRat.neg NonNegRat.mul
            dsimp only
            have hcancel : (v.amp i).num * Int.ofNat (v.amp i).den +
                           -(v.amp i).num * Int.ofNat (v.amp i).den = 0 := by
              rw [Int.neg_mul]; omega
            rw [hcancel]
            rfl
          change ((v.amp i).sub (v.amp i)).sq.num * _ ≤ _
          rw [hz]
          simp
    have hS1 := sumFin_le_sumFin hpt
    have hS2 := ratEq_symm (sumFin_mul_left (NonNegRat.ofNat 2)
      (fun i => (if inS i then (u.amp i).sq else NonNegRat.zero).add
                (if inS i then (v.amp i).sq else NonNegRat.zero)))
    have hS3 := rat_mul_congr (ratEq_refl (NonNegRat.ofNat 2))
      (ratEq_trans
        (sumFin_add (fun i => if inS i then (u.amp i).sq else NonNegRat.zero)
                    (fun i => if inS i then (v.amp i).sq else NonNegRat.zero))
        (rat_add_congr (ratEq_refl _) hMassEq))
    have hS4 : ratEq
        ((NonNegRat.ofNat 2).mul ((subsetMass inS (densityOfPure u)).add
                                  (subsetMass inS (densityOfPure u))))
        ((NonNegRat.ofNat 4).mul (subsetMass inS (densityOfPure u))) := by
      let m := subsetMass inS (densityOfPure u)
      change (2 * (m.num * m.den + m.num * m.den)) * (1 * m.den) =
             (4 * m.num) * (1 * (m.den * m.den))
      simp only [Nat.one_mul]
      have hm : 2 * (m.num * m.den + m.num * m.den) * m.den = 4 * m.num * (m.den * m.den) := by
        rw [Nat.mul_add, Nat.add_mul]
        have h1 : 2 * (m.num * m.den) * m.den = (2 * m.num) * (m.den * m.den) := by ac_rfl
        have h24 : 2 * m.num + 2 * m.num = 4 * m.num := by omega
        rw [h1, ← Nat.add_mul, h24]
      exact hm
    exact NonNegRat.le_trans hS1 (ratEq_le (ratEq_trans hS2 (ratEq_trans hS3 hS4)))
  exact NonNegRat.le_trans h1 hDist

/-- **CQ / Diagonal Gentle Measurement Lemma (`cq_gentle_measurement_sq`):**
    If two normalized diagonal density states `ρ, σ` (`offDiag = 0`) agree outside `S`, then
    `Δ(ρ, σ) ≤ subsetMass inS ρ` and `Δ(ρ, σ)² ≤ 4 · subsetMass inS ρ`. -/
theorem cq_gentle_measurement_sq {d : Nat} (inS : Fin d → Bool)
    (ρ σ : DensityState d) (hρ : IsNormalized ρ) (hσ : IsNormalized σ)
    (hOffρ : ∀ i j, ρ.offDiag i j = IntRat.zero)
    (hOffσ : ∀ i j, σ.offDiag i j = IntRat.zero)
    (hAgree : ∀ i : Fin d, inS i = false → ρ.probs i = σ.probs i) :
    traceDist ρ σ ≤ subsetMass inS ρ ∧
    (traceDist ρ σ).mul (traceDist ρ σ) ≤ (NonNegRat.ofNat 4).mul (subsetMass inS ρ) := by
  have hOutEq :
      sumFin (fun i => if inS i then NonNegRat.zero else ρ.probs i) =
      sumFin (fun i => if inS i then NonNegRat.zero else σ.probs i) := by
    apply sumFin_congr
    intro i
    cases hpi : inS i with
    | true => rfl
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hAgree i hpi
  have hMassEq : ratEq (subsetMass inS σ) (subsetMass inS ρ) := by
    apply rat_add_cancel_right (c := sumFin (fun i => if inS i then NonNegRat.zero else ρ.probs i))
    have h1 := ratEq_trans (ratEq_symm (sumFin_split inS ρ.probs)) hρ
    have h2 := ratEq_trans (ratEq_symm (sumFin_split inS σ.probs)) hσ
    rw [← hOutEq] at h2
    exact ratEq_trans h2 (ratEq_symm h1)
  have hLin : traceDist ρ σ ≤ subsetMass inS ρ := by
    unfold traceDist
    rw [offDiagDist_zero_of_diag ρ σ hOffρ hOffσ]
    refine NonNegRat.le_trans (minRat_le_right NonNegRat.one _)
      (NonNegRat.le_trans (ratEq_le (rat_add_zero _)) ?_)
    unfold diagTraceDist
    have hpt : ∀ i : Fin d,
        absDiff (ρ.probs i) (σ.probs i) ≤
        (if inS i then ρ.probs i else NonNegRat.zero).add
        (if inS i then σ.probs i else NonNegRat.zero) := by
      intro i
      cases hpi : inS i with
      | true =>
          simp only [↓reduceIte]
          exact absDiff_le_add (ρ.probs i) (σ.probs i)
      | false =>
          rw [hAgree i hpi, absDiff_self]
          exact NonNegRat.zero_le _
    have hsum : sumFin (fun i => absDiff (ρ.probs i) (σ.probs i)) ≤
                (subsetMass inS ρ).add (subsetMass inS ρ) :=
      NonNegRat.le_trans (sumFin_le_sumFin hpt)
        (ratEq_le (ratEq_trans (sumFin_add _ _) (rat_add_congr (ratEq_refl _) hMassEq)))
    have hhalf := half_le_half hsum
    have h2m : ratEq (half ((subsetMass inS ρ).add (subsetMass inS ρ))) (subsetMass inS ρ) := by
      let m := subsetMass inS ρ
      have hdoub : ratEq (m.add m) ((NonNegRat.ofNat 2).mul m) := by
        change (m.num * m.den + m.num * m.den) * (1 * m.den) =
               (2 * m.num) * (m.den * m.den)
        simp only [Nat.one_mul]
        have hm : (m.num * m.den + m.num * m.den) * m.den = 2 * m.num * (m.den * m.den) := by
          rw [Nat.add_mul]
          have h1 : m.num * m.den * m.den = m.num * (m.den * m.den) := Nat.mul_assoc _ _ _
          have h12 : m.num + m.num = 2 * m.num := by omega
          rw [h1, ← Nat.add_mul, h12]
        exact hm
      have hh : ratEq ((NonNegRat.ofNat 2).mul (half (m.add m))) ((NonNegRat.ofNat 2).mul m) :=
        ratEq_trans (two_mul_half (m.add m)) hdoub
      unfold ratEq NonNegRat.mul NonNegRat.ofNat at hh
      dsimp only at hh
      unfold ratEq
      have hc : (half (m.add m)).num * m.den * 2 = m.num * (half (m.add m)).den * 2 := by
        simp only [Nat.one_mul] at hh
        have t1 : (half (m.add m)).num * m.den * 2 = 2 * (half (m.add m)).num * m.den := by ac_rfl
        have t2 : m.num * (half (m.add m)).den * 2 = 2 * m.num * (half (m.add m)).den := by ac_rfl
        rw [t1, t2]; exact hh
      exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hc
    exact NonNegRat.le_trans hhalf (ratEq_le h2m)
  refine ⟨hLin, ?_⟩
  have hMassLe1 : subsetMass inS ρ ≤ NonNegRat.one := by
    have hsplit := ratEq_le (sumFin_split inS ρ.probs)
    have hle := rat_le_add_right (subsetMass inS ρ)
      (sumFin (fun i => if inS i then NonNegRat.zero else ρ.probs i))
    exact NonNegRat.le_trans hle (NonNegRat.le_trans (ratEq_ge (sumFin_split inS ρ.probs)) (ratEq_le hρ))
  have hSq1 : (traceDist ρ σ).mul (traceDist ρ σ) ≤ (subsetMass inS ρ).mul NonNegRat.one :=
    rat_mul_le_mul hLin (NonNegRat.le_trans hLin hMassLe1)
  have hSq2 : (subsetMass inS ρ).mul NonNegRat.one ≤ (NonNegRat.ofNat 4).mul (subsetMass inS ρ) :=
    NonNegRat.le_trans (ratEq_le (rat_mul_one _))
      (NonNegRat.le_trans (ratEq_ge (rat_one_mul _))
        (rat_mul_le_mul (rat_ofNat_le (by decide : 1 ≤ 4)) (NonNegRat.le_refl _)))
  exact NonNegRat.le_trans hSq1 hSq2

/-- Telescoping triangle inequality across a chain of `steps + 1` density states. -/
theorem traceDist_chain_le_sum {d steps : Nat} (chain : Fin (steps + 1) → DensityState d) :
    traceDist (chain ⟨0, Nat.zero_lt_succ steps⟩) (chain ⟨steps, Nat.lt_succ_self steps⟩) ≤
    sumFin (fun t : Fin steps => traceDist (chain t.castSucc) (chain t.succ)) := by
  induction steps with
  | zero =>
      simp only [sumFin, traceDist_self]
      exact NonNegRat.le_refl _
  | succ k ih =>
      simp only [sumFin]
      have hhead := traceDist_triangle
        (chain ⟨0, Nat.zero_lt_succ (k + 1)⟩)
        (chain ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ k)⟩)
        (chain ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)
      have htail := ih (fun i => chain i.succ)
      exact NonNegRat.le_trans hhead (NonNegRat.add_le_add (NonNegRat.le_refl _) htail)

/-- Hybrid sequence of `steps + 1` finite-dimensional density states modeling a `steps`-transition
    QROM oracle reprogramming from `ρ_H = chain 0` to `ρ_H' = chain steps`, with per-step
    reprogrammed-set query weight `stepFindProb t` obeying the Gentle-Measurement bound
    `Δ(chain t, chain (t + 1))² ≤ 4 · stepFindProb t`. -/
structure DensityO2hChain (d steps : Nat) where
  chain        : Fin (steps + 1) → DensityState d
  stepFindProb : Fin steps → NonNegRat
  hGentle      : ∀ t : Fin steps,
    (traceDist (chain t.castSucc) (chain t.succ)).mul
      (traceDist (chain t.castSucc) (chain t.succ)) ≤
    (NonNegRat.ofNat 4).mul (stepFindProb t)

/-- Initial oracle-`H` output density state of an O2H chain. -/
def DensityO2hChain.rhoH {d steps : Nat} (c : DensityO2hChain d steps) : DensityState d :=
  c.chain ⟨0, Nat.zero_lt_succ steps⟩

/-- Reprogrammed oracle-`H'` output density state of an O2H chain. -/
def DensityO2hChain.rhoH' {d steps : Nat} (c : DensityO2hChain d steps) : DensityState d :=
  c.chain ⟨steps, Nat.lt_succ_self steps⟩

/-- Core Cauchy–Schwarz + Gentle-Measurement bound for any `steps`-transition `DensityO2hChain`:
    `Δ(ρ_H, ρ_H')² ≤ 4 · steps · ∑_t p_t`. -/
theorem o2h_chain_sq_bound {d steps : Nat} (c : DensityO2hChain d steps) :
    (traceDist c.rhoH c.rhoH').mul (traceDist c.rhoH c.rhoH') ≤
    (NonNegRat.ofNat (4 * steps)).mul (sumFin c.stepFindProb) := by
  have hTri := traceDist_chain_le_sum c.chain
  have hSq1 := rat_mul_le_mul hTri hTri
  have hCS := sumFin_sq_le_mul_sumFin_sq
    (fun t : Fin steps => traceDist (c.chain t.castSucc) (c.chain t.succ))
  have hGen :
      sumFin (fun t : Fin steps =>
        (traceDist (c.chain t.castSucc) (c.chain t.succ)).mul
          (traceDist (c.chain t.castSucc) (c.chain t.succ))) ≤
      (NonNegRat.ofNat 4).mul (sumFin c.stepFindProb) :=
    NonNegRat.le_trans
      (sumFin_le_sumFin c.hGentle)
      (ratEq_ge (sumFin_mul_left (NonNegRat.ofNat 4) c.stepFindProb))
  have hMul := rat_mul_le_mul (NonNegRat.le_refl (NonNegRat.ofNat steps)) hGen
  have hAssoc : ratEq
      ((NonNegRat.ofNat steps).mul ((NonNegRat.ofNat 4).mul (sumFin c.stepFindProb)))
      ((NonNegRat.ofNat (4 * steps)).mul (sumFin c.stepFindProb)) := by
    have s1 := ratEq_symm (rat_mul_assoc (NonNegRat.ofNat steps) (NonNegRat.ofNat 4) (sumFin c.stepFindProb))
    have s2 := rat_mul_congr
      (ratEq_trans (rat_mul_comm (NonNegRat.ofNat steps) (NonNegRat.ofNat 4)) (rat_ofNat_mul 4 steps))
      (ratEq_refl (sumFin c.stepFindProb))
    exact ratEq_trans s1 s2
  exact NonNegRat.le_trans hSq1 (NonNegRat.le_trans hCS (NonNegRat.le_trans hMul (ratEq_le hAssoc)))

/-- **Theorem 6a — Parameterized Semi-Classical O2H Chain Composition (`sc_o2h_density_sound`):**
    Given a `DensityO2hChain d (q + 1)` whose per-step gentle-measurement bounds `hGentle`
    and total find bound `sumFin c.stepFindProb ≤ pFind` are supplied by the caller:
      `Δ(ρ_q^H, ρ_q^{H'})² ≤ 4 · (q + 1) · P_find`.
    Proved by Cauchy–Schwarz + triangle inequality with **0 `sorry`** and **0 custom axioms**. -/
theorem sc_o2h_density_sound {d : Nat} (q : Nat)
    (c : DensityO2hChain d (q + 1)) (pFind : NonNegRat)
    (hFind : sumFin c.stepFindProb ≤ pFind) :
    (traceDist c.rhoH c.rhoH').mul (traceDist c.rhoH c.rhoH') ≤
    (NonNegRat.ofNat (4 * (q + 1))).mul pFind :=
  NonNegRat.le_trans
    (o2h_chain_sq_bound c)
    (rat_mul_le_mul (NonNegRat.le_refl _) hFind)

/-- **Theorem 6b — Parameterized Unruh O2H Chain Composition (`unruh_o2h_density_sound`):**
    Given a `DensityO2hChain d q` whose per-step gentle-measurement bounds `hGentle` and
    total query weight bound `∑_{t=0}^{q-1} p_t ≤ q · P_guess` are supplied by the caller:
      `Δ(ρ_q^H, ρ_q^{H'})² ≤ 4 · q² · P_guess`.
    Proved by Cauchy–Schwarz + triangle inequality with **0 `sorry`** and **0 custom axioms**. -/
theorem unruh_o2h_density_sound {d : Nat} (q : Nat)
    (c : DensityO2hChain d q) (pGuess : NonNegRat)
    (hGuess : sumFin c.stepFindProb ≤ (NonNegRat.ofNat q).mul pGuess) :
    (traceDist c.rhoH c.rhoH').mul (traceDist c.rhoH c.rhoH') ≤
    (NonNegRat.ofNat (4 * (q * q))).mul pGuess := by
  have h1 := o2h_chain_sq_bound c
  have h2 := rat_mul_le_mul (NonNegRat.le_refl (NonNegRat.ofNat (4 * q))) hGuess
  have h3 : ratEq
      ((NonNegRat.ofNat (4 * q)).mul ((NonNegRat.ofNat q).mul pGuess))
      ((NonNegRat.ofNat (4 * (q * q))).mul pGuess) := by
    have s1 := ratEq_symm (rat_mul_assoc (NonNegRat.ofNat (4 * q)) (NonNegRat.ofNat q) pGuess)
    have s2 := rat_mul_congr (rat_ofNat_mul (4 * q) q) (ratEq_refl pGuess)
    have hnat : 4 * q * q = 4 * (q * q) := Nat.mul_assoc 4 q q
    rw [hnat] at s2
    exact ratEq_trans s1 s2
  exact NonNegRat.le_trans h1 (NonNegRat.le_trans h2 (ratEq_le h3))

/-!
### End-to-End Axiom-Free Fujisaki–Okamoto KEM IND-CCA Discharge
-/

/-- QROM query budget and depth parameters for Layer-2 FO KEM discharge. -/
structure DensityFoParams where
  qH       : Nat
  qD       : Nat
  maxDepth : Nat
  hq       : qH ≥ 1
  deriving DecidableEq, Repr

/-- Exact rational Fujisaki–Okamoto (FO) implicit-rejection KEM IND-CCA advantage bound. -/
def foDensityBound (params : DensityFoParams)
    (owCpaAdv o2hUpper prfGap correctnessErr : NonNegRat) : NonNegRat :=
  (owCpaAdv.add o2hUpper).add
    (prfGap.add ((NonNegRat.ofNat (params.qH + params.maxDepth)).mul correctnessErr))

/-- Complete Layer-2 density-operator Fujisaki–Okamoto KEM IND-CCA reduction witness,
    discharging the O2H hop via `DensityO2hChain` with ZERO custom axioms. -/
structure DensityFoKemReduction (d : Nat) where
  params         : DensityFoParams
  owCpaAdv       : NonNegRat
  o2hChain       : DensityO2hChain d (params.qH + 1)
  pFind          : NonNegRat
  o2hUpper       : NonNegRat
  prfGap         : NonNegRat
  correctnessErr : NonNegRat
  indCcaAdv      : NonNegRat
  hSumFind       : sumFin o2hChain.stepFindProb ≤ pFind
  hFindToOwCpa   : pFind ≤ owCpaAdv
  hO2hUpper      : traceDist o2hChain.rhoH o2hChain.rhoH' ≤ o2hUpper
  hTriangle      :
    indCcaAdv ≤
      (owCpaAdv.add (traceDist o2hChain.rhoH o2hChain.rhoH')).add
        (prfGap.add ((NonNegRat.ofNat (params.qH + params.maxDepth)).mul correctnessErr))

/-- **Theorem 6c (`fo_kem_cca_density_discharge`):**
    Parameterized Fujisaki–Okamoto KEM IND-CCA algebraic bound composition over
    `DensityO2hChain` — given a caller-supplied `DensityFoKemReduction` discharging
    `hSumFind`, `hFindToOwCpa`, `hO2hUpper`, and `hTriangle`, combines them with
    `sc_o2h_density_sound` using **0 `sorry`** and **0 custom axioms**. -/
theorem fo_kem_cca_density_discharge {d : Nat} (red : DensityFoKemReduction d) :
    red.indCcaAdv ≤
      foDensityBound red.params red.owCpaAdv red.o2hUpper red.prfGap red.correctnessErr ∧
    (traceDist red.o2hChain.rhoH red.o2hChain.rhoH').mul
      (traceDist red.o2hChain.rhoH red.o2hChain.rhoH') ≤
      (NonNegRat.ofNat (4 * (red.params.qH + 1))).mul red.owCpaAdv := by
  constructor
  · unfold foDensityBound
    have hLeft := NonNegRat.add_le_add (NonNegRat.le_refl red.owCpaAdv) red.hO2hUpper
    have hSum := NonNegRat.add_le_add hLeft
      (NonNegRat.le_refl (red.prfGap.add ((NonNegRat.ofNat (red.params.qH + red.params.maxDepth)).mul red.correctnessErr)))
    exact NonNegRat.le_trans red.hTriangle hSum
  · have hSc := sc_o2h_density_sound red.params.qH red.o2hChain red.pFind red.hSumFind
    have hMono := rat_mul_le_mul
      (NonNegRat.le_refl (NonNegRat.ofNat (4 * (red.params.qH + 1)))) red.hFindToOwCpa
    exact NonNegRat.le_trans hSc hMono

end ProofOven.DensitySem
