/-
  ProofOven.Kernel.PRHL
  Pure-Init, zero-`sorry` pRHL coupling combinators over `FinSPMF` discrete
  sub-distributions: `Coupling`, `prhl_refl`, `prhl_symm`, `prhl_trans`,
  `prhl_seq`, `prhl_bijection`, `prhl_identical_until_bad`, `prhl_frame`.
  Tier-A kernel leaf module (zero Mathlib imports, zero `sorry`).
-/

import ProofOven.Kernel.StatePkg

namespace ProofOven.Kernel

namespace FinSPMF

/-- Unnormalized expectation of a `Nat`-valued observable over a weighted support list. -/
def expectList {α : Type} : List (α × Nat) → (α → Nat) → Nat
  | [], _ => 0
  | (a, w) :: xs, f => w * f a + expectList xs f

/-- Unnormalized expectation of `f` under `μ : FinSPMF α`. -/
def expect {α : Type} (μ : FinSPMF α) (f : α → Nat) : Nat :=
  expectList μ.support f

/-- Unnormalized event weight of a boolean predicate `P` under `μ : FinSPMF α`. -/
def weight {α : Type} (μ : FinSPMF α) (P : α → Bool) : Nat :=
  μ.expect (fun a => if P a then 1 else 0)

theorem expectList_append {α : Type} (xs ys : List (α × Nat)) (f : α → Nat) :
    expectList (xs ++ ys) f = expectList xs f + expectList ys f := by
  induction xs with
  | nil => simp [expectList]
  | cons p rest ih =>
      cases p with
      | mk a w =>
          simp [expectList, ih, Nat.add_assoc]

theorem expectList_mono {α : Type} (xs : List (α × Nat)) (f g : α → Nat)
    (h : ∀ a, f a ≤ g a) :
    expectList xs f ≤ expectList xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons p rest ih =>
      cases p with
      | mk a w =>
          simp only [expectList]
          exact Nat.add_le_add (Nat.mul_le_mul_left w (h a)) ih

theorem expectList_congr_mem {α : Type} (xs : List (α × Nat)) (f g : α → Nat)
    (h : ∀ p, p ∈ xs → f p.1 = g p.1) :
    expectList xs f = expectList xs g := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
      cases p with
      | mk a w =>
          simp only [expectList]
          have hhead : f a = g a := h (a, w) (List.Mem.head rest)
          have htail : expectList rest f = expectList rest g :=
            ih (fun q hq => h q (List.Mem.tail (a, w) hq))
          rw [hhead, htail]

theorem expectList_add {α : Type} (xs : List (α × Nat)) (f g : α → Nat) :
    expectList xs (fun a => f a + g a) = expectList xs f + expectList xs g := by
  induction xs with
  | nil => simp [expectList]
  | cons p rest ih =>
      cases p with
      | mk a w =>
          simp only [expectList, Nat.mul_add, ih]
          omega

theorem expectList_map {α β : Type} (xs : List (α × Nat)) (φ : α → β) (g : β → Nat) :
    expectList (xs.map (fun p => (φ p.1, p.2))) g = expectList xs (fun a => g (φ a)) := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
      cases p with
      | mk a w =>
          simp [expectList, ih]

theorem expectList_scale {α : Type} (xs : List (α × Nat)) (c : Nat) (f : α → Nat) :
    expectList (xs.map (fun p => (p.1, c * p.2))) f = c * expectList xs f := by
  induction xs with
  | nil => simp [expectList]
  | cons p rest ih =>
      cases p with
      | mk a w =>
          simp only [List.map, expectList, ih, Nat.mul_add, Nat.mul_assoc]

theorem expectList_flatMap_bind {α β : Type} (xs : List (α × Nat))
    (k : α → FinSPMF β) (f : β → Nat) :
    expectList (xs.flatMap (fun p => (k p.1).support.map (fun q => (q.1, p.2 * q.2)))) f =
      expectList xs (fun a => (k a).expect f) := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
      cases p with
      | mk a w =>
          simp only [List.flatMap_cons, expectList_append, expectList_scale, expectList, ih, expect]

theorem expect_map {α β : Type} (φ : α → β) (μ : FinSPMF α) (g : β → Nat) :
    (μ.map φ).expect g = μ.expect (fun a => g (φ a)) :=
  expectList_map μ.support φ g

theorem expect_bindUniform {α β : Type} (D : Nat) (hD : 0 < D)
    (μ : FinSPMF α) (k : α → FinSPMF β) (hk : ∀ a, (k a).denom ≤ D) (f : β → Nat) :
    (bindUniform D hD μ k hk).expect f = μ.expect (fun a => (k a).expect f) :=
  expectList_flatMap_bind μ.support k f

theorem expectList_mul_right {α : Type} (xs : List (α × Nat)) (f : α → Nat) (c : Nat) :
    expectList xs (fun a => f a * c) = expectList xs f * c := by
  induction xs with
  | nil => simp [expectList]
  | cons p rest ih =>
      cases p with
      | mk a w =>
          simp only [expectList, ih, Nat.add_mul, Nat.mul_assoc]

theorem expectList_flatMap_bindScaled {α β : Type} (xs : List (α × Nat))
    (k : α → FinSPMF β) (D : Nat) (f : β → Nat) :
    expectList
        (xs.flatMap (fun p => (k p.1).support.map (fun q => (q.1, p.2 * (q.2 * (D / (k p.1).denom)))))) f =
      expectList xs (fun a => (k a).expect f * (D / (k a).denom)) := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
      cases p with
      | mk a w =>
          simp only [List.flatMap_cons, expectList_append, expectList, ih]
          have hrew :
              (k a).support.map (fun q => (q.1, w * (q.2 * (D / (k a).denom)))) =
              (k a).support.map (fun q => (q.1, (w * (D / (k a).denom)) * q.2)) := by
            apply List.map_congr_left
            intro q _
            simp only [Prod.mk.injEq, true_and]
            rw [Nat.mul_comm q.2 (D / (k a).denom), ← Nat.mul_assoc]
          rw [hrew, expectList_scale]
          simp only [expect]
          congr 1
          ac_rfl

theorem expect_bind {α β : Type} (μ : FinSPMF α) (k : α → FinSPMF β) (f : β → Nat) :
    (μ.bind k).expect f =
      μ.expect (fun a => (k a).expect f * (prodDenoms μ.support k / (k a).denom)) :=
  expectList_flatMap_bindScaled μ.support k (prodDenoms μ.support k) f

end FinSPMF

/-- Relational composition `R₁ ; R₂`. -/
def RelComp {α β γ : Type} (R₁ : α → β → Prop) (R₂ : β → γ → Prop) (a : α) (c : γ) : Prop :=
  ∃ b, R₁ a b ∧ R₂ b c

/-- Quantitative Kantorovich-Rubinstein / Strassen pRHL coupling over `FinSPMF`:
    two sub-distributions `μ, ν` are `R`-coupled iff every pair of `Nat`-valued
    observables bounded pointwise on `R` satisfies the corresponding scaled
    expectation inequality in both directions. -/
structure Coupling {α β : Type} (R : α → β → Prop) (μ : FinSPMF α) (ν : FinSPMF β) : Prop where
  expect_le :
    ∀ (f : α → Nat) (g : β → Nat),
      (∀ a b, R a b → f a ≤ g b) →
      μ.expect f * ν.denom ≤ ν.expect g * μ.denom
  expect_ge :
    ∀ (f : α → Nat) (g : β → Nat),
      (∀ a b, R a b → g b ≤ f a) →
      ν.expect g * μ.denom ≤ μ.expect f * ν.denom

/-- Helper: maximum of `f a` over support elements `(a, _) ∈ xs` satisfying `P a`. -/
private def maxOverSupport {α : Type} (xs : List (α × Nat)) (P : α → Prop)
    [DecidablePred P] (f : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | (a, _) :: rest =>
      let tailMax := maxOverSupport rest P f
      if P a then Nat.max (f a) tailMax else tailMax

private theorem le_maxOverSupport {α : Type} (xs : List (α × Nat)) (P : α → Prop)
    [DecidablePred P] (f : α → Nat) (p : α × Nat) (hmem : p ∈ xs) (hp : P p.1) :
    f p.1 ≤ maxOverSupport xs P f := by
  induction xs with
  | nil => cases hmem
  | cons q rest ih =>
      cases q with
      | mk a w =>
          simp only [maxOverSupport]
          cases hmem with
          | head =>
              simp only [hp, ↓reduceIte]
              exact Nat.le_max_left _ _
          | tail _ htail =>
              have hle := ih htail
              by_cases hpa : P a
              · simp only [hpa, ↓reduceIte]
                exact Nat.le_trans hle (Nat.le_max_right _ _)
              · simp only [hpa, ↓reduceIte]
                exact hle

private theorem maxOverSupport_le {α : Type} (xs : List (α × Nat)) (P : α → Prop)
    [DecidablePred P] (f : α → Nat) (B : Nat)
    (hB : ∀ p, p ∈ xs → P p.1 → f p.1 ≤ B) :
    maxOverSupport xs P f ≤ B := by
  induction xs with
  | nil => exact Nat.zero_le B
  | cons q rest ih =>
      cases q with
      | mk a w =>
          simp only [maxOverSupport]
          have htail : maxOverSupport rest P f ≤ B :=
            ih (fun p hp hpp => hB p (List.Mem.tail (a, w) hp) hpp)
          by_cases hpa : P a
          · simp only [hpa, ↓reduceIte]
            have hhead : f a ≤ B := hB (a, w) (List.Mem.head rest) hpa
            exact Nat.max_le.mpr ⟨hhead, htail⟩
          · simp only [hpa, ↓reduceIte]
            exact htail

/-- Reflexivity of pRHL coupling (`Eq`-coupling on identical distributions). -/
theorem prhl_refl {α : Type} (μ : FinSPMF α) : Coupling Eq μ μ where
  expect_le := fun f g h =>
    Nat.mul_le_mul_right μ.denom (FinSPMF.expectList_mono μ.support f g (fun a => h a a rfl))
  expect_ge := fun f g h =>
    Nat.mul_le_mul_right μ.denom (FinSPMF.expectList_mono μ.support g f (fun a => h a a rfl))

/-- Symmetry of pRHL coupling. -/
theorem prhl_symm {α β : Type} {R : α → β → Prop} {μ : FinSPMF α} {ν : FinSPMF β}
    (h : Coupling R μ ν) :
    Coupling (fun b a => R a b) ν μ where
  expect_le := fun g f hgf => h.expect_ge f g (fun a b hab => hgf b a hab)
  expect_ge := fun g f hfg => h.expect_le f g (fun a b hab => hfg b a hab)

private theorem le_of_mul_le_mul_right {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b :=
  Nat.le_of_not_lt fun hlt => Nat.not_lt_of_ge h (Nat.mul_lt_mul_of_pos_right hlt hc)

/-- Transitivity of pRHL coupling along relational composition `RelComp R₁ R₂`. -/
theorem prhl_trans {α β γ : Type}
    {R₁ : α → β → Prop} {R₂ : β → γ → Prop}
    {μ : FinSPMF α} {ν : FinSPMF β} {ξ : FinSPMF γ}
    (h₁ : Coupling R₁ μ ν) (h₂ : Coupling R₂ ν ξ) :
    Coupling (RelComp R₁ R₂) μ ξ := by
  classical
  refine ⟨?_, ?_⟩
  · intro f h hfh
    let f' : α → Nat := fun a => if ∃ w, (a, w) ∈ μ.support then f a else 0
    let g  : β → Nat := fun b => maxOverSupport μ.support (fun a => R₁ a b) f
    have hf_eq : μ.expect f = μ.expect f' :=
      FinSPMF.expectList_congr_mem μ.support f f' (fun p hp => by
        have hex : ∃ w, (p.1, w) ∈ μ.support := ⟨p.2, hp⟩
        simp [f', hex])
    have hfg : ∀ a b, R₁ a b → f' a ≤ g b := by
      intro a b hab
      by_cases hex : ∃ w, (a, w) ∈ μ.support
      · rcases hex with ⟨w, hw⟩
        have hex' : ∃ w, (a, w) ∈ μ.support := ⟨w, hw⟩
        have hval : f' a = f a := by simp [f', hex']
        rw [hval]
        exact le_maxOverSupport μ.support (fun a => R₁ a b) f (a, w) hw hab
      · simp [f', hex]
    have hgh : ∀ b c, R₂ b c → g b ≤ h c := by
      intro b c hbc
      exact maxOverSupport_le μ.support (fun a => R₁ a b) f (h c) (fun p _ hab =>
        hfh p.1 c ⟨b, hab, hbc⟩)
    have step1 : μ.expect f * ν.denom ≤ ν.expect g * μ.denom := by
      rw [hf_eq]
      exact h₁.expect_le f' g hfg
    have step2 : ν.expect g * ξ.denom ≤ ξ.expect h * ν.denom :=
      h₂.expect_le g h hgh
    have hmul1 : μ.expect f * ν.denom * ξ.denom ≤ ν.expect g * μ.denom * ξ.denom :=
      Nat.mul_le_mul_right ξ.denom step1
    have hmul2 : ν.expect g * ξ.denom * μ.denom ≤ ξ.expect h * ν.denom * μ.denom :=
      Nat.mul_le_mul_right μ.denom step2
    have hchain : μ.expect f * ξ.denom * ν.denom ≤ ξ.expect h * μ.denom * ν.denom := by
      calc μ.expect f * ξ.denom * ν.denom
          = μ.expect f * ν.denom * ξ.denom := by rw [Nat.mul_right_comm]
        _ ≤ ν.expect g * μ.denom * ξ.denom := hmul1
        _ = ν.expect g * ξ.denom * μ.denom := by rw [Nat.mul_right_comm]
        _ ≤ ξ.expect h * ν.denom * μ.denom := hmul2
        _ = ξ.expect h * μ.denom * ν.denom := by rw [Nat.mul_right_comm]
    exact le_of_mul_le_mul_right hchain ν.denomPos
  · intro f h hhf
    let h' : γ → Nat := fun c => if ∃ w, (c, w) ∈ ξ.support then h c else 0
    let g  : β → Nat := fun b => maxOverSupport ξ.support (fun c => R₂ b c) h
    have hh_eq : ξ.expect h = ξ.expect h' :=
      FinSPMF.expectList_congr_mem ξ.support h h' (fun p hp => by
        have hex : ∃ w, (p.1, w) ∈ ξ.support := ⟨p.2, hp⟩
        simp [h', hex])
    have hhg : ∀ b c, R₂ b c → h' c ≤ g b := by
      intro b c hbc
      by_cases hex : ∃ w, (c, w) ∈ ξ.support
      · rcases hex with ⟨w, hw⟩
        have hex' : ∃ w, (c, w) ∈ ξ.support := ⟨w, hw⟩
        have hval : h' c = h c := by simp [h', hex']
        rw [hval]
        exact le_maxOverSupport ξ.support (fun c => R₂ b c) h (c, w) hw hbc
      · simp [h', hex]
    have hgf : ∀ a b, R₁ a b → g b ≤ f a := by
      intro a b hab
      exact maxOverSupport_le ξ.support (fun c => R₂ b c) h (f a) (fun p _ hbc =>
        hhf a p.1 ⟨b, hab, hbc⟩)
    have step1 : ξ.expect h * ν.denom ≤ ν.expect g * ξ.denom := by
      rw [hh_eq]
      exact h₂.expect_ge g h' hhg
    have step2 : ν.expect g * μ.denom ≤ μ.expect f * ν.denom :=
      h₁.expect_ge f g hgf
    have hmul1 : ξ.expect h * ν.denom * μ.denom ≤ ν.expect g * ξ.denom * μ.denom :=
      Nat.mul_le_mul_right μ.denom step1
    have hmul2 : ν.expect g * μ.denom * ξ.denom ≤ μ.expect f * ν.denom * ξ.denom :=
      Nat.mul_le_mul_right ξ.denom step2
    have hchain : ξ.expect h * μ.denom * ν.denom ≤ μ.expect f * ξ.denom * ν.denom := by
      calc ξ.expect h * μ.denom * ν.denom
          = ξ.expect h * ν.denom * μ.denom := by rw [Nat.mul_right_comm]
        _ ≤ ν.expect g * ξ.denom * μ.denom := hmul1
        _ = ν.expect g * μ.denom * ξ.denom := by rw [Nat.mul_right_comm]
        _ ≤ μ.expect f * ν.denom * ξ.denom := hmul2
        _ = μ.expect f * ξ.denom * ν.denom := by rw [Nat.mul_right_comm]
    exact le_of_mul_le_mul_right hchain ν.denomPos

/-- Sequential composition (bind rule) for pRHL couplings over uniform-denominator continuations. -/
theorem prhl_seq {α₁ α₂ β₁ β₂ : Type}
    {R : α₁ → α₂ → Prop} {S : β₁ → β₂ → Prop}
    {D : Nat} (hD : 0 < D)
    {μ₁ : FinSPMF α₁} {μ₂ : FinSPMF α₂}
    {k₁ : α₁ → FinSPMF β₁} {k₂ : α₂ → FinSPMF β₂}
    (hμ : Coupling R μ₁ μ₂)
    (hk₁ : ∀ a₁, (k₁ a₁).denom = D)
    (hk₂ : ∀ a₂, (k₂ a₂).denom = D)
    (hk : ∀ a₁ a₂, R a₁ a₂ → Coupling S (k₁ a₁) (k₂ a₂)) :
    Coupling S
      (FinSPMF.bindUniform D hD μ₁ k₁ (fun a => Nat.le_of_eq (hk₁ a)))
      (FinSPMF.bindUniform D hD μ₂ k₂ (fun a => Nat.le_of_eq (hk₂ a))) := by
  refine ⟨?_, ?_⟩
  · intro f g hfg
    rw [FinSPMF.expect_bindUniform, FinSPMF.expect_bindUniform]
    simp only [FinSPMF.bindUniform]
    have hstep : ∀ a₁ a₂, R a₁ a₂ → (k₁ a₁).expect f ≤ (k₂ a₂).expect g := by
      intro a₁ a₂ hr
      have hle := (hk a₁ a₂ hr).expect_le f g hfg
      rw [hk₁ a₁, hk₂ a₂] at hle
      exact le_of_mul_le_mul_right hle hD
    have houter := hμ.expect_le (fun a₁ => (k₁ a₁).expect f) (fun a₂ => (k₂ a₂).expect g) hstep
    calc μ₁.expect (fun a₁ => (k₁ a₁).expect f) * (μ₂.denom * D)
        = μ₁.expect (fun a₁ => (k₁ a₁).expect f) * μ₂.denom * D := by rw [Nat.mul_assoc]
      _ ≤ μ₂.expect (fun a₂ => (k₂ a₂).expect g) * μ₁.denom * D := Nat.mul_le_mul_right D houter
      _ = μ₂.expect (fun a₂ => (k₂ a₂).expect g) * (μ₁.denom * D) := by rw [Nat.mul_assoc]
  · intro f g hgf
    rw [FinSPMF.expect_bindUniform, FinSPMF.expect_bindUniform]
    simp only [FinSPMF.bindUniform]
    have hstep : ∀ a₁ a₂, R a₁ a₂ → (k₂ a₂).expect g ≤ (k₁ a₁).expect f := by
      intro a₁ a₂ hr
      have hge := (hk a₁ a₂ hr).expect_ge f g hgf
      rw [hk₁ a₁, hk₂ a₂] at hge
      exact le_of_mul_le_mul_right hge hD
    have houter := hμ.expect_ge (fun a₁ => (k₁ a₁).expect f) (fun a₂ => (k₂ a₂).expect g) hstep
    calc μ₂.expect (fun a₂ => (k₂ a₂).expect g) * (μ₁.denom * D)
        = μ₂.expect (fun a₂ => (k₂ a₂).expect g) * μ₁.denom * D := by rw [Nat.mul_assoc]
      _ ≤ μ₁.expect (fun a₁ => (k₁ a₁).expect f) * μ₂.denom * D := Nat.mul_le_mul_right D houter
      _ = μ₁.expect (fun a₁ => (k₁ a₁).expect f) * (μ₂.denom * D) := by rw [Nat.mul_assoc]

/-- Heterogeneous-denominator sequential composition (general monadic bind rule) for pRHL couplings:
    continuations `k₁` and `k₂` may return distributions with arbitrary positive denominators,
    scaled cleanly to the common denominators `prodDenoms μ₁.support k₁` and `prodDenoms μ₂.support k₂`. -/
theorem prhl_seq_het {α₁ α₂ β₁ β₂ : Type}
    {R : α₁ → α₂ → Prop} {S : β₁ → β₂ → Prop}
    {μ₁ : FinSPMF α₁} {μ₂ : FinSPMF α₂}
    {k₁ : α₁ → FinSPMF β₁} {k₂ : α₂ → FinSPMF β₂}
    (hμ : Coupling R μ₁ μ₂)
    (hk : ∀ a₁ a₂, R a₁ a₂ → Coupling S (k₁ a₁) (k₂ a₂)) :
    Coupling S (FinSPMF.bind μ₁ k₁) (FinSPMF.bind μ₂ k₂) := by
  classical
  let D₁ := FinSPMF.prodDenoms μ₁.support k₁
  let D₂ := FinSPMF.prodDenoms μ₂.support k₂
  refine ⟨?_, ?_⟩
  · intro f g hfg
    let F : α₁ → Nat := fun a₁ =>
      if ∃ w, (a₁, w) ∈ μ₁.support then (k₁ a₁).expect f * (D₁ / (k₁ a₁).denom) * D₂ else 0
    let G : α₂ → Nat := fun a₂ =>
      if ∃ w, (a₂, w) ∈ μ₂.support then (k₂ a₂).expect g * (D₂ / (k₂ a₂).denom) * D₁
      else maxOverSupport μ₁.support (fun a₁ => R a₁ a₂) F
    have hF_eq : μ₁.expect F = (FinSPMF.bind μ₁ k₁).expect f * D₂ := by
      rw [FinSPMF.expect_bind]
      unfold FinSPMF.expect
      rw [← FinSPMF.expectList_mul_right]
      exact FinSPMF.expectList_congr_mem μ₁.support F _ (fun p hp => by
        have hex : ∃ w, (p.1, w) ∈ μ₁.support := ⟨p.2, hp⟩
        simp [F, D₁, hex, FinSPMF.expect])
    have hG_eq : μ₂.expect G = (FinSPMF.bind μ₂ k₂).expect g * D₁ := by
      rw [FinSPMF.expect_bind]
      unfold FinSPMF.expect
      rw [← FinSPMF.expectList_mul_right]
      exact FinSPMF.expectList_congr_mem μ₂.support G _ (fun p hp => by
        have hex : ∃ w, (p.1, w) ∈ μ₂.support := ⟨p.2, hp⟩
        simp [G, D₂, hex, FinSPMF.expect])
    have hFG : ∀ a₁ a₂, R a₁ a₂ → F a₁ ≤ G a₂ := by
      intro a₁ a₂ hr
      by_cases h₁ : ∃ w, (a₁, w) ∈ μ₁.support
      · rcases h₁ with ⟨w₁, hw₁⟩
        have h₁' : ∃ w, (a₁, w) ∈ μ₁.support := ⟨w₁, hw₁⟩
        by_cases h₂ : ∃ w, (a₂, w) ∈ μ₂.support
        · rcases h₂ with ⟨w₂, hw₂⟩
          have h₂' : ∃ w, (a₂, w) ∈ μ₂.support := ⟨w₂, hw₂⟩
          simp only [F, G, h₁', h₂', ↓reduceIte]
          have hd₁ : (k₁ a₁).denom ∣ D₁ := FinSPMF.dvd_prodDenoms μ₁.support k₁ (a₁, w₁) hw₁
          have hd₂ : (k₂ a₂).denom ∣ D₂ := FinSPMF.dvd_prodDenoms μ₂.support k₂ (a₂, w₂) hw₂
          have hc₁ : (D₁ / (k₁ a₁).denom) * (k₁ a₁).denom = D₁ := Nat.div_mul_cancel hd₁
          have hc₂ : (D₂ / (k₂ a₂).denom) * (k₂ a₂).denom = D₂ := Nat.div_mul_cancel hd₂
          have hk_le : (k₁ a₁).expect f * (k₂ a₂).denom ≤ (k₂ a₂).expect g * (k₁ a₁).denom :=
            (hk a₁ a₂ hr).expect_le f g hfg
          have hpos : 0 < (k₁ a₁).denom * (k₂ a₂).denom :=
            Nat.mul_pos (k₁ a₁).denomPos (k₂ a₂).denomPos
          have hscaled :
              (k₁ a₁).expect f * (D₁ / (k₁ a₁).denom) * D₂ * ((k₁ a₁).denom * (k₂ a₂).denom) ≤
              (k₂ a₂).expect g * (D₂ / (k₂ a₂).denom) * D₁ * ((k₁ a₁).denom * (k₂ a₂).denom) := by
            have hlhs :
                (k₁ a₁).expect f * (D₁ / (k₁ a₁).denom) * D₂ * ((k₁ a₁).denom * (k₂ a₂).denom) =
                ((k₁ a₁).expect f * (k₂ a₂).denom) * (D₁ * D₂) := by
              calc (k₁ a₁).expect f * (D₁ / (k₁ a₁).denom) * D₂ * ((k₁ a₁).denom * (k₂ a₂).denom)
                  = ((k₁ a₁).expect f * (k₂ a₂).denom) * (((D₁ / (k₁ a₁).denom) * (k₁ a₁).denom) * D₂) := by
                      ac_rfl
                _ = ((k₁ a₁).expect f * (k₂ a₂).denom) * (D₁ * D₂) := by rw [hc₁]
            have hrhs :
                (k₂ a₂).expect g * (D₂ / (k₂ a₂).denom) * D₁ * ((k₁ a₁).denom * (k₂ a₂).denom) =
                ((k₂ a₂).expect g * (k₁ a₁).denom) * (D₁ * D₂) := by
              calc (k₂ a₂).expect g * (D₂ / (k₂ a₂).denom) * D₁ * ((k₁ a₁).denom * (k₂ a₂).denom)
                  = ((k₂ a₂).expect g * (k₁ a₁).denom) * (D₁ * ((D₂ / (k₂ a₂).denom) * (k₂ a₂).denom)) := by
                      ac_rfl
                _ = ((k₂ a₂).expect g * (k₁ a₁).denom) * (D₁ * D₂) := by rw [hc₂]
            rw [hlhs, hrhs]
            exact Nat.mul_le_mul_right (D₁ * D₂) hk_le
          exact le_of_mul_le_mul_right hscaled hpos
        · simp only [G, h₂, ↓reduceIte]
          exact le_maxOverSupport μ₁.support (fun a₁ => R a₁ a₂) F (a₁, w₁) hw₁ hr
      · simp only [F, h₁, ↓reduceIte]
        exact Nat.zero_le _
    have houter := hμ.expect_le F G hFG
    rw [hF_eq, hG_eq] at houter
    change (FinSPMF.bind μ₁ k₁).expect f * (μ₂.denom * D₂) ≤
      (FinSPMF.bind μ₂ k₂).expect g * (μ₁.denom * D₁)
    calc (FinSPMF.bind μ₁ k₁).expect f * (μ₂.denom * D₂)
        = (FinSPMF.bind μ₁ k₁).expect f * D₂ * μ₂.denom := by ac_rfl
      _ ≤ (FinSPMF.bind μ₂ k₂).expect g * D₁ * μ₁.denom := houter
      _ = (FinSPMF.bind μ₂ k₂).expect g * (μ₁.denom * D₁) := by ac_rfl
  · intro f g hgf
    let G : α₂ → Nat := fun a₂ =>
      if ∃ w, (a₂, w) ∈ μ₂.support then (k₂ a₂).expect g * (D₂ / (k₂ a₂).denom) * D₁ else 0
    let F : α₁ → Nat := fun a₁ =>
      if ∃ w, (a₁, w) ∈ μ₁.support then (k₁ a₁).expect f * (D₁ / (k₁ a₁).denom) * D₂
      else maxOverSupport μ₂.support (fun a₂ => R a₁ a₂) G
    have hF_eq : μ₁.expect F = (FinSPMF.bind μ₁ k₁).expect f * D₂ := by
      rw [FinSPMF.expect_bind]
      unfold FinSPMF.expect
      rw [← FinSPMF.expectList_mul_right]
      exact FinSPMF.expectList_congr_mem μ₁.support F _ (fun p hp => by
        have hex : ∃ w, (p.1, w) ∈ μ₁.support := ⟨p.2, hp⟩
        simp [F, D₁, hex, FinSPMF.expect])
    have hG_eq : μ₂.expect G = (FinSPMF.bind μ₂ k₂).expect g * D₁ := by
      rw [FinSPMF.expect_bind]
      unfold FinSPMF.expect
      rw [← FinSPMF.expectList_mul_right]
      exact FinSPMF.expectList_congr_mem μ₂.support G _ (fun p hp => by
        have hex : ∃ w, (p.1, w) ∈ μ₂.support := ⟨p.2, hp⟩
        simp [G, D₂, hex, FinSPMF.expect])
    have hGF : ∀ a₁ a₂, R a₁ a₂ → G a₂ ≤ F a₁ := by
      intro a₁ a₂ hr
      by_cases h₂ : ∃ w, (a₂, w) ∈ μ₂.support
      · rcases h₂ with ⟨w₂, hw₂⟩
        have h₂' : ∃ w, (a₂, w) ∈ μ₂.support := ⟨w₂, hw₂⟩
        by_cases h₁ : ∃ w, (a₁, w) ∈ μ₁.support
        · rcases h₁ with ⟨w₁, hw₁⟩
          have h₁' : ∃ w, (a₁, w) ∈ μ₁.support := ⟨w₁, hw₁⟩
          simp only [F, G, h₁', h₂', ↓reduceIte]
          have hd₁ : (k₁ a₁).denom ∣ D₁ := FinSPMF.dvd_prodDenoms μ₁.support k₁ (a₁, w₁) hw₁
          have hd₂ : (k₂ a₂).denom ∣ D₂ := FinSPMF.dvd_prodDenoms μ₂.support k₂ (a₂, w₂) hw₂
          have hc₁ : (D₁ / (k₁ a₁).denom) * (k₁ a₁).denom = D₁ := Nat.div_mul_cancel hd₁
          have hc₂ : (D₂ / (k₂ a₂).denom) * (k₂ a₂).denom = D₂ := Nat.div_mul_cancel hd₂
          have hk_ge : (k₂ a₂).expect g * (k₁ a₁).denom ≤ (k₁ a₁).expect f * (k₂ a₂).denom :=
            (hk a₁ a₂ hr).expect_ge f g hgf
          have hpos : 0 < (k₁ a₁).denom * (k₂ a₂).denom :=
            Nat.mul_pos (k₁ a₁).denomPos (k₂ a₂).denomPos
          have hscaled :
              (k₂ a₂).expect g * (D₂ / (k₂ a₂).denom) * D₁ * ((k₁ a₁).denom * (k₂ a₂).denom) ≤
              (k₁ a₁).expect f * (D₁ / (k₁ a₁).denom) * D₂ * ((k₁ a₁).denom * (k₂ a₂).denom) := by
            have hlhs :
                (k₂ a₂).expect g * (D₂ / (k₂ a₂).denom) * D₁ * ((k₁ a₁).denom * (k₂ a₂).denom) =
                ((k₂ a₂).expect g * (k₁ a₁).denom) * (D₁ * D₂) := by
              calc (k₂ a₂).expect g * (D₂ / (k₂ a₂).denom) * D₁ * ((k₁ a₁).denom * (k₂ a₂).denom)
                  = ((k₂ a₂).expect g * (k₁ a₁).denom) * (D₁ * ((D₂ / (k₂ a₂).denom) * (k₂ a₂).denom)) := by
                      ac_rfl
                _ = ((k₂ a₂).expect g * (k₁ a₁).denom) * (D₁ * D₂) := by rw [hc₂]
            have hrhs :
                (k₁ a₁).expect f * (D₁ / (k₁ a₁).denom) * D₂ * ((k₁ a₁).denom * (k₂ a₂).denom) =
                ((k₁ a₁).expect f * (k₂ a₂).denom) * (D₁ * D₂) := by
              calc (k₁ a₁).expect f * (D₁ / (k₁ a₁).denom) * D₂ * ((k₁ a₁).denom * (k₂ a₂).denom)
                  = ((k₁ a₁).expect f * (k₂ a₂).denom) * (((D₁ / (k₁ a₁).denom) * (k₁ a₁).denom) * D₂) := by
                      ac_rfl
                _ = ((k₁ a₁).expect f * (k₂ a₂).denom) * (D₁ * D₂) := by rw [hc₁]
            rw [hlhs, hrhs]
            exact Nat.mul_le_mul_right (D₁ * D₂) hk_ge
          exact le_of_mul_le_mul_right hscaled hpos
        · simp only [F, h₁, ↓reduceIte]
          exact le_maxOverSupport μ₂.support (fun a₂ => R a₁ a₂) G (a₂, w₂) hw₂ hr
      · simp only [G, h₂, ↓reduceIte]
        exact Nat.zero_le _
    have houter := hμ.expect_ge F G hGF
    rw [hF_eq, hG_eq] at houter
    change (FinSPMF.bind μ₂ k₂).expect g * (μ₁.denom * D₁) ≤
      (FinSPMF.bind μ₁ k₁).expect f * (μ₂.denom * D₂)
    calc (FinSPMF.bind μ₂ k₂).expect g * (μ₁.denom * D₁)
        = (FinSPMF.bind μ₂ k₂).expect g * D₁ * μ₁.denom := by ac_rfl
      _ ≤ (FinSPMF.bind μ₁ k₁).expect f * D₂ * μ₂.denom := houter
      _ = (FinSPMF.bind μ₁ k₁).expect f * (μ₂.denom * D₂) := by ac_rfl

/-- Bijection / reparameterization rule: pushing `μ` through any bijection `φ`
    yields an exact graph coupling `(a, φ a)`. -/
theorem prhl_bijection {α β : Type} (μ : FinSPMF α)
    (φ : α → β) (ψ : β → α)
    (_hleft : ∀ a, ψ (φ a) = a) (_hright : ∀ b, φ (ψ b) = b) :
    Coupling (fun a b => b = φ a) μ (μ.map φ) where
  expect_le := fun f g h => by
    rw [FinSPMF.expect_map]
    exact Nat.mul_le_mul_right μ.denom (FinSPMF.expectList_mono μ.support f (fun a => g (φ a))
      (fun a => h a (φ a) rfl))
  expect_ge := fun f g h => by
    rw [FinSPMF.expect_map]
    exact Nat.mul_le_mul_right μ.denom (FinSPMF.expectList_mono μ.support (fun a => g (φ a)) f
      (fun a => h a (φ a) rfl))

/-- Fundamental Lemma of Game-Playing (Identical-Until-Bad):
    if `μ` and `ν` assign identical probability mass to every non-bad outcome in `E`,
    then their difference in event probability `Pr[E]` is bounded by `Pr[bad]`. -/
theorem prhl_identical_until_bad {α : Type}
    (μ ν : FinSPMF α) (bad E : α → Bool)
    (h_id : μ.expect (fun a => if bad a then 0 else if E a then 1 else 0) * ν.denom =
            ν.expect (fun a => if bad a then 0 else if E a then 1 else 0) * μ.denom) :
    μ.weight E * ν.denom ≤ ν.weight E * μ.denom + μ.weight bad * ν.denom ∧
    ν.weight E * μ.denom ≤ μ.weight E * ν.denom + ν.weight bad * μ.denom := by
  have hpoint_up : ∀ a,
      (if E a then 1 else 0) ≤
      (if bad a then 0 else if E a then 1 else 0) + (if bad a then 1 else 0) := by
    intro a; cases bad a <;> cases E a <;> decide
  have hpoint_lo : ∀ a,
      (if bad a then 0 else if E a then 1 else 0) ≤ (if E a then 1 else 0) := by
    intro a; cases bad a <;> cases E a <;> decide
  constructor
  · have h1 : μ.weight E ≤
        μ.expect (fun a => if bad a then 0 else if E a then 1 else 0) + μ.weight bad := by
      unfold FinSPMF.weight FinSPMF.expect
      rw [← FinSPMF.expectList_add]
      exact FinSPMF.expectList_mono μ.support _ _ hpoint_up
    have h2 : ν.expect (fun a => if bad a then 0 else if E a then 1 else 0) ≤ ν.weight E :=
      FinSPMF.expectList_mono ν.support _ _ hpoint_lo
    calc μ.weight E * ν.denom
        ≤ (μ.expect (fun a => if bad a then 0 else if E a then 1 else 0) + μ.weight bad) * ν.denom :=
            Nat.mul_le_mul_right ν.denom h1
      _ = μ.expect (fun a => if bad a then 0 else if E a then 1 else 0) * ν.denom +
          μ.weight bad * ν.denom := Nat.add_mul _ _ _
      _ = ν.expect (fun a => if bad a then 0 else if E a then 1 else 0) * μ.denom +
          μ.weight bad * ν.denom := by rw [h_id]
      _ ≤ ν.weight E * μ.denom + μ.weight bad * ν.denom :=
            Nat.add_le_add_right (Nat.mul_le_mul_right μ.denom h2) _
  · have h1 : ν.weight E ≤
        ν.expect (fun a => if bad a then 0 else if E a then 1 else 0) + ν.weight bad := by
      unfold FinSPMF.weight FinSPMF.expect
      rw [← FinSPMF.expectList_add]
      exact FinSPMF.expectList_mono ν.support _ _ hpoint_up
    have h2 : μ.expect (fun a => if bad a then 0 else if E a then 1 else 0) ≤ μ.weight E :=
      FinSPMF.expectList_mono μ.support _ _ hpoint_lo
    calc ν.weight E * μ.denom
        ≤ (ν.expect (fun a => if bad a then 0 else if E a then 1 else 0) + ν.weight bad) * μ.denom :=
            Nat.mul_le_mul_right μ.denom h1
      _ = ν.expect (fun a => if bad a then 0 else if E a then 1 else 0) * μ.denom +
          ν.weight bad * μ.denom := Nat.add_mul _ _ _
      _ = μ.expect (fun a => if bad a then 0 else if E a then 1 else 0) * ν.denom +
          ν.weight bad * μ.denom := by rw [← h_id]
      _ ≤ μ.weight E * ν.denom + ν.weight bad * μ.denom :=
            Nat.add_le_add_right (Nat.mul_le_mul_right ν.denom h2) _

/-- Frame rule: an untouched invariant state `s : σ` can be framed alongside any coupling `R`. -/
theorem prhl_frame {α β σ : Type} {R : α → β → Prop}
    {μ : FinSPMF α} {ν : FinSPMF β} (s : σ)
    (h : Coupling R μ ν) :
    Coupling (fun p q => R p.1 q.1 ∧ p.2 = q.2)
      (μ.map (fun a => (a, s))) (ν.map (fun b => (b, s))) where
  expect_le := fun f g hfg => by
    rw [FinSPMF.expect_map, FinSPMF.expect_map]
    exact h.expect_le (fun a => f (a, s)) (fun b => g (b, s)) (fun a b hr => hfg (a, s) (b, s) ⟨hr, rfl⟩)
  expect_ge := fun f g hgf => by
    rw [FinSPMF.expect_map, FinSPMF.expect_map]
    exact h.expect_ge (fun a => f (a, s)) (fun b => g (b, s)) (fun a b hr => hgf (a, s) (b, s) ⟨hr, rfl⟩)

/-!
## Clutch-Style Presampling Tapes (`PresampleTape`) & Out-of-Order RO Swaps
-/

namespace FinSPMF

theorem expectList_zero {α : Type} (xs : List (α × Nat)) :
    expectList xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
      cases p with
      | mk a w => simp [expectList, ih]

theorem expectList_mul_left {α : Type} (xs : List (α × Nat)) (c : Nat) (f : α → Nat) :
    expectList xs (fun a => c * f a) = c * expectList xs f := by
  induction xs with
  | nil => simp [expectList]
  | cons p rest ih =>
      cases p with
      | mk a w =>
          simp only [expectList, ih, Nat.mul_add]
          congr 1
          ac_rfl

/-- Fubini / double-expectation swap for finite discrete weighted supports. -/
theorem expectList_swap {α β : Type} (xs : List (α × Nat)) (ys : List (β × Nat))
    (h : α → β → Nat) :
    expectList xs (fun a => expectList ys (fun b => h a b)) =
    expectList ys (fun b => expectList xs (fun a => h a b)) := by
  induction xs with
  | nil =>
      simp only [expectList]
      exact (expectList_zero ys).symm
  | cons p rest ih =>
      cases p with
      | mk a w =>
          simp only [expectList, ih]
          rw [← expectList_mul_left ys w (fun b => h a b), ← expectList_add]

theorem expect_const_one {α : Type} (μ : FinSPMF α) :
    μ.expect (fun _ => 1) = μ.totalWeight := by
  unfold expect totalWeight
  induction μ.support with
  | nil => rfl
  | cons p rest ih =>
      cases p with
      | mk a w =>
          simp [expectList, supportWeight, ih]

end FinSPMF

/-- Clutch-style keyed presampling tape buffering eagerly drawn oracle outputs `(k, v)`
    so lazy-vs-eager Random Oracle and out-of-order sampling hops can be coupled cleanly. -/
structure PresampleTape (K V : Type) where
  entries : List (K × V)
  deriving DecidableEq, Repr

namespace PresampleTape

def empty {K V : Type} : PresampleTape K V := ⟨[]⟩

/-- Push a newly presampled binding `(k, v)` onto the front of the tape. -/
def push {K V : Type} (k : K) (v : V) (t : PresampleTape K V) : PresampleTape K V :=
  ⟨(k, v) :: t.entries⟩

/-- Consume (advance past) the head entry of the tape. -/
def advance {K V : Type} (t : PresampleTape K V) : PresampleTape K V :=
  match t.entries with
  | []        => ⟨[]⟩
  | _ :: rest => ⟨rest⟩

/-- Lookup the latest presampled value for key `k` on the tape. -/
def lookup {K V : Type} [DecidableEq K] (t : PresampleTape K V) (k : K) : Option V :=
  match t.entries.find? (fun p => decide (p.1 = k)) with
  | some (_, v) => some v
  | none        => none

/-- Reprogram the tape at key `k` to return value `v`. -/
def reprogram {K V : Type} (k : K) (v : V) (t : PresampleTape K V) : PresampleTape K V :=
  ⟨(k, v) :: t.entries⟩

/-- Observational tape equivalence: two presampling tapes return identical answers on all keys. -/
def tapeEquiv {K V : Type} [DecidableEq K] (t₁ t₂ : PresampleTape K V) : Prop :=
  ∀ k : K, t₁.lookup k = t₂.lookup k

theorem advance_push {K V : Type} (k : K) (v : V) (t : PresampleTape K V) :
    (t.push k v).advance = t := by
  cases t
  rfl

theorem lookup_push_eq {K V : Type} [DecidableEq K] (t : PresampleTape K V) (k : K) (v : V) :
    (t.push k v).lookup k = some v := by
  simp [lookup, push]

theorem lookup_push_ne {K V : Type} [DecidableEq K] (t : PresampleTape K V)
    (k k' : K) (v : V) (hne : k' ≠ k) :
    (t.push k' v).lookup k = t.lookup k := by
  simp [lookup, push, hne]

/-- Pushing two presampled entries at distinct keys `k₁ ≠ k₂` commutes up to `tapeEquiv`. -/
theorem push_comm_equiv {K V : Type} [DecidableEq K] (t : PresampleTape K V)
    (k₁ k₂ : K) (v₁ v₂ : V) (hne : k₁ ≠ k₂) :
    tapeEquiv ((t.push k₁ v₁).push k₂ v₂) ((t.push k₂ v₂).push k₁ v₁) := by
  intro k
  by_cases h1 : k = k₁
  · subst h1
    rw [lookup_push_ne _ k k₂ v₂ (Ne.symm hne), lookup_push_eq, lookup_push_eq]
  · by_cases h2 : k = k₂
    · subst h2
      rw [lookup_push_eq, lookup_push_ne _ k k₁ v₁ hne, lookup_push_eq]
    · rw [lookup_push_ne _ k k₂ v₂ (Ne.symm h2), lookup_push_ne _ k k₁ v₁ (Ne.symm h1),
          lookup_push_ne _ k k₁ v₁ (Ne.symm h1), lookup_push_ne _ k k₂ v₂ (Ne.symm h2)]

/-- Reprogramming a tape at key `k'` preserves lookups at every disjoint key `k ≠ k'`. -/
theorem reprogram_disjoint {K V : Type} [DecidableEq K] (t : PresampleTape K V)
    (k k' : K) (v' : V) (hne : k ≠ k') :
    (t.reprogram k' v').lookup k = t.lookup k :=
  lookup_push_ne t k k' v' (Ne.symm hne)

end PresampleTape

/-- Eagerly sample `(k₁, v₁) ~ μ₁` then `(k₂, v₂) ~ μ₂` onto presampling tape `t`. -/
def presampleTwo {K V : Type} (t : PresampleTape K V) (k₁ k₂ : K)
    (μ₁ μ₂ : FinSPMF V) : FinSPMF (PresampleTape K V) :=
  FinSPMF.bindUniform μ₂.denom μ₂.denomPos μ₁
    (fun v₁ => μ₂.map (fun v₂ => (t.push k₁ v₁).push k₂ v₂))
    (fun _ => Nat.le_refl μ₂.denom)

/-- Clutch presampling RO swap rule: presampling two independent oracle slots `(k₁, μ₁)` and
    `(k₂, μ₂)` at distinct keys `k₁ ≠ k₂` in either order yields `PresampleTape.tapeEquiv`-coupled
    distributions (covering lazy-vs-eager RO and out-of-order sampling hops). -/
theorem prhl_presample_ro_swap {K V : Type} [DecidableEq K]
    (t : PresampleTape K V) (k₁ k₂ : K) (hne : k₁ ≠ k₂)
    (μ₁ μ₂ : FinSPMF V) :
    Coupling PresampleTape.tapeEquiv
      (presampleTwo t k₁ k₂ μ₁ μ₂)
      (presampleTwo t k₂ k₁ μ₂ μ₁) := by
  refine ⟨?_, ?_⟩
  · intro f g hfg
    unfold presampleTwo
    rw [FinSPMF.expect_bindUniform, FinSPMF.expect_bindUniform]
    simp only [FinSPMF.bindUniform, FinSPMF.expect_map]
    have hdenom : μ₂.denom * μ₁.denom = μ₁.denom * μ₂.denom := Nat.mul_comm _ _
    rw [hdenom]
    apply Nat.mul_le_mul_right
    unfold FinSPMF.expect
    rw [FinSPMF.expectList_swap μ₂.support μ₁.support]
    refine FinSPMF.expectList_mono μ₁.support _ _ (fun v₁ => ?_)
    refine FinSPMF.expectList_mono μ₂.support _ _ (fun v₂ => ?_)
    exact hfg ((t.push k₁ v₁).push k₂ v₂) ((t.push k₂ v₂).push k₁ v₁)
      (PresampleTape.push_comm_equiv t k₁ k₂ v₁ v₂ hne)
  · intro f g hgf
    unfold presampleTwo
    rw [FinSPMF.expect_bindUniform, FinSPMF.expect_bindUniform]
    simp only [FinSPMF.bindUniform, FinSPMF.expect_map]
    have hdenom : μ₂.denom * μ₁.denom = μ₁.denom * μ₂.denom := Nat.mul_comm _ _
    rw [hdenom]
    apply Nat.mul_le_mul_right
    unfold FinSPMF.expect
    rw [FinSPMF.expectList_swap μ₂.support μ₁.support]
    refine FinSPMF.expectList_mono μ₁.support _ _ (fun v₁ => ?_)
    refine FinSPMF.expectList_mono μ₂.support _ _ (fun v₂ => ?_)
    exact hgf ((t.push k₁ v₁).push k₂ v₂) ((t.push k₂ v₂).push k₁ v₁)
      (PresampleTape.push_comm_equiv t k₁ k₂ v₁ v₂ hne)

/-- Clutch presampling disjoint reprogramming rule: reprogramming a presampling-tape
    distribution `μ` at key `k'` produces a coupling preserving all queries at keys `k ≠ k'`. -/
theorem prhl_presample_reprogram_disjoint {K V : Type} [DecidableEq K]
    (μ : FinSPMF (PresampleTape K V)) (k' : K) (v' : V) :
    Coupling (fun t₁ t₂ => ∀ k, k ≠ k' → t₁.lookup k = t₂.lookup k)
      μ (μ.map (PresampleTape.reprogram k' v')) where
  expect_le := fun f g hfg => by
    rw [FinSPMF.expect_map]
    apply Nat.mul_le_mul_right
    refine FinSPMF.expectList_mono μ.support _ _ (fun t => ?_)
    exact hfg t (t.reprogram k' v') (fun k hne => (PresampleTape.reprogram_disjoint t k k' v' hne).symm)
  expect_ge := fun f g hgf => by
    rw [FinSPMF.expect_map]
    apply Nat.mul_le_mul_right
    refine FinSPMF.expectList_mono μ.support _ _ (fun t => ?_)
    exact hgf t (t.reprogram k' v') (fun k hne => (PresampleTape.reprogram_disjoint t k k' v' hne).symm)

/-!
## Bounded / Coinductive Rejection Sampling & NIST FIPS 203 `SampleNTT` Termination
-/

/-- Discrete rejection sampler: draws uniformly from `pool`, returning elements that
    satisfy `accept` and retrying otherwise. Models NIST FIPS 203 `SampleNTT` cleanly
    in pure `Init`. -/
structure RejectSample (α : Type) where
  pool      : List α
  accept    : α → Bool
  poolPos   : 0 < pool.length
  acceptPos : 0 < (pool.filter accept).length

namespace RejectSample

def poolSize {α : Type} (rs : RejectSample α) : Nat :=
  rs.pool.length

def acceptSize {α : Type} (rs : RejectSample α) : Nat :=
  (rs.pool.filter rs.accept).length

def rejectSize {α : Type} (rs : RejectSample α) : Nat :=
  rs.poolSize - rs.acceptSize

theorem acceptSize_le_poolSize {α : Type} (rs : RejectSample α) :
    rs.acceptSize ≤ rs.poolSize :=
  List.length_filter_le rs.accept rs.pool

theorem acceptSize_add_rejectSize {α : Type} (rs : RejectSample α) :
    rs.acceptSize + rs.rejectSize = rs.poolSize :=
  Nat.add_sub_of_le rs.acceptSize_le_poolSize

theorem rejectSize_lt_poolSize {α : Type} (rs : RejectSample α) :
    rs.rejectSize < rs.poolSize := by
  have h1 := rs.acceptSize_add_rejectSize
  have h2 := rs.acceptPos
  unfold acceptSize at h1
  omega

/-- Target uniform distribution over the accepted subset `rs.pool.filter rs.accept`. -/
def uniformAccepted {α : Type} (rs : RejectSample α) : FinSPMF α :=
  FinSPMF.uniform (rs.pool.filter rs.accept) rs.acceptPos

/-- Single rejection-sampling step with continuation sub-distribution `next` on reject. -/
def step {α : Type} (rs : RejectSample α) (next : FinSPMF α) : FinSPMF α :=
  FinSPMF.bindUniform next.denom next.denomPos
    (FinSPMF.uniform rs.pool rs.poolPos)
    (fun x => if rs.accept x then (FinSPMF.pure x).scaleDenom next.denom next.denomPos else next)
    (fun x => by
      by_cases h : rs.accept x = true
      · simp only [h, ↓reduceIte, FinSPMF.scaleDenom, FinSPMF.pure, Nat.one_mul]
        exact Nat.le_refl _
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        exact Nat.le_refl _)

/-- Bounded `k`-trial rejection-sampling sub-distribution (approximating the coinductive
    unbounded rejection loop; missing mass is exact non-termination after `k` trials). -/
def run {α : Type} (rs : RejectSample α) : Nat → FinSPMF α
  | 0     => FinSPMF.abort
  | k + 1 => rs.step (rs.run k)

private theorem reject_step_list_expect {α : Type} (xs : List α) (acc : α → Bool)
    (d e : Nat) (f : α → Nat) :
    FinSPMF.expectList (xs.map (fun a => (a, 1)))
      (fun x => if acc x then d * f x else e) =
    FinSPMF.expectList ((xs.filter acc).map (fun a => (a, 1))) f * d +
      (xs.length - (xs.filter acc).length) * e := by
  induction xs with
  | nil => simp [FinSPMF.expectList]
  | cons x rest ih =>
      simp only [List.map_cons, FinSPMF.expectList, List.filter_cons, List.length_cons]
      have hle : (rest.filter acc).length ≤ rest.length := List.length_filter_le acc rest
      cases hacc : acc x with
      | true =>
          simp only [↓reduceIte, List.map_cons, FinSPMF.expectList, List.length_cons,
            Nat.one_mul, ih]
          have hsub : rest.length + 1 - ((rest.filter acc).length + 1) =
              rest.length - (rest.filter acc).length := by omega
          rw [hsub, Nat.add_mul, Nat.mul_comm (f x) d, Nat.add_assoc]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_mul, ih]
          have hsub : rest.length + 1 - (rest.filter acc).length =
              (rest.length - (rest.filter acc).length) + 1 := by omega
          rw [hsub, Nat.add_mul, Nat.one_mul]
          omega

/-- Exact expectation recurrence for one step of `RejectSample`. -/
theorem step_expect {α : Type} (rs : RejectSample α) (next : FinSPMF α) (f : α → Nat) :
    (rs.step next).expect f =
    rs.uniformAccepted.expect f * next.denom + rs.rejectSize * next.expect f := by
  unfold step uniformAccepted rejectSize poolSize acceptSize
  rw [FinSPMF.expect_bindUniform]
  unfold FinSPMF.expect
  dsimp only [FinSPMF.uniform]
  have hcongr :
      FinSPMF.expectList (rs.pool.map (fun a => (a, 1)))
        (fun a => FinSPMF.expectList
          (if rs.accept a = true then (FinSPMF.pure a).scaleDenom next.denom next.denomPos else next).support f) =
      FinSPMF.expectList (rs.pool.map (fun a => (a, 1)))
        (fun a => if rs.accept a = true then next.denom * f a else FinSPMF.expectList next.support f) := by
    apply FinSPMF.expectList_congr_mem
    intro p _
    by_cases h : rs.accept p.1 = true
    · simp [h, FinSPMF.scaleDenom, FinSPMF.pure, FinSPMF.expectList]
    · simp [h]
  rw [hcongr]
  exact reject_step_list_expect rs.pool rs.accept next.denom (FinSPMF.expectList next.support f) f

/-- Exact denominator growth: `(rs.run k).denom = rs.poolSize ^ k`. -/
theorem run_denom {α : Type} (rs : RejectSample α) (k : Nat) :
    (rs.run k).denom = rs.poolSize ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [run, step, FinSPMF.bindUniform, FinSPMF.uniform, ih, poolSize]
      rw [Nat.pow_succ, Nat.mul_comm]

/-- Exact total accepted weight recurrence for `rs.run (k + 1)`. -/
theorem run_totalWeight_succ {α : Type} (rs : RejectSample α) (k : Nat) :
    (rs.run (k + 1)).totalWeight =
    rs.acceptSize * (rs.run k).denom + rs.rejectSize * (rs.run k).totalWeight := by
  rw [← FinSPMF.expect_const_one, run, step_expect, FinSPMF.expect_const_one,
      FinSPMF.expect_const_one]
  simp only [uniformAccepted, FinSPMF.uniform, FinSPMF.totalWeight, supportWeight_map_ones,
    acceptSize]

/-- Exact non-termination (abort) probability mass after `k` trials equals `rejectSize ^ k`:
    `totalWeight (run k) + rejectSize ^ k = poolSize ^ k`. -/
theorem run_abort_mass {α : Type} (rs : RejectSample α) (k : Nat) :
    (rs.run k).totalWeight + rs.rejectSize ^ k = rs.poolSize ^ k := by
  induction k with
  | zero =>
      simp [run, FinSPMF.abort, FinSPMF.totalWeight, supportWeight]
  | succ k ih =>
      rw [run_totalWeight_succ, run_denom]
      have hsum : rs.acceptSize + rs.rejectSize = rs.poolSize := rs.acceptSize_add_rejectSize
      calc rs.acceptSize * rs.poolSize ^ k + rs.rejectSize * (rs.run k).totalWeight +
            rs.rejectSize ^ (k + 1)
          = rs.acceptSize * rs.poolSize ^ k +
            rs.rejectSize * ((rs.run k).totalWeight + rs.rejectSize ^ k) := by
              rw [Nat.pow_succ, Nat.mul_comm (rs.rejectSize ^ k) rs.rejectSize,
                  Nat.mul_add, Nat.add_assoc]
        _ = rs.acceptSize * rs.poolSize ^ k + rs.rejectSize * rs.poolSize ^ k := by rw [ih]
        _ = (rs.acceptSize + rs.rejectSize) * rs.poolSize ^ k := (Nat.add_mul _ _ _).symm
        _ = rs.poolSize * rs.poolSize ^ k := by rw [hsum]
        _ = rs.poolSize ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

end RejectSample

/-- Rejection-sampling one-step unrolling theorem (`reject_sample_unroll`):
    `rs.run (k + 1)` is `Eq`-coupled to `rs.step (rs.run k)` and satisfies the exact
    one-step expectation recurrence. -/
theorem reject_sample_unroll {α : Type} (rs : RejectSample α) (k : Nat) :
    Coupling Eq (rs.run (k + 1)) (rs.step (rs.run k)) ∧
    ∀ f : α → Nat,
      (rs.run (k + 1)).expect f =
        rs.uniformAccepted.expect f * (rs.run k).denom + rs.rejectSize * (rs.run k).expect f :=
  ⟨prhl_refl (rs.step (rs.run k)), fun f => rs.step_expect (rs.run k) f⟩

/-- Rejection-sampling conditional uniformity theorem (`reject_sample_accept_uniform`):
    for EVERY step bound `k` and observable `f`, conditioning `rs.run k` on acceptance
    yields the EXACT uniform distribution `rs.uniformAccepted` over accepted outcomes. -/
theorem reject_sample_accept_uniform {α : Type} (rs : RejectSample α) (k : Nat) (f : α → Nat) :
    (rs.run k).expect f * rs.acceptSize =
    (rs.run k).totalWeight * rs.uniformAccepted.expect f := by
  induction k with
  | zero =>
      simp [RejectSample.run, FinSPMF.abort, FinSPMF.expect, FinSPMF.expectList,
            FinSPMF.totalWeight, supportWeight]
  | succ k ih =>
      rw [rs.run_totalWeight_succ, RejectSample.run, rs.step_expect]
      calc (rs.uniformAccepted.expect f * (rs.run k).denom + rs.rejectSize * (rs.run k).expect f) *
            rs.acceptSize
          = rs.uniformAccepted.expect f * (rs.run k).denom * rs.acceptSize +
            rs.rejectSize * ((rs.run k).expect f * rs.acceptSize) := by
              rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
        _ = rs.uniformAccepted.expect f * (rs.run k).denom * rs.acceptSize +
            rs.rejectSize * ((rs.run k).totalWeight * rs.uniformAccepted.expect f) := by rw [ih]
        _ = (rs.acceptSize * (rs.run k).denom + rs.rejectSize * (rs.run k).totalWeight) *
            rs.uniformAccepted.expect f := by
              rw [Nat.add_mul]
              congr 1 <;> ac_rfl

/-- Elementary pure-`Init` Bernoulli growth bound: `(r + 1)^j * r ≥ r^j * (r + j)`. -/
private theorem bernoulli_mul_ge (r j : Nat) :
    r ^ j * (r + j) ≤ (r + 1) ^ j * r := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hcomm : r * j = j * r := Nat.mul_comm r j
      calc r ^ (j + 1) * (r + (j + 1))
          = r ^ j * (r * r + j * r + r) := by
              rw [Nat.pow_succ, Nat.mul_assoc]
              congr 1
              simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
              omega
        _ ≤ r ^ j * (r * r + j * r + r + j) :=
              Nat.mul_le_mul_left _ (Nat.le_add_right _ j)
        _ = (r + 1) * (r ^ j * (r + j)) := by
              calc r ^ j * (r * r + j * r + r + j)
                  = r ^ j * ((r + 1) * (r + j)) := by
                      congr 1
                      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
                      omega
                _ = (r + 1) * (r ^ j * (r + j)) := by ac_rfl
        _ ≤ (r + 1) * ((r + 1) ^ j * r) := Nat.mul_le_mul_left (r + 1) ih
        _ = (r + 1) ^ (j + 1) * r := by
              rw [Nat.pow_succ]
              ac_rfl

private theorem pow_le_pow_left {a b : Nat} (h : a ≤ b) (k : Nat) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_le_mul ih h

/-- Almost-sure termination bound for rejection sampling & NIST FIPS 203 `SampleNTT`
    (`q = 3329`, `N = 4096`, rejection probability `767 / 4096`):
    1. Exact abort mass after `k` trials is `rejectSize ^ k / poolSize ^ k`.
    2. For EVERY inverse error tolerance `invEps : Nat`, there exists `K : Nat` such that
       for all `k ≥ K`, `invEps * (denom - totalWeight) ≤ denom` (i.e. `Pr[abort] ≤ 1 / invEps`),
       establishing almost-sure termination `lim_{k→∞} Pr[terminate in ≤ k trials] = 1`. -/
theorem sample_ntt_almost_sure_bound {α : Type} (rs : RejectSample α) :
    (∀ k : Nat, (rs.run k).denom - (rs.run k).totalWeight = rs.rejectSize ^ k) ∧
    (∀ invEps : Nat, ∃ K : Nat, ∀ k : Nat, K ≤ k →
      invEps * ((rs.run k).denom - (rs.run k).totalWeight) ≤ (rs.run k).denom) := by
  have habort : ∀ k : Nat, (rs.run k).denom - (rs.run k).totalWeight = rs.rejectSize ^ k := by
    intro k
    rw [rs.run_denom]
    have h := rs.run_abort_mass k
    omega
  refine ⟨habort, ?_⟩
  intro invEps
  by_cases hr : rs.rejectSize = 0
  · refine ⟨1, ?_⟩
    intro k hk
    rw [habort k, hr, Nat.zero_pow (Nat.lt_of_lt_of_le Nat.zero_lt_one hk), Nat.mul_zero]
    exact Nat.zero_le _
  · have hrpos : 0 < rs.rejectSize := Nat.pos_of_ne_zero hr
    have hstep : rs.rejectSize + 1 ≤ rs.poolSize := rs.rejectSize_lt_poolSize
    refine ⟨invEps * rs.rejectSize, ?_⟩
    intro k hk
    rw [habort k, rs.run_denom]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hK_mul : invEps * rs.rejectSize ^ (invEps * rs.rejectSize) * rs.rejectSize ≤
        (rs.rejectSize + 1) ^ (invEps * rs.rejectSize) * rs.rejectSize := by
      have hb := bernoulli_mul_ge rs.rejectSize (invEps * rs.rejectSize)
      have hlin : invEps * rs.rejectSize ≤ rs.rejectSize + invEps * rs.rejectSize :=
        Nat.le_add_left _ _
      calc invEps * rs.rejectSize ^ (invEps * rs.rejectSize) * rs.rejectSize
          = rs.rejectSize ^ (invEps * rs.rejectSize) * (invEps * rs.rejectSize) := by ac_rfl
        _ ≤ rs.rejectSize ^ (invEps * rs.rejectSize) * (rs.rejectSize + invEps * rs.rejectSize) :=
            Nat.mul_le_mul_left _ hlin
        _ ≤ (rs.rejectSize + 1) ^ (invEps * rs.rejectSize) * rs.rejectSize := hb
    have hK : invEps * rs.rejectSize ^ (invEps * rs.rejectSize) ≤
        (rs.rejectSize + 1) ^ (invEps * rs.rejectSize) :=
      le_of_mul_le_mul_right hK_mul hrpos
    have hK_pool : invEps * rs.rejectSize ^ (invEps * rs.rejectSize) ≤
        rs.poolSize ^ (invEps * rs.rejectSize) :=
      Nat.le_trans hK (pow_le_pow_left hstep _)
    have hd_pow : rs.rejectSize ^ d ≤ rs.poolSize ^ d :=
      pow_le_pow_left (Nat.le_of_lt rs.rejectSize_lt_poolSize) d
    rw [Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc]
    exact Nat.mul_le_mul hK_pool hd_pow

/-- Concrete NIST FIPS 203 `SampleNTT` parameters (`q = 3329`, 12-bit pool `N = 4096`):
    exact acceptance rate `3329 / 4096` and rejection rate `767 / 4096`. -/
def fips203SampleNttRejectionRatio : Nat × Nat := (767, 4096)

theorem fips203_sample_ntt_params_valid :
    0 < 3329 ∧ 3329 < 4096 ∧ 4096 - 3329 = 767 := by
  decide

end ProofOven.Kernel
