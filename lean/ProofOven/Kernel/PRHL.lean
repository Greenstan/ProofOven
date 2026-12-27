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

end ProofOven.Kernel
