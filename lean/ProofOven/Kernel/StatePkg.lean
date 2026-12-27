/-
  ProofOven.Kernel.StatePkg
  Reactive Stateful Packages (SSP), Cost-Graded Free Monad (`GradedComp`),
  Sequential/Parallel Composition, and `SSP_Realizes` / `Sim_Secure` core definitions.
  Tier-A kernel leaf module (zero Mathlib imports, zero `sorry`).
-/

import ProofOven.Kernel.CostExpr

namespace ProofOven.Kernel

/-- Atomic cost event recorded inside a graded cryptographic computation. -/
inductive CostAtom where
  | groupOp   : CostAtom
  | fieldOp   : CostAtom
  | hashQuery : CostAtom
  | symOp     : CostAtom
  | msgBytes  : Nat → CostAtom
  | custom    : String → CostAtom
  deriving DecidableEq, Repr

/-- Total unnormalized probability mass of a weighted support list. -/
def supportWeight {α : Type} : List (α × Nat) → Nat
  | []           => 0
  | (_, w) :: xs => w + supportWeight xs

private theorem supportWeight_foldl_aux {α : Type} (xs : List (α × Nat)) (acc : Nat) :
    xs.foldl (fun a p => a + p.2) acc = acc + supportWeight xs := by
  induction xs generalizing acc with
  | nil => simp [supportWeight]
  | cons p rest ih =>
      cases p with
      | mk a w =>
          simp only [List.foldl_cons, supportWeight, ih, Nat.add_assoc]

/-- `supportWeight` agrees with left-fold accumulation over support entries. -/
theorem supportWeight_eq_foldl {α : Type} (xs : List (α × Nat)) :
    supportWeight xs = xs.foldl (fun acc p => acc + p.2) 0 := by
  rw [supportWeight_foldl_aux, Nat.zero_add]

theorem supportWeight_append {α : Type} (xs ys : List (α × Nat)) :
    supportWeight (xs ++ ys) = supportWeight xs + supportWeight ys := by
  induction xs with
  | nil => simp [supportWeight]
  | cons p rest ih =>
      cases p with
      | mk a w =>
          simp [supportWeight, ih, Nat.add_assoc]

theorem supportWeight_map_fst {α β : Type} (xs : List (α × Nat)) (φ : α → β) :
    supportWeight (xs.map (fun p => (φ p.1, p.2))) = supportWeight xs := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
      cases p with
      | mk a w =>
          simp [supportWeight, ih]

theorem supportWeight_scale {α : Type} (xs : List (α × Nat)) (c : Nat) :
    supportWeight (xs.map (fun p => (p.1, c * p.2))) = c * supportWeight xs := by
  induction xs with
  | nil => simp [supportWeight]
  | cons p rest ih =>
      cases p with
      | mk a w =>
          simp only [List.map_cons, supportWeight, ih, Nat.mul_add]

theorem supportWeight_map_ones {α : Type} (xs : List α) :
    supportWeight (xs.map (fun a => (a, 1))) = xs.length := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.map_cons, supportWeight, List.length_cons, ih]
      omega

/-- Minimal finite discrete sub-probability mass function (Phase-0 kernel representation).
    Missing probability mass (`denom - supportWeight support`) corresponds to `abort` / `⊥`.
    Carries the verified sub-probability invariant `mass_le_one : supportWeight support ≤ denom`. -/
structure FinSPMF (α : Type) where
  support     : List (α × Nat)
  denom       : Nat
  denomPos    : 0 < denom
  mass_le_one : supportWeight support ≤ denom

namespace FinSPMF

/-- Total unnormalized probability mass of `μ`. -/
def totalWeight {α : Type} (μ : FinSPMF α) : Nat :=
  supportWeight μ.support

theorem totalWeight_le_denom {α : Type} (μ : FinSPMF α) :
    μ.totalWeight ≤ μ.denom :=
  μ.mass_le_one

theorem totalWeight_eq_foldl {α : Type} (μ : FinSPMF α) :
    μ.totalWeight = μ.support.foldl (fun acc p => acc + p.2) 0 :=
  supportWeight_eq_foldl μ.support

/-- Point-mass (deterministic) distribution. -/
def pure {α : Type} (a : α) : FinSPMF α where
  support     := [(a, 1)]
  denom       := 1
  denomPos    := Nat.zero_lt_one
  mass_le_one := by simp [supportWeight]

/-- Zero-mass (unconditional abort) sub-distribution. -/
def abort {α : Type} : FinSPMF α where
  support     := []
  denom       := 1
  denomPos    := Nat.zero_lt_one
  mass_le_one := Nat.zero_le 1

/-- Uniform discrete distribution over a non-empty finite list `xs`. -/
def uniform {α : Type} (xs : List α) (hne : 0 < xs.length) : FinSPMF α where
  support     := xs.map (fun a => (a, 1))
  denom       := xs.length
  denomPos    := hne
  mass_le_one := Nat.le_of_eq (supportWeight_map_ones xs)

/-- Pushforward (functorial map) of a `FinSPMF` along `φ : α → β`. -/
def map {α β : Type} (φ : α → β) (μ : FinSPMF α) : FinSPMF β where
  support     := μ.support.map (fun p => (φ p.1, p.2))
  denom       := μ.denom
  denomPos    := μ.denomPos
  mass_le_one := by
    rw [supportWeight_map_fst]
    exact μ.mass_le_one

/-- Scale both numerator weights and denominator of `μ` by a positive factor `k`. -/
def scaleDenom {α : Type} (μ : FinSPMF α) (k : Nat) (hk : 0 < k) : FinSPMF α where
  support     := μ.support.map (fun p => (p.1, k * p.2))
  denom       := μ.denom * k
  denomPos    := Nat.mul_pos μ.denomPos hk
  mass_le_one := by
    rw [supportWeight_scale, Nat.mul_comm μ.denom k]
    exact Nat.mul_le_mul_left k μ.mass_le_one

private theorem supportWeight_bindUniform_le {α β : Type} (xs : List (α × Nat))
    (k : α → FinSPMF β) (D : Nat) (hk : ∀ a, (k a).denom ≤ D) :
    supportWeight (xs.flatMap (fun p => (k p.1).support.map (fun q => (q.1, p.2 * q.2)))) ≤
      supportWeight xs * D := by
  induction xs with
  | nil => simp [supportWeight]
  | cons p rest ih =>
      cases p with
      | mk a w =>
          simp only [List.flatMap_cons, supportWeight_append, supportWeight_scale, supportWeight]
          have ha : supportWeight (k a).support ≤ D := Nat.le_trans (k a).mass_le_one (hk a)
          calc w * supportWeight (k a).support +
               supportWeight (rest.flatMap (fun p => (k p.1).support.map (fun q => (q.1, p.2 * q.2))))
              ≤ w * D + supportWeight rest * D := Nat.add_le_add (Nat.mul_le_mul_left w ha) ih
            _ = (w + supportWeight rest) * D := (Nat.add_mul w (supportWeight rest) D).symm

/-- Sequential bind over continuations whose denominators are bounded by `D`. -/
def bindUniform {α β : Type} (D : Nat) (hD : 0 < D)
    (μ : FinSPMF α) (k : α → FinSPMF β)
    (hk : ∀ a, (k a).denom ≤ D) : FinSPMF β where
  support     := μ.support.flatMap (fun p => (k p.1).support.map (fun q => (q.1, p.2 * q.2)))
  denom       := μ.denom * D
  denomPos    := Nat.mul_pos μ.denomPos hD
  mass_le_one :=
    Nat.le_trans (supportWeight_bindUniform_le μ.support k D hk)
      (Nat.mul_le_mul_right D μ.mass_le_one)

/-- Product of continuation denominators over a finite weighted support list. -/
def prodDenoms {α β : Type} : List (α × Nat) → (α → FinSPMF β) → Nat
  | [], _ => 1
  | (a, _) :: rest, k => (k a).denom * prodDenoms rest k

theorem prodDenoms_pos {α β : Type} (xs : List (α × Nat)) (k : α → FinSPMF β) :
    0 < prodDenoms xs k := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons p rest ih =>
      cases p with
      | mk a _ =>
          exact Nat.mul_pos (k a).denomPos ih

theorem dvd_prodDenoms {α β : Type} (xs : List (α × Nat)) (k : α → FinSPMF β)
    (p : α × Nat) (hmem : p ∈ xs) :
    (k p.1).denom ∣ prodDenoms xs k := by
  induction xs with
  | nil => cases hmem
  | cons q rest ih =>
      cases q with
      | mk a w =>
          simp only [prodDenoms]
          cases hmem with
          | head => exact Nat.dvd_mul_right (k a).denom (prodDenoms rest k)
          | tail _ htail => exact Nat.dvd_trans (ih htail) (Nat.dvd_mul_left (prodDenoms rest k) (k a).denom)

private theorem supportWeight_bindScaled_le {α β : Type} (xs : List (α × Nat))
    (k : α → FinSPMF β) (D : Nat)
    (hdvd : ∀ p, p ∈ xs → (k p.1).denom ∣ D) :
    supportWeight (xs.flatMap (fun p => (k p.1).support.map (fun q => (q.1, p.2 * (q.2 * (D / (k p.1).denom)))))) ≤
      supportWeight xs * D := by
  induction xs with
  | nil => simp [supportWeight]
  | cons p rest ih =>
      cases p with
      | mk a w =>
          simp only [List.flatMap_cons, supportWeight_append, supportWeight]
          have hd_a : (k a).denom ∣ D := hdvd (a, w) (List.Mem.head rest)
          have hrest := ih (fun q hq => hdvd q (List.Mem.tail (a, w) hq))
          have hbranch :
              supportWeight ((k a).support.map (fun q => (q.1, w * (q.2 * (D / (k a).denom))))) ≤ w * D := by
            have hrew :
                (k a).support.map (fun q => (q.1, w * (q.2 * (D / (k a).denom)))) =
                (k a).support.map (fun q => (q.1, (w * (D / (k a).denom)) * q.2)) := by
              apply List.map_congr_left
              intro q _
              simp only [Prod.mk.injEq, true_and]
              rw [Nat.mul_comm q.2 (D / (k a).denom), ← Nat.mul_assoc]
            rw [hrew, supportWeight_scale]
            have hmul_div : (D / (k a).denom) * (k a).denom = D := Nat.div_mul_cancel hd_a
            calc (w * (D / (k a).denom)) * supportWeight (k a).support
                ≤ (w * (D / (k a).denom)) * (k a).denom := Nat.mul_le_mul_left _ (k a).mass_le_one
              _ = w * ((D / (k a).denom) * (k a).denom) := Nat.mul_assoc _ _ _
              _ = w * D := by rw [hmul_div]
          calc supportWeight ((k a).support.map (fun q => (q.1, w * (q.2 * (D / (k a).denom))))) +
               supportWeight (rest.flatMap (fun p => (k p.1).support.map (fun q => (q.1, p.2 * (q.2 * (D / (k p.1).denom))))))
              ≤ w * D + supportWeight rest * D := Nat.add_le_add hbranch hrest
            _ = (w + supportWeight rest) * D := (Nat.add_mul w (supportWeight rest) D).symm

/-- General monadic bind over continuations with arbitrary (heterogeneous) denominators,
    automatically scaling each branch to the common denominator `prodDenoms μ.support k`. -/
def bind {α β : Type} (μ : FinSPMF α) (k : α → FinSPMF β) : FinSPMF β :=
  let D := prodDenoms μ.support k
  { support     := μ.support.flatMap (fun p =>
      (k p.1).support.map (fun q => (q.1, p.2 * (q.2 * (D / (k p.1).denom)))))
    denom       := μ.denom * D
    denomPos    := Nat.mul_pos μ.denomPos (prodDenoms_pos μ.support k)
    mass_le_one :=
      Nat.le_trans
        (supportWeight_bindScaled_le μ.support k D (dvd_prodDenoms μ.support k))
        (Nat.mul_le_mul_right D μ.mass_le_one) }

end FinSPMF

/-- Typed reactive interface (kept in `Type 0` so package composition stays universe-clean). -/
structure Interface where
  Op  : Type
  Dom : Op → Type
  Cod : Op → Type
  [decOp : DecidableEq Op]

attribute [instance] Interface.decOp

/-- Empty interface for closed packages. -/
def EmptyIface : Interface where
  Op    := PEmpty
  Dom   := PEmpty.elim
  Cod   := PEmpty.elim
  decOp := fun a => a.elim

/-- Disjoint sum of two interfaces for parallel package composition (`P₁ ‖ P₂`). -/
def SumIface (I₁ I₂ : Interface) : Interface where
  Op    := I₁.Op ⊕ I₂.Op
  Dom   := Sum.elim I₁.Dom I₂.Dom
  Cod   := Sum.elim I₁.Cod I₂.Cod
  decOp := inferInstance

/-- Cost-graded stateful probabilistic computation over private state `S` importing interface `I`. -/
inductive GradedComp (I : Interface) (S : Type) : Type → Type 1 where
  | ret    : α → GradedComp I S α
  | abort  : GradedComp I S α
  | sample : {β : Type} → FinSPMF β → (β → GradedComp I S α) → GradedComp I S α
  | get    : (S → GradedComp I S α) → GradedComp I S α
  | put    : S → GradedComp I S α → GradedComp I S α
  | query  : (op : I.Op) → I.Dom op → (I.Cod op → GradedComp I S α) → GradedComp I S α
  | tick   : CostAtom → GradedComp I S α → GradedComp I S α

namespace GradedComp

/-- Monadic sequential bind on `GradedComp`. -/
def bind {I : Interface} {S α β : Type}
    (c : GradedComp I S α) (k : α → GradedComp I S β) : GradedComp I S β :=
  match c with
  | .ret a        => k a
  | .abort        => .abort
  | .sample d f   => .sample d (fun x => bind (f x) k)
  | .get f        => .get (fun s => bind (f s) k)
  | .put s next   => .put s (bind next k)
  | .query op x f => .query op x (fun r => bind (f r) k)
  | .tick a next  => .tick a (bind next k)

/-- Functorial map on `GradedComp`. -/
def map {I : Interface} {S α β : Type}
    (f : α → β) (c : GradedComp I S α) : GradedComp I S β :=
  bind c (fun a => .ret (f a))

/-- Lift a computation acting on state `S₂` into product state `S₁ × S₂`,
    framing `S₁` untouched. -/
def liftStateRight {I : Interface} {S₁ S₂ α : Type}
    (c : GradedComp I S₂ α) : GradedComp I (S₁ × S₂) α :=
  match c with
  | .ret a        => .ret a
  | .abort        => .abort
  | .sample d f   => .sample d (fun x => liftStateRight (f x))
  | .get f        => .get (fun st => liftStateRight (f st.2))
  | .put s₂ next  => .get (fun st => .put (st.1, s₂) (liftStateRight next))
  | .query op x f => .query op x (fun r => liftStateRight (f r))
  | .tick a next  => .tick a (liftStateRight next)

/-- Lift a computation acting on state `S₁` and interface `I₁` into product state `S₁ × S₂`
    and disjoint sum interface `SumIface I₁ I₂`. -/
def liftParLeft {I₁ I₂ : Interface} {S₁ S₂ α : Type}
    (c : GradedComp I₁ S₁ α) : GradedComp (SumIface I₁ I₂) (S₁ × S₂) α :=
  match c with
  | .ret a        => .ret a
  | .abort        => .abort
  | .sample d f   => .sample d (fun x => liftParLeft (f x))
  | .get f        => .get (fun st => liftParLeft (f st.1))
  | .put s₁ next  => .get (fun st => .put (s₁, st.2) (liftParLeft next))
  | .query op x f => .query (Sum.inl op) x (fun r => liftParLeft (f r))
  | .tick a next  => .tick a (liftParLeft next)

/-- Lift a computation acting on state `S₂` and interface `I₂` into product state `S₁ × S₂`
    and disjoint sum interface `SumIface I₁ I₂`. -/
def liftParRight {I₁ I₂ : Interface} {S₁ S₂ α : Type}
    (c : GradedComp I₂ S₂ α) : GradedComp (SumIface I₁ I₂) (S₁ × S₂) α :=
  match c with
  | .ret a        => .ret a
  | .abort        => .abort
  | .sample d f   => .sample d (fun x => liftParRight (f x))
  | .get f        => .get (fun st => liftParRight (f st.2))
  | .put s₂ next  => .get (fun st => .put (st.1, s₂) (liftParRight next))
  | .query op x f => .query (Sum.inr op) x (fun r => liftParRight (f r))
  | .tick a next  => .tick a (liftParRight next)

end GradedComp

/-- Reactive Stateful Package (SSP): imports `I`, exports `E`, owns private state `State`. -/
structure StatePkg (I E : Interface) where
  State   : Type
  init    : State
  handler : (op : E.Op) → E.Dom op → GradedComp I State (E.Cod op)

namespace StatePkg

/-- Interpret an outer computation importing `M` against an inner package `Q : StatePkg I M`. -/
def interpComp {I M : Interface} {S₁ α : Type}
    (Q : StatePkg I M) (c : GradedComp M S₁ α) : GradedComp I (S₁ × Q.State) α :=
  match c with
  | .ret a        => .ret a
  | .abort        => .abort
  | .sample d f   => .sample d (fun x => interpComp Q (f x))
  | .get f        => .get (fun st => interpComp Q (f st.1))
  | .put s₁ next  => .get (fun st => .put (s₁, st.2) (interpComp Q next))
  | .query op x f =>
      GradedComp.bind (GradedComp.liftStateRight (Q.handler op x))
        (fun r => interpComp Q (f r))
  | .tick a next  => .tick a (interpComp Q next)

/-- Sequential package composition (`P ∘ Q`): `P` queries `Q` on interface `M`. -/
def comp {I M E : Interface} (P : StatePkg M E) (Q : StatePkg I M) : StatePkg I E where
  State   := P.State × Q.State
  init    := (P.init, Q.init)
  handler := fun op x => interpComp Q (P.handler op x)

/-- Disjoint parallel package composition (`P ‖ Q`):
    handlers touch only their own component of `P.State × Q.State`, guaranteeing
    structural state disjointness by construction. -/
def par {I₁ I₂ E₁ E₂ : Interface}
    (P : StatePkg I₁ E₁) (Q : StatePkg I₂ E₂) :
    StatePkg (SumIface I₁ I₂) (SumIface E₁ E₂) where
  State   := P.State × Q.State
  init    := (P.init, Q.init)
  handler := fun op x =>
    match op, x with
    | Sum.inl op₁, x₁ => GradedComp.liftParLeft (P.handler op₁ x₁)
    | Sum.inr op₂, x₂ => GradedComp.liftParRight (Q.handler op₂ x₂)

end StatePkg

/-- Single-bit decision interface used by SSP distinguishers. -/
def DecisionIface : Interface where
  Op    := Unit
  Dom   := fun _ => Unit
  Cod   := fun _ => Bool
  decOp := inferInstance

/-- Abstract advantage relation between two packages with identical interfaces
    relative to a distinguisher class and symbolic bound witness `Bound`. -/
structure IndistModel (I E : Interface) where
  /-- `indist P Q eps` asserts that every admissible distinguisher achieves
      advantage at most `eps` between `P` and `Q`. -/
  indist : StatePkg I E → StatePkg I E → Nat → Prop
  refl   : ∀ P, indist P P 0
  symm   : ∀ P Q eps, indist P Q eps → indist Q P eps
  trans  : ∀ P Q R eps₁ eps₂, indist P Q eps₁ → indist Q R eps₂ → indist P R (eps₁ + eps₂)

/-- Gate-4 isolated simulator type: imports *only* the ideal functionality's
    declared leakage/trapdoor interface `LeakIface`, structurally preventing access
    to honest party private inputs or coins. -/
abbrev IsolatedSimulator (LeakIface AdvViewIface : Interface) :=
  StatePkg LeakIface AdvViewIface

/-- `SSP_Realizes`: A real reactive protocol package `RealProto` realizes ideal functionality
    `IdealFunc` via a concrete isolated simulator `Sim` within advantage bound `eps`. -/
def SSP_Realizes {I LeakIface AdvViewIface : Interface}
    (M : IndistModel I AdvViewIface)
    (RealProto : StatePkg I AdvViewIface)
    (IdealFunc : StatePkg I LeakIface)
    (Sim : IsolatedSimulator LeakIface AdvViewIface)
    (eps : Nat) : Prop :=
  M.indist RealProto (StatePkg.comp Sim IdealFunc) eps

/-- `Sim_Secure`: Existential simulation-based security — there exists a typed
    isolated simulator `Sim` such that `RealProto` SSP-realizes `IdealFunc` within `eps`. -/
def Sim_Secure {I LeakIface AdvViewIface : Interface}
    (M : IndistModel I AdvViewIface)
    (RealProto : StatePkg I AdvViewIface)
    (IdealFunc : StatePkg I LeakIface)
    (eps : Nat) : Prop :=
  ∃ Sim : IsolatedSimulator LeakIface AdvViewIface,
    SSP_Realizes M RealProto IdealFunc Sim eps

/-- Witnessing `SSP_Realizes` with any concrete isolated simulator immediately establishes `Sim_Secure`. -/
theorem sim_secure_of_ssp_realizes {I LeakIface AdvViewIface : Interface}
    {M : IndistModel I AdvViewIface}
    {RealProto : StatePkg I AdvViewIface}
    {IdealFunc : StatePkg I LeakIface}
    {Sim : IsolatedSimulator LeakIface AdvViewIface}
    {eps : Nat}
    (h : SSP_Realizes M RealProto IdealFunc Sim eps) :
    Sim_Secure M RealProto IdealFunc eps :=
  ⟨Sim, h⟩

end ProofOven.Kernel
