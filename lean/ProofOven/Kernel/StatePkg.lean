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

/-- Minimal finite discrete sub-probability mass function (Phase-0 kernel representation).
    Missing probability mass (`denom - sum(weights)`) corresponds to `abort` / `⊥`. -/
structure FinSPMF (α : Type) where
  support  : List (α × Nat)
  denom    : Nat
  denomPos : 0 < denom

namespace FinSPMF

/-- Point-mass (deterministic) distribution. -/
def pure {α : Type} (a : α) : FinSPMF α where
  support  := [(a, 1)]
  denom    := 1
  denomPos := Nat.zero_lt_one

/-- Zero-mass (unconditional abort) sub-distribution. -/
def abort {α : Type} : FinSPMF α where
  support  := []
  denom    := 1
  denomPos := Nat.zero_lt_one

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
