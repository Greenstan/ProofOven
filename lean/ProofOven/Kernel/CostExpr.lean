/-
  ProofOven.Kernel.CostExpr
  Symbolic cost & query expressions and graded resource composition laws.
  Tier-A kernel leaf module (zero Mathlib imports, zero `sorry`).
-/

namespace ProofOven.Kernel

/-- Symbolic cost and query expression matching Rust `SymNat`
    (supporting O2H `sqrt`, IPA `log2`, and tree-extraction `pow`). -/
inductive CostExpr (Var : Type) where
  | const : Nat → CostExpr Var
  | var   : Var → CostExpr Var
  | add   : CostExpr Var → CostExpr Var → CostExpr Var
  | mul   : CostExpr Var → CostExpr Var → CostExpr Var
  | pow   : CostExpr Var → CostExpr Var → CostExpr Var
  | log2  : CostExpr Var → CostExpr Var
  | sqrt  : CostExpr Var → CostExpr Var
  | max   : CostExpr Var → CostExpr Var → CostExpr Var
  deriving DecidableEq, Repr

namespace CostExpr

variable {Var : Type}

/-- Additive identity cost expression (`0`). -/
def zero : CostExpr Var := .const 0

/-- Multiplicative identity cost expression (`1`). -/
def one : CostExpr Var := .const 1

/-- Pure integer square root (`floor(√n)`) with zero Mathlib dependencies. -/
def isqrtAux (n fuel lo hi : Nat) : Nat :=
  match fuel with
  | 0 => lo
  | fuel' + 1 =>
      if hi ≤ lo + 1 then lo
      else
        let mid := (lo + hi) / 2
        if mid * mid ≤ n then isqrtAux n fuel' mid hi
        else isqrtAux n fuel' lo mid

def isqrt (n : Nat) : Nat :=
  if n ≤ 1 then n else isqrtAux n (n + 1) 1 (n + 1)

/-- Evaluate a symbolic cost expression under a concrete parameter assignment. -/
def eval (env : Var → Nat) : CostExpr Var → Nat
  | .const n    => n
  | .var v      => env v
  | .add e₁ e₂  => eval env e₁ + eval env e₂
  | .mul e₁ e₂  => eval env e₁ * eval env e₂
  | .pow e₁ e₂  => Nat.pow (eval env e₁) (eval env e₂)
  | .log2 e     => Nat.log2 (eval env e)
  | .sqrt e     => isqrt (eval env e)
  | .max e₁ e₂  => Nat.max (eval env e₁) (eval env e₂)

/-- Semantic (extensional) equality of symbolic cost expressions. -/
def SemEq (e₁ e₂ : CostExpr Var) : Prop :=
  ∀ env : Var → Nat, eval env e₁ = eval env e₂

theorem semEq_refl (e : CostExpr Var) : SemEq e e :=
  fun _ => rfl

theorem semEq_symm {e₁ e₂ : CostExpr Var} (h : SemEq e₁ e₂) : SemEq e₂ e₁ :=
  fun env => (h env).symm

theorem semEq_trans {e₁ e₂ e₃ : CostExpr Var}
    (h₁ : SemEq e₁ e₂) (h₂ : SemEq e₂ e₃) : SemEq e₁ e₃ :=
  fun env => Eq.trans (h₁ env) (h₂ env)

theorem add_zero_left (e : CostExpr Var) : SemEq (.add zero e) e := by
  intro env
  simp [eval, zero]

theorem add_zero_right (e : CostExpr Var) : SemEq (.add e zero) e := by
  intro env
  simp [eval, zero]

theorem add_comm (e₁ e₂ : CostExpr Var) : SemEq (.add e₁ e₂) (.add e₂ e₁) := by
  intro env
  simp [eval, Nat.add_comm]

theorem add_assoc (e₁ e₂ e₃ : CostExpr Var) :
    SemEq (.add (.add e₁ e₂) e₃) (.add e₁ (.add e₂ e₃)) := by
  intro env
  simp [eval, Nat.add_assoc]

theorem max_zero_left (e : CostExpr Var) : SemEq (.max zero e) e := by
  intro env
  simp [eval, zero]

theorem max_zero_right (e : CostExpr Var) : SemEq (.max e zero) e := by
  intro env
  simp [eval, zero]

theorem max_comm (e₁ e₂ : CostExpr Var) : SemEq (.max e₁ e₂) (.max e₂ e₁) := by
  intro env
  simp [eval, Nat.max_comm]

theorem max_assoc (e₁ e₂ e₃ : CostExpr Var) :
    SemEq (.max (.max e₁ e₂) e₃) (.max e₁ (.max e₂ e₃)) := by
  intro env
  simp [eval, Nat.max_assoc]

end CostExpr

/-- Multi-dimensional static resource grade for protocol & reduction cost tracking. -/
structure ResourceGrade (Var : Type) where
  time    : CostExpr Var
  rounds  : CostExpr Var
  queries : CostExpr Var
  space   : CostExpr Var
  deriving DecidableEq, Repr

namespace ResourceGrade

variable {Var : Type}

/-- Zero resource grade (identity for additive and sequential composition). -/
def zero : ResourceGrade Var where
  time    := CostExpr.zero
  rounds  := CostExpr.zero
  queries := CostExpr.zero
  space   := CostExpr.zero

/-- Componentwise additive grade composition (e.g., summing hybrid step budgets). -/
def add (g₁ g₂ : ResourceGrade Var) : ResourceGrade Var where
  time    := .add g₁.time g₂.time
  rounds  := .add g₁.rounds g₂.rounds
  queries := .add g₁.queries g₂.queries
  space   := .add g₁.space g₂.space

/-- Sequential composition grade (`P ∘ Q` or `step₁; step₂`):
    time, rounds, and oracle queries accumulate additively while peak space takes `max`. -/
def seq (g₁ g₂ : ResourceGrade Var) : ResourceGrade Var where
  time    := .add g₁.time g₂.time
  rounds  := .add g₁.rounds g₂.rounds
  queries := .add g₁.queries g₂.queries
  space   := .max g₁.space g₂.space

/-- Parallel composition grade (`P ‖ Q`):
    latency (`time`, `rounds`) takes `max`, while aggregate `queries` and `space` add. -/
def par (g₁ g₂ : ResourceGrade Var) : ResourceGrade Var where
  time    := .max g₁.time g₂.time
  rounds  := .max g₁.rounds g₂.rounds
  queries := .add g₁.queries g₂.queries
  space   := .add g₁.space g₂.space

/-- Scale a resource grade by a symbolic repetition factor (e.g., `δ`-round hybrid). -/
def scale (k : CostExpr Var) (g : ResourceGrade Var) : ResourceGrade Var where
  time    := .mul k g.time
  rounds  := .mul k g.rounds
  queries := .mul k g.queries
  space   := g.space

/-- Semantic equivalence across all four resource dimensions. -/
def SemEq (g₁ g₂ : ResourceGrade Var) : Prop :=
  CostExpr.SemEq g₁.time g₂.time ∧
  CostExpr.SemEq g₁.rounds g₂.rounds ∧
  CostExpr.SemEq g₁.queries g₂.queries ∧
  CostExpr.SemEq g₁.space g₂.space

theorem add_zero_left (g : ResourceGrade Var) : SemEq (add zero g) g :=
  ⟨CostExpr.add_zero_left _, CostExpr.add_zero_left _,
   CostExpr.add_zero_left _, CostExpr.add_zero_left _⟩

theorem add_zero_right (g : ResourceGrade Var) : SemEq (add g zero) g :=
  ⟨CostExpr.add_zero_right _, CostExpr.add_zero_right _,
   CostExpr.add_zero_right _, CostExpr.add_zero_right _⟩

theorem add_comm (g₁ g₂ : ResourceGrade Var) : SemEq (add g₁ g₂) (add g₂ g₁) :=
  ⟨CostExpr.add_comm _ _, CostExpr.add_comm _ _,
   CostExpr.add_comm _ _, CostExpr.add_comm _ _⟩

theorem add_assoc (g₁ g₂ g₃ : ResourceGrade Var) :
    SemEq (add (add g₁ g₂) g₃) (add g₁ (add g₂ g₃)) :=
  ⟨CostExpr.add_assoc _ _ _, CostExpr.add_assoc _ _ _,
   CostExpr.add_assoc _ _ _, CostExpr.add_assoc _ _ _⟩

theorem seq_zero_left (g : ResourceGrade Var) : SemEq (seq zero g) g :=
  ⟨CostExpr.add_zero_left _, CostExpr.add_zero_left _,
   CostExpr.add_zero_left _, CostExpr.max_zero_left _⟩

theorem seq_zero_right (g : ResourceGrade Var) : SemEq (seq g zero) g :=
  ⟨CostExpr.add_zero_right _, CostExpr.add_zero_right _,
   CostExpr.add_zero_right _, CostExpr.max_zero_right _⟩

theorem seq_assoc (g₁ g₂ g₃ : ResourceGrade Var) :
    SemEq (seq (seq g₁ g₂) g₃) (seq g₁ (seq g₂ g₃)) :=
  ⟨CostExpr.add_assoc _ _ _, CostExpr.add_assoc _ _ _,
   CostExpr.add_assoc _ _ _, CostExpr.max_assoc _ _ _⟩

end ResourceGrade
end ProofOven.Kernel
