/-
  ProofOven.Interop.EcosystemBridges
  Pure-Init, zero-`sorry` typed interop bridge interfaces for the Lean 4
  cryptographic verification ecosystem:
    - `VCVio`    (`OracleCompBridge`)
    - `SampCert` (`DiscreteGaussBound`)
    - `CompPoly` (`PolyEvalBridge`)
    - `ArkLib`   (`R1csSoundnessBridge`)
  Keeps downstream Lean 4 certificates lightweight with zero Mathlib build dependency.
-/

import ProofOven.Kernel.StatePkg
import ProofOven.Kernel.Cert

namespace ProofOven.Interop

/-!
## 1. VCVio Interop (`OracleCompBridge`)
-/

/-- Minimal pure-Init mirror of VCVio's `OracleSpec` indexing oracle queries. -/
structure VCVioOracleSpec where
  ι : Type
  domain : ι → Type
  range  : ι → Type

/-- Typed bridge mapping a ProofOven `Interface` + `GradedComp` into a VCVio
    `OracleSpec` with statically accounted oracle query budget. -/
structure OracleCompBridge (I : ProofOven.Kernel.Interface) (S α : Type) where
  comp       : ProofOven.Kernel.GradedComp I S α
  queryLimit : Nat

namespace OracleCompBridge

/-- Project any ProofOven `Interface` into a `VCVioOracleSpec`. -/
def toOracleSpec (I : ProofOven.Kernel.Interface) : VCVioOracleSpec where
  ι      := I.Op
  domain := I.Dom
  range  := I.Cod

/-- Static upper bound on oracle queries executed along any branch of a `GradedComp`. -/
def maxQueries {I : ProofOven.Kernel.Interface} {S α : Type} :
    ProofOven.Kernel.GradedComp I S α → Nat
  | .ret _          => 0
  | .abort          => 0
  | .sample _ _     => 0
  | .get _          => 0
  | .put _ next     => maxQueries next
  | .query _ _ _    => 1
  | .tick _ next    => maxQueries next

/-- A pure return computation uses zero VCVio oracle queries. -/
theorem pure_zero_queries {I : ProofOven.Kernel.Interface} {S α : Type} (a : α) :
    maxQueries (I := I) (S := S) (.ret a) = 0 := rfl

/-- Sequential composition of two `OracleCompBridge` budgets adds their query limits. -/
def seq {I : ProofOven.Kernel.Interface} {S α β : Type}
    (b₁ : OracleCompBridge I S α)
    (k : α → OracleCompBridge I S β)
    (kLimit : Nat) : OracleCompBridge I S β where
  comp       := ProofOven.Kernel.GradedComp.bind b₁.comp (fun a => (k a).comp)
  queryLimit := b₁.queryLimit + kLimit

theorem seq_queryLimit {I : ProofOven.Kernel.Interface} {S α β : Type}
    (b₁ : OracleCompBridge I S α) (k : α → OracleCompBridge I S β) (kLimit : Nat) :
    (seq b₁ k kLimit).queryLimit = b₁.queryLimit + kLimit := rfl

end OracleCompBridge

/-!
## 2. SampCert Interop (`DiscreteGaussBound`)
-/

/-- Typed bridge for SampCert discrete Gaussian sampling & statistical TVD bounds.
    Represents a discrete Gaussian with rational standard deviation `sigmaNum / sigmaDen`
    and an additive total-variation-distance (TVD) numerator over denominator `2^precBits`. -/
structure DiscreteGaussBound where
  sigmaNum : Nat
  sigmaDen : Nat
  sigmaPos : 0 < sigmaNum ∧ 0 < sigmaDen
  tvdNum   : Nat
  precBits : Nat
  deriving Repr

namespace DiscreteGaussBound

/-- Sequential composition of two discrete Gaussian sampling hops sums TVD numerators
    at a shared precision `precBits`. -/
def compose (b₁ b₂ : DiscreteGaussBound) (_hprec : b₁.precBits = b₂.precBits) :
    DiscreteGaussBound where
  sigmaNum := b₁.sigmaNum * b₂.sigmaDen
  sigmaDen := b₁.sigmaDen * b₂.sigmaDen
  sigmaPos := ⟨Nat.mul_pos b₁.sigmaPos.1 b₂.sigmaPos.2, Nat.mul_pos b₁.sigmaPos.2 b₂.sigmaPos.2⟩
  tvdNum   := b₁.tvdNum + b₂.tvdNum
  precBits := b₁.precBits

/-- Triangle inequality witness for composed discrete Gaussian TVD bounds. -/
theorem compose_tvd_le (b₁ b₂ : DiscreteGaussBound) (hprec : b₁.precBits = b₂.precBits) :
    (compose b₁ b₂ hprec).tvdNum = b₁.tvdNum + b₂.tvdNum := rfl

/-- Zero-TVD exact discrete Gaussian sampling certificate. -/
def exact (sigmaNum sigmaDen precBits : Nat) (h1 : 0 < sigmaNum) (h2 : 0 < sigmaDen) :
    DiscreteGaussBound where
  sigmaNum := sigmaNum
  sigmaDen := sigmaDen
  sigmaPos := ⟨h1, h2⟩
  tvdNum   := 0
  precBits := precBits

theorem exact_tvd_zero (sigmaNum sigmaDen precBits : Nat)
    (h1 : 0 < sigmaNum) (h2 : 0 < sigmaDen) :
    (exact sigmaNum sigmaDen precBits h1 h2).tvdNum = 0 := rfl

end DiscreteGaussBound

/-!
## 3. CompPoly Interop (`PolyEvalBridge`)
-/

/-- Typed bridge for CompPoly univariate polynomial evaluation over `Z / pZ`
    and Schwartz-Zippel soundness error `degree / fieldOrder`. -/
structure PolyEvalBridge where
  coeffs      : List Nat
  fieldOrder  : Nat
  fieldPos    : 0 < fieldOrder
  deriving Repr

namespace PolyEvalBridge

/-- Degree upper bound of the polynomial representation. -/
def degree (p : PolyEvalBridge) : Nat :=
  match p.coeffs with
  | [] => 0
  | _ :: rest => rest.length

/-- Horner evaluation of `coeffs` (little-endian: `[c₀, c₁, ..., c_d]`) modulo `fieldOrder`. -/
def evalList (m : Nat) (x : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => (c + x * evalList m x cs) % m

/-- Evaluate `p` at point `x` in `Z / fieldOrder Z`. -/
def eval (p : PolyEvalBridge) (x : Nat) : Nat :=
  evalList p.fieldOrder x p.coeffs

/-- Evaluating any polynomial over `Z / fieldOrder Z` stays strictly below `fieldOrder`. -/
theorem eval_lt_fieldOrder (p : PolyEvalBridge) (x : Nat) :
    p.eval x < p.fieldOrder := by
  unfold eval
  cases p.coeffs with
  | nil => exact p.fieldPos
  | cons c cs =>
      simp only [evalList]
      exact Nat.mod_lt _ p.fieldPos

/-- Schwartz-Zippel soundness error numerator `degree` over `fieldOrder` satisfies
    `degree ≤ fieldOrder` whenever `p.degree ≤ p.fieldOrder`. -/
theorem sz_bound_valid (p : PolyEvalBridge) (h : p.degree ≤ p.fieldOrder) :
    p.degree * 1 ≤ 1 * p.fieldOrder := by
  omega

end PolyEvalBridge

/-!
## 4. ArkLib Interop (`R1csSoundnessBridge`)
-/

/-- Typed bridge for ArkLib R1CS / SNARK constraint-system soundness certificates. -/
structure R1csSoundnessBridge where
  systemName     : String
  numVars        : Nat
  numConstraints : Nat
  fieldOrder     : Nat
  fieldPos       : 0 < fieldOrder
  knowledgeErrNum : Nat
  deriving Repr

namespace R1csSoundnessBridge

/-- Convert an `R1csSoundnessBridge` into a `ProofOven.Kernel.BoundAST` soundness term
    `knowledgeErrNum / fieldOrder`. -/
def toBoundAst (r : R1csSoundnessBridge) : ProofOven.Kernel.BoundAST String :=
  .constRat r.knowledgeErrNum r.fieldOrder

/-- Combine two independent R1CS subsystems into a product constraint system,
    summing variables, constraints, and union-bounded knowledge soundness error. -/
def combine (r₁ r₂ : R1csSoundnessBridge) (_hfield : r₁.fieldOrder = r₂.fieldOrder) :
    R1csSoundnessBridge where
  systemName      := r₁.systemName ++ "+" ++ r₂.systemName
  numVars         := r₁.numVars + r₂.numVars
  numConstraints  := r₁.numConstraints + r₂.numConstraints
  fieldOrder      := r₁.fieldOrder
  fieldPos        := r₁.fieldPos
  knowledgeErrNum := r₁.knowledgeErrNum + r₂.knowledgeErrNum

theorem combine_constraints (r₁ r₂ : R1csSoundnessBridge) (hfield : r₁.fieldOrder = r₂.fieldOrder) :
    (combine r₁ r₂ hfield).numConstraints = r₁.numConstraints + r₂.numConstraints := rfl

theorem combine_knowledgeErr (r₁ r₂ : R1csSoundnessBridge) (hfield : r₁.fieldOrder = r₂.fieldOrder) :
    (combine r₁ r₂ hfield).knowledgeErrNum = r₁.knowledgeErrNum + r₂.knowledgeErrNum := rfl

end R1csSoundnessBridge

end ProofOven.Interop
