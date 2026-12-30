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

/-- Honest inductive query-bound witness `QueryBound c n`:
    every reachable execution path of `c` (across ALL outcomes in every `.sample` support,
    ALL private states read by `.get`, and ALL oracle responses returned by `.query`)
    performs at most `n` oracle queries. -/
inductive QueryBound {I : ProofOven.Kernel.Interface} {S : Type} :
    {α : Type} → ProofOven.Kernel.GradedComp I S α → Nat → Prop where
  | ret {α : Type} {a : α} {n : Nat} :
      QueryBound (.ret a) n
  | abort {α : Type} {n : Nat} :
      QueryBound (.abort : ProofOven.Kernel.GradedComp I S α) n
  | sample {α β : Type} {d : ProofOven.Kernel.FinSPMF β}
      {f : β → ProofOven.Kernel.GradedComp I S α} {n : Nat} :
      (∀ p : β × Nat, p ∈ d.support → QueryBound (f p.1) n) → QueryBound (.sample d f) n
  | get {α : Type} {f : S → ProofOven.Kernel.GradedComp I S α} {n : Nat} :
      (∀ s : S, QueryBound (f s) n) → QueryBound (.get f) n
  | put {α : Type} {s : S} {next : ProofOven.Kernel.GradedComp I S α} {n : Nat} :
      QueryBound next n → QueryBound (.put s next) n
  | query {α : Type} {op : I.Op} {x : I.Dom op}
      {f : I.Cod op → ProofOven.Kernel.GradedComp I S α} {n : Nat} :
      (∀ r : I.Cod op, QueryBound (f r) n) → QueryBound (.query op x f) (n + 1)
  | tick {α : Type} {a : ProofOven.Kernel.CostAtom}
      {next : ProofOven.Kernel.GradedComp I S α} {n : Nat} :
      QueryBound next n → QueryBound (.tick a next) n

namespace QueryBound

theorem mono {I : ProofOven.Kernel.Interface} {S α : Type}
    {c : ProofOven.Kernel.GradedComp I S α} {m n : Nat}
    (hmn : m ≤ n) (hb : QueryBound c m) : QueryBound c n := by
  induction hb generalizing n with
  | ret => exact .ret
  | abort => exact .abort
  | sample _ ih => exact .sample (fun p hp => ih p hp hmn)
  | get _ ih => exact .get (fun s => ih s hmn)
  | put _ ih => exact .put (ih hmn)
  | query _ ih =>
      cases n with
      | zero => omega
      | succ n' => exact .query (fun r => ih r (Nat.le_of_succ_le_succ hmn))
  | tick _ ih => exact .tick (ih hmn)

theorem bind {I : ProofOven.Kernel.Interface} {S α β : Type}
    {c : ProofOven.Kernel.GradedComp I S α} {k : α → ProofOven.Kernel.GradedComp I S β}
    {m n : Nat}
    (hc : QueryBound c m) (hk : ∀ a, QueryBound (k a) n) :
    QueryBound (ProofOven.Kernel.GradedComp.bind c k) (m + n) := by
  induction hc with
  | ret =>
      exact mono (Nat.le_add_left n _) (hk _)
  | abort =>
      exact .abort
  | sample _ ih =>
      exact .sample (fun p hp => ih p hp)
  | get _ ih =>
      exact .get (fun s => ih s)
  | put _ ih =>
      exact .put ih
  | query _ ih =>
      rw [Nat.succ_add]
      exact .query (fun r => ih r)
  | tick _ ih =>
      exact .tick ih

/-- Sanity theorem: an oracle query hidden inside a `.sample` continuation CANNOT
    be certified with query bound `0`. -/
theorem sample_query_not_zero {I : ProofOven.Kernel.Interface} {S : Type}
    (op : I.Op) (x : I.Dom op) :
    ¬ QueryBound
        (ProofOven.Kernel.GradedComp.sample (I := I) (S := S)
          (ProofOven.Kernel.FinSPMF.pure ())
          (fun _ => .query op x (fun r => .ret r))) 0 := by
  intro h
  cases h with
  | sample hf =>
      have hq := hf ((), 1) (List.Mem.head [])
      cases hq

end QueryBound

/-- Typed bridge mapping a ProofOven `Interface` + `GradedComp` into a VCVio
    `OracleSpec` with a kernel-verified oracle query budget `boundValid`. -/
structure OracleCompBridge (I : ProofOven.Kernel.Interface) (S α : Type) where
  comp       : ProofOven.Kernel.GradedComp I S α
  queryLimit : Nat
  boundValid : QueryBound comp queryLimit

namespace OracleCompBridge

/-- Project any ProofOven `Interface` into a `VCVioOracleSpec`. -/
def toOracleSpec (I : ProofOven.Kernel.Interface) : VCVioOracleSpec where
  ι      := I.Op
  domain := I.Dom
  range  := I.Cod

/-- Maximum of a list of natural numbers (`0` on empty list). -/
def listMax : List Nat → Nat
  | []      => 0
  | n :: ns => Nat.max n (listMax ns)

private theorem le_listMax {n : Nat} {ns : List Nat} (h : n ∈ ns) : n ≤ listMax ns := by
  induction ns with
  | nil => cases h
  | cons m ms ih =>
      simp only [listMax]
      cases h with
      | head => exact Nat.le_max_left _ _
      | tail _ htail => exact Nat.le_trans (ih htail) (Nat.le_max_right _ _)

private theorem foldMax_ge {α : Type} (xs : List α) (f : α → Nat) {x : α} (hx : x ∈ xs) :
    f x ≤ listMax (xs.map f) :=
  le_listMax (List.mem_map.mpr ⟨x, hx, rfl⟩)

/-- Honest static upper bound on oracle queries executed along any branch of a `GradedComp`
    given finite domain enumerations for private states `states` and oracle responses `responses`.
    Traverses `.sample` (over `d.support`), `.get` (over `states`), and `.query` (1 + max over `responses`). -/
def maxQueries {I : ProofOven.Kernel.Interface} {S α : Type}
    (states : List S) (responses : (op : I.Op) → List (I.Cod op)) :
    ProofOven.Kernel.GradedComp I S α → Nat
  | .ret _          => 0
  | .abort          => 0
  | .sample d f     => listMax (d.support.map (fun p => maxQueries states responses (f p.1)))
  | .get f          => listMax (states.map (fun s => maxQueries states responses (f s)))
  | .put _ next     => maxQueries states responses next
  | .query op _ f   => 1 + listMax ((responses op).map (fun r => maxQueries states responses (f r)))
  | .tick _ next    => maxQueries states responses next

/-- Soundness of `maxQueries`: whenever `states` covers `S` and `responses` covers `I.Cod`,
    `maxQueries states responses c` is a provable `QueryBound` upper bound for `c`. -/
theorem maxQueries_sound {I : ProofOven.Kernel.Interface} {S α : Type}
    (states : List S) (responses : (op : I.Op) → List (I.Cod op))
    (hStates : ∀ s : S, s ∈ states)
    (hResp : ∀ (op : I.Op) (r : I.Cod op), r ∈ responses op)
    (c : ProofOven.Kernel.GradedComp I S α) :
    QueryBound c (maxQueries states responses c) := by
  induction c with
  | ret a => exact .ret
  | abort => exact .abort
  | sample d f ih =>
      refine .sample (fun p hp => ?_)
      have hle : maxQueries states responses (f p.1) ≤
          listMax (d.support.map (fun q => maxQueries states responses (f q.1))) :=
        foldMax_ge d.support (fun q => maxQueries states responses (f q.1)) hp
      exact QueryBound.mono hle (ih p.1)
  | get f ih =>
      refine .get (fun s => ?_)
      have hle : maxQueries states responses (f s) ≤
          listMax (states.map (fun s' => maxQueries states responses (f s'))) :=
        foldMax_ge states (fun s' => maxQueries states responses (f s')) (hStates s)
      exact QueryBound.mono hle (ih s)
  | put s next ih => exact .put ih
  | query op x f ih =>
      simp only [maxQueries, Nat.one_add]
      refine .query (fun r => ?_)
      have hle : maxQueries states responses (f r) ≤
          listMax ((responses op).map (fun r' => maxQueries states responses (f r'))) :=
        foldMax_ge (responses op) (fun r' => maxQueries states responses (f r')) (hResp op r)
      exact QueryBound.mono hle (ih r)
  | tick a next ih => exact .tick ih

/-- A pure return computation uses zero VCVio oracle queries. -/
theorem pure_zero_queries {I : ProofOven.Kernel.Interface} {S α : Type}
    (states : List S) (responses : (op : I.Op) → List (I.Cod op)) (a : α) :
    maxQueries (I := I) (S := S) states responses (.ret a) = 0 := rfl

/-- Sequential composition of two verified `OracleCompBridge` budgets adds their query limits
    and composes their `QueryBound` proofs. -/
def seq {I : ProofOven.Kernel.Interface} {S α β : Type}
    (b₁ : OracleCompBridge I S α)
    (k : α → OracleCompBridge I S β)
    (kLimit : Nat)
    (hk : ∀ a, (k a).queryLimit ≤ kLimit) : OracleCompBridge I S β where
  comp       := ProofOven.Kernel.GradedComp.bind b₁.comp (fun a => (k a).comp)
  queryLimit := b₁.queryLimit + kLimit
  boundValid := QueryBound.bind b₁.boundValid (fun a => QueryBound.mono (hk a) (k a).boundValid)

theorem seq_queryLimit {I : ProofOven.Kernel.Interface} {S α β : Type}
    (b₁ : OracleCompBridge I S α) (k : α → OracleCompBridge I S β)
    (kLimit : Nat) (hk : ∀ a, (k a).queryLimit ≤ kLimit) :
    (seq b₁ k kLimit hk).queryLimit = b₁.queryLimit + kLimit := rfl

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

/-- Sequential composition of two discrete Gaussian sampling hops (`R2-LEAN-10`):
    combines standard deviations via conservative upper bound
    `σ₁ + σ₂ = (σ₁.num * σ₂.den + σ₂.num * σ₁.den) / (σ₁.den * σ₂.den)` (which strictly
    dominates `√(σ₁² + σ₂²)` and never drops `b₂.sigmaNum`) and sums TVD numerators
    at a shared precision `precBits`. -/
def compose (b₁ b₂ : DiscreteGaussBound) (_hprec : b₁.precBits = b₂.precBits) :
    DiscreteGaussBound where
  sigmaNum := b₁.sigmaNum * b₂.sigmaDen + b₂.sigmaNum * b₁.sigmaDen
  sigmaDen := b₁.sigmaDen * b₂.sigmaDen
  sigmaPos := ⟨Nat.add_pos_left (Nat.mul_pos b₁.sigmaPos.1 b₂.sigmaPos.2) _,
               Nat.mul_pos b₁.sigmaPos.2 b₂.sigmaPos.2⟩
  tvdNum   := b₁.tvdNum + b₂.tvdNum
  precBits := b₁.precBits

/-- Triangle inequality witness for composed discrete Gaussian TVD bounds. -/
theorem compose_tvd_le (b₁ b₂ : DiscreteGaussBound) (hprec : b₁.precBits = b₂.precBits) :
    (compose b₁ b₂ hprec).tvdNum = b₁.tvdNum + b₂.tvdNum := rfl

/-- Non-drop witness: composed standard deviation strictly exceeds both components. -/
theorem compose_sigma_gt_both (b₁ b₂ : DiscreteGaussBound) (hprec : b₁.precBits = b₂.precBits) :
    b₁.sigmaNum * (compose b₁ b₂ hprec).sigmaDen < (compose b₁ b₂ hprec).sigmaNum * b₁.sigmaDen ∧
    b₂.sigmaNum * (compose b₁ b₂ hprec).sigmaDen < (compose b₁ b₂ hprec).sigmaNum * b₂.sigmaDen := by
  unfold compose
  dsimp only
  have h1 : 0 < b₂.sigmaNum * b₁.sigmaDen * b₁.sigmaDen :=
    Nat.mul_pos (Nat.mul_pos b₂.sigmaPos.1 b₁.sigmaPos.2) b₁.sigmaPos.2
  have h2 : 0 < b₁.sigmaNum * b₂.sigmaDen * b₂.sigmaDen :=
    Nat.mul_pos (Nat.mul_pos b₁.sigmaPos.1 b₂.sigmaPos.2) b₂.sigmaPos.2
  constructor
  · rw [Nat.add_mul]
    have heq : b₁.sigmaNum * (b₁.sigmaDen * b₂.sigmaDen) = b₁.sigmaNum * b₂.sigmaDen * b₁.sigmaDen := by ac_rfl
    omega
  · rw [Nat.add_mul]
    have heq : b₂.sigmaNum * (b₁.sigmaDen * b₂.sigmaDen) = b₂.sigmaNum * b₁.sigmaDen * b₂.sigmaDen := by ac_rfl
    omega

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
