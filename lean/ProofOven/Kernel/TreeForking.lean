/-
  ProofOven.Kernel.TreeForking
  Mechanized Bellare–Neven (BN06) General Forking Lemma and Attema–Fehr–Klooß (AFK21)
  Multi-Round Tree Forking bounds in exact `Nat` / `NonNegRat` / `RatBound` arithmetic.
  Tier-A kernel module (zero Mathlib imports, zero `sorry`, standard axioms only).
-/

import ProofOven.Kernel.HopProof
import ProofOven.Kernel.StatePkg

namespace ProofOven.Kernel.TreeForking

open ProofOven.Kernel

/-!
## 1. Discrete Finite Sums & Cauchy–Schwarz / Jensen Inequality over `Nat`
-/

/-- Sum of a finite list of natural numbers. -/
def sumNat : List Nat → Nat
  | []      => 0
  | x :: xs => x + sumNat xs

/-- Sum of squares of a finite list of natural numbers. -/
def sumSqNat : List Nat → Nat
  | []      => 0
  | x :: xs => x * x + sumSqNat xs

/-- Product of a finite list of natural numbers. -/
def prodNat : List Nat → Nat
  | []      => 1
  | x :: xs => x * prodNat xs

/-- Sum of ordered distinct accepting-challenge pairs `c * (c - 1)` across a list of counts. -/
def sumDistinctPairs : List Nat → Nat
  | []      => 0
  | c :: cs => c * (c - 1) + sumDistinctPairs cs

theorem sumNat_append (xs ys : List Nat) :
    sumNat (xs ++ ys) = sumNat xs + sumNat ys := by
  induction xs with
  | nil => simp [sumNat]
  | cons x rest ih =>
      simp [sumNat, ih, Nat.add_assoc]

theorem prodNat_append (xs ys : List Nat) :
    prodNat (xs ++ ys) = prodNat xs * prodNat ys := by
  induction xs with
  | nil => simp [prodNat]
  | cons x rest ih =>
      simp [prodNat, ih, Nat.mul_assoc]

theorem prodNat_pos (xs : List Nat) (h : ∀ x, x ∈ xs → 0 < x) :
    0 < prodNat xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons x rest ih =>
      simp only [prodNat]
      have hx : 0 < x := h x (List.Mem.head rest)
      have hrest : 0 < prodNat rest := ih (fun y hy => h y (List.Mem.tail x hy))
      exact Nat.mul_pos hx hrest

/-- Elementary AM–GM / square identity over `Nat`: `2 * a * b ≤ a^2 + b^2`. -/
theorem two_mul_le_sq_add_sq (a b : Nat) : 2 * a * b ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have heq : a * a + (a + d) * (a + d) = 2 * a * (a + d) + d * d := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul]
      have hcomm : d * a = a * d := Nat.mul_comm d a
      omega
    omega
  · have h' : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_ge h)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h'
    have heq : (b + d) * (b + d) + b * b = 2 * (b + d) * b + d * d := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul]
      have hcomm : b * d = d * b := Nat.mul_comm b d
      omega
    omega

private theorem two_mul_sum_le_len_sq_add_sumSq (x : Nat) (xs : List Nat) :
    2 * x * sumNat xs ≤ xs.length * (x * x) + sumSqNat xs := by
  induction xs with
  | nil => simp [sumNat, sumSqNat]
  | cons y ys ih =>
      simp only [sumNat, sumSqNat, List.length_cons]
      have hpair : 2 * x * y ≤ x * x + y * y := two_mul_le_sq_add_sq x y
      have hmul : 2 * x * (y + sumNat ys) = 2 * x * y + 2 * x * sumNat ys :=
        Nat.mul_add (2 * x) y (sumNat ys)
      have hlen : (ys.length + 1) * (x * x) = ys.length * (x * x) + x * x := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Discrete Cauchy–Schwarz / Jensen sum-of-squares inequality over `Nat`:
    `n * ∑ x_i^2 ≥ (∑ x_i)^2` for any finite list `xs` of length `n`. -/
theorem sum_sq_ge_sq_sum_div (xs : List Nat) :
    xs.length * sumSqNat xs ≥ sumNat xs * sumNat xs := by
  induction xs with
  | nil => simp [sumNat, sumSqNat]
  | cons x rest ih =>
      simp only [List.length_cons, sumSqNat, sumNat]
      have hcross : 2 * x * sumNat rest ≤ rest.length * (x * x) + sumSqNat rest :=
        two_mul_sum_le_len_sq_add_sumSq x rest
      have hlhs : (x + sumNat rest) * (x + sumNat rest) =
          x * x + 2 * x * sumNat rest + sumNat rest * sumNat rest := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul]
        have hcomm : sumNat rest * x = x * sumNat rest := Nat.mul_comm _ _
        omega
      have hrhs : (rest.length + 1) * (x * x + sumSqNat rest) =
          rest.length * (x * x) + rest.length * sumSqNat rest + x * x + sumSqNat rest := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
        omega
      omega

/-- Sum of squares decomposes exactly into ordered distinct pairs plus linear sum:
    `∑ c_i * (c_i - 1) + ∑ c_i = ∑ c_i^2`. -/
theorem sumDistinctPairs_add_sumNat (cs : List Nat) :
    sumDistinctPairs cs + sumNat cs = sumSqNat cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      simp only [sumDistinctPairs, sumNat, sumSqNat]
      have hc : c * (c - 1) + c = c * c := by
        cases c with
        | zero => simp
        | succ k =>
            simp only [Nat.add_sub_cancel]
            rw [Nat.mul_succ]
      omega

/-!
## 2. Bellare–Neven (BN06) General Forking Lemma
-/

/-- Parameters for Bellare–Neven general forking:
    `q ≥ 1` random-oracle queries over a challenge space `H` of size `hSize ≥ 1`. -/
structure ForkingParams where
  q     : Nat
  hSize : Nat
  hq    : q ≥ 1
  hh    : hSize ≥ 1
  deriving DecidableEq, Repr

namespace ForkingParams

def totalSlots (p : ForkingParams) : Nat := p.q * p.hSize

theorem totalSlots_pos (p : ForkingParams) : 0 < p.totalSlots :=
  Nat.mul_pos p.hq p.hh

end ForkingParams

/-- Exact discrete counting core of the Bellare–Neven forking lemma:
    for `counts` of length `n` recording accepting-challenge counts per slot,
    `n * ∑ c_i (c_i - 1) ≥ (∑ c_i)^2 - n * ∑ c_i`. -/
theorem bellare_neven_pairs_bound (counts : List Nat) :
    counts.length * sumDistinctPairs counts ≥
      sumNat counts * sumNat counts - counts.length * sumNat counts := by
  have hcs : counts.length * sumSqNat counts ≥ sumNat counts * sumNat counts :=
    sum_sq_ge_sq_sum_div counts
  have hdecomp : sumDistinctPairs counts + sumNat counts = sumSqNat counts :=
    sumDistinctPairs_add_sumNat counts
  have hmul : counts.length * sumDistinctPairs counts + counts.length * sumNat counts =
      counts.length * sumSqNat counts := by
    rw [← Nat.mul_add, hdecomp]
  omega

/-- Bellare–Neven (BN06) general forking lemma in exact cross-multiplied `Nat` form:
    given `q` query-index accepting counts `counts` (`counts.length = p.q`),
    accepting numerator `acc = sumNat counts`, and rewound 2-fork numerator `frk`
    dominating the ordered-pair count (`sumDistinctPairs counts ≤ p.hSize * frk`),
    we have `q * |H| * frk ≥ acc^2 - q * acc`. -/
theorem bellare_neven_forking_core (p : ForkingParams) (counts : List Nat) (frk : Nat)
    (hlen : counts.length = p.q)
    (hfrk : sumDistinctPairs counts ≤ p.hSize * frk) :
    p.q * p.hSize * frk ≥ sumNat counts * sumNat counts - p.q * sumNat counts := by
  have hpairs := bellare_neven_pairs_bound counts
  rw [hlen] at hpairs
  have hscale : p.q * sumDistinctPairs counts ≤ p.q * (p.hSize * frk) :=
    Nat.mul_le_mul_left p.q hfrk
  have hassoc : p.q * (p.hSize * frk) = p.q * p.hSize * frk := (Nat.mul_assoc p.q p.hSize frk).symm
  omega

/-- Direct specialization of `bellare_neven_forking_core` to single-round Sigma-protocol
    rewinding (`q = 1`, e.g., Schnorr identification/signature extraction):
    `|H| * frk ≥ acc^2 - acc`. -/
theorem schnorr_rewinding_extraction_sound (hSize : Nat) (hh : hSize ≥ 1)
    (acc frk : Nat) (hfrk : acc * (acc - 1) ≤ hSize * frk) :
    hSize * frk ≥ acc * acc - acc := by
  let p : ForkingParams := ⟨1, hSize, Nat.le_refl 1, hh⟩
  have hlen : ([acc] : List Nat).length = p.q := rfl
  have hsum : sumNat [acc] = acc := by simp [sumNat]
  have hpairs : sumDistinctPairs [acc] = acc * (acc - 1) := by simp [sumDistinctPairs]
  have hfrk' : sumDistinctPairs [acc] ≤ p.hSize * frk := by
    rw [hpairs]
    exact hfrk
  have hcore := bellare_neven_forking_core p [acc] frk hlen hfrk'
  simp only [p, hsum, Nat.one_mul] at hcore
  exact hcore

/-- Exact rational (`NonNegRat`) Bellare–Neven General Forking Lemma over a sample space
    of `M ≥ 1` random-tape prefixes and `q` random-oracle queries:
    `accProb^2 / q ≤ frkProb + accProb / |H|`. -/
theorem bellare_neven_forking_rat (p : ForkingParams) (M : Nat) (hM : 0 < M)
    (counts : List Nat) (hlen : counts.length = p.q * M) :
    let acc := sumNat counts
    let pairs := sumDistinctPairs counts
    let accProb : NonNegRat := ⟨acc, M * p.hSize, Nat.mul_pos hM p.hh⟩
    let frkProb : NonNegRat := ⟨pairs, M * (p.hSize * p.hSize),
      Nat.mul_pos hM (Nat.mul_pos p.hh p.hh)⟩
    let invQ : NonNegRat := ⟨1, p.q, p.hq⟩
    let invH : NonNegRat := ⟨1, p.hSize, p.hh⟩
    (accProb.mul accProb).mul invQ ≤ frkProb.add (accProb.mul invH) := by
  intro acc pairs accProb frkProb invQ invH
  have hcs : counts.length * sumSqNat counts ≥ acc * acc := sum_sq_ge_sq_sum_div counts
  rw [hlen] at hcs
  have hdecomp : pairs + acc = sumSqNat counts := sumDistinctPairs_add_sumNat counts
  have hmain : acc * acc ≤ p.q * M * (pairs + acc) := by
    rw [hdecomp]
    exact hcs
  change ((acc * acc) * 1) * ((M * (p.hSize * p.hSize)) * ((M * p.hSize) * p.hSize)) ≤
    (pairs * ((M * p.hSize) * p.hSize) + (acc * 1) * (M * (p.hSize * p.hSize))) *
      (((M * p.hSize) * (M * p.hSize)) * p.q)
  have hfactor :
      (pairs * ((M * p.hSize) * p.hSize) + (acc * 1) * (M * (p.hSize * p.hSize))) *
        (((M * p.hSize) * (M * p.hSize)) * p.q) =
      (p.q * M * (pairs + acc)) *
        ((M * (p.hSize * p.hSize)) * ((M * p.hSize) * p.hSize)) := by
    have h1 : pairs * ((M * p.hSize) * p.hSize) + (acc * 1) * (M * (p.hSize * p.hSize)) =
        (pairs + acc) * (M * (p.hSize * p.hSize)) := by
      have hpa : (M * p.hSize) * p.hSize = M * (p.hSize * p.hSize) := Nat.mul_assoc M p.hSize p.hSize
      rw [hpa, Nat.mul_one, Nat.add_mul]
    rw [h1]
    ac_rfl
  rw [hfactor, Nat.mul_one]
  exact Nat.mul_le_mul_right _ hmain

/-!
## 3. Attema–Fehr–Klooß (AFK21) Multi-Round Tree Forking
-/

/-- A single round `(k_i, |H_i|)` of a `(k_1, ..., k_d)`-special-sound interactive protocol. -/
structure TreeRound where
  branching     : Nat
  challengeSize : Nat
  hk            : branching ≥ 1
  hh            : challengeSize ≥ 1
  deriving DecidableEq, Repr

/-- Specification of a multi-round `(k_1, ..., k_d)`-tree forking extraction
    (supporting Schnorr, MuSig2, and multi-round Bulletproofs). -/
structure TreeForkingSpec where
  rounds : List TreeRound
  deriving DecidableEq, Repr

/-- Inductive witness tree of accepting transcripts for multi-round tree extraction. -/
inductive WitnessTree where
  | leaf : Nat → WitnessTree
  | node : List WitnessTree → WitnessTree

/-- Structural `(k_1, ..., k_d)`-arity conformance predicate for a `WitnessTree`. -/
def WitnessTree.HasArities : WitnessTree → List Nat → Prop
  | .leaf _, [] => True
  | .node children, k :: ks => children.length = k ∧ ∀ c, c ∈ children → c.HasArities ks
  | _, _ => False

/-- Count the total number of accepting leaves in a `WitnessTree`. -/
def WitnessTree.leafCount : WitnessTree → Nat
  | .leaf _ => 1
  | .node children => WitnessTree.leafCount.go children
where
  go : List WitnessTree → Nat
    | [] => 0
    | c :: cs => c.leafCount + go cs

private theorem leafCountList_eq_sumNat (children : List WitnessTree) :
    WitnessTree.leafCount.go children = sumNat (children.map WitnessTree.leafCount) := by
  induction children with
  | nil => rfl
  | cons c cs ih =>
      simp only [WitnessTree.leafCount.go, List.map_cons, sumNat, ih]

private theorem sumNat_map_const {α : Type} (xs : List α) (c : Nat) :
    sumNat (xs.map (fun _ => c)) = xs.length * c := by
  induction xs with
  | nil => simp [sumNat]
  | cons _ rest ih =>
      simp only [List.map_cons, sumNat, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
      omega

/-- Every `(k_1, ..., k_d)`-witness tree contains exactly `∏ k_i` accepting leaves. -/
theorem witnessTree_leafCount_eq_prod (ks : List Nat) :
    ∀ (t : WitnessTree), t.HasArities ks → t.leafCount = prodNat ks := by
  induction ks with
  | nil =>
      intro t ht
      cases t with
      | leaf _ => rfl
      | node _ => exact False.elim ht
  | cons k rest ih =>
      intro t ht
      cases t with
      | leaf _ => exact False.elim ht
      | node children =>
          rcases ht with ⟨hlen, hchildren⟩
          simp only [WitnessTree.leafCount, leafCountList_eq_sumNat, prodNat]
          have hmap : children.map WitnessTree.leafCount =
              children.map (fun _ => prodNat rest) := by
            apply List.map_congr_left
            intro child hmem
            exact ih child (hchildren child hmem)
          rw [hmap, sumNat_map_const, hlen]

namespace TreeForkingSpec

/-- Protocol depth `d` (number of challenge rounds). -/
def depth (spec : TreeForkingSpec) : Nat := spec.rounds.length

/-- Branching factors `[k_1, ..., k_d]`. -/
def branchingFactors (spec : TreeForkingSpec) : List Nat :=
  spec.rounds.map (·.branching)

/-- Total leaf count `∏_{i=1}^d k_i` required by the `(k_1, ..., k_d)`-tree extractor. -/
def totalLeavesList : List TreeRound → Nat
  | []      => 1
  | r :: rs => r.branching * totalLeavesList rs

def totalLeaves (spec : TreeForkingSpec) : Nat :=
  totalLeavesList spec.rounds

theorem totalLeaves_eq_prod_branching (spec : TreeForkingSpec) :
    spec.totalLeaves = prodNat spec.branchingFactors := by
  unfold totalLeaves branchingFactors
  induction spec.rounds with
  | nil => rfl
  | cons r rs ih =>
      simp [totalLeavesList, prodNat, ih]

theorem totalLeaves_pos (spec : TreeForkingSpec) : 0 < spec.totalLeaves := by
  unfold totalLeaves
  induction spec.rounds with
  | nil => exact Nat.zero_lt_one
  | cons r rs ih =>
      exact Nat.mul_pos r.hk ih

/-- Single-round additive soundness error `(k_i - 1) / |H_i|`. -/
def roundError (r : TreeRound) : NonNegRat :=
  ⟨r.branching - 1, r.challengeSize, r.hh⟩

/-- Additive AFK21 soundness error bound `∑_{i=1}^d (k_i - 1) / |H_i|`. -/
def soundnessErrorList : List TreeRound → NonNegRat
  | []      => NonNegRat.zero
  | r :: rs => (roundError r).add (soundnessErrorList rs)

def soundnessError (spec : TreeForkingSpec) : NonNegRat :=
  soundnessErrorList spec.rounds

def soundnessErrorBound (spec : TreeForkingSpec) : RatBound :=
  RatBound.ofRat spec.soundnessError

/-- Product of challenge-space sizes `∏ |H_i|`. -/
def challengeProdList : List TreeRound → Nat
  | []      => 1
  | r :: rs => r.challengeSize * challengeProdList rs

theorem challengeProdList_pos (rs : List TreeRound) : 0 < challengeProdList rs := by
  induction rs with
  | nil => exact Nat.zero_lt_one
  | cons r rest ih => exact Nat.mul_pos r.hh ih

/-- Product of surviving non-collision numerators `∏ (|H_i| - (k_i - 1))`. -/
def surviveProdList : List TreeRound → Nat
  | []      => 1
  | r :: rs => (r.challengeSize - (r.branching - 1)) * surviveProdList rs

theorem surviveProdList_le_challengeProdList (rs : List TreeRound) :
    surviveProdList rs ≤ challengeProdList rs := by
  induction rs with
  | nil => exact Nat.le_refl 1
  | cons r rest ih =>
      simp only [surviveProdList, challengeProdList]
      exact Nat.mul_le_mul (Nat.sub_le r.challengeSize (r.branching - 1)) ih

/-- Exact AFK21 multi-round tree-forking error `1 - ∏_{i=1}^d (1 - (k_i - 1) / |H_i|)`. -/
def exactTreeErrorList (rs : List TreeRound) : NonNegRat :=
  ⟨challengeProdList rs - surviveProdList rs, challengeProdList rs, challengeProdList_pos rs⟩

def exactTreeError (spec : TreeForkingSpec) : NonNegRat :=
  exactTreeErrorList spec.rounds

end TreeForkingSpec

private theorem exact_step_le_add_error (a b P D : Nat)
    (hb : 0 < b) (hD : 0 < D) (hab : a ≤ b) (hPD : P ≤ D) :
    (⟨b * D - (b - a) * P, b * D, Nat.mul_pos hb hD⟩ : NonNegRat) ≤
      (⟨a, b, hb⟩ : NonNegRat).add ⟨D - P, D, hD⟩ := by
  change (b * D - (b - a) * P) * (b * D) ≤ (a * D + (D - P) * b) * (b * D)
  have hsub : b * D - (b - a) * P = a * P + b * (D - P) := by
    have hsum : (b - a) * P + (a * P + b * (D - P)) = b * D := by
      have h1 : (b - a) * P + a * P = b * P := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hab]
      have h2 : b * P + b * (D - P) = b * D := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hPD]
      omega
    omega
  have hnum : a * P + b * (D - P) ≤ a * D + (D - P) * b := by
    have h1 : a * P ≤ a * D := Nat.mul_le_mul_left a hPD
    have h2 : b * (D - P) = (D - P) * b := Nat.mul_comm b (D - P)
    omega
  rw [hsub]
  exact Nat.mul_le_mul_right (b * D) hnum

/-- Attema–Fehr–Klooß (AFK21) inductive multi-depth tree-forking theorem:
    for any `(k_1, ..., k_d)`-tree specification with `k_i - 1 ≤ |H_i|` at every round:
    1. Every witness tree has `∏ k_i = spec.totalLeaves` accepting leaves.
    2. The exact multi-round tree-forking error `1 - ∏ (1 - (k_i - 1)/|H_i|)` is bounded
       by the additive rational sum `∑ (k_i - 1) / |H_i|`. -/
theorem tree_forking_depth_bound (spec : TreeForkingSpec)
    (hvalid : ∀ r, r ∈ spec.rounds → r.branching - 1 ≤ r.challengeSize) :
    spec.totalLeaves = prodNat spec.branchingFactors ∧
    spec.exactTreeError ≤ spec.soundnessError := by
  refine ⟨spec.totalLeaves_eq_prod_branching, ?_⟩
  rcases spec with ⟨rs⟩
  dsimp only [TreeForkingSpec.exactTreeError, TreeForkingSpec.soundnessError] at hvalid ⊢
  induction rs with
  | nil =>
      change (1 - 1) * 1 ≤ 0 * 1
      simp
  | cons r rest ih =>
      have hr : r.branching - 1 ≤ r.challengeSize := hvalid r (List.Mem.head rest)
      have hrest_valid : ∀ r', r' ∈ rest → r'.branching - 1 ≤ r'.challengeSize :=
        fun r' hr' => hvalid r' (List.Mem.tail r hr')
      have hih : TreeForkingSpec.exactTreeErrorList rest ≤
          TreeForkingSpec.soundnessErrorList rest := ih hrest_valid
      have hstep : TreeForkingSpec.exactTreeErrorList (r :: rest) ≤
          (TreeForkingSpec.roundError r).add (TreeForkingSpec.exactTreeErrorList rest) := by
        exact exact_step_le_add_error
          (r.branching - 1) r.challengeSize
          (TreeForkingSpec.surviveProdList rest)
          (TreeForkingSpec.challengeProdList rest)
          r.hh (TreeForkingSpec.challengeProdList_pos rest) hr
          (TreeForkingSpec.surviveProdList_le_challengeProdList rest)
      exact NonNegRat.le_trans hstep
        (NonNegRat.add_le_add (NonNegRat.le_refl _) hih)

/-!
## 4. Executable Tree-Forking Claim Checker & Soundness Theorem
-/

/-- Declarative claim for a multi-round `(k_1, ..., k_d)`-tree forking reduction step. -/
structure TreeForkingClaim where
  spec          : TreeForkingSpec
  claimedLeaves : Nat
  claimedError  : RatBound
  deriving DecidableEq, Repr

/-- Executable kernel checker verifying (`AUD-KRN-07`):
    1. Protocol has at least one round (`!rounds.isEmpty`).
    2. Every round satisfies strict `k_i ≤ |H_i|` (so `k_i - 1 < |H_i|` and `surviveProd > 0`,
       rejecting vacuous `k_i = |H_i| + 1` claims with 100% soundness error).
    3. Claimed leaf count matches `∏ k_i = spec.totalLeaves`.
    4. Additive soundness error `∑ (k_i - 1) / |H_i|` is bounded by `claimedError`. -/
def checkTreeForkingClaim (claim : TreeForkingClaim) : Bool :=
  !claim.spec.rounds.isEmpty &&
  claim.spec.rounds.all (fun r => decide (r.branching ≤ r.challengeSize)) &&
  decide (claim.claimedLeaves = claim.spec.totalLeaves) &&
  claim.spec.soundnessErrorBound.leBool claim.claimedError

private theorem forall_of_all_rounds {rs : List TreeRound} {p : TreeRound → Bool}
    (h : rs.all p = true) : ∀ r, r ∈ rs → p r = true := by
  induction rs with
  | nil => intro r hr; cases hr
  | cons x xs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      intro r hr
      cases hr with
      | head => exact h.1
      | tail _ htail => exact ih h.2 r htail

/-- Soundness of `checkTreeForkingClaim`: every accepted tree-forking claim has exact
    leaf count `∏ k_i` and exact AFK21 tree-forking error bounded by `claimedError`. -/
theorem checkTreeForkingClaim_sound (claim : TreeForkingClaim)
    (h : checkTreeForkingClaim claim = true) :
    claim.claimedLeaves = prodNat claim.spec.branchingFactors ∧
    claim.spec.exactTreeError ≤ claim.spec.soundnessError ∧
    RatBound.ofRat claim.spec.exactTreeError ≤ claim.claimedError := by
  unfold checkTreeForkingClaim at h
  simp only [Bool.and_eq_true] at h
  have hvalid : ∀ r, r ∈ claim.spec.rounds → r.branching - 1 ≤ r.challengeSize := by
    intro r hr
    have hdec := forall_of_all_rounds h.1.1.2 r hr
    exact Nat.le_trans (Nat.sub_le r.branching 1) (of_decide_eq_true hdec)
  have hleaves_eq : claim.claimedLeaves = claim.spec.totalLeaves :=
    of_decide_eq_true h.1.2
  have hdepth := tree_forking_depth_bound claim.spec hvalid
  have hbound : claim.spec.soundnessErrorBound ≤ claim.claimedError :=
    RatBound.leBool_sound claim.spec.soundnessErrorBound claim.claimedError h.2
  have hexact_rb : RatBound.ofRat claim.spec.exactTreeError ≤ claim.spec.soundnessErrorBound := by
    refine ⟨hdepth.2, ?_⟩
    intro key
    exact NonNegRat.zero_le _
  refine ⟨?_, hdepth.2, RatBound.le_trans hexact_rb hbound⟩
  rw [hleaves_eq, hdepth.1]

end ProofOven.Kernel.TreeForking
