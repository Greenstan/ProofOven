/-
  ProofOven.Kernel.CoreV3Mac
  Spec 15 Slice 2 — PRF-MAC EUF-CMA with Stateful Tag Oracle, Query Log,
  Reduction Equivalence (`realEufCma == prfRealComposed`), and Exact Uniform
  Random-Function Guessing Bound (`Gate G-S2`).

  Pure core Lean 4 (ZERO Mathlib, ZERO `sorry`, ONLY `[propext, Quot.sound]`).
-/

import ProofOven.Kernel.CoreV3

namespace ProofOven.Kernel.CoreV3Mac

open ProofOven.Kernel.CoreV3

/-! ## 1. Finite-Sum Monotonicity & List Membership Helpers -/

theorem sumR_mono {n : Nat} {f g : Nat → Nat} (h : ∀ c, c < n → f c ≤ g c) :
    sumR n f ≤ sumR n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    show sumR n f + f n ≤ sumR n g + g n
    exact Nat.add_le_add (ih (fun c hc => h c (by omega))) (h n (by omega))

theorem ind_or_le_add (a b : Bool) : ind (a || b) ≤ ind a + ind b := by
  cases a <;> cases b <;> decide

/-- Exact single-tag hit count over `[0, n)`: equals `1` if `t < n` and `0` otherwise. -/
theorem sumR_ind_eq_exact (n t : Nat) :
    sumR n (fun y => ind (t == y)) = if t < n then 1 else 0 := by
  induction n with
  | zero =>
    show 0 = if t < 0 then 1 else 0
    simp
  | succ n ih =>
    show sumR n (fun y => ind (t == y)) + ind (t == n) = if t < n + 1 then 1 else 0
    rw [ih]
    by_cases hlt : t < n
    · have hne : (t == n) = false := by
        simp only [beq_eq_false_iff_ne]; omega
      have hlt' : t < n + 1 := by omega
      simp [hlt, hlt', hne, ind]
    · by_cases heq : t = n
      · subst heq
        have hlt' : t < t + 1 := by omega
        simp [hlt, hlt', ind]
      · have hne : (t == n) = false := by
          simp only [beq_eq_false_iff_ne]; exact heq
        have hnotlt' : ¬ (t < n + 1) := by omega
        simp [hlt, hnotlt', hne, ind]

theorem sumR_ind_eq_le_one (T t : Nat) :
    sumR T (fun y => ind (t == y)) ≤ 1 := by
  rw [sumR_ind_eq_exact]
  split <;> decide

/-- Exact Random-Function single-forgery bound: for any tag space size `T` and any
    guessed tag `t*`, summing over a uniform fresh random tag `y < T` gives at most `1` hit. -/
theorem rf_single_forgery_bound (T tStar : Nat) :
    sumR T (fun y => ind (y == tStar)) ≤ 1 := by
  have hcomm : (fun y => ind (y == tStar)) = (fun y => ind (tStar == y)) := by
    funext y
    by_cases h : y = tStar
    · subst h; simp
    · have h1 : (y == tStar) = false := beq_false_of_ne h
      have h2 : (tStar == y) = false := beq_false_of_ne (Ne.symm h)
      rw [h1, h2]
  rw [hcomm]
  exact sumR_ind_eq_le_one T tStar

/-- List membership on `Nat` (computable, decidable). -/
def memNat (m : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => (x == m) || memNat m xs

/-- Pairwise distinctness of a `List Nat`. -/
def noDup : List Nat → Bool
  | [] => true
  | x :: xs => !memNat x xs && noDup xs

/-- Check whether any guessed tag in `tags` equals `y`. -/
def anyTagEq (y : Nat) : List Nat → Bool
  | [] => false
  | t :: ts => (y == t) || anyTagEq y ts

/-- Union bound for `qV` guesses against a single fresh uniform random tag `y < T`. -/
theorem rf_single_tag_multi_guess_bound (T : Nat) (tags : List Nat) :
    sumR T (fun y => ind (anyTagEq y tags)) ≤ tags.length := by
  induction tags with
  | nil =>
    show sumR T (fun _ => 0) ≤ 0
    rw [sumR_const, Nat.mul_zero]
    exact Nat.le_refl 0
  | cons t ts ih =>
    have hstep : sumR T (fun y => ind ((y == t) || anyTagEq y ts)) ≤
        sumR T (fun y => ind (y == t) + ind (anyTagEq y ts)) :=
      sumR_mono (fun y _ => ind_or_le_add (y == t) (anyTagEq y ts))
    have hadd := sumR_add T (fun y => ind (y == t)) (fun y => ind (anyTagEq y ts))
    have h1 := rf_single_forgery_bound T t
    simp only [anyTagEq, List.length_cons]
    omega

/-! ## 2. Deep-Embedded MAC Expressions (`MacExpr`) & Scheme (`MacSchemeCore`) -/

/-- Deep-embedded MAC expression language supporting key, message, candidate tag,
    constant tags (mutant), PRF evaluation, key-leaking pair (mutant), tag equality,
    and opaque wrong operations. -/
inductive MacExpr where
  | msg
  | key
  | tagArg
  | constTag (c : Nat)
  | prfEval (k m : MacExpr)
  | leakPair (tag leak : MacExpr)
  | eqTag (a b : MacExpr)
  | wrongMacOp (tag : String)
  deriving Repr, DecidableEq

/-- Returns `true` iff `MacExpr.key` appears anywhere outside the key-position
    of `MacExpr.prfEval .key _`. Rejects key-leaking oracles such as
    `leakPair (prfEval key msg) key`. -/
def usesKeyOutsidePrf : MacExpr → Bool
  | .msg => false
  | .key => true
  | .tagArg => false
  | .constTag _ => false
  | .prfEval k m =>
    (match k with
     | .key => false
     | other => usesKeyOutsidePrf other) || usesKeyOutsidePrf m
  | .leakPair tag leak => usesKeyOutsidePrf tag || usesKeyOutsidePrf leak
  | .eqTag a b => usesKeyOutsidePrf a || usesKeyOutsidePrf b
  | .wrongMacOp _ => false

/-- Deep-embedded MAC scheme core description. -/
structure MacSchemeCore where
  tagExpr : MacExpr
  verifyExpr : MacExpr
  checksFreshMsg : Bool
  deriving Repr, DecidableEq

/-- Computed key-leakage predicate directly from `tagExpr`. -/
def MacSchemeCore.oracleLeaksKey (s : MacSchemeCore) : Bool :=
  usesKeyOutsidePrf s.tagExpr

/-- Checks whether `verifyExpr` is canonically `eqTag tagArg (prfEval key msg)`. -/
def MacSchemeCore.verifyChecksPrf (s : MacSchemeCore) : Bool :=
  s.verifyExpr == .eqTag .tagArg (.prfEval .key .msg)

/-- Canonical honest PRF-MAC scheme. -/
def honestPrfMacScheme : MacSchemeCore where
  tagExpr := .prfEval .key .msg
  verifyExpr := .eqTag .tagArg (.prfEval .key .msg)
  checksFreshMsg := true

/-! ## 3. Runtime Values, Expression Semantics, Lawful PRF & Isolated Oracle Adversary -/

/-- Concrete values exchanged between the MAC game, Tag oracle, and adversary. -/
inductive MacVal where
  | vNat (n : Nat)
  | vBool (b : Bool)
  | vPair (a b : MacVal)
  | vErr
  deriving Repr, DecidableEq

/-- Exact evaluation of a `MacExpr` under PRF `prf`, key `k`, message `m`, and tag `tagArg`. -/
def evalMacExpr (prf : Nat → Nat → Nat) (k m tagArg : Nat) : MacExpr → MacVal
  | .msg => .vNat m
  | .key => .vNat k
  | .tagArg => .vNat tagArg
  | .constTag c => .vNat c
  | .prfEval ke me =>
    match evalMacExpr prf k m tagArg ke, evalMacExpr prf k m tagArg me with
    | .vNat kv, .vNat mv => .vNat (prf kv mv)
    | _, _ => .vErr
  | .leakPair a b =>
    .vPair (evalMacExpr prf k m tagArg a) (evalMacExpr prf k m tagArg b)
  | .eqTag a b =>
    match evalMacExpr prf k m tagArg a, evalMacExpr prf k m tagArg b with
    | .vNat x, .vNat y => .vBool (x == y)
    | _, _ => .vErr
  | .wrongMacOp _ => .vErr

/-- Lawful keyed PRF family interface (ZERO domain truncation):
    key space `K > 0`, message domain size `D > 0`, tag space size `T > 0`. -/
structure PrfFamily where
  K : Nat
  hK : 0 < K
  D : Nat
  hD : 0 < D
  T : Nat
  hT : 0 < T
  eval : Nat → Nat → Nat
  eval_lt : ∀ k m, eval k m < T

/-- Isolated stateful randomized adversary with Tag oracle access.
    Interacts strictly via `nextQuery` / `onOracleResp`, seeing ONLY oracle responses
    on messages it queries, its own state `S`, and uniform coins in `[0, R)`.
    NEVER observes key `k` or unqueried random-function table entries. -/
structure OracleForgeAdv (D T : Nat) where
  S : Type
  R : Nat
  hR : 0 < R
  initState : Nat → S
  nextQuery : S → Option Nat
  onOracleResp : S → MacVal → S
  forgeAttempts : S → List (Nat × Nat)

/-- Stateful Tag oracle execution loop recording every queried message in `qLog`. -/
def runOraclePhase {D T : Nat} (A : OracleForgeAdv D T)
    (oracle : Nat → MacVal) : Nat → A.S → List Nat → A.S × List Nat
  | 0, st, qLog => (st, qLog)
  | fuel + 1, st, qLog =>
    match A.nextQuery st with
    | none => (st, qLog)
    | some m =>
      let resp := oracle m
      let st' := A.onOracleResp st resp
      runOraclePhase A oracle fuel st' (m :: qLog)

/-- Returns `true` iff at least one attempt `(m, t)` verifies AND (when `checksFresh = true`)
    is fresh (`!memNat m qLog`). -/
def anyAttemptWins (verify : Nat → Nat → Bool) (checksFresh : Bool)
    (qLog : List Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (m, t) :: rest =>
    let freshOk := if checksFresh then !memNat m qLog else true
    (freshOk && verify m t) || anyAttemptWins verify checksFresh qLog rest

/-! ## 4. Real EUF-CMA Game & PRF-Real Reduction Equivalence -/

/-- Exact real EUF-CMA win count over uniform keys `k < F.K` and adversary coins `r < A.R`. -/
def evalRealEufCma (F : PrfFamily) (scheme : MacSchemeCore) (qT qV : Nat)
    (A : OracleForgeAdv F.D F.T) : Nat :=
  sumR F.K (fun k =>
    sumR A.R (fun r =>
      let (stFinal, qLog) :=
        runOraclePhase A (fun m => evalMacExpr F.eval k m 0 scheme.tagExpr) qT (A.initState r) []
      let attempts := (A.forgeAttempts stFinal).take qV
      let verify := fun m t => evalMacExpr F.eval k m t scheme.verifyExpr == .vBool true
      ind (anyAttemptWins verify scheme.checksFreshMsg qLog attempts)))

/-- Total uniform outcomes in the real EUF-CMA / PRF-Real experiment (`F.K * A.R`). -/
def totalRealEufCmaOutcomes (F : PrfFamily) (A : OracleForgeAdv F.D F.T) : Nat :=
  F.K * A.R

/-- PRF-distinguisher reduction `R_MAC(A)` interacting ONLY with an abstract oracle `O : Nat → Nat`.
    Makes at most `qT` tag queries + `qV` verification queries and NEVER sees any secret key. -/
def prfReductionRun {D T : Nat} (qT qV : Nat) (A : OracleForgeAdv D T)
    (O : Nat → Nat) (r : Nat) : Bool :=
  let (stFinal, qLog) :=
    runOraclePhase A (fun m => .vNat (O m)) qT (A.initState r) []
  let attempts := (A.forgeAttempts stFinal).take qV
  anyAttemptWins (fun m t => t == O m) true qLog attempts

/-- Exact PRF-Real win count for `R_MAC(A)` when `O := F.eval k` with uniform `k < F.K`. -/
def evalPrfRealComposed (F : PrfFamily) (qT qV : Nat)
    (A : OracleForgeAdv F.D F.T) : Nat :=
  sumR F.K (fun k =>
    sumR A.R (fun r =>
      ind (prfReductionRun qT qV A (F.eval k) r)))

/-- Exact Reduction Hop Equivalence:
    Whenever `tagExpr = prfEval key msg`, `verifyExpr = eqTag tagArg (prfEval key msg)`,
    and `checksFreshMsg = true`, the real EUF-CMA experiment is identically equal to
    `PRF_Real(R_MAC(A))` for EVERY `PrfFamily` and EVERY `OracleForgeAdv`. -/
theorem realEufCma_eq_prfRealComposed (F : PrfFamily) (scheme : MacSchemeCore) (qT qV : Nat)
    (A : OracleForgeAdv F.D F.T)
    (htag : scheme.tagExpr = .prfEval .key .msg)
    (hver : scheme.verifyExpr = .eqTag .tagArg (.prfEval .key .msg))
    (hfresh : scheme.checksFreshMsg = true) :
    evalRealEufCma F scheme qT qV A = evalPrfRealComposed F qT qV A := by
  simp only [evalRealEufCma, evalPrfRealComposed, prfReductionRun, htag, hver, hfresh]
  apply sumR_congr
  intro k _
  apply sumR_congr
  intro r _
  have htagFn :
      (fun m => evalMacExpr F.eval k m 0 (.prfEval .key .msg)) =
      (fun m => .vNat (F.eval k m)) := by
    funext m; rfl
  have hverFn :
      (fun m t => evalMacExpr F.eval k m t (.eqTag .tagArg (.prfEval .key .msg)) == .vBool true) =
      (fun m t => t == F.eval k m) := by
    funext m t
    simp only [evalMacExpr]
    cases (t == F.eval k m) <;> rfl
  rw [htagFn, hverFn]

/-! ## 5. Ideal Uniform Random Function Semantics & Exact Multi-Forgery Guessing Bound -/

/-- Point update on an oracle function `f : Nat → Nat`. -/
def fnUpdate (f : Nat → Nat) (m y : Nat) : Nat → Nat :=
  fun x => if x == m then y else f x

/-- Exact finite sum over all uniform random assignments of tags in `[0, T)` to every
    message in `msgs` (total weight `T ^ msgs.length`, ZERO truncation). -/
def sumOverFresh (T : Nat) : List Nat → (Nat → Nat) → ((Nat → Nat) → Nat) → Nat
  | [], f, score => score f
  | m :: ms, f, score =>
    sumR T (fun y => sumOverFresh T ms (fnUpdate f m y) score)

theorem sumOverFresh_const (T : Nat) (msgs : List Nat) (f : Nat → Nat) (c : Nat) :
    sumOverFresh T msgs f (fun _ => c) = T ^ msgs.length * c := by
  induction msgs generalizing f with
  | nil =>
    show c = T ^ 0 * c
    rw [Nat.pow_zero, Nat.one_mul]
  | cons m ms ih =>
    simp only [sumOverFresh, List.length_cons]
    rw [sumR_congr (g := fun _ => T ^ ms.length * c) (fun y _ => ih (fnUpdate f m y))]
    rw [sumR_const, Nat.pow_succ, Nat.mul_comm (T ^ ms.length) T, Nat.mul_assoc]

theorem sumOverFresh_add (T : Nat) (msgs : List Nat) (f : Nat → Nat)
    (s1 s2 : (Nat → Nat) → Nat) :
    sumOverFresh T msgs f (fun g => s1 g + s2 g) =
      sumOverFresh T msgs f s1 + sumOverFresh T msgs f s2 := by
  induction msgs generalizing f with
  | nil => rfl
  | cons m ms ih =>
    simp only [sumOverFresh]
    rw [sumR_congr (g := fun y => sumOverFresh T ms (fnUpdate f m y) s1 +
                                  sumOverFresh T ms (fnUpdate f m y) s2)
          (fun y _ => ih (fnUpdate f m y))]
    exact sumR_add T _ _

theorem sumOverFresh_mono (T : Nat) (msgs : List Nat) (f : Nat → Nat)
    (s1 s2 : (Nat → Nat) → Nat) (h : ∀ g, s1 g ≤ s2 g) :
    sumOverFresh T msgs f s1 ≤ sumOverFresh T msgs f s2 := by
  induction msgs generalizing f with
  | nil => exact h f
  | cons m ms ih =>
    simp only [sumOverFresh]
    exact sumR_mono (fun y _ => ih (fnUpdate f m y))

theorem sumOverFresh_eval_unrelated (T : Nat) (msgs : List Nat) (f : Nat → Nat)
    (m : Nat) (h : Nat → Nat) (hnot : memNat m msgs = false) :
    sumOverFresh T msgs f (fun g => h (g m)) = T ^ msgs.length * h (f m) := by
  induction msgs generalizing f with
  | nil =>
    show h (f m) = T ^ 0 * h (f m)
    rw [Nat.pow_zero, Nat.one_mul]
  | cons u us ih =>
    simp only [memNat, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnot
    obtain ⟨hne, hnotUs⟩ := hnot
    simp only [sumOverFresh, List.length_cons]
    have hpoint : ∀ y, fnUpdate f u y m = f m := by
      intro y
      simp only [fnUpdate]
      have hne' : (m == u) = false := beq_false_of_ne (Ne.symm hne)
      rw [hne']
      rfl
    rw [sumR_congr (g := fun _ => T ^ us.length * h (f m))
          (fun y _ => by rw [ih (fnUpdate f u y) hnotUs, hpoint y])]
    rw [sumR_const, Nat.pow_succ, Nat.mul_comm (T ^ us.length) T, Nat.mul_assoc]

/-- Congruence of `sumOverFresh`: depends only on functions agreeing with `f` outside `msgs`. -/
theorem sumOverFresh_congr_outside (T : Nat) (msgs : List Nat) (f : Nat → Nat)
    (s1 s2 : (Nat → Nat) → Nat)
    (h : ∀ g, (∀ x, memNat x msgs = false → g x = f x) → s1 g = s2 g) :
    sumOverFresh T msgs f s1 = sumOverFresh T msgs f s2 := by
  induction msgs generalizing f with
  | nil =>
    exact h f (fun _ _ => rfl)
  | cons u us ih =>
    simp only [sumOverFresh]
    apply sumR_congr
    intro y _
    apply ih (fnUpdate f u y)
    intro g hg
    apply h g
    intro x hx
    simp only [memNat, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hx
    have hgu := hg x hx.2
    simp only [fnUpdate] at hgu
    have hne' : (x == u) = false := beq_false_of_ne (Ne.symm hx.1)
    rw [hne'] at hgu
    exact hgu

/-- Deduplicated list of fresh messages occurring in `attempts` outside `qLog`. -/
def freshTargetsAux (qLog seen : List Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (m, _) :: rest =>
    if !memNat m qLog && !memNat m seen then
      m :: freshTargetsAux qLog (m :: seen) rest
    else
      freshTargetsAux qLog seen rest

def freshTargets (qLog : List Nat) (attempts : List (Nat × Nat)) : List Nat :=
  freshTargetsAux qLog [] attempts

theorem freshTargetsAux_length_le (qLog seen : List Nat) (attempts : List (Nat × Nat)) :
    (freshTargetsAux qLog seen attempts).length ≤ attempts.length := by
  induction attempts generalizing seen with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    cases hd with
    | mk m t =>
      simp only [freshTargetsAux, List.length_cons]
      split
      · simp only [List.length_cons]
        exact Nat.succ_le_succ (ih (m :: seen))
      · exact Nat.le_trans (ih seen) (Nat.le_succ _)

theorem freshTargets_length_le (qLog : List Nat) (attempts : List (Nat × Nat)) :
    (freshTargets qLog attempts).length ≤ attempts.length :=
  freshTargetsAux_length_le qLog [] attempts

theorem freshTargetsAux_not_in_qLog (qLog seen : List Nat) (attempts : List (Nat × Nat)) :
    ∀ x, memNat x (freshTargetsAux qLog seen attempts) = true → memNat x qLog = false := by
  induction attempts generalizing seen with
  | nil =>
    intro x hx; cases hx
  | cons hd tl ih =>
    cases hd with
    | mk m t =>
      intro x hx
      simp only [freshTargetsAux] at hx
      split at hx
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        simp only [memNat, Bool.or_eq_true, beq_iff_eq] at hx
        rcases hx with rfl | htail
        · exact hcond.1
        · exact ih (m :: seen) x htail
      · exact ih seen x hx

theorem freshTargets_not_in_qLog (qLog : List Nat) (attempts : List (Nat × Nat)) :
    ∀ x, memNat x (freshTargets qLog attempts) = true → memNat x qLog = false :=
  freshTargetsAux_not_in_qLog qLog [] attempts

theorem freshTargetsAux_not_in_seen (qLog seen : List Nat) (attempts : List (Nat × Nat)) :
    ∀ x, memNat x (freshTargetsAux qLog seen attempts) = true → memNat x seen = false := by
  induction attempts generalizing seen with
  | nil =>
    intro x hx; cases hx
  | cons hd tl ih =>
    cases hd with
    | mk m t =>
      intro x hx
      simp only [freshTargetsAux] at hx
      split at hx
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        simp only [memNat, Bool.or_eq_true, beq_iff_eq] at hx
        rcases hx with rfl | htail
        · exact hcond.2
        · have hms := ih (m :: seen) x htail
          simp only [memNat, Bool.or_eq_false_iff] at hms
          exact hms.2
      · exact ih seen x hx

theorem freshTargetsAux_noDup (qLog seen : List Nat) (attempts : List (Nat × Nat)) :
    noDup (freshTargetsAux qLog seen attempts) = true := by
  induction attempts generalizing seen with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk m t =>
      simp only [freshTargetsAux]
      split
      · simp only [noDup, Bool.and_eq_true, Bool.not_eq_true']
        constructor
        · cases hmem : memNat m (freshTargetsAux qLog (m :: seen) tl) with
          | false => rfl
          | true =>
            have hcontra := freshTargetsAux_not_in_seen qLog (m :: seen) tl m hmem
            simp [memNat] at hcontra
        · exact ih (m :: seen)
      · exact ih seen

theorem freshTargets_noDup (qLog : List Nat) (attempts : List (Nat × Nat)) :
    noDup (freshTargets qLog attempts) = true :=
  freshTargetsAux_noDup qLog [] attempts

/-- Predicate stating every attempt's message is either already in `qLog` or in `fresh`. -/
def allFreshCovered (qLog fresh : List Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (m, _) :: rest => (memNat m qLog = true ∨ memNat m fresh = true) ∧ allFreshCovered qLog fresh rest

theorem allFreshCovered_mono (qLog f1 f2 : List Nat) (attempts : List (Nat × Nat))
    (hsub : ∀ x, memNat x f1 = true → memNat x f2 = true)
    (hcov : allFreshCovered qLog f1 attempts) :
    allFreshCovered qLog f2 attempts := by
  induction attempts with
  | nil => trivial
  | cons hd tl ih =>
    cases hd with
    | mk m t =>
      rcases hcov with ⟨hm, htl⟩
      refine ⟨?_, ih htl⟩
      rcases hm with hq | hf1
      · exact Or.inl hq
      · exact Or.inr (hsub m hf1)

def allFreshCoveredSeen (qLog seen fresh : List Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (m, _) :: rest =>
    (memNat m qLog = true ∨ memNat m seen = true ∨ memNat m fresh = true) ∧
    allFreshCoveredSeen qLog seen fresh rest

theorem freshTargetsAux_covered (qLog seen : List Nat) (attempts : List (Nat × Nat)) :
    allFreshCoveredSeen qLog seen (freshTargetsAux qLog seen attempts) attempts := by
  induction attempts generalizing seen with
  | nil => trivial
  | cons hd tl ih =>
    cases hd with
    | mk m t =>
      simp only [freshTargetsAux]
      split
      · constructor
        · exact Or.inr (Or.inr (by simp [memNat]))
        · have htl := ih (m :: seen)
          -- Lift `allFreshCoveredSeen qLog (m :: seen) tail tl` to `qLog seen (m :: tail)`
          have lift : ∀ l, allFreshCoveredSeen qLog (m :: seen) (freshTargetsAux qLog (m :: seen) tl) l →
              allFreshCoveredSeen qLog seen (m :: freshTargetsAux qLog (m :: seen) tl) l := by
            intro l hl
            induction l with
            | nil => trivial
            | cons p ps ihp =>
              cases p with
              | mk m' t' =>
                rcases hl with ⟨hm', hps⟩
                refine ⟨?_, ihp hps⟩
                rcases hm' with hq | hms | htail
                · exact Or.inl hq
                · simp only [memNat, Bool.or_eq_true, beq_iff_eq] at hms
                  rcases hms with rfl | hseen
                  · exact Or.inr (Or.inr (by simp [memNat]))
                  · exact Or.inr (Or.inl hseen)
                · exact Or.inr (Or.inr (by simp [memNat, htail]))
          exact lift tl htl
      · rename_i hcond
        constructor
        · cases hq : memNat m qLog with
          | true => exact Or.inl rfl
          | false =>
            cases hs : memNat m seen with
            | true => exact Or.inr (Or.inl rfl)
            | false =>
              exfalso
              apply hcond
              simp [hq, hs]
        · exact ih seen

theorem freshTargets_covered (qLog : List Nat) (attempts : List (Nat × Nat)) :
    allFreshCovered qLog (freshTargets qLog attempts) attempts := by
  have h := freshTargetsAux_covered qLog [] attempts
  have strip : ∀ l, allFreshCoveredSeen qLog [] (freshTargets qLog attempts) l →
      allFreshCovered qLog (freshTargets qLog attempts) l := by
    intro l hl
    induction l with
    | nil => trivial
    | cons p ps ihp =>
      cases p with
      | mk m t =>
        rcases hl with ⟨hm, hps⟩
        refine ⟨?_, ihp hps⟩
        rcases hm with hq | hnil | hf
        · exact Or.inl hq
        · cases hnil
        · exact Or.inr hf
  exact strip attempts h

/-- Pointwise sum of forgery-attempt win indicators (upper bound for disjunction). -/
def attemptSum (verify : Nat → Nat → Bool) (qLog : List Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (m, t) :: rest =>
    ind (!memNat m qLog && verify m t) + attemptSum verify qLog rest

theorem ind_anyAttemptWins_le_attemptSum (verify : Nat → Nat → Bool) (qLog : List Nat)
    (attempts : List (Nat × Nat)) :
    ind (anyAttemptWins verify true qLog attempts) ≤ attemptSum verify qLog attempts := by
  induction attempts with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    cases hd with
    | mk m t =>
      simp only [anyAttemptWins, attemptSum, ↓reduceIte]
      exact Nat.le_trans (ind_or_le_add _ _) (Nat.add_le_add_left ih _)

/-- Single forgery attempt bound over an arbitrary deduplicated fresh-message table `msgs`:
    `T * (expected wins of (m, t)) ≤ T ^ msgs.length`. -/
theorem sumOverFresh_single_attempt_bound (T : Nat) (msgs qLog : List Nat) (f : Nat → Nat)
    (m t : Nat) (hnd : noDup msgs = true)
    (hcov : memNat m qLog = true ∨ memNat m msgs = true) :
    T * sumOverFresh T msgs f (fun g => ind (!memNat m qLog && (t == g m))) ≤
      T ^ msgs.length := by
  cases hq : memNat m qLog with
  | true =>
    simp only [Bool.not_true, Bool.false_and]
    rw [show (fun _ : Nat → Nat => ind false) = (fun _ => 0) from rfl,
        sumOverFresh_const, Nat.mul_zero, Nat.mul_zero]
    exact Nat.zero_le _
  | false =>
    have hmem : memNat m msgs = true := by
      rcases hcov with hqt | hm
      · rw [hq] at hqt; cases hqt
      · exact hm
    simp only [Bool.not_false, Bool.true_and]
    clear hq hcov
    induction msgs generalizing f with
    | nil => cases hmem
    | cons u us ih =>
      simp only [noDup, Bool.and_eq_true, Bool.not_eq_true'] at hnd
      obtain ⟨huNotInUs, hndUs⟩ := hnd
      simp only [sumOverFresh, List.length_cons]
      by_cases hum : u = m
      · subst hum
        have hstep : ∀ y,
            sumOverFresh T us (fnUpdate f u y) (fun g => ind (t == g u)) =
            T ^ us.length * ind (t == y) := by
          intro y
          rw [sumOverFresh_eval_unrelated T us (fnUpdate f u y) u (fun v => ind (t == v)) huNotInUs]
          simp [fnUpdate]
        rw [sumR_congr (fun y _ => hstep y), sumR_mul_left]
        have h1 := sumR_ind_eq_le_one T t
        have h2 : T ^ us.length * sumR T (fun y => ind (t == y)) ≤ T ^ us.length * 1 :=
          Nat.mul_le_mul_left _ h1
        rw [Nat.mul_one] at h2
        have h3 : T * (T ^ us.length * sumR T (fun y => ind (t == y))) ≤ T * T ^ us.length :=
          Nat.mul_le_mul_left T h2
        rw [Nat.pow_succ, Nat.mul_comm (T ^ us.length) T]
        exact h3
      · have hmUs : memNat m us = true := by
          simp only [memNat, Bool.or_eq_true, beq_iff_eq] at hmem
          rcases hmem with rfl | htail
          · exact absurd rfl hum
          · exact htail
        rw [← sumR_mul_left]
        have hsum := sumR_mono (n := T)
          (f := fun y => T * sumOverFresh T us (fnUpdate f u y) (fun g => ind (t == g m)))
          (g := fun _ => T ^ us.length) (fun y _ => ih (fnUpdate f u y) hndUs hmUs)
        rw [sumR_const] at hsum
        rw [Nat.pow_succ, Nat.mul_comm (T ^ us.length) T]
        exact hsum

/-- Union bound over an arbitrary list of forgery attempts on a uniform random function:
    `T * (ideal forgery wins) ≤ attempts.length * T ^ freshMsgs.length`. -/
theorem rf_multi_forgery_bound (T : Nat) (qLog : List Nat) (attempts : List (Nat × Nat))
    (f : Nat → Nat) :
    T * sumOverFresh T (freshTargets qLog attempts) f
          (fun g => ind (anyAttemptWins (fun m t => t == g m) true qLog attempts)) ≤
      attempts.length * T ^ (freshTargets qLog attempts).length := by
  let msgs := freshTargets qLog attempts
  have hnd : noDup msgs = true := freshTargets_noDup qLog attempts
  have hcov : allFreshCovered qLog msgs attempts := freshTargets_covered qLog attempts
  have hmono :
      sumOverFresh T msgs f (fun g => ind (anyAttemptWins (fun m t => t == g m) true qLog attempts)) ≤
      sumOverFresh T msgs f (fun g => attemptSum (fun m t => t == g m) qLog attempts) :=
    sumOverFresh_mono T msgs f _ _ (fun g => ind_anyAttemptWins_le_attemptSum (fun m t => t == g m) qLog attempts)
  have hmul := Nat.mul_le_mul_left T hmono
  refine Nat.le_trans hmul ?_
  -- Prove `T * sumOverFresh T msgs f (attemptSum ...) ≤ l.length * T ^ msgs.length`
  suffices hgen : ∀ l, allFreshCovered qLog msgs l →
      T * sumOverFresh T msgs f (fun g => attemptSum (fun m t => t == g m) qLog l) ≤
        l.length * T ^ msgs.length by
    exact hgen attempts hcov
  intro l hl
  induction l with
  | nil =>
    simp only [attemptSum, List.length_nil, Nat.zero_mul]
    rw [sumOverFresh_const, Nat.mul_zero, Nat.mul_zero]
    exact Nat.le_refl 0
  | cons hd tl ih =>
    cases hd with
    | mk m t =>
      rcases hl with ⟨hm, htl⟩
      simp only [attemptSum, List.length_cons]
      rw [sumOverFresh_add, Nat.mul_add]
      have hhead := sumOverFresh_single_attempt_bound T msgs qLog f m t hnd hm
      have htail := ih htl
      have hcomb := Nat.add_le_add hhead htail
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (tl.length * T ^ msgs.length)]
      exact hcomb

/-! ## 6. Full Ideal RF Experiment & Equivalence with `prfReductionRun` -/

theorem runOraclePhase_acc_mem {D T : Nat} (A : OracleForgeAdv D T)
    (oracle : Nat → MacVal) (fuel : Nat) (st : A.S) (acc : List Nat) :
    ∀ x, memNat x acc = true → memNat x (runOraclePhase A oracle fuel st acc).2 = true := by
  induction fuel generalizing st acc with
  | zero => intro x hx; exact hx
  | succ fuel ih =>
    intro x hx
    simp only [runOraclePhase]
    cases A.nextQuery st with
    | none => exact hx
    | some m =>
      exact ih (A.onOracleResp st (oracle m)) (m :: acc) x (by simp [memNat, hx])

/-- Oracle congruence: if `f1` and `f2` agree on every queried message recorded in `qLog`,
    `runOraclePhase` produces the identical final state and query log. -/
theorem runOraclePhase_congr {D T : Nat} (A : OracleForgeAdv D T)
    (f1 f2 : Nat → Nat) (fuel : Nat) (st : A.S) (acc : List Nat)
    (h : ∀ m, memNat m (runOraclePhase A (fun x => .vNat (f1 x)) fuel st acc).2 = true → f1 m = f2 m) :
    runOraclePhase A (fun x => .vNat (f2 x)) fuel st acc =
    runOraclePhase A (fun x => .vNat (f1 x)) fuel st acc := by
  induction fuel generalizing st acc with
  | zero => rfl
  | succ fuel ih =>
    simp only [runOraclePhase] at h ⊢
    cases hq : A.nextQuery st with
    | none => rfl
    | some m =>
      rw [hq] at h
      dsimp only at h ⊢
      have hmInLog : memNat m (runOraclePhase A (fun x => .vNat (f1 x)) fuel
          (A.onOracleResp st (.vNat (f1 m))) (m :: acc)).2 = true :=
        runOraclePhase_acc_mem A (fun x => .vNat (f1 x)) fuel _ (m :: acc) m (by simp [memNat])
      have hfm : f1 m = f2 m := h m hmInLog
      rw [← hfm]
      exact ih (A.onOracleResp st (.vNat (f1 m))) (m :: acc) h

/-- Ideal random-function forgery win count for a single adversary coin `r` and base
    oracle table `baseRf`, normalized to uniform denominator `T ^ qV`. -/
def evalIdealRfSingleCoin (T qT qV : Nat) {D : Nat} (A : OracleForgeAdv D T)
    (baseRf : Nat → Nat) (r : Nat) : Nat :=
  let (stFinal, qLog) := runOraclePhase A (fun m => .vNat (baseRf m)) qT (A.initState r) []
  let attempts := (A.forgeAttempts stFinal).take qV
  let freshMsgs := freshTargets qLog attempts
  let wins := sumOverFresh T freshMsgs baseRf
    (fun g => ind (anyAttemptWins (fun m t => t == g m) true qLog attempts))
  wins * T ^ (qV - freshMsgs.length)

/-- Direct semantic equivalence: `evalIdealRfSingleCoin` sums `prfReductionRun qT qV A g r`
    verbatim over the uniform random fresh-message table `g`. -/
theorem evalIdealRfSingleCoin_eq_prfReduction (T qT qV : Nat) {D : Nat}
    (A : OracleForgeAdv D T) (baseRf : Nat → Nat) (r : Nat) :
    evalIdealRfSingleCoin T qT qV A baseRf r =
      let (stFinal, qLog) := runOraclePhase A (fun m => .vNat (baseRf m)) qT (A.initState r) []
      let attempts := (A.forgeAttempts stFinal).take qV
      let freshMsgs := freshTargets qLog attempts
      sumOverFresh T freshMsgs baseRf (fun g => ind (prfReductionRun qT qV A g r)) *
        T ^ (qV - freshMsgs.length) := by
  dsimp only [evalIdealRfSingleCoin]
  congr 1
  apply sumOverFresh_congr_outside
  intro g hg
  have hrun :
      runOraclePhase A (fun m => .vNat (g m)) qT (A.initState r) [] =
      runOraclePhase A (fun m => .vNat (baseRf m)) qT (A.initState r) [] := by
    apply runOraclePhase_congr
    intro m hmLog
    have hnotFresh : memNat m (freshTargets
        (runOraclePhase A (fun x => .vNat (baseRf x)) qT (A.initState r) []).2
        ((A.forgeAttempts (runOraclePhase A (fun x => .vNat (baseRf x)) qT (A.initState r) []).1).take qV)) = false := by
      cases hf : memNat m (freshTargets _ _) with
      | false => rfl
      | true =>
        have hcontra := freshTargets_not_in_qLog _ _ m hf
        rw [hmLog] at hcontra
        cases hcontra
    exact (hg m hnotFresh).symm
  simp only [prfReductionRun, hrun]

/-- Total ideal random-function forgery wins summed over all adversary coins `r < A.R`. -/
def evalIdealRfEufCma (T qT qV : Nat) {D : Nat} (A : OracleForgeAdv D T)
    (baseRf : Nat → Nat) : Nat :=
  sumR A.R (fun r => evalIdealRfSingleCoin T qT qV A baseRf r)

/-- Exact total uniform outcome count for `evalIdealRfEufCma`: `A.R * T ^ qV`. -/
def totalIdealRfOutcomes (T qV : Nat) {D : Nat} (A : OracleForgeAdv D T) : Nat :=
  A.R * T ^ qV

/-- Single-coin rational bound in the ideal RF game:
    `evalIdealRfSingleCoin T qT qV A baseRf r * boundDen ≤ T ^ qV * boundNum`
    whenever `T > 0` and `boundNum * T ≥ boundDen * qV`. -/
theorem evalIdealRfSingleCoin_bound (T qT qV boundNum boundDen : Nat)
    (hT : 0 < T) (hbound : boundNum * T ≥ boundDen * qV)
    {D : Nat} (A : OracleForgeAdv D T) (baseRf : Nat → Nat) (r : Nat) :
    evalIdealRfSingleCoin T qT qV A baseRf r * boundDen ≤ T ^ qV * boundNum := by
  dsimp only [evalIdealRfSingleCoin]
  let stQ := runOraclePhase A (fun m => .vNat (baseRf m)) qT (A.initState r) []
  let attempts := (A.forgeAttempts stQ.1).take qV
  let freshMsgs := freshTargets stQ.2 attempts
  let wins := sumOverFresh T freshMsgs baseRf
    (fun g => ind (anyAttemptWins (fun m t => t == g m) true stQ.2 attempts))
  change wins * T ^ (qV - freshMsgs.length) * boundDen ≤ T ^ qV * boundNum
  have hlen1 : freshMsgs.length ≤ attempts.length := freshTargets_length_le stQ.2 attempts
  have hlen2 : attempts.length ≤ qV := List.length_take_le qV (A.forgeAttempts stQ.1)
  have hlen : freshMsgs.length ≤ qV := Nat.le_trans hlen1 hlen2
  have hpow : T ^ freshMsgs.length * T ^ (qV - freshMsgs.length) = T ^ qV := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hlen]
  have hrf : T * wins ≤ attempts.length * T ^ freshMsgs.length :=
    rf_multi_forgery_bound T stQ.2 attempts baseRf
  have hrfQv : T * wins ≤ qV * T ^ freshMsgs.length :=
    Nat.le_trans hrf (Nat.mul_le_mul_right _ hlen2)
  have hscaled : T * (wins * T ^ (qV - freshMsgs.length)) ≤ qV * T ^ qV := by
    calc T * (wins * T ^ (qV - freshMsgs.length))
        = (T * wins) * T ^ (qV - freshMsgs.length) := by rw [Nat.mul_assoc]
      _ ≤ (qV * T ^ freshMsgs.length) * T ^ (qV - freshMsgs.length) :=
          Nat.mul_le_mul_right _ hrfQv
      _ = qV * (T ^ freshMsgs.length * T ^ (qV - freshMsgs.length)) := by rw [Nat.mul_assoc]
      _ = qV * T ^ qV := by rw [hpow]
  have hmulDen : T * (wins * T ^ (qV - freshMsgs.length) * boundDen) ≤
      T * (T ^ qV * boundNum) := by
    calc T * (wins * T ^ (qV - freshMsgs.length) * boundDen)
        = (T * (wins * T ^ (qV - freshMsgs.length))) * boundDen := by rw [← Nat.mul_assoc]
      _ ≤ (qV * T ^ qV) * boundDen := Nat.mul_le_mul_right boundDen hscaled
      _ = (boundDen * qV) * T ^ qV := by
          rw [Nat.mul_comm (qV * T ^ qV) boundDen, ← Nat.mul_assoc]
      _ ≤ (boundNum * T) * T ^ qV := Nat.mul_le_mul_right (T ^ qV) hbound
      _ = T * (T ^ qV * boundNum) := by
          rw [Nat.mul_comm boundNum T, Nat.mul_assoc, Nat.mul_comm boundNum (T ^ qV)]
  exact Nat.le_of_mul_le_mul_left hmulDen hT

/-- Full ideal RF EUF-CMA bound across all adversary coins `r < A.R`. -/
theorem evalIdealRfEufCma_bound (T qT qV boundNum boundDen : Nat)
    (hT : 0 < T) (hbound : boundNum * T ≥ boundDen * qV)
    {D : Nat} (A : OracleForgeAdv D T) (baseRf : Nat → Nat) :
    evalIdealRfEufCma T qT qV A baseRf * boundDen ≤
      totalIdealRfOutcomes T qV A * boundNum := by
  simp only [evalIdealRfEufCma, totalIdealRfOutcomes]
  rw [Nat.mul_comm _ boundDen, ← sumR_mul_left]
  have hsum := sumR_mono (n := A.R)
    (f := fun r => boundDen * evalIdealRfSingleCoin T qT qV A baseRf r)
    (g := fun _ => T ^ qV * boundNum)
    (fun r _ => by
      dsimp only
      rw [Nat.mul_comm boundDen]
      exact evalIdealRfSingleCoin_bound T qT qV boundNum boundDen hT hbound A baseRf r)
  rw [sumR_const, ← Nat.mul_assoc] at hsum
  exact hsum

/-! ## 7. `EufCmaCertV3`, Decidable Checker, and End-to-End Soundness Theorem -/

/-- Spec 15 Slice 2 semantic certificate for PRF-MAC EUF-CMA (`Gate G-S2`, `Opus:RT-4-7`). -/
structure EufCmaCertV3 where
  schemaVersion : Nat := 3
  kind : String := "euf_cma"
  theoremName : String := "euf_cma_theorem"
  schemeName : String := "MacScheme"
  notionName : String := "EUF_CMA"
  assumptionName : String := "PRF"
  reductionName : String := "PrfMacReduction"
  tagExpr : MacExpr
  verifyExpr : MacExpr
  checksFreshMsg : Bool
  tagBits : Nat
  qT : Nat
  qV : Nat
  claimedGuessNum : Nat
  claimedGuessDen : Nat
  coreDigest : String
  deriving Repr, DecidableEq

/-- Mirror of Rust `core_v3_mac.rs` assumption check: accepts only `PRF` or `PRF(...)`. -/
def prfAssumptionOk (s : String) : Bool :=
  let u := strToUpper s
  (u == "PRF") || strStartsWith u "PRF("

/-- Extract the underlying `MacSchemeCore` from a certificate. -/
def EufCmaCertV3.toScheme (cert : EufCmaCertV3) : MacSchemeCore where
  tagExpr := cert.tagExpr
  verifyExpr := cert.verifyExpr
  checksFreshMsg := cert.checksFreshMsg

/-- Computable, decidable Slice 2 EUF-CMA certificate checker (`R2-LEAN-11`, `DEEP-KRN-RO1`, `Opus:RT-4-7`):
    0. `schemaVersion == 3`, `kind == "euf_cma"`, non-blank metadata,
       `notionName ∈ {"EUF_CMA", "UF_CMA"}`, `assumptionName` is `PRF`/`PRF(...)`
    1. `tagExpr == prfEval key msg` (rejects constant tags & key-leaking oracles)
    2. `!usesKeyOutsidePrf tagExpr` (explicit key-isolation guard)
    3. `verifyExpr == eqTag tagArg (prfEval key msg)`
    4. `checksFreshMsg == true` (rejects missing `not (m in Q)`)
    5. `tagBits > 0 && qV > 0 && claimedGuessDen > 0` (rejects `tagBits = 0`)
    6. `!isBlankStr coreDigest` (binds certificate to source digest)
    7. Exact rational guessing bound `claimedGuessNum * 2^tagBits >= claimedGuessDen * qV`.
    Note: `OracleForgeAdv` models adaptive `Tag` queries followed by non-adaptive batch
    `Verify` forgery attempts (`forgeAttempts`). -/
def checkEufCmaCertV3 (cert : EufCmaCertV3) : Bool :=
  (cert.schemaVersion == 3) &&
  (cert.kind == "euf_cma") &&
  !isBlankStr cert.theoremName &&
  !isBlankStr cert.schemeName &&
  (cert.notionName == "EUF_CMA" || cert.notionName == "UF_CMA") &&
  prfAssumptionOk cert.assumptionName &&
  !isBlankStr cert.reductionName &&
  (cert.tagExpr == .prfEval .key .msg) &&
  !usesKeyOutsidePrf cert.tagExpr &&
  (cert.verifyExpr == .eqTag .tagArg (.prfEval .key .msg)) &&
  cert.checksFreshMsg &&
  (cert.tagBits > 0) &&
  (cert.qV > 0) &&
  (cert.claimedGuessDen > 0) &&
  !isBlankStr cert.coreDigest &&
  (cert.claimedGuessNum * (2 ^ cert.tagBits) >= cert.claimedGuessDen * cert.qV)

/-- Main Soundness Theorem for Slice 2 (`checkEufCmaCertV3_sound`):
    Whenever `checkEufCmaCertV3 cert = true`:
    1. For EVERY lawful PRF family `F` and EVERY isolated stateful oracle adversary `A`,
       `evalRealEufCma F cert.toScheme cert.qT cert.qV A = evalPrfRealComposed F cert.qT cert.qV A`.
    2. For EVERY message domain `D`, EVERY isolated stateful oracle adversary `A` making
       at most `cert.qV` forgery attempts on fresh messages, and EVERY base oracle table `baseRf`,
       `evalIdealRfEufCma (2 ^ cert.tagBits) cert.qT cert.qV A baseRf * cert.claimedGuessDen ≤
        totalIdealRfOutcomes (2 ^ cert.tagBits) cert.qV A * cert.claimedGuessNum`.
    3. For EVERY list `tags` of at most `cert.qV` tag guesses against a uniform fresh tag `y < 2^tagBits`,
       `sumR (2 ^ cert.tagBits) (fun y => ind (anyTagEq y tags)) * cert.claimedGuessDen ≤
        (2 ^ cert.tagBits) * cert.claimedGuessNum`. -/
theorem checkEufCmaCertV3_sound (cert : EufCmaCertV3)
    (h : checkEufCmaCertV3 cert = true) :
    (∀ (F : PrfFamily) (A : OracleForgeAdv F.D F.T),
      evalRealEufCma F cert.toScheme cert.qT cert.qV A =
        evalPrfRealComposed F cert.qT cert.qV A) ∧
    (∀ (D : Nat) (A : OracleForgeAdv D (2 ^ cert.tagBits)) (baseRf : Nat → Nat),
      evalIdealRfEufCma (2 ^ cert.tagBits) cert.qT cert.qV A baseRf * cert.claimedGuessDen ≤
        totalIdealRfOutcomes (2 ^ cert.tagBits) cert.qV A * cert.claimedGuessNum) ∧
    (∀ (tags : List Nat), tags.length ≤ cert.qV →
      sumR (2 ^ cert.tagBits) (fun y => ind (anyTagEq y tags)) * cert.claimedGuessDen ≤
        (2 ^ cert.tagBits) * cert.claimedGuessNum) := by
  simp only [checkEufCmaCertV3, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
             Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, htag⟩, _⟩, hver⟩, hfresh⟩, _htagBits⟩, _hqV⟩, _hden⟩, _hdig⟩, hbound⟩ := h
  have hTpos : 0 < 2 ^ cert.tagBits := Nat.pow_pos (by decide : 0 < 2)
  refine ⟨?_, ?_, ?_⟩
  · intro F A
    exact realEufCma_eq_prfRealComposed F cert.toScheme cert.qT cert.qV A htag hver hfresh
  · intro D A baseRf
    exact evalIdealRfEufCma_bound (2 ^ cert.tagBits) cert.qT cert.qV
      cert.claimedGuessNum cert.claimedGuessDen hTpos hbound A baseRf
  · intro tags hlen
    have h1 := rf_single_tag_multi_guess_bound (2 ^ cert.tagBits) tags
    have h2 : sumR (2 ^ cert.tagBits) (fun y => ind (anyTagEq y tags)) ≤ cert.qV :=
      Nat.le_trans h1 hlen
    have h3 : sumR (2 ^ cert.tagBits) (fun y => ind (anyTagEq y tags)) * cert.claimedGuessDen ≤
        cert.qV * cert.claimedGuessDen := Nat.mul_le_mul_right _ h2
    have h4 : cert.qV * cert.claimedGuessDen = cert.claimedGuessDen * cert.qV := Nat.mul_comm _ _
    have h5 : cert.claimedGuessNum * 2 ^ cert.tagBits = 2 ^ cert.tagBits * cert.claimedGuessNum :=
      Nat.mul_comm _ _
    omega

/-- Unified EUF-CMA + PRF + Guessing Bound Corollary (`R2-LEAN-11`):
    directly connects the real EUF-CMA winning probability of `A` against any PRF family `F`
    with tag space `F.T = 2 ^ cert.tagBits` to the PRF distinguishing gap plus the exact
    guessing bound `claimedGuessNum / claimedGuessDen`:
      `Pr[EUF-CMA_F(A)] ≤ |Pr[PRF_real] - Pr[RF_ideal]| + claimedGuessNum / claimedGuessDen`
    (stated in exact cross-multiplied `Nat` arithmetic with zero division or rounding). -/
theorem checkEufCmaCertV3_unified_sound (cert : EufCmaCertV3)
    (h : checkEufCmaCertV3 cert = true)
    (F : PrfFamily) (hT : F.T = 2 ^ cert.tagBits)
    (A : OracleForgeAdv F.D (2 ^ cert.tagBits)) (baseRf : Nat → Nat) :
    let realWins := evalRealEufCma F cert.toScheme cert.qT cert.qV (hT ▸ A)
    let prfRealWins := evalPrfRealComposed F cert.qT cert.qV (hT ▸ A)
    let idealWins := evalIdealRfEufCma (2 ^ cert.tagBits) cert.qT cert.qV A baseRf
    let totalReal := F.K * A.R
    let totalIdeal := totalIdealRfOutcomes (2 ^ cert.tagBits) cert.qV A
    realWins = prfRealWins ∧
    realWins * totalIdeal * cert.claimedGuessDen ≤
      (if prfRealWins * totalIdeal ≥ idealWins * totalReal
       then prfRealWins * totalIdeal - idealWins * totalReal
       else 0) * cert.claimedGuessDen +
      totalReal * (totalIdeal * cert.claimedGuessNum) := by
  have ⟨h1, h2, _⟩ := checkEufCmaCertV3_sound cert h
  have hEq : evalRealEufCma F cert.toScheme cert.qT cert.qV (hT ▸ A) =
      evalPrfRealComposed F cert.qT cert.qV (hT ▸ A) := h1 F (hT ▸ A)
  have hIdeal : evalIdealRfEufCma (2 ^ cert.tagBits) cert.qT cert.qV A baseRf * cert.claimedGuessDen ≤
      totalIdealRfOutcomes (2 ^ cert.tagBits) cert.qV A * cert.claimedGuessNum := h2 F.D A baseRf
  refine ⟨hEq, ?_⟩
  dsimp only
  rw [hEq]
  let pR := evalPrfRealComposed F cert.qT cert.qV (hT ▸ A)
  let iW := evalIdealRfEufCma (2 ^ cert.tagBits) cert.qT cert.qV A baseRf
  let tR := F.K * A.R
  let tI := totalIdealRfOutcomes (2 ^ cert.tagBits) cert.qV A
  have hmul : iW * tR * cert.claimedGuessDen ≤ tR * (tI * cert.claimedGuessNum) := by
    calc iW * tR * cert.claimedGuessDen
        = tR * (iW * cert.claimedGuessDen) := by ac_rfl
      _ ≤ tR * (tI * cert.claimedGuessNum) := Nat.mul_le_mul_left tR hIdeal
  split
  · rename_i hge
    have hsub : (pR * tI - iW * tR) * cert.claimedGuessDen + iW * tR * cert.claimedGuessDen =
        pR * tI * cert.claimedGuessDen := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hge]
    rw [← hsub]
    exact Nat.add_le_add_left hmul _
  · rename_i hlt
    have hle : pR * tI ≤ iW * tR := Nat.le_of_not_ge hlt
    have hstep : pR * tI * cert.claimedGuessDen ≤ iW * tR * cert.claimedGuessDen :=
      Nat.mul_le_mul_right cert.claimedGuessDen hle
    exact Nat.le_trans hstep (Nat.le_trans hmul (Nat.le_add_left _ _))

end ProofOven.Kernel.CoreV3Mac
