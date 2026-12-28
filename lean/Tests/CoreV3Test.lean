/-
  Tests.CoreV3Test
  Standalone verification suite for Spec 15 Slice 1 (Gate G-S1a):
  - Full ElGamal IND-CPA ⇐ DDH certificate checked by `decide` and instantiated via
    `checkReductionCertV3_sound`.
  - All 6 Slice 1 mutants rejected by `decide`.
  - Concrete `#eval` sanity checks on `finGroup 5` with `breakAdv`:
    honest = 30/50, DDH-real = 30/50, DDH-ideal = 125/250, mask-dropped = 50/50.
  - `#print axioms` audit confirming ONLY `[propext, Quot.sound]`.
-/

import ProofOven.Kernel.CoreV3

open ProofOven.Kernel.CoreV3

namespace Tests.CoreV3Test

/-! ## 1. ElGamal IND-CPA ⇐ DDH Certificate (`ReductionCertV3`) -/

/-- Real IND-CPA game for ElGamal (with explicit keygen/encrypt `letBind`s and `gGen`). -/
def elgamalRealGame : CoreProg :=
  [ .sampleScalar "sk"
  , .letBind "pk" (.gPow .gGen (.var "sk"))
  , .advChoose "m0" "m1" "st1" .advInit (.var "pk")
  , .sampleBool "b"
  , .sampleScalar "r"
  , .letBind "c1" (.gPow .gGen (.var "r"))
  , .letBind "c2" (.gMul (.ite (.var "b") (.var "m1") (.var "m0")) (.gPow (.var "pk") (.var "r")))
  , .advGuess "b2" "st2" (.var "st1") (.var "c1") (.var "c2")
  , .returnBool (.eqBool (.var "b2") (.var "b"))
  ]

/-- DDH-Real composed with Reduction `R(A)`. -/
def elgamalDdhRealComposed : CoreProg :=
  [ .sampleScalar "a"
  , .sampleScalar "b_s"
  , .advChoose "m0" "m1" "st1" .advInit (.gExp (.var "a"))
  , .sampleBool "b"
  , .advGuess "b2" "st2" (.var "st1")
      (.gExp (.var "b_s"))
      (.gMul (.ite (.var "b") (.var "m1") (.var "m0")) (.gExp (.natMul (.var "a") (.var "b_s"))))
  , .returnBool (.eqBool (.var "b2") (.var "b"))
  ]

/-- DDH-Ideal composed with Reduction `R(A)`. -/
def elgamalDdhIdealComposed : CoreProg :=
  [ .sampleScalar "a"
  , .sampleScalar "b_s"
  , .sampleScalar "c"
  , .advChoose "m0" "m1" "st1" .advInit (.gExp (.var "a"))
  , .sampleBool "b"
  , .advGuess "b2" "st2" (.var "st1")
      (.gExp (.var "b_s"))
      (.gMul (.ite (.var "b") (.var "m1") (.var "m0")) (.gExp (.var "c")))
  , .returnBool (.eqBool (.var "b2") (.var "b"))
  ]

def elgamalRealSteps : List CoreStepV3 :=
  [ .rewriteExprAt 1 .genPowToExp
  , .inlineLet 1
  , .rewriteExprAt 4 .genPowToExp
  , .inlineLet 4
  , .rewriteExprAt 4 .powExp
  , .inlineLet 4
  , .swapAdjacent 2
  , .swapAdjacent 1
  , .alphaRename 0 "a"
  , .alphaRename 1 "b_s"
  ]

def elgamalIdealSteps : List CoreStepV3 :=
  [ .swapAdjacent 2
  , .swapAdjacent 3
  , .uniformGroupMask 4 (.ite (.var "b") (.var "m1") (.var "m0"))
  , .swapAdjacent 3
  , .swapAdjacent 4
  ]

def elgamalCert : ReductionCertV3 where
  realGame := elgamalRealGame
  ddhRealComposed := elgamalDdhRealComposed
  ddhIdealComposed := elgamalDdhIdealComposed
  realSteps := elgamalRealSteps
  idealSteps := elgamalIdealSteps
  coreDigest := "sha256:elgamal-ind-cpa-ddh-v3-slice1"

theorem elgamalCert_valid : checkReductionCertV3 elgamalCert = true := by decide

/-- End-to-end semantic security theorem for ElGamal IND-CPA ⇐ DDH over EVERY
    lawful cyclic group `Γ` and EVERY isolated stateful randomized adversary `A`. -/
theorem elgamal_ind_cpa_sound (Γ : CycGroup) (A : CoreAdversary Γ) :
    evalProg Γ A emptyEnv elgamalCert.realGame =
      evalProg Γ A emptyEnv elgamalCert.ddhRealComposed ∧
    2 * evalProg Γ A emptyEnv elgamalCert.ddhIdealComposed =
      totalOutcomes Γ A elgamalCert.ddhIdealComposed :=
  checkReductionCertV3_sound elgamalCert elgamalCert_valid Γ A

/-! ## 2. All 6 Slice 1 Mutants Must Fail (`decide`) -/

/-- Mutant 1: Mask dropped (`c2 = ite b m1 m0`). -/
def mutant1MaskDropped : CoreProg :=
  [ .sampleScalar "sk"
  , .letBind "pk" (.gPow .gGen (.var "sk"))
  , .advChoose "m0" "m1" "st1" .advInit (.var "pk")
  , .sampleBool "b"
  , .sampleScalar "r"
  , .letBind "c1" (.gPow .gGen (.var "r"))
  , .letBind "c2" (.ite (.var "b") (.var "m1") (.var "m0"))
  , .advGuess "b2" "st2" (.var "st1") (.var "c1") (.var "c2")
  , .returnBool (.eqBool (.var "b2") (.var "b"))
  ]

theorem mutant1_rejected :
    checkReductionCertV3 { elgamalCert with realGame := mutant1MaskDropped } = false := by
  decide

/-- Mutant 2: `sk` leaked to `A` (`A.choose` receives `sk`). -/
def mutant2LeakSk : CoreProg :=
  [ .sampleScalar "sk"
  , .letBind "pk" (.gPow .gGen (.var "sk"))
  , .advChoose "m0" "m1" "st1" .advInit (.var "sk")
  , .sampleBool "b"
  , .sampleScalar "r"
  , .letBind "c1" (.gPow .gGen (.var "r"))
  , .letBind "c2" (.gMul (.ite (.var "b") (.var "m1") (.var "m0")) (.gPow (.var "pk") (.var "r")))
  , .advGuess "b2" "st2" (.var "st1") (.var "c1") (.var "c2")
  , .returnBool (.eqBool (.var "b2") (.var "b"))
  ]

theorem mutant2_rejected :
    checkReductionCertV3 { elgamalCert with realGame := mutant2LeakSk } = false := by
  decide

/-- Mutant 3: Reduction drops `m` (`A.guess(Y, Z)`). -/
def mutant3DropM : CoreProg :=
  [ .sampleScalar "a"
  , .sampleScalar "b_s"
  , .advChoose "m0" "m1" "st1" .advInit (.gExp (.var "a"))
  , .sampleBool "b"
  , .advGuess "b2" "st2" (.var "st1")
      (.gExp (.var "b_s"))
      (.gExp (.natMul (.var "a") (.var "b_s")))
  , .returnBool (.eqBool (.var "b2") (.var "b"))
  ]

theorem mutant3_rejected :
    checkReductionCertV3 { elgamalCert with ddhRealComposed := mutant3DropM } = false := by
  decide

/-- Mutant 4: `m * pk^r` replaced by `m + pk^r` (`natAdd`). -/
def mutant4NatAdd : CoreProg :=
  [ .sampleScalar "sk"
  , .letBind "pk" (.gPow .gGen (.var "sk"))
  , .advChoose "m0" "m1" "st1" .advInit (.var "pk")
  , .sampleBool "b"
  , .sampleScalar "r"
  , .letBind "c1" (.gPow .gGen (.var "r"))
  , .letBind "c2" (.natAdd (.ite (.var "b") (.var "m1") (.var "m0")) (.gPow (.var "pk") (.var "r")))
  , .advGuess "b2" "st2" (.var "st1") (.var "c1") (.var "c2")
  , .returnBool (.eqBool (.var "b2") (.var "b"))
  ]

theorem mutant4_rejected :
    checkReductionCertV3 { elgamalCert with realGame := mutant4NatAdd } = false := by
  decide

-- Also check that `uniformGroupMask` itself rejects `natAdd` on the ideal side!
def mutant4IdealNatAdd : CoreProg :=
  [ .sampleScalar "a"
  , .sampleScalar "b_s"
  , .sampleScalar "c"
  , .advChoose "m0" "m1" "st1" .advInit (.gExp (.var "a"))
  , .sampleBool "b"
  , .advGuess "b2" "st2" (.var "st1")
      (.gExp (.var "b_s"))
      (.natAdd (.ite (.var "b") (.var "m1") (.var "m0")) (.gExp (.var "c")))
  , .returnBool (.eqBool (.var "b2") (.var "b"))
  ]

theorem mutant4_ideal_rejected :
    checkIdealHalf mutant4IdealNatAdd elgamalIdealSteps = false := by
  decide

/-- Mutant 5: Two `A.guess` calls merged into one call. -/
def mutant5TwoGuesses : CoreProg :=
  [ .advGuess "g1" "st1" .advInit .gGen .gGen
  , .advGuess "g2" "st2" (.var "st1") .gGen .gGen
  , .returnBool (.eqBool (.var "g1") (.var "g2"))
  ]

def mutant5OneGuess : CoreProg :=
  [ .advGuess "g1" "st1" .advInit .gGen .gGen
  , .returnBool (.eqBool (.var "g1") (.var "g1"))
  ]

theorem mutant5_rejected_empty :
    checkEquivSteps mutant5TwoGuesses mutant5OneGuess [] = false := by
  decide

theorem mutant5_rejected_drop :
    checkEquivSteps mutant5TwoGuesses mutant5OneGuess [.dropDeadLet 1] = false := by
  decide

theorem mutant5_rejected_inline :
    checkEquivSteps mutant5TwoGuesses mutant5OneGuess [.inlineLet 1] = false := by
  decide

/-- Mutant 6: `A.choose` / `A.guess` swapped (must NEVER be allowed by `swapAdjacent`). -/
def mutant6ChooseThenGuess : CoreProg :=
  [ .advChoose "m0" "m1" "st1" .advInit .gGen
  , .advGuess "g" "st2" .advInit .gGen .gGen
  , .returnBool (.var "g")
  ]

def mutant6GuessThenChoose : CoreProg :=
  [ .advGuess "g" "st2" .advInit .gGen .gGen
  , .advChoose "m0" "m1" "st1" .advInit .gGen
  , .returnBool (.var "g")
  ]

theorem mutant6_rejected :
    checkEquivSteps mutant6ChooseThenGuess mutant6GuessThenChoose [.swapAdjacent 0] = false := by
  decide

/-! ## 3. Concrete `#eval` Sanity Checks on `finGroup 5` with `breakAdv` -/

def G5 : CycGroup := finGroup 5 (by decide)

/-- Adversary that submits `M0 = g^0`, `M1 = g^1` and guesses `β = [c2 = g^1]`. -/
def breakAdv : CoreAdversary G5 where
  S := Unit
  R := 1
  hR := by decide
  initState := ()
  choose _ _ _ := (G5.exp 0, G5.exp 1, ())
  guess _ _ c2 _ := (G5.eqG c2 (G5.exp 1), ())

theorem eval_honest_30_50 :
    evalProg G5 breakAdv emptyEnv elgamalRealGame = 30 ∧
    totalOutcomes G5 breakAdv elgamalRealGame = 50 := by
  decide

theorem eval_ddh_real_30_50 :
    evalProg G5 breakAdv emptyEnv elgamalDdhRealComposed = 30 ∧
    totalOutcomes G5 breakAdv elgamalDdhRealComposed = 50 := by
  decide

theorem eval_ddh_ideal_125_250 :
    evalProg G5 breakAdv emptyEnv elgamalDdhIdealComposed = 125 ∧
    totalOutcomes G5 breakAdv elgamalDdhIdealComposed = 250 := by
  decide

theorem eval_mask_dropped_50_50 :
    evalProg G5 breakAdv emptyEnv mutant1MaskDropped = 50 ∧
    totalOutcomes G5 breakAdv mutant1MaskDropped = 50 := by
  decide

#eval (evalProg G5 breakAdv emptyEnv elgamalRealGame, totalOutcomes G5 breakAdv elgamalRealGame)
#eval (evalProg G5 breakAdv emptyEnv elgamalDdhRealComposed, totalOutcomes G5 breakAdv elgamalDdhRealComposed)
#eval (evalProg G5 breakAdv emptyEnv elgamalDdhIdealComposed, totalOutcomes G5 breakAdv elgamalDdhIdealComposed)
#eval (evalProg G5 breakAdv emptyEnv mutant1MaskDropped, totalOutcomes G5 breakAdv mutant1MaskDropped)

/-! ## 4. Axiom Audit (MUST be ONLY `[propext, Quot.sound]`) -/

#print axioms ProofOven.Kernel.CoreV3.checkReductionCertV3_sound
#print axioms Tests.CoreV3Test.elgamal_ind_cpa_sound

end Tests.CoreV3Test
