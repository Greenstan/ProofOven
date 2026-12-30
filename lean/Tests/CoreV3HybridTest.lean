/-
  Tests.CoreV3HybridTest
  Standalone verification suite for Spec 15 Slice 4 (`Gate G-S4`):
  - Generic functor composition `HybridPKE(K: KEM, D: SymEnc)` instantiated at
    `HybridPKE(MLKEM, AES_GCM)` checked by `decide` and instantiated via
    `checkHybridCertV3_sound`.
  - All 4 Slice 4 mutants rejected by `decide` (`= false`):
    1. Dropped DEM encryption (`pair kemCt plainMsg`)
    2. Constant/reused DEM key (`pair kemCt (demEncrypt constKey plainMsg)`)
    3. Missing `Adv(KEM)` term (`claimedKemCoeff = 0`)
    4. Missing `Adv(DEM)` term (`claimedDemCoeff = 0`) & undeclared DEM assumption
  - Concrete `#eval` non-vacuity checks on `finKemDemModel 3`.
  - `#print axioms` audit confirming ONLY `[propext, Quot.sound]`.
-/

import ProofOven.Kernel.CoreV3Hybrid

open ProofOven.Kernel.CoreV3Hybrid

namespace Tests.CoreV3HybridTest

/-! ## 1. Honest `HybridPKE(MLKEM, AES_GCM)` Certificate (`Adv(KEM) + Adv(DEM)`) -/

def honestHybridCert : HybridCertV3 :=
  instantiateHybridPKE
    "HybridPKE(MLKEM, AES_GCM)"
    "KEM_IND_CPA(MLKEM)"
    "DEM_IND_CPA(AES_GCM)"
    "blake3:hybrid-mlkem-aes-gcm-v3-slice4"
    1
    1

theorem honestHybridCert_valid : checkHybridCertV3 honestHybridCert = true := by
  decide

/-- End-to-end semantic IND-CPA soundness for `HybridPKE(K, D)` over EVERY lawful
    KEM `K`, EVERY lawful DEM `D`, and EVERY isolated stateful adversary `A`. -/
theorem honest_hybrid_ind_cpa_sound (M : KemDemModel) :
    natDist (evalHybridGame M honestHybridCert.realCipherExpr)
            (evalHybridGame M honestHybridCert.idealCipherExpr) ≤
      honestHybridCert.claimedKemCoeff * kemAdv M +
      honestHybridCert.claimedDemCoeff * demAdv M :=
  checkHybridCertV3_sound honestHybridCert honestHybridCert_valid M

/-- Combined soundness theorem with exact `1/2` ideal-game balance. -/
theorem honest_hybrid_ind_cpa_full (M : KemDemModel) :
    natDist (evalHybridGame M honestHybridCert.realCipherExpr)
            (evalHybridGame M honestHybridCert.idealCipherExpr) ≤
      honestHybridCert.claimedKemCoeff * kemAdv M +
      honestHybridCert.claimedDemCoeff * demAdv M ∧
    2 * evalHybridGame M honestHybridCert.idealCipherExpr = totalHybridOutcomes M :=
  checkHybridCertV3_sound_with_ideal_half honestHybridCert honestHybridCert_valid M

/-! ## 2. All 4 Slice 4 Mutants Must Be Rejected by `decide` (`= false`) -/

/-- Mutant 1: Dropped DEM encryption (`pair kemCt plainMsg` sends plaintext directly). -/
def mutant1DroppedDem : HybridCertV3 :=
  { honestHybridCert with realCipherExpr := .pair .kemCt .plainMsg }

theorem mutant1_dropped_dem_rejected :
    checkHybridCertV3 mutant1DroppedDem = false := by
  decide

/-- Mutant 2: Constant/reused DEM key instead of `kemSsReal`. -/
def mutant2ConstKey : HybridCertV3 :=
  { honestHybridCert with realCipherExpr := .pair .kemCt (.demEncrypt .constKey .plainMsg) }

theorem mutant2_const_key_rejected :
    checkHybridCertV3 mutant2ConstKey = false := by
  decide

/-- Mutant 3: Missing `Adv(KEM)` term (`claimedKemCoeff = 0`). -/
def mutant3MissingKemAdv : HybridCertV3 :=
  { honestHybridCert with claimedKemCoeff := 0 }

theorem mutant3_missing_kem_adv_rejected :
    checkHybridCertV3 mutant3MissingKemAdv = false := by
  decide

/-- Mutant 4a: Missing `Adv(DEM)` term (`claimedDemCoeff = 0`). -/
def mutant4aMissingDemAdv : HybridCertV3 :=
  { honestHybridCert with claimedDemCoeff := 0 }

theorem mutant4a_missing_dem_adv_rejected :
    checkHybridCertV3 mutant4aMissingDemAdv = false := by
  decide

/-- Mutant 4b: Undeclared DEM assumption (only KEM assumption declared). -/
def mutant4bUndeclaredDemAssump : HybridCertV3 :=
  { honestHybridCert with assumptions := ["KEM_IND_CPA(MLKEM)"] }

theorem mutant4b_undeclared_dem_assump_rejected :
    checkHybridCertV3 mutant4bUndeclaredDemAssump = false := by
  decide

/-- Extra Mutant 5: Leaked KEM shared secret (`pair kemSsReal (demEncrypt kemSsReal plainMsg)`). -/
def mutant5LeakedKey : HybridCertV3 :=
  { honestHybridCert with
      realCipherExpr := .pair .kemSsReal (.demEncrypt .kemSsReal .plainMsg) }

theorem mutant5_leaked_key_rejected :
    checkHybridCertV3 mutant5LeakedKey = false := by
  decide

/-- Extra Mutant 6: Broken H1 hop (does not replace `kemSsReal` with `kemSsIdeal`). -/
def mutant6BrokenH1 : HybridCertV3 :=
  { honestHybridCert with
      h1CipherExpr := .pair .kemCt (.demEncrypt .kemSsReal .plainMsg) }

theorem mutant6_broken_h1_rejected :
    checkHybridCertV3 mutant6BrokenH1 = false := by
  decide

/-- Extra Mutant 7: Invalid `wrongHybridOp` in ideal ciphertext. -/
def mutant7WrongOp : HybridCertV3 :=
  { honestHybridCert with
      idealCipherExpr := .pair .kemCt (.wrongHybridOp "unverified_dem") }

theorem mutant7_wrong_op_rejected :
    checkHybridCertV3 mutant7WrongOp = false := by
  decide

/-- G2 Mutant 8a: Forged `IND_CCA2` notion claim must be rejected. -/
def mutant8aForgedNotionCca2 : HybridCertV3 :=
  { honestHybridCert with notionName := "IND_CCA2" }

theorem mutant8a_forged_notion_cca2_rejected :
    checkHybridCertV3 mutant8aForgedNotionCca2 = false := by
  decide

/-- G2 Mutant 8b: Empty `notionName` must be rejected. -/
def mutant8bEmptyNotion : HybridCertV3 :=
  { honestHybridCert with notionName := "" }

theorem mutant8b_empty_notion_rejected :
    checkHybridCertV3 mutant8bEmptyNotion = false := by
  decide

/-- G2 Mutant 8c: Blank `theoremName` must be rejected. -/
def mutant8cBlankTheorem : HybridCertV3 :=
  { honestHybridCert with theoremName := "   " }

theorem mutant8c_blank_theorem_rejected :
    checkHybridCertV3 mutant8cBlankTheorem = false := by
  decide

/-! ## 3. Concrete Non-Vacuity & Distinguishability Checks on `finKemDemModel 3` -/

def M3 : KemDemModel := finKemDemModel 3 (by decide)

theorem fin_m3_ideal_half :
    2 * hybridIdeal M3 = totalHybridOutcomes M3 :=
  hybridIdeal_half M3

theorem fin_m3_dropped_dem_wins_all :
    evalHybridGame M3 (.pair .kemCt .plainMsg) = totalHybridOutcomes M3 := by
  decide

theorem fin_m3_const_key_wins_all :
    evalHybridGame M3 (.pair .kemCt (.demEncrypt .constKey .plainMsg)) =
      totalHybridOutcomes M3 := by
  decide

#eval (hybridReal M3, hybridH1 M3, hybridIdeal M3, totalHybridOutcomes M3)
#eval (evalHybridGame M3 (.pair .kemCt .plainMsg), totalHybridOutcomes M3)

/-! ## 4. Axiom Audit (MUST be ONLY `[propext, Quot.sound]`, ZERO `sorry`) -/

#print axioms ProofOven.Kernel.CoreV3Hybrid.natDist_triangle
#print axioms ProofOven.Kernel.CoreV3Hybrid.hybrid_chain_triangle
#print axioms ProofOven.Kernel.CoreV3Hybrid.hybrid_composition_bound
#print axioms ProofOven.Kernel.CoreV3Hybrid.hybridIdeal_half
#print axioms ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3_sound
#print axioms Tests.CoreV3HybridTest.honest_hybrid_ind_cpa_sound

end Tests.CoreV3HybridTest
