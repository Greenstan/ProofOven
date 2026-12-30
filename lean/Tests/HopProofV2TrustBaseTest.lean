import ProofOven.Kernel.HopProofV2
import ProofOven.Kernel.HopProof

open ProofOven.Kernel

namespace Tests.HopProofV2TrustBaseTest

def g0 : GameIr := {
  name := "G0"
  params := []
  privateState := []
  stmts := [.ret (.const (.nat 0))]
}

def g1 : GameIr := {
  name := "G1"
  params := []
  privateState := []
  stmts := [.ret (.const (.nat 0))]
}

def zeroBound : RatBound := RatBound.zero
def tinyBound : RatBound := RatBound.ofRat (NonNegRat.mkPos 1 2)

-- PC-03: arithmetic-only V2 statistical/bad-event/hcoeff evidence fails closed in Lean.
theorem pc03_statistical_birthday_fails_closed :
    (HopEvidenceV2.statisticalV2 (.birthdayBound 10 128) tinyBound).isValidFor
      [] [] g0 g1 tinyBound = false := by decide

theorem pc03_bad_event_fails_closed :
    (HopEvidenceV2.badEventV2 "bad" (.domainGuess 128) tinyBound).isValidFor
      [] [] g0 g1 tinyBound = false := by decide

theorem pc03_hcoeff_fails_closed :
    (HopEvidenceV2.hCoeffV2 "bad" (.domainGuess 128) tinyBound tinyBound).isValidFor
      [] [] g0 g1 tinyBound = false := by decide

-- UniformBijection remains the semantically replayed supported statistical rule.
theorem pc03_uniform_bijection_still_supported :
    (HopEvidenceV2.statisticalV2 (.uniformBijection []) zeroBound).isValidFor
      [] [] g0 g1 zeroBound = true := by decide

-- PC-04: V1 self-reported evidence forms fail closed in the Lean kernel mirror.
def opaqueReduction : ReductionEvidence := {
  assumptionName := "DDH"
  adversaryName := "B"
  advantageFactor := NonNegRat.one
  reductionLossTerm := zeroBound
  realEndpointTrace := none
  idealEndpointTrace := none
}

theorem pc04_opaque_reduction_fails_closed :
    (HopEvidence.assumptionReduction opaqueReduction).isValidFor zeroBound = false := by decide

theorem pc04_v1_bad_event_fails_closed :
    (HopEvidence.badEvent {
      badFlag := "bad"
      identicalOutside := true
      prBadBound := zeroBound
    }).isValidFor zeroBound = false := by decide

theorem pc04_v1_statistical_fails_closed :
    (HopEvidence.statistical {
      method := .birthdayBound
      distanceMax := zeroBound
      detail := "x"
    }).isValidFor zeroBound = false := by decide

theorem pc04_v1_lean_witness_fails_closed :
    (HopEvidence.leanWitness "Nat.add_comm").isValidFor zeroBound = false := by decide

-- PC-05: the canonical witness statement exists and is tied to exact endpoint game/loss.
def witnessStmt : Prop := HopWitnessStatement g0 g1 zeroBound

-- W1-P2-13: Broken CDH/DLOG indistinguishability game removed; advantageFactor < 1 rejected.
theorem w1_p2_13_cdh_removed :
    canonicalAssumptionGames "CDH" = none ∧ canonicalAssumptionGames "DLOG" = none := by
  decide

def halfFactorReduction : ReductionEvidence := {
  assumptionName := "DDH"
  adversaryName := "B"
  advantageFactor := NonNegRat.mkPos 1 2
  reductionLossTerm := tinyBound
  realEndpointTrace := some { lhs := .const .zero, rhs := .const .zero, steps := [] }
  idealEndpointTrace := some { lhs := .const .zero, rhs := .const .zero, steps := [] }
}

theorem w1_p2_13_v1_sub_unit_advantage_factor_rejected :
    (HopEvidence.assumptionReduction halfFactorReduction).isValidFor tinyBound = false := by
  decide

-- W1-P2-11: Unregistered InlineCall callee rejected in ProgramEquiv.
def forgedOracle : GameIr := {
  name := "O"
  params := []
  privateState := []
  stmts := [.ret (.const (.nat 99))]
}

def gCaller : GameIr := {
  name := "GCaller"
  params := []
  privateState := []
  stmts := [.oracleCall "y" "O" [], .ret (.var "y")]
}

def gInlined : GameIr := {
  name := "GInlined"
  params := []
  privateState := []
  stmts := [.assign "y" (.const (.nat 99)), .ret (.var "y")]
}

theorem w1_p2_11_unregistered_inline_call_rejected :
    (HopEvidenceV2.programEquiv [.inlineCall 0 forgedOracle]).isValidFor
      [("GCaller", gCaller), ("GInlined", gInlined)] [] gCaller gInlined zeroBound = false := by
  decide

theorem w1_p2_11_registered_inline_call_accepted :
    (HopEvidenceV2.programEquiv [.inlineCall 0 forgedOracle]).isValidFor
      [("GCaller", gCaller), ("GInlined", gInlined), ("O", forgedOracle)]
      [] gCaller gInlined zeroBound = true := by
  decide

-- W1-P2-12: privateState mismatch rejected by replayPrhlSteps.
def gPrivA : GameIr := { g0 with privateState := ["sk"] }
def gPrivB : GameIr := { g0 with privateState := [] }

theorem w1_p2_12_private_state_mismatch_rejected :
    GameIr.replayPrhlSteps gPrivA gPrivB [] = false := by
  decide

-- W1-P2-14: BijectiveSample on privateState variable observed by OracleCall rejected.
def gBijOracle : GameIr := {
  name := "GBijOracle"
  params := []
  privateState := ["k"]
  stmts := [
    .sample "k" (.bits 8),
    .oracleCall "y" "Enc" [.var "k"],
    .ret (.var "y")
  ]
}

theorem w1_p2_14_bijective_sample_private_oracle_rejected :
    GameIr.applyPrhlStep gBijOracle
      (.bijectiveSample 0 "k" "x" (.var "x") (.var "x") [] []) = none := by
  decide

-- W1-P2-08 / W1-P2-09 / W1-P2-10: CryptoExpr side-condition regression checks.
theorem w1_p2_08_effect_sample_swap_rejects_same_bound_var :
    (do
      let rule ← CryptoExpr.lookupRule "rw_effect_sample_swap"
      CryptoExpr.applyRuleRoot rule .forward
        (.app "effect_bind" [.var "a", .var "e", .app "sample" [.var "a", .var "D", .var "b"]]))
    = none := by
  decide

theorem w1_p2_08_effect_sample_swap_rejects_free_capture_in_e :
    (do
      let rule ← CryptoExpr.lookupRule "rw_effect_sample_swap"
      CryptoExpr.applyRuleRoot rule .forward
        (.app "effect_bind" [.var "y0", .var "x0", .app "sample" [.var "x0", .var "D", .var "b"]]))
    = none := by
  decide

theorem w1_p2_10_tdp_rejects_mismatched_keypair :
    (do
      let rule ← CryptoExpr.lookupRule "rw_tdp_eval_invert"
      CryptoExpr.applyRuleRoot rule .forward
        (.binOp .tdpInv (.var "td$kp$2") (.binOp .tdpEval (.var "pk$kp$1") (.var "m"))))
    = none := by
  decide

theorem w1_p2_10_tdp_accepts_matching_keypair :
    (do
      let rule ← CryptoExpr.lookupRule "rw_tdp_eval_invert"
      CryptoExpr.applyRuleRoot rule .forward
        (.binOp .tdpInv (.var "td$kp$1") (.binOp .tdpEval (.var "pk$kp$1") (.var "m"))))
    = some (.var "m") := by
  decide

theorem w1_p2_09_aead_roundtrip_rejects_sampled_key :
    (do
      let rule ← CryptoExpr.lookupRule "rw_aead_enc_dec_roundtrip"
      let sk := CryptoExpr.sample "r" "BitVec" (.var "r")
      CryptoExpr.applyRuleRoot rule .forward
        (.app "aead_dec" [sk, .var "n", .var "ad",
          .app "aead_enc" [sk, .var "n", .var "ad", .var "m"]]))
    = none := by
  decide

#print axioms pc03_statistical_birthday_fails_closed
#print axioms pc03_bad_event_fails_closed
#print axioms pc03_hcoeff_fails_closed
#print axioms pc03_uniform_bijection_still_supported
#print axioms pc04_opaque_reduction_fails_closed
#print axioms pc04_v1_bad_event_fails_closed
#print axioms pc04_v1_statistical_fails_closed
#print axioms pc04_v1_lean_witness_fails_closed

end Tests.HopProofV2TrustBaseTest
