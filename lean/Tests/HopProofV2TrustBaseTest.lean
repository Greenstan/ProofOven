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

-- G6: V1 ReductionEvidence requires non-zero symbolic term dominating advantageFactor.
def zeroLossReduction : ReductionEvidence := {
  assumptionName := "DDH"
  adversaryName := "B"
  advantageFactor := NonNegRat.one
  reductionLossTerm := zeroBound
  realEndpointTrace := some { lhs := .const .zero, rhs := .const .zero, steps := [] }
  idealEndpointTrace := some { lhs := .const .zero, rhs := .const .zero, steps := [] }
}

theorem g6_v1_zero_loss_reduction_rejected :
    (HopEvidence.assumptionReduction zeroLossReduction).isValidFor zeroBound = false := by
  decide

def honestV1DdhReduction : ReductionEvidence := {
  assumptionName := "DDH"
  adversaryName := "B"
  advantageFactor := NonNegRat.one
  reductionLossTerm := RatBound.ofTerm "Adv_DDH" NonNegRat.one
  realEndpointTrace := some { lhs := .const .zero, rhs := .const .zero, steps := [] }
  idealEndpointTrace := some { lhs := .const .zero, rhs := .const .zero, steps := [] }
}

theorem g6_v1_honest_ddh_reduction_accepted :
    (HopEvidence.assumptionReduction honestV1DdhReduction).isValidFor
      (RatBound.ofTerm "Adv_DDH" NonNegRat.one) = true := by
  decide

-- G9 (RT-2-2): Open callee `O_Read` reading free variable `x` rejected in BOTH inlineOracleAt and inlineAllOracleCalls.
def oReadOpen : GameIr := {
  name := "O_Read"
  params := []
  privateState := []
  stmts := [.ret (.var "x")]
}

def gCallerRt22 : GameIr := {
  name := "G_RT22"
  params := []
  privateState := []
  stmts := [
    .assign "x" (.const .one),
    .oracleCall "y" "O_Read" [],
    .ret (.var "y")
  ]
}

theorem g9_rt22_open_callee_rejected_inline_step :
    GameIr.applyPrhlStep gCallerRt22 (.inlineCall 1 oReadOpen) = none := by
  decide

theorem g9_rt22_open_callee_rejected_inline_all :
    GameIr.inlineAllOracleCalls gCallerRt22 "O_Read" oReadOpen = none := by
  decide

-- G9 (RT-2-3): Callee reusing dead caller local `tmp` rejected by inlineOracleAt.
def oDeadTmp : GameIr := {
  name := "O_Tmp"
  params := []
  privateState := []
  stmts := [.assign "tmp" (.const .one), .ret (.var "tmp")]
}

def gCallerRt23 : GameIr := {
  name := "G_RT23"
  params := []
  privateState := []
  stmts := [
    .assign "tmp" (.const .zero),
    .oracleCall "out" "O_Tmp" [],
    .ret (.var "out")
  ]
}

theorem g9_rt23_dead_tmp_collision_rejected :
    GameIr.applyPrhlStep gCallerRt23 (.inlineCall 1 oDeadTmp) = none := by
  decide

-- G10 (RT-2-4): Metavariable closedness + disjoint fresh_frame / unused_frame + itree purity.
theorem g10_erasing_rule_backward_rejected :
    (do
      let rule ← CryptoExpr.lookupRule "rw_itree_reject_uniform"
      CryptoExpr.applyRuleRoot rule .backward (.app "uniform_accepted" [.var "rs0"]))
    = none := by
  decide

theorem g10_frame_fresh_comm_rejects_unused_frame :
    (do
      let rule ← CryptoExpr.lookupRule "rw_frame_fresh_comm"
      CryptoExpr.applyRuleRoot rule .forward
        (.binOp .frameSep (.app "fresh_frame" [.const .one]) (.app "unused_frame" [.const .zero])))
    = none := by
  decide

theorem g10_frame_drop_unused_rejects_fresh_frame :
    (do
      let rule ← CryptoExpr.lookupRule "rw_frame_indep_drop_unused"
      CryptoExpr.applyRuleRoot rule .forward
        (.unOp .projFst (.binOp .frameSep (.app "fresh_frame" [.const .one]) (.app "fresh_frame" [.const .zero]))))
    = none := by
  decide

theorem g10_itree_reject_uniform_rejects_sampled_k :
    (do
      let rule ← CryptoExpr.lookupRule "rw_itree_reject_uniform"
      CryptoExpr.applyRuleRoot rule .forward
        (.app "reject_cond_dist" [.var "rs0", .sample "s" "BitVec" (.var "s")]))
    = none := by
  decide

-- G13: Symmetric `reversed = true` replay on `HopEvidence.cryptoExprEquiv`.
theorem g13_reversed_crypto_expr_equiv_accepted :
    let lhs := CryptoExpr.var "m"
    let rhs := CryptoExpr.binOp .xor (.var "m") (.const .zero)
    let step : CryptoExpr.CryptoExprStep := {
      ruleId := "rw_xor_zero_right"
      dir := .forward
      path := []
      before := rhs
      after := lhs
    }
    (HopEvidence.cryptoExprEquiv lhs rhs [step] true).isValidFor zeroBound = true := by
  decide

end Tests.HopProofV2TrustBaseTest
