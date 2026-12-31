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

-- RT2-2-1: BijectiveSample parameter `s ∈ privateState` with OracleCall in tail MUST be rejected,
-- as must AlphaRename of `privateState` with OracleCall and LoopUnroll of `privateState` idxVar.
def gRt221ZeroConst : GameIr := {
  name := "G_ZeroConst"
  params := []
  privateState := ["s"]
  stmts := [
    .assign "s" (.const .zero),
    .sample "k" (.bits 8),
    .oracleCall "d" "O_Copy" [.var "k"],
    .ret (.binOp .xor (.var "k") (.var "s"))
  ]
}

def rt221CancelStep : CryptoExpr.CryptoExprStep := {
  ruleId := "rw_xor_cancel_right"
  dir := .forward
  path := []
  before := .binOp .xor (.binOp .xor (.var "u") (.var "s")) (.var "s")
  after := .var "u"
}

theorem rt2_2_1_bijective_sample_private_param_oracle_rejected :
    let xorUs := CryptoExpr.binOp .xor (.var "u") (.var "s")
    GameIr.applyPrhlStep gRt221ZeroConst
      (.bijectiveSample 1 "k" "u" xorUs xorUs [rt221CancelStep] [rt221CancelStep]) = none := by
  decide

theorem rt2_2_1_alpha_rename_private_with_oracle_rejected :
    GameIr.applyPrhlStep gRt221ZeroConst (.alphaRename "s" "s_fresh") = none := by
  decide

def gRt221LoopOracle : GameIr := {
  name := "G_LoopOracle"
  params := []
  privateState := ["i"]
  stmts := [
    .loop "2" 2 "i" [.oracleCall "d" "O_ReadIdx" []],
    .ret (.const .zero)
  ]
}

theorem rt2_2_1_loop_unroll_private_idx_oracle_rejected :
    GameIr.applyPrhlStep gRt221LoopOracle (.loopUnroll 0) = none := by
  decide

-- RT2-2-2: Duplicate `privateState` and `params` rejected in `GameIr.isValid`, `inlineOracleAt`,
-- and `inlineAllOracleCalls` (exact 1-to-1 Rust ↔ Lean parity).
def oDupPriv : GameIr := {
  name := "O_DupPriv"
  params := []
  privateState := ["s", "s"]
  stmts := [.ret (.var "s")]
}

def gDupParams : GameIr := {
  name := "G_DupParams"
  params := ["x", "x"]
  privateState := []
  stmts := [.ret (.var "x")]
}

def gRt222Caller : GameIr := {
  name := "G_RT222Caller"
  params := []
  privateState := []
  stmts := [.oracleCall "y" "O_DupPriv" [], .ret (.var "y")]
}

theorem rt2_2_2_dup_private_state_invalid :
    oDupPriv.isValid = false ∧
    gDupParams.isValid = false ∧
    GameIr.applyPrhlStep gRt222Caller (.inlineCall 0 oDupPriv) = none ∧
    GameIr.inlineAllOracleCalls gRt222Caller "O_DupPriv" oDupPriv = none := by
  decide

-- RT2-2-3: Forward `rw_itree_reject_uniform` rejects raw `Var "secret_key"` and impure
-- `indep_reject_param`, and accepts pure `indep_reject_param(...)`.
theorem rt2_2_3_itree_reject_uniform_rejects_raw_secret :
    (do
      let rule ← CryptoExpr.lookupRule "rw_itree_reject_uniform"
      CryptoExpr.applyRuleRoot rule .forward
        (.app "reject_cond_dist" [.var "rs0", .var "secret_key"]))
    = none := by
  decide

theorem rt2_2_3_itree_reject_uniform_rejects_impure_indep_param :
    (do
      let rule ← CryptoExpr.lookupRule "rw_itree_reject_uniform"
      CryptoExpr.applyRuleRoot rule .forward
        (.app "reject_cond_dist"
          [.var "rs0", .app "indep_reject_param" [.sample "s" "BitVec" (.var "s")]]))
    = none := by
  decide

theorem rt2_2_3_itree_reject_uniform_rejects_free_var_in_indep_param :
    (do
      let rule ← CryptoExpr.lookupRule "rw_itree_reject_uniform"
      CryptoExpr.applyRuleRoot rule .forward
        (.app "reject_cond_dist"
          [.var "rs0", .app "indep_reject_param" [.var "bound"]]))
    = none := by
  decide

theorem opus_r2_5_itree_reject_uniform_accepts_closed_pure_indep_param :
    (do
      let rule ← CryptoExpr.lookupRule "rw_itree_reject_uniform"
      CryptoExpr.applyRuleRoot rule .forward
        (.app "reject_cond_dist"
          [.var "rs0", .app "indep_reject_param" [.const (.nat 1)]]))
    = some (.app "uniform_accepted" [.var "rs0"]) := by
  decide

-- RT3-2-1: Canonical key-pair provenance, rerand purity, and GameIr `$kp$` validation.
theorem rt3_2_1_kem_rejects_noncanonical_prefixes :
    (do
      let rule ← CryptoExpr.lookupRule "rw_kem_encaps_decaps_roundtrip"
      CryptoExpr.applyRuleRoot rule .forward
        (.app "kem_decaps" [.var "sk_mallory$kp$1",
          .unOp .projFst (.app "kem_encaps" [.var "pk_alice$kp$1", .const .one])]))
    = none := by
  decide

theorem rt3_2_1_rerand_rejects_impure_r :
    (do
      let rule ← CryptoExpr.lookupRule "rw_paillier_rerand_dec"
      CryptoExpr.applyRuleRoot rule .forward
        (.binOp .dec (.var "sk$kp$1")
          (.app "paillier_rerand" [.var "pk$kp$1", .var "ct",
            .sample "s" "BitVec" (.var "s")])))
    = none := by
  decide

def gRt321ForgedKp : GameIr := {
  name := "G_ForgedKp"
  params := []
  privateState := []
  stmts := [
    .assign "sk_mallory$kp$1" (.const (.nat 99)),
    .ret (.var "sk_mallory$kp$1")
  ]
}

def gRt321ValidKg : GameIr := {
  name := "G_ValidKg"
  params := []
  privateState := []
  stmts := [
    .sample "seed" (.bits 128),
    .assign "pk$kp$1" (.unOp .projFst (.app "kem_keygen" [.var "seed"])),
    .assign "sk$kp$1" (.unOp .projSnd (.app "kem_keygen" [.var "seed"])),
    .ret (.var "pk$kp$1")
  ]
}

theorem rt3_2_1_game_ir_kp_validation :
    gRt321ForgedKp.isValid = false ∧ gRt321ValidKg.isValid = true := by
  decide

-- RT3-2-2: Loop `boundExpr` ↔ `boundVal` consistency & free-var closedness.
def gRt322Desync : GameIr := {
  name := "G_ZeroIterLoop"
  params := []
  privateState := []
  stmts := [
    .assign "acc" (.const .zero),
    .loop "0" 1 "i" [.assign "acc" (.const .one)],
    .ret (.var "acc")
  ]
}

def oRt322OpenLoop : GameIr := {
  name := "O_OpenLoop"
  params := []
  privateState := []
  stmts := [
    .loop "n" 0 "i" [],
    .ret (.const .zero)
  ]
}

theorem rt3_2_2_loop_bound_consistency :
    gRt322Desync.isValid = false ∧
    GameIr.applyPrhlStep gRt322Desync (.loopUnroll 1) = none ∧
    GameIr.calleeIsClosed oRt322OpenLoop = false := by
  decide

-- Opus R2-3 & R2-4: Opaque OracleCall stops `inferVarBitsRev` and blocks `bijectiveSample` free params.
def gOpusR23 : GameIr := {
  name := "G_R2_3"
  params := []
  privateState := []
  stmts := [
    .sample "u" (.bits 1),
    .oracleCall "d" "O_MutateU" [],
    .sample "k" (.bits 1),
    .ret (.binOp .xor (.var "k") (.var "u"))
  ]
}

def opusR23CancelStep : CryptoExpr.CryptoExprStep := {
  ruleId := "rw_xor_cancel_right"
  dir := .forward
  path := []
  before := .binOp .xor (.binOp .xor (.var "p") (.var "u")) (.var "u")
  after := .var "p"
}

theorem opus_r2_3_infer_bits_stops_at_oracle :
    let xorPu := CryptoExpr.binOp .xor (.var "p") (.var "u")
    GameIr.applyPrhlStep gOpusR23
      (.bijectiveSample 2 "k" "p" xorPu xorPu [opusR23CancelStep] [opusR23CancelStep]) = none := by
  decide

def gOpusR24 : GameIr := { gRt221ZeroConst with privateState := [] }

theorem opus_r2_4_bijective_sample_blocks_non_private_param_with_oracle :
    let xorUs := CryptoExpr.binOp .xor (.var "u") (.var "s")
    GameIr.applyPrhlStep gOpusR24
      (.bijectiveSample 1 "k" "u" xorUs xorUs [rt221CancelStep] [rt221CancelStep]) = none := by
  decide

-- Opus R2-6: `max_rat_bits = 4096` enforced identically in Lean `ProofCertificateV2.check` & `checkHopChain`.
def hugeRat4200 : NonNegRat :=
  NonNegRat.mkPos 1 (defaultRatBitLimit * (2 ^ 104))

def certV2HugeRat : ProofCertificateV2 := {
  schemaVersion := 2
  rigorLevel := .L3
  protocolName := "P"
  theoremName := "T"
  claimStart := "G0"
  claimEnd := "G0"
  games := [("G0", g0)]
  declaredAssumptions := []
  claimedBound := RatBound.ofRat hugeRat4200
  hops := []
  lratProofs := []
}

theorem opus_r2_6_v2_huge_rat_rejected :
    certV2HugeRat.check = false ∧
    checkHopChain [] (RatBound.ofRat hugeRat4200) = false := by
  decide

-- Control: exactly 4096 bits (`2^4096 - 1`) is accepted, `2^4096` (4097 bits) is rejected.
theorem opus_r2_6_exact_4096_boundary :
    (NonNegRat.mkPos 1 (defaultRatBitLimit - 1)).withinBitLimit = true ∧
    (NonNegRat.mkPos 1 defaultRatBitLimit).withinBitLimit = false := by
  decide

-- ============================================================================
-- G-W5 Phase 2 Batch 1 (`FAM-02`) Regression Tests
-- ============================================================================

-- EXT-GW5-79: isIndepRejectParam accepts only pure public constants.
theorem gw5_ext_79_rejects_nullary_app_and_sym :
    (do
      let rule ← CryptoExpr.lookupRule "rw_itree_reject_uniform"
      CryptoExpr.applyRuleRoot rule .forward
        (.app "reject_cond_dist" [.var "rs0", .app "indep_reject_param" [.app "secret_key" []]]))
    = none ∧
    (do
      let rule ← CryptoExpr.lookupRule "rw_itree_reject_uniform"
      CryptoExpr.applyRuleRoot rule .forward
        (.app "reject_cond_dist" [.var "rs0", .app "indep_reject_param" [.const (.sym "secret_key")]]))
    = none ∧
    (do
      let rule ← CryptoExpr.lookupRule "rw_itree_reject_uniform"
      CryptoExpr.applyRuleRoot rule .forward
        (.app "reject_cond_dist" [.var "rs0", .app "indep_reject_param" [.const .zero]]))
    = some (.app "uniform_accepted" [.var "rs0"]) ∧
    (do
      let rule ← CryptoExpr.lookupRule "rw_itree_reject_uniform"
      CryptoExpr.applyRuleRoot rule .forward
        (.app "reject_cond_dist" [.var "rs0", .app "indep_reject_param" [.const .one]]))
    = some (.app "uniform_accepted" [.var "rs0"]) := by
  decide

-- EXT-GW5-80 & EXT-GW5-101: `$kp$` provenance (unbound reads, privateState, mutation, reassign, loop, ite).
def gGw5FreeSk : GameIr := {
  name := "G_FreeSk"
  params := []
  privateState := []
  stmts := [
    .sample "seed" (.bits 128),
    .assign "pk$kp$1" (.unOp .projFst (.app "pke_keygen" [.var "seed"])),
    .ret (.app "kem_decaps" [.var "sk$kp$1", .var "pk$kp$1"])
  ]
}

def gGw5KpPriv : GameIr := {
  name := "G_KpPriv"
  params := []
  privateState := ["sk$kp$1"]
  stmts := [.ret (.const .zero)]
}

def gGw5MutatedSeed : GameIr := {
  name := "G_MutatedSeed"
  params := []
  privateState := []
  stmts := [
    .sample "seed" (.bits 128),
    .assign "pk$kp$1" (.unOp .projFst (.app "pke_keygen" [.var "seed"])),
    .assign "seed" (.const .zero),
    .assign "sk$kp$1" (.unOp .projSnd (.app "pke_keygen" [.var "seed"])),
    .ret (.var "sk$kp$1")
  ]
}

def gGw5ReassignKp : GameIr := {
  name := "G_ReassignKp"
  params := []
  privateState := []
  stmts := [
    .sample "seed" (.bits 128),
    .assign "pk$kp$1" (.unOp .projFst (.app "pke_keygen" [.var "seed"])),
    .assign "pk$kp$1" (.unOp .projFst (.app "pke_keygen" [.var "seed"])),
    .ret (.var "pk$kp$1")
  ]
}

def gGw5LoopIdxKp : GameIr := {
  name := "G_LoopIdxKp"
  params := []
  privateState := []
  stmts := [
    .loop "2" 2 "i" [.assign "pk$kp$1" (.unOp .projFst (.app "pke_keygen" [.var "i"]))],
    .ret (.const .zero)
  ]
}

def gGw5IteTaint : GameIr := {
  name := "G_IteTaint"
  params := ["c"]
  privateState := []
  stmts := [
    .sample "seed" (.bits 128),
    .assign "pk$kp$1" (.unOp .projFst (.app "pke_keygen" [.var "seed"])),
    .ite (.var "c") [.assign "seed" (.const .zero)] [],
    .assign "sk$kp$1" (.unOp .projSnd (.app "pke_keygen" [.var "seed"])),
    .ret (.var "sk$kp$1")
  ]
}

def gGw5ItePartial : GameIr := {
  name := "G_ItePartial"
  params := ["c"]
  privateState := []
  stmts := [
    .sample "seed" (.bits 128),
    .assign "pk$kp$1" (.unOp .projFst (.app "pke_keygen" [.var "seed"])),
    .ite (.var "c") [.assign "sk$kp$1" (.unOp .projSnd (.app "pke_keygen" [.var "seed"]))] [],
    .ret (.var "sk$kp$1")
  ]
}

theorem gw5_ext_80_and_101_kp_provenance :
    gGw5FreeSk.isValid = false ∧
    gGw5KpPriv.isValid = false ∧
    gGw5MutatedSeed.isValid = false ∧
    gGw5ReassignKp.isValid = false ∧
    gGw5LoopIdxKp.isValid = false ∧
    gGw5IteTaint.isValid = false ∧
    gGw5ItePartial.isValid = false ∧
    gRt321ValidKg.isValid = true := by
  decide

-- EXT-GW5-116, RT-2-2, RT-2-3, RT-2-6, RT-2-7: full-GameEnv opaque effect guards.
def gGw5AdvDae : GameIr := {
  name := "G_AdvDae"
  params := []
  privateState := []
  stmts := [
    .sample "x" (.bits 1),
    .advCall "out" "A" [] [] [],
    .ret (.var "out")
  ]
}

def gGw5OracleLocal : GameIr := {
  name := "G_OracleLocal"
  params := []
  privateState := []
  stmts := [
    .assign "x" (.const (.nat 42)),
    .oracleCall "y" "O" [],
    .ret (.var "y")
  ]
}

def gGw5OracleLoop : GameIr := {
  name := "G_OracleLoop"
  params := []
  privateState := []
  stmts := [
    .loop "2" 2 "i" [.oracleCall "y" "O" []],
    .ret (.var "y")
  ]
}

def gGw5AdvPriv : GameIr := {
  name := "G_AdvPriv"
  params := []
  privateState := ["x"]
  stmts := [
    .assign "x" (.const (.nat 42)),
    .advCall "y" "A" [] [] [],
    .ret (.var "y")
  ]
}

def gGw5AdvLoop : GameIr := {
  name := "G_AdvLoop"
  params := []
  privateState := ["i"]
  stmts := [
    .loop "2" 2 "i" [.advCall "y" "A" [] [] []],
    .ret (.var "y")
  ]
}

def gGw5BijNonPriv : GameIr := {
  name := "G_BijNonPriv"
  params := []
  privateState := []
  stmts := [
    .sample "k" (.bits 8),
    .oracleCall "y" "O" [],
    .ret (.var "k")
  ]
}

def gw5XorP1 : CryptoExpr := .binOp .xor (.var "p") (.const .one)
def gw5CancelStep : CryptoExpr.CryptoExprStep := {
  ruleId := "rw_xor_cancel_right"
  dir := .forward
  path := []
  before := .binOp .xor (.binOp .xor (.var "p") (.const .one)) (.const .one)
  after := .var "p"
}

def oGw5Tmp : GameIr := {
  name := "O"
  params := []
  privateState := []
  stmts := [.assign "tmp" (.const (.nat 5)), .ret (.var "tmp")]
}

def gGw5InlineTmp : GameIr := {
  name := "G_InlineTmp"
  params := []
  privateState := []
  stmts := [
    .oracleCall "y" "O" [],
    .oracleCall "z" "O2" [],
    .ret (.var "z")
  ]
}

def oGw5Param : GameIr := {
  name := "O"
  params := ["arg"]
  privateState := []
  stmts := [.ret (.var "arg")]
}

def gGw5InlineParam : GameIr := {
  name := "G_InlineParam"
  params := []
  privateState := []
  stmts := [
    .oracleCall "y" "O" [.const (.nat 5)],
    .oracleCall "z" "O2" [],
    .ret (.var "z")
  ]
}

def gGw5InlineClean : GameIr := {
  name := "G_InlineClean"
  params := []
  privateState := []
  stmts := [
    .oracleCall "y" "O" [.const (.nat 5)],
    .ret (.var "y")
  ]
}

theorem gw5_opaque_env_effect_guards :
    GameIr.applyPrhlStep gGw5AdvDae (.deadAssignElim 0) = none ∧
    GameIr.applyPrhlStep gGw5OracleLocal (.deadAssignElim 0) = none ∧
    GameIr.applyPrhlStep gGw5OracleLocal (.alphaRename "x" "z") = none ∧
    GameIr.applyPrhlStep gGw5OracleLoop (.loopUnroll 0) = none ∧
    GameIr.applyPrhlStep gGw5AdvPriv (.deadAssignElim 0) = none ∧
    GameIr.applyPrhlStep gGw5AdvPriv (.alphaRename "x" "z") = none ∧
    GameIr.applyPrhlStep gGw5AdvLoop (.loopUnroll 0) = none ∧
    GameIr.applyPrhlStep gGw5BijNonPriv
      (.bijectiveSample 0 "k" "p" gw5XorP1 gw5XorP1 [gw5CancelStep] [gw5CancelStep]) = none ∧
    GameIr.applyPrhlStep gGw5InlineTmp (.inlineCall 0 oGw5Tmp) = none ∧
    GameIr.applyPrhlStep gGw5InlineParam (.inlineCall 0 oGw5Param) = none ∧
    (GameIr.applyPrhlStep gGw5InlineClean (.inlineCall 0 oGw5Param)).isSome = true := by
  decide

-- EXT-GW5-220: rw_mba_neg_to_not_inc rejects untyped `.neg`.
theorem gw5_ext_220_rejects_untyped_neg :
    (do
      let rule ← CryptoExpr.lookupRule "rw_mba_neg_to_not_inc"
      CryptoExpr.applyRuleRoot rule .forward (.unOp .neg (.const (.nat 2))))
    = none ∧
    (do
      let rule ← CryptoExpr.lookupRule "rw_mba_neg_to_not_inc"
      CryptoExpr.applyRuleRoot rule .forward (.unOp .neg (.var "x")))
    = none ∧
    (do
      let rule ← CryptoExpr.lookupRule "rw_mba_not_to_neg_dec"
      CryptoExpr.applyRuleRoot rule .backward (.binOp .bvSub (.unOp .neg (.var "x")) (.const .one)))
    = none ∧
    (do
      let rule ← CryptoExpr.lookupRule "rw_mba_neg_to_not_inc"
      CryptoExpr.applyRuleRoot rule .forward (.unOp .bvNeg (.var "x")))
    = some (.binOp .bvAdd (.unOp .bvNot (.var "x")) (.const .one)) ∧
    (do
      let rule ← CryptoExpr.lookupRule "rw_mba_not_to_neg_dec"
      CryptoExpr.applyRuleRoot rule .forward (.unOp .bvNot (.var "x")))
    = some (.binOp .bvSub (.unOp .bvNeg (.var "x")) (.const .one)) := by
  decide

-- RT-5-14: CryptoConst.nat reduces in Lean `by decide` (no irreducible Nat.log2).
def gGw5NatBits (n : Nat) : GameIr := {
  name := "G_NatBits"
  params := []
  privateState := []
  stmts := [.sample "k" (.bits n), .ret (.var "k")]
}

def gw5XorNat (c : Nat) : CryptoExpr := .binOp .xor (.var "p") (.const (.nat c))
def gw5CancelNat (c : Nat) : CryptoExpr.CryptoExprStep := {
  ruleId := "rw_xor_cancel_right"
  dir := .forward
  path := []
  before := .binOp .xor (.binOp .xor (.var "p") (.const (.nat c))) (.const (.nat c))
  after := .var "p"
}

theorem gw5_rt_5_14_nat_const_bits_decide :
    (GameIr.applyPrhlStep (gGw5NatBits 8)
      (.bijectiveSample 0 "k" "p" (gw5XorNat 1) (gw5XorNat 1) [gw5CancelNat 1] [gw5CancelNat 1])).isSome = true ∧
    (GameIr.applyPrhlStep (gGw5NatBits 1)
      (.bijectiveSample 0 "k" "p" (gw5XorNat 1) (gw5XorNat 1) [gw5CancelNat 1] [gw5CancelNat 1])).isSome = true ∧
    GameIr.applyPrhlStep (gGw5NatBits 1)
      (.bijectiveSample 0 "k" "p" (gw5XorNat 2) (gw5XorNat 2) [gw5CancelNat 2] [gw5CancelNat 2]) = none ∧
    (GameIr.applyPrhlStep (gGw5NatBits 128)
      (.bijectiveSample 0 "k" "p" (gw5XorNat 1) (gw5XorNat 1) [gw5CancelNat 1] [gw5CancelNat 1])).isSome = true := by
  decide

end Tests.HopProofV2TrustBaseTest
