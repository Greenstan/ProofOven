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

#print axioms pc03_statistical_birthday_fails_closed
#print axioms pc03_bad_event_fails_closed
#print axioms pc03_hcoeff_fails_closed
#print axioms pc03_uniform_bijection_still_supported
#print axioms pc04_opaque_reduction_fails_closed
#print axioms pc04_v1_bad_event_fails_closed
#print axioms pc04_v1_statistical_fails_closed
#print axioms pc04_v1_lean_witness_fails_closed

end Tests.HopProofV2TrustBaseTest
