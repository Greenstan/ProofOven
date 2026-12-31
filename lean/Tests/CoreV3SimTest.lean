/-
  Tests.CoreV3SimTest
  Standalone verification suite for Spec 15 Slice 3 (Gate G-S3):
  - Honest OTP channel realizes `F_SMT` (leakage `["msg_len"]`) verified by `decide`
    and instantiated via `checkSimCertV3_sound`.
  - Honest Shamir 2-of-3 passive realizes `F_SecretShare` (all 3 corrupted-party
    cases `P1`, `P2`, `P3` covered over prime `q = 7`) verified by `decide` and
    instantiated via `checkSimCertV3_sound`.
  - All 4 Slice 3 mutants rejected by `decide` (`= false`):
    1. `mf04` OTP without pad (`realView = honestInput "S"`)
    2. `mf05` Missing corruption case (Shamir 2-of-3 with only 2 of 3 party cases)
    3. Simulator reading honest input (`simView = honestInput "S"`)
    4. Simulator using undeclared leakage (`simView = leakage "secret_msb"` when
       `declaredLeakage = ["msg_len"]`)
  - `#print axioms` audit confirming ONLY `[propext, Quot.sound]`.
-/

import ProofOven.Kernel.CoreV3Sim

open ProofOven.Kernel.CoreV3
open ProofOven.Kernel.CoreV3Sim

namespace Tests.CoreV3SimTest

/-! ## 1. Honest OTP Channel Realizing `F_SMT` (Leakage = `["msg_len"]`) -/

/-- Honest OTP channel passive eavesdropper case:
    Real view is `(msg_len, (m + k) % q)`; isolated simulator outputs `(msg_len, r)`. -/
def otpEavesdropCase : CorruptionCaseCert where
  caseName := "passive_eavesdropper"
  corruptedParties := []
  realSampleVar := "k"
  simSampleVar := "r"
  realView := .pair (.leakage "msg_len") (.modAdd (.honestInput "S") (.sampleVar "k"))
  simView := .pair (.leakage "msg_len") (.sampleVar "r")
  step := .pairRight (.otpUniformMask "S")

def otpCert : SimCertV3 where
  protocolName := "OTPChannel"
  functionalityName := "F_SMT"
  modulus := 256
  totalParties := 2
  threshold := 0
  declaredLeakage := ["msg_len"]
  cases := [otpEavesdropCase]
  simDigest := "blake3:otp-f-smt-slice3-v3"

theorem otpCert_valid : checkSimCertV3 otpCert = true := by decide

/-- End-to-end simulation-security theorem for OTP channel realizing `F_SMT`. -/
theorem otp_realizes_f_smt : SimCertHolds otpCert :=
  checkSimCertV3_sound otpCert otpCert_valid

/-! ## 2. Honest Shamir 2-of-3 Passive Realizing `F_SecretShare` (`q = 7`) -/

/-- Shamir 2-of-3 over `ℤ_7` (`t = 1` passive corruption threshold, `n = 3` parties):
    Dealer shares secret `D` as `f(i) = (D + a1 * i) % 7` for `i ∈ {1, 2, 3}`.
    Modular inverses mod 7: `1 * 1 ≡ 1`, `2 * 4 ≡ 1`, `3 * 5 ≡ 1` (mod 7). -/
def shamirCaseP1 : CorruptionCaseCert where
  caseName := "corrupt_P1"
  corruptedParties := [1]
  realSampleVar := "a1"
  simSampleVar := "r"
  realView := .modAdd (.honestInput "D") (.modMul (.sampleVar "a1") (.constNat 1))
  simView := .sampleVar "r"
  step := .shamirLinearMask "D" 1 1

def shamirCaseP2 : CorruptionCaseCert where
  caseName := "corrupt_P2"
  corruptedParties := [2]
  realSampleVar := "a1"
  simSampleVar := "r"
  realView := .modAdd (.honestInput "D") (.modMul (.sampleVar "a1") (.constNat 2))
  simView := .sampleVar "r"
  step := .shamirLinearMask "D" 2 4

def shamirCaseP3 : CorruptionCaseCert where
  caseName := "corrupt_P3"
  corruptedParties := [3]
  realSampleVar := "a1"
  simSampleVar := "r"
  realView := .modAdd (.honestInput "D") (.modMul (.sampleVar "a1") (.constNat 3))
  simView := .sampleVar "r"
  step := .shamirLinearMask "D" 3 5

def shamirCert : SimCertV3 where
  protocolName := "Shamir2of3Passive"
  functionalityName := "F_SecretShare"
  modulus := 7
  totalParties := 3
  threshold := 1
  declaredLeakage := []
  cases := [shamirCaseP1, shamirCaseP2, shamirCaseP3]
  simDigest := "blake3:shamir-2of3-f-secretshare-slice3-v3"

theorem shamirCert_valid : checkSimCertV3 shamirCert = true := by decide

/-- End-to-end simulation-security theorem for Shamir 2-of-3 passive realizing `F_SecretShare`. -/
theorem shamir_2of3_realizes_f_secretshare : SimCertHolds shamirCert :=
  checkSimCertV3_sound shamirCert shamirCert_valid

/-! ## 3. All 4 Slice 3 Mutants MUST Fail (`decide`) -/

/-- Mutant 1 (`mf04`): OTP without pad (`realView = honestInput "S"`). -/
def mutant1Mf04Raw : SimCertV3 :=
  { otpCert with
    cases := [{ otpEavesdropCase with
      realView := .honestInput "S"
      simView := .sampleVar "r"
      step := .otpUniformMask "S" }] }

def mutant1Mf04Paired : SimCertV3 :=
  { otpCert with
    cases := [{ otpEavesdropCase with
      realView := .pair (.leakage "msg_len") (.honestInput "S") }] }

theorem mutant1_mf04_raw_rejected : checkSimCertV3 mutant1Mf04Raw = false := by decide
theorem mutant1_mf04_paired_rejected : checkSimCertV3 mutant1Mf04Paired = false := by decide

/-- Mutant 2 (`mf05`): Missing corruption case (Shamir 2-of-3 with only 2 of 3 party cases). -/
def mutant2Mf05MissingCase : SimCertV3 :=
  { shamirCert with cases := [shamirCaseP1, shamirCaseP2] }

theorem mutant2_mf05_rejected : checkSimCertV3 mutant2Mf05MissingCase = false := by decide

/-- Mutant 3: Simulator reading honest input (`simView = honestInput "S"`). -/
def mutant3SimReadsHonest : SimCertV3 :=
  { otpCert with
    cases := [{ otpEavesdropCase with
      simView := .honestInput "S" }] }

def mutant3SimReadsHonestPaired : SimCertV3 :=
  { otpCert with
    cases := [{ otpEavesdropCase with
      simView := .pair (.leakage "msg_len") (.honestInput "S") }] }

theorem mutant3_sim_reads_honest_rejected : checkSimCertV3 mutant3SimReadsHonest = false := by decide
theorem mutant3_sim_reads_honest_paired_rejected :
    checkSimCertV3 mutant3SimReadsHonestPaired = false := by decide
theorem mutant3_isolation_predicate_false :
    simIsIsolated ["msg_len"] (.honestInput "S") = false := by decide

/-- Mutant 4: Simulator using undeclared leakage (`leakage "secret_msb"` when
    `declaredLeakage = ["msg_len"]`). -/
def mutant4UndeclaredLeakageRaw : SimCertV3 :=
  { otpCert with
    cases := [{ otpEavesdropCase with
      simView := .leakage "secret_msb" }] }

def mutant4UndeclaredLeakagePaired : SimCertV3 :=
  { otpCert with
    cases := [{ otpEavesdropCase with
      realView := .pair (.leakage "secret_msb") (.modAdd (.honestInput "S") (.sampleVar "k"))
      simView := .pair (.leakage "secret_msb") (.sampleVar "r") }] }

theorem mutant4_undeclared_leakage_raw_rejected :
    checkSimCertV3 mutant4UndeclaredLeakageRaw = false := by decide
theorem mutant4_undeclared_leakage_paired_rejected :
    checkSimCertV3 mutant4UndeclaredLeakagePaired = false := by decide
theorem mutant4_isolation_predicate_false :
    simIsIsolated ["msg_len"] (.leakage "secret_msb") = false := by decide

/-- Mutant 5 (`RT-W14-16`): Single-mask `shamirLinearMask` with `threshold = 2` or
    mismatched `partyIdx ∉ corruptedParties` MUST be rejected. -/
def mutant5ShamirThreshold2 : SimCertV3 :=
  let mkCase (i j : Nat) : CorruptionCaseCert := {
    caseName := s!"c_{i}_{j}",
    corruptedParties := [i, j],
    realSampleVar := "a1",
    simSampleVar := "r",
    realView := .modAdd (.honestInput "D") (.modMul (.sampleVar "a1") (.constNat 3)),
    simView := .sampleVar "r",
    step := .shamirLinearMask "D" 3 6
  }
  { protocolName := "Shamir3of5",
    functionalityName := "F_SecretShare",
    modulus := 17,
    totalParties := 5,
    threshold := 2,
    declaredLeakage := [],
    cases := [mkCase 1 2, mkCase 1 3, mkCase 1 4, mkCase 1 5, mkCase 2 3,
              mkCase 2 4, mkCase 2 5, mkCase 3 4, mkCase 3 5, mkCase 4 5],
    simDigest := "blake3:forged-t2-shamir" }

def mutant5ShamirWrongPartyIdx : SimCertV3 :=
  { shamirCert with
    cases := [{ shamirCaseP1 with
      realView := .modAdd (.honestInput "D") (.modMul (.sampleVar "a1") (.constNat 2)),
      step := .shamirLinearMask "D" 2 4 }, shamirCaseP2, shamirCaseP3] }

theorem mutant5_shamir_threshold2_rejected :
    checkSimCertV3 mutant5ShamirThreshold2 = false := by decide
theorem mutant5_shamir_wrong_party_idx_rejected :
    checkSimCertV3 mutant5ShamirWrongPartyIdx = false := by decide

/-! ## 4. Axiom Audit (MUST be ONLY `[propext, Quot.sound]`) -/

#print axioms ProofOven.Kernel.CoreV3Sim.simIsIsolated_independent_of_honest
#print axioms ProofOven.Kernel.CoreV3Sim.sumR_otp_mask
#print axioms ProofOven.Kernel.CoreV3Sim.sumR_shamir_mask
#print axioms ProofOven.Kernel.CoreV3Sim.checkSimCertV3_sound
#print axioms Tests.CoreV3SimTest.otp_realizes_f_smt
#print axioms Tests.CoreV3SimTest.shamir_2of3_realizes_f_secretshare

end Tests.CoreV3SimTest
