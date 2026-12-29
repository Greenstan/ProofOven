/-
  Tests.CoreV3CorrectTest
  Standalone verification suite for Phase 11 Step 7 (Wave 7):
  - Tier D L3 scheme correctness (`<Scheme>_correct`) certificates for hand-written
    `encrypt`/`decrypt` pairs, checked by `ProofOven.Kernel.CoreV3Correct.checkProof`.
  - Finite small-domain schemes proved by kernel exhaustion (`CorrectProof.exhaustive`).
  - XOR/OTP and modular-additive ciphers proved by the algebraic lemmas
    (`xorScalar`, `xorListScalarKey`, `xorZipKey`, `addModScalar`,
    `addModListScalarKey`, `addModZipKey`).
  - Wrong-decrypt mutants are rejected by `decide` (`checkProof = false`).
  - `#print axioms` audit confirming ONLY `[propext, Quot.sound]`.
-/

import ProofOven.Kernel.CoreV3Correct

open ProofOven.Kernel.CoreV3Correct

namespace Tests.CoreV3CorrectTest

/-! ## 1. Finite small-domain cipher: exhausted by the Lean kernel -/

/-- `Z_5` shift cipher: encrypt `(m + k) % 5`, decrypt `((c + 5) - k) % 5`. -/
def shiftZ5Scheme : CCScheme :=
  { schemeName := "ShiftZ5"
    kind := .symEnc
    keyDomain := .nat 5
    msgDomain := .nat 5
    encrypt := { params := ["m", "k"]
                 body := .mod (.add (.var "m") (.var "k")) (.natLit 5)
                 precondition := none }
    decrypt := { params := ["c", "k"]
                 body := .mod (.sub (.add (.var "c") (.natLit 5)) (.var "k")) (.natLit 5)
                 precondition := none } }

theorem shiftZ5_valid : checkProof shiftZ5Scheme .exhaustive = true := by
  decide

theorem shiftZ5_correct : CorrectObligation shiftZ5Scheme :=
  checkProof_sound shiftZ5Scheme .exhaustive shiftZ5_valid

/-- Off-by-one decrypt mutant on `Z_5`: must be rejected by exhaustion. -/
def shiftZ5BadScheme : CCScheme :=
  { shiftZ5Scheme with
      decrypt := { params := ["c", "k"]
                   body := .mod (.sub (.add (.var "c") (.natLit 5))
                                      (.add (.var "k") (.natLit 1))) (.natLit 5)
                   precondition := none } }

theorem shiftZ5_bad_rejected : checkProof shiftZ5BadScheme .exhaustive = false := by
  decide

/-- Exhaustive proof must also reject an unchecked oversized domain. -/
def shiftBigScheme : CCScheme :=
  { shiftZ5Scheme with keyDomain := .nat 1000, msgDomain := .nat 1000 }

theorem shift_big_exhaustive_rejected : checkProof shiftBigScheme .exhaustive = false := by
  decide

/-! ## 2. XOR/OTP algebraic correctness lemmas -/

/-- Scalar XOR one-time pad over `Nat` (unbounded domain). -/
def xorScalarScheme : CCScheme :=
  { schemeName := "XorScalar"
    kind := .symEnc
    keyDomain := .anyNat
    msgDomain := .anyNat
    encrypt := { params := ["m", "k"]
                 body := .xor (.var "m") (.var "k")
                 precondition := none }
    decrypt := { params := ["c", "k"]
                 body := .xor (.var "c") (.var "k")
                 precondition := none } }

theorem xorScalar_valid : checkProof xorScalarScheme .xorScalar = true := by
  decide

theorem xorScalar_correct : CorrectObligation xorScalarScheme :=
  checkProof_sound xorScalarScheme .xorScalar xorScalar_valid

/-- List XOR with a scalar key (`[x xor k | x in m]`). -/
def xorListScalarScheme : CCScheme :=
  { schemeName := "XorListScalar"
    kind := .symEnc
    keyDomain := .nat 256
    msgDomain := .listOf (.nat 256) none
    encrypt := { params := ["m", "k"]
                 body := .mapList "x" (.var "m")
                           (.xor (.var "x") (.var "k"))
                 precondition := none }
    decrypt := { params := ["c", "k"]
                 body := .mapList "x" (.var "c")
                           (.xor (.var "x") (.var "k"))
                 precondition := none } }

theorem xorListScalar_valid : checkProof xorListScalarScheme .xorListScalarKey = true := by
  decide

theorem xorListScalar_correct : CorrectObligation xorListScalarScheme :=
  checkProof_sound xorListScalarScheme .xorListScalarKey xorListScalar_valid

/-- Byte-array XOR/OTP (`zipMap` over `Byte[2]`). -/
def xorZipScheme : CCScheme :=
  { schemeName := "XorZip"
    kind := .symEnc
    keyDomain := .listOf (.nat 256) (some 2)
    msgDomain := .listOf (.nat 256) (some 2)
    encrypt := { params := ["m", "k"]
                 body := .zipMap "x" "y" (.var "m") (.var "k")
                           (.xor (.var "x") (.var "y"))
                 precondition := none }
    decrypt := { params := ["c", "k"]
                 body := .zipMap "x" "y" (.var "c") (.var "k")
                           (.xor (.var "x") (.var "y"))
                 precondition := none } }

theorem xorZip_valid : checkProof xorZipScheme .xorZipKey = true := by
  decide

theorem xorZip_correct : CorrectObligation xorZipScheme :=
  checkProof_sound xorZipScheme .xorZipKey xorZip_valid

/-- Wrong decrypt: XOR then flip a bit (`(x xor y) xor 1`). -/
def xorZipBadScheme : CCScheme :=
  { xorZipScheme with
      decrypt := { params := ["c", "k"]
                   body := .zipMap "x" "y" (.var "c") (.var "k")
                             (.xor (.xor (.var "x") (.var "y")) (.natLit 1))
                   precondition := none } }

theorem xorZip_bad_rejected : checkProof xorZipBadScheme .xorZipKey = false := by
  decide

/-! ## 3. Modular-additive cipher algebraic correctness lemmas -/

/-- Scalar modular shift over `Z_5`. -/
def addModScalarScheme : CCScheme :=
  { schemeName := "AddModScalar"
    kind := .symEnc
    keyDomain := .nat 5
    msgDomain := .nat 5
    encrypt := { params := ["m", "k"]
                 body := .modAdd (.var "k") (.var "m") 5
                 precondition := none }
    decrypt := { params := ["c", "k"]
                 body := .modSub (.var "c") (.var "k") 5
                 precondition := none } }

theorem addModScalar_valid : checkProof addModScalarScheme (.addModScalar 5) = true := by
  decide

theorem addModScalar_correct : CorrectObligation addModScalarScheme :=
  checkProof_sound addModScalarScheme (.addModScalar 5) addModScalar_valid

/-- List modular additive OTP over `Z_26[4]` with scalar key `Z_26`. -/
def addModListScalarScheme : CCScheme :=
  { schemeName := "AddModListScalar"
    kind := .symEnc
    keyDomain := .nat 26
    msgDomain := .listOf (.nat 26) (some 4)
    encrypt := { params := ["m", "k"]
                 body := .mapList "x" (.var "m")
                           (.modAdd (.var "k") (.var "x") 26)
                 precondition := none }
    decrypt := { params := ["c", "k"]
                 body := .mapList "x" (.var "c")
                           (.modSub (.var "x") (.var "k") 26)
                 precondition := none } }

theorem addModListScalar_valid :
    checkProof addModListScalarScheme (.addModListScalarKey 26) = true := by
  decide

theorem addModListScalar_correct : CorrectObligation addModListScalarScheme :=
  checkProof_sound addModListScalarScheme (.addModListScalarKey 26)
    addModListScalar_valid

/-- Vector modular additive cipher over `Z_5[2]` with vector key `Z_5[2]`. -/
def addModZipScheme : CCScheme :=
  { schemeName := "AddModZip"
    kind := .symEnc
    keyDomain := .listOf (.nat 5) (some 2)
    msgDomain := .listOf (.nat 5) (some 2)
    encrypt := { params := ["m", "k"]
                 body := .zipMap "x" "y" (.var "m") (.var "k")
                           (.modAdd (.var "x") (.var "y") 5)
                 precondition := none }
    decrypt := { params := ["c", "k"]
                 body := .zipMap "x" "y" (.var "c") (.var "k")
                           (.modSub (.var "x") (.var "y") 5)
                 precondition := none } }

theorem addModZip_valid : checkProof addModZipScheme (.addModZipKey 5) = true := by
  decide

theorem addModZip_correct : CorrectObligation addModZipScheme :=
  checkProof_sound addModZipScheme (.addModZipKey 5) addModZip_valid

/-- Wrong decrypt: add instead of subtract in list modular cipher. -/
def addModListScalarBadScheme : CCScheme :=
  { addModListScalarScheme with
      decrypt := { params := ["c", "k"]
                   body := .mapList "x" (.var "c")
                             (.modAdd (.var "x") (.var "k") 26)
                   precondition := none } }

theorem addModListScalar_bad_rejected :
    checkProof addModListScalarBadScheme (.addModListScalarKey 26) = false := by
  decide

/-- Wrong modulus: proves shape/domain mismatch is rejected structurally. -/
theorem addModZip_wrong_modulus_rejected :
    checkProof addModZipScheme (.addModZipKey 7) = false := by
  decide

/-! ## 4. Axiom Audit (MUST be ONLY `[propext, Quot.sound]`, ZERO `sorry`) -/

#print axioms ProofOven.Kernel.CoreV3Correct.checkProof_sound
#print axioms Tests.CoreV3CorrectTest.shiftZ5_correct
#print axioms Tests.CoreV3CorrectTest.xorScalar_correct
#print axioms Tests.CoreV3CorrectTest.xorListScalar_correct
#print axioms Tests.CoreV3CorrectTest.xorZip_correct
#print axioms Tests.CoreV3CorrectTest.addModScalar_correct
#print axioms Tests.CoreV3CorrectTest.addModListScalar_correct
#print axioms Tests.CoreV3CorrectTest.addModZip_correct

end Tests.CoreV3CorrectTest
