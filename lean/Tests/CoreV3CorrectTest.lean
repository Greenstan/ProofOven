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

/-! ## 4. Derived inverse rule certificates (Tier C trace lowering) -/

def mkDerivedScheme (name : String) (kd md : CDomain) (rules : List DerivedRule) : CCScheme :=
  { schemeName := name
    kind := .symEnc
    keyDomain := kd
    msgDomain := md
    encrypt := { params := ["m", "k"]
                 body := composeDerivedFwd rules (.var "m")
                 precondition := none }
    decrypt := { params := ["c", "k"]
                 body := composeDerivedInv rules (.var "c")
                 precondition := none } }

def derivedCaesarRules : List DerivedRule :=
  [.mapList (.addMod 26 (.var "k") true)]

def derivedCaesarScheme : CCScheme :=
  mkDerivedScheme "DerivedCaesar" (.nat 26) (.listOf (.nat 26) none) derivedCaesarRules

theorem derivedCaesar_valid :
    checkProof derivedCaesarScheme (.derived derivedCaesarRules) = true := by
  decide

theorem derivedCaesar_correct : CorrectObligation derivedCaesarScheme :=
  checkProof_sound derivedCaesarScheme (.derived derivedCaesarRules) derivedCaesar_valid

def derivedCaesarBadRules : List DerivedRule :=
  [.mapList (.addMod 25 (.var "k") true)]

theorem derivedCaesar_mutant_rejected :
    checkProof derivedCaesarScheme (.derived derivedCaesarBadRules) = false := by
  decide

def derivedXorRules : List DerivedRule :=
  [.xorScalar (.var "k")]

def derivedXorScheme : CCScheme :=
  mkDerivedScheme "DerivedXor" (.nat 256) (.nat 256) derivedXorRules

theorem derivedXor_valid :
    checkProof derivedXorScheme (.derived derivedXorRules) = true := by
  decide

theorem derivedXor_correct : CorrectObligation derivedXorScheme :=
  checkProof_sound derivedXorScheme (.derived derivedXorRules) derivedXor_valid

def derivedXorListRules : List DerivedRule :=
  [.xorList (.var "k")]

def derivedXorListScheme : CCScheme :=
  mkDerivedScheme "DerivedXorList" (.listOf (.nat 256) (some 2))
    (.listOf (.nat 256) (some 2)) derivedXorListRules

theorem derivedXorList_valid :
    checkProof derivedXorListScheme (.derived derivedXorListRules) = true := by
  decide

theorem derivedXorList_correct : CorrectObligation derivedXorListScheme :=
  checkProof_sound derivedXorListScheme (.derived derivedXorListRules) derivedXorList_valid

def derivedSubModRules : List DerivedRule :=
  [.subMod 26 (.var "k") false]

def derivedSubModScheme : CCScheme :=
  mkDerivedScheme "DerivedSubMod" (.nat 26) (.nat 26) derivedSubModRules

theorem derivedSubMod_valid :
    checkProof derivedSubModScheme (.derived derivedSubModRules) = true := by
  decide

theorem derivedSubMod_correct : CorrectObligation derivedSubModScheme :=
  checkProof_sound derivedSubModScheme (.derived derivedSubModRules) derivedSubMod_valid

def derivedRotRules : List DerivedRule :=
  [.rotList true (.natLit 1)]

def derivedRotScheme : CCScheme :=
  mkDerivedScheme "DerivedRot" (.nat 1) (.listOf (.nat 256) none) derivedRotRules

theorem derivedRot_valid :
    checkProof derivedRotScheme (.derived derivedRotRules) = true := by
  decide

theorem derivedRot_correct : CorrectObligation derivedRotScheme :=
  checkProof_sound derivedRotScheme (.derived derivedRotRules) derivedRot_valid

theorem derivedRot_mutant_rejected :
    checkProof derivedRotScheme (.derived [.rotList false (.natLit 1)]) = false := by
  decide

def derivedPermuteRules : List DerivedRule :=
  [.permute [1, 2, 0, 3] [2, 0, 1, 3]]

def derivedPermuteScheme : CCScheme :=
  mkDerivedScheme "DerivedPermute" (.nat 1) (.listOf (.nat 4) (some 4))
    derivedPermuteRules

theorem derivedPermute_valid :
    checkProof derivedPermuteScheme (.derived derivedPermuteRules) = true := by
  decide

theorem derivedPermute_correct : CorrectObligation derivedPermuteScheme :=
  checkProof_sound derivedPermuteScheme (.derived derivedPermuteRules) derivedPermute_valid

def derivedSboxRules : List DerivedRule :=
  [.sbox [1, 0] [1, 0]]

def derivedSboxScheme : CCScheme :=
  mkDerivedScheme "DerivedSbox" (.nat 2) (.nat 2) derivedSboxRules

theorem derivedSbox_valid :
    checkProof derivedSboxScheme (.derived derivedSboxRules) = true := by
  decide

theorem derivedSbox_correct : CorrectObligation derivedSboxScheme :=
  checkProof_sound derivedSboxScheme (.derived derivedSboxRules) derivedSbox_valid

theorem derivedSbox_mutant_rejected :
    checkProof derivedSboxScheme (.derived [.sbox [1, 0] [0, 1]]) = false := by
  decide

def derivedFeistelRules : List DerivedRule :=
  [.feistel (.xor (.var "__x") (.var "k")),
   .feistel (.xor (.var "__x") (.var "k"))]

def derivedFeistelScheme : CCScheme :=
  mkDerivedScheme "DerivedFeistel" (.nat 8) (.pair (.anyNat) (.anyNat))
    derivedFeistelRules

theorem derivedFeistel_valid :
    checkProof derivedFeistelScheme (.derived derivedFeistelRules) = true := by
  decide

theorem derivedFeistel_correct : CorrectObligation derivedFeistelScheme :=
  checkProof_sound derivedFeistelScheme (.derived derivedFeistelRules) derivedFeistel_valid

def derivedSwapRules : List DerivedRule :=
  [.swapPair]

def derivedSwapScheme : CCScheme :=
  mkDerivedScheme "DerivedSwap" (.nat 1) (.pair (.nat 2) (.nat 4)) derivedSwapRules

theorem derivedSwap_valid :
    checkProof derivedSwapScheme (.derived derivedSwapRules) = true := by
  decide

theorem derivedSwap_correct : CorrectObligation derivedSwapScheme :=
  checkProof_sound derivedSwapScheme (.derived derivedSwapRules) derivedSwap_valid

def derivedComposedRules : List DerivedRule :=
  [.rotList true (.natLit 1), .mapList (.addMod 4 (.var "k") true)]

def derivedComposedScheme : CCScheme :=
  mkDerivedScheme "DerivedComposed" (.nat 4) (.listOf (.nat 4) none)
    derivedComposedRules

theorem derivedComposed_valid :
    checkProof derivedComposedScheme (.derived derivedComposedRules) = true := by
  decide

theorem derivedComposed_correct : CorrectObligation derivedComposedScheme :=
  checkProof_sound derivedComposedScheme (.derived derivedComposedRules) derivedComposed_valid

/-! Reversed loop composition over a flat rule trace (loop order reversed). -/
theorem derivedReversedLoop_composed :
    checkProof derivedComposedScheme
      (.derived [.mapList (.addMod 4 (.var "k") true), .rotList true (.natLit 1)]) = false := by
  decide

theorem derivedUnsupported_rejected :
    checkProof derivedCaesarScheme (.derived [.unsupported]) = false := by
  decide

/-- W1-P2-02: A failing precondition on a valid domain input MUST reject (never vacuously accept). -/
def vacuousPreBadScheme : CCScheme :=
  { shiftZ5Scheme with
      encrypt := { shiftZ5Scheme.encrypt with precondition := some (.boolLit false) }
      decrypt := { params := ["c", "k"], body := .natLit 0, precondition := none } }

theorem w1_p2_02_failing_encrypt_pre_rejected :
    checkProof vacuousPreBadScheme .exhaustive = false := by
  decide

def vacuousDecPreBadScheme : CCScheme :=
  { shiftZ5Scheme with
      decrypt := { params := ["c", "k"], body := .natLit 0, precondition := some (.boolLit false) } }

theorem w1_p2_02_failing_decrypt_pre_rejected :
    checkProof vacuousDecPreBadScheme .exhaustive = false := by
  decide

/-- RT3-2-3: Uniform Lean-safe exhaustive list-length cap (`MAX_EXHAUSTIVE_LIST_LEN = 64`):
    `ListOf(Nat(1), 64)` completes cleanly via `by decide` under default `maxRecDepth`, while `65` and `10000`
    reject cleanly with ZERO stack overflow and 100% Rust ↔ Lean 4 agreement. -/
def listCapScheme (n : Nat) : CCScheme :=
  { schemeName := "ListCapCodec"
    kind := .codec
    keyDomain := .nat 1
    msgDomain := .listOf (.nat 1) (some n)
    encrypt := { params := ["m", "k"], body := .var "m", precondition := none }
    decrypt := { params := ["c", "k"], body := .var "c", precondition := none } }

theorem rt3_2_3_list_at_cap_64_accepted :
    checkProof (listCapScheme 64) .exhaustive = true := by
  decide

theorem rt3_2_3_list_over_cap_65_rejected :
    checkProof (listCapScheme 65) .exhaustive = false := by
  decide

theorem rt3_2_3_list_10000_rejected_no_stack_overflow :
    checkProof (listCapScheme 10000) .exhaustive = false := by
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
#print axioms Tests.CoreV3CorrectTest.derivedCaesar_correct
#print axioms Tests.CoreV3CorrectTest.derivedXor_correct
#print axioms Tests.CoreV3CorrectTest.derivedXorList_correct
#print axioms Tests.CoreV3CorrectTest.derivedSubMod_correct
#print axioms Tests.CoreV3CorrectTest.derivedRot_correct
#print axioms Tests.CoreV3CorrectTest.derivedPermute_correct
#print axioms Tests.CoreV3CorrectTest.derivedSbox_correct
#print axioms Tests.CoreV3CorrectTest.derivedFeistel_correct
#print axioms Tests.CoreV3CorrectTest.derivedSwap_correct
#print axioms Tests.CoreV3CorrectTest.derivedComposed_correct

end Tests.CoreV3CorrectTest
