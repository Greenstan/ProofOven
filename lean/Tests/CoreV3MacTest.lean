/-
  Tests.CoreV3MacTest
  Standalone verification suite for Spec 15 Slice 2 (`Gate G-S2`):
  - Honest PRF-MAC (`tagBits = 128`, `qT = 1024`, `qV = 1`, bound `1 / 2^128`)
    AND multi-verification (`qV = 16`, bound `16 / 2^128`) checked by `decide`
    and instantiated via `checkEufCmaCertV3_sound`.
  - All 4 Slice 2 mutants rejected by `decide` (`= false`):
      1. Constant tag (`MacExpr.constTag 0`)
      2. Oracle leaks `k` (`MacExpr.leakPair (.prfEval .key .msg) .key`)
      3. Forgery check missing `not (m in Q)` (`checksFreshMsg = false`)
      4. Wrong guessing bound (`1 / 2^128` for `qV = 16`, `0 / 1`, `1 / 2^129`)
  - Concrete finite-instance sanity checks on `T = 16` via `decide` & `#eval`.
  - `#print axioms` audit confirming ONLY `[propext, Quot.sound]`.
-/

import ProofOven.Kernel.CoreV3Mac

open ProofOven.Kernel.CoreV3
open ProofOven.Kernel.CoreV3Mac

namespace Tests.CoreV3MacTest

/-! ## 1. Honest PRF-MAC Certificates (`qV = 1` and `qV = 16`, `tagBits = 128`) -/

def honestPrfMacCertSingle : EufCmaCertV3 where
  tagExpr := .prfEval .key .msg
  verifyExpr := .eqTag .tagArg (.prfEval .key .msg)
  checksFreshMsg := true
  tagBits := 128
  qT := 1024
  qV := 1
  claimedGuessNum := 1
  claimedGuessDen := 2 ^ 128
  coreDigest := "blake3:prf-mac-euf-cma-128-q1"

def honestPrfMacCertMulti : EufCmaCertV3 where
  tagExpr := .prfEval .key .msg
  verifyExpr := .eqTag .tagArg (.prfEval .key .msg)
  checksFreshMsg := true
  tagBits := 128
  qT := 1024
  qV := 16
  claimedGuessNum := 16
  claimedGuessDen := 2 ^ 128
  coreDigest := "blake3:prf-mac-euf-cma-128-q16"

theorem honestPrfMacSingle_valid : checkEufCmaCertV3 honestPrfMacCertSingle = true := by
  decide

theorem honestPrfMacMulti_valid : checkEufCmaCertV3 honestPrfMacCertMulti = true := by
  decide

/-- End-to-end semantic security theorem for honest 128-bit PRF-MAC (`qV = 1`, bound `1 / 2^128`). -/
theorem honestPrfMacSingle_sound :
    (∀ (F : PrfFamily) (A : OracleForgeAdv F.D F.T),
      evalRealEufCma F honestPrfMacCertSingle.toScheme 1024 1 A =
        evalPrfRealComposed F 1024 1 A) ∧
    (∀ (D : Nat) (A : OracleForgeAdv D (2 ^ 128)) (baseRf : Nat → Nat),
      evalIdealRfEufCma (2 ^ 128) 1024 1 A baseRf * (2 ^ 128) ≤
        totalIdealRfOutcomes (2 ^ 128) 1 A * 1) ∧
    (∀ (tags : List Nat), tags.length ≤ 1 →
      sumR (2 ^ 128) (fun y => ind (anyTagEq y tags)) * (2 ^ 128) ≤ (2 ^ 128) * 1) :=
  checkEufCmaCertV3_sound honestPrfMacCertSingle honestPrfMacSingle_valid

/-- End-to-end semantic security theorem for honest 128-bit PRF-MAC (`qV = 16`, bound `16 / 2^128`). -/
theorem honestPrfMacMulti_sound :
    (∀ (F : PrfFamily) (A : OracleForgeAdv F.D F.T),
      evalRealEufCma F honestPrfMacCertMulti.toScheme 1024 16 A =
        evalPrfRealComposed F 1024 16 A) ∧
    (∀ (D : Nat) (A : OracleForgeAdv D (2 ^ 128)) (baseRf : Nat → Nat),
      evalIdealRfEufCma (2 ^ 128) 1024 16 A baseRf * (2 ^ 128) ≤
        totalIdealRfOutcomes (2 ^ 128) 16 A * 16) ∧
    (∀ (tags : List Nat), tags.length ≤ 16 →
      sumR (2 ^ 128) (fun y => ind (anyTagEq y tags)) * (2 ^ 128) ≤ (2 ^ 128) * 16) :=
  checkEufCmaCertV3_sound honestPrfMacCertMulti honestPrfMacMulti_valid

/-! ## 2. All 4 Slice 2 Mutants Rejected (`= false` by `decide`) -/

/-- Mutant 1: Constant tag (`MacExpr.constTag 0`). -/
def mutant1ConstTag : EufCmaCertV3 :=
  { honestPrfMacCertSingle with
    tagExpr := .constTag 0
    verifyExpr := .eqTag .tagArg (.constTag 0) }

theorem mutant1_constTag_rejected : checkEufCmaCertV3 mutant1ConstTag = false := by
  decide

/-- Mutant 1b: Constant tag with original verify expression also rejected. -/
theorem mutant1b_constTag_only_rejected :
    checkEufCmaCertV3 { honestPrfMacCertSingle with tagExpr := .constTag 0 } = false := by
  decide

/-- Mutant 2: Oracle leaks secret key `k` (`MacExpr.leakPair (.prfEval .key .msg) .key`). -/
def mutant2LeakKey : EufCmaCertV3 :=
  { honestPrfMacCertSingle with
    tagExpr := .leakPair (.prfEval .key .msg) .key }

theorem mutant2_leakKey_detected : usesKeyOutsidePrf mutant2LeakKey.tagExpr = true := by
  decide

theorem mutant2_leakKey_rejected : checkEufCmaCertV3 mutant2LeakKey = false := by
  decide

/-- Mutant 3: Forgery check missing `not (m in Q)` (`checksFreshMsg = false`). -/
def mutant3MissingFresh : EufCmaCertV3 :=
  { honestPrfMacCertSingle with checksFreshMsg := false }

theorem mutant3_missingFresh_rejected : checkEufCmaCertV3 mutant3MissingFresh = false := by
  decide

/-- Mutant 4a: Wrong bound `1 / 2^128` when `qV = 16` (must be `>= 16 / 2^128`). -/
def mutant4aWrongMultiBound : EufCmaCertV3 :=
  { honestPrfMacCertMulti with claimedGuessNum := 1, claimedGuessDen := 2 ^ 128 }

theorem mutant4a_wrongMultiBound_rejected :
    checkEufCmaCertV3 mutant4aWrongMultiBound = false := by
  decide

/-- Mutant 4b: Zero guessing bound `0 / 1`. -/
def mutant4bZeroBound : EufCmaCertV3 :=
  { honestPrfMacCertSingle with claimedGuessNum := 0, claimedGuessDen := 1 }

theorem mutant4b_zeroBound_rejected :
    checkEufCmaCertV3 mutant4bZeroBound = false := by
  decide

/-- Mutant 4c: Too-tight bound `1 / 2^129` for `tagBits = 128`. -/
def mutant4cTooTightBound : EufCmaCertV3 :=
  { honestPrfMacCertSingle with claimedGuessNum := 1, claimedGuessDen := 2 ^ 129 }

theorem mutant4c_tooTightBound_rejected :
    checkEufCmaCertV3 mutant4cTooTightBound = false := by
  decide

/-- Mutant 4d: Zero denominator or zero `qV` rejected. -/
theorem mutant4d_zeroDen_rejected :
    checkEufCmaCertV3 { honestPrfMacCertSingle with claimedGuessDen := 0 } = false := by
  decide

theorem mutant4e_zeroQv_rejected :
    checkEufCmaCertV3 { honestPrfMacCertSingle with qV := 0 } = false := by
  decide

/-! ## 3. Concrete Finite-Instance Sanity Checks (`T = 4` by `decide`, `T = 16` by `#eval`) -/

/-- Pairwise-independent finite PRF on `T = 4` with `K = 16` keys `k = 4*k0 + k1`:
    `eval k m = (k / 4 + m * (k % 4)) % 4`. -/
def finPrf4 : PrfFamily where
  K := 16
  hK := by decide
  D := 4
  hD := by decide
  T := 4
  hT := by decide
  eval k m := ((k / 4) + m * (k % 4)) % 4
  eval_lt k m := Nat.mod_lt _ (by decide)

/-- Pairwise-independent finite PRF on `T = 16` with `K = 256` keys `k = 16*k0 + k1`:
    `eval k m = (k / 16 + m * (k % 16)) % 16`. -/
def finPrf16 : PrfFamily where
  K := 256
  hK := by decide
  D := 16
  hD := by decide
  T := 16
  hT := by decide
  eval k m := ((k / 16) + m * (k % 16)) % 16
  eval_lt k m := Nat.mod_lt _ (by decide)

/-- Adversary that queries `Tag(0)`, remembers `t0`, and forges `(1, t0)` on fresh message `1`. -/
def guessAdv (T : Nat) : OracleForgeAdv T T where
  S := Bool × Nat
  R := 1
  hR := by decide
  initState _ := (false, 0)
  nextQuery st := if st.1 then none else some 0
  onOracleResp _ resp :=
    match resp with
    | .vNat t => (true, t)
    | .vPair (.vNat t) _ => (true, t)
    | _ => (true, 0)
  forgeAttempts st := [(1, st.2)]

/-- Key-leak adversary: if oracle returns `LeakPair(_, k)`, computes `prf(k, 1)` directly. -/
def keyLeakAdv (T : Nat) : OracleForgeAdv T T where
  S := Bool × Nat
  R := 1
  hR := by decide
  initState _ := (false, 0)
  nextQuery st := if st.1 then none else some 0
  onOracleResp _ resp :=
    match resp with
    | .vPair _ (.vNat k) => (true, ((k / T) + 1 * (k % T)) % T)
    | .vNat t => (true, t)
    | _ => (true, 0)
  forgeAttempts st := [(1, st.2)]

/-- Replay adversary that queries `Tag(0) -> t0` and replays `(0, t0)`. -/
def replayAdv (T : Nat) : OracleForgeAdv T T where
  S := Bool × Nat
  R := 1
  hR := by decide
  initState _ := (false, 0)
  nextQuery st := if st.1 then none else some 0
  onOracleResp _ resp :=
    match resp with
    | .vNat t => (true, t)
    | _ => (true, 0)
  forgeAttempts st := [(0, st.2)]

theorem fin4_honest_4_of_16 :
    evalRealEufCma finPrf4 honestPrfMacScheme 1 1 (guessAdv 4) = 4 ∧
    evalPrfRealComposed finPrf4 1 1 (guessAdv 4) = 4 ∧
    totalRealEufCmaOutcomes finPrf4 (guessAdv 4) = 16 := by
  decide

theorem fin4_constTag_16_of_16 :
    evalRealEufCma finPrf4 mutant1ConstTag.toScheme 1 1 (guessAdv 4) = 16 := by
  decide

theorem fin4_keyLeak_16_of_16 :
    evalRealEufCma finPrf4 mutant2LeakKey.toScheme 1 1 (keyLeakAdv 4) = 16 := by
  decide

theorem fin4_replay_blocked_honest :
    evalRealEufCma finPrf4 honestPrfMacScheme 1 1 (replayAdv 4) = 0 := by
  decide

theorem fin4_replay_wins_when_no_fresh_check :
    evalRealEufCma finPrf4 mutant3MissingFresh.toScheme 1 1 (replayAdv 4) = 16 := by
  decide

theorem fin16_ideal_1_of_16 :
    evalIdealRfEufCma 16 1 1 (guessAdv 16) (fun _ => 0) = 1 ∧
    totalIdealRfOutcomes 16 1 (guessAdv 16) = 16 := by
  decide

#eval (evalRealEufCma finPrf16 honestPrfMacScheme 1 1 (guessAdv 16),
       totalRealEufCmaOutcomes finPrf16 (guessAdv 16))
#eval (evalRealEufCma finPrf16 mutant1ConstTag.toScheme 1 1 (guessAdv 16),
       totalRealEufCmaOutcomes finPrf16 (guessAdv 16))
#eval (evalRealEufCma finPrf16 mutant2LeakKey.toScheme 1 1 (keyLeakAdv 16),
       totalRealEufCmaOutcomes finPrf16 (keyLeakAdv 16))
#eval (evalRealEufCma finPrf16 mutant3MissingFresh.toScheme 1 1 (replayAdv 16),
       totalRealEufCmaOutcomes finPrf16 (replayAdv 16))
#eval (evalIdealRfEufCma 16 1 1 (guessAdv 16) (fun _ => 0),
       totalIdealRfOutcomes 16 1 (guessAdv 16))

/-! ## 4. Axiom Audit (MUST be ONLY `[propext, Quot.sound]`) -/

#print axioms ProofOven.Kernel.CoreV3Mac.checkEufCmaCertV3_sound
#print axioms Tests.CoreV3MacTest.honestPrfMacSingle_sound
#print axioms Tests.CoreV3MacTest.honestPrfMacMulti_sound

end Tests.CoreV3MacTest
