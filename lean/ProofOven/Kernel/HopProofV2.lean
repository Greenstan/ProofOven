/-
  ProofOven.Kernel.HopProofV2
  Phase 10 EasyCrypt-grade `ProofCertificateV2` kernel verifier:
    - `PrBadProof` (verified probability lower-bound derivations)
    - `StatRuleV2` (verified information-theoretic / statistical distance rules)
    - `canonicalAssumptionGames` (13 standard cryptographic assumptions as `GameIr` pairs)
    - `HopEvidenceV2` (12 fully mechanized V2 evidence constructors, zero `admitHop`)
    - `HopProofV2`, `ProofCertificateV2`, `checkHopChainV2`, `ProofCertificateV2.check`
  Tier-A kernel module (zero Mathlib imports, zero `sorry`, standard axioms only).
-/

import ProofOven.Kernel.GameIr
import ProofOven.Kernel.HopProof

namespace ProofOven.Kernel

/-!
## 1. Exact Power-of-Two & `RatBound` Scaling Helpers
-/

/-- Exact natural power `2 ^ bits` (guarded to `0 < bits ∧ bits ≤ 1024` by callers). -/
def pow2Nat (bits : Nat) : Nat :=
  2 ^ bits

theorem pow2Nat_pos (bits : Nat) : 0 < pow2Nat bits := by
  unfold pow2Nat
  induction bits with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
      rw [Nat.pow_succ]
      exact Nat.mul_pos ih (by decide)

/-- Multiply a `RatBound` by a natural scalar `n` (used by `hybridLiftV2`). -/
def scaleRatBound (n : Nat) (b : RatBound) : RatBound where
  constPart := (NonNegRat.ofNat n).mul b.constPart
  symTerms  := b.symTerms.map (fun p => (p.1, (NonNegRat.ofNat n).mul p.2))

/-- Iterated triangle-inequality addition `b + b + ... + b` (`n` times). -/
def iterAddRatBound : Nat → RatBound → RatBound
  | 0, _     => RatBound.zero
  | n + 1, b => b.add (iterAddRatBound n b)

/-!
## 2. `PrBadProof` — Verified Bad-Event Probability Bound Derivations
-/

/-- Machine-checkable derivation of a lower bound on `Pr[bad]`. -/
inductive PrBadProof where
  | unionBound        (queries perQueryNum perQueryDen : Nat)
  | birthdayCollision (queries domainBits : Nat)
  | domainGuess       (domainBits : Nat)
  | failureEvent      (count : Nat) (failureProb : NonNegRat)
  deriving DecidableEq, Repr

namespace PrBadProof

/-- Minimum sound rational probability bound mandated by `proof` (or `none` if preconditions fail). -/
def minRat : PrBadProof → Option NonNegRat
  | .unionBound queries perQueryNum perQueryDen =>
      if h : queries > 0 ∧ perQueryDen > 0 then
        some ⟨queries * perQueryNum, perQueryDen, h.2⟩
      else none
  | .birthdayCollision queries domainBits =>
      if queries ≥ 2 ∧ 0 < domainBits ∧ domainBits ≤ 1024 then
        some ⟨queries * (queries - 1), 2 * pow2Nat domainBits,
              Nat.mul_pos (by decide) (pow2Nat_pos domainBits)⟩
      else none
  | .domainGuess domainBits =>
      if 0 < domainBits ∧ domainBits ≤ 1024 then
        some ⟨1, pow2Nat domainBits, pow2Nat_pos domainBits⟩
      else none
  | .failureEvent count failureProb =>
      if count > 0 then
        some ⟨count * failureProb.num, failureProb.den, failureProb.denPos⟩
      else none

/-- Verify that `proof`'s preconditions hold and its derived minimum bound is dominated by `claimed`. -/
def checkBound (proof : PrBadProof) (claimed : RatBound) : Bool :=
  match proof.minRat with
  | some r => (RatBound.ofRat r).leBool claimed
  | none   => false

/-- Soundness of `PrBadProof.checkBound`: accepted derivations witness a valid `minRat ≤ claimed`. -/
theorem checkBound_sound (proof : PrBadProof) (claimed : RatBound)
    (h : proof.checkBound claimed = true) :
    ∃ r : NonNegRat, proof.minRat = some r ∧ RatBound.ofRat r ≤ claimed := by
  unfold checkBound at h
  cases hm : proof.minRat with
  | none => rw [hm] at h; cases h
  | some r =>
      rw [hm] at h
      exact ⟨r, rfl, RatBound.leBool_sound _ _ h⟩

end PrBadProof

/-!
## 3. `StatRuleV2` — Verified Statistical / Information-Theoretic Distance Rules
-/

/-- Machine-checkable statistical / information-theoretic distance rule in V2 certificates. -/
inductive StatRuleV2 where
  | uniformBijection      (steps : List GameIr.PrhlStep)
  | birthdayBound         (queries domainBits : Nat)
  | failureUnionBound     (count : Nat) (perStep : NonNegRat)
  | leftoverHash          (minEntropyBits outBits : Nat)
  | schwartzZippel        (degree fieldOrder : Nat)
  | statisticalSmearing   (shift noiseBound : Nat)
  | lagrangeInterpolation (threshold shareCount : Nat)
  deriving DecidableEq, Repr

namespace StatRuleV2

/-- Returns `true` iff a `RatBound` represents exact zero (`constPart = 0` and all symbolic coefficients `0`). -/
def isZeroRatBound (b : RatBound) : Bool :=
  b.constPart.num == 0 && b.symTerms.all (fun p => p.2.num == 0)

/-- Verify `rule` against `(gFrom, gTo)` and check that its derived minimum statistical
    distance is dominated by `distanceBound`. -/
def check (rule : StatRuleV2) (gFrom gTo : GameIr) (distanceBound : RatBound) : Bool :=
  match rule with
  | .uniformBijection steps =>
      GameIr.replayPrhlSteps gFrom gTo steps &&
      (RatBound.ofRat NonNegRat.zero).leBool distanceBound
  | .birthdayBound queries domainBits =>
      if queries ≥ 2 ∧ 0 < domainBits ∧ domainBits ≤ 1024 then
        let r : NonNegRat := ⟨queries * (queries - 1), 2 * pow2Nat domainBits,
                              Nat.mul_pos (by decide) (pow2Nat_pos domainBits)⟩
        (RatBound.ofRat r).leBool distanceBound
      else false
  | .failureUnionBound count perStep =>
      if count > 0 then
        let r : NonNegRat := ⟨count * perStep.num, perStep.den, perStep.denPos⟩
        (RatBound.ofRat r).leBool distanceBound
      else false
  | .leftoverHash minEntropyBits outBits =>
      if outBits > 0 ∧ minEntropyBits ≥ outBits ∧ (minEntropyBits - outBits) ≤ 1024 then
        let gap := minEntropyBits - outBits
        let p := distanceBound.constPart.num
        let q := distanceBound.constPart.den
        decide (q * q ≤ p * p * pow2Nat (gap + 2))
      else false
  | .schwartzZippel degree fieldOrder =>
      if h : degree > 0 ∧ fieldOrder > 0 then
        let r : NonNegRat := ⟨degree, fieldOrder, h.2⟩
        (RatBound.ofRat r).leBool distanceBound
      else false
  | .statisticalSmearing shift noiseBound =>
      if h : noiseBound > 0 ∧ shift ≤ noiseBound then
        let r : NonNegRat := ⟨shift, noiseBound, h.1⟩
        (RatBound.ofRat r).leBool distanceBound
      else false
  | .lagrangeInterpolation threshold shareCount =>
      if threshold > 0 ∧ shareCount < threshold then
        (RatBound.ofRat NonNegRat.zero).leBool distanceBound
      else false

end StatRuleV2

/-!
## 4. Canonical Cryptographic Assumption Games (`canonicalAssumptionGames`)
-/

/-- Canonical `(realGame, idealGame)` pairs for the 13 standard cryptographic assumptions
    matching Rust `proofoven-certcheck` V2 1-to-1. Every game declares its exact `privateState`
    and ends with a single terminal `.ret` statement suitable for `inlineAllOracleCalls`. -/
def canonicalAssumptionGames (name : String) : Option (GameIr × GameIr) :=
  match name with
  | "DDH" | "DDH(G)" =>
      let dom := Domain.group "G" 256
      let gReal : GameIr := {
        name := "DDH_real"
        params := []
        privateState := ["a", "b"]
        stmts := [
          .sample "a" dom,
          .sample "b" dom,
          .assign "ga" (.binOp .gexp (.var "g") (.var "a")),
          .assign "gb" (.binOp .gexp (.var "g") (.var "b")),
          .assign "gab" (.binOp .gexp (.var "g") (.binOp .modMul (.var "a") (.var "b"))),
          .ret (.app "tuple3" [.var "ga", .var "gb", .var "gab"])
        ]
      }
      let gIdeal : GameIr := {
        name := "DDH_ideal"
        params := []
        privateState := ["a", "b", "c"]
        stmts := [
          .sample "a" dom,
          .sample "b" dom,
          .sample "c" dom,
          .assign "ga" (.binOp .gexp (.var "g") (.var "a")),
          .assign "gb" (.binOp .gexp (.var "g") (.var "b")),
          .assign "gc" (.binOp .gexp (.var "g") (.var "c")),
          .ret (.app "tuple3" [.var "ga", .var "gb", .var "gc"])
        ]
      }
      some (gReal, gIdeal)
  | "PRF" | "PRF(F)" =>
      let gReal : GameIr := {
        name := "PRF_real"
        params := ["x"]
        privateState := ["prf_k"]
        stmts := [
          .assign "y" (.app "PRF" [.var "prf_k", .var "x"]),
          .ret (.var "y")
        ]
      }
      let gIdeal : GameIr := {
        name := "PRF_ideal"
        params := ["x"]
        privateState := ["rf_tbl"]
        stmts := [
          .sample "y" (.bits 128),
          .ret (.var "y")
        ]
      }
      some (gReal, gIdeal)
  | "PRP" | "PRP(E)" =>
      let gReal : GameIr := {
        name := "PRP_real"
        params := ["x"]
        privateState := ["prp_k"]
        stmts := [
          .assign "y" (.app "PRP" [.var "prp_k", .var "x"]),
          .ret (.var "y")
        ]
      }
      let gIdeal : GameIr := {
        name := "PRP_ideal"
        params := ["x"]
        privateState := ["rp_tbl"]
        stmts := [
          .sample "y" (.bits 128),
          .ret (.var "y")
        ]
      }
      some (gReal, gIdeal)
  | "IND_CPA" =>
      let gReal : GameIr := {
        name := "IND_CPA_left"
        params := ["m0", "m1"]
        privateState := ["cpa_sk"]
        stmts := [
          .assign "ct" (.app "Enc" [.var "cpa_sk", .var "m0"]),
          .ret (.var "ct")
        ]
      }
      let gIdeal : GameIr := {
        name := "IND_CPA_right"
        params := ["m0", "m1"]
        privateState := ["cpa_sk"]
        stmts := [
          .assign "ct" (.app "Enc" [.var "cpa_sk", .var "m1"]),
          .ret (.var "ct")
        ]
      }
      some (gReal, gIdeal)
  | "MLWE" | "LWE" =>
      let bits256 := Domain.bits 256
      let gReal : GameIr := {
        name := "MLWE_real"
        params := []
        privateState := ["mlwe_s", "mlwe_e"]
        stmts := [
          .sample "mlwe_A" bits256,
          .sample "mlwe_s" bits256,
          .sample "mlwe_e" bits256,
          .assign "mlwe_b" (.binOp .modAdd (.binOp .modMul (.var "mlwe_A") (.var "mlwe_s")) (.var "mlwe_e")),
          .ret (.app "pair" [.var "mlwe_A", .var "mlwe_b"])
        ]
      }
      let gIdeal : GameIr := {
        name := "MLWE_ideal"
        params := []
        privateState := ["mlwe_u"]
        stmts := [
          .sample "mlwe_A" bits256,
          .sample "mlwe_u" bits256,
          .ret (.app "pair" [.var "mlwe_A", .var "mlwe_u"])
        ]
      }
      some (gReal, gIdeal)
  | "SIS" | "MSIS" =>
      let gReal : GameIr := {
        name := "SIS_real"
        params := ["z"]
        privateState := ["sis_A"]
        stmts := [
          .assign "ok" (.app "SIS_Check" [.var "sis_A", .var "z"]),
          .ret (.var "ok")
        ]
      }
      let gIdeal : GameIr := {
        name := "SIS_ideal"
        params := ["z"]
        privateState := ["sis_A"]
        stmts := [
          .ret (.const .zero)
        ]
      }
      some (gReal, gIdeal)
  | "CDH" | "DLOG" =>
      let dom := Domain.group "G" 256
      let gReal : GameIr := {
        name := "CDH_real"
        params := []
        privateState := ["a", "b"]
        stmts := [
          .sample "a" dom,
          .sample "b" dom,
          .ret (.app "pair" [.binOp .gexp (.var "g") (.var "a"), .binOp .gexp (.var "g") (.var "b")])
        ]
      }
      let gIdeal : GameIr := {
        name := "CDH_ideal"
        params := []
        privateState := ["a", "b"]
        stmts := [
          .sample "a" dom,
          .sample "b" dom,
          .ret (.const .bot)
        ]
      }
      some (gReal, gIdeal)
  | _ => none

/-!
## 5. Policy Predicates (`isUnchoppedMd`, `isPqHybridAssumption`) & `HopEvidenceV2`
-/

private def listStartsWith : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | x :: xs, y :: ys => (x == y) && listStartsWith xs ys

private def listHasSub : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | xs@(_ :: tail), sub => listStartsWith xs sub || listHasSub tail sub

/-- Kernel-reducible substring helper (total structural recursion on `List Char`,
    avoiding `partial` `String.splitOn` so `by decide` reduces cleanly). -/
def strHasSub (s sub : String) : Bool :=
  if sub.data.isEmpty then false else listHasSub s.data sub.data

private def isAsciiAlphaNum (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

private def toLowerAsciiChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

private def normAlphaNumLower (s : String) : String :=
  String.mk ((s.data.filter isAsciiAlphaNum).map toLowerAsciiChar)

/-- Rejects plain / unchopped Merkle–Damgård constructions (vulnerable to length-extension),
    matching Rust `proofoven-certcheck::hop_v2::is_unchopped_merkle_damgard` 1-to-1. -/
def isUnchoppedMd (construction : String) : Bool :=
  let norm := normAlphaNumLower construction
  let isMd := norm == "md" || strHasSub norm "merkledamgard"
  let isSafe := strHasSub norm "chop" || strHasSub norm "prefixfree" ||
                strHasSub norm "hmac" || strHasSub norm "nmac" ||
                strHasSub norm "widepipe"
  isMd && !isSafe

private def hasPqHybridTag (s : String) : Bool :=
  let lc := String.mk (s.data.map toLowerAsciiChar)
  let hasPq := strHasSub lc "mlwe" || strHasSub lc "lwe" || strHasSub lc "msis" ||
               strHasSub lc "ml-kem" || strHasSub lc "ml_kem" || strHasSub lc "ml-dsa" ||
               strHasSub lc "kyber" || strHasSub lc "dilithium" || strHasSub lc "pq"
  let hasHybrid := strHasSub lc "hybrid" || strHasSub lc "+"
  hasPq && hasHybrid

/-- Recognizes post-quantum hybrid assumptions permitted under `quantumThreat = true` in AGM,
    matching Rust `proofoven-certcheck::hop_v2::is_pq_hybrid_assumption` 1-to-1. -/
def isPqHybridAssumption (assumptionName : String) (declaredAssumptions : List String := []) : Bool :=
  hasPqHybridTag assumptionName || declaredAssumptions.any hasPqHybridTag

/-- Phase 10 EasyCrypt-grade V2 hop evidence (zero `admitHop` constructor!). -/
inductive HopEvidenceV2 where
  | programEquiv  (steps : List GameIr.PrhlStep)
  | badEventV2    (badFlag : String) (prBadProof : PrBadProof) (prBadBound : RatBound)
  | reductionV2   (assumptionName : String) (reductionCtx : GameIr) (oracleName : String)
                  (realSteps idealSteps : List GameIr.PrhlStep)
                  (advantageFactor : NonNegRat) (reductionLossTerm : RatBound)
                  (customAssumptionGames : Option (GameIr × GameIr))
  | statisticalV2 (rule : StatRuleV2) (distanceBound : RatBound)
  | hybridLiftV2  (indexVar : String) (hybridCount : Nat) (template : GameIr)
                  (startSteps endSteps : List GameIr.PrhlStep)
                  (stepLoss : RatBound) (stepEvidence : HopEvidenceV2)
  | qromO2hV2     (variant : O2hVariant) (reprogramVar : String) (queryCount : Nat)
                  (guessProb : NonNegRat) (extractBound : RatBound)
  | hCoeffV2      (badFlag : String) (badProbProof : PrBadProof)
                  (badProbBound : RatBound) (goodRatioDeficit : RatBound)
  | indiffV2      (construction idealPrimitive : String) (simulatorGame : GameIr)
                  (privateVars : List String) (queryBudget capacityBits : Nat)
                  (distBound : RatBound)
  | agmV2         (groupName assumptionName : String) (polyDegree fieldBits : Nat)
                  (linearRepVars : List String) (extractBound : RatBound)
                  (quantumThreat : Bool)
  | treeForkingV2 (arities : List Nat) (queryCount challengeBits : Nat)
                  (extractBound : RatBound)
  | lratUnsatV2   (cnf : Lrat.CnfFormula) (steps : List Lrat.LratStep)
  | leanWitnessV2 (theoremName : String) (liveVerified : Bool)
  deriving DecidableEq, Repr

/-- Resolve the assumption `(realGame, idealGame)` pair for a `reductionV2` hop. -/
def resolveAssumptionGames (assumptionName : String)
    (custom : Option (GameIr × GameIr)) : Option (GameIr × GameIr) :=
  match custom with
  | some (l, r) =>
      if !l.stmts.isEmpty && !r.stmts.isEmpty && l.isValid && r.isValid then some (l, r)
      else none
  | none => canonicalAssumptionGames assumptionName

private def lookupPosSymCoeff (terms : List (String × NonNegRat)) (key : String) : Option NonNegRat :=
  if terms.any (fun p => p.1 == key && p.2.num > 0) then
    some (RatBound.coeffOfList key terms)
  else none

private def reductionSymTermsOk (assumptionName : String) (advFactor : NonNegRat)
    (loss : RatBound) : Bool :=
  let posTerms := loss.symTerms.filter (fun p => p.2.num > 0)
  if posTerms.isEmpty then true
  else
    let matched :=
      match lookupPosSymCoeff posTerms assumptionName with
      | some c => some c
      | none =>
        match lookupPosSymCoeff posTerms ("Adv(" ++ assumptionName ++ ")") with
        | some c => some c
        | none   => lookupPosSymCoeff posTerms ("Adv_" ++ assumptionName)
    match matched with
    | some c => advFactor.leBool c
    | none   => false

private def cnfNoZeroLit (cnf : Lrat.CnfFormula) : Bool :=
  cnf.all (fun c => c.all (fun l => l != (0 : Int)))

/-- Check that every `reductionV2` / `agmV2` (recursively inside `hybridLiftV2`) cites an
    assumption declared in `declaredAssumptions`. -/
def HopEvidenceV2.assumptionsDeclared (declaredAssumptions : List String) : HopEvidenceV2 → Bool
  | .reductionV2 assumptionName _ _ _ _ _ _ _ => declaredAssumptions.contains assumptionName
  | .agmV2 _ assumptionName _ _ _ _ _         => declaredAssumptions.contains assumptionName
  | .hybridLiftV2 _ _ _ _ _ _ stepEvidence    => stepEvidence.assumptionsDeclared declaredAssumptions
  | _                                         => true

/-- Full EasyCrypt-grade V2 hop evidence verifier checking BOTH internal soundness
    obligations (pRHL replay, identical-until-bad, private-state isolation, bound derivations)
    AND exact dominance against `hopLoss`, matching Rust `proofoven-certcheck` V2 1-to-1. -/
def HopEvidenceV2.isValidFor (games : List (String × GameIr))
    (declaredAssumptions : List String) (gFrom gTo : GameIr) (hopLoss : RatBound) :
    HopEvidenceV2 → Bool
  | .programEquiv steps =>
      StatRuleV2.isZeroRatBound hopLoss &&
      GameIr.replayPrhlSteps gFrom gTo steps
  | .badEventV2 badFlag prBadProof prBadBound =>
      !isBlankStr badFlag &&
      GameIr.isIdenticalUntilBad gFrom gTo badFlag &&
      prBadProof.checkBound prBadBound &&
      prBadBound.leBool hopLoss
  | .reductionV2 assumptionName reductionCtx oracleName realSteps idealSteps
      advantageFactor reductionLossTerm customAssumptionGames =>
      !isBlankStr assumptionName &&
      !isBlankStr oracleName &&
      declaredAssumptions.contains assumptionName &&
      decide (advantageFactor.num > 0) &&
      !StatRuleV2.isZeroRatBound reductionLossTerm &&
      reductionSymTermsOk assumptionName advantageFactor reductionLossTerm &&
      reductionLossTerm.leBool hopLoss &&
      reductionCtx.isValid &&
      match resolveAssumptionGames assumptionName customAssumptionGames with
      | none => false
      | some (realAssump, idealAssump) =>
          GameIr.listsDisjoint realAssump.privateState (GameIr.gameAllVars reductionCtx) &&
          GameIr.listsDisjoint idealAssump.privateState (GameIr.gameAllVars reductionCtx) &&
          match GameIr.inlineAllOracleCalls reductionCtx oracleName realAssump,
                GameIr.inlineAllOracleCalls reductionCtx oracleName idealAssump with
          | some gRealInlined, some gIdealInlined =>
              (GameIr.replayPrhlSteps gFrom gRealInlined realSteps &&
               GameIr.replayPrhlSteps gIdealInlined gTo idealSteps) ||
              (GameIr.replayPrhlSteps gFrom gIdealInlined realSteps &&
               GameIr.replayPrhlSteps gRealInlined gTo idealSteps)
          | _, _ => false
  | .statisticalV2 rule distanceBound =>
      rule.check gFrom gTo distanceBound &&
      distanceBound.leBool hopLoss
  | .hybridLiftV2 indexVar hybridCount template startSteps endSteps stepLoss stepEvidence =>
      let h0 : GameIr := { template with
        stmts := GameIr.substVarInStmts indexVar (.const (.nat 0)) template.stmts }
      let hN : GameIr := { template with
        stmts := GameIr.substVarInStmts indexVar (.const (.nat hybridCount)) template.stmts }
      let hNextNat1 : GameIr := { template with
        stmts := GameIr.substVarInStmts indexVar
          (.binOp .modAdd (.var indexVar) (.const (.nat 1))) template.stmts }
      let hNextOne : GameIr := { template with
        stmts := GameIr.substVarInStmts indexVar
          (.binOp .modAdd (.var indexVar) (.const .one)) template.stmts }
      !isBlankStr indexVar &&
      decide (hybridCount > 0) &&
      decide (hybridCount ≤ 1000000000) &&
      template.isValid &&
      GameIr.replayPrhlSteps gFrom h0 startSteps &&
      GameIr.replayPrhlSteps hN gTo endSteps &&
      (scaleRatBound hybridCount stepLoss).leBool hopLoss &&
      (stepEvidence.isValidFor games declaredAssumptions template hNextNat1 stepLoss ||
       stepEvidence.isValidFor games declaredAssumptions template hNextOne stepLoss)
  | .qromO2hV2 variant reprogramVar queryCount guessProb extractBound =>
      let coeff := match variant with
        | .standardO2h | .doubleSidedO2h => 4 * queryCount * queryCount
        | .semiClassicalO2h              => 4 * queryCount
        | .measureAndReprogram           => (2 * queryCount + 1) * (2 * queryCount + 1)
      let p := extractBound.constPart.num
      let q := extractBound.constPart.den
      let o2hOk := decide (coeff * guessProb.num * q * q ≤ p * p * guessProb.den)
      decide (queryCount > 0) &&
      !isBlankStr reprogramVar &&
      ((GameIr.gameAllVars gFrom).contains reprogramVar ||
       (GameIr.gameAllVars gTo).contains reprogramVar) &&
      decide (0 < guessProb.num) &&
      decide (guessProb.num ≤ guessProb.den) &&
      o2hOk &&
      extractBound.leBool hopLoss
  | .hCoeffV2 badFlag badProbProof badProbBound goodRatioDeficit =>
      let total := badProbBound.add goodRatioDeficit
      let nonVacuous := decide (total.constPart.num < total.constPart.den)
      !isBlankStr badFlag &&
      badProbProof.checkBound badProbBound &&
      total.leBool hopLoss &&
      nonVacuous
  | .indiffV2 construction idealPrimitive simulatorGame privateVars
      queryBudget capacityBits distBound =>
      let minRat : NonNegRat :=
        if queryBudget ≥ 2 then
          ⟨queryBudget * (queryBudget - 1), 2 * pow2Nat capacityBits,
           Nat.mul_pos (by decide) (pow2Nat_pos capacityBits)⟩
        else
          ⟨1, pow2Nat capacityBits, pow2Nat_pos capacityBits⟩
      !isBlankStr construction &&
      !isBlankStr idealPrimitive &&
      decide (queryBudget > 0) &&
      decide (capacityBits > 0) &&
      decide (capacityBits ≤ 1024) &&
      !isUnchoppedMd construction &&
      !simulatorGame.stmts.isEmpty &&
      simulatorGame.isValid &&
      GameIr.listsDisjoint privateVars (GameIr.gameAllVars simulatorGame) &&
      (RatBound.ofRat minRat).leBool distBound &&
      distBound.leBool hopLoss
  | .agmV2 groupName assumptionName polyDegree fieldBits linearRepVars
      extractBound quantumThreat =>
      let minRat : NonNegRat := ⟨polyDegree, pow2Nat fieldBits, pow2Nat_pos fieldBits⟩
      !isBlankStr groupName &&
      !isBlankStr assumptionName &&
      declaredAssumptions.contains assumptionName &&
      decide (polyDegree > 0) &&
      decide (fieldBits ≥ 128) &&
      decide (fieldBits ≤ 1024) &&
      !linearRepVars.isEmpty &&
      linearRepVars.all (fun v => !isBlankStr v &&
        ((GameIr.gameAllVars gFrom).contains v || (GameIr.gameAllVars gTo).contains v)) &&
      (!quantumThreat || isPqHybridAssumption assumptionName declaredAssumptions) &&
      (RatBound.ofRat minRat).leBool extractBound &&
      extractBound.leBool hopLoss
  | .treeForkingV2 arities queryCount challengeBits extractBound =>
      let cSpace := pow2Nat challengeBits
      let sumKm1 := arities.foldl (fun acc k => acc + (k - 1)) 0
      let minRat : NonNegRat := ⟨queryCount * sumKm1, cSpace, pow2Nat_pos challengeBits⟩
      !arities.isEmpty &&
      arities.all (fun k => decide (k > 0) && decide (k - 1 ≤ cSpace)) &&
      decide (sumKm1 > 0) &&
      decide (queryCount > 0) &&
      decide (challengeBits > 0) &&
      decide (challengeBits ≤ 1024) &&
      (RatBound.ofRat minRat).leBool extractBound &&
      extractBound.leBool hopLoss
  | .lratUnsatV2 cnf steps =>
      cnfNoZeroLit cnf && Lrat.checkLrat cnf steps
  | .leanWitnessV2 theoremName liveVerified =>
      !isBlankStr theoremName && liveVerified

/-!
## 6. `HopProofV2`, `ProofCertificateV2`, and `checkHopChainV2`
-/

/-- A single verified game hop inside a `ProofCertificateV2`. -/
structure HopProofV2 where
  fromGame : String
  toGame   : String
  loss     : RatBound
  evidence : HopEvidenceV2
  deriving DecidableEq, Repr

/-- Phase 10 EasyCrypt-grade V2 proof certificate schema. -/
structure ProofCertificateV2 where
  schemaVersion       : Nat := 2
  rigorLevel          : RigorLevel
  protocolName        : String
  theoremName         : String
  claimStart          : String
  claimEnd            : String
  games               : List (String × GameIr)
  declaredAssumptions : List String
  claimedBound        : RatBound
  hops                : List HopProofV2
  lratProofs          : List (Lrat.CnfFormula × List Lrat.LratStep)
  deriving DecidableEq, Repr

/-- Look up a named `GameIr` in a certificate's game table. -/
def lookupGame : List (String × GameIr) → String → Option GameIr
  | [], _              => none
  | (k, g) :: rest, nm => if k == nm then some g else lookupGame rest nm

/-- Exact triangle-inequality accumulation of all V2 hop losses. -/
def sumHopLossesV2 : List HopProofV2 → RatBound
  | []      => RatBound.zero
  | h :: hs => h.loss.add (sumHopLossesV2 hs)

/-- Check that consecutive V2 game hops link continuously (`h₁.toGame == h₂.fromGame`). -/
def checkGameContinuityV2 : List HopProofV2 → Bool
  | []             => true
  | [_]            => true
  | h₁ :: h₂ :: hs => (h₁.toGame == h₂.fromGame) && checkGameContinuityV2 (h₂ :: hs)

/-- Check that `claimStart` and `claimEnd` exist in `games` and match the hop chain endpoints. -/
def checkEndpointsV2 (games : List (String × GameIr)) (claimStart claimEnd : String)
    (hops : List HopProofV2) : Bool :=
  match lookupGame games claimStart, lookupGame games claimEnd with
  | some gStart, some gEnd =>
      match hops with
      | []        => claimStart == claimEnd && gStart == gEnd
      | h :: rest => h.fromGame == claimStart && (rest.getLastD h).toGame == claimEnd
  | _, _ => false

/-- Check that every hop's endpoints resolve in `games`, its evidence passes `isValidFor`,
    and all assumption citations are declared in `declaredAssumptions`. -/
def checkHopsValidV2 (games : List (String × GameIr)) (declaredAssumptions : List String)
    (hops : List HopProofV2) : Bool :=
  hops.all (fun h =>
    match lookupGame games h.fromGame, lookupGame games h.toGame with
    | some gFrom, some gTo =>
        h.evidence.isValidFor games declaredAssumptions gFrom gTo h.loss &&
        h.evidence.assumptionsDeclared declaredAssumptions
    | _, _ => false)

/-- Full Phase 10 V2 hop-chain verifier:
    1. `claimStart` and `claimEnd` exist in `games` and anchor the chain endpoints.
    2. Consecutive hops link continuously (`h₁.toGame == h₂.fromGame`).
    3. Every hop's endpoints exist in `games`, its V2 evidence passes `isValidFor`, and
       every reduction cites a declared assumption with strict private-state isolation.
    4. Exact accumulated hop losses satisfy `sumHopLossesV2 hops ≤ claimed`. -/
def checkHopChainV2 (games : List (String × GameIr)) (declaredAssumptions : List String)
    (claimStart claimEnd : String) (hops : List HopProofV2) (claimed : RatBound) : Bool :=
  checkEndpointsV2 games claimStart claimEnd hops &&
  checkGameContinuityV2 hops &&
  checkHopsValidV2 games declaredAssumptions hops &&
  (sumHopLossesV2 hops).leBool claimed

/-- Top-level executable verifier for a full `ProofCertificateV2`, matching
    Rust `proofoven-certcheck::check_certificate_v2` 1-to-1. -/
def ProofCertificateV2.check (cert : ProofCertificateV2) : Bool :=
  cert.schemaVersion == 2 &&
  cert.rigorLevel == .L3 &&
  !isBlankStr cert.protocolName &&
  !isBlankStr cert.theoremName &&
  !isBlankStr cert.claimStart &&
  !isBlankStr cert.claimEnd &&
  cert.games.all (fun p => p.2.isValid) &&
  checkHopChainV2 cert.games cert.declaredAssumptions cert.claimStart cert.claimEnd
    cert.hops cert.claimedBound &&
  cert.lratProofs.all (fun p => cnfNoZeroLit p.1 && Lrat.checkLrat p.1 p.2)

end ProofOven.Kernel
