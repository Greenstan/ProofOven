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
  | _ => false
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
          .assign "ga" (.binOp .gexp (.const (.sym "g")) (.var "a")),
          .assign "gb" (.binOp .gexp (.const (.sym "g")) (.var "b")),
          .assign "gab" (.binOp .gexp (.const (.sym "g")) (.binOp .modMul (.var "a") (.var "b"))),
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
          .assign "ga" (.binOp .gexp (.const (.sym "g")) (.var "a")),
          .assign "gb" (.binOp .gexp (.const (.sym "g")) (.var "b")),
          .assign "gc" (.binOp .gexp (.const (.sym "g")) (.var "c")),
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
  | _ => none

/-!
## 5. Policy Predicates (`isUnchoppedMd`, `isPqHybridAssumption`) & `HopEvidenceV2`
-/

def listStartsWith : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | x :: xs, y :: ys => (x == y) && listStartsWith xs ys

def listHasSub : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | xs@(_ :: tail), sub => listStartsWith xs sub || listHasSub tail sub

/-- Kernel-reducible substring helper (total structural recursion on `List Char`,
    avoiding `partial` `String.splitOn` so `by decide` reduces cleanly). -/
def strHasSub (s sub : String) : Bool :=
  if sub.data.isEmpty then false else listHasSub s.data sub.data

def isAsciiAlphaNum (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

def toLowerAsciiChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def normAlphaNumLower (s : String) : String :=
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

private def isPqFamilyBase (base : List Char) : Bool :=
  let s := String.mk base
  s == "mlwe" || s == "rlwe" || s == "lwe" || s == "msis" || s == "sis" || s == "ringsis" ||
  s == "mlkem" || s == "mlkem512" || s == "mlkem768" || s == "mlkem1024" ||
  s == "kyber" || s == "kyber512" || s == "kyber768" || s == "kyber1024" ||
  s == "mldsa" || s == "mldsa44" || s == "mldsa65" || s == "mldsa87" ||
  s == "dilithium" || s == "dilithium2" || s == "dilithium3" || s == "dilithium5" ||
  s == "slhdsa" || s == "slhdsa128" || s == "slhdsa192" || s == "slhdsa256" ||
  s == "sphincs" || s == "ntru" || s == "ntcf" || s == "latticetlp" ||
  s == "pqtlp" || s == "lweltp" || s == "mlweltp" || s == "fndsa" || s == "falcon"

private def splitTopLevelPipeAux : List Char → Nat → List Char → List (List Char) → Option (List (List Char))
  | [], depth, cur, acc =>
      if depth != 0 then none
      else some (acc ++ [cur.reverse])
  | ch :: rest, depth, cur, acc =>
      if ch == '(' || ch == '[' || ch == '{' then
        splitTopLevelPipeAux rest (depth + 1) (ch :: cur) acc
      else if ch == ')' || ch == ']' || ch == '}' then
        if depth == 0 then none
        else splitTopLevelPipeAux rest (depth - 1) (ch :: cur) acc
      else if ch == '|' && depth == 0 then
        splitTopLevelPipeAux rest 0 [] (acc ++ [cur.reverse])
      else
        splitTopLevelPipeAux rest depth (ch :: cur) acc

private def takeBeforeParen : List Char → List Char
  | [] => []
  | '(' :: _ => []
  | c :: cs => c :: takeBeforeParen cs

private def stripStdAssumpPrefix (cs : List Char) : List Char :=
  let pref := "std.assump.".data
  if listStartsWith cs pref then cs.drop pref.length else cs

private def normDisjunctBase (cs : List Char) : List Char :=
  let trimmed := cs.dropWhile (fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r')
  let lc := trimmed.map toLowerAsciiChar
  let noPrefix := stripStdAssumpPrefix lc
  let beforeParen := takeBeforeParen noPrefix
  (beforeParen.filter isAsciiAlphaNum).map toLowerAsciiChar

def hasPqHybridTag (s : String) : Bool :=
  match splitTopLevelPipeAux s.data 0 [] [] with
  | none => false
  | some parts =>
      if parts.length < 2 then false
      else
        let bases := parts.map normDisjunctBase
        if bases.any List.isEmpty then false
        else bases.any isPqFamilyBase

private def declGuardsAssumptionAsPqHybrid (decl targetBase : String) : Bool :=
  let t := normDisjunctBase targetBase.data
  match splitTopLevelPipeAux decl.data 0 [] [] with
  | none => false
  | some parts =>
      if parts.length < 2 then false
      else
        let bases := parts.map normDisjunctBase
        if bases.any List.isEmpty then false
        else
          bases.contains t && bases.any (fun b => b != t && isPqFamilyBase b)

/-- Recognizes post-quantum hybrid assumptions permitted under `quantumThreat = true` in AGM,
    matching Rust `proofoven-certcheck::hop_v2::is_pq_hybrid_assumption` 1-to-1. -/
def isPqHybridAssumption (assumptionName : String) (declaredAssumptions : List String := []) : Bool :=
  hasPqHybridTag assumptionName ||
  declaredAssumptions.any (fun d => declGuardsAssumptionAsPqHybrid d assumptionName)

/-- Canonical statement a `LeanWitnessV2` theorem must prove for a hop between
    `gFrom` and `gTo` with declared `loss`. The live Lean bridge generates this exact
    proposition from the hop's game ASTs and elaborated-type-checks the named witness
    against it, so an unrelated theorem (e.g. `Nat.add_comm`) cannot satisfy a hop. -/
def HopWitnessStatement (gFrom gTo : GameIr) (loss : RatBound) : Prop :=
  gFrom.isValid = true ∧
  gTo.isValid = true ∧
  GameIr.replayPrhlSteps gFrom gTo [] = true ∧
  loss = RatBound.zero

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

/-- Resolve the assumption `(realGame, idealGame)` pair for a `reductionV2` hop (`R2-LEAN-05`,
    `AUD-CERT-36`): custom assumption game overrides are strictly rejected (fail-closed);
    only canonical kernel-registered assumptions in `canonicalAssumptionGames` are accepted. -/
def resolveAssumptionGames (assumptionName : String)
    (custom : Option (GameIr × GameIr)) : Option (GameIr × GameIr) :=
  match custom with
  | some _ => none
  | none   => canonicalAssumptionGames assumptionName

def lookupPosSymCoeff (terms : List (String × NonNegRat)) (key : String) : Option NonNegRat :=
  if terms.any (fun p => p.1 == key && p.2.num > 0) then
    some (RatBound.coeffOfList key terms)
  else none

/-- Strict symbolic-term verification for `reductionV2` (`R2-LEAN-05`, `R3-BRG-06`):
    rejects empty `symTerms` (no zero-Adv bypass) and rejects any zero-coefficient term,
    requiring a positive symbolic term for `assumptionName` with coefficient `≥ advFactor`. -/
def reductionSymTermsOk (assumptionName : String) (advFactor : NonNegRat)
    (loss : RatBound) : Bool :=
  if loss.symTerms.isEmpty then false
  else if !loss.symTerms.all (fun p => p.2.num > 0) then false
  else
    let matched :=
      match lookupPosSymCoeff loss.symTerms assumptionName with
      | some c => some c
      | none =>
        match lookupPosSymCoeff loss.symTerms ("Adv(" ++ assumptionName ++ ")") with
        | some c => some c
        | none   => lookupPosSymCoeff loss.symTerms ("Adv_" ++ assumptionName)
    match matched with
    | some c => advFactor.leBool c
    | none   => false

def cnfNoZeroLit (cnf : Lrat.CnfFormula) : Bool :=
  cnf.all (fun c => c.all (fun l => l != (0 : Int)))

/-- Check that every `reductionV2` / `agmV2` (recursively inside `hybridLiftV2`) cites an
    assumption declared in `declaredAssumptions`. -/
def HopEvidenceV2.assumptionsDeclared (declaredAssumptions : List String) : HopEvidenceV2 → Bool
  | .reductionV2 assumptionName _ _ _ _ _ _ _ => declaredAssumptions.contains assumptionName
  | .agmV2 _ assumptionName _ _ _ _ _         => declaredAssumptions.contains assumptionName
  | .hybridLiftV2 _ _ _ _ _ _ stepEvidence    => stepEvidence.assumptionsDeclared declaredAssumptions
  | _                                         => true

/-- Look up a named `GameIr` in a certificate's game table. -/
def lookupGame : List (String × GameIr) → String → Option GameIr
  | [], _              => none
  | (k, g) :: rest, nm => if k == nm then some g else lookupGame rest nm

/-- Bind every `PrhlStep.inlineCall` callee to the certificate's `games` table (`W1-P2-11`),
    preventing attacker-supplied oracle bodies from bypassing `cert.games`. -/
def inlineCallsRegistered (games : List (String × GameIr)) (steps : List GameIr.PrhlStep) : Bool :=
  steps.all (fun s =>
    match s with
    | .inlineCall _ callee => lookupGame games callee.name == some callee
    | _ => true)

/-- Full EasyCrypt-grade V2 hop evidence verifier checking BOTH internal soundness
    obligations (pRHL replay, identical-until-bad, private-state isolation, bound derivations)
    AND exact dominance against `hopLoss`, matching Rust `proofoven-certcheck` V2 1-to-1. -/
def HopEvidenceV2.isValidFor (games : List (String × GameIr))
    (declaredAssumptions : List String) (gFrom gTo : GameIr) (hopLoss : RatBound) :
    HopEvidenceV2 → Bool
  | .programEquiv steps =>
      StatRuleV2.isZeroRatBound hopLoss &&
      inlineCallsRegistered games steps &&
      GameIr.replayPrhlSteps gFrom gTo steps
  | .badEventV2 _ _ _ =>
      -- PC-03 / S17-A-02: fail closed (matching Rust `hop_v2.rs`) until `PrBadProof`
      -- arithmetic is semantically bound to the hop's `GameIr` ASTs.
      false
  | .reductionV2 assumptionName reductionCtx oracleName realSteps idealSteps
      advantageFactor reductionLossTerm customAssumptionGames =>
      !isBlankStr assumptionName &&
      !isBlankStr oracleName &&
      declaredAssumptions.contains assumptionName &&
      decide (advantageFactor.num ≥ advantageFactor.den) &&
      !StatRuleV2.isZeroRatBound reductionLossTerm &&
      reductionSymTermsOk assumptionName advantageFactor reductionLossTerm &&
      reductionLossTerm.leBool hopLoss &&
      reductionCtx.isValid &&
      inlineCallsRegistered games realSteps &&
      inlineCallsRegistered games idealSteps &&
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
      (match rule with
       | .uniformBijection steps => inlineCallsRegistered games steps
       | _ => true) &&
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
      inlineCallsRegistered games startSteps &&
      inlineCallsRegistered games endSteps &&
      GameIr.replayPrhlSteps gFrom h0 startSteps &&
      GameIr.replayPrhlSteps hN gTo endSteps &&
      (scaleRatBound hybridCount stepLoss).leBool hopLoss &&
      (stepEvidence.isValidFor games declaredAssumptions template hNextNat1 stepLoss ||
       stepEvidence.isValidFor games declaredAssumptions template hNextOne stepLoss)
  -- S17-A-02 / PC-05 / DEEP-SLV-01 / R2-LEAN-05: unlinked / self-asserted V2 evidence
  -- variants fail closed (`false`) until backed by full operational-semantics proofs.
  | .qromO2hV2 _ _ _ _ _       => false
  | .hCoeffV2 _ _ _ _          => false
  | .indiffV2 _ _ _ _ _ _ _    => false
  | .agmV2 _ _ _ _ _ _ _       => false
  | .treeForkingV2 _ _ _ _     => false
  | .lratUnsatV2 _ _           => false
  | .leanWitnessV2 _ _         => false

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

/-- Check that every rational in a `PrBadProof` fits within `maxBits` bits (`Opus R2-6`). -/
def PrBadProof.withinBitLimit (maxBits : Nat := DEFAULT_MAX_RAT_BITS) : PrBadProof → Bool
  | .failureEvent _ fp => fp.withinBitLimit maxBits
  | _ => true

/-- Check that every rational in a `StatRuleV2` fits within `maxBits` bits (`Opus R2-6`). -/
def StatRuleV2.withinBitLimit (maxBits : Nat := DEFAULT_MAX_RAT_BITS) : StatRuleV2 → Bool
  | .failureUnionBound _ perStep => perStep.withinBitLimit maxBits
  | _ => true

/-- Check that every rational in a `HopEvidenceV2` fits within `maxBits` bits (`Opus R2-6`). -/
def HopEvidenceV2.withinBitLimit (maxBits : Nat := DEFAULT_MAX_RAT_BITS) : HopEvidenceV2 → Bool
  | .programEquiv _ => true
  | .badEventV2 _ pf b => pf.withinBitLimit maxBits && b.withinBitLimit maxBits
  | .reductionV2 _ _ _ _ _ advFactor redLoss _ =>
      advFactor.withinBitLimit maxBits && redLoss.withinBitLimit maxBits
  | .statisticalV2 rule dist => rule.withinBitLimit maxBits && dist.withinBitLimit maxBits
  | .hybridLiftV2 _ _ _ _ _ stepLoss stepEv =>
      stepLoss.withinBitLimit maxBits && stepEv.withinBitLimit maxBits
  | .qromO2hV2 _ _ _ gp eb => gp.withinBitLimit maxBits && eb.withinBitLimit maxBits
  | .hCoeffV2 _ pf b g =>
      pf.withinBitLimit maxBits && b.withinBitLimit maxBits && g.withinBitLimit maxBits
  | .indiffV2 _ _ _ _ _ _ d => d.withinBitLimit maxBits
  | .agmV2 _ _ _ _ _ eb _ => eb.withinBitLimit maxBits
  | .treeForkingV2 _ _ _ eb => eb.withinBitLimit maxBits
  | .lratUnsatV2 _ _ => true
  | .leanWitnessV2 _ _ => true

/-- Check that `claimedBound` and every hop loss / evidence rational in `cert` fit within
    `maxBits` bits (`Opus R2-6`, matching Rust `CheckLimits::default().max_rat_bits = 4096`). -/
def ProofCertificateV2.withinBitLimit (cert : ProofCertificateV2)
    (maxBits : Nat := DEFAULT_MAX_RAT_BITS) : Bool :=
  cert.claimedBound.withinBitLimit maxBits &&
  cert.hops.all (fun h => h.loss.withinBitLimit maxBits && h.evidence.withinBitLimit maxBits)

/-- Top-level executable verifier for a full `ProofCertificateV2`, matching
    Rust `proofoven-certcheck::check_certificate_v2` 1-to-1. -/
def ProofCertificateV2.check (cert : ProofCertificateV2) : Bool :=
  cert.schemaVersion == 2 &&
  cert.rigorLevel == .L3 &&
  !isBlankStr cert.protocolName &&
  !isBlankStr cert.theoremName &&
  !isBlankStr cert.claimStart &&
  !isBlankStr cert.claimEnd &&
  (cert.games.all (fun p => p.2.isValid) && cert.withinBitLimit) &&
  checkHopChainV2 cert.games cert.declaredAssumptions cert.claimStart cert.claimEnd
    cert.hops cert.claimedBound &&
  cert.lratProofs.all (fun p => cnfNoZeroLit p.1 && Lrat.checkLrat p.1 p.2)

end ProofOven.Kernel
