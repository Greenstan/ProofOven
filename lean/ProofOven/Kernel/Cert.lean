/-
  ProofOven.Kernel.Cert
  ProofCertificateV1 wire schema, symbolic BoundAST, and `Alpha26` codec
  round-trip soundness specification.
  Tier-A kernel leaf module (zero Mathlib imports, zero `sorry`).
-/

import ProofOven.Kernel.CostExpr

namespace ProofOven.Kernel

/-- ProofOven rigor level matching `proofoven_syntax::ast::Level`. -/
inductive RigorLevel where
  | L0
  | L1
  | L2
  | L3
  deriving DecidableEq, Repr

/-- Axiom audit policy enforced by `#proofoven_audit_axioms`. -/
inductive AxiomPolicy where
  | strictClassical
  | auditedQromLayer1
  deriving DecidableEq, Repr

/-- Symbolic security advantage bound AST (`BoundAST`) embedded in `ProofCertificateV1`. -/
inductive BoundAST (Var : Type) where
  | zero     : BoundAST Var
  | constRat : Nat → Nat → BoundAST Var
  | var      : Var → BoundAST Var
  | adv      : String → BoundAST Var
  | negl     : Var → BoundAST Var
  | add      : BoundAST Var → BoundAST Var → BoundAST Var
  | mul      : CostExpr Var → BoundAST Var → BoundAST Var
  | divPow2  : CostExpr Var → CostExpr Var → BoundAST Var
  | max      : BoundAST Var → BoundAST Var → BoundAST Var
  deriving DecidableEq, Repr

/-- Target security claim category carried by `ProofCertificateV1`. -/
inductive ClaimCert where
  | ucRealizes
  | simSecure
  | gameIndist
  | cryptanalyticBound
  deriving DecidableEq, Repr

/-- Individual game-hop justification node inside `ProofCertificateV1`. -/
inductive HopCert (Var : Type) where
  | eggEquiv            : String → String → List String → HopCert Var
  | badEvent            : String → String → String → BoundAST Var → HopCert Var
  | statistical         : String → String → String → BoundAST Var → HopCert Var
  | assumptionReduction : String → String → String → CostExpr Var → HopCert Var
  | hybridLift          : String → String → CostExpr Var → HopCert Var → HopCert Var
  | treeForking         : String → String → List (CostExpr Var) → BoundAST Var → HopCert Var
  | qromO2h             : String → String → String → BoundAST Var → HopCert Var
  | cryptanalyticLrat   : String → Nat → String → HopCert Var
  | admitHop            : String → String → String → BoundAST Var → HopCert Var
  | leanEscape          : String → String → String → HopCert Var
  deriving DecidableEq, Repr

/-- Returns `true` iff a hop contains no `admitHop` (recursively across hybrid lifts). -/
def HopCert.isAdmitFree {Var : Type} : HopCert Var → Bool
  | .admitHop _ _ _ _    => false
  | .hybridLift _ _ _ h  => h.isAdmitFree
  | _                    => true

/-- Canonical Rust <-> Lean 4 Proof Certificate Wire Protocol (`ProofCertificateV1`). -/
structure ProofCertificateV1 (Var : Type) where
  schemaVersion       : Nat := 1
  protocolBlake3      : String
  scenarioId          : String
  rigorLevel          : RigorLevel
  targetClaim         : ClaimCert
  declaredAssumptions : List String
  hops                : List (HopCert Var)
  finalBoundAst       : BoundAST Var
  axiomPolicy         : AxiomPolicy
  deriving DecidableEq, Repr

/-- A certificate passes strict L3 admission gating only when `schemaVersion = 1`,
    `rigorLevel = .L3`, and every hop is admit-free. -/
def ProofCertificateV1.isStrictL3Valid {Var : Type} (cert : ProofCertificateV1 Var) : Bool :=
  cert.schemaVersion == 1 &&
  cert.rigorLevel == .L3 &&
  cert.hops.all HopCert.isAdmitFree

/-!
## `Alpha26` Bijective Classical Alphabet Codec (`A..Z` <-> `Fin 26`)

Matches `std.text.Alpha26` in `specs/02-stdlib-primitives-and-assumptions/catalog.md`.
-/

namespace Alpha26

/-- Encode a single uppercase ASCII character `'A'..'Z'` into `Fin 26`. -/
def encodeChar (c : Char) : Option (Fin 26) :=
  if h1 : 'A'.toNat ≤ c.toNat then
    if h2 : c.toNat < 'A'.toNat + 26 then
      some ⟨c.toNat - 'A'.toNat, by omega⟩
    else
      none
  else
    none

/-- Decode a `Fin 26` element (`0..25`) back into uppercase ASCII `'A'..'Z'`. -/
def decodeChar (x : Fin 26) : Char :=
  Char.ofNat ('A'.toNat + x.val)

/-- Encode a list of characters into `List (Fin 26)`, failing on non-`A..Z` characters. -/
def encodeList : List Char → Option (List (Fin 26))
  | []      => some []
  | c :: cs =>
      match encodeChar c, encodeList cs with
      | some x, some xs => some (x :: xs)
      | _,      _       => none

/-- Decode a list of `Fin 26` elements into uppercase ASCII characters. -/
def decodeList (xs : List (Fin 26)) : List Char :=
  xs.map decodeChar

/-- Encode a normalized uppercase ASCII string into `List (Fin 26)`. -/
def encode (s : String) : Option (List (Fin 26)) :=
  encodeList s.data

/-- Decode `List (Fin 26)` back into an uppercase ASCII `String`. -/
def decode (xs : List (Fin 26)) : String :=
  String.mk (decodeList xs)

/-- Round-trip character lemma: encoding a decoded `Fin 26` letter recovers it identically. -/
theorem encodeChar_decodeChar (x : Fin 26) :
    encodeChar (decodeChar x) = some x := by
  revert x
  decide

/-- Round-trip character lemma: decoding an encoded character recovers the original character. -/
theorem decodeChar_encodeChar (c : Char) (x : Fin 26)
    (h : encodeChar c = some x) :
    decodeChar x = c := by
  unfold encodeChar at h
  split at h
  · split at h
    · cases h
      unfold decodeChar
      have hsum : 'A'.toNat + (c.toNat - 'A'.toNat) = c.toNat := by omega
      rw [hsum, Char.ofNat_toNat]
    · cases h
  · cases h

/-- List-level `encodeList (decodeList xs) = some xs`. -/
theorem encodeList_decodeList : ∀ xs : List (Fin 26),
    encodeList (decodeList xs) = some xs
  | [] => rfl
  | x :: xs => by
      have ih := encodeList_decodeList xs
      simp only [decodeList] at ih ⊢
      simp only [List.map, encodeList, encodeChar_decodeChar x, ih]

/-- List-level `encodeList cs = some xs → decodeList xs = cs`. -/
theorem decodeList_encodeList : ∀ (cs : List Char) (xs : List (Fin 26)),
    encodeList cs = some xs → decodeList xs = cs
  | [], xs, h => by
      simp only [encodeList, Option.some.injEq] at h
      subst h
      rfl
  | c :: cs, xs, h => by
      simp only [encodeList] at h
      cases hc : encodeChar c with
      | none =>
          rw [hc] at h
          cases h
      | some y =>
          cases hcs : encodeList cs with
          | none =>
              rw [hc, hcs] at h
              cases h
          | some ys =>
              rw [hc, hcs] at h
              simp only [Option.some.injEq] at h
              subst h
              have ih := decodeList_encodeList cs ys hcs
              simp only [decodeList] at ih ⊢
              simp only [List.map, decodeChar_encodeChar c y hc, ih]

/-- `Alpha26.encode_decode_id`: encoding a decoded letter list is an exact identity. -/
theorem encode_decode_id (xs : List (Fin 26)) :
    encode (decode xs) = some xs := by
  simp only [encode, decode]
  exact encodeList_decodeList xs

/-- `Alpha26.decode_encode_id`: decoding a successfully encoded normalized string
    recovers the exact input string. -/
theorem decode_encode_id (s : String) (xs : List (Fin 26))
    (h : encode s = some xs) :
    decode xs = s := by
  cases s with
  | mk cs =>
    simp only [encode, decode] at h ⊢
    exact congrArg String.mk (decodeList_encodeList cs xs h)

end Alpha26
end ProofOven.Kernel
