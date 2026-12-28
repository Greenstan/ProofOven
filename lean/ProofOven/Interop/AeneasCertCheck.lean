/-
  ProofOven.Interop.AeneasCertCheck
  Zero-`sorry`, pure-`Init` formal refinement contract (`CertCheckV2Refinement`) relating
  any Aeneas-extracted pure Rust `checkCertificateV2` verifier to the Lean 4 reference
  kernel `ProofOven.Kernel.ProofCertificateV2.check` / `checkHopChainV2`.
  Any Rust verifier satisfying `CertCheckV2Refinement` automatically inherits full
  `checkHopChainV2_sound` and `Lrat.checkLrat_sound` guarantees via `refinement_soundness`.
-/

import ProofOven.Kernel.HopProofV2
import ProofOven.Metatheory.GameIrSoundness

namespace ProofOven.Interop.AeneasCertCheck

open ProofOven.Kernel
open ProofOven.Metatheory.GameIrSoundness

/-- Formal refinement contract linking an Aeneas-extracted pure Rust V2 certificate checker
    (`rustCheckV2 : RustCert → Bool`) to the Lean 4 reference kernel
    (`ProofCertificateV2.check` / `checkHopChainV2`).
    `refines_sound` asserts that whenever the Rust checker accepts a certificate `rc`,
    the decoded Lean `ProofCertificateV2` is accepted by `ProofCertificateV2.check`. -/
structure CertCheckV2Refinement (RustCert : Type) where
  decode        : RustCert → ProofCertificateV2
  rustCheckV2   : RustCert → Bool
  refines_sound : ∀ rc : RustCert, rustCheckV2 rc = true → (decode rc).check = true

/-- Stronger bidirectional (exact functional equivalence) refinement contract for
    Aeneas-extracted pure Rust V2 certificate checkers. -/
structure CertCheckV2ExactRefinement (RustCert : Type) where
  decode        : RustCert → ProofCertificateV2
  rustCheckV2   : RustCert → Bool
  refines_exact : ∀ rc : RustCert, rustCheckV2 rc = (decode rc).check

/-- Every exact bidirectional refinement induces a soundness refinement. -/
def CertCheckV2ExactRefinement.toRefinement {RustCert : Type}
    (R : CertCheckV2ExactRefinement RustCert) : CertCheckV2Refinement RustCert where
  decode        := R.decode
  rustCheckV2   := R.rustCheckV2
  refines_sound := fun rc h => by rw [← R.refines_exact rc]; exact h

/-- Identity refinement witness for the Lean 4 kernel itself (`ProofCertificateV2.check`). -/
def leanReferenceRefinement : CertCheckV2Refinement ProofCertificateV2 where
  decode        := id
  rustCheckV2   := ProofCertificateV2.check
  refines_sound := fun _ h => h

private theorem forall_of_all_lrat {ps : List (Lrat.CnfFormula × List Lrat.LratStep)}
    (h : ps.all (fun p => p.1.all (fun c => c.all (fun l => l != (0 : Int))) && Lrat.checkLrat p.1 p.2) = true) :
    ∀ p, p ∈ ps → Lrat.checkLrat p.1 p.2 = true := by
  induction ps with
  | nil => intro p hp; cases hp
  | cons x xs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      intro p hp
      cases hp with
      | head => exact h.1.2
      | tail _ htail => exact ih h.2 p htail

/-- Main Aeneas refinement soundness theorem (`refinement_soundness`):
    if an Aeneas-extracted Rust V2 certificate verifier `R` accepts `rc`, then its decoded
    `cert := R.decode rc` satisfies:
    1. `cert.schemaVersion = 2`,
    2. `checkHopChainV2 cert.games cert.declaredAssumptions cert.claimStart cert.claimEnd cert.hops cert.claimedBound = true`,
    3. Exact advantage bound dominance `sumHopLossesV2 cert.hops ≤ cert.claimedBound`,
    4. Full endpoint resolution, hop continuity, valid V2 evidence, and strict private-state
       isolation for every reduction (inherited directly from `checkHopChainV2_sound`), and
    5. Mechanized `Lrat.Unsatisfiable cnf` for every bundled LRAT proof `(cnf, steps) ∈ cert.lratProofs`. -/
theorem refinement_soundness {RustCert : Type}
    (R : CertCheckV2Refinement RustCert)
    (E : CryptoExpr.CryptoCongruence) (hE : CryptoExpr.CanonicalTableValid E)
    (rc : RustCert) (hacc : R.rustCheckV2 rc = true) :
    let cert := R.decode rc
    cert.schemaVersion = 2 ∧
    checkHopChainV2 cert.games cert.declaredAssumptions cert.claimStart cert.claimEnd
      cert.hops cert.claimedBound = true ∧
    sumHopLossesV2 cert.hops ≤ cert.claimedBound ∧
    (lookupGame cert.games cert.claimStart).isSome = true ∧
    (lookupGame cert.games cert.claimEnd).isSome = true ∧
    checkGameContinuityV2 cert.hops = true ∧
    (∀ hp, hp ∈ cert.hops →
      ∃ gFrom gTo,
        lookupGame cert.games hp.fromGame = some gFrom ∧
        lookupGame cert.games hp.toGame = some gTo ∧
        hp.evidence.isValidFor cert.games cert.declaredAssumptions gFrom gTo hp.loss = true ∧
        hp.evidence.assumptionsDeclared cert.declaredAssumptions = true) ∧
    (∀ p, p ∈ cert.lratProofs → Lrat.Unsatisfiable p.1) := by
  have hchk := R.refines_sound rc hacc
  unfold ProofCertificateV2.check at hchk
  simp only [Bool.and_eq_true] at hchk
  have hVer : (R.decode rc).schemaVersion = 2 := eq_of_beq hchk.1.1.1.1.1.1.1.1
  have hChain : checkHopChainV2 (R.decode rc).games (R.decode rc).declaredAssumptions
      (R.decode rc).claimStart (R.decode rc).claimEnd
      (R.decode rc).hops (R.decode rc).claimedBound = true := hchk.1.2
  have ⟨hBound, hStart, hEnd, hCont, hHops⟩ :=
    checkHopChainV2_sound E hE (R.decode rc).games (R.decode rc).declaredAssumptions
      (R.decode rc).claimStart (R.decode rc).claimEnd
      (R.decode rc).hops (R.decode rc).claimedBound hChain
  refine ⟨hVer, hChain, hBound, hStart, hEnd, hCont, ?_, ?_⟩
  · intro hp hmem
    have ⟨gFrom, gTo, hf, ht, hv, hd, _⟩ := hHops hp hmem
    exact ⟨gFrom, gTo, hf, ht, hv, hd⟩
  · intro p hmem
    exact Lrat.checkLrat_sound p.1 p.2 (forall_of_all_lrat hchk.2 p hmem)

end ProofOven.Interop.AeneasCertCheck
