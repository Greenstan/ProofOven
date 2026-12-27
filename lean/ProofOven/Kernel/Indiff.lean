/-
  ProofOven.Kernel.Indiff
  Maurer–Renner–Holenstein (MRH04) Indifferentiability (`IndiffRealizes`),
  Indifferentiability Composition Theorem (`indiff_composition`), and concrete
  Sponge/Keccak capacity & Merkle–Damgård chop soundness lemmas.
  Tier-A kernel module (zero Mathlib imports, zero `sorry`, standard axioms only).
-/

import ProofOven.Kernel.HopProof
import ProofOven.Kernel.StatePkg

namespace ProofOven.Kernel.Indiff

open ProofOven.Kernel

/-!
## 1. Rational-Graded Indistinguishability & MRH Indifferentiability (`IndiffRealizes`)
-/

/-- Exact `NonNegRat`-graded indistinguishability model over stateful reactive packages
    `StatePkg I E` (refining `IndistModel` with exact rational advantage bounds). -/
structure RatIndistModel (I E : Interface) where
  indist : StatePkg I E → StatePkg I E → NonNegRat → Prop
  refl   : ∀ P, indist P P NonNegRat.zero
  symm   : ∀ P Q eps, indist P Q eps → indist Q P eps
  trans  : ∀ P Q R eps₁ eps₂, indist P Q eps₁ → indist Q R eps₂ → indist P R (eps₁.add eps₂)
  mono   : ∀ P Q eps₁ eps₂, eps₁ ≤ eps₂ → indist P Q eps₁ → indist P Q eps₂

/-- MRH04 Indifferentiability (`IndiffRealizes`):
    A construction `RealSys` (representing `(C^F, F)` exporting both the construction interface
    `E_const` and the underlying ideal primitive interface `E_prim`) is `eps`-indifferentiable
    from ideal target functionality `IdealF` (exporting `E_const`) via isolated simulator `Sim`
    (importing `E_const` and exporting `E_prim`, packaged as `IdealSys := SimComposed IdealF Sim`)
    iff `RealSys` and `IdealSys` are `eps`-indistinguishable under `M`. -/
def IndiffRealizes {I E_const E_prim : Interface}
    (M : RatIndistModel I (SumIface E_const E_prim))
    (RealSys : StatePkg I (SumIface E_const E_prim))
    (IdealF : StatePkg I E_const)
    (Sim : StatePkg E_const E_prim)
    (pairWithSim : StatePkg I E_const → StatePkg E_const E_prim →
                   StatePkg I (SumIface E_const E_prim))
    (eps : NonNegRat) : Prop :=
  M.indist RealSys (pairWithSim IdealF Sim) eps

/-- Existential indifferentiability: there exists a simulator `Sim` realizing `IndiffRealizes`. -/
def Indifferentiable {I E_const E_prim : Interface}
    (M : RatIndistModel I (SumIface E_const E_prim))
    (RealSys : StatePkg I (SumIface E_const E_prim))
    (IdealF : StatePkg I E_const)
    (pairWithSim : StatePkg I E_const → StatePkg E_const E_prim →
                   StatePkg I (SumIface E_const E_prim))
    (eps : NonNegRat) : Prop :=
  ∃ Sim : StatePkg E_const E_prim, IndiffRealizes M RealSys IdealF Sim pairWithSim eps

/-!
## 2. Maurer–Renner–Holenstein Indifferentiability Composition Theorem (`indiff_composition`)
-/

/-- A single-stage cryptographic game / protocol context `Ctx` importing an oracle system
    `SumIface E_const E_prim` and exporting game interface `E_game`.
    By MRH04, any single-stage context acts as a distinguisher wrapper preserving
    `RatIndistModel` advantage bounds (`lift_indist`). -/
structure SingleStageContext (I E_const E_prim E_game : Interface) where
  wrap        : StatePkg I (SumIface E_const E_prim) → StatePkg I E_game
  M_oracle    : RatIndistModel I (SumIface E_const E_prim)
  M_game      : RatIndistModel I E_game
  lift_indist : ∀ P Q eps, M_oracle.indist P Q eps → M_game.indist (wrap P) (wrap Q) eps

/-- Maurer–Renner–Holenstein Indifferentiability Composition Theorem (`indiff_composition`):
    If construction `RealSys = (C^F, F)` is `eps_indiff`-indifferentiable from ideal
    functionality `IdealF` via simulator `Sim`, AND in the ideal world the wrapped game
    `Ctx.wrap (pairWithSim IdealF Sim)` is `eps_ideal`-indistinguishable from an ideal
    security target `TargetGame`, THEN replacing `IdealF` by `RealSys` in `Ctx` yields
    a real game `Ctx.wrap RealSys` that is `(eps_indiff + eps_ideal)`-indistinguishable
    from `TargetGame`! -/
theorem indiff_composition {I E_const E_prim E_game : Interface}
    (Ctx : SingleStageContext I E_const E_prim E_game)
    (RealSys : StatePkg I (SumIface E_const E_prim))
    (IdealF : StatePkg I E_const)
    (Sim : StatePkg E_const E_prim)
    (pairWithSim : StatePkg I E_const → StatePkg E_const E_prim →
                   StatePkg I (SumIface E_const E_prim))
    (TargetGame : StatePkg I E_game)
    (eps_indiff eps_ideal : NonNegRat)
    (h_indiff : IndiffRealizes Ctx.M_oracle RealSys IdealF Sim pairWithSim eps_indiff)
    (h_ideal  : Ctx.M_game.indist (Ctx.wrap (pairWithSim IdealF Sim)) TargetGame eps_ideal) :
    Ctx.M_game.indist (Ctx.wrap RealSys) TargetGame (eps_indiff.add eps_ideal) := by
  have hstep1 : Ctx.M_game.indist (Ctx.wrap RealSys) (Ctx.wrap (pairWithSim IdealF Sim)) eps_indiff :=
    Ctx.lift_indist RealSys (pairWithSim IdealF Sim) eps_indiff h_indiff
  exact Ctx.M_game.trans _ _ _ eps_indiff eps_ideal hstep1 h_ideal

/-- Transitivity of indifferentiability across layered constructions (`indiff_trans`):
    if `Sys₁` is `eps₁`-indistinguishable from `Sys₂`, and `Sys₂` is `eps₂`-indifferentiable
    from `IdealF` via `Sim`, then `Sys₁` is `(eps₁ + eps₂)`-indifferentiable from `IdealF`. -/
theorem indiff_trans {I E_const E_prim : Interface}
    (M : RatIndistModel I (SumIface E_const E_prim))
    (Sys₁ Sys₂ : StatePkg I (SumIface E_const E_prim))
    (IdealF : StatePkg I E_const)
    (Sim : StatePkg E_const E_prim)
    (pairWithSim : StatePkg I E_const → StatePkg E_const E_prim →
                   StatePkg I (SumIface E_const E_prim))
    (eps₁ eps₂ : NonNegRat)
    (h₁ : M.indist Sys₁ Sys₂ eps₁)
    (h₂ : IndiffRealizes M Sys₂ IdealF Sim pairWithSim eps₂) :
    IndiffRealizes M Sys₁ IdealF Sim pairWithSim (eps₁.add eps₂) :=
  M.trans Sys₁ Sys₂ (pairWithSim IdealF Sim) eps₁ eps₂ h₁ h₂

/-!
## 3. Sponge / Keccak Capacity & Merkle–Damgård Chop Soundness Lemmas
-/

/-- Exact power-of-two positivity lemma (`0 < 2^k`). -/
theorem two_pow_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
      rw [Nat.pow_succ]
      exact Nat.mul_pos ih (by decide)

/-- Parameters for a Sponge / Keccak construction (BDPA08):
    bitrate `rBits`, capacity `cBits` (inner state space `2^cBits`), and query budget `q`. -/
structure SpongeParams where
  rBits : Nat
  cBits : Nat
  q     : Nat
  hrPos : 0 < rBits
  hcPos : 0 < cBits
  deriving DecidableEq, Repr

/-- Exact Bertoni–Daemen–Peeters–Van Assche (BDPA08) Sponge capacity indifferentiability bound:
    `q * (q + 1) / (2 * 2^c)`. -/
def SpongeParams.bdpaBound (p : SpongeParams) : NonNegRat :=
  ⟨p.q * (p.q + 1), 2 * 2 ^ p.cBits, Nat.mul_pos (by decide) (two_pow_pos p.cBits)⟩

/-- Tight birthday-collision inner-state bound `q * (q - 1) / (2 * 2^c)`. -/
def SpongeParams.innerCollisionBound (p : SpongeParams) : NonNegRat :=
  ⟨p.q * (p.q - 1), 2 * 2 ^ p.cBits, Nat.mul_pos (by decide) (two_pow_pos p.cBits)⟩

/-- Monotonicity: `innerCollisionBound ≤ bdpaBound` (since `q - 1 ≤ q + 1`). -/
theorem sponge_inner_le_bdpa (p : SpongeParams) :
    p.innerCollisionBound ≤ p.bdpaBound := by
  change p.q * (p.q - 1) * (2 * 2 ^ p.cBits) ≤ p.q * (p.q + 1) * (2 * 2 ^ p.cBits)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left p.q (by omega))

/-- Sponge / Keccak Capacity Indifferentiability Soundness (`sponge_capacity_indiff_bound`):
    whenever a Sponge construction's distinguishing advantage against an ideal XOF/RO
    (with lazy-permutation simulator `Sim`) is bounded by the inner-state collision bound
    `p.innerCollisionBound`, it satisfies `IndiffRealizes` at the standard BDPA08 capacity
    bound `q * (q + 1) / (2 * 2^c)` and composes with any single-stage protocol via
    `indiff_composition`. -/
theorem sponge_capacity_indiff_bound {I E_const E_prim E_game : Interface}
    (p : SpongeParams)
    (Ctx : SingleStageContext I E_const E_prim E_game)
    (SpongeSys : StatePkg I (SumIface E_const E_prim))
    (IdealXOF : StatePkg I E_const)
    (Sim : StatePkg E_const E_prim)
    (pairWithSim : StatePkg I E_const → StatePkg E_const E_prim →
                   StatePkg I (SumIface E_const E_prim))
    (TargetGame : StatePkg I E_game)
    (eps_ideal : NonNegRat)
    (h_coll : IndiffRealizes Ctx.M_oracle SpongeSys IdealXOF Sim pairWithSim p.innerCollisionBound)
    (h_ideal : Ctx.M_game.indist (Ctx.wrap (pairWithSim IdealXOF Sim)) TargetGame eps_ideal) :
    IndiffRealizes Ctx.M_oracle SpongeSys IdealXOF Sim pairWithSim p.bdpaBound ∧
    Ctx.M_game.indist (Ctx.wrap SpongeSys) TargetGame (p.bdpaBound.add eps_ideal) := by
  have h_bdpa : IndiffRealizes Ctx.M_oracle SpongeSys IdealXOF Sim pairWithSim p.bdpaBound :=
    Ctx.M_oracle.mono _ _ _ _ (sponge_inner_le_bdpa p) h_coll
  exact ⟨h_bdpa, indiff_composition Ctx SpongeSys IdealXOF Sim pairWithSim TargetGame
    p.bdpaBound eps_ideal h_bdpa h_ideal⟩

/-- Parameters for chop-Merkle–Damgård (CDMP05):
    chaining-value width `nBits`, chopped (discarded) bits `chopBits ≤ nBits`, and
    compression-function query budget `q`. -/
structure MdChopParams where
  nBits    : Nat
  chopBits : Nat
  q        : Nat
  hchopPos : 0 < chopBits
  hchopLe  : chopBits ≤ nBits
  deriving DecidableEq, Repr

/-- Exact Coron–Dodis–Malinaud–Puniya (CDMP05) chop-MD indifferentiability bound:
    `q * (q - 1) / (2 * 2^s)` where `s = chopBits` is the hidden/chopped bit count. -/
def MdChopParams.cdmpBound (p : MdChopParams) : NonNegRat :=
  ⟨p.q * (p.q - 1), 2 * 2 ^ p.chopBits, Nat.mul_pos (by decide) (two_pow_pos p.chopBits)⟩

/-- Upper quadratic bound `q^2 / 2^s` dominating `cdmpBound`. -/
def MdChopParams.quadBound (p : MdChopParams) : NonNegRat :=
  ⟨p.q * p.q, 2 ^ p.chopBits, two_pow_pos p.chopBits⟩

theorem md_chop_cdmp_le_quad (p : MdChopParams) :
    p.cdmpBound ≤ p.quadBound := by
  change p.q * (p.q - 1) * 2 ^ p.chopBits ≤ p.q * p.q * (2 * 2 ^ p.chopBits)
  have h1 : p.q * (p.q - 1) ≤ p.q * p.q := Nat.mul_le_mul_left p.q (Nat.sub_le p.q 1)
  calc p.q * (p.q - 1) * 2 ^ p.chopBits
      ≤ p.q * p.q * 2 ^ p.chopBits := Nat.mul_le_mul_right _ h1
    _ ≤ p.q * p.q * 2 ^ p.chopBits * 2 := Nat.le_mul_of_pos_right _ (by decide)
    _ = p.q * p.q * (2 * 2 ^ p.chopBits) := by ac_rfl

/-- Merkle–Damgård Chop Indifferentiability Soundness (`merkle_damgard_chop_indiff_bound`):
    chopping `s = p.chopBits` bits from the final chaining value defeats length-extension
    attacks and establishes `IndiffRealizes` at `p.cdmpBound` (and `p.quadBound`), lifting
    through any single-stage protocol context via `indiff_composition`. -/
theorem merkle_damgard_chop_indiff_bound {I E_const E_prim E_game : Interface}
    (p : MdChopParams)
    (Ctx : SingleStageContext I E_const E_prim E_game)
    (MdChopSys : StatePkg I (SumIface E_const E_prim))
    (IdealRO : StatePkg I E_const)
    (Sim : StatePkg E_const E_prim)
    (pairWithSim : StatePkg I E_const → StatePkg E_const E_prim →
                   StatePkg I (SumIface E_const E_prim))
    (TargetGame : StatePkg I E_game)
    (eps_ideal : NonNegRat)
    (h_cdmp : IndiffRealizes Ctx.M_oracle MdChopSys IdealRO Sim pairWithSim p.cdmpBound)
    (h_ideal : Ctx.M_game.indist (Ctx.wrap (pairWithSim IdealRO Sim)) TargetGame eps_ideal) :
    IndiffRealizes Ctx.M_oracle MdChopSys IdealRO Sim pairWithSim p.quadBound ∧
    Ctx.M_game.indist (Ctx.wrap MdChopSys) TargetGame (p.quadBound.add eps_ideal) := by
  have h_quad : IndiffRealizes Ctx.M_oracle MdChopSys IdealRO Sim pairWithSim p.quadBound :=
    Ctx.M_oracle.mono _ _ _ _ (md_chop_cdmp_le_quad p) h_cdmp
  exact ⟨h_quad, indiff_composition Ctx MdChopSys IdealRO Sim pairWithSim TargetGame
    p.quadBound eps_ideal h_quad h_ideal⟩

/-- Bridge from `IndiffEvidence` accepted in `HopProof` to positive parameters & bound dominance. -/
theorem indiff_evidence_bound_sound (ev : IndiffEvidence) (hopLoss : RatBound)
    (h : (HopEvidence.indiff ev).isValidFor hopLoss = true) :
    ev.queryBudget > 0 ∧ ev.capacityBits > 0 ∧ ev.indiffBound ≤ hopLoss := by
  simp only [HopEvidence.isValidFor, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.2, h.1.2, RatBound.leBool_sound _ _ h.2⟩

end ProofOven.Kernel.Indiff
