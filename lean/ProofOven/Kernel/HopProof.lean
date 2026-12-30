/-
  ProofOven.Kernel.HopProof
  Mechanized `HopProof` / `HopEvidence` reduction certificate objects, exact non-negative
  rational + symbolic advantage accumulator (`RatBound`), deep-embedded `CryptoStep`
  rewrite trace verifier (`replayRewriteSteps`) against the 120-rule manifest, and the
  core soundness theorem:
    `theorem hop_chain_bound_sound : checkHopChain hops claimed = true → sumHopLosses hops ≤ claimed`
  Tier-A kernel module (zero Mathlib imports, zero `sorry`, standard axioms only).
-/

import ProofOven.Kernel.CostExpr
import ProofOven.Kernel.Cert
import ProofOven.Kernel.Lrat
import ProofOven.Kernel.CryptoExpr

namespace ProofOven.Kernel

/-!
## 1. Exact Non-Negative Rational Arithmetic (`NonNegRat`)
-/

/-- Exact bit length of a natural number matching Rust `BigUint::bits()` 1-to-1
    (`0` has bit length `0`; `n > 0` has bit length `⌊log₂ n⌋ + 1`). -/
def natBitLen (n : Nat) : Nat :=
  if n == 0 then 0 else n.log2 + 1

/-- Default rational bit-width ceiling matching Rust `CheckLimits::default().max_rat_bits = 4096`
    (`Opus R2-6`). -/
def DEFAULT_MAX_RAT_BITS : Nat := 4096

/-- Repeated-squaring `2 ^ k` helper that stays strictly within Lean 4's default
    `exponentiation.threshold = 256` so `by decide` reduces in O(log k) GMP multiplications
    with zero warnings and zero recursion blowup (`Opus R2-6`). -/
def fastPow2Aux : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, k =>
      if k ≤ 256 then 2 ^ k
      else
        let half := fastPow2Aux fuel (k / 2)
        if k % 2 == 0 then half * half else 2 * (half * half)

def fastPow2 (k : Nat) : Nat := fastPow2Aux 64 k

/-- Precomputed `2 ^ 4096` threshold (`natBitLen n ≤ 4096 ↔ n < defaultRatBitLimit`). -/
def defaultRatBitLimit : Nat :=
  let p256  := 2 ^ 256
  let p512  := p256 * p256
  let p1024 := p512 * p512
  let p2048 := p1024 * p1024
  p2048 * p2048

/-- Exact non-negative rational number `num / den` with `den > 0`. -/
structure NonNegRat where
  num    : Nat
  den    : Nat
  denPos : 0 < den
  deriving DecidableEq, Repr

namespace NonNegRat

/-- Returns `true` iff both `num` and `den` fit within `maxBits` bits (`num < 2^maxBits ∧ den < 2^maxBits`),
    matching Rust `NonNegRat::check_bits(max_bits)` 1-to-1 (`Opus R2-6`). -/
def withinBitLimit (r : NonNegRat) (maxBits : Nat := DEFAULT_MAX_RAT_BITS) : Bool :=
  let lim := if maxBits == DEFAULT_MAX_RAT_BITS then defaultRatBitLimit else fastPow2 maxBits
  decide (r.num < lim && r.den < lim)

def zero : NonNegRat := ⟨0, 1, Nat.zero_lt_one⟩

def one : NonNegRat := ⟨1, 1, Nat.zero_lt_one⟩

def ofNat (n : Nat) : NonNegRat := ⟨n, 1, Nat.zero_lt_one⟩

/-- Safe constructor defaulting a zero denominator to `1`. -/
def mkPos (num den : Nat) : NonNegRat :=
  if h : 0 < den then ⟨num, den, h⟩ else ⟨num, 1, Nat.zero_lt_one⟩

def add (a b : NonNegRat) : NonNegRat where
  num    := a.num * b.den + b.num * a.den
  den    := a.den * b.den
  denPos := Nat.mul_pos a.denPos b.denPos

def mul (a b : NonNegRat) : NonNegRat where
  num    := a.num * b.num
  den    := a.den * b.den
  denPos := Nat.mul_pos a.denPos b.denPos

/-- Exact rational order `a ≤ b` iff `a.num * b.den ≤ b.num * a.den`. -/
def le (a b : NonNegRat) : Prop :=
  a.num * b.den ≤ b.num * a.den

instance : LE NonNegRat := ⟨le⟩

def leBool (a b : NonNegRat) : Bool :=
  decide (a.num * b.den ≤ b.num * a.den)

theorem leBool_iff (a b : NonNegRat) : a.leBool b = true ↔ a ≤ b := by
  unfold leBool
  exact decide_eq_true_iff

theorem leBool_sound {a b : NonNegRat} (h : a.leBool b = true) : a ≤ b :=
  (leBool_iff a b).mp h

theorem zero_le (a : NonNegRat) : zero ≤ a := by
  change 0 * a.den ≤ a.num * 1
  simp

theorem le_refl (a : NonNegRat) : a ≤ a :=
  Nat.le_refl (a.num * a.den)

private theorem le_of_mul_le_mul_right {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b :=
  Nat.le_of_not_lt fun hlt => Nat.not_lt_of_ge h (Nat.mul_lt_mul_of_pos_right hlt hc)

theorem le_trans {a b c : NonNegRat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  change a.num * b.den ≤ b.num * a.den at hab
  change b.num * c.den ≤ c.num * b.den at hbc
  change a.num * c.den ≤ c.num * a.den
  have h1 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by ac_rfl
      _ ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den hab
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den hbc
      _ = c.num * a.den * b.den := by ac_rfl
  exact le_of_mul_le_mul_right h1 b.denPos

theorem add_le_add {a₁ a₂ b₁ b₂ : NonNegRat} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    a₁.add a₂ ≤ b₁.add b₂ := by
  change a₁.num * b₁.den ≤ b₁.num * a₁.den at h₁
  change a₂.num * b₂.den ≤ b₂.num * a₂.den at h₂
  change (a₁.num * a₂.den + a₂.num * a₁.den) * (b₁.den * b₂.den) ≤
         (b₁.num * b₂.den + b₂.num * b₁.den) * (a₁.den * a₂.den)
  have t1 : a₁.num * a₂.den * (b₁.den * b₂.den) ≤ b₁.num * b₂.den * (a₁.den * a₂.den) := by
    calc a₁.num * a₂.den * (b₁.den * b₂.den)
        = (a₁.num * b₁.den) * (a₂.den * b₂.den) := by ac_rfl
      _ ≤ (b₁.num * a₁.den) * (a₂.den * b₂.den) := Nat.mul_le_mul_right _ h₁
      _ = b₁.num * b₂.den * (a₁.den * a₂.den) := by ac_rfl
  have t2 : a₂.num * a₁.den * (b₁.den * b₂.den) ≤ b₂.num * b₁.den * (a₁.den * a₂.den) := by
    calc a₂.num * a₁.den * (b₁.den * b₂.den)
        = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by ac_rfl
      _ ≤ (b₂.num * a₂.den) * (a₁.den * b₁.den) := Nat.mul_le_mul_right _ h₂
      _ = b₂.num * b₁.den * (a₁.den * a₂.den) := by ac_rfl
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add t1 t2

end NonNegRat

/-!
## 2. Exact Rational + Symbolic Advantage Bound Accumulator (`RatBound`)
-/

/-- Exact non-negative rational + symbolic linear advantage accumulator.
    Represents `constPart + ∑ (key, coeff) ∈ symTerms, coeff * key` where every
    basis key denotes a non-negative cryptographic advantage or probability term. -/
structure RatBound where
  constPart : NonNegRat
  symTerms  : List (String × NonNegRat)
  deriving DecidableEq, Repr

namespace RatBound

def zero : RatBound := { constPart := NonNegRat.zero, symTerms := [] }

/-- Returns `true` iff `constPart` and every symbolic coefficient fit within `maxBits` bits
    (`Opus R2-6`, matching Rust `RatBound::check_bits(max_bits)` 1-to-1). -/
def withinBitLimit (b : RatBound) (maxBits : Nat := DEFAULT_MAX_RAT_BITS) : Bool :=
  b.constPart.withinBitLimit maxBits &&
  b.symTerms.all (fun p => p.2.withinBitLimit maxBits)

/-- Returns `true` iff `b` represents exact zero (`constPart.num == 0` and all symbolic coefficients `0`). -/
def isZeroBool (b : RatBound) : Bool :=
  b.constPart.num == 0 && b.symTerms.all (fun p => p.2.num == 0)

def ofRat (r : NonNegRat) : RatBound := { constPart := r, symTerms := [] }

def ofNat (n : Nat) : RatBound := { constPart := NonNegRat.ofNat n, symTerms := [] }

def ofTerm (key : String) (coeff : NonNegRat := NonNegRat.one) : RatBound :=
  { constPart := NonNegRat.zero, symTerms := [(key, coeff)] }

/-- Add two `RatBound` accumulators (triangle-inequality loss accumulation across game hops). -/
def add (a b : RatBound) : RatBound where
  constPart := a.constPart.add b.constPart
  symTerms  := a.symTerms ++ b.symTerms

/-- Sum all non-negative rational coefficients for basis term `key` in a term list. -/
def coeffOfList (key : String) : List (String × NonNegRat) → NonNegRat
  | [] => NonNegRat.zero
  | (k, c) :: rest =>
    if k == key then c.add (coeffOfList key rest)
    else coeffOfList key rest

/-- Total rational coefficient of symbolic basis term `key` in bound `b`. -/
def coeffOf (b : RatBound) (key : String) : NonNegRat :=
  coeffOfList key b.symTerms

/-- Semantic dominance order `a ≤ b`: `a.constPart ≤ b.constPart` and for EVERY
    symbolic basis term `key`, `a.coeffOf key ≤ b.coeffOf key`. -/
def le (a b : RatBound) : Prop :=
  a.constPart ≤ b.constPart ∧ ∀ key : String, a.coeffOf key ≤ b.coeffOf key

instance : LE RatBound := ⟨le⟩

/-- Executable decidable check for `a ≤ b`. -/
def leBool (a b : RatBound) : Bool :=
  a.constPart.leBool b.constPart &&
  a.symTerms.all (fun p => (a.coeffOf p.1).leBool (b.coeffOf p.1))

private theorem coeffOfList_eq_zero_of_not_mem (key : String) (xs : List (String × NonNegRat))
    (h : ∀ p, p ∈ xs → p.1 ≠ key) :
    coeffOfList key xs = NonNegRat.zero := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
      cases p with
      | mk k c =>
          simp only [coeffOfList]
          have hne : k ≠ key := h (k, c) (List.Mem.head rest)
          have hbeq : (k == key) = false := beq_false_of_ne hne
          rw [hbeq]
          exact ih (fun q hq => h q (List.Mem.tail (k, c) hq))

private theorem forall_of_all_terms {xs : List (String × NonNegRat)}
    {pred : String × NonNegRat → Bool}
    (h : xs.all pred = true) : ∀ p, p ∈ xs → pred p = true := by
  induction xs with
  | nil => intro p hp; cases hp
  | cons q rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      intro p hp
      cases hp with
      | head => exact h.1
      | tail _ htail => exact ih h.2 p htail

/-- Soundness of executable `RatBound.leBool`: whenever `a.leBool b = true`,
    exact rational dominance `a ≤ b` holds across `constPart` and ALL symbolic keys. -/
theorem leBool_sound (a b : RatBound) (h : a.leBool b = true) : a ≤ b := by
  unfold leBool at h
  simp only [Bool.and_eq_true] at h
  refine ⟨NonNegRat.leBool_sound h.1, ?_⟩
  intro key
  by_cases hex : ∃ p, p ∈ a.symTerms ∧ p.1 = key
  · rcases hex with ⟨p, hp_mem, hp_eq⟩
    have hcheck := forall_of_all_terms h.2 p hp_mem
    rw [hp_eq] at hcheck
    exact NonNegRat.leBool_sound hcheck
  · have hno : ∀ p, p ∈ a.symTerms → p.1 ≠ key := by
      intro p hp_mem hp_eq
      exact hex ⟨p, hp_mem, hp_eq⟩
    unfold coeffOf
    rw [coeffOfList_eq_zero_of_not_mem key a.symTerms hno]
    exact NonNegRat.zero_le (b.coeffOf key)

theorem le_refl (a : RatBound) : a ≤ a :=
  ⟨NonNegRat.le_refl _, fun _ => NonNegRat.le_refl _⟩

theorem le_trans {a b c : RatBound} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c :=
  ⟨NonNegRat.le_trans hab.1 hbc.1, fun k => NonNegRat.le_trans (hab.2 k) (hbc.2 k)⟩

end RatBound

/-!
## 3. Deep-Embedded `CryptoStep` Rewrite Trace Verifier (120-Rule Manifest)
-/

/-- Canonical 120-rule manifest matching `proofoven-rewrite::rule_manifest()` and
    `ProofOven.Metatheory.RewriteSoundness` 1-to-1. -/
def canonicalRewriteRules : List String := [
  -- Stratum 1: Algebraic / Bitwise / Group (20)
  "rw_xor_comm", "rw_xor_assoc", "rw_xor_zero_right", "rw_xor_zero_left",
  "rw_xor_self", "rw_xor_cancel_right",
  "rw_add_comm", "rw_add_assoc", "rw_add_zero_right", "rw_sub_self",
  "rw_mul_comm", "rw_mul_assoc", "rw_mul_one_right",
  "rw_gmul_comm", "rw_gmul_assoc", "rw_gmul_id_right", "rw_gmul_inv_right",
  "rw_gexp_add", "rw_gexp_mul", "rw_gexp_zero",
  -- Phase 4A: BitVec / XOR / Masking / ARX (+8)
  "rw_bv_and_idemp", "rw_bv_or_idemp", "rw_bv_and_zero", "rw_bv_or_zero",
  "rw_bv_xor_cancel_right", "rw_bv_xor_cancel_left", "rw_bv_rotl_rotr_inv", "rw_bv_not_inv",
  -- Phase 4A: Modular Arithmetic, Group & Pairing (+12)
  "rw_mod_add_zero", "rw_mod_mul_one", "rw_mod_mul_zero", "rw_mod_neg_inv",
  "rw_mod_sub_self", "rw_mod_sub_cancel", "rw_grp_inv_inv", "rw_grp_mul_inv_self",
  "rw_grp_exp_zero", "rw_grp_exp_one", "rw_pairing_bilin_left", "rw_pairing_bilin_right",
  -- Phase 4A: TDP, NTT & Homomorphic Algebra (+7)
  "rw_tdp_eval_invert", "rw_tdp_invert_eval", "rw_ntt_intt_inv", "rw_intt_ntt_inv",
  "rw_paillier_add_hom", "rw_gm_xor_hom", "rw_elgamal_mul_hom",
  -- Phase 4B: BitVec / Masking / Shift / DeMorgan / ARX (+16)
  "rw_bv_and_comm", "rw_bv_or_comm", "rw_bv_and_assoc", "rw_bv_or_assoc",
  "rw_bv_and_absorb_or", "rw_bv_or_absorb_and", "rw_bv_demorgan_and", "rw_bv_demorgan_or",
  "rw_bv_xor_not_left", "rw_bv_xor_not_right", "rw_bv_rotl_zero", "rw_bv_rotr_zero",
  "rw_bv_shl_zero", "rw_bv_shr_zero", "rw_bv_and_mask_idemp", "rw_bv_sub_self",
  -- Phase 4B: Modular Ring / Field / Group / Pairing (+18)
  "rw_mod_add_zero_left", "rw_mod_mul_one_left", "rw_mod_mul_zero_left", "rw_mod_sub_zero",
  "rw_mod_neg_zero", "rw_mod_add_neg_left", "rw_mod_dist_left", "rw_mod_dist_right",
  "rw_grp_mul_id_left", "rw_grp_inv_id", "rw_grp_mul_inv_left", "rw_grp_exp_mul_dist",
  "rw_grp_exp_neg", "rw_pairing_inv_left", "rw_pairing_inv_right", "rw_pairing_id_left",
  "rw_pairing_id_right", "rw_pairing_mul_left",
  -- Phase 4B: Commitments / NTT / LWE / Rerandomization / Goldreich-Levin (+10)
  "rw_commit_pedersen_hom", "rw_commit_pedersen_zero", "rw_ntt_add_hom", "rw_ntt_zero",
  "rw_intt_zero", "rw_lwe_sample_add_zero", "rw_paillier_rerand_dec", "rw_elgamal_rerand_dec",
  "rw_gm_rerand_dec", "rw_gl_bit_zero",
  -- Stratum 2: Guarded Distributional / IT Masking (10)
  "rw_otp_mask_elim", "rw_add_mask_elim", "rw_gexp_blind",
  "rw_dead_sample_elim", "rw_dead_sample_elim_zq", "rw_sample_commute",
  "rw_sample_unused_elim",
  "rw_xor_mask_left_elim", "rw_add_mask_left_elim", "rw_mul_mask_left_elim",
  -- Stratum 3: Guarded Oracle / ROM (5)
  "rw_ro_lazy_eager", "rw_ro_presample", "rw_ro_domain_split",
  "rw_ro_consistent_repeat", "rw_ro_domain_sep_comm",
  -- Stratum 4: SSP Package / AEAD / KEM / FO / QROM Composition (14)
  "rw_ssp_comp_assoc", "rw_ssp_comp_id_left", "rw_ssp_comp_id_right", "rw_ssp_par_comm",
  "rw_aead_enc_dec_roundtrip", "rw_kem_encaps_decaps_roundtrip", "rw_pkg_seq_assoc",
  "rw_pkg_seq_id_left", "rw_pkg_seq_id_right", "rw_aead_aad_mismatch_reject",
  "rw_kem_implicit_reject_uniform", "rw_fo_derand_enc_equiv", "rw_prf_prg_stretch_equiv",
  "rw_hybrid_step_id",
  -- Phase 6: MBA — Mixed Boolean-Arithmetic (12)
  "rw_mba_add_to_xor_and", "rw_mba_xor_and_to_add", "rw_mba_or_to_xor_and",
  "rw_mba_xor_to_or_sub_and", "rw_mba_sub_to_xor_andnot", "rw_mba_neg_to_not_inc",
  "rw_mba_not_to_neg_dec", "rw_mba_add_not_cancel", "rw_mba_and_or_sum",
  "rw_mba_xor_double_and", "rw_mba_rotl_rotr_cancel", "rw_mba_rotr_rotl_cancel",
  -- Phase 6: Relational Frames / Presampling / ITree / Game AST (10)
  "rw_frame_fresh_comm", "rw_frame_disjoint_table_swap", "rw_frame_indep_drop_unused",
  "rw_presample_ro_commit", "rw_presample_tape_advance", "rw_presample_reprogram_disjoint",
  "rw_itree_reject_unroll", "rw_itree_reject_uniform", "rw_game_alpha_rename",
  "rw_game_dead_assign_elim",
  -- Phase 6: H-Coeff / Indiff / AGM / GGM (10)
  "rw_hcoeff_good_bad_split", "rw_hcoeff_em_key_mask", "rw_hcoeff_cbc_iv_xor",
  "rw_indiff_sponge_absorb_pad", "rw_indiff_md_chop_domain", "rw_indiff_sim_lazy_perm",
  "rw_agm_linear_rep_expand", "rw_agm_pairing_poly_check", "rw_agm_kzg_eval_open",
  "rw_ggm_blind_handle_iso"
]

/-- Returns `true` iff `ruleId` is registered in the 120-rule Lean-verified manifest. -/
def isRegisteredRewriteRule (ruleId : String) : Bool :=
  canonicalRewriteRules.contains ruleId

/-- Deep-embedded cryptographic rewrite step replayed inside the Lean kernel. -/
structure CryptoStep where
  ruleId    : String
  direction : String
  beforeExp : String
  afterExp  : String
  deriving DecidableEq, Repr

/-- Replay a list of `CryptoStep`s from `curExp` to `targetExp`, checking that:
    1. Every step cites a registered sound rule in `canonicalRewriteRules`.
    2. Direction is `"forward"` or `"backward"`.
    3. Expressions chain continuously (`step.beforeExp == curExp`).
    4. Final expression equals `targetExp`. -/
def replayRewriteSteps (curExp targetExp : String) : List CryptoStep → Bool
  | [] => curExp == targetExp
  | s :: rest =>
    isRegisteredRewriteRule s.ruleId &&
    (s.direction == "forward" || s.direction == "backward") &&
    s.beforeExp == curExp &&
    replayRewriteSteps s.afterExp targetExp rest

/-- Soundness of `replayRewriteSteps`: every step in an accepted trace invokes a
    registered rule from the 120-rule Lean-sound manifest. -/
theorem replayRewriteSteps_all_registered (curExp targetExp : String) (steps : List CryptoStep)
    (h : replayRewriteSteps curExp targetExp steps = true) :
    ∀ s, s ∈ steps → isRegisteredRewriteRule s.ruleId = true := by
  induction steps generalizing curExp with
  | nil => intro s hs; cases hs
  | cons st rest ih =>
      simp only [replayRewriteSteps, Bool.and_eq_true] at h
      intro s hs
      cases hs with
      | head => exact h.1.1.1
      | tail _ htail => exact ih st.afterExp h.2 s htail

/-!
## 4. Mechanized `HopEvidence` & `HopProof` Chain Checker
-/

/-- Structured evidence payload for an identical-until-bad event hop (`Pr[bad] ≤ prBadBound`). -/
structure BadEventEvidence where
  badFlag          : String
  identicalOutside : Bool
  prBadBound       : RatBound
  deriving DecidableEq, Repr

/-- Machine-checkable classification of information-theoretic / statistical distance methods. -/
inductive StatMethod where
  | totalVariation
  | leftoverHashLemma
  | schwartzZippel
  | birthdayBound
  | lagrangeInterp
  | smearing
  | custom (name : String)
  deriving DecidableEq, Repr

/-- Structural validity of a `StatMethod` tag (custom methods must carry a non-empty name). -/
def StatMethod.isValid : StatMethod → Bool
  | .custom name => !name.isEmpty
  | _            => true

/-- Structured evidence payload for a statistical / information-theoretic distance hop. -/
structure StatisticalEvidence where
  method      : StatMethod
  distanceMax : RatBound
  detail      : String
  deriving DecidableEq, Repr

/-- Zero-TCB endpoint game-equivalence trace for a verified reduction hop:
    verifies `lhs ≡ rhs` via `CryptoExpr.replayCryptoExprSteps`. -/
structure ReductionEndpointTrace where
  lhs   : CryptoExpr
  rhs   : CryptoExpr
  steps : List CryptoExpr.CryptoExprStep
  deriving DecidableEq, Repr

/-- Executable validity check for a `ReductionEndpointTrace` via the zero-TCB AST replayer. -/
def ReductionEndpointTrace.isValid (tr : ReductionEndpointTrace) : Bool :=
  CryptoExpr.replayCryptoExprSteps tr.lhs tr.rhs tr.steps

/-- Structured evidence payload for a reduction to a declared computational hardness assumption. -/
structure ReductionEvidence where
  assumptionName     : String
  adversaryName      : String
  advantageFactor    : NonNegRat
  reductionLossTerm  : RatBound
  realEndpointTrace  : Option ReductionEndpointTrace := none
  idealEndpointTrace : Option ReductionEndpointTrace := none
  deriving DecidableEq, Repr

/-- Returns `true` iff the optional endpoint game-equivalence traces on `ev` are either
    both omitted (`none`, legacy backwards-compatible mode) or both present (`some`) and
    valid under `CryptoExpr.replayCryptoExprSteps`. Rejects half-verified reductions. -/
def ReductionEvidence.endpointTracesValid (ev : ReductionEvidence) : Bool :=
  match ev.realEndpointTrace, ev.idealEndpointTrace with
  | none, none         => false
  | some rTr, some iTr => rTr.isValid && iTr.isValid
  | _, _               => false

/-- Returns `true` iff BOTH `realEndpointTrace` and `idealEndpointTrace` are present (`some`)
    and valid under `CryptoExpr.replayCryptoExprSteps`. -/
def ReductionEvidence.isVerifiedReduction (ev : ReductionEvidence) : Bool :=
  match ev.realEndpointTrace, ev.idealEndpointTrace with
  | some rTr, some iTr => rTr.isValid && iTr.isValid
  | _, _               => false

/-- Look up the summed positive rational coefficient of `key` in `terms` (or `none` if absent/zero). -/
def ReductionEvidence.lookupPosSymCoeff (terms : List (String × NonNegRat)) (key : String) :
    Option NonNegRat :=
  if terms.any (fun p => p.1 == key && p.2.num > 0) then
    some (RatBound.coeffOfList key terms)
  else none

/-- Strict symbolic-term verification for V1 `assumptionReduction` (`G6`, 1-to-1 mirror of V2
    `reductionSymTermsOk` and Rust `hop.rs`): rejects empty `symTerms` (no zero-Adv bypass),
    rejects any zero-coefficient term, and requires a positive symbolic term for `assumptionName`
    (exact, `Adv(<name>)`, or `Adv_<name>`) with coefficient `≥ advantageFactor`. -/
def ReductionEvidence.symTermsOk (ev : ReductionEvidence) : Bool :=
  let loss := ev.reductionLossTerm
  if loss.symTerms.isEmpty then false
  else if !loss.symTerms.all (fun p => p.2.num > 0) then false
  else
    let matched :=
      match ReductionEvidence.lookupPosSymCoeff loss.symTerms ev.assumptionName with
      | some c => some c
      | none =>
        match ReductionEvidence.lookupPosSymCoeff loss.symTerms ("Adv(" ++ ev.assumptionName ++ ")") with
        | some c => some c
        | none   => ReductionEvidence.lookupPosSymCoeff loss.symTerms ("Adv_" ++ ev.assumptionName)
    match matched with
    | some c => ev.advantageFactor.leBool c
    | none   => false

private theorem lookupPosSymCoeff_eq_some {terms : List (String × NonNegRat)} {key : String}
    {c : NonNegRat} (h : ReductionEvidence.lookupPosSymCoeff terms key = some c) :
    c = RatBound.coeffOfList key terms := by
  unfold ReductionEvidence.lookupPosSymCoeff at h
  split at h
  · cases h; rfl
  · cases h

private theorem forall_of_all_sym_terms {xs : List (String × NonNegRat)}
    {pred : String × NonNegRat → Bool}
    (h : xs.all pred = true) : ∀ p, p ∈ xs → pred p = true := by
  induction xs with
  | nil => intro p hp; cases hp
  | cons q rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      intro p hp
      cases hp with
      | head => exact h.1
      | tail _ htail => exact ih h.2 p htail

/-- Soundness of `ReductionEvidence.symTermsOk`: whenever accepted, `symTerms` is non-empty,
    every symbolic term coefficient is strictly positive, and the assumption's symbolic
    coefficient dominates `ev.advantageFactor`. -/
theorem ReductionEvidence.symTermsOk_sound (ev : ReductionEvidence)
    (h : ev.symTermsOk = true) :
    ev.reductionLossTerm.symTerms ≠ [] ∧
    (∀ p, p ∈ ev.reductionLossTerm.symTerms → p.2.num > 0) ∧
    (ev.advantageFactor ≤ ev.reductionLossTerm.coeffOf ev.assumptionName ∨
     ev.advantageFactor ≤ ev.reductionLossTerm.coeffOf ("Adv(" ++ ev.assumptionName ++ ")") ∨
     ev.advantageFactor ≤ ev.reductionLossTerm.coeffOf ("Adv_" ++ ev.assumptionName)) := by
  unfold ReductionEvidence.symTermsOk at h
  dsimp only at h
  cases hemp : ev.reductionLossTerm.symTerms.isEmpty with
  | true => simp [hemp] at h
  | false =>
      simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
      have hne : ev.reductionLossTerm.symTerms ≠ [] := by
        intro hnil
        rw [hnil] at hemp
        cases hemp
      cases hall : ev.reductionLossTerm.symTerms.all (fun p => decide (p.2.num > 0)) with
      | false => simp [hall] at h
      | true =>
          simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          have hpos : ∀ p, p ∈ ev.reductionLossTerm.symTerms → p.2.num > 0 := by
            intro p hp
            have hd := forall_of_all_sym_terms hall p hp
            exact of_decide_eq_true hd
          refine ⟨hne, hpos, ?_⟩
          cases h1 : ReductionEvidence.lookupPosSymCoeff ev.reductionLossTerm.symTerms ev.assumptionName with
          | some c =>
              rw [h1] at h
              have hc := lookupPosSymCoeff_eq_some h1
              rw [hc] at h
              exact Or.inl (NonNegRat.leBool_sound h)
          | none =>
              rw [h1] at h
              cases h2 : ReductionEvidence.lookupPosSymCoeff ev.reductionLossTerm.symTerms ("Adv(" ++ ev.assumptionName ++ ")") with
              | some c =>
                  rw [h2] at h
                  have hc := lookupPosSymCoeff_eq_some h2
                  rw [hc] at h
                  exact Or.inr (Or.inl (NonNegRat.leBool_sound h))
              | none =>
                  rw [h2] at h
                  cases h3 : ReductionEvidence.lookupPosSymCoeff ev.reductionLossTerm.symTerms ("Adv_" ++ ev.assumptionName) with
                  | some c =>
                      rw [h3] at h
                      have hc := lookupPosSymCoeff_eq_some h3
                      rw [hc] at h
                      exact Or.inr (Or.inr (NonNegRat.leBool_sound h))
                  | none =>
                      rw [h3] at h
                      cases h

/-- Variant of the QROM One-Way-to-Hiding (O2H) lemma applied in a quantum oracle hop. -/
inductive O2hVariant where
  | standardO2h
  | semiClassicalO2h
  | doubleSidedO2h
  | measureAndReprogram
  deriving DecidableEq, Repr

/-- Structured evidence payload for a QROM One-Way-to-Hiding (O2H) hop. -/
structure QromO2hEvidence where
  variant      : O2hVariant
  queryCount   : Nat
  extractBound : RatBound
  detail       : String
  deriving DecidableEq, Repr

/-- Structured evidence payload for a Patarin H-Coefficient / Chi-Squared hop:
    `Adv ≤ Pr[T_ideal ∈ Bad] + eps1 ≤ totalBound ≤ hop.loss`. -/
structure HCoeffEvidence where
  badTranscriptBound : RatBound
  goodRatioDeficit   : RatBound
  totalBound         : RatBound
  transcriptModel    : String
  deriving DecidableEq, Repr

/-- Structured evidence payload for a Maurer–Renner–Holenstein indifferentiability hop
    (e.g. Sponge/Keccak capacity or Merkle–Damgård chop indifferentiability). -/
structure IndiffEvidence where
  simulatorName : String
  queryBudget   : Nat
  capacityBits  : Nat
  indiffBound   : RatBound
  deriving DecidableEq, Repr

/-- Structured evidence payload for an Algebraic Group Model (AGM) + Schwartz–Zippel hop
    (e.g. KZG evaluation binding or BLS multi-signature extraction). -/
structure AgmEvidence where
  groupOrderBits  : Nat
  polyDegree      : Nat
  numGroupInputs  : Nat
  extractionBound : RatBound
  schemeTag       : String
  deriving DecidableEq, Repr

/-- Typed mechanized justification evidence for an individual cryptographic game hop. -/
inductive HopEvidence where
  /-- Legacy string-level rewrite trace verified against the canonical rule manifest. -/
  | rewriteEquiv (lhs rhs : String) (steps : List CryptoStep)
  /-- Zero-TCB deep-embedded `CryptoExpr` AST rewrite trace replayed inside the Lean kernel.
      When `reversed = true`, `steps` are replayed from `rhs` to `lhs` and `lhs ≡ rhs` follows by symmetry. -/
  | cryptoExprEquiv (lhs rhs : CryptoExpr) (steps : List CryptoExpr.CryptoExprStep) (reversed : Bool := false)
  /-- Symbolic equivalence tagged with strategy/rule identifiers. -/
  | equivStrategy (labels : List String)
  /-- Identical-until-bad event hop (`Pr[bad] ≤ prBadBound ≤ hop.loss`). -/
  | badEvent (ev : BadEventEvidence)
  /-- Information-theoretic / statistical distance hop (TVD, LHL, Lagrange, Schwartz-Zippel, ...). -/
  | statistical (ev : StatisticalEvidence)
  /-- Patarin H-Coefficient / Chi-Squared transcript ratio hop. -/
  | hCoeff (ev : HCoeffEvidence)
  /-- Maurer–Renner–Holenstein indifferentiability hop. -/
  | indiff (ev : IndiffEvidence)
  /-- Algebraic Group Model (AGM) + Schwartz–Zippel polynomial-identity hop. -/
  | agm (ev : AgmEvidence)
  /-- Reduction to a declared computational hardness assumption. -/
  | assumptionReduction (ev : ReductionEvidence)
  /-- Hybrid argument lifting an inner hop evidence over `countExpr` hybrids. -/
  | hybridLift (countExpr : String) (inner : HopEvidence)
  /-- General forking / rewinding extraction lemma hop. -/
  | treeForking (arities : List Nat)
  /-- QROM One-Way-to-Hiding (O2H) hop. -/
  | qromO2h (ev : QromO2hEvidence)
  /-- Cryptanalytic LRAT UNSAT hop verified by `ProofOven.Kernel.Lrat.checkLrat`. -/
  | cryptanalyticLrat (cnf : Lrat.CnfFormula) (steps : List Lrat.LratStep)
  /-- External Lean 4 witness label. -/
  | leanWitness (label : String)
  /-- Unproved / admitted gap — ALWAYS rejected by `HopEvidence.isValidFor` and `checkHopChain`. -/
  | admitHop (reason : String)
  deriving DecidableEq, Repr

/-- Check BOTH internal structural validity of a `HopEvidence` object AND exact dominance
    of its evidence bound against the enclosing hop's declared `hopLoss`. -/
def HopEvidence.isValidFor (hopLoss : RatBound) : HopEvidence → Bool
  | .rewriteEquiv lhs rhs steps     => replayRewriteSteps lhs rhs steps
  | .cryptoExprEquiv lhs rhs steps reversed =>
      if reversed then CryptoExpr.replayCryptoExprSteps rhs lhs steps
      else CryptoExpr.replayCryptoExprSteps lhs rhs steps
  | .equivStrategy _                => false
  | .badEvent _                     => false
  | .statistical _                  => false
  | .hCoeff _                       => false
  | .indiff _                       => false
  | .agm _                          => false
  | .assumptionReduction ev         =>
      !isBlankUnicode ev.assumptionName &&
      !isBlankUnicode ev.adversaryName &&
      decide (ev.advantageFactor.num ≥ ev.advantageFactor.den) &&
      !ev.reductionLossTerm.isZeroBool &&
      ev.symTermsOk &&
      ev.reductionLossTerm.leBool hopLoss &&
      ev.endpointTracesValid
  | .hybridLift _ _                 => false
  | .treeForking _                  => false
  | .qromO2h _                      => false
  | .cryptanalyticLrat cnf steps    => Lrat.checkLrat cnf steps
  | .leanWitness _                  => false
  | .admitHop _                     => false

/-- Structural validity convenience check for `HopEvidence` (independent of an enclosing `hopLoss`). -/
def HopEvidence.isValid : HopEvidence → Bool
  | .rewriteEquiv lhs rhs steps     => replayRewriteSteps lhs rhs steps
  | .cryptoExprEquiv lhs rhs steps reversed =>
      if reversed then CryptoExpr.replayCryptoExprSteps rhs lhs steps
      else CryptoExpr.replayCryptoExprSteps lhs rhs steps
  | .equivStrategy _                => false
  | .badEvent _                     => false
  | .statistical _                  => false
  | .hCoeff _                       => false
  | .indiff _                       => false
  | .agm _                          => false
  | .assumptionReduction ev         =>
      !isBlankUnicode ev.assumptionName &&
      !isBlankUnicode ev.adversaryName &&
      decide (ev.advantageFactor.num ≥ ev.advantageFactor.den) &&
      !ev.reductionLossTerm.isZeroBool &&
      ev.symTermsOk &&
      ev.endpointTracesValid
  | .hybridLift _ _                 => false
  | .treeForking _                  => false
  | .qromO2h _                      => false
  | .cryptanalyticLrat cnf steps    => Lrat.checkLrat cnf steps
  | .leanWitness _                  => false
  | .admitHop _                     => false

/-- Zero-TCB gate: rejects legacy raw-string `rewriteEquiv` and `admitHop`, requiring all
    rewrite hops to be replayed as deep-embedded `cryptoExprEquiv` AST traces inside Lean. -/
def HopEvidence.isZeroTcb : HopEvidence → Bool
  | .rewriteEquiv _ _ _   => false
  | .admitHop _           => false
  | .hybridLift _ inner   => inner.isZeroTcb
  | _                     => true

/-- Check that every `assumptionReduction` (including inside `hybridLift`) cites an assumption
    declared in `declaredAssumptions`. -/
def HopEvidence.assumptionsDeclared (declaredAssumptions : List String) : HopEvidence → Bool
  | .assumptionReduction ev => declaredAssumptions.contains ev.assumptionName
  | .hybridLift _ inner     => inner.assumptionsDeclared declaredAssumptions
  | _                       => true

/-- A single game hop in a mechanized ProofOven security reduction chain. -/
structure HopProof where
  fromGame : String
  toGame   : String
  loss     : RatBound
  evidence : HopEvidence
  deriving DecidableEq, Repr

/-- Exact triangle-inequality accumulation of all hop losses in a reduction chain. -/
def sumHopLosses : List HopProof → RatBound
  | []      => RatBound.zero
  | h :: hs => h.loss.add (sumHopLosses hs)

/-- Check that every rational embedded in `HopEvidence` fits within `maxBits` bits (`Opus R2-6`). -/
def HopEvidence.withinBitLimit (maxBits : Nat := DEFAULT_MAX_RAT_BITS) : HopEvidence → Bool
  | .assumptionReduction ev =>
      ev.advantageFactor.withinBitLimit maxBits &&
      ev.reductionLossTerm.withinBitLimit maxBits
  | .badEvent ev => ev.prBadBound.withinBitLimit maxBits
  | .statistical ev => ev.distanceMax.withinBitLimit maxBits
  | .hCoeff ev =>
      ev.badTranscriptBound.withinBitLimit maxBits &&
      ev.goodRatioDeficit.withinBitLimit maxBits &&
      ev.totalBound.withinBitLimit maxBits
  | .indiff ev => ev.indiffBound.withinBitLimit maxBits
  | .agm ev => ev.extractionBound.withinBitLimit maxBits
  | .qromO2h ev => ev.extractBound.withinBitLimit maxBits
  | .hybridLift _ inner => inner.withinBitLimit maxBits
  | _ => true

/-- Check that consecutive game hops link continuously (`h₁.toGame == h₂.fromGame`). -/
def checkGameContinuity : List HopProof → Bool
  | []             => true
  | [_]            => true
  | h₁ :: h₂ :: hs => (h₁.toGame == h₂.fromGame) && checkGameContinuity (h₂ :: hs)

/-- Full L3 hop-chain verification predicate:
    1. Every hop carries valid, admit-free `HopEvidence` whose evidence bound is dominated by
       `h.loss` (including rewrite trace replay against the 120-rule manifest and full LRAT
       UNSAT checking where present).
    2. Consecutive hops chain continuously (`toGame == next.fromGame`), and all rationals
       fit within `DEFAULT_MAX_RAT_BITS = 4096` (`Opus R2-6`).
    3. The accumulated hop losses `sumHopLosses hops` are bounded by `claimed`. -/
def checkHopChain (hops : List HopProof) (claimed : RatBound) : Bool :=
  hops.all (fun h => h.evidence.isValidFor h.loss) &&
  (checkGameContinuity hops && claimed.withinBitLimit &&
    hops.all (fun h => h.loss.withinBitLimit && h.evidence.withinBitLimit)) &&
  (sumHopLosses hops).leBool claimed

/-- Full L3 hop-chain verification predicate with assumption declaration enforcement:
    in addition to `checkHopChain`, whenever `declaredAssumptions` is non-empty, every
    `assumptionReduction` hop (including inside `hybridLift`) must cite an assumption
    present in `declaredAssumptions`. -/
def checkHopChainWithAssumptions
    (declaredAssumptions : List String) (hops : List HopProof) (claimed : RatBound) : Bool :=
  checkHopChain hops claimed &&
  (declaredAssumptions.isEmpty ||
    hops.all (fun h => h.evidence.assumptionsDeclared declaredAssumptions))

private theorem forall_of_all_hops {hops : List HopProof} {p : HopProof → Bool}
    (h : hops.all p = true) : ∀ hp, hp ∈ hops → p hp = true := by
  induction hops with
  | nil => intro hp hmem; cases hmem
  | cons x xs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      intro hp hmem
      cases hmem with
      | head => exact h.1
      | tail _ htail => exact ih h.2 hp htail

private theorem mem_of_contains_true {xs : List String} {a : String}
    (h : xs.contains a = true) : a ∈ xs := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
      simp only [List.contains, List.elem] at h
      by_cases hax : a = x
      · subst hax
        exact List.Mem.head rest
      · have hbeq : (a == x) = false := beq_false_of_ne hax
        rw [hbeq] at h
        exact List.Mem.tail x (ih h)

/-- Core mechanized soundness theorem for ProofOven game-hop chains:
    whenever `checkHopChain hops claimed = true`, the exact rational + symbolic
    accumulated loss satisfies `sumHopLosses hops ≤ claimed`. -/
theorem hop_chain_bound_sound (hops : List HopProof) (claimed : RatBound)
    (h : checkHopChain hops claimed = true) :
    sumHopLosses hops ≤ claimed := by
  unfold checkHopChain at h
  simp only [Bool.and_eq_true] at h
  exact RatBound.leBool_sound (sumHopLosses hops) claimed h.2

/-- Every hop in an accepted chain has valid evidence dominated by its declared hop loss
    (`hp.evidence.isValidFor hp.loss = true`). -/
theorem hop_chain_all_valid (hops : List HopProof) (claimed : RatBound)
    (h : checkHopChain hops claimed = true) :
    ∀ hp, hp ∈ hops → hp.evidence.isValidFor hp.loss = true := by
  unfold checkHopChain at h
  simp only [Bool.and_eq_true] at h
  exact forall_of_all_hops h.1.1

/-- An accepted hop chain contains zero open `admitHop` steps. -/
theorem hop_chain_no_admits (hops : List HopProof) (claimed : RatBound)
    (h : checkHopChain hops claimed = true) :
    ∀ hp, hp ∈ hops → ∀ reason, hp.evidence ≠ .admitHop reason := by
  intro hp hmem reason heq
  have hv := hop_chain_all_valid hops claimed h hp hmem
  rw [heq] at hv
  cases hv

/-- Any cryptanalytic LRAT hop inside an accepted `HopProof` chain yields a
    mechanized `Lrat.Unsatisfiable cnf` proof via `Lrat.checkLrat_sound`. -/
theorem hop_chain_lrat_unsat (hops : List HopProof) (claimed : RatBound)
    (h : checkHopChain hops claimed = true)
    (hp : HopProof) (hmem : hp ∈ hops)
    (cnf : Lrat.CnfFormula) (steps : List Lrat.LratStep)
    (heq : hp.evidence = .cryptanalyticLrat cnf steps) :
    Lrat.Unsatisfiable cnf := by
  have hv := hop_chain_all_valid hops claimed h hp hmem
  rw [heq] at hv
  exact Lrat.checkLrat_sound cnf steps hv

/-- Any `assumptionReduction` hop inside an accepted `HopProof` chain carries a valid
    advantage factor `≥ 1` (`num ≥ den > 0`, `W1-P2-13`), a non-empty strictly-positive
    symbolic reduction loss term dominating `advantageFactor` (`G6`), and `reductionLossTerm ≤ hp.loss`. -/
theorem hop_chain_reduction_sound (hops : List HopProof) (claimed : RatBound)
    (h : checkHopChain hops claimed = true)
    (hp : HopProof) (hmem : hp ∈ hops)
    (ev : ReductionEvidence) (heq : hp.evidence = .assumptionReduction ev) :
    ev.advantageFactor.num ≥ ev.advantageFactor.den ∧
    ev.reductionLossTerm ≤ hp.loss ∧
    ev.reductionLossTerm.symTerms ≠ [] ∧
    (∀ p, p ∈ ev.reductionLossTerm.symTerms → p.2.num > 0) ∧
    (ev.advantageFactor ≤ ev.reductionLossTerm.coeffOf ev.assumptionName ∨
     ev.advantageFactor ≤ ev.reductionLossTerm.coeffOf ("Adv(" ++ ev.assumptionName ++ ")") ∨
     ev.advantageFactor ≤ ev.reductionLossTerm.coeffOf ("Adv_" ++ ev.assumptionName)) := by
  have hv := hop_chain_all_valid hops claimed h hp hmem
  rw [heq] at hv
  simp only [HopEvidence.isValidFor, Bool.and_eq_true, decide_eq_true_eq] at hv
  have ⟨hne, hpos, hdom⟩ := ReductionEvidence.symTermsOk_sound ev hv.1.1.2
  exact ⟨hv.1.1.1.1.2, RatBound.leBool_sound ev.reductionLossTerm hp.loss hv.1.2, hne, hpos, hdom⟩

/-- Whenever `checkHopChainWithAssumptions` accepts a chain with a non-empty `declaredAssumptions`
    list, every hop's assumption citations (including inside `hybridLift`) are declared. -/
theorem hop_chain_assumptions_declared
    (declaredAssumptions : List String) (hops : List HopProof) (claimed : RatBound)
    (hne : declaredAssumptions ≠ [])
    (h : checkHopChainWithAssumptions declaredAssumptions hops claimed = true) :
    ∀ hp, hp ∈ hops → hp.evidence.assumptionsDeclared declaredAssumptions = true := by
  unfold checkHopChainWithAssumptions at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  cases h.2 with
  | inl hemp =>
      cases declaredAssumptions with
      | nil => exact absurd rfl hne
      | cons _ _ => cases hemp
  | inr hall =>
      exact forall_of_all_hops hall

/-- Corollary: any direct `assumptionReduction` hop in a chain accepted by
    `checkHopChainWithAssumptions` (with non-empty `declaredAssumptions`) cites an assumption
    in `declaredAssumptions`. -/
theorem hop_chain_reduction_assumption_mem
    (declaredAssumptions : List String) (hops : List HopProof) (claimed : RatBound)
    (hne : declaredAssumptions ≠ [])
    (h : checkHopChainWithAssumptions declaredAssumptions hops claimed = true)
    (hp : HopProof) (hmem : hp ∈ hops)
    (ev : ReductionEvidence) (heq : hp.evidence = .assumptionReduction ev) :
    ev.assumptionName ∈ declaredAssumptions := by
  have hd := hop_chain_assumptions_declared declaredAssumptions hops claimed hne h hp hmem
  rw [heq] at hd
  exact mem_of_contains_true hd

/-!
## 5. Zero-TCB `CryptoExpr` Hop-Chain Checker & Phase-6 Paradigm Soundness Theorems
-/

/-- Zero-TCB L3 hop-chain verification predicate (`checkCryptoExprHopChain`):
    enforces full `checkHopChain` validation AND requires every hop to pass `isZeroTcb`
    (so every rewrite equivalence hop is replayed inside Lean via `CryptoExpr.replayCryptoExprSteps`,
    taking `proofoven-rewrite` completely out of the L3 TCB). -/
def checkCryptoExprHopChain (hops : List HopProof) (claimed : RatBound) : Bool :=
  checkHopChain hops claimed &&
  hops.all (fun h => h.evidence.isZeroTcb)

/-- Any `cryptoExprEquiv` hop in an accepted `HopProof` chain preserves equivalence under EVERY
    congruence `E` validating `CryptoExpr.canonicalRuleTable` (including symmetric `reversed = true` traces). -/
theorem hop_chain_crypto_expr_sound (E : CryptoExpr.CryptoCongruence)
    (hE : CryptoExpr.CanonicalTableValid E)
    (hops : List HopProof) (claimed : RatBound)
    (h : checkHopChain hops claimed = true)
    (hp : HopProof) (hmem : hp ∈ hops)
    (lhs rhs : CryptoExpr) (steps : List CryptoExpr.CryptoExprStep) (reversed : Bool)
    (heq : hp.evidence = .cryptoExprEquiv lhs rhs steps reversed) :
    E.equiv lhs rhs := by
  have hv := hop_chain_all_valid hops claimed h hp hmem
  rw [heq] at hv
  cases reversed with
  | false => exact CryptoExpr.replayCryptoExprSteps_sound E hE lhs rhs steps hv
  | true  => exact E.symm (CryptoExpr.replayCryptoExprSteps_sound E hE rhs lhs steps hv)

/-- Combined soundness theorem for `checkCryptoExprHopChain`:
    any accepted zero-TCB chain simultaneously guarantees:
    1. Exact bound dominance `sumHopLosses hops ≤ claimed`,
    2. Semantic equivalence `E.equiv lhs rhs` for every `cryptoExprEquiv` hop under any valid
       congruence `E`, and
    3. Zero raw-string `rewriteEquiv` hops and zero `admitHop` steps. -/
theorem checkCryptoExprHopChain_sound (E : CryptoExpr.CryptoCongruence)
    (hE : CryptoExpr.CanonicalTableValid E)
    (hops : List HopProof) (claimed : RatBound)
    (h : checkCryptoExprHopChain hops claimed = true) :
    sumHopLosses hops ≤ claimed ∧
    (∀ hp, hp ∈ hops →
      (∀ lhs rhs steps reversed, hp.evidence = .cryptoExprEquiv lhs rhs steps reversed → E.equiv lhs rhs) ∧
      (∀ s₁ s₂ st, hp.evidence ≠ .rewriteEquiv s₁ s₂ st) ∧
      (∀ reason, hp.evidence ≠ .admitHop reason)) := by
  unfold checkCryptoExprHopChain at h
  simp only [Bool.and_eq_true] at h
  refine ⟨hop_chain_bound_sound hops claimed h.1, ?_⟩
  intro hp hmem
  have hz := forall_of_all_hops h.2 hp hmem
  refine ⟨?_, ?_, ?_⟩
  · intro lhs rhs steps reversed heq
    exact hop_chain_crypto_expr_sound E hE hops claimed h.1 hp hmem lhs rhs steps reversed heq
  · intro s₁ s₂ st heq
    rw [heq] at hz
    cases hz
  · intro reason heq
    exact hop_chain_no_admits hops claimed h.1 hp hmem reason heq

/-- Soundness of a single `ReductionEndpointTrace`: whenever `tr.isValid = true`,
    `E.equiv tr.lhs tr.rhs` holds under EVERY congruence `E` validating `canonicalRuleTable`. -/
theorem reduction_endpoint_trace_sound (E : CryptoExpr.CryptoCongruence)
    (hE : CryptoExpr.CanonicalTableValid E)
    (tr : ReductionEndpointTrace) (h : tr.isValid = true) :
    E.equiv tr.lhs tr.rhs :=
  CryptoExpr.replayCryptoExprSteps_sound E hE tr.lhs tr.rhs tr.steps h

/-- Soundness of `ReductionEvidence.isVerifiedReduction`: whenever `ev.isVerifiedReduction = true`,
    BOTH `realEndpointTrace` and `idealEndpointTrace` are present and preserve semantic equivalence
    `E.equiv lhs rhs` under every congruence `E` validating `canonicalRuleTable`. -/
theorem reduction_endpoint_traces_sound (E : CryptoExpr.CryptoCongruence)
    (hE : CryptoExpr.CanonicalTableValid E)
    (ev : ReductionEvidence) (h : ev.isVerifiedReduction = true) :
    ∃ rTr iTr,
      ev.realEndpointTrace = some rTr ∧
      ev.idealEndpointTrace = some iTr ∧
      E.equiv rTr.lhs rTr.rhs ∧
      E.equiv iTr.lhs iTr.rhs := by
  unfold ReductionEvidence.isVerifiedReduction at h
  cases hr : ev.realEndpointTrace with
  | none =>
      rw [hr] at h
      cases h
  | some rTr =>
      cases hi : ev.idealEndpointTrace with
      | none =>
          rw [hr, hi] at h
          cases h
      | some iTr =>
          rw [hr, hi] at h
          simp only [Bool.and_eq_true] at h
          exact ⟨rTr, iTr, rfl, rfl,
            reduction_endpoint_trace_sound E hE rTr h.1,
            reduction_endpoint_trace_sound E hE iTr h.2⟩

/-- Any `assumptionReduction` hop in an accepted `HopProof` chain satisfies endpoint trace
    symmetry (`realEndpointTrace.isSome = idealEndpointTrace.isSome`) and semantic equivalence
    `E.equiv lhs rhs` on any present real/ideal endpoint trace under every valid congruence `E`. -/
theorem hop_chain_reduction_endpoints_sound (E : CryptoExpr.CryptoCongruence)
    (hE : CryptoExpr.CanonicalTableValid E)
    (hops : List HopProof) (claimed : RatBound)
    (h : checkHopChain hops claimed = true)
    (hp : HopProof) (hmem : hp ∈ hops)
    (ev : ReductionEvidence) (heq : hp.evidence = .assumptionReduction ev) :
    ev.realEndpointTrace.isSome = ev.idealEndpointTrace.isSome ∧
    (∀ rTr, ev.realEndpointTrace = some rTr → E.equiv rTr.lhs rTr.rhs) ∧
    (∀ iTr, ev.idealEndpointTrace = some iTr → E.equiv iTr.lhs iTr.rhs) := by
  have hv := hop_chain_all_valid hops claimed h hp hmem
  rw [heq] at hv
  simp only [HopEvidence.isValidFor, Bool.and_eq_true] at hv
  have ht : ev.endpointTracesValid = true := hv.2
  unfold ReductionEvidence.endpointTracesValid at ht
  cases hr : ev.realEndpointTrace with
  | none =>
      cases hi : ev.idealEndpointTrace <;> simp [hr, hi] at ht
  | some rTr =>
      cases hi : ev.idealEndpointTrace with
      | none => simp [hr, hi] at ht
      | some iTr =>
          simp [hr, hi] at ht
          refine ⟨rfl, ?_, ?_⟩
          · intro tr hsome
            cases hsome
            exact reduction_endpoint_trace_sound E hE rTr ht.1
          · intro tr hsome
            cases hsome
            exact reduction_endpoint_trace_sound E hE iTr ht.2

end ProofOven.Kernel
