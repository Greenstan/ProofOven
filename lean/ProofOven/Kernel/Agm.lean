/-
  ProofOven.Kernel.Agm
  Algebraic Group Model (`AlgRep`, linear-combination extraction `X = ∏ G_i^{a_i}`),
  pure-`Init` Ruffini division & Schwartz–Zippel polynomial-identity lift
  (`poly_root_count_le_deg`, `schwartz_zippel_bound`), and concrete KZG evaluation
  binding (`kzg_eval_binding_agm`) & BLS multi-signature (`bls_multisig_agm_sound`)
  soundness lemmas.
  Tier-A kernel module (zero Mathlib imports, zero `sorry`, standard axioms only).
-/

import ProofOven.Kernel.HopProof

namespace ProofOven.Kernel.Agm

open ProofOven.Kernel

/-!
## 1. Finite Prime Field / Integral Domain & Polynomials in Pure `Init`
-/

/-- Finite integral domain / field `F` of size `p > 0` (e.g. `Z_p` for prime group order `p`),
    represented cleanly in pure `Init` without Mathlib. -/
structure FinField (F : Type) where
  elems      : List F
  elemsNodup : elems.Nodup
  elemsAll   : ∀ x : F, x ∈ elems
  elemsPos   : 0 < elems.length
  [decEq     : DecidableEq F]
  zero       : F
  one        : F
  add        : F → F → F
  neg        : F → F
  mul        : F → F → F
  add_comm   : ∀ a b, add a b = add b a
  add_assoc  : ∀ a b c, add (add a b) c = add a (add b c)
  add_zero   : ∀ a, add a zero = a
  add_neg    : ∀ a, add a (neg a) = zero
  mul_comm   : ∀ a b, mul a b = mul b a
  mul_assoc  : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one    : ∀ a, mul a one = a
  mul_zero   : ∀ a, mul a zero = zero
  mul_add    : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  noZeroDiv  : ∀ a b, mul a b = zero → a = zero ∨ b = zero

attribute [instance] FinField.decEq

namespace FinField

def sub {F : Type} (K : FinField F) (a b : F) : F :=
  K.add a (K.neg b)

theorem zero_add {F : Type} (K : FinField F) (a : F) : K.add K.zero a = a := by
  rw [K.add_comm, K.add_zero]

theorem zero_mul {F : Type} (K : FinField F) (a : F) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, K.mul_zero]

theorem one_mul {F : Type} (K : FinField F) (a : F) : K.mul K.one a = a := by
  rw [K.mul_comm, K.mul_one]

theorem add_mul {F : Type} (K : FinField F) (a b c : F) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.mul_add, K.mul_comm c a, K.mul_comm c b]

theorem sub_self {F : Type} (K : FinField F) (a : F) : K.sub a a = K.zero :=
  K.add_neg a

theorem sub_eq_zero_iff {F : Type} (K : FinField F) (a b : F) :
    K.sub a b = K.zero ↔ a = b := by
  constructor
  · intro h
    unfold sub at h
    calc a = K.add a K.zero := (K.add_zero a).symm
      _ = K.add a (K.add (K.neg b) b) := by rw [K.add_comm (K.neg b) b, K.add_neg]
      _ = K.add (K.add a (K.neg b)) b := (K.add_assoc _ _ _).symm
      _ = K.add K.zero b := by rw [h]
      _ = b := K.zero_add b
  · intro h; subst h; exact K.sub_self a

theorem mul_neg {F : Type} (K : FinField F) (a b : F) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  have h : K.add (K.mul a b) (K.mul a (K.neg b)) = K.zero := by
    rw [← K.mul_add, K.add_neg, K.mul_zero]
  calc K.mul a (K.neg b)
      = K.add K.zero (K.mul a (K.neg b)) := (K.zero_add _).symm
    _ = K.add (K.add (K.neg (K.mul a b)) (K.mul a b)) (K.mul a (K.neg b)) := by
          rw [K.add_comm (K.neg _) _, K.add_neg]
    _ = K.add (K.neg (K.mul a b)) (K.add (K.mul a b) (K.mul a (K.neg b))) := K.add_assoc _ _ _
    _ = K.add (K.neg (K.mul a b)) K.zero := by rw [h]
    _ = K.neg (K.mul a b) := K.add_zero _

/-- Natural power `x^k` in `K`. -/
def pow {F : Type} (K : FinField F) (x : F) : Nat → F
  | 0     => K.one
  | k + 1 => K.mul (K.pow x k) x

end FinField

/-- Univariate polynomial represented as a little-endian coefficient list `[c₀, c₁, ..., c_d]`,
    evaluating to `c₀ + c₁ X + ... + c_d X^d`. -/
abbrev Poly (F : Type) := List F

/-- Horner evaluation of polynomial `P` at `x ∈ F`. -/
def evalPoly {F : Type} (K : FinField F) : Poly F → F → F
  | [], _      => K.zero
  | c :: cs, x => K.add c (K.mul x (evalPoly K cs x))

/-- Degree bound of a coefficient list (`0` for empty/constant, `cs.length` for `c :: cs`). -/
def polyDeg {F : Type} : Poly F → Nat
  | []      => 0
  | _ :: cs => cs.length

/-- Predicate asserting `P` has at least one non-zero coefficient. -/
def isNonZeroPoly {F : Type} (K : FinField F) : Poly F → Bool
  | []      => false
  | c :: cs =>
      match K.decEq c K.zero with
      | isTrue _  => isNonZeroPoly K cs
      | isFalse _ => true

/-- Synthetic / Ruffini quotient of `P` divided by `(X - r)`:
    returns `Q` such that `evalPoly K P x = evalPoly K P r + (x - r) * evalPoly K Q x`. -/
def ruffiniQuot {F : Type} (K : FinField F) (r : F) : Poly F → Poly F
  | []      => []
  | _ :: cs =>
      match cs with
      | [] => []
      | _  =>
          let qTail := ruffiniQuot K r cs
          let lead  := evalPoly K cs r
          lead :: qTail

/-- Exact Ruffini Remainder Theorem:
    for EVERY polynomial `P`, root candidate `r`, and evaluation point `x`:
      `P(x) = P(r) + (x - r) * (ruffiniQuot r P)(x)`. -/
theorem evalPoly_ruffini {F : Type} (K : FinField F) (r x : F) :
    ∀ P : Poly F,
      evalPoly K P x = K.add (evalPoly K P r) (K.mul (K.sub x r) (evalPoly K (ruffiniQuot K r P) x))
  | [] => by
      simp only [evalPoly, ruffiniQuot, K.mul_zero, K.add_zero]
  | [c] => by
      simp only [evalPoly, ruffiniQuot, K.mul_zero, K.add_zero]
  | c :: c₁ :: cs => by
      have ih := evalPoly_ruffini K r x (c₁ :: cs)
      simp only [ruffiniQuot, evalPoly]
      -- LHS = c + x * P_tail(x)
      -- RHS = (c + r * P_tail(r)) + (x - r) * (P_tail(r) + x * Q_tail(x))
      have hsub_mul : ∀ u, K.add (K.mul r u) (K.mul (K.sub x r) u) = K.mul x u := by
        intro u
        unfold FinField.sub
        rw [← K.add_mul, K.add_comm r, K.add_assoc, K.add_comm (K.neg r) r, K.add_neg, K.add_zero]
      calc K.add c (K.mul x (evalPoly K (c₁ :: cs) x))
          = K.add c (K.mul x (K.add (evalPoly K (c₁ :: cs) r)
              (K.mul (K.sub x r) (evalPoly K (ruffiniQuot K r (c₁ :: cs)) x)))) := by rw [ih]
        _ = K.add c (K.add (K.mul x (evalPoly K (c₁ :: cs) r))
              (K.mul x (K.mul (K.sub x r) (evalPoly K (ruffiniQuot K r (c₁ :: cs)) x)))) := by
              rw [K.mul_add]
        _ = K.add c (K.add (K.add (K.mul r (evalPoly K (c₁ :: cs) r))
                                  (K.mul (K.sub x r) (evalPoly K (c₁ :: cs) r)))
              (K.mul (K.sub x r) (K.mul x (evalPoly K (ruffiniQuot K r (c₁ :: cs)) x)))) := by
              rw [← hsub_mul (evalPoly K (c₁ :: cs) r)]
              congr 2
              rw [← K.mul_assoc, K.mul_comm x (K.sub x r), K.mul_assoc]
        _ = K.add (K.add c (K.mul r (evalPoly K (c₁ :: cs) r)))
              (K.add (K.mul (K.sub x r) (evalPoly K (c₁ :: cs) r))
                     (K.mul (K.sub x r) (K.mul x (evalPoly K (ruffiniQuot K r (c₁ :: cs)) x)))) := by
              rw [K.add_assoc (K.mul r (evalPoly K (c₁ :: cs) r)), ← K.add_assoc c]
        _ = K.add (K.add c (K.mul r (evalPoly K (c₁ :: cs) r)))
              (K.mul (K.sub x r)
                (K.add (evalPoly K (c₁ :: cs) r)
                       (K.mul x (evalPoly K (ruffiniQuot K r (c₁ :: cs)) x)))) := by
              rw [K.mul_add]

theorem ruffiniQuot_len {F : Type} (K : FinField F) (r : F) :
    ∀ P : Poly F, (ruffiniQuot K r P).length = P.length - 1
  | []           => rfl
  | [_]          => rfl
  | _ :: c₁ :: cs => by
      have ih := ruffiniQuot_len K r (c₁ :: cs)
      simp only [ruffiniQuot, List.length_cons] at ih ⊢
      omega

/-- If `P` is non-zero and `P(r) = 0`, then `ruffiniQuot K r P` is STILL non-zero! -/
theorem ruffiniQuot_nonZero {F : Type} (K : FinField F) (r : F) :
    ∀ P : Poly F, isNonZeroPoly K P = true → evalPoly K P r = K.zero →
      isNonZeroPoly K (ruffiniQuot K r P) = true
  | [], hnz, _ => by simp [isNonZeroPoly] at hnz
  | [c], hnz, hroot => by
      simp only [evalPoly, K.mul_zero, K.add_zero] at hroot
      simp only [isNonZeroPoly] at hnz
      cases hdec : K.decEq c K.zero with
      | isTrue _ => rw [hdec] at hnz; cases hnz
      | isFalse hne => exact absurd hroot hne
  | c :: c₁ :: cs, hnz, hroot => by
      simp only [ruffiniQuot, isNonZeroPoly]
      cases hlead : K.decEq (evalPoly K (c₁ :: cs) r) K.zero with
      | isFalse _ => rfl
      | isTrue hzero =>
          have htail_nz : isNonZeroPoly K (c₁ :: cs) = true := by
            have hc0 : c = K.zero := by
              have hev : K.add c (K.mul r (evalPoly K (c₁ :: cs) r)) = K.zero := hroot
              rw [hzero, K.mul_zero, K.add_zero] at hev
              exact hev
            simp only [isNonZeroPoly] at hnz
            cases hdec : K.decEq c K.zero with
            | isTrue _ => rw [hdec] at hnz; exact hnz
            | isFalse hne => exact absurd hc0 hne
          exact ruffiniQuot_nonZero K r (c₁ :: cs) htail_nz hzero

/-- Boolean check `evalPoly K P x = K.zero` using `K.decEq`. -/
def isRootBool {F : Type} (K : FinField F) (P : Poly F) (x : F) : Bool :=
  match K.decEq (evalPoly K P x) K.zero with
  | isTrue _  => true
  | isFalse _ => false

theorem isRootBool_eq_true_iff {F : Type} (K : FinField F) (P : Poly F) (x : F) :
    isRootBool K P x = true ↔ evalPoly K P x = K.zero := by
  unfold isRootBool
  cases K.decEq (evalPoly K P x) K.zero with
  | isTrue h  => simp [h]
  | isFalse h => simp [h]

theorem isRootBool_eq_false_of_ne {F : Type} (K : FinField F) (P : Poly F) (x : F)
    (h : evalPoly K P x ≠ K.zero) : isRootBool K P x = false := by
  unfold isRootBool
  cases K.decEq (evalPoly K P x) K.zero with
  | isTrue heq => exact absurd heq h
  | isFalse _  => rfl

/-- Number of roots of `P` among a list `xs` of field elements. -/
def rootCountIn {F : Type} (K : FinField F) (xs : List F) (P : Poly F) : Nat :=
  xs.countP (isRootBool K P)

/-- Total number of roots of `P` in the finite field `K`. -/
def rootCount {F : Type} (K : FinField F) (P : Poly F) : Nat :=
  rootCountIn K K.elems P

private def eraseK {F : Type} (K : FinField F) (r : F) : List F → List F
  | []      => []
  | x :: xs =>
      match K.decEq x r with
      | isTrue _  => xs
      | isFalse _ => x :: eraseK K r xs

private theorem mem_of_mem_eraseK {F : Type} (K : FinField F) {r x : F} :
    ∀ {xs : List F}, x ∈ eraseK K r xs → x ∈ xs
  | [], h => by cases h
  | y :: rest, h => by
      simp only [eraseK] at h
      cases hdec : K.decEq y r with
      | isTrue _ =>
          rw [hdec] at h
          exact List.Mem.tail y h
      | isFalse _ =>
          rw [hdec] at h
          rcases List.mem_cons.mp h with rfl | htail
          · exact List.Mem.head rest
          · exact List.Mem.tail y (mem_of_mem_eraseK K htail)

private theorem nodup_eraseK {F : Type} (K : FinField F) (r : F) :
    ∀ {xs : List F}, xs.Nodup → (eraseK K r xs).Nodup
  | [], _ => List.Pairwise.nil
  | y :: rest, hnd => by
      have ⟨hyn, hrest⟩ := List.nodup_cons.mp hnd
      simp only [eraseK]
      cases K.decEq y r with
      | isTrue _  => exact hrest
      | isFalse _ =>
          refine List.nodup_cons.mpr ⟨?_, nodup_eraseK K r hrest⟩
          intro hmem
          exact hyn (mem_of_mem_eraseK K hmem)

private theorem countP_mono_list {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x, x ∈ xs → p x = true → q x = true) :
    xs.countP p ≤ xs.countP q := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
      simp only [List.countP_cons]
      have hrest := ih (fun x hx hp => h x (List.Mem.tail a hx) hp)
      cases hp : p a with
      | false =>
          cases q a <;> simp <;> omega
      | true =>
          have hq : q a = true := h a (List.Mem.head rest) hp
          simp [hq]
          omega

private theorem countP_eraseK_root {F : Type} (K : FinField F) (xs : List F) (r : F)
    (hmem : r ∈ xs) (hnodup : xs.Nodup) (p : F → Bool) (hpr : p r = true) :
    xs.countP p = (eraseK K r xs).countP p + 1 := by
  induction xs with
  | nil => cases hmem
  | cons x rest ih =>
      have ⟨_, hrest_nd⟩ := List.nodup_cons.mp hnodup
      simp only [eraseK]
      cases hdec : K.decEq x r with
      | isTrue hxr =>
          subst hxr
          simp [List.countP_cons, hpr]
      | isFalse hxr =>
          have hmem_rest : r ∈ rest := (List.mem_cons.mp hmem).resolve_left (Ne.symm hxr)
          simp only [List.countP_cons]
          rw [ih hmem_rest hrest_nd]
          cases p x <;> simp <;> omega

private theorem ne_of_mem_eraseK_nodup {F : Type} (K : FinField F)
    {xs : List F} {r x : F} (hnd : xs.Nodup) (hx : x ∈ eraseK K r xs) : x ≠ r := by
  induction xs with
  | nil => cases hx
  | cons y rest ih =>
      have ⟨hyn, hrest_nd⟩ := List.nodup_cons.mp hnd
      simp only [eraseK] at hx
      cases hdec : K.decEq y r with
      | isTrue hyr =>
          subst hyr
          rw [hdec] at hx
          intro hxe; subst hxe; exact hyn hx
      | isFalse hyr =>
          rw [hdec] at hx
          rcases List.mem_cons.mp hx with rfl | htail
          · exact hyr
          · exact ih hrest_nd htail

private theorem rootCountIn_le_deg_aux {F : Type} (K : FinField F) :
    ∀ (n : Nat) (P : Poly F) (xs : List F),
      P.length = n → xs.Nodup → isNonZeroPoly K P = true →
      rootCountIn K xs P ≤ polyDeg P
  | 0, P, _, hlen, _, hnz => by
      cases P with
      | nil => simp [isNonZeroPoly] at hnz
      | cons _ _ => simp at hlen
  | 1, P, xs, hlen, _, hnz => by
      cases P with
      | nil => simp at hlen
      | cons c rest =>
          cases rest with
          | cons _ _ => simp at hlen
          | nil =>
              have hc : c ≠ K.zero := by
                simp only [isNonZeroPoly] at hnz
                cases hdec : K.decEq c K.zero with
                | isTrue _ => rw [hdec] at hnz; cases hnz
                | isFalse hne => exact hne
              have hzero : rootCountIn K xs [c] = 0 := by
                unfold rootCountIn
                apply List.countP_eq_zero.mpr
                intro x _
                have hne : evalPoly K [c] x ≠ K.zero := by
                  simpa [evalPoly, K.mul_zero, K.add_zero] using hc
                simp [isRootBool_eq_false_of_ne K [c] x hne]
              rw [hzero]
              exact Nat.zero_le _
  | k + 2, P, xs, hlen, hnd, hnz => by
      by_cases hex : ∃ r, r ∈ xs ∧ evalPoly K P r = K.zero
      · rcases hex with ⟨r, hr_mem, hr_root⟩
        let Q := ruffiniQuot K r P
        have hQlen : Q.length = k + 1 := by
          have hl : Q.length = P.length - 1 := ruffiniQuot_len K r P
          omega
        have hQnz : isNonZeroPoly K Q = true := ruffiniQuot_nonZero K r P hnz hr_root
        have hdegP : polyDeg P = k + 1 := by
          cases P with
          | nil => simp at hlen
          | cons _ rs => simp only [polyDeg, List.length_cons] at hlen ⊢; omega
        have hdegQ : polyDeg Q = k := by
          cases hQ : Q with
          | nil => rw [hQ] at hQlen; simp at hQlen
          | cons _ rs => rw [hQ] at hQlen; simp only [polyDeg, List.length_cons] at hQlen ⊢; omega
        have hsplit : rootCountIn K xs P = rootCountIn K (eraseK K r xs) P + 1 :=
          countP_eraseK_root K xs r hr_mem hnd _ ((isRootBool_eq_true_iff K P r).mpr hr_root)
        have hsub : rootCountIn K (eraseK K r xs) P ≤ rootCountIn K (eraseK K r xs) Q := by
          apply countP_mono_list
          intro x hx hpx
          have hxr : x ≠ r := ne_of_mem_eraseK_nodup K hnd hx
          have hpx0 : evalPoly K P x = K.zero := (isRootBool_eq_true_iff K P x).mp hpx
          have hruf := evalPoly_ruffini K r x P
          rw [hr_root, K.zero_add] at hruf
          rw [hpx0] at hruf
          rcases K.noZeroDiv (K.sub x r) (evalPoly K Q x) hruf.symm with hsr | hq0
          · exact absurd ((K.sub_eq_zero_iff x r).mp hsr) hxr
          · exact (isRootBool_eq_true_iff K Q x).mpr hq0
        have ih := rootCountIn_le_deg_aux K (k + 1) Q (eraseK K r xs) hQlen (nodup_eraseK K r hnd) hQnz
        omega
      · have hzero : rootCountIn K xs P = 0 := by
          unfold rootCountIn
          induction xs with
          | nil => rfl
          | cons x rs ih =>
              have hne : evalPoly K P x ≠ K.zero := fun h0 => hex ⟨x, List.Mem.head rs, h0⟩
              have hex' : ¬∃ r, r ∈ rs ∧ evalPoly K P r = K.zero :=
                fun ⟨r, hr, h0⟩ => hex ⟨r, List.Mem.tail x hr, h0⟩
              simp [List.countP_cons, isRootBool_eq_false_of_ne K P x hne,
                    ih (List.nodup_cons.mp hnd).2 hex']
        rw [hzero]
        exact Nat.zero_le _

/-- Fundamental Algebra Root Bound (`poly_root_count_le_deg`):
    a non-zero polynomial `P` over any finite field `K` has at most `polyDeg P` roots. -/
theorem poly_root_count_le_deg {F : Type} (K : FinField F) (P : Poly F)
    (hnz : isNonZeroPoly K P = true) :
    rootCount K P ≤ polyDeg P :=
  rootCountIn_le_deg_aux K P.length P K.elems rfl K.elemsNodup hnz

/-- Schwartz–Zippel Univariate Polynomial-Identity Bound (`schwartz_zippel_bound`):
    for any non-zero polynomial `P` of degree `≤ d` over a finite field `K` of size `|K|`,
      `Pr_{τ ←$ K}[P(τ) = 0] = rootCount K P / |K| ≤ d / |K|`. -/
theorem schwartz_zippel_bound {F : Type} (K : FinField F) (P : Poly F) (d : Nat)
    (hnz : isNonZeroPoly K P = true) (hdeg : polyDeg P ≤ d) :
    (⟨rootCount K P, K.elems.length, K.elemsPos⟩ : NonNegRat) ≤
    ⟨d, K.elems.length, K.elemsPos⟩ := by
  change rootCount K P * K.elems.length ≤ d * K.elems.length
  exact Nat.mul_le_mul_right K.elems.length (Nat.le_trans (poly_root_count_le_deg K P hnz) hdeg)

/-!
## 2. Algebraic Group Model (`AlgRep`) & Linear-Combination Extraction
-/

/-- Cyclic cryptographic group `G` acted on by field scalars `F` (`K : FinField F`). -/
structure FieldGroup (G F : Type) (K : FinField F) where
  mul       : G → G → G
  inv       : G → G
  id        : G
  gexp      : G → F → G
  mul_comm  : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_id    : ∀ a, mul a id = a
  mul_inv   : ∀ a, mul a (inv a) = id
  gexp_add  : ∀ g a b, mul (gexp g a) (gexp g b) = gexp g (K.add a b)
  gexp_mul  : ∀ g a b, gexp (gexp g a) b = gexp g (K.mul a b)
  gexp_zero : ∀ g, gexp g K.zero = id
  gexp_one  : ∀ g, gexp g K.one = g

/-- Evaluate a group linear combination `∏_i basis_i^{coeffs_i}` (additively `∑_i a_i G_i`). -/
def evalLinComb {G F : Type} {K : FinField F} (grp : FieldGroup G F K) :
    List G → List F → G
  | [], _             => grp.id
  | _, []             => grp.id
  | g :: gs, a :: as  => grp.mul (grp.gexp g a) (evalLinComb grp gs as)

/-- Algebraic Group Model Representation (`AlgRep`):
    an algebraic adversary outputting group element `elem : G` given basis `basis : List G`
    provides explicit scalar coefficients `coeffs : List F` satisfying `elem = ∏ G_i^{a_i}`. -/
structure AlgRep {G F : Type} {K : FinField F} (grp : FieldGroup G F K)
    (basis : List G) (elem : G) where
  coeffs    : List F
  lenEq     : coeffs.length = basis.length
  repSound  : elem = evalLinComb grp basis coeffs

/-- Powers-of-tau SRS starting from exponent `k`: `[g^{τ^k}, g^{τ^(k+1)}, ...]`. -/
def srsPowersFrom {G F : Type} {K : FinField F} (grp : FieldGroup G F K)
    (g : G) (tau : F) (k : Nat) : Nat → List G
  | 0     => []
  | n + 1 => grp.gexp g (K.pow tau k) :: srsPowersFrom grp g tau (k + 1) n

private theorem srsPowersFrom_length {G F : Type} {K : FinField F} (grp : FieldGroup G F K)
    (g : G) (tau : F) : ∀ (k n : Nat), (srsPowersFrom grp g tau k n).length = n
  | _, 0     => rfl
  | k, n + 1 => by simp [srsPowersFrom, srsPowersFrom_length grp g tau (k + 1) n]

/-- AGM Polynomial Extraction Lemma (`evalLinComb_gexp_powers`):
    any linear combination `∏_{i} (g^{τ^i})^{c_i}` over a powers-of-tau SRS equals
    `g^{evalPoly K coeffs tau}`! -/
theorem evalLinComb_gexp_powers_from {G F : Type} {K : FinField F} (grp : FieldGroup G F K)
    (g : G) (tau : F) :
    ∀ (coeffs : Poly F) (k : Nat),
      evalLinComb grp (srsPowersFrom grp g tau k coeffs.length) coeffs =
      grp.gexp g (K.mul (K.pow tau k) (evalPoly K coeffs tau))
  | [], k => by
      simp [srsPowersFrom, evalLinComb, evalPoly, K.mul_zero, grp.gexp_zero]
  | c :: cs, k => by
      simp only [List.length_cons, srsPowersFrom, evalLinComb, evalPoly]
      rw [evalLinComb_gexp_powers_from grp g tau cs (k + 1), grp.gexp_mul, grp.gexp_add]
      congr 1
      rw [K.mul_add]
      congr 1
      simp only [FinField.pow]
      rw [K.mul_assoc]

theorem evalLinComb_gexp_powers {G F : Type} {K : FinField F} (grp : FieldGroup G F K)
    (g : G) (tau : F) (coeffs : Poly F) :
    evalLinComb grp (srsPowersFrom grp g tau 0 coeffs.length) coeffs =
    grp.gexp g (evalPoly K coeffs tau) := by
  rw [evalLinComb_gexp_powers_from, FinField.pow, K.one_mul]

/-- Any `AlgRep` over an SRS `srsPowersFrom grp g tau 0 n` extracts a concrete polynomial
    `rep.coeffs` with `elem = g^{evalPoly K rep.coeffs tau}`. -/
theorem algRep_srs_extract {G F : Type} {K : FinField F} (grp : FieldGroup G F K)
    (g : G) (tau : F) {n : Nat} {elem : G}
    (rep : AlgRep grp (srsPowersFrom grp g tau 0 n) elem) :
    elem = grp.gexp g (evalPoly K rep.coeffs tau) := by
  have hlen : rep.coeffs.length = n := by
    rw [rep.lenEq, srsPowersFrom_length]
  calc elem = evalLinComb grp (srsPowersFrom grp g tau 0 n) rep.coeffs := rep.repSound
    _ = evalLinComb grp (srsPowersFrom grp g tau 0 rep.coeffs.length) rep.coeffs := by rw [hlen]
    _ = grp.gexp g (evalPoly K rep.coeffs tau) := evalLinComb_gexp_powers grp g tau rep.coeffs

/-!
## 3. Concrete KZG Evaluation Binding & BLS Multi-Signature Soundness Lemmas
-/

/-- Polynomial addition `P + Q` over `K`. -/
def polyAdd {F : Type} (K : FinField F) : Poly F → Poly F → Poly F
  | [], q            => q
  | p, []            => p
  | a :: ps, b :: qs => K.add a b :: polyAdd K ps qs

/-- Polynomial negation `-P` over `K`. -/
def polyNeg {F : Type} (K : FinField F) : Poly F → Poly F
  | []      => []
  | a :: ps => K.neg a :: polyNeg K ps

/-- Polynomial subtraction `P - Q` over `K`. -/
def polySub {F : Type} (K : FinField F) (P Q : Poly F) : Poly F :=
  polyAdd K P (polyNeg K Q)

/-- Multiply polynomial `P` by linear factor `(X - z)`: `(X - z) * P(X)`. -/
def polyMulLinear {F : Type} (K : FinField F) (z : F) (P : Poly F) : Poly F :=
  polySub K (K.zero :: P) (P.map (fun c => K.mul z c))

theorem evalPoly_add {F : Type} (K : FinField F) (x : F) :
    ∀ P Q : Poly F, evalPoly K (polyAdd K P Q) x = K.add (evalPoly K P x) (evalPoly K Q x)
  | [], Q => by simp [polyAdd, evalPoly, K.zero_add]
  | a :: ps, [] => by simp [polyAdd, evalPoly, K.add_zero]
  | a :: ps, b :: qs => by
      simp only [polyAdd, evalPoly, evalPoly_add K x ps qs, K.mul_add]
      rw [K.add_assoc a b, ← K.add_assoc b, K.add_comm b (K.mul x (evalPoly K ps x)),
          K.add_assoc (K.mul x (evalPoly K ps x)) b, ← K.add_assoc a]

theorem evalPoly_neg {F : Type} (K : FinField F) (x : F) :
    ∀ P : Poly F, evalPoly K (polyNeg K P) x = K.neg (evalPoly K P x)
  | [] => by
      simp only [polyNeg, evalPoly]
      calc K.zero = K.add K.zero (K.neg K.zero) := (K.add_neg K.zero).symm
        _ = K.neg K.zero := K.zero_add _
  | a :: ps => by
      simp only [polyNeg, evalPoly]
      rw [evalPoly_neg K x ps, K.mul_neg]
      have h : K.add (K.add a (K.mul x (evalPoly K ps x)))
                     (K.add (K.neg a) (K.neg (K.mul x (evalPoly K ps x)))) = K.zero := by
        rw [K.add_assoc, ← K.add_assoc (K.mul x (evalPoly K ps x)),
            K.add_comm (K.mul x (evalPoly K ps x)) (K.neg a), K.add_assoc (K.neg a),
            K.add_neg, K.add_zero, K.add_neg]
      calc K.add (K.neg a) (K.neg (K.mul x (evalPoly K ps x)))
          = K.add K.zero (K.add (K.neg a) (K.neg (K.mul x (evalPoly K ps x)))) := (K.zero_add _).symm
        _ = K.add (K.add (K.neg (K.add a (K.mul x (evalPoly K ps x))))
                         (K.add a (K.mul x (evalPoly K ps x))))
                  (K.add (K.neg a) (K.neg (K.mul x (evalPoly K ps x)))) := by
              rw [K.add_comm (K.neg (K.add a (K.mul x (evalPoly K ps x))))
                             (K.add a (K.mul x (evalPoly K ps x))), K.add_neg]
        _ = K.add (K.neg (K.add a (K.mul x (evalPoly K ps x)))) K.zero := by
              rw [K.add_assoc, h]
        _ = K.neg (K.add a (K.mul x (evalPoly K ps x))) := K.add_zero _

theorem evalPoly_sub {F : Type} (K : FinField F) (x : F) (P Q : Poly F) :
    evalPoly K (polySub K P Q) x = K.sub (evalPoly K P x) (evalPoly K Q x) := by
  unfold polySub FinField.sub
  rw [evalPoly_add, evalPoly_neg]

theorem evalPoly_scale {F : Type} (K : FinField F) (s x : F) :
    ∀ P : Poly F, evalPoly K (P.map (fun c => K.mul s c)) x = K.mul s (evalPoly K P x)
  | [] => by simp [evalPoly, K.mul_zero]
  | a :: ps => by
      simp only [List.map_cons, evalPoly, evalPoly_scale K s x ps, K.mul_add]
      congr 1
      rw [← K.mul_assoc, K.mul_comm x s, K.mul_assoc]

theorem evalPoly_mulLinear {F : Type} (K : FinField F) (z x : F) (P : Poly F) :
    evalPoly K (polyMulLinear K z P) x = K.mul (K.sub x z) (evalPoly K P x) := by
  unfold polyMulLinear
  rw [evalPoly_sub, evalPoly, K.zero_add, evalPoly_scale]
  unfold FinField.sub
  rw [K.add_mul, K.mul_comm (K.neg z), K.mul_neg, K.mul_comm _ z]

/-- If `evalPoly K P x ≠ 0` at some point `x`, then `P` is necessarily non-zero. -/
theorem isNonZeroPoly_of_eval_ne_zero {F : Type} (K : FinField F) (P : Poly F) (x : F)
    (h : evalPoly K P x ≠ K.zero) : isNonZeroPoly K P = true := by
  induction P with
  | nil => exact absurd rfl h
  | cons c cs ih =>
      simp only [isNonZeroPoly]
      cases hdec : K.decEq c K.zero with
      | isFalse _ => rfl
      | isTrue hc =>
          apply ih
          intro hcs
          simp only [evalPoly, hc, hcs, K.mul_zero, K.add_zero] at h
          exact h rfl

/-- Concrete KZG Evaluation Binding Soundness under AGM (`kzg_eval_binding_agm`):
    Given two algebraic opening proofs `(q₁, y₁)` and `(q₂, y₂)` for the same commitment `C`
    at evaluation point `z` with conflicting claimed values `y₁ ≠ y₂`, the difference
    polynomial `Δ(X) = (X - z) * (q₁(X) - q₂(X)) + (y₁ - y₂)` is guaranteed to be
    NON-ZERO (since `Δ(z) = y₁ - y₂ ≠ 0`).
    Therefore, if both KZG pairing verification equations hold at the hidden SRS trapdoor `τ`,
    then `Δ(τ) = 0`, which by `schwartz_zippel_bound` occurs over random `τ ←$ K` with
    probability at most `polyDeg Δ / |K| ≤ d / |K|`! -/
theorem kzg_eval_binding_agm {F : Type} (K : FinField F)
    (q₁ q₂ : Poly F) (z y₁ y₂ tau : F) (d : Nat)
    (hdiff : y₁ ≠ y₂)
    (hverify : K.add (K.mul (K.sub tau z) (evalPoly K q₁ tau)) y₁ =
               K.add (K.mul (K.sub tau z) (evalPoly K q₂ tau)) y₂)
    (hdeg : polyDeg (polyAdd K (polyMulLinear K z (polySub K q₁ q₂)) [K.sub y₁ y₂]) ≤ d) :
    let Δ := polyAdd K (polyMulLinear K z (polySub K q₁ q₂)) [K.sub y₁ y₂]
    isNonZeroPoly K Δ = true ∧
    evalPoly K Δ tau = K.zero ∧
    (⟨rootCount K Δ, K.elems.length, K.elemsPos⟩ : NonNegRat) ≤
      ⟨d, K.elems.length, K.elemsPos⟩ := by
  let Δ := polyAdd K (polyMulLinear K z (polySub K q₁ q₂)) [K.sub y₁ y₂]
  have hΔz : evalPoly K Δ z ≠ K.zero := by
    simp only [Δ, evalPoly_add, evalPoly_mulLinear, K.sub_self, K.zero_mul, K.zero_add,
      evalPoly, K.mul_zero, K.add_zero]
    intro heq
    exact hdiff ((K.sub_eq_zero_iff y₁ y₂).mp heq)
  have hnz : isNonZeroPoly K Δ = true := isNonZeroPoly_of_eval_ne_zero K Δ z hΔz
  have hΔtau : evalPoly K Δ tau = K.zero := by
    simp only [Δ, evalPoly_add, evalPoly_mulLinear, evalPoly_sub, evalPoly,
      K.mul_zero, K.add_zero]
    have h1 : K.add (K.mul (K.sub tau z) (K.sub (evalPoly K q₁ tau) (evalPoly K q₂ tau)))
                    (K.sub y₁ y₂) =
              K.sub (K.add (K.mul (K.sub tau z) (evalPoly K q₁ tau)) y₁)
                    (K.add (K.mul (K.sub tau z) (evalPoly K q₂ tau)) y₂) := by
      unfold FinField.sub
      rw [K.mul_add, K.mul_neg]
      -- Expand `-(a + b) = (-a) + (-b)` via unique additive inverse
      have hneg_add : ∀ a b, K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
        intro a b
        have hz : K.add (K.add a b) (K.add (K.neg a) (K.neg b)) = K.zero := by
          rw [K.add_assoc, ← K.add_assoc b, K.add_comm b (K.neg a), K.add_assoc (K.neg a),
              K.add_neg, K.add_zero, K.add_neg]
        calc K.neg (K.add a b)
            = K.add (K.neg (K.add a b)) K.zero := (K.add_zero _).symm
          _ = K.add (K.neg (K.add a b)) (K.add (K.add a b) (K.add (K.neg a) (K.neg b))) := by
                rw [hz]
          _ = K.add (K.add (K.neg (K.add a b)) (K.add a b)) (K.add (K.neg a) (K.neg b)) :=
                (K.add_assoc _ _ _).symm
          _ = K.add K.zero (K.add (K.neg a) (K.neg b)) := by
                rw [K.add_comm (K.neg _) _, K.add_neg]
          _ = K.add (K.neg a) (K.neg b) := K.zero_add _
      rw [hneg_add]
      have hrearr : ∀ A B C D : F,
          K.add (K.add A B) (K.add C D) = K.add (K.add A C) (K.add B D) := by
        intro A B C D
        rw [K.add_assoc A B, ← K.add_assoc B C D, K.add_comm B C,
            K.add_assoc C B D, ← K.add_assoc A C]
      exact hrearr _ _ _ _
    rw [h1, hverify, K.sub_self]
  exact ⟨hnz, hΔtau, schwartz_zippel_bound K Δ d hnz hdeg⟩

/-- Concrete BLS Multi-Signature Soundness under AGM (`bls_multisig_agm_sound`):
    Given honest public keys `pks = [g^{sk_1}, ..., g^{sk_k}]` and an algebraic adversary
    producing a rogue public key `pk*` with `AlgRep` over `g :: pks` (`pk* = g^{a_0} * ∏ pk_i^{a_i}`),
    the extracted discrete-log relation `sk* = a_0 + ∑ a_i * sk_i` satisfies `pk* = g^{sk*}`.
    Thus any BLS signature forgery under `pk_agg = pk_honest * pk*` directly yields a
    linear discrete-log / Co-CDH extraction witness with zero rogue-key cancellation gap! -/
def dotProd {F : Type} (K : FinField F) : List F → List F → F
  | [], _             => K.zero
  | _, []             => K.zero
  | a :: as, b :: bs  => K.add (K.mul a b) (dotProd K as bs)

private theorem dotProd_nil_right {F : Type} (K : FinField F) (cs : List F) :
    dotProd K cs [] = K.zero := by
  cases cs <;> rfl

theorem evalLinComb_gexp_list {G F : Type} {K : FinField F} (grp : FieldGroup G F K)
    (g : G) : ∀ (sks coeffs : List F),
      evalLinComb grp (sks.map (fun s => grp.gexp g s)) coeffs =
      grp.gexp g (dotProd K coeffs sks)
  | [], cs => by simp [evalLinComb, dotProd_nil_right, grp.gexp_zero]
  | _ :: _, [] => by simp [evalLinComb, dotProd, grp.gexp_zero]
  | s :: ss, a :: as => by
      simp only [List.map_cons, evalLinComb, dotProd]
      rw [evalLinComb_gexp_list grp g ss as, grp.gexp_mul, grp.gexp_add, K.mul_comm s a]

theorem bls_multisig_agm_sound {G F : Type} {K : FinField F} (grp : FieldGroup G F K)
    (g : G) (honestSks : List F) (roguePk : G)
    (rep : AlgRep grp (g :: honestSks.map (fun s => grp.gexp g s)) roguePk) :
    ∃ a₀ : F, ∃ rest : List F,
      rep.coeffs = a₀ :: rest ∧
      roguePk = grp.gexp g (K.add a₀ (dotProd K rest honestSks)) := by
  cases hcs : rep.coeffs with
  | nil =>
      have hlen := rep.lenEq
      rw [hcs] at hlen
      simp at hlen
  | cons a₀ rest =>
      refine ⟨a₀, rest, rfl, ?_⟩
      rw [rep.repSound, hcs]
      simp only [evalLinComb]
      rw [evalLinComb_gexp_list grp g honestSks rest, grp.gexp_add]

/-- Bridge from `AgmEvidence` accepted in `HopProof` to positive parameters & bound dominance. -/
theorem agm_evidence_bound_sound (ev : AgmEvidence) (hopLoss : RatBound)
    (h : (HopEvidence.agm ev).isValidFor hopLoss = true) :
    ev.groupOrderBits > 0 ∧ ev.polyDegree > 0 ∧ ev.extractionBound ≤ hopLoss := by
  simp only [HopEvidence.isValidFor, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, RatBound.leBool_sound _ _ h.2⟩

end ProofOven.Kernel.Agm
