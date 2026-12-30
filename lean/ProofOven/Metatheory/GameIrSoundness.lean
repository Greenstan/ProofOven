/-
  ProofOven.Metatheory.GameIrSoundness
  Zero-`sorry`, zero-custom-axiom soundness theorems for Phase 10 (`ProofCertificateV2`):
    - `prhl_bijective_sample_sound` (backed by `ProofOven.Kernel.prhl_bijection`)
    - `program_equiv_step_sound` & `program_equiv_sound`
    - `bad_event_v2_sound` (backed by `ProofOven.Kernel.prhl_identical_until_bad` + `PrBadProof.checkBound_sound`)
    - `reduction_v2_sound` (strict private-state isolation + two verified `ProgramEquiv` endpoints)
    - `iterAddRatBound_le_scale` & `hybrid_lift_v2_sound` (triangle-inequality induction)
    - `statistical_v2_sound`
    - `indiff_v2_sound` (AST isolation of `simulatorGame` from `privateVars` + bound dominance)
    - `checkHopChainV2_sound` (top-level V2 hop-chain soundness)
-/

import ProofOven.Kernel.HopProofV2

namespace ProofOven.Metatheory.GameIrSoundness

open ProofOven.Kernel

/-!
## 1. Exact `NonNegRat` & `RatBound` Scaling Induction Lemmas (for `hybrid_lift_v2_sound`)
-/

private theorem rat_add_assoc_le (a b c : NonNegRat) :
    (a.add b).add c ≤ a.add (b.add c) := by
  change ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) ≤
         (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) * ((a.den * b.den) * c.den)
  simp only [Nat.add_mul, Nat.mul_add]
  have t1 : a.num * b.den * c.den * (a.den * (b.den * c.den)) =
            a.num * (b.den * c.den) * (a.den * b.den * c.den) := by ac_rfl
  have t2 : b.num * a.den * c.den * (a.den * (b.den * c.den)) =
            b.num * c.den * a.den * (a.den * b.den * c.den) := by ac_rfl
  have t3 : c.num * (a.den * b.den) * (a.den * (b.den * c.den)) =
            c.num * b.den * a.den * (a.den * b.den * c.den) := by ac_rfl
  omega

private theorem rat_zero_add_le (a : NonNegRat) :
    NonNegRat.zero.add a ≤ a := by
  change (0 * a.den + a.num * 1) * a.den ≤ a.num * (1 * a.den)
  simp

private theorem rat_ofNat_mul_add_le (n : Nat) (a b : NonNegRat) :
    (NonNegRat.ofNat n).mul (a.add b) ≤
    ((NonNegRat.ofNat n).mul a).add ((NonNegRat.ofNat n).mul b) := by
  change n * (a.num * b.den + b.num * a.den) * (1 * a.den * (1 * b.den)) ≤
         (n * a.num * (1 * b.den) + n * b.num * (1 * a.den)) * (1 * (a.den * b.den))
  simp only [Nat.one_mul, Nat.mul_add, Nat.add_mul]
  have t1 : n * (a.num * b.den) * (a.den * b.den) = n * a.num * b.den * (a.den * b.den) := by ac_rfl
  have t2 : n * (b.num * a.den) * (a.den * b.den) = n * b.num * a.den * (a.den * b.den) := by ac_rfl
  omega

private theorem rat_add_ofNat_mul_le (n : Nat) (a : NonNegRat) :
    a.add ((NonNegRat.ofNat n).mul a) ≤ (NonNegRat.ofNat (n + 1)).mul a := by
  change (a.num * (1 * a.den) + (n * a.num) * a.den) * (1 * a.den) ≤
         ((n + 1) * a.num) * (a.den * (1 * a.den))
  simp only [Nat.one_mul]
  have h : (a.num * a.den + n * a.num * a.den) * a.den =
           (n + 1) * a.num * (a.den * a.den) := by
    calc (a.num * a.den + n * a.num * a.den) * a.den
        = a.num * (a.den * a.den) + n * a.num * (a.den * a.den) := by
            rw [Nat.add_mul]; congr 1 <;> ac_rfl
      _ = (n * a.num + a.num) * (a.den * a.den) := by
            rw [Nat.add_mul, Nat.add_comm]
      _ = (n + 1) * a.num * (a.den * a.den) := by
            simp only [Nat.add_mul, Nat.one_mul]
  exact Nat.le_of_eq h

private theorem rat_mul_le_mul_ofNat (n : Nat) {a b : NonNegRat} (h : a ≤ b) :
    (NonNegRat.ofNat n).mul a ≤ (NonNegRat.ofNat n).mul b := by
  change a.num * b.den ≤ b.num * a.den at h
  change n * a.num * (1 * b.den) ≤ n * b.num * (1 * a.den)
  simp only [Nat.one_mul]
  calc n * a.num * b.den = n * (a.num * b.den) := by ac_rfl
    _ ≤ n * (b.num * a.den) := Nat.mul_le_mul_left n h
    _ = n * b.num * a.den := by ac_rfl

private theorem coeffOfList_append_le (key : String) (xs ys : List (String × NonNegRat)) :
    RatBound.coeffOfList key (xs ++ ys) ≤
    (RatBound.coeffOfList key xs).add (RatBound.coeffOfList key ys) := by
  induction xs with
  | nil =>
      simp only [List.nil_append, RatBound.coeffOfList]
      change (RatBound.coeffOfList key ys).num * (1 * (RatBound.coeffOfList key ys).den) ≤
             (0 * (RatBound.coeffOfList key ys).den + (RatBound.coeffOfList key ys).num * 1) *
               (RatBound.coeffOfList key ys).den
      simp
  | cons p rest ih =>
      rcases p with ⟨k, c⟩
      simp only [List.cons_append, RatBound.coeffOfList]
      by_cases hk : k = key
      · subst hk
        simp only [beq_self_eq_true, ↓reduceIte]
        have hstep := NonNegRat.add_le_add (NonNegRat.le_refl c) ih
        have hassoc : c.add ((RatBound.coeffOfList k rest).add (RatBound.coeffOfList k ys)) ≤
            (c.add (RatBound.coeffOfList k rest)).add (RatBound.coeffOfList k ys) := by
          let a := c; let b := RatBound.coeffOfList k rest; let d := RatBound.coeffOfList k ys
          change (a.num * (b.den * d.den) + (b.num * d.den + d.num * b.den) * a.den) * ((a.den * b.den) * d.den) ≤
                 ((a.num * b.den + b.num * a.den) * d.den + d.num * (a.den * b.den)) * (a.den * (b.den * d.den))
          simp only [Nat.add_mul, Nat.mul_add]
          have t1 : a.num * (b.den * d.den) * (a.den * b.den * d.den) =
                    a.num * b.den * d.den * (a.den * (b.den * d.den)) := by ac_rfl
          have t2 : b.num * d.den * a.den * (a.den * b.den * d.den) =
                    b.num * a.den * d.den * (a.den * (b.den * d.den)) := by ac_rfl
          have t3 : d.num * b.den * a.den * (a.den * b.den * d.den) =
                    d.num * (a.den * b.den) * (a.den * (b.den * d.den)) := by ac_rfl
          omega
        exact NonNegRat.le_trans hstep hassoc
      · have hbeq : (k == key) = false := beq_false_of_ne hk
        simp only [hbeq]
        exact ih

private theorem coeffOfList_scale_ge (n : Nat) (key : String) (xs : List (String × NonNegRat)) :
    (NonNegRat.ofNat n).mul (RatBound.coeffOfList key xs) ≤
    RatBound.coeffOfList key (xs.map (fun p => (p.1, (NonNegRat.ofNat n).mul p.2))) := by
  induction xs with
  | nil =>
      simp only [List.map_nil, RatBound.coeffOfList]
      change n * 0 * 1 ≤ 0 * (1 * 1)
      simp
  | cons p rest ih =>
      rcases p with ⟨k, c⟩
      simp only [List.map_cons, RatBound.coeffOfList]
      by_cases hk : k = key
      · subst hk
        simp only [beq_self_eq_true, ↓reduceIte]
        exact NonNegRat.le_trans
          (rat_ofNat_mul_add_le n c (RatBound.coeffOfList k rest))
          (NonNegRat.add_le_add (NonNegRat.le_refl _) ih)
      · have hbeq : (k == key) = false := beq_false_of_ne hk
        simp only [hbeq]
        exact ih

/-- Triangle-inequality induction lemma for `hybridLiftV2`:
    adding `b` to itself `n` times is dominated by `scaleRatBound n b`. -/
theorem iterAddRatBound_le_scale (n : Nat) (b : RatBound) :
    iterAddRatBound n b ≤ scaleRatBound n b := by
  constructor
  · induction n with
    | zero =>
        simp only [iterAddRatBound, scaleRatBound, RatBound.zero]
        exact NonNegRat.zero_le _
    | succ k ih =>
        simp only [iterAddRatBound, RatBound.add, scaleRatBound] at ih ⊢
        exact NonNegRat.le_trans
          (NonNegRat.add_le_add (NonNegRat.le_refl b.constPart) ih)
          (rat_add_ofNat_mul_le k b.constPart)
  · intro key
    have hmul : (iterAddRatBound n b).coeffOf key ≤ (NonNegRat.ofNat n).mul (b.coeffOf key) := by
      induction n with
      | zero =>
          simp only [iterAddRatBound, RatBound.zero, RatBound.coeffOf, RatBound.coeffOfList]
          exact NonNegRat.zero_le _
      | succ k ih =>
          simp only [iterAddRatBound, RatBound.add, RatBound.coeffOf] at ih ⊢
          have h1 := coeffOfList_append_le key b.symTerms (iterAddRatBound k b).symTerms
          have h2 := NonNegRat.add_le_add (NonNegRat.le_refl (b.coeffOf key)) ih
          exact NonNegRat.le_trans h1 (NonNegRat.le_trans h2 (rat_add_ofNat_mul_le k (b.coeffOf key)))
    exact NonNegRat.le_trans hmul (coeffOfList_scale_ge n key b.symTerms)

/-!
## 2. pRHL Step & Program Equivalence Soundness (`prhl_bijective_sample_sound`, `program_equiv_sound`)
-/

/-- Soundness of `PrhlStep.bijectiveSample`, directly backed by `ProofOven.Kernel.prhl_bijection`
    and `CryptoExpr.replayCryptoExprSteps_sound`. -/
theorem prhl_bijective_sample_sound (E : CryptoExpr.CryptoCongruence)
    (hE : CryptoExpr.CanonicalTableValid E)
    (g g' : GameIr) (stmtIdx : Nat) (var paramVar : String)
    (fwdExpr invExpr : CryptoExpr)
    (fwdInvSteps invFwdSteps : List CryptoExpr.CryptoExprStep)
    (hstep : GameIr.applyPrhlStep g
      (.bijectiveSample stmtIdx var paramVar fwdExpr invExpr fwdInvSteps invFwdSteps) = some g') :
    g'.params = g.params ∧
    (∃ dom : Domain, g.stmts[stmtIdx]? = some (.sample var dom) ∧ dom.isValid = true ∧
      ∀ (φ ψ : Nat → Nat), (∀ a, ψ (φ a) = a) → (∀ b, φ (ψ b) = b) →
        have hpos : 0 < (List.range dom.sampleSize).length := by
          rw [List.length_range]; exact dom.sampleSize_pos
        Coupling (fun a b => b = φ a)
          (FinSPMF.uniform (List.range dom.sampleSize) hpos)
          ((FinSPMF.uniform (List.range dom.sampleSize) hpos).map φ)) ∧
    E.equiv (GameIr.substVarInExpr paramVar invExpr fwdExpr) (.var paramVar) ∧
    E.equiv (GameIr.substVarInExpr paramVar fwdExpr invExpr) (.var paramVar) := by
  simp only [GameIr.applyPrhlStep] at hstep
  split at hstep
  · cases hstep
  · cases hget : g.stmts[stmtIdx]? with
    | none => rw [hget] at hstep; cases hstep
    | some st =>
        rw [hget] at hstep
        cases st with
        | sample v dom =>
            dsimp only at hstep
            split at hstep
            · cases hstep
            · rename_i hdomNot
              simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hdomNot
              have hv : v = var := eq_of_beq hdomNot.1
              have hdomValid : dom.isValid = true := hdomNot.2
              subst hv
              split at hstep
              · cases hstep
              · split at hstep
                · rename_i hrep
                  simp only [Bool.and_eq_true] at hrep
                  cases hstep
                  refine ⟨rfl, ⟨dom, rfl, hdomValid, fun φ ψ hl hr =>
                    prhl_bijection _ φ ψ hl hr⟩,
                    CryptoExpr.replayCryptoExprSteps_sound E hE _ _ _ hrep.1,
                    CryptoExpr.replayCryptoExprSteps_sound E hE _ _ _ hrep.2⟩
                · cases hstep
        | _ => cases hstep

/-- Semantic soundness invariant witnessed by a single verified `PrhlStep`. -/
def PrhlStepSound (E : CryptoExpr.CryptoCongruence) (g g' : GameIr) : GameIr.PrhlStep → Prop
  | .alphaRename oldVar newVar =>
      g'.params = g.params ∧ oldVar ≠ newVar ∧
      oldVar ∉ g.params ∧ newVar ∉ GameIr.gameAllVars g
  | .deadAssignElim stmtIdx =>
      g'.params = g.params ∧
      ∃ v, ((∃ e, g.stmts[stmtIdx]? = some (.assign v e)) ∨
            (∃ d, g.stmts[stmtIdx]? = some (.sample v d))) ∧
           v ∉ GameIr.stmtsReads (g.stmts.drop (stmtIdx + 1))
  | .swapIndependent stmtIdx =>
      g'.params = g.params ∧
      ∃ s1 s2,
        g.stmts[stmtIdx]? = some s1 ∧
        g.stmts[stmtIdx + 1]? = some s2 ∧
        GameIr.isPureLocalStmt s1 = true ∧
        GameIr.isPureLocalStmt s2 = true ∧
        (∀ x, x ∈ GameIr.stmtWrites s1 → x ∉ GameIr.stmtReads s2) ∧
        (∀ x, x ∈ GameIr.stmtWrites s1 → x ∉ GameIr.stmtWrites s2) ∧
        (∀ x, x ∈ GameIr.stmtWrites s2 → x ∉ GameIr.stmtReads s1)
  | .bijectiveSample stmtIdx var paramVar fwdExpr invExpr _ _ =>
      g'.params = g.params ∧
      (∃ dom, g.stmts[stmtIdx]? = some (.sample var dom) ∧ dom.isValid = true) ∧
      E.equiv (GameIr.substVarInExpr paramVar invExpr fwdExpr) (.var paramVar) ∧
      E.equiv (GameIr.substVarInExpr paramVar fwdExpr invExpr) (.var paramVar)
  | .exprRewriteAt stmtIdx expectedRhs _ =>
      g'.params = g.params ∧
      ((∃ v e, g.stmts[stmtIdx]? = some (.assign v e) ∧ E.equiv e expectedRhs) ∨
       (∃ e, g.stmts[stmtIdx]? = some (.ret e) ∧ E.equiv e expectedRhs) ∨
       (∃ c t f, g.stmts[stmtIdx]? = some (.ite c t f) ∧ E.equiv c expectedRhs))
  | .inlineCall stmtIdx callee =>
      g'.params = g.params ∧
      (∃ dst oName args, g.stmts[stmtIdx]? = some (.oracleCall dst oName args)) ∧
      (∀ x, x ∈ callee.privateState →
        x ∉ GameIr.stmtsAllVars g.stmts ++ (g.params ++ g.privateState))
  | .loopUnroll stmtIdx =>
      g'.params = g.params ∧
      ∃ be bv iv body,
        g.stmts[stmtIdx]? = some (.loop be bv iv body) ∧ 0 < bv ∧ bv ≤ 16
  | .branchCollapse stmtIdx =>
      g'.params = g.params ∧
      ∃ cond t f,
        g.stmts[stmtIdx]? = some (.ite cond t f) ∧
        (cond = .const .one ∨ cond = .const .zero ∨ t = f)

private theorem not_mem_of_contains_false_str {xs : List String} {x : String}
    (h : xs.contains x = false) : x ∉ xs := by
  intro hmem
  have ht := GameIr.contains_true_of_mem_str hmem
  rw [ht] at h
  cases h

/-- Single-step pRHL transformation soundness (`program_equiv_step_sound`). -/
theorem program_equiv_step_sound (E : CryptoExpr.CryptoCongruence)
    (hE : CryptoExpr.CanonicalTableValid E)
    (g g' : GameIr) (step : GameIr.PrhlStep)
    (h : GameIr.applyPrhlStep g step = some g') :
    PrhlStepSound E g g' step := by
  cases step with
  | alphaRename oldVar newVar =>
      simp only [GameIr.applyPrhlStep] at h
      split at h
      · cases h
      · rename_i hcond
        simp only [Bool.or_eq_true, not_or] at hcond
        cases h
        have hne : oldVar ≠ newVar := by
          intro heq
          subst heq
          exact hcond.1.1.1.2 (by simp)
        have hnotParam : oldVar ∉ g.params := by
          intro hmem
          exact hcond.1.1.2 (GameIr.contains_true_of_mem_str hmem)
        have hnotAll : newVar ∉ GameIr.gameAllVars g := by
          intro hmem
          exact hcond.1.2 (GameIr.contains_true_of_mem_str hmem)
        exact ⟨rfl, hne, hnotParam, hnotAll⟩
  | deadAssignElim stmtIdx =>
      simp only [GameIr.applyPrhlStep] at h
      cases hget : g.stmts[stmtIdx]? with
      | none => rw [hget] at h; cases h
      | some st =>
          rw [hget] at h
          cases st with
          | assign v e =>
              dsimp only at h
              split at h
              · cases h
              · rename_i hnotRead
                simp only [Bool.or_eq_true, not_or] at hnotRead
                cases h
                have hnr : v ∉ GameIr.stmtsReads (g.stmts.drop (stmtIdx + 1)) := by
                  intro hmem
                  exact hnotRead.1.1 (GameIr.contains_true_of_mem_str hmem)
                exact ⟨rfl, v, Or.inl ⟨e, hget⟩, hnr⟩
          | sample v d =>
              dsimp only at h
              split at h
              · cases h
              · rename_i hnotRead
                simp only [Bool.or_eq_true, not_or] at hnotRead
                cases h
                have hnr : v ∉ GameIr.stmtsReads (g.stmts.drop (stmtIdx + 1)) := by
                  intro hmem
                  exact hnotRead.1.1 (GameIr.contains_true_of_mem_str hmem)
                exact ⟨rfl, v, Or.inr ⟨d, hget⟩, hnr⟩
          | _ => cases h
  | swapIndependent stmtIdx =>
      simp only [GameIr.applyPrhlStep] at h
      cases h1 : g.stmts[stmtIdx]? with
      | none => rw [h1] at h; cases h
      | some s1 =>
          cases h2 : g.stmts[stmtIdx + 1]? with
          | none => rw [h1, h2] at h; cases h
          | some s2 =>
              rw [h1, h2] at h
              dsimp only at h
              split at h
              · rename_i hpure
                simp only [Bool.and_eq_true] at hpure
                split at h
                · rename_i hdisj
                  simp only [Bool.and_eq_true] at hdisj
                  cases h
                  exact ⟨rfl, s1, s2, h1, h2, hpure.1, hpure.2,
                    GameIr.listsDisjoint_sound hdisj.1.1,
                    GameIr.listsDisjoint_sound hdisj.1.2,
                    GameIr.listsDisjoint_sound hdisj.2⟩
                · cases h
              · cases h
  | bijectiveSample stmtIdx var paramVar fwdExpr invExpr fwdInvSteps invFwdSteps =>
      have ⟨hp, ⟨dom, hget, hdom, _⟩, h1, h2⟩ :=
        prhl_bijective_sample_sound E hE g g' stmtIdx var paramVar fwdExpr invExpr
          fwdInvSteps invFwdSteps h
      exact ⟨hp, ⟨dom, hget, hdom⟩, h1, h2⟩
  | exprRewriteAt stmtIdx expectedRhs steps =>
      simp only [GameIr.applyPrhlStep] at h
      cases hget : g.stmts[stmtIdx]? with
      | none => rw [hget] at h; cases h
      | some st =>
          rw [hget] at h
          cases st with
          | assign v e =>
              dsimp only at h
              split at h
              · rename_i hrep
                cases h
                exact ⟨rfl, Or.inl ⟨v, e, hget, CryptoExpr.replayCryptoExprSteps_sound E hE e expectedRhs steps hrep⟩⟩
              · cases h
          | ret e =>
              dsimp only at h
              split at h
              · rename_i hrep
                cases h
                exact ⟨rfl, Or.inr (Or.inl ⟨e, hget, CryptoExpr.replayCryptoExprSteps_sound E hE e expectedRhs steps hrep⟩)⟩
              · cases h
          | ite c t f =>
              dsimp only at h
              split at h
              · rename_i hrep
                cases h
                exact ⟨rfl, Or.inr (Or.inr ⟨c, t, f, hget, CryptoExpr.replayCryptoExprSteps_sound E hE c expectedRhs steps hrep⟩)⟩
              · cases h
          | _ => cases h
  | inlineCall stmtIdx callee =>
      simp only [GameIr.applyPrhlStep] at h
      split at h
      · cases h
      · cases hi : GameIr.inlineOracleAt g.stmts stmtIdx callee (g.params ++ g.privateState) with
        | none => rw [hi] at h; cases h
        | some newStmts =>
            rw [hi] at h
            cases h
            unfold GameIr.inlineOracleAt at hi
            cases hget : g.stmts[stmtIdx]? with
            | none => rw [hget] at hi; cases hi
            | some st =>
                rw [hget] at hi
                cases st with
                | oracleCall dst oName args =>
                    dsimp only at hi
                    split at hi
                    · rename_i hdisj
                      simp only [Bool.and_eq_true] at hdisj
                      exact ⟨rfl, ⟨dst, oName, args, hget⟩, GameIr.listsDisjoint_sound hdisj.1.2⟩
                    · cases hi
                | _ => cases hi
  | loopUnroll stmtIdx =>
      simp only [GameIr.applyPrhlStep] at h
      cases hget : g.stmts[stmtIdx]? with
      | none => rw [hget] at h; cases h
      | some st =>
          rw [hget] at h
          cases st with
          | loop be bv iv body =>
              dsimp only at h
              split at h
              · rename_i hbv
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hbv
                cases h
                exact ⟨rfl, be, bv, iv, body, hget, hbv.1.1.1.2, hbv.1.1.2⟩
              · cases h
          | _ => cases h
  | branchCollapse stmtIdx =>
      simp only [GameIr.applyPrhlStep] at h
      cases hget : g.stmts[stmtIdx]? with
      | none => rw [hget] at h; cases h
      | some st =>
          rw [hget] at h
          cases st with
          | ite cond t f =>
              dsimp only at h
              split at h
              · rename_i hc1
                cases h
                exact ⟨rfl, cond, t, f, hget, Or.inl (eq_of_beq hc1)⟩
              · split at h
                · rename_i hc0
                  cases h
                  exact ⟨rfl, cond, t, f, hget, Or.inr (Or.inl (eq_of_beq hc0))⟩
                · split at h
                  · rename_i htf
                    cases h
                    exact ⟨rfl, cond, t, f, hget, Or.inr (Or.inr (eq_of_beq htf))⟩
                  · cases h
          | _ => cases h

/-- Multi-step pRHL program-equivalence derivation witness. -/
inductive PrhlChainSound (E : CryptoExpr.CryptoCongruence) :
    GameIr → GameIr → List GameIr.PrhlStep → Prop where
  | nil {gFrom gTo : GameIr} :
      gFrom.params = gTo.params → gFrom.stmts = gTo.stmts →
      PrhlChainSound E gFrom gTo []
  | cons {gFrom gMid gTo : GameIr} {step : GameIr.PrhlStep} {rest : List GameIr.PrhlStep} :
      PrhlStepSound E gFrom gMid step →
      PrhlChainSound E gMid gTo rest →
      PrhlChainSound E gFrom gTo (step :: rest)

/-- Multi-step pRHL program-equivalence soundness (`program_equiv_sound`). -/
theorem program_equiv_sound (E : CryptoExpr.CryptoCongruence)
    (hE : CryptoExpr.CanonicalTableValid E)
    (gFrom gTo : GameIr) (steps : List GameIr.PrhlStep)
    (h : GameIr.replayPrhlSteps gFrom gTo steps = true) :
    PrhlChainSound E gFrom gTo steps := by
  unfold GameIr.replayPrhlSteps at h
  simp only [Bool.and_eq_true] at h
  have hrep := h.2
  clear h
  induction steps generalizing gFrom with
  | nil =>
      simp only [GameIr.replayPrhlStepsList, Bool.and_eq_true] at hrep
      exact PrhlChainSound.nil (eq_of_beq hrep.1.2) (eq_of_beq hrep.2)
  | cons step rest ih =>
      simp only [GameIr.replayPrhlStepsList] at hrep
      cases hstep : GameIr.applyPrhlStep gFrom step with
      | none => rw [hstep] at hrep; cases hrep
      | some gMid =>
          rw [hstep] at hrep
          exact PrhlChainSound.cons
            (program_equiv_step_sound E hE gFrom gMid step hstep)
            (ih gMid hrep)

/-!
## 3. V2 Evidence Soundness Theorems (`bad_event_v2_sound`, `reduction_v2_sound`,
##    `hybrid_lift_v2_sound`, `statistical_v2_sound`, `indiff_v2_sound`)
-/

/-- Identical-until-bad V2 soundness (`bad_event_v2_sound`, genuinely non-vacuous — `R2-LEAN-02`),
    backed directly by `ProofOven.Kernel.prhl_identical_until_bad` and `PrBadProof.checkBound_sound`. -/
theorem bad_event_v2_sound
    (games : List (String × GameIr)) (declaredAssumptions : List String)
    (gFrom gTo : GameIr) (hopLoss : RatBound)
    (badFlag : String) (prBadProof : PrBadProof) (prBadBound : RatBound)
    (h : (HopEvidenceV2.badEventV2 badFlag prBadProof prBadBound).isValidFor
           games declaredAssumptions gFrom gTo hopLoss = true) :
    GameIr.isIdenticalUntilBad gFrom gTo badFlag = true ∧
    (∃ r : NonNegRat, prBadProof.minRat = some r ∧
      RatBound.ofRat r ≤ prBadBound ∧ prBadBound ≤ hopLoss) ∧
    (∀ (μ ν : FinSPMF (Nat × GameEnv)) (E : Nat × GameEnv → Bool),
      let bad : Nat × GameEnv → Bool := fun s => s.2 badFlag != 0
      μ.expect (fun a => if bad a then 0 else if E a then 1 else 0) * ν.denom =
      ν.expect (fun a => if bad a then 0 else if E a then 1 else 0) * μ.denom →
      μ.weight E * ν.denom ≤ ν.weight E * μ.denom + μ.weight bad * ν.denom ∧
      ν.weight E * μ.denom ≤ μ.weight E * ν.denom + ν.weight bad * μ.denom) := by
  simp only [HopEvidenceV2.isValidFor, Bool.and_eq_true] at h
  have hiub : GameIr.isIdenticalUntilBad gFrom gTo badFlag = true := h.1.1.2
  have ⟨r, hr, hle⟩ := PrBadProof.checkBound_sound prBadProof prBadBound h.1.2
  have hloss : prBadBound ≤ hopLoss := RatBound.leBool_sound prBadBound hopLoss h.2
  refine ⟨hiub, ⟨r, hr, hle, hloss⟩, ?_⟩
  intro μ ν E bad hagree
  exact prhl_identical_until_bad μ ν bad E hagree

/-- Non-vacuity witness for `HopEvidenceV2.badEventV2` (`R2-LEAN-02`):
    a concrete guarded bad-event game pair accepted by `HopEvidenceV2.isValidFor`. -/
theorem bad_event_v2_non_vacuous :
    ∃ (gFrom gTo : GameIr) (b : RatBound),
      (HopEvidenceV2.badEventV2 "bad" (.domainGuess 1) b).isValidFor
        [] [] gFrom gTo b = true := by
  let gFrom : GameIr := {
    name := "G_bad_from"
    params := []
    privateState := []
    stmts := [
      .sample "x" (.bits 1),
      .ite (.var "x") [.setFlag "bad", .ret (.const .zero)] [.ret (.const .one)]
    ]
  }
  let gTo : GameIr := {
    name := "G_bad_to"
    params := []
    privateState := []
    stmts := [
      .sample "x" (.bits 1),
      .ite (.var "x") [.setFlag "bad", .ret (.const .one)] [.ret (.const .one)]
    ]
  }
  let b : RatBound := RatBound.ofRat (NonNegRat.mkPos 1 2)
  exact ⟨gFrom, gTo, b, by decide⟩

/-- Computational reduction V2 soundness (`reduction_v2_sound`):
    verifies declared assumption membership, positive advantage factor, loss bound dominance,
    strict private-state isolation of BOTH real and ideal assumption games from `reductionCtx`,
    and full pRHL program-equivalence chains at both endpoints (forward or symmetric reverse). -/
theorem reduction_v2_sound (E : CryptoExpr.CryptoCongruence)
    (hE : CryptoExpr.CanonicalTableValid E)
    (games : List (String × GameIr)) (declaredAssumptions : List String)
    (gFrom gTo : GameIr) (hopLoss : RatBound)
    (assumptionName : String) (reductionCtx : GameIr) (oracleName : String)
    (realSteps idealSteps : List GameIr.PrhlStep)
    (advantageFactor : NonNegRat) (reductionLossTerm : RatBound)
    (customAssumptionGames : Option (GameIr × GameIr))
    (h : (HopEvidenceV2.reductionV2 assumptionName reductionCtx oracleName
           realSteps idealSteps advantageFactor reductionLossTerm
           customAssumptionGames).isValidFor
           games declaredAssumptions gFrom gTo hopLoss = true) :
    assumptionName ∈ declaredAssumptions ∧
    advantageFactor.num > 0 ∧
    reductionLossTerm ≤ hopLoss ∧
    ∃ realAssump idealAssump gRealInlined gIdealInlined,
      resolveAssumptionGames assumptionName customAssumptionGames = some (realAssump, idealAssump) ∧
      (∀ v, v ∈ realAssump.privateState → v ∉ GameIr.gameAllVars reductionCtx) ∧
      (∀ v, v ∈ idealAssump.privateState → v ∉ GameIr.gameAllVars reductionCtx) ∧
      GameIr.inlineAllOracleCalls reductionCtx oracleName realAssump = some gRealInlined ∧
      GameIr.inlineAllOracleCalls reductionCtx oracleName idealAssump = some gIdealInlined ∧
      ((PrhlChainSound E gFrom gRealInlined realSteps ∧
        PrhlChainSound E gIdealInlined gTo idealSteps) ∨
       (PrhlChainSound E gFrom gIdealInlined realSteps ∧
        PrhlChainSound E gRealInlined gTo idealSteps)) := by
  simp only [HopEvidenceV2.isValidFor, Bool.and_eq_true, decide_eq_true_eq] at h
  have hmem : assumptionName ∈ declaredAssumptions :=
    GameIr.mem_of_contains_true_str h.1.1.1.1.1.1.2
  have hpos : advantageFactor.num > 0 := h.1.1.1.1.1.2
  have hloss : reductionLossTerm ≤ hopLoss := RatBound.leBool_sound _ _ h.1.1.2
  have hbody := h.2
  cases hres : resolveAssumptionGames assumptionName customAssumptionGames with
  | none => rw [hres] at hbody; cases hbody
  | some pair =>
      rcases pair with ⟨realAssump, idealAssump⟩
      rw [hres] at hbody
      simp only [Bool.and_eq_true] at hbody
      have hdisjR := GameIr.listsDisjoint_sound hbody.1.1
      have hdisjI := GameIr.listsDisjoint_sound hbody.1.2
      have hinl := hbody.2
      cases hr : GameIr.inlineAllOracleCalls reductionCtx oracleName realAssump with
      | none => rw [hr] at hinl; cases hinl
      | some gRealInlined =>
          cases hi : GameIr.inlineAllOracleCalls reductionCtx oracleName idealAssump with
          | none => rw [hr, hi] at hinl; cases hinl
          | some gIdealInlined =>
              rw [hr, hi] at hinl
              simp only [Bool.or_eq_true, Bool.and_eq_true] at hinl
              refine ⟨hmem, hpos, hloss, realAssump, idealAssump, gRealInlined, gIdealInlined,
                rfl, hdisjR, hdisjI, hr, hi, ?_⟩
              rcases hinl with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨program_equiv_sound E hE gFrom gRealInlined realSteps h1,
                              program_equiv_sound E hE gIdealInlined gTo idealSteps h2⟩
              · exact Or.inr ⟨program_equiv_sound E hE gFrom gIdealInlined realSteps h1,
                              program_equiv_sound E hE gRealInlined gTo idealSteps h2⟩

/-- Hybrid-lift V2 soundness (`hybrid_lift_v2_sound`):
    verifies `hybridCount > 0`, `gFrom ≡ H(0)`, `H(N) ≡ gTo`, triangle-inequality accumulation
    `iterAddRatBound N stepLoss ≤ scaleRatBound N stepLoss ≤ hopLoss`, and inductive step
    validity from `H(i)` to `H(i + 1)`. -/
theorem hybrid_lift_v2_sound (E : CryptoExpr.CryptoCongruence)
    (hE : CryptoExpr.CanonicalTableValid E)
    (games : List (String × GameIr)) (declaredAssumptions : List String)
    (gFrom gTo : GameIr) (hopLoss : RatBound)
    (indexVar : String) (hybridCount : Nat) (template : GameIr)
    (startSteps endSteps : List GameIr.PrhlStep)
    (stepLoss : RatBound) (stepEvidence : HopEvidenceV2)
    (h : (HopEvidenceV2.hybridLiftV2 indexVar hybridCount template startSteps endSteps
           stepLoss stepEvidence).isValidFor
           games declaredAssumptions gFrom gTo hopLoss = true) :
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
    hybridCount > 0 ∧
    PrhlChainSound E gFrom h0 startSteps ∧
    PrhlChainSound E hN gTo endSteps ∧
    iterAddRatBound hybridCount stepLoss ≤ hopLoss ∧
    scaleRatBound hybridCount stepLoss ≤ hopLoss ∧
    (stepEvidence.isValidFor games declaredAssumptions template hNextNat1 stepLoss = true ∨
     stepEvidence.isValidFor games declaredAssumptions template hNextOne stepLoss = true) := by
  simp only [HopEvidenceV2.isValidFor, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have hscale : scaleRatBound hybridCount stepLoss ≤ hopLoss :=
    RatBound.leBool_sound _ _ h.1.2
  have hiter : iterAddRatBound hybridCount stepLoss ≤ hopLoss :=
    RatBound.le_trans (iterAddRatBound_le_scale hybridCount stepLoss) hscale
  exact ⟨h.1.1.1.1.1.1.2,
    program_equiv_sound E hE _ _ startSteps h.1.1.1.2,
    program_equiv_sound E hE _ _ endSteps h.1.1.2,
    hiter, hscale, h.2⟩

/-- Statistical / information-theoretic V2 hop soundness (`statistical_v2_sound`). -/
theorem statistical_v2_sound (E : CryptoExpr.CryptoCongruence)
    (hE : CryptoExpr.CanonicalTableValid E)
    (games : List (String × GameIr)) (declaredAssumptions : List String)
    (gFrom gTo : GameIr) (hopLoss : RatBound)
    (rule : StatRuleV2) (distanceBound : RatBound)
    (h : (HopEvidenceV2.statisticalV2 rule distanceBound).isValidFor
           games declaredAssumptions gFrom gTo hopLoss = true) :
    rule.check gFrom gTo distanceBound = true ∧
    distanceBound ≤ hopLoss ∧
    (∀ steps, rule = .uniformBijection steps → PrhlChainSound E gFrom gTo steps) := by
  simp only [HopEvidenceV2.isValidFor, Bool.and_eq_true] at h
  refine ⟨h.1, RatBound.leBool_sound _ _ h.2, ?_⟩
  intro steps hrule
  subst hrule
  have hc := h.1
  simp only [StatRuleV2.check, Bool.and_eq_true] at hc
  exact program_equiv_sound E hE gFrom gTo steps hc.1

/-- Operational denotational soundness over `GameIr.evalGame` (`R2-LEAN-05`):
    if `replayPrhlSteps gFrom gTo [] = true`, then `gFrom` and `gTo` induce the exact
    same `FinSPMF` distribution under `GameIr.evalGame` for EVERY fuel, oracle semantics,
    and initial environment. -/
theorem evalGame_replay_nil_sound (gFrom gTo : GameIr)
    (h : GameIr.replayPrhlSteps gFrom gTo [] = true)
    (fuel : Nat) (sem : OracleSem) (ρ : GameEnv) :
    GameIr.evalGame fuel sem gFrom ρ = GameIr.evalGame fuel sem gTo ρ := by
  unfold GameIr.replayPrhlSteps at h
  simp only [GameIr.replayPrhlStepsList, Bool.and_eq_true] at h
  have hstmts : gFrom.stmts = gTo.stmts := eq_of_beq h.2.2
  unfold GameIr.evalGame
  rw [hstmts]

/-- Operational denotational soundness of `branchCollapse` on `ite (const .one) t f`
    directly over `GameIr.evalGame` (`R2-LEAN-05`). -/
theorem evalGame_ite_const_one_sound (fuel : Nat) (sem : OracleSem)
    (t f : List GameStmt) (ρ : GameEnv)
    (h1 : sem.evalCrypto (.const .one) ρ != 0) :
    GameIr.evalStmt (fuel + 1) sem (.ite (.const .one) t f) ρ =
    GameIr.evalStmtsOpt fuel sem t ρ := by
  simp [GameIr.evalStmt, h1]

/-- Operational denotational soundness of `branchCollapse` on identical branches
    `ite c t t` directly over `GameIr.evalGame` (`R2-LEAN-05`). -/
theorem evalGame_ite_same_branch_sound (fuel : Nat) (sem : OracleSem)
    (c : CryptoExpr) (t : List GameStmt) (ρ : GameEnv) :
    GameIr.evalStmt (fuel + 1) sem (.ite c t t) ρ =
    GameIr.evalStmtsOpt fuel sem t ρ := by
  simp [GameIr.evalStmt]

/-!
## 4. Top-Level V2 Hop-Chain Soundness (`checkHopChainV2_sound`)
-/

private theorem forall_of_all_hopsV2 {hops : List HopProofV2} {p : HopProofV2 → Bool}
    (h : hops.all p = true) : ∀ hp, hp ∈ hops → p hp = true := by
  induction hops with
  | nil => intro hp hmem; cases hmem
  | cons x xs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      intro hp hmem
      cases hmem with
      | head => exact h.1
      | tail _ htail => exact ih h.2 hp htail

/-- Top-level Phase 10 V2 hop-chain soundness theorem (`checkHopChainV2_sound`):
    whenever `checkHopChainV2 games declaredAssumptions claimStart claimEnd hops claimed = true`:
    1. Exact accumulated hop losses satisfy `sumHopLossesV2 hops ≤ claimed`.
    2. Both `claimStart` and `claimEnd` resolve to concrete `GameIr`s in `games`.
    3. Consecutive hops link continuously (`checkGameContinuityV2 hops = true`).
    4. Every hop resolves both endpoints in `games`, passes full `HopEvidenceV2.isValidFor`,
       and has all reduction assumptions declared in `declaredAssumptions` (with strict
       private-state isolation and verified pRHL endpoint chains). -/
theorem checkHopChainV2_sound (E : CryptoExpr.CryptoCongruence)
    (hE : CryptoExpr.CanonicalTableValid E)
    (games : List (String × GameIr)) (declaredAssumptions : List String)
    (claimStart claimEnd : String) (hops : List HopProofV2) (claimed : RatBound)
    (h : checkHopChainV2 games declaredAssumptions claimStart claimEnd hops claimed = true) :
    sumHopLossesV2 hops ≤ claimed ∧
    (lookupGame games claimStart).isSome = true ∧
    (lookupGame games claimEnd).isSome = true ∧
    checkGameContinuityV2 hops = true ∧
    (∀ hp, hp ∈ hops →
      ∃ gFrom gTo,
        lookupGame games hp.fromGame = some gFrom ∧
        lookupGame games hp.toGame = some gTo ∧
        hp.evidence.isValidFor games declaredAssumptions gFrom gTo hp.loss = true ∧
        hp.evidence.assumptionsDeclared declaredAssumptions = true ∧
        (∀ aName rCtx oName rSteps iSteps advF rLoss cust,
          hp.evidence = .reductionV2 aName rCtx oName rSteps iSteps advF rLoss cust →
            aName ∈ declaredAssumptions ∧
            advF.num > 0 ∧
            rLoss ≤ hp.loss ∧
            ∃ realA idealA gReal gIdeal,
              resolveAssumptionGames aName cust = some (realA, idealA) ∧
              (∀ v, v ∈ realA.privateState → v ∉ GameIr.gameAllVars rCtx) ∧
              (∀ v, v ∈ idealA.privateState → v ∉ GameIr.gameAllVars rCtx) ∧
              ((PrhlChainSound E gFrom gReal rSteps ∧ PrhlChainSound E gIdeal gTo iSteps) ∨
               (PrhlChainSound E gFrom gIdeal rSteps ∧ PrhlChainSound E gReal gTo iSteps)))) := by
  unfold checkHopChainV2 at h
  simp only [Bool.and_eq_true] at h
  have hEnd := h.1.1.1
  have hCont := h.1.1.2
  have hAll := h.1.2
  have hBound := RatBound.leBool_sound (sumHopLossesV2 hops) claimed h.2
  have hStartEnd : (lookupGame games claimStart).isSome = true ∧
      (lookupGame games claimEnd).isSome = true := by
    unfold checkEndpointsV2 at hEnd
    cases hs : lookupGame games claimStart with
    | none => rw [hs] at hEnd; cases hEnd
    | some _ =>
        cases he : lookupGame games claimEnd with
        | none => rw [hs, he] at hEnd; cases hEnd
        | some _ => exact ⟨rfl, rfl⟩
  refine ⟨hBound, hStartEnd.1, hStartEnd.2, hCont, ?_⟩
  intro hp hmem
  have hhop := forall_of_all_hopsV2 hAll hp hmem
  cases hf : lookupGame games hp.fromGame with
  | none => rw [hf] at hhop; cases hhop
  | some gFrom =>
      cases ht : lookupGame games hp.toGame with
      | none => rw [hf, ht] at hhop; cases hhop
      | some gTo =>
          rw [hf, ht] at hhop
          simp only [Bool.and_eq_true] at hhop
          refine ⟨gFrom, gTo, rfl, rfl, hhop.1, hhop.2, ?_⟩
          intro aName rCtx oName rSteps iSteps advF rLoss cust heq
          have hv := hhop.1
          rw [heq] at hv
          have ⟨hdecl, hpos, hrl, realA, idealA, gReal, gIdeal, hres, hdR, hdI, _, _, hpr⟩ :=
            reduction_v2_sound E hE games declaredAssumptions gFrom gTo hp.loss
              aName rCtx oName rSteps iSteps advF rLoss cust hv
          exact ⟨hdecl, hpos, hrl, realA, idealA, gReal, gIdeal, hres, hdR, hdI, hpr⟩

end ProofOven.Metatheory.GameIrSoundness
