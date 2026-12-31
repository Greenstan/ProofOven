/-
  ProofOven.Kernel.CoreV3Sim
  Spec 15 Slice 3 — Isolated-Simulator Simulation Proofs (Gate G-S3:
  OTP Channel realizing `F_SMT` & Shamir 2-of-3 Passive realizing `F_SecretShare`).

  Deep-embedded simulation-security model with:
  - `SimExpr` AST distinguishing private `honestInput`, declared `leakage`,
    uniform `sampleVar`, constants, modular arithmetic (`modAdd`, `modMul`),
    `pair`, and `wrongSimOp`.
  - Strict simulator isolation predicate `simIsIsolated` with proved theorems
    `simIsIsolated_independent_of_honest` and `simIsIsolated_only_declared_leakage`.
  - Complete passive corruption-case coverage checker `checkCorruptionCoverage`
    (killing `mf05`: missing corruption case).
  - Exact finite-sum bijection / uniform-mask soundness lemmas for both OTP
    (`sumR_otp_mask`) and Shamir linear secret sharing (`sumR_shamir_mask`)
    proved via Kronecker-delta + `sumR_swap` bijection (`sumR_bijection`).
  - End-to-end `SimCertV3`, `checkSimCertV3`, and `checkSimCertV3_sound`.

  Pure core Lean 4 (ZERO Mathlib, ZERO `sorry`, ONLY `[propext, Quot.sound]`).
-/

import ProofOven.Kernel.CoreV3

namespace ProofOven.Kernel.CoreV3Sim

open ProofOven.Kernel.CoreV3

/-! ## 1. Finite-Sum Bijection & Modular Uniform-Mask Lemmas -/

/-- Kronecker delta indicator on `Nat`. -/
def delta (a b : Nat) : Nat :=
  if a == b then 1 else 0

theorem delta_self (a : Nat) : delta a a = 1 := by
  simp [delta]

theorem delta_ne {a b : Nat} (h : a ≠ b) : delta a b = 0 := by
  simp [delta, h]

/-- Exact sifting property of `delta` inside `sumR`. -/
theorem sumR_delta (q y : Nat) (hy : y < q) (F : Nat → Nat) :
    sumR q (fun x => delta x y * F x) = F y := by
  induction q with
  | zero => exact absurd hy (Nat.not_lt_zero y)
  | succ q ih =>
    show sumR q (fun x => delta x y * F x) + delta q y * F q = F y
    by_cases hyq : y = q
    · subst hyq
      have hzero : sumR y (fun x => delta x y * F x) = sumR y (fun _ => 0) := by
        apply sumR_congr
        intro x hx
        have hne : x ≠ y := Nat.ne_of_lt hx
        rw [delta_ne hne, Nat.zero_mul]
      rw [hzero, sumR_const, Nat.mul_zero, Nat.zero_add, delta_self, Nat.one_mul]
    · have hlt : y < q := by omega
      have hne : q ≠ y := Ne.symm hyq
      rw [ih hlt, delta_ne hne, Nat.zero_mul, Nat.add_zero]

/-- Reindexing `sumR q` along any explicit bijection `(f, g)` on `[0, q)`. -/
theorem sumR_bijection (q : Nat) (f g : Nat → Nat)
    (hf_lt : ∀ x, x < q → f x < q)
    (hg_lt : ∀ y, y < q → g y < q)
    (hgf : ∀ x, x < q → g (f x) = x)
    (hfg : ∀ y, y < q → f (g y) = y)
    (F : Nat → Nat) :
    sumR q (fun x => F (f x)) = sumR q F := by
  have h1 : sumR q (fun x => F (f x)) =
      sumR q (fun x => sumR q (fun y => delta y (f x) * F y)) := by
    apply sumR_congr
    intro x hx
    exact (sumR_delta q (f x) (hf_lt x hx) F).symm
  rw [h1, sumR_swap]
  have h2 : sumR q (fun y => sumR q (fun x => delta y (f x) * F y)) =
      sumR q (fun y => sumR q (fun x => delta x (g y) * F y)) := by
    apply sumR_congr
    intro y hy
    apply sumR_congr
    intro x hx
    have hbeq : (y == f x) = (x == g y) := by
      by_cases hxy : y = f x
      · have hgx : x = g y := by rw [hxy, hgf x hx]
        rw [beq_iff_eq.mpr hxy, beq_iff_eq.mpr hgx]
      · have hgx : x ≠ g y := by
          intro hEq
          exact hxy (by rw [hEq, hfg y hy])
        rw [beq_eq_false_iff_ne.mpr hxy, beq_eq_false_iff_ne.mpr hgx]
    simp only [delta, hbeq]
  rw [h2]
  apply sumR_congr
  intro y hy
  exact sumR_delta q (g y) (hg_lt y hy) (fun _ => F y)

/-- OTP uniform-mask lemma: for any modulus `q`, honest secret `s`, and distinguisher `D`,
    `(s + k) % q` for uniform `k ∈ [0, q)` has the exact same distribution as `r % q`. -/
theorem sumR_otp_mask (q s : Nat) (D : Nat → Nat) :
    sumR q (fun k => D ((s + k) % q)) = sumR q (fun r => D (r % q)) := by
  let h : Nat → Nat := fun x => D (x % q)
  have hper : ∀ x, h (x + q) = h x := by
    intro x
    show D ((x + q) % q) = D (x % q)
    rw [Nat.add_mod_right]
  have heq : (fun k => D ((s + k) % q)) = (fun k => h (k + s)) := by
    funext k
    show D ((s + k) % q) = D ((k + s) % q)
    rw [Nat.add_comm]
  rw [heq]
  exact sumR_shift q h hper s

/-- Modular multiplication bijection helper: `(a * i) % q` is a bijection on `[0, q)`
    whenever `(i * invI) % q = 1`. -/
theorem mod_mul_cancel_right {q i invI a : Nat} (ha : a < q) (hinv : (i * invI) % q = 1) :
    ((a * i) % q * invI) % q = a := by
  have h1 : ((a * i) % q * invI) % q = (a * i * invI) % q := by
    rw [Nat.mul_mod ((a * i) % q) invI q, Nat.mod_mod, ← Nat.mul_mod (a * i) invI q]
  rw [h1, Nat.mul_assoc, Nat.mul_mod a (i * invI) q, hinv, Nat.mul_one, Nat.mod_mod,
      Nat.mod_eq_of_lt ha]

theorem mod_mul_cancel_left {q i invI r : Nat} (hr : r < q) (hinv : (i * invI) % q = 1) :
    ((r * invI) % q * i) % q = r := by
  have h1 : ((r * invI) % q * i) % q = (r * invI * i) % q := by
    rw [Nat.mul_mod ((r * invI) % q) i q, Nat.mod_mod, ← Nat.mul_mod (r * invI) i q]
  rw [h1, Nat.mul_assoc, Nat.mul_comm invI i, Nat.mul_mod r (i * invI) q, hinv,
      Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hr]

/-- Shamir linear-mask lemma: for any modulus `q > 0`, party index `i` with modular
    inverse witness `invI` (`(i * invI) % q = 1`), honest secret `s`, and distinguisher `D`,
    `(s + a * i) % q` for uniform `a ∈ [0, q)` has the exact same distribution as `r % q`. -/
theorem sumR_shamir_mask (q i invI s : Nat) (hq : 0 < q) (hinv : (i * invI) % q = 1)
    (D : Nat → Nat) :
    sumR q (fun a => D ((s + a * i) % q)) = sumR q (fun r => D (r % q)) := by
  let f : Nat → Nat := fun a => (a * i) % q
  let g : Nat → Nat := fun r => (r * invI) % q
  let F : Nat → Nat := fun y => D ((s + y) % q)
  have hstep1 : sumR q (fun a => D ((s + a * i) % q)) = sumR q (fun a => F (f a)) := by
    apply sumR_congr
    intro a _
    show D ((s + a * i) % q) = D ((s + (a * i) % q) % q)
    rw [Nat.add_mod_mod]
  have hstep2 : sumR q (fun a => F (f a)) = sumR q F :=
    sumR_bijection q f g
      (fun x _ => Nat.mod_lt _ hq)
      (fun y _ => Nat.mod_lt _ hq)
      (fun x hx => mod_mul_cancel_right hx hinv)
      (fun y hy => mod_mul_cancel_left hy hinv)
      F
  rw [hstep1, hstep2]
  exact sumR_otp_mask q s D

/-! ## 2. Deep-Embedded Simulation AST (`SimExpr`) & Denotational Semantics -/

/-- Deep-embedded expression language for real-protocol views and ideal-world
    simulator views. `honestInput` is strictly forbidden inside simulators. -/
inductive SimExpr where
  | honestInput (party : String)
  | leakage (name : String)
  | sampleVar (name : String)
  | constNat (v : Nat)
  | modAdd (a b : SimExpr)
  | modMul (a b : SimExpr)
  | pair (a b : SimExpr)
  | wrongSimOp (tag : String)
  deriving Repr, DecidableEq

/-- Denotational values produced by `evalSimExpr`. -/
inductive SimVal where
  | vNat (n : Nat)
  | vPair (a b : SimVal)
  | vErr
  deriving Repr, DecidableEq

abbrev HonestEnv := String → Nat
abbrev LeakEnv := String → Nat
abbrev SampleEnv := String → Nat

def emptySampleEnv : SampleEnv := fun _ => 0

def sampSet (env : SampleEnv) (k : String) (v : Nat) : SampleEnv :=
  fun x => if x == k then v else env x

theorem sampSet_eq (env : SampleEnv) (k : String) (v : Nat) :
    sampSet env k v k = v := by
  simp [sampSet]

theorem sampSet_ne (env : SampleEnv) (k x : String) (v : Nat) (h : x ≠ k) :
    sampSet env k v x = env x := by
  simp [sampSet, h]

/-- Exact modular evaluation of `SimExpr` over `ℤ_q`. -/
def evalSimExpr (q : Nat) (honest : HonestEnv) (leak : LeakEnv) (samp : SampleEnv) :
    SimExpr → SimVal
  | .honestInput p => .vNat (honest p % q)
  | .leakage name => .vNat (leak name % q)
  | .sampleVar name => .vNat (samp name % q)
  | .constNat v => .vNat (v % q)
  | .modAdd a b =>
    match evalSimExpr q honest leak samp a, evalSimExpr q honest leak samp b with
    | .vNat x, .vNat y => .vNat ((x + y) % q)
    | _, _ => .vErr
  | .modMul a b =>
    match evalSimExpr q honest leak samp a, evalSimExpr q honest leak samp b with
    | .vNat x, .vNat y => .vNat ((x * y) % q)
    | _, _ => .vErr
  | .pair a b =>
    .vPair (evalSimExpr q honest leak samp a) (evalSimExpr q honest leak samp b)
  | .wrongSimOp _ => .vErr

/-! ## 3. Strict Simulator Isolation Predicate & Soundness Theorems -/

/-- Strict simulator isolation predicate:
    - Returns `false` if `e` contains ANY `honestInput _`,
    - Returns `false` if `e` contains ANY `leakage name` not in `allowedLeakage`,
    - Returns `false` if `e` contains `wrongSimOp _`. -/
def simIsIsolated (allowedLeakage : List String) : SimExpr → Bool
  | .honestInput _ => false
  | .leakage name => memStr name allowedLeakage
  | .sampleVar _ => true
  | .constNat _ => true
  | .modAdd a b => simIsIsolated allowedLeakage a && simIsIsolated allowedLeakage b
  | .modMul a b => simIsIsolated allowedLeakage a && simIsIsolated allowedLeakage b
  | .pair a b => simIsIsolated allowedLeakage a && simIsIsolated allowedLeakage b
  | .wrongSimOp _ => false

/-- An isolated simulator expression evaluates identically for ALL honest secrets `s1, s2`. -/
theorem simIsIsolated_independent_of_honest (allowed : List String) (e : SimExpr)
    (h : simIsIsolated allowed e = true) (q : Nat) (s1 s2 : HonestEnv)
    (leak : LeakEnv) (samp : SampleEnv) :
    evalSimExpr q s1 leak samp e = evalSimExpr q s2 leak samp e := by
  induction e with
  | honestInput _ => simp [simIsIsolated] at h
  | leakage _ => rfl
  | sampleVar _ => rfl
  | constNat _ => rfl
  | modAdd a b iha ihb =>
    simp only [simIsIsolated, Bool.and_eq_true] at h
    simp only [evalSimExpr, iha h.1, ihb h.2]
  | modMul a b iha ihb =>
    simp only [simIsIsolated, Bool.and_eq_true] at h
    simp only [evalSimExpr, iha h.1, ihb h.2]
  | pair a b iha ihb =>
    simp only [simIsIsolated, Bool.and_eq_true] at h
    simp only [evalSimExpr, iha h.1, ihb h.2]
  | wrongSimOp _ => simp [simIsIsolated] at h

/-- An isolated simulator expression depends ONLY on leakage values in `allowed`. -/
theorem simIsIsolated_only_declared_leakage (allowed : List String) (e : SimExpr)
    (h : simIsIsolated allowed e = true) (q : Nat) (honest : HonestEnv)
    (l1 l2 : LeakEnv) (hl : ∀ name, memStr name allowed = true → l1 name = l2 name)
    (samp : SampleEnv) :
    evalSimExpr q honest l1 samp e = evalSimExpr q honest l2 samp e := by
  induction e with
  | honestInput _ => simp [simIsIsolated] at h
  | leakage name =>
    simp only [simIsIsolated] at h
    simp only [evalSimExpr, hl name h]
  | sampleVar _ => rfl
  | constNat _ => rfl
  | modAdd a b iha ihb =>
    simp only [simIsIsolated, Bool.and_eq_true] at h
    simp only [evalSimExpr, iha h.1, ihb h.2]
  | modMul a b iha ihb =>
    simp only [simIsIsolated, Bool.and_eq_true] at h
    simp only [evalSimExpr, iha h.1, ihb h.2]
  | pair a b iha ihb =>
    simp only [simIsIsolated, Bool.and_eq_true] at h
    simp only [evalSimExpr, iha h.1, ihb h.2]
  | wrongSimOp _ => simp [simIsIsolated] at h

/-- Checks whether a `SimExpr` references sample variable `v`. -/
def simExprHasSampleVar (v : String) : SimExpr → Bool
  | .honestInput _ => false
  | .leakage _ => false
  | .sampleVar name => name == v
  | .constNat _ => false
  | .modAdd a b => simExprHasSampleVar v a || simExprHasSampleVar v b
  | .modMul a b => simExprHasSampleVar v a || simExprHasSampleVar v b
  | .pair a b => simExprHasSampleVar v a || simExprHasSampleVar v b
  | .wrongSimOp _ => false

theorem evalSimExpr_sampSet_unused (q : Nat) (honest : HonestEnv) (leak : LeakEnv)
    (samp : SampleEnv) (v : String) (x : Nat) (e : SimExpr)
    (h : simExprHasSampleVar v e = false) :
    evalSimExpr q honest leak (sampSet samp v x) e = evalSimExpr q honest leak samp e := by
  induction e with
  | honestInput _ => rfl
  | leakage _ => rfl
  | sampleVar name =>
    simp only [simExprHasSampleVar, beq_eq_false_iff_ne] at h
    simp only [evalSimExpr, sampSet_ne samp v name x h]
  | constNat _ => rfl
  | modAdd a b iha ihb =>
    simp only [simExprHasSampleVar, Bool.or_eq_false_iff] at h
    simp only [evalSimExpr, iha h.1, ihb h.2]
  | modMul a b iha ihb =>
    simp only [simExprHasSampleVar, Bool.or_eq_false_iff] at h
    simp only [evalSimExpr, iha h.1, ihb h.2]
  | pair a b iha ihb =>
    simp only [simExprHasSampleVar, Bool.or_eq_false_iff] at h
    simp only [evalSimExpr, iha h.1, ihb h.2]
  | wrongSimOp _ => rfl

/-! ## 4. Verified Simulation Proof Steps (`SimStepV3`) -/

/-- Machine-checkable simulation-equivalence step proving exact distributional
    equality between a real-world view and an isolated simulator view. -/
inductive SimStepV3 where
  | otpUniformMask (honestParty : String)
  | shamirLinearMask (honestParty : String) (partyIdx invIdx : Nat)
  | pairLeft (step : SimStepV3)
  | pairRight (step : SimStepV3)
  deriving Repr, DecidableEq

/-- Decidable verification of a `SimStepV3` relating `realView` (sampled via `realVar`)
    to `simView` (sampled via `simVar`) over `ℤ_q`. -/
def checkSimStepV3 (q : Nat) (realVar simVar : String)
    (realView simView : SimExpr) : SimStepV3 → Bool
  | .otpUniformMask p =>
    decide (0 < q) &&
    (realView == .modAdd (.honestInput p) (.sampleVar realVar) ||
     realView == .modAdd (.sampleVar realVar) (.honestInput p)) &&
    (simView == .sampleVar simVar)
  | .shamirLinearMask p idx invIdx =>
    decide (0 < q) &&
    decide (0 < idx) &&
    decide (idx < q) &&
    ((idx * invIdx) % q == 1) &&
    (realView == .modAdd (.honestInput p) (.modMul (.sampleVar realVar) (.constNat idx)) ||
     realView == .modAdd (.honestInput p) (.modMul (.constNat idx) (.sampleVar realVar)) ||
     realView == .modAdd (.modMul (.sampleVar realVar) (.constNat idx)) (.honestInput p) ||
     realView == .modAdd (.modMul (.constNat idx) (.sampleVar realVar)) (.honestInput p)) &&
    (simView == .sampleVar simVar)
  | .pairLeft inner =>
    match realView, simView with
    | .pair ra rb, .pair sa sb =>
      (rb == sb) &&
      (!simExprHasSampleVar realVar rb) &&
      (!simExprHasSampleVar simVar sb) &&
      checkSimStepV3 q realVar simVar ra sa inner
    | _, _ => false
  | .pairRight inner =>
    match realView, simView with
    | .pair ra rb, .pair sa sb =>
      (ra == sa) &&
      (!simExprHasSampleVar realVar ra) &&
      (!simExprHasSampleVar simVar sa) &&
      checkSimStepV3 q realVar simVar rb sb inner
    | _, _ => false

/-- Soundness of `checkSimStepV3`: every accepted step implies exact distributional
    indistinguishability for ALL honest secrets, leakage environments, base tapes,
    and unbounded distinguishers `D : SimVal → Nat`. -/
theorem checkSimStepV3_sound (q : Nat) (realVar simVar : String)
    (realView simView : SimExpr) (step : SimStepV3)
    (h : checkSimStepV3 q realVar simVar realView simView step = true) :
    ∀ (honest : HonestEnv) (leak : LeakEnv) (base : SampleEnv) (D : SimVal → Nat),
      sumR q (fun x =>
        D (evalSimExpr q honest leak (sampSet base realVar x) realView)) =
      sumR q (fun r =>
        D (evalSimExpr q honest leak (sampSet base simVar r) simView)) := by
  induction step generalizing realView simView with
  | otpUniformMask p =>
    simp only [checkSimStepV3, Bool.and_eq_true, Bool.or_eq_true,
               decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨_, hreal⟩, hsim⟩
    subst hsim
    intro honest leak base D
    have hsim_eval : (fun r => D (evalSimExpr q honest leak (sampSet base simVar r) (.sampleVar simVar))) =
        (fun r => D (.vNat (r % q))) := by
      funext r
      simp [evalSimExpr, sampSet_eq]
    rw [hsim_eval]
    rcases hreal with rfl | rfl
    · have hreal_eval :
          (fun x => D (evalSimExpr q honest leak (sampSet base realVar x)
            (.modAdd (.honestInput p) (.sampleVar realVar)))) =
          (fun x => D (.vNat ((honest p + x) % q))) := by
        funext x
        simp only [evalSimExpr, sampSet_eq, ← Nat.add_mod]
      rw [hreal_eval]
      exact sumR_otp_mask q (honest p) (fun v => D (.vNat v))
    · have hreal_eval :
          (fun x => D (evalSimExpr q honest leak (sampSet base realVar x)
            (.modAdd (.sampleVar realVar) (.honestInput p)))) =
          (fun x => D (.vNat ((honest p + x) % q))) := by
        funext x
        simp only [evalSimExpr, sampSet_eq, ← Nat.add_mod, Nat.add_comm]
      rw [hreal_eval]
      exact sumR_otp_mask q (honest p) (fun v => D (.vNat v))
  | shamirLinearMask p idx invIdx =>
    simp only [checkSimStepV3, Bool.and_eq_true, Bool.or_eq_true,
               decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hq, _⟩, _⟩, hinv⟩, hreal⟩, hsim⟩
    subst hsim
    intro honest leak base D
    have hsim_eval : (fun r => D (evalSimExpr q honest leak (sampSet base simVar r) (.sampleVar simVar))) =
        (fun r => D (.vNat (r % q))) := by
      funext r
      simp [evalSimExpr, sampSet_eq]
    rw [hsim_eval]
    have hmod_helper : ∀ x,
        ((honest p % q + (x % q * (idx % q)) % q) % q) = (honest p + x * idx) % q := by
      intro x
      rw [← Nat.mul_mod x idx q, Nat.add_mod_mod, Nat.mod_add_mod]
    rcases hreal with ((rfl | rfl) | rfl) | rfl
    · have hreal_eval :
          (fun x => D (evalSimExpr q honest leak (sampSet base realVar x)
            (.modAdd (.honestInput p) (.modMul (.sampleVar realVar) (.constNat idx))))) =
          (fun x => D (.vNat ((honest p + x * idx) % q))) := by
        funext x
        simp only [evalSimExpr, sampSet_eq, hmod_helper]
      rw [hreal_eval]
      exact sumR_shamir_mask q idx invIdx (honest p) hq hinv (fun v => D (.vNat v))
    · have hreal_eval :
          (fun x => D (evalSimExpr q honest leak (sampSet base realVar x)
            (.modAdd (.honestInput p) (.modMul (.constNat idx) (.sampleVar realVar))))) =
          (fun x => D (.vNat ((honest p + x * idx) % q))) := by
        funext x
        simp only [evalSimExpr, sampSet_eq]
        rw [Nat.mul_comm (idx % q) (x % q), hmod_helper]
      rw [hreal_eval]
      exact sumR_shamir_mask q idx invIdx (honest p) hq hinv (fun v => D (.vNat v))
    · have hreal_eval :
          (fun x => D (evalSimExpr q honest leak (sampSet base realVar x)
            (.modAdd (.modMul (.sampleVar realVar) (.constNat idx)) (.honestInput p)))) =
          (fun x => D (.vNat ((honest p + x * idx) % q))) := by
        funext x
        simp only [evalSimExpr, sampSet_eq]
        rw [Nat.add_comm ((x % q * (idx % q)) % q) (honest p % q), hmod_helper]
      rw [hreal_eval]
      exact sumR_shamir_mask q idx invIdx (honest p) hq hinv (fun v => D (.vNat v))
    · have hreal_eval :
          (fun x => D (evalSimExpr q honest leak (sampSet base realVar x)
            (.modAdd (.modMul (.constNat idx) (.sampleVar realVar)) (.honestInput p)))) =
          (fun x => D (.vNat ((honest p + x * idx) % q))) := by
        funext x
        simp only [evalSimExpr, sampSet_eq]
        rw [Nat.mul_comm (idx % q) (x % q),
            Nat.add_comm ((x % q * (idx % q)) % q) (honest p % q), hmod_helper]
      rw [hreal_eval]
      exact sumR_shamir_mask q idx invIdx (honest p) hq hinv (fun v => D (.vNat v))
  | pairLeft inner ih =>
    cases realView <;> cases simView <;> try (simp [checkSimStepV3] at h; done)
    case pair.pair ra rb sa sb =>
      simp only [checkSimStepV3, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      rcases h with ⟨⟨⟨heqb, hnr⟩, hns⟩, hinner⟩
      subst heqb
      intro honest leak base D
      let vb := evalSimExpr q honest leak base rb
      have hreal_eq :
          (fun x => D (evalSimExpr q honest leak (sampSet base realVar x) (.pair ra rb))) =
          (fun x => D (.vPair (evalSimExpr q honest leak (sampSet base realVar x) ra) vb)) := by
        funext x
        simp only [evalSimExpr, evalSimExpr_sampSet_unused q honest leak base realVar x rb hnr]; rfl
      have hsim_eq :
          (fun r => D (evalSimExpr q honest leak (sampSet base simVar r) (.pair sa rb))) =
          (fun r => D (.vPair (evalSimExpr q honest leak (sampSet base simVar r) sa) vb)) := by
        funext r
        simp only [evalSimExpr, evalSimExpr_sampSet_unused q honest leak base simVar r rb hns]; rfl
      rw [hreal_eq, hsim_eq]
      exact ih ra sa hinner honest leak base (fun v => D (.vPair v vb))
  | pairRight inner ih =>
    cases realView <;> cases simView <;> try (simp [checkSimStepV3] at h; done)
    case pair.pair ra rb sa sb =>
      simp only [checkSimStepV3, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      rcases h with ⟨⟨⟨heqa, hnr⟩, hns⟩, hinner⟩
      subst heqa
      intro honest leak base D
      let va := evalSimExpr q honest leak base ra
      have hreal_eq :
          (fun x => D (evalSimExpr q honest leak (sampSet base realVar x) (.pair ra rb))) =
          (fun x => D (.vPair va (evalSimExpr q honest leak (sampSet base realVar x) rb))) := by
        funext x
        simp only [evalSimExpr, evalSimExpr_sampSet_unused q honest leak base realVar x ra hnr]; rfl
      have hsim_eq :
          (fun r => D (evalSimExpr q honest leak (sampSet base simVar r) (.pair ra sb))) =
          (fun r => D (.vPair va (evalSimExpr q honest leak (sampSet base simVar r) sb))) := by
        funext r
        simp only [evalSimExpr, evalSimExpr_sampSet_unused q honest leak base simVar r ra hns]; rfl
      rw [hreal_eq, hsim_eq]
      exact ih rb sb hinner honest leak base (fun v => D (.vPair va v))

/-! ## 5. Passive Corruption-Case Coverage (`checkCorruptionCoverage`) -/

/-- Certificate for a single passive corruption case.
    Optional default fields preserve backward compatibility while enabling:
    - `simModulus`: explicit simulator sampling modulus checked against `cert.modulus` (`AUD-SIM-1`);
    - `realHonestOut` / `idealHonestOut`: honest-party output expressions checked for
      joint `(View_C, Output_honest)` distributional equivalence (`R2-LEAN-04`, `AUD-SIM-2`). -/
structure CorruptionCaseCert where
  caseName : String
  corruptedParties : List Nat
  realSampleVar : String
  simSampleVar : String
  realView : SimExpr
  simView : SimExpr
  step : SimStepV3
  simModulus : Option Nat := none
  realHonestOut : Option SimExpr := none
  idealHonestOut : Option SimExpr := none
  deriving Repr, DecidableEq

/-- Full Slice 3 simulation security certificate (`P realizes F`, `Opus:RT-4-7`). -/
structure SimCertV3 where
  schemaVersion : Nat := 3
  kind : String := "simulation"
  theoremName : String := "sim_realizes"
  protocolName : String
  functionalityName : String
  modulus : Nat
  totalParties : Nat
  threshold : Nat
  declaredLeakage : List String
  cases : List CorruptionCaseCert
  simDigest : String
  deriving Repr, DecidableEq

def partyRangeAux : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, start => start :: partyRangeAux n (start + 1)

/-- Canonical party list `[1, 2, ..., n]`. -/
def partyRange (n : Nat) : List Nat :=
  partyRangeAux n 1

/-- All `k`-element combinations of `xs` preserving ascending order. -/
def combinations : List Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, k + 1 =>
    (combinations xs k).map (fun rest => x :: rest) ++ combinations xs (k + 1)

/-- All required maximal passive corruption sets of size `threshold`
    among `{1, ..., totalParties}` (`R2-LEAN-04`, matching `core_v3_sim.rs`).
    `threshold = 0` yields `[[]]` (passive network eavesdropper, e.g. OTP / `F_SMT`);
    `threshold = 1` with `totalParties = 3` yields `[[1], [2], [3]]` (Shamir 2-of-3). -/
def requiredCorruptionSets (totalParties threshold : Nat) : List (List Nat) :=
  combinations (partyRange totalParties) threshold

def isStrictlySortedInRange (n : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | prev, x :: xs => decide (prev < x) && decide (x ≤ n) && isStrictlySortedInRange n x xs

def memListNat (target : List Nat) : List (List Nat) → Bool
  | [] => false
  | x :: xs => (x == target) || memListNat target xs

theorem memListNat_eq_true_iff (target : List Nat) (xs : List (List Nat)) :
    memListNat target xs = true ↔ target ∈ xs := by
  induction xs with
  | nil => simp [memListNat]
  | cons x xs ih =>
    simp only [memListNat, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]
    exact ⟨fun h => h.elim (fun he => Or.inl he.symm) Or.inr,
           fun h => h.elim (fun he => Or.inl he.symm) Or.inr⟩

def noDupListNat : List (List Nat) → Bool
  | [] => true
  | x :: xs => (!memListNat x xs) && noDupListNat xs

/-- Verifies (`R2-LEAN-04`, `DEEP-KRN-RO1`):
    - `0 < totalParties` and `threshold < totalParties`
      (rejecting all-corrupted `threshold ≥ totalParties`, e.g., 3-of-3 Shamir, while allowing
       `threshold = 0` passive eavesdropper on `F_SMT` and `threshold = 1` on 2-of-3 Shamir);
    - well-formed non-duplicate corruption subsets of size at most `threshold`
      (`corruptedParties.length ≤ threshold`, rejecting 2-of-3 / 3-of-3 over-threshold corruption);
    - complete coverage of every required maximal passive corruption set in
      `requiredCorruptionSets totalParties threshold`. -/
def checkCorruptionCoverage (totalParties threshold : Nat)
    (cases : List CorruptionCaseCert) : Bool :=
  let covered := cases.map (·.corruptedParties)
  decide (0 < totalParties) &&
  decide (threshold < totalParties) &&
  noDupListNat covered &&
  cases.all (fun c =>
    isStrictlySortedInRange totalParties 0 c.corruptedParties &&
    decide (c.corruptedParties.length ≤ threshold)) &&
  (requiredCorruptionSets totalParties threshold).all (fun req => memListNat req covered)

theorem checkCorruptionCoverage_sound (totalParties threshold : Nat)
    (cases : List CorruptionCaseCert)
    (h : checkCorruptionCoverage totalParties threshold cases = true) :
    0 < totalParties ∧
    threshold < totalParties ∧
    (∀ c, c ∈ cases → c.corruptedParties.length ≤ threshold) ∧
    ∀ req, req ∈ requiredCorruptionSets totalParties threshold →
      ∃ c, c ∈ cases ∧ c.corruptedParties = req := by
  simp only [checkCorruptionCoverage, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hpos, hlt⟩, _⟩, hcasesLen⟩, hcov⟩
  refine ⟨hpos, hlt, ?_, ?_⟩
  · intro c hc
    have hcase := (List.all_eq_true.mp hcasesLen) c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcase
    exact hcase.2
  · intro req hreq
    have hmem := (List.all_eq_true.mp hcov) req hreq
    have hin : req ∈ cases.map (·.corruptedParties) :=
      (memListNat_eq_true_iff req (cases.map (·.corruptedParties))).mp hmem
    exact List.mem_map.mp hin

/-! ## 6. Top-Level Certificate Checker (`checkSimCertV3`) & End-to-End Soundness -/

def checkHonestOutputs (realVar simVar : String)
    (realOut idealOut : Option SimExpr) : Bool :=
  match realOut, idealOut with
  | none, none => true
  | some rOut, some iOut =>
      !simExprHasSampleVar realVar rOut &&
      !simExprHasSampleVar simVar iOut &&
      (rOut == iOut)
  | _, _ => false

/-- Single-mask `shamirLinearMask` only proves single-share uniformity, so it is sound
    only when `threshold == 1` and `corruptedParties == [partyIdx]` (`RT-W14-16`). -/
def shamirStepBindingOk (threshold : Nat) (corruptedParties : List Nat) : SimStepV3 → Bool
  | .otpUniformMask _ => true
  | .shamirLinearMask _ idx _ => decide (threshold == 1) && (corruptedParties == [idx])
  | .pairLeft inner => shamirStepBindingOk threshold corruptedParties inner
  | .pairRight inner => shamirStepBindingOk threshold corruptedParties inner

def checkCaseCert (q : Nat) (threshold : Nat) (declaredLeakage : List String)
    (c : CorruptionCaseCert) : Bool :=
  (!isBlankStr c.caseName) &&
  (!isBlankStr c.realSampleVar) &&
  (!isBlankStr c.simSampleVar) &&
  decide (c.corruptedParties.length ≤ threshold) &&
  (match c.simModulus with | none => true | some sm => sm == q) &&
  checkHonestOutputs c.realSampleVar c.simSampleVar c.realHonestOut c.idealHonestOut &&
  simIsIsolated declaredLeakage c.simView &&
  shamirStepBindingOk threshold c.corruptedParties c.step &&
  checkSimStepV3 q c.realSampleVar c.simSampleVar c.realView c.simView c.step

/-- Decidable top-level verifier for Slice 3 simulation security certificates (`SimCertV3`,
    `R2-LEAN-04`, `AUD-SIM-1/2`, `DEEP-KRN-RO1`, `Opus:RT-4-7`):
    rejects wrong `schemaVersion`/`kind`, blank metadata, `modulus ≤ 1`,
    `threshold ≥ totalParties`, `corruptedParties.length > threshold`,
    mismatched `simModulus`, and mismatched honest outputs. -/
def checkSimCertV3 (cert : SimCertV3) : Bool :=
  (cert.schemaVersion == 3) &&
  (cert.kind == "simulation") &&
  (!isBlankStr cert.theoremName) &&
  decide (1 < cert.modulus) &&
  (!isBlankStr cert.protocolName) &&
  (!isBlankStr cert.functionalityName) &&
  (!isBlankStr cert.simDigest) &&
  checkCorruptionCoverage cert.totalParties cert.threshold cert.cases &&
  cert.cases.all (checkCaseCert cert.modulus cert.threshold cert.declaredLeakage)

/-- Full semantic simulation-security proposition guaranteed by `checkSimCertV3_sound`,
    including strict threshold/modulus invariants and joint `(View_C, Output_honest)`
    distributional equivalence (`R2-LEAN-04`, `AUD-SIM-2`). -/
def SimCertHolds (cert : SimCertV3) : Prop :=
  1 < cert.modulus ∧
  0 < cert.totalParties ∧
  cert.threshold < cert.totalParties ∧
  (∀ req, req ∈ requiredCorruptionSets cert.totalParties cert.threshold →
    ∃ c, c ∈ cert.cases ∧ c.corruptedParties = req) ∧
  (∀ c, c ∈ cert.cases →
    c.corruptedParties.length ≤ cert.threshold ∧
    shamirStepBindingOk cert.threshold c.corruptedParties c.step = true ∧
    (∀ sm, c.simModulus = some sm → sm = cert.modulus) ∧
    (∀ s1 s2 leak samp,
      evalSimExpr cert.modulus s1 leak samp c.simView =
      evalSimExpr cert.modulus s2 leak samp c.simView) ∧
    (∀ honest l1 l2 samp,
      (∀ name, memStr name cert.declaredLeakage = true → l1 name = l2 name) →
      evalSimExpr cert.modulus honest l1 samp c.simView =
      evalSimExpr cert.modulus honest l2 samp c.simView) ∧
    (∀ honest leak base (D : SimVal × Option SimVal → Nat),
      sumR cert.modulus (fun x =>
        let sampR := sampSet base c.realSampleVar x
        D (evalSimExpr cert.modulus honest leak sampR c.realView,
           c.realHonestOut.map (evalSimExpr cert.modulus honest leak sampR))) =
      sumR cert.modulus (fun r =>
        let sampS := sampSet base c.simSampleVar r
        D (evalSimExpr cert.modulus honest leak sampS c.simView,
           c.idealHonestOut.map (evalSimExpr cert.modulus honest leak sampS)))) ∧
    (∀ honest leak base (D : SimVal → Nat),
      sumR cert.modulus (fun x =>
        D (evalSimExpr cert.modulus honest leak (sampSet base c.realSampleVar x) c.realView)) =
      sumR cert.modulus (fun r =>
        D (evalSimExpr cert.modulus honest leak (sampSet base c.simSampleVar r) c.simView))))

/-- End-to-end soundness theorem for `checkSimCertV3`:
    If `checkSimCertV3 cert = true`, then `SimCertHolds cert`. -/
theorem checkSimCertV3_sound (cert : SimCertV3) (hvalid : checkSimCertV3 cert = true) :
    SimCertHolds cert := by
  simp only [checkSimCertV3, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  rcases hvalid with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hq⟩, _⟩, _⟩, _⟩, hcov⟩, hcases⟩
  obtain ⟨hpos, hlt, _, hallReq⟩ :=
    checkCorruptionCoverage_sound cert.totalParties cert.threshold cert.cases hcov
  refine ⟨hq, hpos, hlt, hallReq, ?_⟩
  intro c hc
  have hcase : checkCaseCert cert.modulus cert.threshold cert.declaredLeakage c = true :=
    (List.all_eq_true.mp hcases) c hc
  simp only [checkCaseCert, Bool.and_eq_true, decide_eq_true_eq] at hcase
  rcases hcase with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hclen⟩, hmod⟩, hout⟩, hiso⟩, hbind⟩, hstep⟩
  have hview := checkSimStepV3_sound cert.modulus c.realSampleVar c.simSampleVar
    c.realView c.simView c.step hstep
  refine ⟨hclen, hbind, ?_, ?_, ?_, ?_, hview⟩
  · intro sm hsm
    rw [hsm] at hmod
    exact eq_of_beq hmod
  · intro s1 s2 leak samp
    exact simIsIsolated_independent_of_honest cert.declaredLeakage c.simView hiso
      cert.modulus s1 s2 leak samp
  · intro honest l1 l2 samp hl
    exact simIsIsolated_only_declared_leakage cert.declaredLeakage c.simView hiso
      cert.modulus honest l1 l2 hl samp
  · intro honest leak base D
    unfold checkHonestOutputs at hout
    cases hr : c.realHonestOut with
    | none =>
        cases hi : c.idealHonestOut with
        | none =>
            exact hview honest leak base (fun v => D (v, none))
        | some _ => rw [hr, hi] at hout; cases hout
    | some rOut =>
        cases hi : c.idealHonestOut with
        | none => rw [hr, hi] at hout; cases hout
        | some iOut =>
            rw [hr, hi] at hout
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hout
            rcases hout with ⟨⟨hnr, hns⟩, heqOut⟩
            subst heqOut
            let outVal := evalSimExpr cert.modulus honest leak base rOut
            have hL :
                (fun x => D (evalSimExpr cert.modulus honest leak (sampSet base c.realSampleVar x) c.realView,
                             some (evalSimExpr cert.modulus honest leak (sampSet base c.realSampleVar x) rOut))) =
                (fun x => D (evalSimExpr cert.modulus honest leak (sampSet base c.realSampleVar x) c.realView,
                             some outVal)) := by
              funext x
              rw [evalSimExpr_sampSet_unused cert.modulus honest leak base c.realSampleVar x rOut hnr]
            have hR :
                (fun r => D (evalSimExpr cert.modulus honest leak (sampSet base c.simSampleVar r) c.simView,
                             some (evalSimExpr cert.modulus honest leak (sampSet base c.simSampleVar r) rOut))) =
                (fun r => D (evalSimExpr cert.modulus honest leak (sampSet base c.simSampleVar r) c.simView,
                             some outVal)) := by
              funext r
              rw [evalSimExpr_sampSet_unused cert.modulus honest leak base c.simSampleVar r rOut hns]
            simp only [Option.map_some']
            rw [hL, hR]
            exact hview honest leak base (fun v => D (v, some outVal))

end ProofOven.Kernel.CoreV3Sim
