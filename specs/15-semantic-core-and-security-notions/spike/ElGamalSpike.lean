/-
  Feasibility spike (not part of the repo): ElGamal IND-CPA ⇐ DDH as a *semantic* theorem.
  - Any cyclic group (abstract interface; the reduction can only use `mul`, never discrete logs).
  - Any adversary: stateful (arbitrary state type `S`) and randomized (uniform coins `r < R`).
  - Probabilities are exact counts over all samples and coins (no truncated domains).
  Pure Lean 4 core, no Mathlib, same toolchain as ProofOven.Kernel.
-/
namespace Spike

/-! ## Finite sums -/

def sumR : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumR n f + f n

theorem sumR_congr {n : Nat} {f g : Nat → Nat} (h : ∀ c, c < n → f c = g c) :
    sumR n f = sumR n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumR n f + f n = sumR n g + g n
    rw [ih (fun c hc => h c (by omega)), h n (by omega)]

theorem sumR_succ_left (n : Nat) (f : Nat → Nat) :
    sumR (n + 1) f = f 0 + sumR n (fun c => f (c + 1)) := by
  induction n with
  | zero => show 0 + f 0 = f 0 + 0; omega
  | succ n ih =>
    show sumR (n + 1) f + f (n + 1) = f 0 + (sumR n (fun c => f (c + 1)) + f (n + 1))
    rw [ih]; omega

theorem sumR_shift1 (q : Nat) (h : Nat → Nat) (hp : h q = h 0) :
    sumR q (fun c => h (c + 1)) = sumR q h := by
  have h1 := sumR_succ_left q h
  have h2 : sumR (q + 1) h = sumR q h + h q := rfl
  omega

/-- Uniform sampling is invariant under translation: Σ_{c<q} h(c+m) = Σ_{c<q} h(c) for q-periodic h. -/
theorem sumR_shift (q : Nat) (h : Nat → Nat) (hper : ∀ x, h (x + q) = h x) :
    ∀ m, sumR q (fun c => h (c + m)) = sumR q h := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : (fun c => h (c + (m + 1))) = (fun c => (fun x => h (x + m)) (c + 1)) := by
      funext c; show h (c + (m + 1)) = h (c + 1 + m); congr 1; omega
    rw [e, sumR_shift1 q (fun x => h (x + m))
          (by show h (q + m) = h (0 + m); rw [Nat.zero_add, Nat.add_comm, hper]), ih]

theorem sumR_add (n : Nat) (f g : Nat → Nat) :
    sumR n (fun c => f c + g c) = sumR n f + sumR n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumR n (fun c => f c + g c) + (f n + g n) = (sumR n f + f n) + (sumR n g + g n)
    rw [ih]; omega

theorem sumR_const (n k : Nat) : sumR n (fun _ => k) = n * k := by
  induction n with
  | zero => show 0 = 0 * k; rw [Nat.zero_mul]
  | succ n ih =>
    show sumR n (fun _ => k) + k = (n + 1) * k
    rw [ih, Nat.add_mul, Nat.one_mul]

/-- Fubini for finite sums (sampling order does not matter). -/
theorem sumR_swap (n m : Nat) (f : Nat → Nat → Nat) :
    sumR n (fun i => sumR m (fun j => f i j)) = sumR m (fun j => sumR n (fun i => f i j)) := by
  induction n with
  | zero => show 0 = sumR m (fun _ => 0); rw [sumR_const, Nat.mul_zero]
  | succ n ih =>
    show sumR n (fun i => sumR m (fun j => f i j)) + sumR m (fun j => f n j) = _
    rw [ih]
    exact (sumR_add m (fun j => sumR n (fun i => f i j)) (fun j => f n j)).symm

/-! ## Abstract cyclic group of order q (exponent map `exp x = g^x`) -/

structure CycGroup where
  G : Type
  q : Nat
  hq : 0 < q
  exp : Nat → G
  mul : G → G → G
  pow : G → Nat → G
  exp_period : ∀ x, exp (x + q) = exp x
  mul_exp : ∀ x y, mul (exp x) (exp y) = exp (x + y)
  pow_exp : ∀ x y, pow (exp x) y = exp (x * y)
  exp_surj : ∀ M : G, ∃ m, exp m = M

/-- Non-vacuity: the interface has models (ℤ_q in exponent form). -/
def finGroup (q : Nat) (hq : 0 < q) : CycGroup where
  G := Fin q
  q := q
  hq := hq
  exp x := ⟨x % q, Nat.mod_lt _ hq⟩
  mul a b := ⟨(a.val + b.val) % q, Nat.mod_lt _ hq⟩
  pow a y := ⟨(a.val * y) % q, Nat.mod_lt _ hq⟩
  exp_period x := Fin.ext (Nat.add_mod_right x q)
  mul_exp x y := Fin.ext (Nat.add_mod x y q).symm
  pow_exp x y := Fin.ext (show (x % q * y) % q = (x * y) % q by
    rw [Nat.mul_mod (x % q) y q, Nat.mod_mod, ← Nat.mul_mod x y q])
  exp_surj M := ⟨M.val, Fin.ext (Nat.mod_eq_of_lt M.isLt)⟩

/-! ## IND-CPA for ElGamal against stateful randomized adversaries -/

structure Adversary (Γ : CycGroup) where
  S : Type                                  -- arbitrary adversary state
  R : Nat                                   -- adversary coins are uniform in [0, R)
  hR : 0 < R
  choose : Γ.G → Nat → Γ.G × Γ.G × S        -- (pk, coins) ↦ (M0, M1, state)
  guess : S → Γ.G → Γ.G → Bool              -- (state, c1, c2) ↦ guess for β

def ind (b : Bool) : Nat := if b then 1 else 0
def bsum (f : Bool → Nat) : Nat := f false + f true

/-- Winning count of the real IND-CPA experiment; total outcomes `q * q * R * 2`. -/
def cpaWins (Γ : CycGroup) (A : Adversary Γ) : Nat :=
  sumR Γ.q fun a => sumR Γ.q fun b => sumR A.R fun r => bsum fun β =>
    ind (A.guess (A.choose (Γ.exp a) r).2.2 (Γ.exp b)
      (Γ.mul (if β then (A.choose (Γ.exp a) r).2.1 else (A.choose (Γ.exp a) r).1)
             (Γ.pow (Γ.exp a) b)) == β)

/-- The DDH distinguisher built from `A`: uses only `mul`. Counts its own coins (r, β); total `R * 2`. -/
def red (Γ : CycGroup) (A : Adversary Γ) (X Y Z : Γ.G) : Nat :=
  sumR A.R fun r => bsum fun β =>
    ind (A.guess (A.choose X r).2.2 Y
      (Γ.mul (if β then (A.choose X r).2.1 else (A.choose X r).1) Z) == β)

/-- DDH real experiment, total `q * q * (R * 2)`. -/
def ddhReal (Γ : CycGroup) (D : Γ.G → Γ.G → Γ.G → Nat) : Nat :=
  sumR Γ.q fun a => sumR Γ.q fun b => D (Γ.exp a) (Γ.exp b) (Γ.exp (a * b))

/-- DDH ideal experiment, total `q * q * q * (R * 2)`. -/
def ddhIdeal (Γ : CycGroup) (D : Γ.G → Γ.G → Γ.G → Nat) : Nat :=
  sumR Γ.q fun a => sumR Γ.q fun b => sumR Γ.q fun c => D (Γ.exp a) (Γ.exp b) (Γ.exp c)

/-- Hop 1 (exact program equivalence): the real IND-CPA game *is* the reduction run on DDH-real. -/
theorem real_eq (Γ : CycGroup) (A : Adversary Γ) : cpaWins Γ A = ddhReal Γ (red Γ A) := by
  simp only [cpaWins, ddhReal, red, Γ.pow_exp]

/-- One-time pad in the group: multiplying a uniform element by any fixed `M` keeps it uniform. -/
theorem shift_mul (Γ : CycGroup) (M : Γ.G) (g : Γ.G → Nat) :
    sumR Γ.q (fun c => g (Γ.mul M (Γ.exp c))) = sumR Γ.q (fun c => g (Γ.exp c)) := by
  obtain ⟨m, rfl⟩ := Γ.exp_surj M
  have e : (fun c => g (Γ.mul (Γ.exp m) (Γ.exp c))) = (fun c => (fun x => g (Γ.exp x)) (c + m)) := by
    funext c; show g (Γ.mul (Γ.exp m) (Γ.exp c)) = g (Γ.exp (c + m))
    rw [Γ.mul_exp, Nat.add_comm]
  rw [e, sumR_shift Γ.q (fun x => g (Γ.exp x))
        (fun x => by show g (Γ.exp (x + Γ.q)) = g (Γ.exp x); rw [Γ.exp_period]) m]

theorem ind_pair (x : Bool) : ind (x == false) + ind (x == true) = 1 := by cases x <;> rfl

theorem per_coin (Γ : CycGroup) (A : Adversary Γ) (X Y : Γ.G) (r : Nat) :
    sumR Γ.q (fun c => bsum fun β =>
      ind (A.guess (A.choose X r).2.2 Y
        (Γ.mul (if β then (A.choose X r).2.1 else (A.choose X r).1) (Γ.exp c)) == β)) = Γ.q := by
  generalize A.choose X r = t
  obtain ⟨M0, M1, st⟩ := t
  show sumR Γ.q (fun c => ind (A.guess st Y (Γ.mul M0 (Γ.exp c)) == false)
                        + ind (A.guess st Y (Γ.mul M1 (Γ.exp c)) == true)) = Γ.q
  have h0 : sumR Γ.q (fun c => ind (A.guess st Y (Γ.mul M0 (Γ.exp c)) == false))
          = sumR Γ.q (fun c => ind (A.guess st Y (Γ.exp c) == false)) :=
    shift_mul Γ M0 (fun G => ind (A.guess st Y G == false))
  have h1 : sumR Γ.q (fun c => ind (A.guess st Y (Γ.mul M1 (Γ.exp c)) == true))
          = sumR Γ.q (fun c => ind (A.guess st Y (Γ.exp c) == true)) :=
    shift_mul Γ M1 (fun G => ind (A.guess st Y G == true))
  have hp : sumR Γ.q (fun c => ind (A.guess st Y (Γ.exp c) == false)
                             + ind (A.guess st Y (Γ.exp c) == true)) = sumR Γ.q (fun _ => 1) :=
    sumR_congr (fun c _ => ind_pair _)
  rw [sumR_add, h0, h1, ← sumR_add, hp, sumR_const, Nat.mul_one]

/-- Hop 2 (statistical, loss 0): on DDH-ideal the reduction outputs 1 with probability exactly 1/2. -/
theorem ideal_half (Γ : CycGroup) (A : Adversary Γ) :
    ddhIdeal Γ (red Γ A) = Γ.q * (Γ.q * (A.R * Γ.q)) := by
  have inner : ∀ a b, sumR Γ.q (fun c => red Γ A (Γ.exp a) (Γ.exp b) (Γ.exp c)) = A.R * Γ.q := by
    intro a b
    unfold red
    rw [sumR_swap, sumR_congr (g := fun _ => Γ.q) (fun r _ => per_coin Γ A (Γ.exp a) (Γ.exp b) r),
        sumR_const]
  simp only [ddhIdeal, inner, sumR_const]

/-!
  Together: Pr[A wins CPA] = Pr[red A ↦ 1 | DDH-real] (same denominator q²·R·2), and
  Pr[red A ↦ 1 | DDH-ideal] = q³·R / (q³·R·2) = 1/2. Hence for EVERY stateful randomized A and
  EVERY cyclic group:  |Pr[A wins] − 1/2| = Adv_DDH(red A)  (a tight reduction).
-/

/-! ## The mutants are genuinely insecure (so a sound tool must never bake them) -/

def G5 : CycGroup := finGroup 5 (by decide)
instance : DecidableEq G5.G := inferInstanceAs (DecidableEq (Fin 5))

/-- An adversary that submits M0 = g^0, M1 = g^1 and guesses β = [c2 = g^1]. -/
def breakAdv : Adversary G5 where
  S := Unit
  R := 1
  hR := by decide
  choose _ _ := (G5.exp 0, G5.exp 1, ())
  guess _ _ c2 := decide (c2 = G5.exp 1)

/-- Mutant 1: the protocol sends c2 = Mβ (mask dropped). -/
def cpaWinsNoMask (Γ : CycGroup) (A : Adversary Γ) : Nat :=
  sumR Γ.q fun _ => sumR Γ.q fun b => sumR A.R fun r => bsum fun β =>
    ind (A.guess (A.choose (Γ.exp 0) r).2.2 (Γ.exp b)
      (if β then (A.choose (Γ.exp 0) r).2.1 else (A.choose (Γ.exp 0) r).1) == β)

/-- 50 wins out of 50: advantage 1/2 (maximal). -/
example : cpaWinsNoMask G5 breakAdv = 50 := by decide

/-- Mutant 2: the secret key `a` is leaked; the adversary decrypts and always wins. -/
def cpaWinsLeakSk : Nat :=
  sumR 5 fun a => sumR 5 fun b => bsum fun β =>
    let m := if β then 1 else 0
    let c1 := b % 5
    let c2 := (m + a * b) % 5
    let dec := (c2 + 5 * 5 - (a * c1) % 5) % 5
    ind (decide (dec = 1) == β)

example : cpaWinsLeakSk = 50 := by decide

/-- Sanity: on the honest scheme over this tiny group the same adversary wins 30/50, and the
    tight reduction reproduces exactly that number on DDH-real; DDH-ideal gives exactly 1/2. -/
example : cpaWins G5 breakAdv = 30 := by decide
example : ddhReal G5 (red G5 breakAdv) = 30 := by decide
example : ddhIdeal G5 (red G5 breakAdv) = 125 := by decide

/-- Mutant 3 (unsound prover rule): "two adversary calls = one call reused". With fresh coins
    for each call, Pr[x = y] = 2/4; reusing one call gives 2/2. They are different games. -/
def coinOut (r : Nat) : Bool := r == 0
example : sumR 2 (fun r1 => sumR 2 (fun r2 => ind (coinOut r1 == coinOut r2))) = 2 := by decide
example : sumR 2 (fun r => ind (coinOut r == coinOut r)) = 2 := by decide

#print axioms real_eq
#print axioms ideal_half

end Spike
