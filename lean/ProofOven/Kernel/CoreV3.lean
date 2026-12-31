/-
  ProofOven.Kernel.CoreV3
  Spec 15 Slice 1 — Deep-Embedded Semantic Core (`CoreV3`), Lawful Cyclic Group
  Interface (`CycGroup`), Isolated Stateful Randomized Adversaries (`CoreAdversary`),
  Exact Finite-Sum Denotational Semantics (zero domain truncation), Verified
  Proof Steps (`AlgRule`, `CoreStepV3`), and End-to-End Soundness Theorems
  (`checkEquivSteps_sound`, `checkIdealHalf_sound`, `checkReductionCertV3_sound`).

  Pure core Lean 4 (ZERO Mathlib, ZERO `sorry`, ONLY `[propext, Quot.sound]`).
-/

namespace ProofOven.Kernel.CoreV3

/-! ## 1. Finite Sums & Indicator Helpers -/

/-- Exact finite sum `∑_{c=0}^{n-1} f c` in `Nat` (no domain truncation). -/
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

/-- Uniform sampling is invariant under translation for `q`-periodic functions. -/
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

theorem sumR_mul_left (n k : Nat) (f : Nat → Nat) :
    sumR n (fun c => k * f c) = k * sumR n f := by
  induction n with
  | zero => show 0 = k * 0; rw [Nat.mul_zero]
  | succ n ih =>
    show sumR n (fun c => k * f c) + k * f n = k * (sumR n f + f n)
    rw [ih, Nat.mul_add]

/-- Fubini for finite sums (independent sampling order does not matter). -/
theorem sumR_swap (n m : Nat) (f : Nat → Nat → Nat) :
    sumR n (fun i => sumR m (fun j => f i j)) = sumR m (fun j => sumR n (fun i => f i j)) := by
  induction n with
  | zero => show 0 = sumR m (fun _ => 0); rw [sumR_const, Nat.mul_zero]
  | succ n ih =>
    show sumR n (fun i => sumR m (fun j => f i j)) + sumR m (fun j => f n j) = _
    rw [ih]
    exact (sumR_add m (fun j => sumR n (fun i => f i j)) (fun j => f n j)).symm

def ind (b : Bool) : Nat := if b then 1 else 0
def bsum (f : Bool → Nat) : Nat := f false + f true

theorem ind_pair (x : Bool) : ind (x == false) + ind (x == true) = 1 := by
  cases x <;> rfl

theorem ind_pair_left (x : Bool) : ind (false == x) + ind (true == x) = 1 := by
  cases x <;> rfl

theorem bsum_congr {f g : Bool → Nat} (h : ∀ b, f b = g b) : bsum f = bsum g := by
  show f false + f true = g false + g true
  rw [h false, h true]

theorem sumR_bsum_swap (n : Nat) (f : Nat → Bool → Nat) :
    sumR n (fun i => bsum (fun b => f i b)) = bsum (fun b => sumR n (fun i => f i b)) := by
  exact sumR_add n (fun i => f i false) (fun i => f i true)

theorem bsum_swap (f : Bool → Bool → Nat) :
    bsum (fun a => bsum (fun b => f a b)) = bsum (fun b => bsum (fun a => f a b)) := by
  simp only [bsum]; omega

/-! ## 2. Lawful Cyclic Group Interface (`CycGroup`) -/

/-- Abstract cyclic group of order `q` (exponent map `exp x = g^x`). -/
structure CycGroup where
  G : Type
  q : Nat
  hq : 0 < q
  exp : Nat → G
  mul : G → G → G
  pow : G → Nat → G
  inv : G → G
  eqG : G → G → Bool
  exp_period : ∀ x, exp (x + q) = exp x
  mul_exp : ∀ x y, mul (exp x) (exp y) = exp (x + y)
  pow_exp : ∀ x y, pow (exp x) y = exp (x * y)
  inv_exp : ∀ x, mul (exp x) (inv (exp x)) = exp 0
  mul_comm : ∀ a b, mul a b = mul b a
  exp_surj : ∀ M : G, ∃ m, exp m = M

/-- Non-vacuity witness: additive `ℤ_q` in exponent form satisfies all `CycGroup` laws. -/
def finGroup (q : Nat) (hq : 0 < q) : CycGroup where
  G := Fin q
  q := q
  hq := hq
  exp x := ⟨x % q, Nat.mod_lt _ hq⟩
  mul a b := ⟨(a.val + b.val) % q, Nat.mod_lt _ hq⟩
  pow a y := ⟨(a.val * y) % q, Nat.mod_lt _ hq⟩
  inv a := ⟨(q - a.val) % q, Nat.mod_lt _ hq⟩
  eqG a b := a.val == b.val
  exp_period x := Fin.ext (Nat.add_mod_right x q)
  mul_exp x y := Fin.ext (Nat.add_mod x y q).symm
  pow_exp x y := Fin.ext (show (x % q * y) % q = (x * y) % q by
    rw [Nat.mul_mod (x % q) y q, Nat.mod_mod, ← Nat.mul_mod x y q])
  inv_exp x := Fin.ext (show (x % q + (q - x % q) % q) % q = 0 % q by
    rw [Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt x hq)),
        Nat.mod_self, Nat.zero_mod])
  mul_comm a b := Fin.ext (show (a.val + b.val) % q = (b.val + a.val) % q by
    rw [Nat.add_comm])
  exp_surj M := ⟨M.val, Fin.ext (Nat.mod_eq_of_lt M.isLt)⟩

/-- Trusted concrete group instantiation record (explicit TCB boundary for `refine`). -/
structure TrustedGroupInstance where
  name : String
  orderBits : Nat
  statement : String
  deriving Repr, BEq, DecidableEq

def P256TrustedInstance : TrustedGroupInstance where
  name := "Curve.P256"
  orderBits := 256
  statement := "NIST P-256 prime-order elliptic curve group satisfies CycGroup (PrimeOrderGroup)"

/-- One-time pad in the group: multiplying a uniform element by any fixed `M` keeps it uniform. -/
theorem shift_mul (Γ : CycGroup) (M : Γ.G) (g : Γ.G → Nat) :
    sumR Γ.q (fun c => g (Γ.mul M (Γ.exp c))) = sumR Γ.q (fun c => g (Γ.exp c)) := by
  obtain ⟨m, rfl⟩ := Γ.exp_surj M
  have e : (fun c => g (Γ.mul (Γ.exp m) (Γ.exp c))) = (fun c => (fun x => g (Γ.exp x)) (c + m)) := by
    funext c; show g (Γ.mul (Γ.exp m) (Γ.exp c)) = g (Γ.exp (c + m))
    rw [Γ.mul_exp, Nat.add_comm]
  rw [e, sumR_shift Γ.q (fun x => g (Γ.exp x))
        (fun x => by show g (Γ.exp (x + Γ.q)) = g (Γ.exp x); rw [Γ.exp_period]) m]

/-! ## 3. Deep-Embedded `CoreV3` AST -/

inductive CoreExpr where
  | var (name : String)
  | boolLit (b : Bool)
  | natLit (n : Nat)
  | advInit
  | gGen
  | gExp (s : CoreExpr)
  | gMul (a b : CoreExpr)
  | gPow (base exp : CoreExpr)
  | gInv (a : CoreExpr)
  | natAdd (a b : CoreExpr)
  | natMul (a b : CoreExpr)
  | pair (a b : CoreExpr)
  | fst (e : CoreExpr)
  | snd (e : CoreExpr)
  | ite (cond t e : CoreExpr)
  | eqBool (a b : CoreExpr)
  | eqGroup (a b : CoreExpr)
  | wrongOp (tag : String) (args : List CoreExpr)
  deriving Repr

def coreExprTag : CoreExpr → Nat
  | .var _ => 0
  | .boolLit _ => 1
  | .natLit _ => 2
  | .advInit => 3
  | .gGen => 4
  | .gExp _ => 5
  | .gMul _ _ => 6
  | .gPow _ _ => 7
  | .gInv _ => 8
  | .natAdd _ _ => 9
  | .natMul _ _ => 10
  | .pair _ _ => 11
  | .fst _ => 12
  | .snd _ => 13
  | .ite _ _ _ => 14
  | .eqBool _ _ => 15
  | .eqGroup _ _ => 16
  | .wrongOp _ _ => 17

-- Fast O(N) DecidableEq for nested `List CoreExpr` in `wrongOp` (18 branches total).
mutual
def coreExprDecEq (a b : CoreExpr) : Decidable (a = b) :=
  match a with
  | .var x =>
    if h : coreExprTag b = 0 then
      match b, h with
      | .var y, _ =>
        if hxy : x = y then isTrue (by rw [hxy]) else isFalse (fun he => hxy (by cases he; rfl))
    else isFalse (fun he => h (by rw [← he]; rfl))
  | .boolLit x =>
    if h : coreExprTag b = 1 then
      match b, h with
      | .boolLit y, _ =>
        if hxy : x = y then isTrue (by rw [hxy]) else isFalse (fun he => hxy (by cases he; rfl))
    else isFalse (fun he => h (by rw [← he]; rfl))
  | .natLit x =>
    if h : coreExprTag b = 2 then
      match b, h with
      | .natLit y, _ =>
        if hxy : x = y then isTrue (by rw [hxy]) else isFalse (fun he => hxy (by cases he; rfl))
    else isFalse (fun he => h (by rw [← he]; rfl))
  | .advInit =>
    if h : coreExprTag b = 3 then
      match b, h with | .advInit, _ => isTrue rfl
    else isFalse (fun he => h (by rw [← he]; rfl))
  | .gGen =>
    if h : coreExprTag b = 4 then
      match b, h with | .gGen, _ => isTrue rfl
    else isFalse (fun he => h (by rw [← he]; rfl))
  | .gExp x =>
    if h : coreExprTag b = 5 then
      match b, h with
      | .gExp y, _ =>
        match coreExprDecEq x y with
        | isTrue hxy => isTrue (by rw [hxy])
        | isFalse hxy => isFalse (fun he => hxy (by cases he; rfl))
    else isFalse (fun he => h (by rw [← he]; rfl))
  | .gMul x1 x2 =>
    if h : coreExprTag b = 6 then
      match b, h with
      | .gMul y1 y2, _ =>
        match coreExprDecEq x1 y1, coreExprDecEq x2 y2 with
        | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
        | isFalse h1, _ => isFalse (fun he => h1 (by cases he; rfl))
        | _, isFalse h2 => isFalse (fun he => h2 (by cases he; rfl))
    else isFalse (fun he => h (by rw [← he]; rfl))
  | .gPow x1 x2 =>
    if h : coreExprTag b = 7 then
      match b, h with
      | .gPow y1 y2, _ =>
        match coreExprDecEq x1 y1, coreExprDecEq x2 y2 with
        | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
        | isFalse h1, _ => isFalse (fun he => h1 (by cases he; rfl))
        | _, isFalse h2 => isFalse (fun he => h2 (by cases he; rfl))
    else isFalse (fun he => h (by rw [← he]; rfl))
  | .gInv x =>
    if h : coreExprTag b = 8 then
      match b, h with
      | .gInv y, _ =>
        match coreExprDecEq x y with
        | isTrue hxy => isTrue (by rw [hxy])
        | isFalse hxy => isFalse (fun he => hxy (by cases he; rfl))
    else isFalse (fun he => h (by rw [← he]; rfl))
  | .natAdd x1 x2 =>
    if h : coreExprTag b = 9 then
      match b, h with
      | .natAdd y1 y2, _ =>
        match coreExprDecEq x1 y1, coreExprDecEq x2 y2 with
        | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
        | isFalse h1, _ => isFalse (fun he => h1 (by cases he; rfl))
        | _, isFalse h2 => isFalse (fun he => h2 (by cases he; rfl))
    else isFalse (fun he => h (by rw [← he]; rfl))
  | .natMul x1 x2 =>
    if h : coreExprTag b = 10 then
      match b, h with
      | .natMul y1 y2, _ =>
        match coreExprDecEq x1 y1, coreExprDecEq x2 y2 with
        | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
        | isFalse h1, _ => isFalse (fun he => h1 (by cases he; rfl))
        | _, isFalse h2 => isFalse (fun he => h2 (by cases he; rfl))
    else isFalse (fun he => h (by rw [← he]; rfl))
  | .pair x1 x2 =>
    if h : coreExprTag b = 11 then
      match b, h with
      | .pair y1 y2, _ =>
        match coreExprDecEq x1 y1, coreExprDecEq x2 y2 with
        | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
        | isFalse h1, _ => isFalse (fun he => h1 (by cases he; rfl))
        | _, isFalse h2 => isFalse (fun he => h2 (by cases he; rfl))
    else isFalse (fun he => h (by rw [← he]; rfl))
  | .fst x =>
    if h : coreExprTag b = 12 then
      match b, h with
      | .fst y, _ =>
        match coreExprDecEq x y with
        | isTrue hxy => isTrue (by rw [hxy])
        | isFalse hxy => isFalse (fun he => hxy (by cases he; rfl))
    else isFalse (fun he => h (by rw [← he]; rfl))
  | .snd x =>
    if h : coreExprTag b = 13 then
      match b, h with
      | .snd y, _ =>
        match coreExprDecEq x y with
        | isTrue hxy => isTrue (by rw [hxy])
        | isFalse hxy => isFalse (fun he => hxy (by cases he; rfl))
    else isFalse (fun he => h (by rw [← he]; rfl))
  | .ite c1 t1 e1 =>
    if h : coreExprTag b = 14 then
      match b, h with
      | .ite c2 t2 e2, _ =>
        match coreExprDecEq c1 c2, coreExprDecEq t1 t2, coreExprDecEq e1 e2 with
        | isTrue h1, isTrue h2, isTrue h3 => isTrue (by rw [h1, h2, h3])
        | isFalse h1, _, _ => isFalse (fun he => h1 (by cases he; rfl))
        | _, isFalse h2, _ => isFalse (fun he => h2 (by cases he; rfl))
        | _, _, isFalse h3 => isFalse (fun he => h3 (by cases he; rfl))
    else isFalse (fun he => h (by rw [← he]; rfl))
  | .eqBool x1 x2 =>
    if h : coreExprTag b = 15 then
      match b, h with
      | .eqBool y1 y2, _ =>
        match coreExprDecEq x1 y1, coreExprDecEq x2 y2 with
        | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
        | isFalse h1, _ => isFalse (fun he => h1 (by cases he; rfl))
        | _, isFalse h2 => isFalse (fun he => h2 (by cases he; rfl))
    else isFalse (fun he => h (by rw [← he]; rfl))
  | .eqGroup x1 x2 =>
    if h : coreExprTag b = 16 then
      match b, h with
      | .eqGroup y1 y2, _ =>
        match coreExprDecEq x1 y1, coreExprDecEq x2 y2 with
        | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
        | isFalse h1, _ => isFalse (fun he => h1 (by cases he; rfl))
        | _, isFalse h2 => isFalse (fun he => h2 (by cases he; rfl))
    else isFalse (fun he => h (by rw [← he]; rfl))
  | .wrongOp t1 xs1 =>
    if h : coreExprTag b = 17 then
      match b, h with
      | .wrongOp t2 xs2, _ =>
        if ht : t1 = t2 then
          match coreExprListDecEq xs1 xs2 with
          | isTrue hxs => isTrue (by rw [ht, hxs])
          | isFalse hxs => isFalse (fun he => hxs (by cases he; rfl))
        else isFalse (fun he => ht (by cases he; rfl))
    else isFalse (fun he => h (by rw [← he]; rfl))

def coreExprListDecEq : (xs ys : List CoreExpr) → Decidable (xs = ys)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun h => by cases h)
  | _ :: _, [] => isFalse (fun h => by cases h)
  | x :: xs, y :: ys =>
    match coreExprDecEq x y, coreExprListDecEq xs ys with
    | isTrue hx, isTrue hxs => isTrue (by rw [hx, hxs])
    | isFalse hx, _ => isFalse (fun h => hx (by cases h; rfl))
    | _, isFalse hxs => isFalse (fun h => hxs (by cases h; rfl))
end

instance : DecidableEq CoreExpr := coreExprDecEq

/-- Single-motive induction principle for `CoreExpr` (handles nested `List CoreExpr` cleanly). -/
theorem CoreExpr.ind {P : CoreExpr → Prop}
    (var : ∀ name, P (.var name))
    (boolLit : ∀ b, P (.boolLit b))
    (natLit : ∀ n, P (.natLit n))
    (advInit : P .advInit)
    (gGen : P .gGen)
    (gExp : ∀ s, P s → P (.gExp s))
    (gMul : ∀ a b, P a → P b → P (.gMul a b))
    (gPow : ∀ a b, P a → P b → P (.gPow a b))
    (gInv : ∀ a, P a → P (.gInv a))
    (natAdd : ∀ a b, P a → P b → P (.natAdd a b))
    (natMul : ∀ a b, P a → P b → P (.natMul a b))
    (pair : ∀ a b, P a → P b → P (.pair a b))
    (fst : ∀ e, P e → P (.fst e))
    (snd : ∀ e, P e → P (.snd e))
    (ite : ∀ c t e, P c → P t → P e → P (.ite c t e))
    (eqBool : ∀ a b, P a → P b → P (.eqBool a b))
    (eqGroup : ∀ a b, P a → P b → P (.eqGroup a b))
    (wrongOp : ∀ tag args, P (.wrongOp tag args)) :
    ∀ e, P e
  | .var name => var name
  | .boolLit b => boolLit b
  | .natLit n => natLit n
  | .advInit => advInit
  | .gGen => gGen
  | .gExp s => gExp s (CoreExpr.ind var boolLit natLit advInit gGen gExp gMul gPow gInv natAdd natMul pair fst snd ite eqBool eqGroup wrongOp s)
  | .gMul a b => gMul a b
      (CoreExpr.ind var boolLit natLit advInit gGen gExp gMul gPow gInv natAdd natMul pair fst snd ite eqBool eqGroup wrongOp a)
      (CoreExpr.ind var boolLit natLit advInit gGen gExp gMul gPow gInv natAdd natMul pair fst snd ite eqBool eqGroup wrongOp b)
  | .gPow a b => gPow a b
      (CoreExpr.ind var boolLit natLit advInit gGen gExp gMul gPow gInv natAdd natMul pair fst snd ite eqBool eqGroup wrongOp a)
      (CoreExpr.ind var boolLit natLit advInit gGen gExp gMul gPow gInv natAdd natMul pair fst snd ite eqBool eqGroup wrongOp b)
  | .gInv a => gInv a (CoreExpr.ind var boolLit natLit advInit gGen gExp gMul gPow gInv natAdd natMul pair fst snd ite eqBool eqGroup wrongOp a)
  | .natAdd a b => natAdd a b
      (CoreExpr.ind var boolLit natLit advInit gGen gExp gMul gPow gInv natAdd natMul pair fst snd ite eqBool eqGroup wrongOp a)
      (CoreExpr.ind var boolLit natLit advInit gGen gExp gMul gPow gInv natAdd natMul pair fst snd ite eqBool eqGroup wrongOp b)
  | .natMul a b => natMul a b
      (CoreExpr.ind var boolLit natLit advInit gGen gExp gMul gPow gInv natAdd natMul pair fst snd ite eqBool eqGroup wrongOp a)
      (CoreExpr.ind var boolLit natLit advInit gGen gExp gMul gPow gInv natAdd natMul pair fst snd ite eqBool eqGroup wrongOp b)
  | .pair a b => pair a b
      (CoreExpr.ind var boolLit natLit advInit gGen gExp gMul gPow gInv natAdd natMul pair fst snd ite eqBool eqGroup wrongOp a)
      (CoreExpr.ind var boolLit natLit advInit gGen gExp gMul gPow gInv natAdd natMul pair fst snd ite eqBool eqGroup wrongOp b)
  | .fst e => fst e (CoreExpr.ind var boolLit natLit advInit gGen gExp gMul gPow gInv natAdd natMul pair fst snd ite eqBool eqGroup wrongOp e)
  | .snd e => snd e (CoreExpr.ind var boolLit natLit advInit gGen gExp gMul gPow gInv natAdd natMul pair fst snd ite eqBool eqGroup wrongOp e)
  | .ite c t e => ite c t e
      (CoreExpr.ind var boolLit natLit advInit gGen gExp gMul gPow gInv natAdd natMul pair fst snd ite eqBool eqGroup wrongOp c)
      (CoreExpr.ind var boolLit natLit advInit gGen gExp gMul gPow gInv natAdd natMul pair fst snd ite eqBool eqGroup wrongOp t)
      (CoreExpr.ind var boolLit natLit advInit gGen gExp gMul gPow gInv natAdd natMul pair fst snd ite eqBool eqGroup wrongOp e)
  | .eqBool a b => eqBool a b
      (CoreExpr.ind var boolLit natLit advInit gGen gExp gMul gPow gInv natAdd natMul pair fst snd ite eqBool eqGroup wrongOp a)
      (CoreExpr.ind var boolLit natLit advInit gGen gExp gMul gPow gInv natAdd natMul pair fst snd ite eqBool eqGroup wrongOp b)
  | .eqGroup a b => eqGroup a b
      (CoreExpr.ind var boolLit natLit advInit gGen gExp gMul gPow gInv natAdd natMul pair fst snd ite eqBool eqGroup wrongOp a)
      (CoreExpr.ind var boolLit natLit advInit gGen gExp gMul gPow gInv natAdd natMul pair fst snd ite eqBool eqGroup wrongOp b)
  | .wrongOp tag args => wrongOp tag args

inductive CoreStmt where
  | sampleScalar (var : String)
  | sampleBool (var : String)
  | letBind (var : String) (expr : CoreExpr)
  | advChoose (m0 m1 stOut : String) (stIn arg : CoreExpr)
  | advGuess (out stOut : String) (stIn c1 c2 : CoreExpr)
  | returnBool (expr : CoreExpr)
  deriving Repr, DecidableEq

abbrev CoreProg := List CoreStmt

/-! ## 4. Isolated Stateful Randomized Adversary & Exact Denotational Semantics -/

/-- Isolated stateful randomized adversary: sees only explicit arguments, its own
    state `S`, and fresh uniform coins in `[0, R)`. Never observes game internals. -/
structure CoreAdversary (Γ : CycGroup) where
  S : Type
  R : Nat
  hR : 0 < R
  initState : S
  choose : S → Γ.G → Nat → Γ.G × Γ.G × S
  guess : S → Γ.G → Γ.G → Nat → Bool × S

inductive CoreVal (Γ : CycGroup) (A : CoreAdversary Γ) where
  | vBool (b : Bool)
  | vScalar (n : Nat)
  | vGroup (g : Γ.G)
  | vPair (a b : CoreVal Γ A)
  | vState (s : A.S)
  | vErr

abbrev Env (Γ : CycGroup) (A : CoreAdversary Γ) := String → CoreVal Γ A

def emptyEnv {Γ : CycGroup} {A : CoreAdversary Γ} : Env Γ A := fun _ => .vErr

def envSet {Γ : CycGroup} {A : CoreAdversary Γ}
    (env : Env Γ A) (k : String) (v : CoreVal Γ A) : Env Γ A :=
  fun x => if x == k then v else env x

theorem envSet_eq {Γ : CycGroup} {A : CoreAdversary Γ}
    (env : Env Γ A) (k : String) (v : CoreVal Γ A) :
    envSet env k v k = v := by
  simp [envSet]

theorem envSet_ne {Γ : CycGroup} {A : CoreAdversary Γ}
    (env : Env Γ A) (k x : String) (v : CoreVal Γ A) (h : x ≠ k) :
    envSet env k v x = env x := by
  simp [envSet, h]

theorem envSet_comm {Γ : CycGroup} {A : CoreAdversary Γ}
    (env : Env Γ A) (k1 k2 : String) (v1 v2 : CoreVal Γ A) (h : k1 ≠ k2) :
    envSet (envSet env k1 v1) k2 v2 = envSet (envSet env k2 v2) k1 v1 := by
  funext x
  simp only [envSet]
  by_cases h2 : x = k2
  · subst h2
    have h1 : x ≠ k1 := Ne.symm h
    simp [h1]
  · simp [h2]

theorem envSet_shadow {Γ : CycGroup} {A : CoreAdversary Γ}
    (env : Env Γ A) (k : String) (v1 v2 : CoreVal Γ A) :
    envSet (envSet env k v1) k v2 = envSet env k v2 := by
  funext x
  simp only [envSet]
  by_cases h : x = k <;> simp [h]

def evalExpr (Γ : CycGroup) (A : CoreAdversary Γ) (env : Env Γ A) : CoreExpr → CoreVal Γ A
  | .var name => env name
  | .boolLit b => .vBool b
  | .natLit n => .vScalar n
  | .advInit => .vState A.initState
  | .gGen => .vGroup (Γ.exp 1)
  | .gExp s =>
    match evalExpr Γ A env s with
    | .vScalar n => .vGroup (Γ.exp n)
    | _ => .vErr
  | .gMul a b =>
    match evalExpr Γ A env a, evalExpr Γ A env b with
    | .vGroup x, .vGroup y => .vGroup (Γ.mul x y)
    | _, _ => .vErr
  | .gPow base exp =>
    match evalExpr Γ A env base, evalExpr Γ A env exp with
    | .vGroup x, .vScalar n => .vGroup (Γ.pow x n)
    | _, _ => .vErr
  | .gInv a =>
    match evalExpr Γ A env a with
    | .vGroup x => .vGroup (Γ.inv x)
    | _ => .vErr
  | .natAdd a b =>
    match evalExpr Γ A env a, evalExpr Γ A env b with
    | .vScalar x, .vScalar y => .vScalar (x + y)
    | _, _ => .vErr
  | .natMul a b =>
    match evalExpr Γ A env a, evalExpr Γ A env b with
    | .vScalar x, .vScalar y => .vScalar (x * y)
    | _, _ => .vErr
  | .pair a b => .vPair (evalExpr Γ A env a) (evalExpr Γ A env b)
  | .fst e =>
    match evalExpr Γ A env e with
    | .vPair x _ => x
    | _ => .vErr
  | .snd e =>
    match evalExpr Γ A env e with
    | .vPair _ y => y
    | _ => .vErr
  | .ite c t e =>
    match evalExpr Γ A env c with
    | .vBool true => evalExpr Γ A env t
    | .vBool false => evalExpr Γ A env e
    | _ => .vErr
  | .eqBool a b =>
    match evalExpr Γ A env a, evalExpr Γ A env b with
    | .vBool x, .vBool y => .vBool (x == y)
    | _, _ => .vErr
  | .eqGroup a b =>
    match evalExpr Γ A env a, evalExpr Γ A env b with
    | .vGroup x, .vGroup y => .vBool (Γ.eqG x y)
    | _, _ => .vErr
  | .wrongOp _ _ => .vErr

/-- Exact acceptance count over all uniform scalar/bool samples and adversary coins. -/
def evalProg (Γ : CycGroup) (A : CoreAdversary Γ) (env : Env Γ A) : CoreProg → Nat
  | [] => 0
  | .sampleScalar v :: rest =>
    sumR Γ.q (fun x => evalProg Γ A (envSet env v (.vScalar x)) rest)
  | .sampleBool v :: rest =>
    bsum (fun b => evalProg Γ A (envSet env v (.vBool b)) rest)
  | .letBind v e :: rest =>
    evalProg Γ A (envSet env v (evalExpr Γ A env e)) rest
  | .advChoose m0 m1 stOut stIn arg :: rest =>
    match evalExpr Γ A env stIn, evalExpr Γ A env arg with
    | .vState st, .vGroup g =>
      sumR A.R (fun r =>
        let res := A.choose st g r
        let env1 := envSet env m0 (.vGroup res.1)
        let env2 := envSet env1 m1 (.vGroup res.2.1)
        let env3 := envSet env2 stOut (.vState res.2.2)
        evalProg Γ A env3 rest)
    | _, _ => 0
  | .advGuess out stOut stIn c1 c2 :: rest =>
    match evalExpr Γ A env stIn, evalExpr Γ A env c1, evalExpr Γ A env c2 with
    | .vState st, .vGroup g1, .vGroup g2 =>
      sumR A.R (fun r =>
        let res := A.guess st g1 g2 r
        let env1 := envSet env out (.vBool res.1)
        let env2 := envSet env1 stOut (.vState res.2)
        evalProg Γ A env2 rest)
    | _, _, _ => 0
  | .returnBool e :: _ =>
    match evalExpr Γ A env e with
    | .vBool b => ind b
    | _ => 0

/-- Exact total outcome space size (product of `Γ.q`, `A.R`, and `2`). -/
def totalOutcomes (Γ : CycGroup) (A : CoreAdversary Γ) : CoreProg → Nat
  | [] => 1
  | .sampleScalar _ :: rest => Γ.q * totalOutcomes Γ A rest
  | .sampleBool _ :: rest => 2 * totalOutcomes Γ A rest
  | .letBind _ _ :: rest => totalOutcomes Γ A rest
  | .advChoose _ _ _ _ _ :: rest => A.R * totalOutcomes Γ A rest
  | .advGuess _ _ _ _ _ :: rest => A.R * totalOutcomes Γ A rest
  | .returnBool _ :: _ => 1

/-! ## 5. Free Variables, Substitution, and Congruence Lemmas -/

def memStr (v : String) : List String → Bool
  | [] => false
  | x :: xs => (x == v) || memStr v xs

mutual
def exprHasVar (v : String) : CoreExpr → Bool
  | .var name => name == v
  | .boolLit _ | .natLit _ | .advInit | .gGen => false
  | .gExp s | .gInv s | .fst s | .snd s => exprHasVar v s
  | .gMul a b | .gPow a b | .natAdd a b | .natMul a b
  | .pair a b | .eqBool a b | .eqGroup a b => exprHasVar v a || exprHasVar v b
  | .ite c t e => exprHasVar v c || exprHasVar v t || exprHasVar v e
  | .wrongOp _ args => exprListHasVar v args

def exprListHasVar (v : String) : List CoreExpr → Bool
  | [] => false
  | e :: es => exprHasVar v e || exprListHasVar v es
end

theorem evalExpr_congr (Γ : CycGroup) (A : CoreAdversary Γ)
    (e : CoreExpr) (env1 env2 : Env Γ A)
    (h : ∀ x, exprHasVar x e = true → env1 x = env2 x) :
    evalExpr Γ A env1 e = evalExpr Γ A env2 e := by
  induction e using CoreExpr.ind with
  | var name => exact h name (by simp [exprHasVar])
  | boolLit _ | natLit _ | advInit | gGen | wrongOp _ _ => rfl
  | gExp s ih => simp only [evalExpr]; rw [ih (fun x hx => h x hx)]
  | gInv s ih => simp only [evalExpr]; rw [ih (fun x hx => h x hx)]
  | fst s ih => simp only [evalExpr]; rw [ih (fun x hx => h x hx)]
  | snd s ih => simp only [evalExpr]; rw [ih (fun x hx => h x hx)]
  | gMul a b iha ihb =>
    simp only [evalExpr]
    rw [iha (fun x hx => h x (by simp [exprHasVar, hx])),
        ihb (fun x hx => h x (by simp [exprHasVar, hx]))]
  | gPow a b iha ihb =>
    simp only [evalExpr]
    rw [iha (fun x hx => h x (by simp [exprHasVar, hx])),
        ihb (fun x hx => h x (by simp [exprHasVar, hx]))]
  | natAdd a b iha ihb =>
    simp only [evalExpr]
    rw [iha (fun x hx => h x (by simp [exprHasVar, hx])),
        ihb (fun x hx => h x (by simp [exprHasVar, hx]))]
  | natMul a b iha ihb =>
    simp only [evalExpr]
    rw [iha (fun x hx => h x (by simp [exprHasVar, hx])),
        ihb (fun x hx => h x (by simp [exprHasVar, hx]))]
  | pair a b iha ihb =>
    simp only [evalExpr]
    rw [iha (fun x hx => h x (by simp [exprHasVar, hx])),
        ihb (fun x hx => h x (by simp [exprHasVar, hx]))]
  | eqBool a b iha ihb =>
    simp only [evalExpr]
    rw [iha (fun x hx => h x (by simp [exprHasVar, hx])),
        ihb (fun x hx => h x (by simp [exprHasVar, hx]))]
  | eqGroup a b iha ihb =>
    simp only [evalExpr]
    rw [iha (fun x hx => h x (by simp [exprHasVar, hx])),
        ihb (fun x hx => h x (by simp [exprHasVar, hx]))]
  | ite c t f ihc iht ihf =>
    simp only [evalExpr]
    rw [ihc (fun x hx => h x (by simp [exprHasVar, hx])),
        iht (fun x hx => h x (by simp [exprHasVar, hx])),
        ihf (fun x hx => h x (by simp [exprHasVar, hx]))]

theorem evalExpr_envSet_unused (Γ : CycGroup) (A : CoreAdversary Γ)
    (env : Env Γ A) (v : String) (val : CoreVal Γ A) (e : CoreExpr)
    (h : exprHasVar v e = false) :
    evalExpr Γ A (envSet env v val) e = evalExpr Γ A env e := by
  apply evalExpr_congr
  intro x hx
  have hne : x ≠ v := by
    intro heq; subst heq; rw [h] at hx; cases hx
  exact envSet_ne env v x val hne

mutual
def substExpr (v : String) (repl : CoreExpr) : CoreExpr → CoreExpr
  | .var name => if name == v then repl else .var name
  | .boolLit b => .boolLit b
  | .natLit n => .natLit n
  | .advInit => .advInit
  | .gGen => .gGen
  | .gExp s => .gExp (substExpr v repl s)
  | .gMul a b => .gMul (substExpr v repl a) (substExpr v repl b)
  | .gPow a b => .gPow (substExpr v repl a) (substExpr v repl b)
  | .gInv a => .gInv (substExpr v repl a)
  | .natAdd a b => .natAdd (substExpr v repl a) (substExpr v repl b)
  | .natMul a b => .natMul (substExpr v repl a) (substExpr v repl b)
  | .pair a b => .pair (substExpr v repl a) (substExpr v repl b)
  | .fst e => .fst (substExpr v repl e)
  | .snd e => .snd (substExpr v repl e)
  | .ite c t e => .ite (substExpr v repl c) (substExpr v repl t) (substExpr v repl e)
  | .eqBool a b => .eqBool (substExpr v repl a) (substExpr v repl b)
  | .eqGroup a b => .eqGroup (substExpr v repl a) (substExpr v repl b)
  | .wrongOp tag args => .wrongOp tag (substExprList v repl args)

def substExprList (v : String) (repl : CoreExpr) : List CoreExpr → List CoreExpr
  | [] => []
  | e :: es => substExpr v repl e :: substExprList v repl es
end

theorem evalExpr_subst (Γ : CycGroup) (A : CoreAdversary Γ) (env : Env Γ A)
    (v : String) (repl e : CoreExpr) :
    evalExpr Γ A env (substExpr v repl e) =
    evalExpr Γ A (envSet env v (evalExpr Γ A env repl)) e := by
  induction e using CoreExpr.ind with
  | var name =>
    simp only [substExpr, evalExpr, envSet]
    by_cases h : name = v <;> simp [h, evalExpr]
  | boolLit _ | natLit _ | advInit | gGen | wrongOp _ _ => rfl
  | gExp s ih => simp only [substExpr, evalExpr, ih]
  | gInv s ih => simp only [substExpr, evalExpr, ih]
  | fst s ih => simp only [substExpr, evalExpr, ih]
  | snd s ih => simp only [substExpr, evalExpr, ih]
  | gMul a b iha ihb => simp only [substExpr, evalExpr, iha, ihb]
  | gPow a b iha ihb => simp only [substExpr, evalExpr, iha, ihb]
  | natAdd a b iha ihb => simp only [substExpr, evalExpr, iha, ihb]
  | natMul a b iha ihb => simp only [substExpr, evalExpr, iha, ihb]
  | pair a b iha ihb => simp only [substExpr, evalExpr, iha, ihb]
  | eqBool a b iha ihb => simp only [substExpr, evalExpr, iha, ihb]
  | eqGroup a b iha ihb => simp only [substExpr, evalExpr, iha, ihb]
  | ite c t f ihc iht ihf => simp only [substExpr, evalExpr, ihc, iht, ihf]

def stmtDefs : CoreStmt → List String
  | .sampleScalar v => [v]
  | .sampleBool v => [v]
  | .letBind v _ => [v]
  | .advChoose m0 m1 stOut _ _ => [m0, m1, stOut]
  | .advGuess out stOut _ _ _ => [out, stOut]
  | .returnBool _ => []

def stmtUsesVar (v : String) : CoreStmt → Bool
  | .sampleScalar _ => false
  | .sampleBool _ => false
  | .letBind _ e => exprHasVar v e
  | .advChoose _ _ _ stIn arg => exprHasVar v stIn || exprHasVar v arg
  | .advGuess _ _ stIn c1 c2 => exprHasVar v stIn || exprHasVar v c1 || exprHasVar v c2
  | .returnBool e => exprHasVar v e

def progUsesVar (v : String) : CoreProg → Bool
  | [] => false
  | s :: rest =>
    if stmtUsesVar v s then true
    else if memStr v (stmtDefs s) then false
    else match s with
      | .returnBool _ => false
      | _ => progUsesVar v rest

theorem evalProg_congr (Γ : CycGroup) (A : CoreAdversary Γ)
    (p : CoreProg) (env1 env2 : Env Γ A)
    (h : ∀ x, progUsesVar x p = true → env1 x = env2 x) :
    evalProg Γ A env1 p = evalProg Γ A env2 p := by
  induction p generalizing env1 env2 with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | sampleScalar v =>
      simp only [evalProg]
      apply sumR_congr; intro c _
      apply ih; intro x hx
      by_cases hxv : x = v
      · subst hxv; simp [envSet]
      · simp only [envSet, beq_iff_eq, hxv, ↓reduceIte]
        exact h x (by simp [progUsesVar, stmtUsesVar, stmtDefs, memStr, Ne.symm hxv, hx])
    | sampleBool v =>
      simp only [evalProg]
      apply bsum_congr; intro b
      apply ih; intro x hx
      by_cases hxv : x = v
      · subst hxv; simp [envSet]
      · simp only [envSet, beq_iff_eq, hxv, ↓reduceIte]
        exact h x (by simp [progUsesVar, stmtUsesVar, stmtDefs, memStr, Ne.symm hxv, hx])
    | letBind v e =>
      simp only [evalProg]
      have he : evalExpr Γ A env1 e = evalExpr Γ A env2 e :=
        evalExpr_congr Γ A e env1 env2 (fun x hx => h x (by simp [progUsesVar, stmtUsesVar, hx]))
      rw [he]
      apply ih; intro x hx
      by_cases hxv : x = v
      · subst hxv; simp [envSet]
      · simp only [envSet, beq_iff_eq, hxv, ↓reduceIte]
        apply h x
        simp only [progUsesVar, stmtUsesVar, stmtDefs, memStr, beq_iff_eq, Ne.symm hxv,
                   Bool.or_false, ↓reduceIte]
        by_cases hu : exprHasVar x e = true <;> simp [hu, hx]
    | advChoose m0 m1 stOut stIn arg =>
      simp only [evalProg]
      have hst : evalExpr Γ A env1 stIn = evalExpr Γ A env2 stIn :=
        evalExpr_congr Γ A stIn env1 env2 (fun x hx => h x (by simp [progUsesVar, stmtUsesVar, hx]))
      have harg : evalExpr Γ A env1 arg = evalExpr Γ A env2 arg :=
        evalExpr_congr Γ A arg env1 env2 (fun x hx => h x (by simp [progUsesVar, stmtUsesVar, hx]))
      rw [hst, harg]
      cases evalExpr Γ A env2 stIn <;> cases evalExpr Γ A env2 arg <;> try rfl
      apply sumR_congr; intro r _
      apply ih; intro x hx
      by_cases h3 : x = stOut
      · subst h3; simp [envSet]
      · by_cases h2 : x = m1
        · subst h2; simp [envSet, h3]
        · by_cases h1 : x = m0
          · subst h1; simp [envSet, h2, h3]
          · simp only [envSet, beq_iff_eq, h1, h2, h3, ↓reduceIte]
            apply h x
            have hnm : memStr x [m0, m1, stOut] = false := by
              simp [memStr, Ne.symm h1, Ne.symm h2, Ne.symm h3]
            simp only [progUsesVar, stmtUsesVar, stmtDefs, hnm, Bool.false_eq_true, ↓reduceIte]
            by_cases hu : (exprHasVar x stIn || exprHasVar x arg) = true <;> simp [hu, hx]
    | advGuess out stOut stIn c1 c2 =>
      simp only [evalProg]
      have hst : evalExpr Γ A env1 stIn = evalExpr Γ A env2 stIn :=
        evalExpr_congr Γ A stIn env1 env2 (fun x hx => h x (by simp [progUsesVar, stmtUsesVar, hx]))
      have hc1 : evalExpr Γ A env1 c1 = evalExpr Γ A env2 c1 :=
        evalExpr_congr Γ A c1 env1 env2 (fun x hx => h x (by simp [progUsesVar, stmtUsesVar, hx]))
      have hc2 : evalExpr Γ A env1 c2 = evalExpr Γ A env2 c2 :=
        evalExpr_congr Γ A c2 env1 env2 (fun x hx => h x (by simp [progUsesVar, stmtUsesVar, hx]))
      rw [hst, hc1, hc2]
      cases evalExpr Γ A env2 stIn <;> cases evalExpr Γ A env2 c1 <;>
        cases evalExpr Γ A env2 c2 <;> try rfl
      apply sumR_congr; intro r _
      apply ih; intro x hx
      by_cases h2 : x = stOut
      · subst h2; simp [envSet]
      · by_cases h1 : x = out
        · subst h1; simp [envSet, h2]
        · simp only [envSet, beq_iff_eq, h1, h2, ↓reduceIte]
          apply h x
          have hnm : memStr x [out, stOut] = false := by
            simp [memStr, Ne.symm h1, Ne.symm h2]
          simp only [progUsesVar, stmtUsesVar, stmtDefs, hnm, Bool.false_eq_true, ↓reduceIte]
          by_cases hu : (exprHasVar x stIn || exprHasVar x c1 || exprHasVar x c2) = true <;> simp [hu, hx]
    | returnBool e =>
      simp only [evalProg]
      rw [evalExpr_congr Γ A e env1 env2 (fun x hx => h x (by simp [progUsesVar, stmtUsesVar, hx]))]

theorem evalProg_envSet_unused (Γ : CycGroup) (A : CoreAdversary Γ)
    (env : Env Γ A) (v : String) (val : CoreVal Γ A) (p : CoreProg)
    (h : progUsesVar v p = false) :
    evalProg Γ A (envSet env v val) p = evalProg Γ A env p := by
  apply evalProg_congr
  intro x hx
  have hne : x ≠ v := by
    intro heq; subst heq; rw [h] at hx; cases hx
  exact envSet_ne env v x val hne

def stmtCaptures (repl : CoreExpr) (s : CoreStmt) : Bool :=
  (stmtDefs s).any (fun d => exprHasVar d repl)

def progNoCapture (v : String) (repl : CoreExpr) : CoreProg → Bool
  | [] => true
  | s :: rest =>
    if memStr v (stmtDefs s) then true
    else match s with
      | .returnBool _ => true
      | _ =>
        if stmtCaptures repl s then
          !progUsesVar v rest
        else
          progNoCapture v repl rest

def substStmtExprs (v : String) (repl : CoreExpr) : CoreStmt → CoreStmt
  | .sampleScalar w => .sampleScalar w
  | .sampleBool w => .sampleBool w
  | .letBind w e => .letBind w (substExpr v repl e)
  | .advChoose m0 m1 stOut stIn arg =>
    .advChoose m0 m1 stOut (substExpr v repl stIn) (substExpr v repl arg)
  | .advGuess out stOut stIn c1 c2 =>
    .advGuess out stOut (substExpr v repl stIn) (substExpr v repl c1) (substExpr v repl c2)
  | .returnBool e => .returnBool (substExpr v repl e)

def substProg (v : String) (repl : CoreExpr) : CoreProg → CoreProg
  | [] => []
  | s :: rest =>
    let s' := substStmtExprs v repl s
    if memStr v (stmtDefs s) || stmtCaptures repl s then
      s' :: rest
    else match s with
      | .returnBool _ => s' :: rest
      | _ => s' :: substProg v repl rest

theorem totalOutcomes_substProg (Γ : CycGroup) (A : CoreAdversary Γ)
    (v : String) (repl : CoreExpr) (p : CoreProg) :
    totalOutcomes Γ A (substProg v repl p) = totalOutcomes Γ A p := by
  induction p with
  | nil => rfl
  | cons s rest ih =>
    simp only [substProg]
    by_cases hc : (memStr v (stmtDefs s) || stmtCaptures repl s) = true
    · simp only [hc, ↓reduceIte]; cases s <;> rfl
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      cases s <;> simp [substStmtExprs, totalOutcomes, ih]

private theorem evalExpr_subst_agree (Γ : CycGroup) (A : CoreAdversary Γ)
    (env1 env2 : Env Γ A) (v : String) (repl e : CoreExpr)
    (hother : ∀ x, x ≠ v → exprHasVar x e = true → env1 x = env2 x)
    (hv : exprHasVar v e = true → evalExpr Γ A env1 repl = env2 v) :
    evalExpr Γ A env1 (substExpr v repl e) = evalExpr Γ A env2 e := by
  rw [evalExpr_subst]
  apply evalExpr_congr
  intro x hx
  by_cases hxv : x = v
  · subst hxv; rw [envSet_eq]; exact hv hx
  · rw [envSet_ne _ _ _ _ hxv]; exact hother x hxv hx

-- Generic continuation lemma for `evalProg_substProg` across all binder statements.
private theorem substProg_tail_step (Γ : CycGroup) (A : CoreAdversary Γ)
    (v : String) (repl : CoreExpr) (s : CoreStmt) (rest : CoreProg)
    (env1 env2 env1' env2' : Env Γ A)
    (ih : ∀ e1 e2, progNoCapture v repl rest = true →
      (∀ x, x ≠ v → progUsesVar x rest = true → e1 x = e2 x) →
      (progUsesVar v rest = true → evalExpr Γ A e1 repl = e2 v) →
      evalProg Γ A e1 (substProg v repl rest) = evalProg Γ A e2 rest)
    (hnotret : ∀ e, s ≠ .returnBool e)
    (hnc : progNoCapture v repl (s :: rest) = true)
    (hother : ∀ x, x ≠ v → progUsesVar x (s :: rest) = true → env1 x = env2 x)
    (hv : progUsesVar v (s :: rest) = true → evalExpr Γ A env1 repl = env2 v)
    (hDefEq : ∀ x, memStr x (stmtDefs s) = true → env1' x = env2' x)
    (hOutEq : ∀ x, memStr x (stmtDefs s) = false → env1' x = env1 x ∧ env2' x = env2 x) :
    evalProg Γ A env1'
      (if memStr v (stmtDefs s) || stmtCaptures repl s then rest else substProg v repl rest) =
    evalProg Γ A env2' rest := by
  have hmem_other : ∀ x, memStr x (stmtDefs s) = false → progUsesVar x rest = true →
      progUsesVar x (s :: rest) = true := by
    intro x hnm hx
    simp only [progUsesVar, hnm, Bool.false_eq_true, ↓reduceIte]
    by_cases hu : stmtUsesVar x s = true
    · simp [hu]
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      cases s with
      | returnBool e => exact absurd rfl (hnotret e)
      | _ => exact hx
  by_cases hmem : memStr v (stmtDefs s) = true
  · simp only [hmem, Bool.true_or, ↓reduceIte]
    apply evalProg_congr; intro x hx
    cases hmx : memStr x (stmtDefs s)
    · have hxv : x ≠ v := by intro heq; subst heq; rw [hmx] at hmem; cases hmem
      obtain ⟨h1, h2⟩ := hOutEq x hmx
      rw [h1, h2]
      exact hother x hxv (hmem_other x hmx hx)
    · exact hDefEq x hmx
  · have hmemF : memStr v (stmtDefs s) = false := by
      cases h : memStr v (stmtDefs s); rfl; exact absurd h hmem
    by_cases hcap : stmtCaptures repl s = true
    · simp only [hmemF, hcap, Bool.false_or, ↓reduceIte]
      have hunused : progUsesVar v rest = false := by
        simp only [progNoCapture, hmemF, Bool.false_eq_true, ↓reduceIte, hcap] at hnc
        cases s with
        | returnBool e => exact absurd rfl (hnotret e)
        | _ => simpa using hnc
      apply evalProg_congr; intro x hx
      cases hmx : memStr x (stmtDefs s)
      · have hxv : x ≠ v := by intro heq; subst heq; rw [hunused] at hx; cases hx
        obtain ⟨h1, h2⟩ := hOutEq x hmx
        rw [h1, h2]
        exact hother x hxv (hmem_other x hmx hx)
      · exact hDefEq x hmx
    · have hcapF : stmtCaptures repl s = false := by
        cases h : stmtCaptures repl s; rfl; exact absurd h hcap
      simp only [hmemF, hcapF, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      have hnc' : progNoCapture v repl rest = true := by
        simp only [progNoCapture, hmemF, hcapF, Bool.false_eq_true, ↓reduceIte] at hnc
        cases s with
        | returnBool e => exact absurd rfl (hnotret e)
        | _ => exact hnc
      apply ih env1' env2' hnc'
      · intro x hxv hx
        cases hmx : memStr x (stmtDefs s)
        · obtain ⟨h1, h2⟩ := hOutEq x hmx
          rw [h1, h2]
          exact hother x hxv (hmem_other x hmx hx)
        · exact hDefEq x hmx
      · intro hvr
        have hrepl : evalExpr Γ A env1' repl = evalExpr Γ A env1 repl := by
          apply evalExpr_congr; intro x hx
          have hmx : memStr x (stmtDefs s) = false := by
            have aux : ∀ ds : List String, memStr x ds = true → ds.any (fun d => exprHasVar d repl) = false → False := by
              intro ds
              induction ds with
              | nil => intro hm; cases hm
              | cons d tl ihl =>
                intro hm ha
                simp only [memStr, Bool.or_eq_true, beq_iff_eq] at hm
                simp only [List.any_cons, Bool.or_eq_false_iff] at ha
                rcases hm with rfl | hm'
                · rw [hx] at ha; cases ha.1
                · exact ihl hm' ha.2
            cases hmx' : memStr x (stmtDefs s)
            · rfl
            · exact absurd (aux (stmtDefs s) hmx' hcapF) False.elim
          exact (hOutEq x hmx).1
        rw [hrepl, (hOutEq v hmemF).2]
        exact hv (hmem_other v hmemF hvr)

theorem evalProg_substProg (Γ : CycGroup) (A : CoreAdversary Γ)
    (v : String) (repl : CoreExpr) (p : CoreProg) (env1 env2 : Env Γ A)
    (hnc : progNoCapture v repl p = true)
    (hother : ∀ x, x ≠ v → progUsesVar x p = true → env1 x = env2 x)
    (hv : progUsesVar v p = true → evalExpr Γ A env1 repl = env2 v) :
    evalProg Γ A env1 (substProg v repl p) = evalProg Γ A env2 p := by
  induction p generalizing env1 env2 with
  | nil => rfl
  | cons s rest ih =>
    have huse_expr : ∀ e, (∀ x, exprHasVar x e = true → stmtUsesVar x s = true) →
        evalExpr Γ A env1 (substExpr v repl e) = evalExpr Γ A env2 e := by
      intro e hsub
      apply evalExpr_subst_agree
      · intro x hxv hx; exact hother x hxv (by simp [progUsesVar, hsub x hx])
      · intro hx; exact hv (by simp [progUsesVar, hsub v hx])
    cases s with
    | returnBool e =>
      simp only [substProg, stmtDefs, memStr, stmtCaptures, List.any_nil, Bool.or_false,
                 Bool.false_eq_true, ↓reduceIte, substStmtExprs, evalProg]
      rw [huse_expr e (fun x hx => by simp [stmtUsesVar, hx])]
    | sampleScalar w =>
      have hbr_eq : ∀ c : Nat,
          evalProg Γ A (envSet env1 w (.vScalar c))
            (if memStr v (stmtDefs (.sampleScalar w)) || stmtCaptures repl (.sampleScalar w)
             then rest else substProg v repl rest) =
          evalProg Γ A (envSet env2 w (.vScalar c)) rest := fun c =>
        substProg_tail_step Γ A v repl (.sampleScalar w) rest env1 env2
          (envSet env1 w (.vScalar c)) (envSet env2 w (.vScalar c)) ih
          (fun _ h => by cases h) hnc hother hv
          (fun x hx => by simp [stmtDefs, memStr] at hx; subst hx; simp [envSet])
          (fun x hx => by simp [stmtDefs, memStr] at hx; exact ⟨envSet_ne _ _ _ _ (Ne.symm hx), envSet_ne _ _ _ _ (Ne.symm hx)⟩)
      simp only [substProg, substStmtExprs]
      by_cases hbr : (memStr v (stmtDefs (.sampleScalar w)) || stmtCaptures repl (.sampleScalar w)) = true
      · simp only [hbr, ↓reduceIte, evalProg]
        apply sumR_congr; intro c _
        have hc := hbr_eq c; simp only [hbr, ↓reduceIte] at hc; exact hc
      · simp only [hbr, ↓reduceIte, evalProg]
        apply sumR_congr; intro c _
        have hc := hbr_eq c; simp only [hbr, ↓reduceIte] at hc; exact hc
    | sampleBool w =>
      have hbr_eq : ∀ b : Bool,
          evalProg Γ A (envSet env1 w (.vBool b))
            (if memStr v (stmtDefs (.sampleBool w)) || stmtCaptures repl (.sampleBool w)
             then rest else substProg v repl rest) =
          evalProg Γ A (envSet env2 w (.vBool b)) rest := fun b =>
        substProg_tail_step Γ A v repl (.sampleBool w) rest env1 env2
          (envSet env1 w (.vBool b)) (envSet env2 w (.vBool b)) ih
          (fun _ h => by cases h) hnc hother hv
          (fun x hx => by simp [stmtDefs, memStr] at hx; subst hx; simp [envSet])
          (fun x hx => by simp [stmtDefs, memStr] at hx; exact ⟨envSet_ne _ _ _ _ (Ne.symm hx), envSet_ne _ _ _ _ (Ne.symm hx)⟩)
      simp only [substProg, substStmtExprs]
      by_cases hbr : (memStr v (stmtDefs (.sampleBool w)) || stmtCaptures repl (.sampleBool w)) = true
      · simp only [hbr, ↓reduceIte, evalProg]
        apply bsum_congr; intro b
        have hb := hbr_eq b; simp only [hbr, ↓reduceIte] at hb; exact hb
      · simp only [hbr, ↓reduceIte, evalProg]
        apply bsum_congr; intro b
        have hb := hbr_eq b; simp only [hbr, ↓reduceIte] at hb; exact hb
    | letBind w e =>
      have he := huse_expr e (fun x hx => by simp [stmtUsesVar, hx])
      have hbr_eq := substProg_tail_step Γ A v repl (.letBind w e) rest env1 env2
        (envSet env1 w (evalExpr Γ A env2 e)) (envSet env2 w (evalExpr Γ A env2 e)) ih
        (fun _ h => by cases h) hnc hother hv
        (fun x hx => by simp [stmtDefs, memStr] at hx; subst hx; simp [envSet])
        (fun x hx => by simp [stmtDefs, memStr] at hx; exact ⟨envSet_ne _ _ _ _ (Ne.symm hx), envSet_ne _ _ _ _ (Ne.symm hx)⟩)
      simp only [substProg, substStmtExprs]
      by_cases hbr : (memStr v (stmtDefs (.letBind w e)) || stmtCaptures repl (.letBind w e)) = true
      · simp only [hbr, ↓reduceIte, evalProg, he]
        simp only [hbr, ↓reduceIte] at hbr_eq; exact hbr_eq
      · simp only [hbr, Bool.false_eq_true, ↓reduceIte, evalProg, he]
        simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hbr_eq; exact hbr_eq
    | advChoose m0 m1 stOut stIn arg =>
      have hst := huse_expr stIn (fun x hx => by simp [stmtUsesVar, hx])
      have harg := huse_expr arg (fun x hx => by simp [stmtUsesVar, hx])
      have hstep : ∀ (x0 x1 : Γ.G) (st' : A.S),
          evalProg Γ A (envSet (envSet (envSet env1 m0 (.vGroup x0)) m1 (.vGroup x1)) stOut (.vState st'))
            (if memStr v (stmtDefs (.advChoose m0 m1 stOut stIn arg)) ||
                stmtCaptures repl (.advChoose m0 m1 stOut stIn arg)
             then rest else substProg v repl rest) =
          evalProg Γ A (envSet (envSet (envSet env2 m0 (.vGroup x0)) m1 (.vGroup x1)) stOut (.vState st')) rest := by
        intro x0 x1 st'
        apply substProg_tail_step Γ A v repl (.advChoose m0 m1 stOut stIn arg) rest env1 env2 _ _ ih
          (fun _ h => by cases h) hnc hother hv
        · intro x hx
          simp only [stmtDefs, memStr, Bool.or_eq_true, Bool.or_false, beq_iff_eq] at hx
          by_cases h3 : x = stOut
          · subst h3; simp [envSet]
          · by_cases h2 : x = m1
            · subst h2; simp [envSet, h3]
            · rcases hx with rfl | rfl | rfl
              · simp [envSet, h2, h3]
              · exact absurd rfl h2
              · exact absurd rfl h3
        · intro x hx
          simp only [stmtDefs, memStr, Bool.or_eq_false_iff, Bool.or_false, beq_eq_false_iff_ne] at hx
          obtain ⟨h1, h2, h3⟩ := hx
          exact ⟨by simp [envSet, Ne.symm h1, Ne.symm h2, Ne.symm h3],
                 by simp [envSet, Ne.symm h1, Ne.symm h2, Ne.symm h3]⟩
      simp only [substProg, substStmtExprs]
      by_cases hbr : (memStr v (stmtDefs (.advChoose m0 m1 stOut stIn arg)) ||
                      stmtCaptures repl (.advChoose m0 m1 stOut stIn arg)) = true
      · simp only [hbr, Bool.false_eq_true, ↓reduceIte, evalProg, hst, harg]
        cases evalExpr Γ A env2 stIn <;> cases evalExpr Γ A env2 arg <;> try rfl
        rename_i st g
        apply sumR_congr; intro r _
        have hr := hstep (A.choose st g r).1 (A.choose st g r).2.1 (A.choose st g r).2.2
        simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hr; exact hr
      · simp only [hbr, Bool.false_eq_true, ↓reduceIte, evalProg, hst, harg]
        cases evalExpr Γ A env2 stIn <;> cases evalExpr Γ A env2 arg <;> try rfl
        rename_i st g
        apply sumR_congr; intro r _
        have hr := hstep (A.choose st g r).1 (A.choose st g r).2.1 (A.choose st g r).2.2
        simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hr; exact hr
    | advGuess out stOut stIn c1 c2 =>
      have hst := huse_expr stIn (fun x hx => by simp [stmtUsesVar, hx])
      have hc1 := huse_expr c1 (fun x hx => by simp [stmtUsesVar, hx])
      have hc2 := huse_expr c2 (fun x hx => by simp [stmtUsesVar, hx])
      have hstep : ∀ (b : Bool) (st' : A.S),
          evalProg Γ A (envSet (envSet env1 out (.vBool b)) stOut (.vState st'))
            (if memStr v (stmtDefs (.advGuess out stOut stIn c1 c2)) ||
                stmtCaptures repl (.advGuess out stOut stIn c1 c2)
             then rest else substProg v repl rest) =
          evalProg Γ A (envSet (envSet env2 out (.vBool b)) stOut (.vState st')) rest := by
        intro b st'
        apply substProg_tail_step Γ A v repl (.advGuess out stOut stIn c1 c2) rest env1 env2 _ _ ih
          (fun _ h => by cases h) hnc hother hv
        · intro x hx
          simp only [stmtDefs, memStr, Bool.or_eq_true, Bool.or_false, beq_iff_eq] at hx
          by_cases h2 : x = stOut
          · subst h2; simp [envSet]
          · rcases hx with rfl | rfl
            · simp [envSet, h2]
            · exact absurd rfl h2
        · intro x hx
          simp only [stmtDefs, memStr, Bool.or_eq_false_iff, Bool.or_false, beq_eq_false_iff_ne] at hx
          obtain ⟨h1, h2⟩ := hx
          exact ⟨by simp [envSet, Ne.symm h1, Ne.symm h2],
                 by simp [envSet, Ne.symm h1, Ne.symm h2]⟩
      simp only [substProg, substStmtExprs]
      by_cases hbr : (memStr v (stmtDefs (.advGuess out stOut stIn c1 c2)) ||
                      stmtCaptures repl (.advGuess out stOut stIn c1 c2)) = true
      · simp only [hbr, Bool.false_eq_true, ↓reduceIte, evalProg, hst, hc1, hc2]
        cases evalExpr Γ A env2 stIn <;> cases evalExpr Γ A env2 c1 <;>
          cases evalExpr Γ A env2 c2 <;> try rfl
        rename_i st g1 g2
        apply sumR_congr; intro r _
        have hr := hstep (A.guess st g1 g2 r).1 (A.guess st g1 g2 r).2
        simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hr; exact hr
      · simp only [hbr, Bool.false_eq_true, ↓reduceIte, evalProg, hst, hc1, hc2]
        cases evalExpr Γ A env2 stIn <;> cases evalExpr Γ A env2 c1 <;>
          cases evalExpr Γ A env2 c2 <;> try rfl
        rename_i st g1 g2
        apply sumR_congr; intro r _
        have hr := hstep (A.guess st g1 g2 r).1 (A.guess st g1 g2 r).2
        simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hr; exact hr

/-! ## 6. Static Type Context (Sound Value Typing for Masking & Ideal Half) -/

inductive CoreType where
  | tBool
  | tScalar
  | tGroup
  | tState
  | tPair (a b : CoreType)
  deriving Repr, DecidableEq

abbrev TypeCtx := List (String × CoreType)

def ctxLookup : TypeCtx → String → Option CoreType
  | [], _ => none
  | (k, ty) :: rest, v => if v == k then some ty else ctxLookup rest v

def ctxSet (ctx : TypeCtx) (k : String) (ty : CoreType) : TypeCtx :=
  (k, ty) :: ctx

def ctxRemove (ctx : TypeCtx) (k : String) : TypeCtx :=
  ctx.filter (fun p => p.1 != k)

def ValHasType (Γ : CycGroup) (A : CoreAdversary Γ) : CoreVal Γ A → CoreType → Prop
  | .vBool _, .tBool => True
  | .vScalar _, .tScalar => True
  | .vGroup _, .tGroup => True
  | .vState _, .tState => True
  | .vPair x y, .tPair t1 t2 => ValHasType Γ A x t1 ∧ ValHasType Γ A y t2
  | _, _ => False

def CtxHolds (Γ : CycGroup) (A : CoreAdversary Γ) (ctx : TypeCtx) (env : Env Γ A) : Prop :=
  ∀ v ty, ctxLookup ctx v = some ty → ValHasType Γ A (env v) ty

theorem ctxHolds_empty (Γ : CycGroup) (A : CoreAdversary Γ) :
    CtxHolds Γ A [] emptyEnv := by
  intro v ty h; cases h

theorem ctxHolds_set (Γ : CycGroup) (A : CoreAdversary Γ)
    (ctx : TypeCtx) (env : Env Γ A) (k : String) (val : CoreVal Γ A) (ty : CoreType)
    (hctx : CtxHolds Γ A ctx env) (hval : ValHasType Γ A val ty) :
    CtxHolds Γ A (ctxSet ctx k ty) (envSet env k val) := by
  intro v ty' hl
  simp only [ctxSet, ctxLookup] at hl
  by_cases hvk : v = k
  · subst hvk
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hl
    subst hl
    simpa [envSet] using hval
  · simp only [beq_iff_eq, hvk, ↓reduceIte] at hl
    rw [envSet_ne _ _ _ _ hvk]
    exact hctx v ty' hl

private theorem ctxLookup_remove (ctx : TypeCtx) (k v : String) (ty : CoreType)
    (h : ctxLookup (ctxRemove ctx k) v = some ty) :
    v ≠ k ∧ ctxLookup ctx v = some ty := by
  induction ctx with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨k', ty'⟩
    simp only [ctxRemove, List.filter_cons] at h
    by_cases hk : k' = k
    · subst hk
      simp only [bne_self_eq_false, ↓reduceIte] at h
      obtain ⟨hne, htl⟩ := ih h
      exact ⟨hne, by simp [ctxLookup, hne, htl]⟩
    · have hne' : (k' != k) = true := by simp [hk]
      simp only [hne', ↓reduceIte, ctxLookup] at h
      by_cases hvk' : v = k'
      · subst hvk'
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨hk, by simp [ctxLookup]⟩
      · simp only [beq_iff_eq, hvk', ↓reduceIte] at h
        obtain ⟨hne, htl⟩ := ih h
        exact ⟨hne, by simp [ctxLookup, hvk', htl]⟩

theorem ctxHolds_remove (Γ : CycGroup) (A : CoreAdversary Γ)
    (ctx : TypeCtx) (env : Env Γ A) (k : String) (val : CoreVal Γ A)
    (hctx : CtxHolds Γ A ctx env) :
    CtxHolds Γ A (ctxRemove ctx k) (envSet env k val) := by
  intro v ty hl
  obtain ⟨hne, hl'⟩ := ctxLookup_remove ctx k v ty hl
  rw [envSet_ne _ _ _ _ hne]
  exact hctx v ty hl'

def inferExprType (ctx : TypeCtx) : CoreExpr → Option CoreType
  | .var name => ctxLookup ctx name
  | .boolLit _ => some .tBool
  | .natLit _ => some .tScalar
  | .advInit => some .tState
  | .gGen => some .tGroup
  | .gExp s =>
    match inferExprType ctx s with
    | some .tScalar => some .tGroup
    | _ => none
  | .gMul a b =>
    match inferExprType ctx a, inferExprType ctx b with
    | some .tGroup, some .tGroup => some .tGroup
    | _, _ => none
  | .gPow a b =>
    match inferExprType ctx a, inferExprType ctx b with
    | some .tGroup, some .tScalar => some .tGroup
    | _, _ => none
  | .gInv a =>
    match inferExprType ctx a with
    | some .tGroup => some .tGroup
    | _ => none
  | .natAdd a b =>
    match inferExprType ctx a, inferExprType ctx b with
    | some .tScalar, some .tScalar => some .tScalar
    | _, _ => none
  | .natMul a b =>
    match inferExprType ctx a, inferExprType ctx b with
    | some .tScalar, some .tScalar => some .tScalar
    | _, _ => none
  | .pair a b =>
    match inferExprType ctx a, inferExprType ctx b with
    | some t1, some t2 => some (.tPair t1 t2)
    | _, _ => none
  | .fst e =>
    match inferExprType ctx e with
    | some (.tPair t1 _) => some t1
    | _ => none
  | .snd e =>
    match inferExprType ctx e with
    | some (.tPair _ t2) => some t2
    | _ => none
  | .ite c t e =>
    match inferExprType ctx c, inferExprType ctx t, inferExprType ctx e with
    | some .tBool, some tt, some te => if tt == te then some tt else none
    | _, _, _ => none
  | .eqBool a b =>
    match inferExprType ctx a, inferExprType ctx b with
    | some .tBool, some .tBool => some .tBool
    | _, _ => none
  | .eqGroup a b =>
    match inferExprType ctx a, inferExprType ctx b with
    | some .tGroup, some .tGroup => some .tBool
    | _, _ => none
  | .wrongOp _ _ => none

/-- Syntactic check that `e` is guaranteed group-valued under `ctx`. -/
def isGroupExpr (ctx : TypeCtx) (e : CoreExpr) : Bool :=
  inferExprType ctx e == some .tGroup

theorem inferExprType_sound (Γ : CycGroup) (A : CoreAdversary Γ)
    (ctx : TypeCtx) (env : Env Γ A) (hctx : CtxHolds Γ A ctx env)
    (e : CoreExpr) (ty : CoreType) (ht : inferExprType ctx e = some ty) :
    ValHasType Γ A (evalExpr Γ A env e) ty := by
  induction e using CoreExpr.ind generalizing ty with
  | var name => exact hctx name ty ht
  | boolLit b => cases ht; trivial
  | natLit n => cases ht; trivial
  | advInit => cases ht; trivial
  | gGen => cases ht; trivial
  | wrongOp _ _ => cases ht
  | gExp s ih =>
    simp only [inferExprType] at ht
    split at ht <;> try cases ht
    rename_i hs
    have hv := ih .tScalar hs
    simp only [evalExpr]
    cases hval : evalExpr Γ A env s <;> rw [hval] at hv <;> exact hv
  | gInv s ih =>
    simp only [inferExprType] at ht
    split at ht <;> try cases ht
    rename_i hs
    have hv := ih .tGroup hs
    simp only [evalExpr]
    cases hval : evalExpr Γ A env s <;> rw [hval] at hv <;> exact hv
  | gMul a b iha ihb =>
    simp only [inferExprType] at ht
    split at ht <;> try cases ht
    rename_i ha hb
    have hva := iha .tGroup ha
    have hvb := ihb .tGroup hb
    simp only [evalExpr]
    cases h1 : evalExpr Γ A env a <;> rw [h1] at hva <;> try exact hva
    cases h2 : evalExpr Γ A env b <;> rw [h2] at hvb <;> exact hvb
  | gPow a b iha ihb =>
    simp only [inferExprType] at ht
    split at ht <;> try cases ht
    rename_i ha hb
    have hva := iha .tGroup ha
    have hvb := ihb .tScalar hb
    simp only [evalExpr]
    cases h1 : evalExpr Γ A env a <;> rw [h1] at hva <;> try exact hva
    cases h2 : evalExpr Γ A env b <;> rw [h2] at hvb <;> exact hvb
  | natAdd a b iha ihb =>
    simp only [inferExprType] at ht
    split at ht <;> try cases ht
    rename_i ha hb
    have hva := iha .tScalar ha
    have hvb := ihb .tScalar hb
    simp only [evalExpr]
    cases h1 : evalExpr Γ A env a <;> rw [h1] at hva <;> try exact hva
    cases h2 : evalExpr Γ A env b <;> rw [h2] at hvb <;> exact hvb
  | natMul a b iha ihb =>
    simp only [inferExprType] at ht
    split at ht <;> try cases ht
    rename_i ha hb
    have hva := iha .tScalar ha
    have hvb := ihb .tScalar hb
    simp only [evalExpr]
    cases h1 : evalExpr Γ A env a <;> rw [h1] at hva <;> try exact hva
    cases h2 : evalExpr Γ A env b <;> rw [h2] at hvb <;> exact hvb
  | pair a b iha ihb =>
    simp only [inferExprType] at ht
    split at ht <;> try cases ht
    rename_i t1 t2 ha hb
    exact ⟨iha t1 ha, ihb t2 hb⟩
  | fst s ih =>
    simp only [inferExprType] at ht
    cases hs : inferExprType ctx s with
    | none => simp [hs] at ht
    | some ts =>
      cases ts with
      | tPair t1 t2 =>
        simp only [hs, Option.some.injEq] at ht
        subst ht
        have hv := ih (.tPair t1 t2) hs
        simp only [evalExpr]
        cases hval : evalExpr Γ A env s <;> rw [hval] at hv <;> try exact hv
        exact hv.1
      | _ => simp [hs] at ht
  | snd s ih =>
    simp only [inferExprType] at ht
    cases hs : inferExprType ctx s with
    | none => simp [hs] at ht
    | some ts =>
      cases ts with
      | tPair t1 t2 =>
        simp only [hs, Option.some.injEq] at ht
        subst ht
        have hv := ih (.tPair t1 t2) hs
        simp only [evalExpr]
        cases hval : evalExpr Γ A env s <;> rw [hval] at hv <;> try exact hv
        exact hv.2
      | _ => simp [hs] at ht
  | ite c t f ihc iht ihf =>
    simp only [inferExprType] at ht
    cases hc : inferExprType ctx c with
    | none => simp [hc] at ht
    | some tc =>
      cases tc with
      | tBool =>
        cases h1 : inferExprType ctx t with
        | none => simp [hc, h1] at ht
        | some tt =>
          cases h2 : inferExprType ctx f with
          | none => simp [hc, h1, h2] at ht
          | some tf =>
            simp only [hc, h1, h2] at ht
            by_cases heq : tt = tf
            · subst heq
              simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht
              subst ht
              have hvc := ihc .tBool hc
              simp only [evalExpr]
              cases hvalc : evalExpr Γ A env c <;> rw [hvalc] at hvc <;> try exact hvc
              rename_i b
              cases b
              · exact ihf tt h2
              · exact iht tt h1
            · simp [beq_iff_eq, heq] at ht
      | _ => simp [hc] at ht
  | eqBool a b iha ihb =>
    simp only [inferExprType] at ht
    split at ht <;> try cases ht
    rename_i ha hb
    have hva := iha .tBool ha
    have hvb := ihb .tBool hb
    simp only [evalExpr]
    cases h1 : evalExpr Γ A env a <;> rw [h1] at hva <;> try exact hva
    cases h2 : evalExpr Γ A env b <;> rw [h2] at hvb <;> exact hvb
  | eqGroup a b iha ihb =>
    simp only [inferExprType] at ht
    split at ht <;> try cases ht
    rename_i ha hb
    have hva := iha .tGroup ha
    have hvb := ihb .tGroup hb
    simp only [evalExpr]
    cases h1 : evalExpr Γ A env a <;> rw [h1] at hva <;> try exact hva
    cases h2 : evalExpr Γ A env b <;> rw [h2] at hvb <;> exact hvb

def updateCtx (ctx : TypeCtx) : CoreStmt → TypeCtx
  | .sampleScalar v => ctxSet ctx v .tScalar
  | .sampleBool v => ctxSet ctx v .tBool
  | .letBind v e =>
    match inferExprType ctx e with
    | some ty => ctxSet ctx v ty
    | none => ctxRemove ctx v
  | .advChoose m0 m1 stOut _ _ =>
    ctxSet (ctxSet (ctxSet ctx m0 .tGroup) m1 .tGroup) stOut .tState
  | .advGuess out stOut _ _ _ =>
    ctxSet (ctxSet ctx out .tBool) stOut .tState
  | .returnBool _ => ctx

/-! ## 7. Unconditional Algebraic Rewrite Rules (`AlgRule`) -/

inductive AlgRule where
  | genPowToExp
  | powExp
  | mulExp
  | fstPair
  | sndPair
  | gMulComm
  | natMulComm
  | eqBoolComm
  deriving Repr, BEq, DecidableEq

def applyAlgRuleRoot (rule : AlgRule) (e : CoreExpr) : CoreExpr :=
  match rule, e with
  | .genPowToExp, .gPow .gGen s => .gExp s
  | .powExp, .gPow (.gExp a) b => .gExp (.natMul a b)
  | .mulExp, .gMul (.gExp a) (.gExp b) => .gExp (.natAdd a b)
  | .fstPair, .fst (.pair a _) => a
  | .sndPair, .snd (.pair _ b) => b
  | .gMulComm, .gMul a b => .gMul b a
  | .natMulComm, .natMul a b => .natMul b a
  | .eqBoolComm, .eqBool a b => .eqBool b a
  | _, e => e

theorem evalExpr_applyAlgRuleRoot (Γ : CycGroup) (A : CoreAdversary Γ) (env : Env Γ A)
    (rule : AlgRule) (e : CoreExpr) :
    evalExpr Γ A env (applyAlgRuleRoot rule e) = evalExpr Γ A env e := by
  cases rule <;> cases e <;> try rfl
  · rename_i base exp
    cases base <;> try rfl
    simp only [applyAlgRuleRoot, evalExpr]
    cases evalExpr Γ A env exp <;> try rfl
    simp only [Γ.pow_exp, Nat.one_mul]
  · rename_i base exp
    cases base <;> try rfl
    rename_i a
    simp only [applyAlgRuleRoot, evalExpr]
    cases evalExpr Γ A env a <;> cases evalExpr Γ A env exp <;> try rfl
    simp only [Γ.pow_exp]
  · rename_i a b
    cases a <;> try rfl
    cases b <;> try rfl
    rename_i sa sb
    simp only [applyAlgRuleRoot, evalExpr]
    cases evalExpr Γ A env sa <;> cases evalExpr Γ A env sb <;> try rfl
    simp only [Γ.mul_exp]
  · rename_i s
    cases s <;> rfl
  · rename_i s
    cases s <;> rfl
  · rename_i a b
    simp only [applyAlgRuleRoot, evalExpr]
    cases evalExpr Γ A env a <;> cases evalExpr Γ A env b <;> try rfl
    simp only [Γ.mul_comm]
  · rename_i a b
    simp only [applyAlgRuleRoot, evalExpr]
    cases evalExpr Γ A env a <;> cases evalExpr Γ A env b <;> try rfl
    simp only [Nat.mul_comm]
  · rename_i a b
    simp only [applyAlgRuleRoot, evalExpr]
    cases evalExpr Γ A env a <;> cases evalExpr Γ A env b <;> try rfl
    rename_i x y
    cases x <;> cases y <;> rfl

mutual
def applyAlgRule (rule : AlgRule) : CoreExpr → CoreExpr
  | .var name => .var name
  | .boolLit b => .boolLit b
  | .natLit n => .natLit n
  | .advInit => .advInit
  | .gGen => .gGen
  | .gExp s => applyAlgRuleRoot rule (.gExp (applyAlgRule rule s))
  | .gMul a b => applyAlgRuleRoot rule (.gMul (applyAlgRule rule a) (applyAlgRule rule b))
  | .gPow a b => applyAlgRuleRoot rule (.gPow (applyAlgRule rule a) (applyAlgRule rule b))
  | .gInv a => applyAlgRuleRoot rule (.gInv (applyAlgRule rule a))
  | .natAdd a b => applyAlgRuleRoot rule (.natAdd (applyAlgRule rule a) (applyAlgRule rule b))
  | .natMul a b => applyAlgRuleRoot rule (.natMul (applyAlgRule rule a) (applyAlgRule rule b))
  | .pair a b => applyAlgRuleRoot rule (.pair (applyAlgRule rule a) (applyAlgRule rule b))
  | .fst e => applyAlgRuleRoot rule (.fst (applyAlgRule rule e))
  | .snd e => applyAlgRuleRoot rule (.snd (applyAlgRule rule e))
  | .ite c t e => applyAlgRuleRoot rule (.ite (applyAlgRule rule c) (applyAlgRule rule t) (applyAlgRule rule e))
  | .eqBool a b => applyAlgRuleRoot rule (.eqBool (applyAlgRule rule a) (applyAlgRule rule b))
  | .eqGroup a b => applyAlgRuleRoot rule (.eqGroup (applyAlgRule rule a) (applyAlgRule rule b))
  | .wrongOp tag args => .wrongOp tag (applyAlgRuleList rule args)

def applyAlgRuleList (rule : AlgRule) : List CoreExpr → List CoreExpr
  | [] => []
  | e :: es => applyAlgRule rule e :: applyAlgRuleList rule es
end

theorem evalExpr_applyAlgRule (Γ : CycGroup) (A : CoreAdversary Γ) (env : Env Γ A)
    (rule : AlgRule) (e : CoreExpr) :
    evalExpr Γ A env (applyAlgRule rule e) = evalExpr Γ A env e := by
  induction e using CoreExpr.ind with
  | var _ | boolLit _ | natLit _ | advInit | gGen | wrongOp _ _ => rfl
  | gExp s ih => simp only [applyAlgRule, evalExpr_applyAlgRuleRoot, evalExpr, ih]
  | gInv s ih => simp only [applyAlgRule, evalExpr_applyAlgRuleRoot, evalExpr, ih]
  | fst s ih => simp only [applyAlgRule, evalExpr_applyAlgRuleRoot, evalExpr, ih]
  | snd s ih => simp only [applyAlgRule, evalExpr_applyAlgRuleRoot, evalExpr, ih]
  | gMul a b iha ihb => simp only [applyAlgRule, evalExpr_applyAlgRuleRoot, evalExpr, iha, ihb]
  | gPow a b iha ihb => simp only [applyAlgRule, evalExpr_applyAlgRuleRoot, evalExpr, iha, ihb]
  | natAdd a b iha ihb => simp only [applyAlgRule, evalExpr_applyAlgRuleRoot, evalExpr, iha, ihb]
  | natMul a b iha ihb => simp only [applyAlgRule, evalExpr_applyAlgRuleRoot, evalExpr, iha, ihb]
  | pair a b iha ihb => simp only [applyAlgRule, evalExpr_applyAlgRuleRoot, evalExpr, iha, ihb]
  | eqBool a b iha ihb => simp only [applyAlgRule, evalExpr_applyAlgRuleRoot, evalExpr, iha, ihb]
  | eqGroup a b iha ihb => simp only [applyAlgRule, evalExpr_applyAlgRuleRoot, evalExpr, iha, ihb]
  | ite c t f ihc iht ihf => simp only [applyAlgRule, evalExpr_applyAlgRuleRoot, evalExpr, ihc, iht, ihf]

def rewriteStmtExpr (rule : AlgRule) : CoreStmt → CoreStmt
  | .sampleScalar v => .sampleScalar v
  | .sampleBool v => .sampleBool v
  | .letBind v e => .letBind v (applyAlgRule rule e)
  | .advChoose m0 m1 stOut stIn arg =>
    .advChoose m0 m1 stOut (applyAlgRule rule stIn) (applyAlgRule rule arg)
  | .advGuess out stOut stIn c1 c2 =>
    .advGuess out stOut (applyAlgRule rule stIn) (applyAlgRule rule c1) (applyAlgRule rule c2)
  | .returnBool e => .returnBool (applyAlgRule rule e)

theorem evalProg_rewriteStmtExpr (Γ : CycGroup) (A : CoreAdversary Γ) (env : Env Γ A)
    (rule : AlgRule) (s : CoreStmt) (rest : CoreProg) :
    evalProg Γ A env (rewriteStmtExpr rule s :: rest) = evalProg Γ A env (s :: rest) := by
  cases s <;> simp [rewriteStmtExpr, evalProg, evalExpr_applyAlgRule]

theorem totalOutcomes_rewriteStmtExpr (Γ : CycGroup) (A : CoreAdversary Γ)
    (rule : AlgRule) (s : CoreStmt) (rest : CoreProg) :
    totalOutcomes Γ A (rewriteStmtExpr rule s :: rest) = totalOutcomes Γ A (s :: rest) := by
  cases s <;> rfl

/-! ## 8. Uniform Group Masking (`uniformGroupMask`) -/

def exprUsesCOnlyMasked (c : String) (maskExpr : CoreExpr) : CoreExpr → Bool
  | .var name => name != c
  | .boolLit _ | .natLit _ | .advInit | .gGen | .wrongOp _ _ => true
  | .gExp s | .gInv s | .fst s | .snd s => exprUsesCOnlyMasked c maskExpr s
  | .gMul a b =>
    if a == maskExpr && b == .gExp (.var c) then true
    else exprUsesCOnlyMasked c maskExpr a && exprUsesCOnlyMasked c maskExpr b
  | .gPow a b | .natAdd a b | .natMul a b
  | .pair a b | .eqBool a b | .eqGroup a b =>
    exprUsesCOnlyMasked c maskExpr a && exprUsesCOnlyMasked c maskExpr b
  | .ite cond t f =>
    exprUsesCOnlyMasked c maskExpr cond &&
    exprUsesCOnlyMasked c maskExpr t &&
    exprUsesCOnlyMasked c maskExpr f

def unmaskExpr (c : String) (maskExpr : CoreExpr) : CoreExpr → CoreExpr
  | .var name => .var name
  | .boolLit b => .boolLit b
  | .natLit n => .natLit n
  | .advInit => .advInit
  | .gGen => .gGen
  | .gExp s => .gExp (unmaskExpr c maskExpr s)
  | .gMul a b =>
    if a == maskExpr && b == .gExp (.var c) then .gExp (.var c)
    else .gMul (unmaskExpr c maskExpr a) (unmaskExpr c maskExpr b)
  | .gPow a b => .gPow (unmaskExpr c maskExpr a) (unmaskExpr c maskExpr b)
  | .gInv a => .gInv (unmaskExpr c maskExpr a)
  | .natAdd a b => .natAdd (unmaskExpr c maskExpr a) (unmaskExpr c maskExpr b)
  | .natMul a b => .natMul (unmaskExpr c maskExpr a) (unmaskExpr c maskExpr b)
  | .pair a b => .pair (unmaskExpr c maskExpr a) (unmaskExpr c maskExpr b)
  | .fst s => .fst (unmaskExpr c maskExpr s)
  | .snd s => .snd (unmaskExpr c maskExpr s)
  | .ite cond t f =>
    .ite (unmaskExpr c maskExpr cond) (unmaskExpr c maskExpr t) (unmaskExpr c maskExpr f)
  | .eqBool a b => .eqBool (unmaskExpr c maskExpr a) (unmaskExpr c maskExpr b)
  | .eqGroup a b => .eqGroup (unmaskExpr c maskExpr a) (unmaskExpr c maskExpr b)
  | .wrongOp tag args => .wrongOp tag args

theorem evalExpr_unmask_shift (Γ : CycGroup) (A : CoreAdversary Γ) (env : Env Γ A)
    (c : String) (maskExpr e : CoreExpr) (m x : Nat)
    (hcMask : exprHasVar c maskExpr = false)
    (hMaskVal : evalExpr Γ A env maskExpr = .vGroup (Γ.exp m))
    (hOnly : exprUsesCOnlyMasked c maskExpr e = true) :
    evalExpr Γ A (envSet env c (.vScalar x)) e =
    evalExpr Γ A (envSet env c (.vScalar (x + m))) (unmaskExpr c maskExpr e) := by
  induction e using CoreExpr.ind with
  | var name =>
    have hnc : name ≠ c := by simpa [exprUsesCOnlyMasked, bne_iff_ne] using hOnly
    simp [unmaskExpr, evalExpr, envSet, hnc]
  | boolLit _ | natLit _ | advInit | gGen | wrongOp _ _ => rfl
  | gExp s ih => simp only [unmaskExpr, evalExpr, ih hOnly]
  | gInv s ih => simp only [unmaskExpr, evalExpr, ih hOnly]
  | fst s ih => simp only [unmaskExpr, evalExpr, ih hOnly]
  | snd s ih => simp only [unmaskExpr, evalExpr, ih hOnly]
  | gMul a b iha ihb =>
    simp only [exprUsesCOnlyMasked] at hOnly
    simp only [unmaskExpr]
    split at hOnly
    · rename_i hpat
      simp only [hpat, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hpat
      obtain ⟨ha, hb⟩ := hpat
      rw [ha, hb]
      simp only [evalExpr, envSet_eq]
      rw [evalExpr_envSet_unused Γ A env c (.vScalar x) maskExpr hcMask, hMaskVal]
      simp [Γ.mul_exp, Nat.add_comm]
    · rename_i hpat
      simp only [hpat, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.and_eq_true] at hOnly
      simp only [evalExpr, iha hOnly.1, ihb hOnly.2]
  | gPow a b iha ihb =>
    simp only [exprUsesCOnlyMasked, Bool.and_eq_true] at hOnly
    simp only [unmaskExpr, evalExpr, iha hOnly.1, ihb hOnly.2]
  | natAdd a b iha ihb =>
    simp only [exprUsesCOnlyMasked, Bool.and_eq_true] at hOnly
    simp only [unmaskExpr, evalExpr, iha hOnly.1, ihb hOnly.2]
  | natMul a b iha ihb =>
    simp only [exprUsesCOnlyMasked, Bool.and_eq_true] at hOnly
    simp only [unmaskExpr, evalExpr, iha hOnly.1, ihb hOnly.2]
  | pair a b iha ihb =>
    simp only [exprUsesCOnlyMasked, Bool.and_eq_true] at hOnly
    simp only [unmaskExpr, evalExpr, iha hOnly.1, ihb hOnly.2]
  | eqBool a b iha ihb =>
    simp only [exprUsesCOnlyMasked, Bool.and_eq_true] at hOnly
    simp only [unmaskExpr, evalExpr, iha hOnly.1, ihb hOnly.2]
  | eqGroup a b iha ihb =>
    simp only [exprUsesCOnlyMasked, Bool.and_eq_true] at hOnly
    simp only [unmaskExpr, evalExpr, iha hOnly.1, ihb hOnly.2]
  | ite cond t f ihc iht ihf =>
    simp only [exprUsesCOnlyMasked, Bool.and_eq_true] at hOnly
    simp only [unmaskExpr, evalExpr, ihc hOnly.1.1, iht hOnly.1.2, ihf hOnly.2]

theorem evalExpr_unmask_period (Γ : CycGroup) (A : CoreAdversary Γ) (env : Env Γ A)
    (c : String) (maskExpr e : CoreExpr) (x : Nat)
    (hOnly : exprUsesCOnlyMasked c maskExpr e = true) :
    evalExpr Γ A (envSet env c (.vScalar (x + Γ.q))) (unmaskExpr c maskExpr e) =
    evalExpr Γ A (envSet env c (.vScalar x)) (unmaskExpr c maskExpr e) := by
  induction e using CoreExpr.ind with
  | var name =>
    have hnc : name ≠ c := by simpa [exprUsesCOnlyMasked, bne_iff_ne] using hOnly
    simp [unmaskExpr, evalExpr, envSet, hnc]
  | boolLit _ | natLit _ | advInit | gGen | wrongOp _ _ => rfl
  | gExp s ih => simp only [unmaskExpr, evalExpr, ih hOnly]
  | gInv s ih => simp only [unmaskExpr, evalExpr, ih hOnly]
  | fst s ih => simp only [unmaskExpr, evalExpr, ih hOnly]
  | snd s ih => simp only [unmaskExpr, evalExpr, ih hOnly]
  | gMul a b iha ihb =>
    simp only [exprUsesCOnlyMasked] at hOnly
    simp only [unmaskExpr]
    split at hOnly
    · rename_i hpat
      simp only [hpat, ↓reduceIte, evalExpr, envSet_eq, Γ.exp_period]
    · rename_i hpat
      simp only [hpat, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.and_eq_true] at hOnly
      simp only [evalExpr, iha hOnly.1, ihb hOnly.2]
  | gPow a b iha ihb =>
    simp only [exprUsesCOnlyMasked, Bool.and_eq_true] at hOnly
    simp only [unmaskExpr, evalExpr, iha hOnly.1, ihb hOnly.2]
  | natAdd a b iha ihb =>
    simp only [exprUsesCOnlyMasked, Bool.and_eq_true] at hOnly
    simp only [unmaskExpr, evalExpr, iha hOnly.1, ihb hOnly.2]
  | natMul a b iha ihb =>
    simp only [exprUsesCOnlyMasked, Bool.and_eq_true] at hOnly
    simp only [unmaskExpr, evalExpr, iha hOnly.1, ihb hOnly.2]
  | pair a b iha ihb =>
    simp only [exprUsesCOnlyMasked, Bool.and_eq_true] at hOnly
    simp only [unmaskExpr, evalExpr, iha hOnly.1, ihb hOnly.2]
  | eqBool a b iha ihb =>
    simp only [exprUsesCOnlyMasked, Bool.and_eq_true] at hOnly
    simp only [unmaskExpr, evalExpr, iha hOnly.1, ihb hOnly.2]
  | eqGroup a b iha ihb =>
    simp only [exprUsesCOnlyMasked, Bool.and_eq_true] at hOnly
    simp only [unmaskExpr, evalExpr, iha hOnly.1, ihb hOnly.2]
  | ite cond t f ihc iht ihf =>
    simp only [exprUsesCOnlyMasked, Bool.and_eq_true] at hOnly
    simp only [unmaskExpr, evalExpr, ihc hOnly.1.1, iht hOnly.1.2, ihf hOnly.2]

def stmtUsesCOnlyMasked (c : String) (maskExpr : CoreExpr) : CoreStmt → Bool
  | .sampleScalar _ => true
  | .sampleBool _ => true
  | .letBind _ e => exprUsesCOnlyMasked c maskExpr e
  | .advChoose _ _ _ stIn arg =>
    exprUsesCOnlyMasked c maskExpr stIn && exprUsesCOnlyMasked c maskExpr arg
  | .advGuess _ _ stIn c1 c2 =>
    exprUsesCOnlyMasked c maskExpr stIn &&
    exprUsesCOnlyMasked c maskExpr c1 &&
    exprUsesCOnlyMasked c maskExpr c2
  | .returnBool e => exprUsesCOnlyMasked c maskExpr e

def unmaskStmt (c : String) (maskExpr : CoreExpr) : CoreStmt → CoreStmt
  | .sampleScalar v => .sampleScalar v
  | .sampleBool v => .sampleBool v
  | .letBind v e => .letBind v (unmaskExpr c maskExpr e)
  | .advChoose m0 m1 stOut stIn arg =>
    .advChoose m0 m1 stOut (unmaskExpr c maskExpr stIn) (unmaskExpr c maskExpr arg)
  | .advGuess out stOut stIn c1 c2 =>
    .advGuess out stOut
      (unmaskExpr c maskExpr stIn)
      (unmaskExpr c maskExpr c1)
      (unmaskExpr c maskExpr c2)
  | .returnBool e => .returnBool (unmaskExpr c maskExpr e)

def progCanUnmask (c : String) (maskExpr : CoreExpr) : CoreProg → Bool
  | [] => true
  | s :: rest =>
    stmtUsesCOnlyMasked c maskExpr s &&
    if memStr c (stmtDefs s) then true
    else match s with
      | .returnBool _ => true
      | _ =>
        if stmtCaptures maskExpr s then
          !progUsesVar c rest
        else
          progCanUnmask c maskExpr rest

def unmaskProg (c : String) (maskExpr : CoreExpr) : CoreProg → CoreProg
  | [] => []
  | s :: rest =>
    let s' := unmaskStmt c maskExpr s
    if memStr c (stmtDefs s) || stmtCaptures maskExpr s then
      s' :: rest
    else match s with
      | .returnBool _ => s' :: rest
      | _ => s' :: unmaskProg c maskExpr rest

theorem totalOutcomes_unmaskProg (Γ : CycGroup) (A : CoreAdversary Γ)
    (c : String) (maskExpr : CoreExpr) (p : CoreProg) :
    totalOutcomes Γ A (unmaskProg c maskExpr p) = totalOutcomes Γ A p := by
  induction p with
  | nil => rfl
  | cons s rest ih =>
    simp only [unmaskProg]
    by_cases hc : (memStr c (stmtDefs s) || stmtCaptures maskExpr s) = true
    · simp only [hc, ↓reduceIte]; cases s <;> rfl
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      cases s <;> simp [unmaskStmt, totalOutcomes, ih]

private theorem envSet_not_in_2 {Γ : CycGroup} {A : CoreAdversary Γ}
    (env : Env Γ A) (c a b : String) (vc va vb : CoreVal Γ A)
    (ha : c ≠ a) (hb : c ≠ b) :
    envSet (envSet (envSet env c vc) a va) b vb =
    envSet (envSet (envSet env a va) b vb) c vc := by
  rw [envSet_comm _ c a vc va ha, envSet_comm _ c b vc vb hb]

private theorem envSet_not_in_3 {Γ : CycGroup} {A : CoreAdversary Γ}
    (env : Env Γ A) (c a b d : String) (vc va vb vd : CoreVal Γ A)
    (ha : c ≠ a) (hb : c ≠ b) (hd : c ≠ d) :
    envSet (envSet (envSet (envSet env c vc) a va) b vb) d vd =
    envSet (envSet (envSet (envSet env a va) b vb) d vd) c vc := by
  rw [envSet_comm _ c a vc va ha, envSet_comm _ c b vc vb hb, envSet_comm _ c d vc vd hd]

-- Generic continuation lemma for `evalProg_unmask_shift`.
private theorem unmask_shift_tail (Γ : CycGroup) (A : CoreAdversary Γ)
    (c : String) (maskExpr : CoreExpr) (m x : Nat) (s : CoreStmt) (rest : CoreProg)
    (env env' : Env Γ A)
    (ih : ∀ e, evalExpr Γ A e maskExpr = .vGroup (Γ.exp m) → progCanUnmask c maskExpr rest = true →
      evalProg Γ A (envSet e c (.vScalar x)) rest =
      evalProg Γ A (envSet e c (.vScalar (x + m))) (unmaskProg c maskExpr rest))
    (hnotret : ∀ e, s ≠ .returnBool e)
    (hMaskVal : evalExpr Γ A env maskExpr = .vGroup (Γ.exp m))
    (htailCan : (if memStr c (stmtDefs s) then true
                 else match s with
                   | .returnBool _ => true
                   | _ => if stmtCaptures maskExpr s then !progUsesVar c rest
                          else progCanUnmask c maskExpr rest) = true)
    (eX eXM : Env Γ A)
    (hShadow : memStr c (stmtDefs s) = true → ∀ z, eX z = eXM z)
    (hComm : memStr c (stmtDefs s) = false →
      eX = envSet env' c (.vScalar x) ∧ eXM = envSet env' c (.vScalar (x + m)))
    (hMaskPres : stmtCaptures maskExpr s = false →
      evalExpr Γ A env' maskExpr = evalExpr Γ A env maskExpr) :
    evalProg Γ A eX rest =
    evalProg Γ A eXM (if memStr c (stmtDefs s) || stmtCaptures maskExpr s then rest else unmaskProg c maskExpr rest) := by
  by_cases hmem : memStr c (stmtDefs s) = true
  · simp only [hmem, Bool.true_or, ↓reduceIte]
    exact evalProg_congr Γ A rest eX eXM (fun z _ => hShadow hmem z)
  · have hmemF : memStr c (stmtDefs s) = false := by
      cases h : memStr c (stmtDefs s); rfl; exact absurd h hmem
    obtain ⟨heX, heXM⟩ := hComm hmemF
    rw [heX, heXM]
    by_cases hcap : stmtCaptures maskExpr s = true
    · simp only [hmemF, hcap, Bool.false_or, ↓reduceIte]
      have hunused : progUsesVar c rest = false := by
        simp only [hmemF, Bool.false_eq_true, ↓reduceIte, hcap] at htailCan
        cases s with
        | returnBool e => exact absurd rfl (hnotret e)
        | _ => simpa using htailCan
      rw [evalProg_envSet_unused _ _ _ _ _ _ hunused, evalProg_envSet_unused _ _ _ _ _ _ hunused]
    · have hcapF : stmtCaptures maskExpr s = false := by
        cases h : stmtCaptures maskExpr s; rfl; exact absurd h hcap
      simp only [hmemF, hcapF, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      have hcan' : progCanUnmask c maskExpr rest = true := by
        simp only [hmemF, hcapF, Bool.false_eq_true, ↓reduceIte] at htailCan
        cases s with
        | returnBool e => exact absurd rfl (hnotret e)
        | _ => exact htailCan
      exact ih env' (by rw [hMaskPres hcapF]; exact hMaskVal) hcan'

theorem evalProg_unmask_shift (Γ : CycGroup) (A : CoreAdversary Γ)
    (c : String) (maskExpr : CoreExpr) (m x : Nat)
    (hcMask : exprHasVar c maskExpr = false)
    (p : CoreProg) (env : Env Γ A)
    (hMaskVal : evalExpr Γ A env maskExpr = .vGroup (Γ.exp m))
    (hCan : progCanUnmask c maskExpr p = true) :
    evalProg Γ A (envSet env c (.vScalar x)) p =
    evalProg Γ A (envSet env c (.vScalar (x + m))) (unmaskProg c maskExpr p) := by
  induction p generalizing env with
  | nil => rfl
  | cons s rest ih =>
    simp only [progCanUnmask, Bool.and_eq_true] at hCan
    obtain ⟨hsOnly, htailCan⟩ := hCan
    cases s with
    | returnBool e =>
      simp only [unmaskProg, stmtDefs, memStr, stmtCaptures, List.any_nil, Bool.or_false,
                 Bool.false_eq_true, ↓reduceIte, unmaskStmt, evalProg]
      rw [evalExpr_unmask_shift Γ A env c maskExpr e m x hcMask hMaskVal hsOnly]
    | sampleScalar w =>
      have hstep : ∀ y : Nat,
          evalProg Γ A (envSet (envSet env c (.vScalar x)) w (.vScalar y)) rest =
          evalProg Γ A (envSet (envSet env c (.vScalar (x + m))) w (.vScalar y))
            (if memStr c (stmtDefs (.sampleScalar w)) || stmtCaptures maskExpr (.sampleScalar w)
             then rest else unmaskProg c maskExpr rest) := fun y =>
        unmask_shift_tail Γ A c maskExpr m x (.sampleScalar w) rest env (envSet env w (.vScalar y))
          ih (fun _ h => by cases h) hMaskVal htailCan _ _
          (fun hm z => by simp [stmtDefs, memStr] at hm; subst hm; rw [envSet_shadow, envSet_shadow])
          (fun hnm => by
            simp [stmtDefs, memStr] at hnm
            exact ⟨envSet_comm _ c w _ _ (Ne.symm hnm), envSet_comm _ c w _ _ (Ne.symm hnm)⟩)
          (fun hnc => evalExpr_envSet_unused _ _ _ _ _ _ (by simpa [stmtCaptures, stmtDefs] using hnc))
      simp only [unmaskProg, unmaskStmt]
      by_cases hbr : (memStr c (stmtDefs (.sampleScalar w)) || stmtCaptures maskExpr (.sampleScalar w)) = true
      · simp only [hbr, ↓reduceIte, evalProg]
        apply sumR_congr; intro y _; have hy := hstep y; simp only [hbr, ↓reduceIte] at hy; exact hy
      · simp only [hbr, ↓reduceIte, evalProg]
        apply sumR_congr; intro y _; have hy := hstep y; simp only [hbr, ↓reduceIte] at hy; exact hy
    | sampleBool w =>
      have hstep : ∀ b : Bool,
          evalProg Γ A (envSet (envSet env c (.vScalar x)) w (.vBool b)) rest =
          evalProg Γ A (envSet (envSet env c (.vScalar (x + m))) w (.vBool b))
            (if memStr c (stmtDefs (.sampleBool w)) || stmtCaptures maskExpr (.sampleBool w)
             then rest else unmaskProg c maskExpr rest) := fun b =>
        unmask_shift_tail Γ A c maskExpr m x (.sampleBool w) rest env (envSet env w (.vBool b))
          ih (fun _ h => by cases h) hMaskVal htailCan _ _
          (fun hm z => by simp [stmtDefs, memStr] at hm; subst hm; rw [envSet_shadow, envSet_shadow])
          (fun hnm => by
            simp [stmtDefs, memStr] at hnm
            exact ⟨envSet_comm _ c w _ _ (Ne.symm hnm), envSet_comm _ c w _ _ (Ne.symm hnm)⟩)
          (fun hnc => evalExpr_envSet_unused _ _ _ _ _ _ (by simpa [stmtCaptures, stmtDefs] using hnc))
      simp only [unmaskProg, unmaskStmt]
      by_cases hbr : (memStr c (stmtDefs (.sampleBool w)) || stmtCaptures maskExpr (.sampleBool w)) = true
      · simp only [hbr, ↓reduceIte, evalProg]
        apply bsum_congr; intro b; have hb := hstep b; simp only [hbr, ↓reduceIte] at hb; exact hb
      · simp only [hbr, ↓reduceIte, evalProg]
        apply bsum_congr; intro b; have hb := hstep b; simp only [hbr, ↓reduceIte] at hb; exact hb
    | letBind w e =>
      have he := evalExpr_unmask_shift Γ A env c maskExpr e m x hcMask hMaskVal hsOnly
      let val := evalExpr Γ A (envSet env c (.vScalar (x + m))) (unmaskExpr c maskExpr e)
      have hstep := unmask_shift_tail Γ A c maskExpr m x (.letBind w e) rest env (envSet env w val)
        ih (fun _ h => by cases h) hMaskVal htailCan
        (envSet (envSet env c (.vScalar x)) w val)
        (envSet (envSet env c (.vScalar (x + m))) w val)
        (fun hm z => by simp [stmtDefs, memStr] at hm; subst hm; rw [envSet_shadow, envSet_shadow])
        (fun hnm => by
          simp [stmtDefs, memStr] at hnm
          exact ⟨envSet_comm _ c w _ _ (Ne.symm hnm), envSet_comm _ c w _ _ (Ne.symm hnm)⟩)
        (fun hnc => evalExpr_envSet_unused _ _ _ _ _ _ (by simpa [stmtCaptures, stmtDefs] using hnc))
      simp only [unmaskProg, unmaskStmt]
      by_cases hbr : (memStr c (stmtDefs (.letBind w e)) || stmtCaptures maskExpr (.letBind w e)) = true
      · simp only [hbr, ↓reduceIte, evalProg, he]
        simp only [hbr, ↓reduceIte] at hstep; exact hstep
      · simp only [hbr, Bool.false_eq_true, ↓reduceIte, evalProg, he]
        simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hstep; exact hstep
    | advChoose m0 m1 stOut stIn arg =>
      simp only [stmtUsesCOnlyMasked, Bool.and_eq_true] at hsOnly
      have hst := evalExpr_unmask_shift Γ A env c maskExpr stIn m x hcMask hMaskVal hsOnly.1
      have harg := evalExpr_unmask_shift Γ A env c maskExpr arg m x hcMask hMaskVal hsOnly.2
      have hstep : ∀ (x0 x1 : Γ.G) (st' : A.S),
          evalProg Γ A (envSet (envSet (envSet (envSet env c (.vScalar x)) m0 (.vGroup x0)) m1 (.vGroup x1)) stOut (.vState st')) rest =
          evalProg Γ A (envSet (envSet (envSet (envSet env c (.vScalar (x + m))) m0 (.vGroup x0)) m1 (.vGroup x1)) stOut (.vState st'))
            (if memStr c (stmtDefs (.advChoose m0 m1 stOut stIn arg)) || stmtCaptures maskExpr (.advChoose m0 m1 stOut stIn arg)
             then rest else unmaskProg c maskExpr rest) := fun x0 x1 st' =>
        unmask_shift_tail Γ A c maskExpr m x (.advChoose m0 m1 stOut stIn arg) rest env
          (envSet (envSet (envSet env m0 (.vGroup x0)) m1 (.vGroup x1)) stOut (.vState st'))
          ih (fun _ h => by cases h) hMaskVal htailCan _ _
          (fun hm z => by
            by_cases h3 : z = stOut
            · subst h3; simp [envSet]
            · by_cases h2 : z = m1
              · subst h2; simp [envSet, h3]
              · by_cases h1 : z = m0
                · subst h1; simp [envSet, h2, h3]
                · have hzc : z ≠ c := by
                    intro heq; subst heq
                    simp [stmtDefs, memStr, Ne.symm h1, Ne.symm h2, Ne.symm h3] at hm
                  simp [envSet, h1, h2, h3, hzc])
          (fun hnm => by
            simp only [stmtDefs, memStr, Bool.or_eq_false_iff, Bool.or_false, beq_eq_false_iff_ne] at hnm
            obtain ⟨h1, h2, h3⟩ := hnm
            exact ⟨envSet_not_in_3 _ _ _ _ _ _ _ _ _ (Ne.symm h1) (Ne.symm h2) (Ne.symm h3),
                   envSet_not_in_3 _ _ _ _ _ _ _ _ _ (Ne.symm h1) (Ne.symm h2) (Ne.symm h3)⟩)
          (fun hnc => by
            simp only [stmtCaptures, stmtDefs, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at hnc
            obtain ⟨h1, h2, h3⟩ := hnc
            rw [evalExpr_envSet_unused _ _ _ _ _ _ h3,
                evalExpr_envSet_unused _ _ _ _ _ _ h2,
                evalExpr_envSet_unused _ _ _ _ _ _ h1])
      simp only [unmaskProg, unmaskStmt]
      by_cases hbr : (memStr c (stmtDefs (.advChoose m0 m1 stOut stIn arg)) ||
                      stmtCaptures maskExpr (.advChoose m0 m1 stOut stIn arg)) = true
      · simp only [hbr, Bool.false_eq_true, ↓reduceIte, evalProg, hst, harg]
        cases evalExpr Γ A (envSet env c (.vScalar (x + m))) (unmaskExpr c maskExpr stIn) <;>
          cases evalExpr Γ A (envSet env c (.vScalar (x + m))) (unmaskExpr c maskExpr arg) <;> try rfl
        rename_i st g
        apply sumR_congr; intro r _
        have hr := hstep (A.choose st g r).1 (A.choose st g r).2.1 (A.choose st g r).2.2
        simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hr; exact hr
      · simp only [hbr, Bool.false_eq_true, ↓reduceIte, evalProg, hst, harg]
        cases evalExpr Γ A (envSet env c (.vScalar (x + m))) (unmaskExpr c maskExpr stIn) <;>
          cases evalExpr Γ A (envSet env c (.vScalar (x + m))) (unmaskExpr c maskExpr arg) <;> try rfl
        rename_i st g
        apply sumR_congr; intro r _
        have hr := hstep (A.choose st g r).1 (A.choose st g r).2.1 (A.choose st g r).2.2
        simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hr; exact hr
    | advGuess out stOut stIn c1 c2 =>
      simp only [stmtUsesCOnlyMasked, Bool.and_eq_true] at hsOnly
      have hst := evalExpr_unmask_shift Γ A env c maskExpr stIn m x hcMask hMaskVal hsOnly.1.1
      have hc1e := evalExpr_unmask_shift Γ A env c maskExpr c1 m x hcMask hMaskVal hsOnly.1.2
      have hc2e := evalExpr_unmask_shift Γ A env c maskExpr c2 m x hcMask hMaskVal hsOnly.2
      have hstep : ∀ (b : Bool) (st' : A.S),
          evalProg Γ A (envSet (envSet (envSet env c (.vScalar x)) out (.vBool b)) stOut (.vState st')) rest =
          evalProg Γ A (envSet (envSet (envSet env c (.vScalar (x + m))) out (.vBool b)) stOut (.vState st'))
            (if memStr c (stmtDefs (.advGuess out stOut stIn c1 c2)) || stmtCaptures maskExpr (.advGuess out stOut stIn c1 c2)
             then rest else unmaskProg c maskExpr rest) := fun b st' =>
        unmask_shift_tail Γ A c maskExpr m x (.advGuess out stOut stIn c1 c2) rest env
          (envSet (envSet env out (.vBool b)) stOut (.vState st'))
          ih (fun _ h => by cases h) hMaskVal htailCan _ _
          (fun hm z => by
            by_cases h2 : z = stOut
            · subst h2; simp [envSet]
            · by_cases h1 : z = out
              · subst h1; simp [envSet, h2]
              · have hzc : z ≠ c := by
                  intro heq; subst heq
                  simp [stmtDefs, memStr, Ne.symm h1, Ne.symm h2] at hm
                simp [envSet, h1, h2, hzc])
          (fun hnm => by
            simp only [stmtDefs, memStr, Bool.or_eq_false_iff, Bool.or_false, beq_eq_false_iff_ne] at hnm
            obtain ⟨h1, h2⟩ := hnm
            exact ⟨envSet_not_in_2 _ _ _ _ _ _ _ (Ne.symm h1) (Ne.symm h2),
                   envSet_not_in_2 _ _ _ _ _ _ _ (Ne.symm h1) (Ne.symm h2)⟩)
          (fun hnc => by
            simp only [stmtCaptures, stmtDefs, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at hnc
            obtain ⟨h1, h2⟩ := hnc
            rw [evalExpr_envSet_unused _ _ _ _ _ _ h2,
                evalExpr_envSet_unused _ _ _ _ _ _ h1])
      simp only [unmaskProg, unmaskStmt]
      by_cases hbr : (memStr c (stmtDefs (.advGuess out stOut stIn c1 c2)) ||
                      stmtCaptures maskExpr (.advGuess out stOut stIn c1 c2)) = true
      · simp only [hbr, Bool.false_eq_true, ↓reduceIte, evalProg, hst, hc1e, hc2e]
        cases evalExpr Γ A (envSet env c (.vScalar (x + m))) (unmaskExpr c maskExpr stIn) <;>
          cases evalExpr Γ A (envSet env c (.vScalar (x + m))) (unmaskExpr c maskExpr c1) <;>
          cases evalExpr Γ A (envSet env c (.vScalar (x + m))) (unmaskExpr c maskExpr c2) <;> try rfl
        rename_i st g1 g2
        apply sumR_congr; intro r _
        have hr := hstep (A.guess st g1 g2 r).1 (A.guess st g1 g2 r).2
        simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hr; exact hr
      · simp only [hbr, Bool.false_eq_true, ↓reduceIte, evalProg, hst, hc1e, hc2e]
        cases evalExpr Γ A (envSet env c (.vScalar (x + m))) (unmaskExpr c maskExpr stIn) <;>
          cases evalExpr Γ A (envSet env c (.vScalar (x + m))) (unmaskExpr c maskExpr c1) <;>
          cases evalExpr Γ A (envSet env c (.vScalar (x + m))) (unmaskExpr c maskExpr c2) <;> try rfl
        rename_i st g1 g2
        apply sumR_congr; intro r _
        have hr := hstep (A.guess st g1 g2 r).1 (A.guess st g1 g2 r).2
        simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hr; exact hr

-- Generic continuation lemma for `evalProg_unmask_period`.
private theorem unmask_period_tail (Γ : CycGroup) (A : CoreAdversary Γ)
    (c : String) (maskExpr : CoreExpr) (x : Nat) (s : CoreStmt) (rest : CoreProg)
    (env' : Env Γ A)
    (ih : ∀ e, progCanUnmask c maskExpr rest = true →
      evalProg Γ A (envSet e c (.vScalar (x + Γ.q))) (unmaskProg c maskExpr rest) =
      evalProg Γ A (envSet e c (.vScalar x)) (unmaskProg c maskExpr rest))
    (hnotret : ∀ e, s ≠ .returnBool e)
    (htailCan : (if memStr c (stmtDefs s) then true
                 else match s with
                   | .returnBool _ => true
                   | _ => if stmtCaptures maskExpr s then !progUsesVar c rest
                          else progCanUnmask c maskExpr rest) = true)
    (eQ eX : Env Γ A)
    (hShadow : memStr c (stmtDefs s) = true → ∀ z, eQ z = eX z)
    (hComm : memStr c (stmtDefs s) = false →
      eQ = envSet env' c (.vScalar (x + Γ.q)) ∧ eX = envSet env' c (.vScalar x)) :
    let tail := if memStr c (stmtDefs s) || stmtCaptures maskExpr s then rest else unmaskProg c maskExpr rest
    evalProg Γ A eQ tail = evalProg Γ A eX tail := by
  dsimp only
  by_cases hmem : memStr c (stmtDefs s) = true
  · simp only [hmem, Bool.true_or, ↓reduceIte]
    exact evalProg_congr Γ A rest eQ eX (fun z _ => hShadow hmem z)
  · have hmemF : memStr c (stmtDefs s) = false := by
      cases h : memStr c (stmtDefs s); rfl; exact absurd h hmem
    obtain ⟨heQ, heX⟩ := hComm hmemF
    rw [heQ, heX]
    by_cases hcap : stmtCaptures maskExpr s = true
    · simp only [hmemF, hcap, Bool.false_or, ↓reduceIte]
      have hunused : progUsesVar c rest = false := by
        simp only [hmemF, Bool.false_eq_true, ↓reduceIte, hcap] at htailCan
        cases s with
        | returnBool e => exact absurd rfl (hnotret e)
        | _ => simpa using htailCan
      rw [evalProg_envSet_unused _ _ _ _ _ _ hunused, evalProg_envSet_unused _ _ _ _ _ _ hunused]
    · have hcapF : stmtCaptures maskExpr s = false := by
        cases h : stmtCaptures maskExpr s; rfl; exact absurd h hcap
      simp only [hmemF, hcapF, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      have hcan' : progCanUnmask c maskExpr rest = true := by
        simp only [hmemF, hcapF, Bool.false_eq_true, ↓reduceIte] at htailCan
        cases s with
        | returnBool e => exact absurd rfl (hnotret e)
        | _ => exact htailCan
      exact ih env' hcan'

theorem evalProg_unmask_period (Γ : CycGroup) (A : CoreAdversary Γ)
    (c : String) (maskExpr : CoreExpr) (x : Nat)
    (p : CoreProg) (env : Env Γ A)
    (hCan : progCanUnmask c maskExpr p = true) :
    evalProg Γ A (envSet env c (.vScalar (x + Γ.q))) (unmaskProg c maskExpr p) =
    evalProg Γ A (envSet env c (.vScalar x)) (unmaskProg c maskExpr p) := by
  induction p generalizing env with
  | nil => rfl
  | cons s rest ih =>
    simp only [progCanUnmask, Bool.and_eq_true] at hCan
    obtain ⟨hsOnly, htailCan⟩ := hCan
    cases s with
    | returnBool e =>
      simp only [unmaskProg, stmtDefs, memStr, stmtCaptures, List.any_nil, Bool.or_false,
                 Bool.false_eq_true, ↓reduceIte, unmaskStmt, evalProg]
      rw [evalExpr_unmask_period Γ A env c maskExpr e x hsOnly]
    | sampleScalar w =>
      have hstep : ∀ y : Nat,
          let tail := if memStr c (stmtDefs (.sampleScalar w)) || stmtCaptures maskExpr (.sampleScalar w)
                      then rest else unmaskProg c maskExpr rest
          evalProg Γ A (envSet (envSet env c (.vScalar (x + Γ.q))) w (.vScalar y)) tail =
          evalProg Γ A (envSet (envSet env c (.vScalar x)) w (.vScalar y)) tail := fun y =>
        unmask_period_tail Γ A c maskExpr x (.sampleScalar w) rest (envSet env w (.vScalar y))
          ih (fun _ h => by cases h) htailCan _ _
          (fun hm z => by simp [stmtDefs, memStr] at hm; subst hm; rw [envSet_shadow, envSet_shadow])
          (fun hnm => by
            simp [stmtDefs, memStr] at hnm
            exact ⟨envSet_comm _ c w _ _ (Ne.symm hnm), envSet_comm _ c w _ _ (Ne.symm hnm)⟩)
      simp only [unmaskProg, unmaskStmt]
      by_cases hbr : (memStr c (stmtDefs (.sampleScalar w)) || stmtCaptures maskExpr (.sampleScalar w)) = true
      · simp only [hbr, ↓reduceIte, evalProg]
        apply sumR_congr; intro y _; have hy := hstep y; simp only [hbr, ↓reduceIte] at hy; exact hy
      · simp only [hbr, ↓reduceIte, evalProg]
        apply sumR_congr; intro y _; have hy := hstep y; simp only [hbr, ↓reduceIte] at hy; exact hy
    | sampleBool w =>
      have hstep : ∀ b : Bool,
          let tail := if memStr c (stmtDefs (.sampleBool w)) || stmtCaptures maskExpr (.sampleBool w)
                      then rest else unmaskProg c maskExpr rest
          evalProg Γ A (envSet (envSet env c (.vScalar (x + Γ.q))) w (.vBool b)) tail =
          evalProg Γ A (envSet (envSet env c (.vScalar x)) w (.vBool b)) tail := fun b =>
        unmask_period_tail Γ A c maskExpr x (.sampleBool w) rest (envSet env w (.vBool b))
          ih (fun _ h => by cases h) htailCan _ _
          (fun hm z => by simp [stmtDefs, memStr] at hm; subst hm; rw [envSet_shadow, envSet_shadow])
          (fun hnm => by
            simp [stmtDefs, memStr] at hnm
            exact ⟨envSet_comm _ c w _ _ (Ne.symm hnm), envSet_comm _ c w _ _ (Ne.symm hnm)⟩)
      simp only [unmaskProg, unmaskStmt]
      by_cases hbr : (memStr c (stmtDefs (.sampleBool w)) || stmtCaptures maskExpr (.sampleBool w)) = true
      · simp only [hbr, ↓reduceIte, evalProg]
        apply bsum_congr; intro b; have hb := hstep b; simp only [hbr, ↓reduceIte] at hb; exact hb
      · simp only [hbr, ↓reduceIte, evalProg]
        apply bsum_congr; intro b; have hb := hstep b; simp only [hbr, ↓reduceIte] at hb; exact hb
    | letBind w e =>
      have he := evalExpr_unmask_period Γ A env c maskExpr e x hsOnly
      let val := evalExpr Γ A (envSet env c (.vScalar x)) (unmaskExpr c maskExpr e)
      have hstep := unmask_period_tail Γ A c maskExpr x (.letBind w e) rest (envSet env w val)
        ih (fun _ h => by cases h) htailCan
        (envSet (envSet env c (.vScalar (x + Γ.q))) w val)
        (envSet (envSet env c (.vScalar x)) w val)
        (fun hm z => by simp [stmtDefs, memStr] at hm; subst hm; rw [envSet_shadow, envSet_shadow])
        (fun hnm => by
          simp [stmtDefs, memStr] at hnm
          exact ⟨envSet_comm _ c w _ _ (Ne.symm hnm), envSet_comm _ c w _ _ (Ne.symm hnm)⟩)
      simp only [unmaskProg, unmaskStmt]
      by_cases hbr : (memStr c (stmtDefs (.letBind w e)) || stmtCaptures maskExpr (.letBind w e)) = true
      · simp only [hbr, ↓reduceIte, evalProg, he]
        simp only [hbr, ↓reduceIte] at hstep; exact hstep
      · simp only [hbr, Bool.false_eq_true, ↓reduceIte, evalProg, he]
        simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hstep; exact hstep
    | advChoose m0 m1 stOut stIn arg =>
      simp only [stmtUsesCOnlyMasked, Bool.and_eq_true] at hsOnly
      have hst := evalExpr_unmask_period Γ A env c maskExpr stIn x hsOnly.1
      have harg := evalExpr_unmask_period Γ A env c maskExpr arg x hsOnly.2
      have hstep : ∀ (x0 x1 : Γ.G) (st' : A.S),
          let tail := if memStr c (stmtDefs (.advChoose m0 m1 stOut stIn arg)) ||
                         stmtCaptures maskExpr (.advChoose m0 m1 stOut stIn arg)
                      then rest else unmaskProg c maskExpr rest
          evalProg Γ A (envSet (envSet (envSet (envSet env c (.vScalar (x + Γ.q))) m0 (.vGroup x0)) m1 (.vGroup x1)) stOut (.vState st')) tail =
          evalProg Γ A (envSet (envSet (envSet (envSet env c (.vScalar x)) m0 (.vGroup x0)) m1 (.vGroup x1)) stOut (.vState st')) tail := fun x0 x1 st' =>
        unmask_period_tail Γ A c maskExpr x (.advChoose m0 m1 stOut stIn arg) rest
          (envSet (envSet (envSet env m0 (.vGroup x0)) m1 (.vGroup x1)) stOut (.vState st'))
          ih (fun _ h => by cases h) htailCan _ _
          (fun hm z => by
            by_cases h3 : z = stOut
            · subst h3; simp [envSet]
            · by_cases h2 : z = m1
              · subst h2; simp [envSet, h3]
              · by_cases h1 : z = m0
                · subst h1; simp [envSet, h2, h3]
                · have hzc : z ≠ c := by
                    intro heq; subst heq
                    simp [stmtDefs, memStr, Ne.symm h1, Ne.symm h2, Ne.symm h3] at hm
                  simp [envSet, h1, h2, h3, hzc])
          (fun hnm => by
            simp only [stmtDefs, memStr, Bool.or_eq_false_iff, Bool.or_false, beq_eq_false_iff_ne] at hnm
            obtain ⟨h1, h2, h3⟩ := hnm
            exact ⟨envSet_not_in_3 _ _ _ _ _ _ _ _ _ (Ne.symm h1) (Ne.symm h2) (Ne.symm h3),
                   envSet_not_in_3 _ _ _ _ _ _ _ _ _ (Ne.symm h1) (Ne.symm h2) (Ne.symm h3)⟩)
      simp only [unmaskProg, unmaskStmt]
      by_cases hbr : (memStr c (stmtDefs (.advChoose m0 m1 stOut stIn arg)) ||
                      stmtCaptures maskExpr (.advChoose m0 m1 stOut stIn arg)) = true
      · simp only [hbr, Bool.false_eq_true, ↓reduceIte, evalProg, hst, harg]
        cases evalExpr Γ A (envSet env c (.vScalar x)) (unmaskExpr c maskExpr stIn) <;>
          cases evalExpr Γ A (envSet env c (.vScalar x)) (unmaskExpr c maskExpr arg) <;> try rfl
        rename_i st g
        apply sumR_congr; intro r _
        have hr := hstep (A.choose st g r).1 (A.choose st g r).2.1 (A.choose st g r).2.2
        simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hr; exact hr
      · simp only [hbr, Bool.false_eq_true, ↓reduceIte, evalProg, hst, harg]
        cases evalExpr Γ A (envSet env c (.vScalar x)) (unmaskExpr c maskExpr stIn) <;>
          cases evalExpr Γ A (envSet env c (.vScalar x)) (unmaskExpr c maskExpr arg) <;> try rfl
        rename_i st g
        apply sumR_congr; intro r _
        have hr := hstep (A.choose st g r).1 (A.choose st g r).2.1 (A.choose st g r).2.2
        simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hr; exact hr
    | advGuess out stOut stIn c1 c2 =>
      simp only [stmtUsesCOnlyMasked, Bool.and_eq_true] at hsOnly
      have hst := evalExpr_unmask_period Γ A env c maskExpr stIn x hsOnly.1.1
      have hc1e := evalExpr_unmask_period Γ A env c maskExpr c1 x hsOnly.1.2
      have hc2e := evalExpr_unmask_period Γ A env c maskExpr c2 x hsOnly.2
      have hstep : ∀ (b : Bool) (st' : A.S),
          let tail := if memStr c (stmtDefs (.advGuess out stOut stIn c1 c2)) ||
                         stmtCaptures maskExpr (.advGuess out stOut stIn c1 c2)
                      then rest else unmaskProg c maskExpr rest
          evalProg Γ A (envSet (envSet (envSet env c (.vScalar (x + Γ.q))) out (.vBool b)) stOut (.vState st')) tail =
          evalProg Γ A (envSet (envSet (envSet env c (.vScalar x)) out (.vBool b)) stOut (.vState st')) tail := fun b st' =>
        unmask_period_tail Γ A c maskExpr x (.advGuess out stOut stIn c1 c2) rest
          (envSet (envSet env out (.vBool b)) stOut (.vState st'))
          ih (fun _ h => by cases h) htailCan _ _
          (fun hm z => by
            by_cases h2 : z = stOut
            · subst h2; simp [envSet]
            · by_cases h1 : z = out
              · subst h1; simp [envSet, h2]
              · have hzc : z ≠ c := by
                  intro heq; subst heq
                  simp [stmtDefs, memStr, Ne.symm h1, Ne.symm h2] at hm
                simp [envSet, h1, h2, hzc])
          (fun hnm => by
            simp only [stmtDefs, memStr, Bool.or_eq_false_iff, Bool.or_false, beq_eq_false_iff_ne] at hnm
            obtain ⟨h1, h2⟩ := hnm
            exact ⟨envSet_not_in_2 _ _ _ _ _ _ _ (Ne.symm h1) (Ne.symm h2),
                   envSet_not_in_2 _ _ _ _ _ _ _ (Ne.symm h1) (Ne.symm h2)⟩)
      simp only [unmaskProg, unmaskStmt]
      by_cases hbr : (memStr c (stmtDefs (.advGuess out stOut stIn c1 c2)) ||
                      stmtCaptures maskExpr (.advGuess out stOut stIn c1 c2)) = true
      · simp only [hbr, Bool.false_eq_true, ↓reduceIte, evalProg, hst, hc1e, hc2e]
        cases evalExpr Γ A (envSet env c (.vScalar x)) (unmaskExpr c maskExpr stIn) <;>
          cases evalExpr Γ A (envSet env c (.vScalar x)) (unmaskExpr c maskExpr c1) <;>
          cases evalExpr Γ A (envSet env c (.vScalar x)) (unmaskExpr c maskExpr c2) <;> try rfl
        rename_i st g1 g2
        apply sumR_congr; intro r _
        have hr := hstep (A.guess st g1 g2 r).1 (A.guess st g1 g2 r).2
        simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hr; exact hr
      · simp only [hbr, Bool.false_eq_true, ↓reduceIte, evalProg, hst, hc1e, hc2e]
        cases evalExpr Γ A (envSet env c (.vScalar x)) (unmaskExpr c maskExpr stIn) <;>
          cases evalExpr Γ A (envSet env c (.vScalar x)) (unmaskExpr c maskExpr c1) <;>
          cases evalExpr Γ A (envSet env c (.vScalar x)) (unmaskExpr c maskExpr c2) <;> try rfl
        rename_i st g1 g2
        apply sumR_congr; intro r _
        have hr := hstep (A.guess st g1 g2 r).1 (A.guess st g1 g2 r).2
        simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hr; exact hr

/-- Soundness of `uniformGroupMask` via `CycGroup.exp_surj` + `sumR_shift`. -/
theorem evalProg_uniformGroupMask (Γ : CycGroup) (A : CoreAdversary Γ)
    (ctx : TypeCtx) (env : Env Γ A) (hctx : CtxHolds Γ A ctx env)
    (c : String) (maskExpr : CoreExpr) (rest : CoreProg)
    (hGroup : isGroupExpr ctx maskExpr = true)
    (hcMask : exprHasVar c maskExpr = false)
    (hCan : progCanUnmask c maskExpr rest = true) :
    evalProg Γ A env (.sampleScalar c :: rest) =
    evalProg Γ A env (.sampleScalar c :: unmaskProg c maskExpr rest) := by
  have hty : inferExprType ctx maskExpr = some .tGroup := by
    simpa [isGroupExpr, beq_iff_eq] using hGroup
  have hval := inferExprType_sound Γ A ctx env hctx maskExpr .tGroup hty
  cases hmv : evalExpr Γ A env maskExpr with
  | vGroup M =>
    obtain ⟨m, rfl⟩ := Γ.exp_surj M
    simp only [evalProg]
    rw [sumR_congr (fun x _ => evalProg_unmask_shift Γ A c maskExpr m x hcMask rest env hmv hCan)]
    exact sumR_shift Γ.q
      (fun x => evalProg Γ A (envSet env c (.vScalar x)) (unmaskProg c maskExpr rest))
      (fun x => evalProg_unmask_period Γ A c maskExpr x rest env hCan) m
  | _ => rw [hmv] at hval; exact absurd hval False.elim

/-! ## 9. Safe Adjacent Statement Swapping (`swapAdjacent`) -/

def isAdvStmt : CoreStmt → Bool
  | .advChoose _ _ _ _ _ | .advGuess _ _ _ _ _ => true
  | _ => false

def isReturnStmt : CoreStmt → Bool
  | .returnBool _ => true
  | _ => false

def listDisjoint (xs ys : List String) : Bool :=
  xs.all (fun x => !memStr x ys)

def stmtUsesAny (vars : List String) (s : CoreStmt) : Bool :=
  vars.any (fun v => stmtUsesVar v s)

/-- Safe swap predicate: allows all independent sample/let/adv pairs, NEVER `adv ↔ adv` or `returnBool`. -/
def canSwapAdjacent (s1 s2 : CoreStmt) : Bool :=
  !isReturnStmt s1 &&
  !isReturnStmt s2 &&
  !(isAdvStmt s1 && isAdvStmt s2) &&
  listDisjoint (stmtDefs s1) (stmtDefs s2) &&
  !stmtUsesAny (stmtDefs s1) s2 &&
  !stmtUsesAny (stmtDefs s2) s1

theorem totalOutcomes_swapAdjacent (Γ : CycGroup) (A : CoreAdversary Γ)
    (s1 s2 : CoreStmt) (rest : CoreProg) (h : canSwapAdjacent s1 s2 = true) :
    totalOutcomes Γ A (s1 :: s2 :: rest) = totalOutcomes Γ A (s2 :: s1 :: rest) := by
  cases s1 <;> cases s2 <;> simp [canSwapAdjacent, isReturnStmt, isAdvStmt] at h <;>
    simp [totalOutcomes, Nat.mul_left_comm]

theorem evalProg_swapAdjacent (Γ : CycGroup) (A : CoreAdversary Γ) (env : Env Γ A)
    (s1 s2 : CoreStmt) (rest : CoreProg) (h : canSwapAdjacent s1 s2 = true) :
    evalProg Γ A env (s1 :: s2 :: rest) = evalProg Γ A env (s2 :: s1 :: rest) := by
  cases s1 <;> cases s2 <;>
    simp only [canSwapAdjacent, isReturnStmt, isAdvStmt, listDisjoint, stmtDefs, stmtUsesAny,
               stmtUsesVar, memStr, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
               Bool.and_true, Bool.or_false, Bool.not_true, Bool.not_false,
               Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_eq_true,
               Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h <;>
    try exact absurd h (by decide)
  -- 1. sampleScalar ↔ sampleScalar
  · rename_i v1 v2
    simp only [evalProg]
    rw [sumR_swap]
    apply sumR_congr; intro y _
    apply sumR_congr; intro x _
    rw [envSet_comm _ v1 v2 _ _ (Ne.symm h)]
  -- 2. sampleScalar ↔ sampleBool
  · rename_i v1 v2
    simp only [evalProg]
    rw [sumR_bsum_swap]
    apply bsum_congr; intro b
    apply sumR_congr; intro x _
    rw [envSet_comm _ v1 v2 _ _ (Ne.symm h)]
  -- 3. sampleScalar ↔ letBind
  · rename_i v1 v2 e2
    obtain ⟨hne, he2⟩ := h
    simp only [evalProg]
    apply sumR_congr; intro x _
    rw [evalExpr_envSet_unused _ _ _ _ _ _ he2, envSet_comm _ v1 v2 _ _ (Ne.symm hne)]
  -- 4. sampleScalar ↔ advChoose
  · rename_i v1 m0 m1 stOut stIn arg
    obtain ⟨⟨h1, h2, h3⟩, ⟨hst, harg⟩⟩ := h
    simp only [evalProg]
    have hste : ∀ x, evalExpr Γ A (envSet env v1 (.vScalar x)) stIn = evalExpr Γ A env stIn :=
      fun x => evalExpr_envSet_unused _ _ _ _ _ _ hst
    have harge : ∀ x, evalExpr Γ A (envSet env v1 (.vScalar x)) arg = evalExpr Γ A env arg :=
      fun x => evalExpr_envSet_unused _ _ _ _ _ _ harg
    simp only [hste, harge]
    cases evalExpr Γ A env stIn <;> cases evalExpr Γ A env arg <;>
      try (rw [sumR_const, Nat.mul_zero])
    rw [sumR_swap]
    apply sumR_congr; intro r _
    apply sumR_congr; intro x _
    rw [envSet_not_in_3 _ _ _ _ _ _ _ _ _ (Ne.symm h1) (Ne.symm h2) (Ne.symm h3)]
  -- 5. sampleScalar ↔ advGuess
  · rename_i v1 out stOut stIn c1 c2
    obtain ⟨⟨h1, h2⟩, ⟨⟨hst, hc1⟩, hc2⟩⟩ := h
    simp only [evalProg]
    have hste : ∀ x, evalExpr Γ A (envSet env v1 (.vScalar x)) stIn = evalExpr Γ A env stIn :=
      fun x => evalExpr_envSet_unused _ _ _ _ _ _ hst
    have hc1e : ∀ x, evalExpr Γ A (envSet env v1 (.vScalar x)) c1 = evalExpr Γ A env c1 :=
      fun x => evalExpr_envSet_unused _ _ _ _ _ _ hc1
    have hc2e : ∀ x, evalExpr Γ A (envSet env v1 (.vScalar x)) c2 = evalExpr Γ A env c2 :=
      fun x => evalExpr_envSet_unused _ _ _ _ _ _ hc2
    simp only [hste, hc1e, hc2e]
    cases evalExpr Γ A env stIn <;> cases evalExpr Γ A env c1 <;> cases evalExpr Γ A env c2 <;>
      try (rw [sumR_const, Nat.mul_zero])
    rw [sumR_swap]
    apply sumR_congr; intro r _
    apply sumR_congr; intro x _
    rw [envSet_not_in_2 _ _ _ _ _ _ _ (Ne.symm h1) (Ne.symm h2)]
  -- 6. sampleBool ↔ sampleScalar
  · rename_i v1 v2
    simp only [evalProg]
    rw [← sumR_bsum_swap]
    apply sumR_congr; intro x _
    apply bsum_congr; intro b
    rw [envSet_comm _ v1 v2 _ _ (Ne.symm h)]
  -- 7. sampleBool ↔ sampleBool
  · rename_i v1 v2
    simp only [evalProg]
    rw [bsum_swap]
    apply bsum_congr; intro b2
    apply bsum_congr; intro b1
    rw [envSet_comm _ v1 v2 _ _ (Ne.symm h)]
  -- 8. sampleBool ↔ letBind
  · rename_i v1 v2 e2
    obtain ⟨hne, he2⟩ := h
    simp only [evalProg]
    apply bsum_congr; intro b
    rw [evalExpr_envSet_unused _ _ _ _ _ _ he2, envSet_comm _ v1 v2 _ _ (Ne.symm hne)]
  -- 9. sampleBool ↔ advChoose
  · rename_i v1 m0 m1 stOut stIn arg
    obtain ⟨⟨h1, h2, h3⟩, ⟨hst, harg⟩⟩ := h
    simp only [evalProg]
    have hste : ∀ b, evalExpr Γ A (envSet env v1 (.vBool b)) stIn = evalExpr Γ A env stIn :=
      fun b => evalExpr_envSet_unused _ _ _ _ _ _ hst
    have harge : ∀ b, evalExpr Γ A (envSet env v1 (.vBool b)) arg = evalExpr Γ A env arg :=
      fun b => evalExpr_envSet_unused _ _ _ _ _ _ harg
    simp only [hste, harge]
    cases evalExpr Γ A env stIn <;> cases evalExpr Γ A env arg <;> try rfl
    rw [← sumR_bsum_swap]
    apply sumR_congr; intro r _
    apply bsum_congr; intro b
    rw [envSet_not_in_3 _ _ _ _ _ _ _ _ _ (Ne.symm h1) (Ne.symm h2) (Ne.symm h3)]
  -- 10. sampleBool ↔ advGuess
  · rename_i v1 out stOut stIn c1 c2
    obtain ⟨⟨h1, h2⟩, ⟨⟨hst, hc1⟩, hc2⟩⟩ := h
    simp only [evalProg]
    have hste : ∀ b, evalExpr Γ A (envSet env v1 (.vBool b)) stIn = evalExpr Γ A env stIn :=
      fun b => evalExpr_envSet_unused _ _ _ _ _ _ hst
    have hc1e : ∀ b, evalExpr Γ A (envSet env v1 (.vBool b)) c1 = evalExpr Γ A env c1 :=
      fun b => evalExpr_envSet_unused _ _ _ _ _ _ hc1
    have hc2e : ∀ b, evalExpr Γ A (envSet env v1 (.vBool b)) c2 = evalExpr Γ A env c2 :=
      fun b => evalExpr_envSet_unused _ _ _ _ _ _ hc2
    simp only [hste, hc1e, hc2e]
    cases evalExpr Γ A env stIn <;> cases evalExpr Γ A env c1 <;> cases evalExpr Γ A env c2 <;> try rfl
    rw [← sumR_bsum_swap]
    apply sumR_congr; intro r _
    apply bsum_congr; intro b1
    rw [envSet_not_in_2 _ _ _ _ _ _ _ (Ne.symm h1) (Ne.symm h2)]
  -- 11. letBind ↔ sampleScalar
  · rename_i v1 e1 v2
    obtain ⟨hne, he1⟩ := h
    simp only [evalProg]
    apply sumR_congr; intro x _
    rw [evalExpr_envSet_unused _ _ _ _ _ _ he1, envSet_comm _ v1 v2 _ _ (Ne.symm hne)]
  -- 12. letBind ↔ sampleBool
  · rename_i v1 e1 v2
    obtain ⟨hne, he1⟩ := h
    simp only [evalProg]
    apply bsum_congr; intro b
    rw [evalExpr_envSet_unused _ _ _ _ _ _ he1, envSet_comm _ v1 v2 _ _ (Ne.symm hne)]
  -- 13. letBind ↔ letBind
  · rename_i v1 e1 v2 e2
    obtain ⟨⟨hne, he2⟩, he1⟩ := h
    simp only [evalProg]
    rw [evalExpr_envSet_unused _ _ _ _ _ _ he2,
        evalExpr_envSet_unused _ _ _ _ _ _ he1,
        envSet_comm _ v1 v2 _ _ (Ne.symm hne)]
  -- 14. letBind ↔ advChoose
  · rename_i v1 e1 m0 m1 stOut stIn arg
    obtain ⟨⟨⟨h1, h2, h3⟩, ⟨hst, harg⟩⟩, ⟨he10, he11, he12⟩⟩ := h
    simp only [evalProg]
    rw [evalExpr_envSet_unused _ _ _ _ _ _ hst,
        evalExpr_envSet_unused _ _ _ _ _ _ harg]
    cases evalExpr Γ A env stIn <;> cases evalExpr Γ A env arg <;> try rfl
    apply sumR_congr; intro r _
    rw [evalExpr_envSet_unused _ _ _ _ _ _ he12,
        evalExpr_envSet_unused _ _ _ _ _ _ he11,
        evalExpr_envSet_unused _ _ _ _ _ _ he10,
        envSet_not_in_3 _ _ _ _ _ _ _ _ _ (Ne.symm h1) (Ne.symm h2) (Ne.symm h3)]
  -- 15. letBind ↔ advGuess
  · rename_i v1 e1 out stOut stIn c1 c2
    obtain ⟨⟨⟨h1, h2⟩, ⟨⟨hst, hc1⟩, hc2⟩⟩, ⟨he10, he11⟩⟩ := h
    simp only [evalProg]
    rw [evalExpr_envSet_unused _ _ _ _ _ _ hst,
        evalExpr_envSet_unused _ _ _ _ _ _ hc1,
        evalExpr_envSet_unused _ _ _ _ _ _ hc2]
    cases evalExpr Γ A env stIn <;> cases evalExpr Γ A env c1 <;> cases evalExpr Γ A env c2 <;> try rfl
    apply sumR_congr; intro r _
    rw [evalExpr_envSet_unused _ _ _ _ _ _ he11,
        evalExpr_envSet_unused _ _ _ _ _ _ he10,
        envSet_not_in_2 _ _ _ _ _ _ _ (Ne.symm h1) (Ne.symm h2)]
  -- 16. advChoose ↔ sampleScalar
  · rename_i m0 m1 stOut stIn arg v2
    obtain ⟨⟨h1, h2, h3⟩, ⟨hst, harg⟩⟩ := h
    simp only [evalProg]
    have hste : ∀ x, evalExpr Γ A (envSet env v2 (.vScalar x)) stIn = evalExpr Γ A env stIn :=
      fun x => evalExpr_envSet_unused _ _ _ _ _ _ hst
    have harge : ∀ x, evalExpr Γ A (envSet env v2 (.vScalar x)) arg = evalExpr Γ A env arg :=
      fun x => evalExpr_envSet_unused _ _ _ _ _ _ harg
    simp only [hste, harge]
    cases evalExpr Γ A env stIn <;> cases evalExpr Γ A env arg <;>
      try (rw [sumR_const, Nat.mul_zero])
    rw [sumR_swap]
    apply sumR_congr; intro x _
    apply sumR_congr; intro r _
    rw [← envSet_not_in_3 _ _ _ _ _ _ _ _ _ h1 h2 h3]
  -- 17. advChoose ↔ sampleBool
  · rename_i m0 m1 stOut stIn arg v2
    obtain ⟨⟨h1, h2, h3⟩, ⟨hst, harg⟩⟩ := h
    simp only [evalProg]
    have hste : ∀ b, evalExpr Γ A (envSet env v2 (.vBool b)) stIn = evalExpr Γ A env stIn :=
      fun b => evalExpr_envSet_unused _ _ _ _ _ _ hst
    have harge : ∀ b, evalExpr Γ A (envSet env v2 (.vBool b)) arg = evalExpr Γ A env arg :=
      fun b => evalExpr_envSet_unused _ _ _ _ _ _ harg
    simp only [hste, harge]
    cases evalExpr Γ A env stIn <;> cases evalExpr Γ A env arg <;> try rfl
    dsimp only
    rw [sumR_bsum_swap]
    apply bsum_congr; intro b
    apply sumR_congr; intro r _
    rw [← envSet_not_in_3 _ _ _ _ _ _ _ _ _ h1 h2 h3]
  -- 18. advChoose ↔ letBind
  · rename_i m0 m1 stOut stIn arg v2 e2
    obtain ⟨⟨⟨h1, h2, h3⟩, ⟨he20, he21, he22⟩⟩, ⟨hst, harg⟩⟩ := h
    simp only [evalProg]
    rw [evalExpr_envSet_unused _ _ _ _ _ _ hst,
        evalExpr_envSet_unused _ _ _ _ _ _ harg]
    cases evalExpr Γ A env stIn <;> cases evalExpr Γ A env arg <;> try rfl
    apply sumR_congr; intro r _
    rw [evalExpr_envSet_unused _ _ _ _ _ _ he22,
        evalExpr_envSet_unused _ _ _ _ _ _ he21,
        evalExpr_envSet_unused _ _ _ _ _ _ he20,
        ← envSet_not_in_3 _ _ _ _ _ _ _ _ _ h1 h2 h3]
  -- 19. advGuess ↔ sampleScalar
  · rename_i out stOut stIn c1 c2 v2
    obtain ⟨⟨h1, h2⟩, ⟨⟨hst, hc1⟩, hc2⟩⟩ := h
    simp only [evalProg]
    have hste : ∀ x, evalExpr Γ A (envSet env v2 (.vScalar x)) stIn = evalExpr Γ A env stIn :=
      fun x => evalExpr_envSet_unused _ _ _ _ _ _ hst
    have hc1e : ∀ x, evalExpr Γ A (envSet env v2 (.vScalar x)) c1 = evalExpr Γ A env c1 :=
      fun x => evalExpr_envSet_unused _ _ _ _ _ _ hc1
    have hc2e : ∀ x, evalExpr Γ A (envSet env v2 (.vScalar x)) c2 = evalExpr Γ A env c2 :=
      fun x => evalExpr_envSet_unused _ _ _ _ _ _ hc2
    simp only [hste, hc1e, hc2e]
    cases evalExpr Γ A env stIn <;> cases evalExpr Γ A env c1 <;> cases evalExpr Γ A env c2 <;>
      try (rw [sumR_const, Nat.mul_zero])
    rw [sumR_swap]
    apply sumR_congr; intro x _
    apply sumR_congr; intro r _
    rw [← envSet_not_in_2 _ _ _ _ _ _ _ h1 h2]
  -- 20. advGuess ↔ sampleBool
  · rename_i out stOut stIn c1 c2 v2
    obtain ⟨⟨h1, h2⟩, ⟨⟨hst, hc1⟩, hc2⟩⟩ := h
    simp only [evalProg]
    have hste : ∀ b, evalExpr Γ A (envSet env v2 (.vBool b)) stIn = evalExpr Γ A env stIn :=
      fun b => evalExpr_envSet_unused _ _ _ _ _ _ hst
    have hc1e : ∀ b, evalExpr Γ A (envSet env v2 (.vBool b)) c1 = evalExpr Γ A env c1 :=
      fun b => evalExpr_envSet_unused _ _ _ _ _ _ hc1
    have hc2e : ∀ b, evalExpr Γ A (envSet env v2 (.vBool b)) c2 = evalExpr Γ A env c2 :=
      fun b => evalExpr_envSet_unused _ _ _ _ _ _ hc2
    simp only [hste, hc1e, hc2e]
    cases evalExpr Γ A env stIn <;> cases evalExpr Γ A env c1 <;> cases evalExpr Γ A env c2 <;> try rfl
    dsimp only
    rw [sumR_bsum_swap]
    apply bsum_congr; intro b2
    apply sumR_congr; intro r _
    rw [← envSet_not_in_2 _ _ _ _ _ _ _ h1 h2]
  -- 21. advGuess ↔ letBind
  · rename_i out stOut stIn c1 c2 v2 e2
    obtain ⟨⟨⟨h1, h2⟩, ⟨he20, he21⟩⟩, ⟨⟨hst, hc1⟩, hc2⟩⟩ := h
    simp only [evalProg]
    rw [evalExpr_envSet_unused _ _ _ _ _ _ hst,
        evalExpr_envSet_unused _ _ _ _ _ _ hc1,
        evalExpr_envSet_unused _ _ _ _ _ _ hc2]
    cases evalExpr Γ A env stIn <;> cases evalExpr Γ A env c1 <;> cases evalExpr Γ A env c2 <;> try rfl
    apply sumR_congr; intro r _
    rw [evalExpr_envSet_unused _ _ _ _ _ _ he21,
        evalExpr_envSet_unused _ _ _ _ _ _ he20,
        ← envSet_not_in_2 _ _ _ _ _ _ _ h1 h2]

/-! ## 10. Verified Proof Steps (`CoreStepV3`) & Step Replayer -/

inductive CoreStepV3 where
  | alphaRename (stmtIdx : Nat) (newName : String)
  | inlineLet (stmtIdx : Nat)
  | dropDeadLet (stmtIdx : Nat)
  | rewriteExprAt (stmtIdx : Nat) (rule : AlgRule)
  | swapAdjacent (stmtIdx : Nat)
  | uniformGroupMask (stmtIdx : Nat) (maskExpr : CoreExpr)
  deriving Repr, DecidableEq

/-- Apply a transformation function at statement index `idx`, threading the static `TypeCtx`. -/
def applyAtCtx (ctx : TypeCtx) (idx : Nat) (f : TypeCtx → CoreProg → Option CoreProg) :
    CoreProg → Option CoreProg
  | p =>
    match idx, p with
    | 0, p => f ctx p
    | k + 1, s :: rest => (applyAtCtx (updateCtx ctx s) k f rest).map (s :: ·)
    | _ + 1, [] => none

theorem applyAtCtx_sound (Γ : CycGroup) (A : CoreAdversary Γ)
    (f : TypeCtx → CoreProg → Option CoreProg)
    (hf : ∀ ctx env p p', CtxHolds Γ A ctx env → f ctx p = some p' →
      evalProg Γ A env p = evalProg Γ A env p' ∧ totalOutcomes Γ A p = totalOutcomes Γ A p') :
    ∀ idx ctx env p p', CtxHolds Γ A ctx env → applyAtCtx ctx idx f p = some p' →
      evalProg Γ A env p = evalProg Γ A env p' ∧ totalOutcomes Γ A p = totalOutcomes Γ A p' := by
  intro idx
  induction idx with
  | zero =>
    intro ctx env p p' hctx h
    exact hf ctx env p p' hctx h
  | succ k ih =>
    intro ctx env p p' hctx h
    cases p with
    | nil => cases h
    | cons s rest =>
      simp only [applyAtCtx] at h
      cases hrec : applyAtCtx (updateCtx ctx s) k f rest with
      | none => rw [hrec] at h; cases h
      | some rest' =>
        rw [hrec] at h
        cases h
        cases s with
        | sampleScalar v =>
          have htot := (ih (updateCtx ctx (.sampleScalar v)) (envSet env v (.vScalar 0)) rest rest'
            (ctxHolds_set Γ A ctx env v (.vScalar 0) .tScalar hctx trivial) hrec).2
          constructor
          · simp only [evalProg]
            apply sumR_congr; intro x _
            exact (ih _ (envSet env v (.vScalar x)) rest rest'
              (ctxHolds_set Γ A ctx env v (.vScalar x) .tScalar hctx trivial) hrec).1
          · simp [totalOutcomes, htot]
        | sampleBool v =>
          have htot := (ih (updateCtx ctx (.sampleBool v)) (envSet env v (.vBool false)) rest rest'
            (ctxHolds_set Γ A ctx env v (.vBool false) .tBool hctx trivial) hrec).2
          constructor
          · simp only [evalProg]
            apply bsum_congr; intro b
            exact (ih _ (envSet env v (.vBool b)) rest rest'
              (ctxHolds_set Γ A ctx env v (.vBool b) .tBool hctx trivial) hrec).1
          · simp [totalOutcomes, htot]
        | letBind v e =>
          have hctx' : CtxHolds Γ A (updateCtx ctx (.letBind v e)) (envSet env v (evalExpr Γ A env e)) := by
            simp only [updateCtx]
            cases ht : inferExprType ctx e with
            | none => exact ctxHolds_remove Γ A ctx env v (evalExpr Γ A env e) hctx
            | some ty =>
              exact ctxHolds_set Γ A ctx env v (evalExpr Γ A env e) ty hctx
                (inferExprType_sound Γ A ctx env hctx e ty ht)
          have hpair := ih _ _ rest rest' hctx' hrec
          exact ⟨hpair.1, hpair.2⟩
        | advChoose m0 m1 stOut stIn arg =>
          have hctx_any : ∀ (x0 x1 : Γ.G) (st' : A.S),
              CtxHolds Γ A (updateCtx ctx (.advChoose m0 m1 stOut stIn arg))
                (envSet (envSet (envSet env m0 (.vGroup x0)) m1 (.vGroup x1)) stOut (.vState st')) := by
            intro x0 x1 st'
            exact ctxHolds_set _ _ _ _ _ _ .tState
              (ctxHolds_set _ _ _ _ _ _ .tGroup
                (ctxHolds_set _ _ _ _ _ _ .tGroup hctx trivial) trivial) trivial
          have htot := (ih _ _ rest rest' (hctx_any (Γ.exp 0) (Γ.exp 0) A.initState) hrec).2
          constructor
          · simp only [evalProg]
            cases evalExpr Γ A env stIn <;> cases evalExpr Γ A env arg <;> try rfl
            apply sumR_congr; intro r _
            exact (ih _ _ rest rest'
              (hctx_any (A.choose _ _ r).1 (A.choose _ _ r).2.1 (A.choose _ _ r).2.2) hrec).1
          · simp [totalOutcomes, htot]
        | advGuess out stOut stIn c1 c2 =>
          have hctx_any : ∀ (b : Bool) (st' : A.S),
              CtxHolds Γ A (updateCtx ctx (.advGuess out stOut stIn c1 c2))
                (envSet (envSet env out (.vBool b)) stOut (.vState st')) := by
            intro b st'
            exact ctxHolds_set _ _ _ _ _ _ .tState
              (ctxHolds_set _ _ _ _ _ _ .tBool hctx trivial) trivial
          have htot := (ih _ _ rest rest' (hctx_any false A.initState) hrec).2
          constructor
          · simp only [evalProg]
            cases evalExpr Γ A env stIn <;> cases evalExpr Γ A env c1 <;>
              cases evalExpr Γ A env c2 <;> try rfl
            apply sumR_congr; intro r _
            exact (ih _ _ rest rest'
              (hctx_any (A.guess _ _ _ r).1 (A.guess _ _ _ r).2) hrec).1
          · simp [totalOutcomes, htot]
        | returnBool e =>
          exact ⟨rfl, rfl⟩

def alphaRenameHere (newName : String) (_ctx : TypeCtx) : CoreProg → Option CoreProg
  | .sampleScalar old :: rest =>
    if old == newName then some (.sampleScalar old :: rest)
    else if !progUsesVar newName rest && progNoCapture old (.var newName) rest then
      some (.sampleScalar newName :: substProg old (.var newName) rest)
    else none
  | .sampleBool old :: rest =>
    if old == newName then some (.sampleBool old :: rest)
    else if !progUsesVar newName rest && progNoCapture old (.var newName) rest then
      some (.sampleBool newName :: substProg old (.var newName) rest)
    else none
  | .letBind old e :: rest =>
    if old == newName then some (.letBind old e :: rest)
    else if !progUsesVar newName rest && progNoCapture old (.var newName) rest then
      some (.letBind newName e :: substProg old (.var newName) rest)
    else none
  | _ => none

def inlineLetHere (_ctx : TypeCtx) : CoreProg → Option CoreProg
  | .letBind v e :: rest =>
    if progNoCapture v e rest then some (substProg v e rest) else none
  | _ => none

def dropDeadLetHere (_ctx : TypeCtx) : CoreProg → Option CoreProg
  | .letBind v _ :: rest =>
    if !progUsesVar v rest then some rest else none
  | _ => none

def rewriteExprHere (rule : AlgRule) (_ctx : TypeCtx) : CoreProg → Option CoreProg
  | s :: rest => some (rewriteStmtExpr rule s :: rest)
  | [] => none

def swapAdjacentHere (_ctx : TypeCtx) : CoreProg → Option CoreProg
  | s1 :: s2 :: rest =>
    if canSwapAdjacent s1 s2 then some (s2 :: s1 :: rest) else none
  | _ => none

def uniformGroupMaskHere (maskExpr : CoreExpr) (ctx : TypeCtx) : CoreProg → Option CoreProg
  | .sampleScalar c :: rest =>
    if isGroupExpr ctx maskExpr && !exprHasVar c maskExpr && progCanUnmask c maskExpr rest then
      some (.sampleScalar c :: unmaskProg c maskExpr rest)
    else none
  | _ => none

def applyStep (p : CoreProg) : CoreStepV3 → Option CoreProg
  | .alphaRename idx newName => applyAtCtx [] idx (alphaRenameHere newName) p
  | .inlineLet idx => applyAtCtx [] idx inlineLetHere p
  | .dropDeadLet idx => applyAtCtx [] idx dropDeadLetHere p
  | .rewriteExprAt idx rule => applyAtCtx [] idx (rewriteExprHere rule) p
  | .swapAdjacent idx => applyAtCtx [] idx swapAdjacentHere p
  | .uniformGroupMask idx maskExpr => applyAtCtx [] idx (uniformGroupMaskHere maskExpr) p

def applySteps (p : CoreProg) : List CoreStepV3 → Option CoreProg
  | [] => some p
  | st :: rest =>
    match applyStep p st with
    | some p' => applySteps p' rest
    | none => none

private theorem alphaRename_rest_eq (Γ : CycGroup) (A : CoreAdversary Γ)
    (env : Env Γ A) (old newName : String) (val : CoreVal Γ A) (rest : CoreProg)
    (hunused : progUsesVar newName rest = false)
    (hnc : progNoCapture old (.var newName) rest = true) :
    evalProg Γ A (envSet env newName val) (substProg old (.var newName) rest) =
    evalProg Γ A (envSet env old val) rest := by
  apply evalProg_substProg Γ A old (.var newName) rest _ _ hnc
  · intro x hxold hx
    have hxnew : x ≠ newName := by
      intro heq; subst heq; rw [hunused] at hx; cases hx
    rw [envSet_ne _ _ _ _ hxnew, envSet_ne _ _ _ _ hxold]
  · intro _
    simp [evalExpr, envSet]

theorem applyStep_sound (Γ : CycGroup) (A : CoreAdversary Γ)
    (p p' : CoreProg) (step : CoreStepV3) (h : applyStep p step = some p') :
    evalProg Γ A emptyEnv p = evalProg Γ A emptyEnv p' ∧
    totalOutcomes Γ A p = totalOutcomes Γ A p' := by
  cases step with
  | alphaRename idx newName =>
    apply applyAtCtx_sound Γ A (alphaRenameHere newName) _ idx [] emptyEnv p p'
      (ctxHolds_empty Γ A) h
    intro ctx env q q' _ hstep
    cases q with
    | nil => cases hstep
    | cons s rest =>
      cases s <;> simp only [alphaRenameHere] at hstep <;> try cases hstep
      · rename_i old
        by_cases heq : old = newName
        · subst heq; simp at hstep; subst hstep; exact ⟨rfl, rfl⟩
        · simp only [beq_iff_eq, heq, ↓reduceIte] at hstep
          split at hstep
          · rename_i hcond
            cases hstep
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
            constructor
            · simp only [evalProg]
              apply sumR_congr; intro x _
              exact (alphaRename_rest_eq Γ A env old newName (.vScalar x) rest hcond.1 hcond.2).symm
            · simp [totalOutcomes, totalOutcomes_substProg]
          · cases hstep
      · rename_i old
        by_cases heq : old = newName
        · subst heq; simp at hstep; subst hstep; exact ⟨rfl, rfl⟩
        · simp only [beq_iff_eq, heq, ↓reduceIte] at hstep
          split at hstep
          · rename_i hcond
            cases hstep
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
            constructor
            · simp only [evalProg]
              apply bsum_congr; intro b
              exact (alphaRename_rest_eq Γ A env old newName (.vBool b) rest hcond.1 hcond.2).symm
            · simp [totalOutcomes, totalOutcomes_substProg]
          · cases hstep
      · rename_i old e
        by_cases heq : old = newName
        · subst heq; simp at hstep; subst hstep; exact ⟨rfl, rfl⟩
        · simp only [beq_iff_eq, heq, ↓reduceIte] at hstep
          split at hstep
          · rename_i hcond
            cases hstep
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
            constructor
            · simp only [evalProg]
              exact (alphaRename_rest_eq Γ A env old newName (evalExpr Γ A env e) rest hcond.1 hcond.2).symm
            · simp [totalOutcomes, totalOutcomes_substProg]
          · cases hstep
  | inlineLet idx =>
    apply applyAtCtx_sound Γ A inlineLetHere _ idx [] emptyEnv p p'
      (ctxHolds_empty Γ A) h
    intro ctx env q q' _ hstep
    cases q with
    | nil => cases hstep
    | cons s rest =>
      cases s <;> simp only [inlineLetHere] at hstep <;> try cases hstep
      rename_i v e
      split at hstep
      · rename_i hnc
        cases hstep
        constructor
        · simp only [evalProg]
          symm
          apply evalProg_substProg Γ A v e rest env (envSet env v (evalExpr Γ A env e)) hnc
          · intro x hxv _; exact (envSet_ne _ _ _ _ hxv).symm
          · intro _; simp [envSet]
        · simp [totalOutcomes, totalOutcomes_substProg]
      · cases hstep
  | dropDeadLet idx =>
    apply applyAtCtx_sound Γ A dropDeadLetHere _ idx [] emptyEnv p p'
      (ctxHolds_empty Γ A) h
    intro ctx env q q' _ hstep
    cases q with
    | nil => cases hstep
    | cons s rest =>
      cases s <;> simp only [dropDeadLetHere] at hstep <;> try cases hstep
      rename_i v e
      split at hstep
      · rename_i hunused
        cases hstep
        simp only [Bool.not_eq_true'] at hunused
        exact ⟨evalProg_envSet_unused Γ A env v (evalExpr Γ A env e) q' hunused, rfl⟩
      · cases hstep
  | rewriteExprAt idx rule =>
    apply applyAtCtx_sound Γ A (rewriteExprHere rule) _ idx [] emptyEnv p p'
      (ctxHolds_empty Γ A) h
    intro ctx env q q' _ hstep
    cases q with
    | nil => cases hstep
    | cons s rest =>
      simp only [rewriteExprHere] at hstep
      cases hstep
      exact ⟨(evalProg_rewriteStmtExpr Γ A env rule s rest).symm,
             (totalOutcomes_rewriteStmtExpr Γ A rule s rest).symm⟩
  | swapAdjacent idx =>
    apply applyAtCtx_sound Γ A swapAdjacentHere _ idx [] emptyEnv p p'
      (ctxHolds_empty Γ A) h
    intro ctx env q q' _ hstep
    cases q with
    | nil => cases hstep
    | cons s1 tl =>
      cases tl with
      | nil => cases hstep
      | cons s2 rest =>
        simp only [swapAdjacentHere] at hstep
        split at hstep
        · rename_i hcan
          cases hstep
          exact ⟨evalProg_swapAdjacent Γ A env s1 s2 rest hcan,
                 totalOutcomes_swapAdjacent Γ A s1 s2 rest hcan⟩
        · cases hstep
  | uniformGroupMask idx maskExpr =>
    apply applyAtCtx_sound Γ A (uniformGroupMaskHere maskExpr) _ idx [] emptyEnv p p'
      (ctxHolds_empty Γ A) h
    intro ctx env q q' hctx hstep
    cases q with
    | nil => cases hstep
    | cons s rest =>
      cases s <;> simp only [uniformGroupMaskHere] at hstep <;> try cases hstep
      rename_i c
      split at hstep
      · rename_i hcond
        cases hstep
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact ⟨evalProg_uniformGroupMask Γ A ctx env hctx c maskExpr rest
                hcond.1.1 hcond.1.2 hcond.2,
               by simp [totalOutcomes, totalOutcomes_unmaskProg]⟩
      · cases hstep

theorem applySteps_sound (Γ : CycGroup) (A : CoreAdversary Γ)
    (steps : List CoreStepV3) (p p' : CoreProg) (h : applySteps p steps = some p') :
    evalProg Γ A emptyEnv p = evalProg Γ A emptyEnv p' ∧
    totalOutcomes Γ A p = totalOutcomes Γ A p' := by
  induction steps generalizing p with
  | nil =>
    cases h; exact ⟨rfl, rfl⟩
  | cons st rest ih =>
    simp only [applySteps] at h
    cases h1 : applyStep p st with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h
      obtain ⟨he1, ht1⟩ := applyStep_sound Γ A p p1 st h1
      obtain ⟨he2, ht2⟩ := ih p1 h
      exact ⟨he1.trans he2, ht1.trans ht2⟩

/-! ## 11. Equivalence Checker, Ideal-Half Checker, and `ReductionCertV3` Soundness -/

def checkEquivSteps (p1 p2 : CoreProg) (steps : List CoreStepV3) : Bool :=
  match applySteps p1 steps with
  | some pFinal => decide (pFinal = p2)
  | none => false

theorem checkEquivSteps_sound (p1 p2 : CoreProg) (steps : List CoreStepV3)
    (h : checkEquivSteps p1 p2 steps = true)
    (Γ : CycGroup) (A : CoreAdversary Γ) :
    evalProg Γ A emptyEnv p1 = evalProg Γ A emptyEnv p2 ∧
    totalOutcomes Γ A p1 = totalOutcomes Γ A p2 := by
  simp only [checkEquivSteps] at h
  cases hap : applySteps p1 steps with
  | none => rw [hap] at h; cases h
  | some pFinal =>
    rw [hap] at h
    have heq : pFinal = p2 := of_decide_eq_true h
    subst heq
    exact applySteps_sound Γ A steps p1 pFinal hap

/-- Terminal pattern for exact probability 1/2: `[sampleBool b, returnBool (eqBool out b)]`
    (or `eqBool b out`) where `out` is a well-typed boolean distinct from `b`. -/
def isIdealTerminal (ctx : TypeCtx) : CoreProg → Bool
  | [.sampleBool b, .returnBool (.eqBool (.var x) (.var y))] =>
    (x == b && y != b && ctxLookup ctx y == some .tBool) ||
    (y == b && x != b && ctxLookup ctx x == some .tBool)
  | _ => false

/-- Recursively verifies well-typedness of every adversary call and termination in `isIdealTerminal`. -/
def checkIdealTail (ctx : TypeCtx) (p : CoreProg) : Bool :=
  if isIdealTerminal ctx p then true
  else match p with
    | .sampleScalar v :: rest =>
      checkIdealTail (ctxSet ctx v .tScalar) rest
    | .sampleBool v :: rest =>
      checkIdealTail (ctxSet ctx v .tBool) rest
    | .letBind v e :: rest =>
      checkIdealTail (updateCtx ctx (.letBind v e)) rest
    | .advChoose m0 m1 stOut stIn arg :: rest =>
      if (inferExprType ctx stIn == some .tState) && (inferExprType ctx arg == some .tGroup) then
        checkIdealTail (ctxSet (ctxSet (ctxSet ctx m0 .tGroup) m1 .tGroup) stOut .tState) rest
      else false
    | .advGuess out stOut stIn c1 c2 :: rest =>
      if (inferExprType ctx stIn == some .tState) &&
         (inferExprType ctx c1 == some .tGroup) &&
         (inferExprType ctx c2 == some .tGroup) then
        checkIdealTail (ctxSet (ctxSet ctx out .tBool) stOut .tState) rest
      else false
    | _ => false

theorem isIdealTerminal_sound (Γ : CycGroup) (A : CoreAdversary Γ)
    (ctx : TypeCtx) (env : Env Γ A) (hctx : CtxHolds Γ A ctx env)
    (p : CoreProg) (hterm : isIdealTerminal ctx p = true) :
    2 * evalProg Γ A env p = totalOutcomes Γ A p := by
  simp only [isIdealTerminal] at hterm
  split at hterm
  · rename_i b x y
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hterm
    rcases hterm with ⟨⟨rfl, hne⟩, hl⟩ | ⟨⟨rfl, hne⟩, hl⟩
    · have hval := hctx y .tBool hl
      cases hvy : env y <;> rw [hvy] at hval <;> try exact absurd hval False.elim
      rename_i bv
      simp only [evalProg, totalOutcomes, bsum, evalExpr, envSet_eq,
                 envSet_ne _ _ _ _ hne, hvy]
      rw [ind_pair_left bv]
    · have hval := hctx x .tBool hl
      cases hvx : env x <;> rw [hvx] at hval <;> try exact absurd hval False.elim
      rename_i bv
      simp only [evalProg, totalOutcomes, bsum, evalExpr, envSet_eq,
                 envSet_ne _ _ _ _ hne, hvx]
      rw [ind_pair bv]
  · cases hterm

theorem checkIdealTail_sound (Γ : CycGroup) (A : CoreAdversary Γ)
    (p : CoreProg) (ctx : TypeCtx) (env : Env Γ A)
    (hctx : CtxHolds Γ A ctx env) (h : checkIdealTail ctx p = true) :
    2 * evalProg Γ A env p = totalOutcomes Γ A p := by
  induction p generalizing ctx env with
  | nil => cases h
  | cons s rest ih =>
    unfold checkIdealTail at h
    by_cases hterm : isIdealTerminal ctx (s :: rest) = true
    · exact isIdealTerminal_sound Γ A ctx env hctx (s :: rest) hterm
    · simp only [hterm, ↓reduceIte] at h
      cases s with
      | sampleScalar v =>
        dsimp only at h
        simp only [evalProg, totalOutcomes]
        rw [← sumR_mul_left,
            sumR_congr (g := fun _ => totalOutcomes Γ A rest) (fun x _ =>
              ih (ctxSet ctx v .tScalar) (envSet env v (.vScalar x))
                (ctxHolds_set Γ A ctx env v (.vScalar x) .tScalar hctx trivial) h),
            sumR_const]
      | sampleBool v =>
        dsimp only at h
        simp only [evalProg, totalOutcomes, bsum]
        have hf := ih (ctxSet ctx v .tBool) (envSet env v (.vBool false))
          (ctxHolds_set Γ A ctx env v (.vBool false) .tBool hctx trivial) h
        have ht := ih (ctxSet ctx v .tBool) (envSet env v (.vBool true))
          (ctxHolds_set Γ A ctx env v (.vBool true) .tBool hctx trivial) h
        omega
      | letBind v e =>
        dsimp only at h
        simp only [evalProg, totalOutcomes]
        have hctx' : CtxHolds Γ A (updateCtx ctx (.letBind v e)) (envSet env v (evalExpr Γ A env e)) := by
          simp only [updateCtx]
          cases ht : inferExprType ctx e with
          | none => exact ctxHolds_remove Γ A ctx env v (evalExpr Γ A env e) hctx
          | some ty =>
            exact ctxHolds_set Γ A ctx env v (evalExpr Γ A env e) ty hctx
              (inferExprType_sound Γ A ctx env hctx e ty ht)
        exact ih _ _ hctx' h
      | advChoose m0 m1 stOut stIn arg =>
        by_cases hcond : ((inferExprType ctx stIn == some .tState) && (inferExprType ctx arg == some .tGroup)) = true
        · simp only [hcond, ↓reduceIte] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨hstTy, hargTy⟩ := hcond
          have hstV := inferExprType_sound Γ A ctx env hctx stIn .tState hstTy
          have hargV := inferExprType_sound Γ A ctx env hctx arg .tGroup hargTy
          simp only [evalProg, totalOutcomes]
          cases hstE : evalExpr Γ A env stIn <;> rw [hstE] at hstV <;> try exact absurd hstV False.elim
          cases hargE : evalExpr Γ A env arg <;> rw [hargE] at hargV <;> try exact absurd hargV False.elim
          rename_i st g
          rw [← sumR_mul_left]
          rw [sumR_congr (g := fun _ => totalOutcomes Γ A rest) (fun r _ =>
            ih _ _
              (ctxHolds_set Γ A _ _ stOut (.vState (A.choose st g r).2.2) .tState
                (ctxHolds_set Γ A _ _ m1 (.vGroup (A.choose st g r).2.1) .tGroup
                  (ctxHolds_set Γ A ctx env m0 (.vGroup (A.choose st g r).1) .tGroup hctx trivial)
                  trivial)
                trivial)
              h)]
          rw [sumR_const]
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
      | advGuess out stOut stIn c1 c2 =>
        by_cases hcond : ((inferExprType ctx stIn == some .tState) &&
            (inferExprType ctx c1 == some .tGroup) &&
            (inferExprType ctx c2 == some .tGroup)) = true
        · simp only [hcond, ↓reduceIte] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨⟨hstTy, hc1Ty⟩, hc2Ty⟩ := hcond
          have hstV := inferExprType_sound Γ A ctx env hctx stIn .tState hstTy
          have hc1V := inferExprType_sound Γ A ctx env hctx c1 .tGroup hc1Ty
          have hc2V := inferExprType_sound Γ A ctx env hctx c2 .tGroup hc2Ty
          simp only [evalProg, totalOutcomes]
          cases hstE : evalExpr Γ A env stIn <;> rw [hstE] at hstV <;> try exact absurd hstV False.elim
          cases hc1E : evalExpr Γ A env c1 <;> rw [hc1E] at hc1V <;> try exact absurd hc1V False.elim
          cases hc2E : evalExpr Γ A env c2 <;> rw [hc2E] at hc2V <;> try exact absurd hc2V False.elim
          rename_i st g1 g2
          rw [← sumR_mul_left]
          rw [sumR_congr (g := fun _ => totalOutcomes Γ A rest) (fun r _ =>
            ih _ _
              (ctxHolds_set Γ A _ _ stOut (.vState (A.guess st g1 g2 r).2) .tState
                (ctxHolds_set Γ A ctx env out (.vBool (A.guess st g1 g2 r).1) .tBool hctx trivial)
                trivial)
              h)]
          rw [sumR_const]
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
      | returnBool _ => cases h

def checkIdealHalf (prog : CoreProg) (steps : List CoreStepV3) : Bool :=
  match applySteps prog steps with
  | some pFinal => checkIdealTail [] pFinal
  | none => false

theorem checkIdealHalf_sound (prog : CoreProg) (steps : List CoreStepV3)
    (h : checkIdealHalf prog steps = true)
    (Γ : CycGroup) (A : CoreAdversary Γ) :
    2 * evalProg Γ A emptyEnv prog = totalOutcomes Γ A prog := by
  simp only [checkIdealHalf] at h
  cases hap : applySteps prog steps with
  | none => rw [hap] at h; cases h
  | some pFinal =>
    rw [hap] at h
    obtain ⟨he, ht⟩ := applySteps_sound Γ A steps prog pFinal hap
    rw [he, ht]
    exact checkIdealTail_sound Γ A pFinal [] emptyEnv (ctxHolds_empty Γ A) h

/-- Check whether `eReal` and `eIdeal` arise from instantiating the EXACT SAME DDH
    reduction expression with `(X, Y, Z) = (g^a, g^b, g^(a*b))` vs `(g^a, g^b, g^c)`,
    ensuring exponents `a`, `b`, and `c` are NEVER accessed directly outside the DDH
    challenge tuple (`R2-LEAN-03`). -/
def ddhExprLinked (a b c : String) : CoreExpr → CoreExpr → Bool
  | .gExp (.var x1), .gExp (.var x2) =>
      if x1 == a && x2 == a then true
      else if x1 == b && x2 == b then true
      else x1 == x2 && x1 != a && x1 != b && x1 != c
  | .gExp (.natMul (.var x1) (.var y1)), .gExp (.var z2) =>
      ((x1 == a && y1 == b) || (x1 == b && y1 == a)) && z2 == c
  | .var x1, .var x2 =>
      x1 == x2 && x1 != a && x1 != b && x1 != c
  | .natLit n1, .natLit n2 => n1 == n2
  | .boolLit b1, .boolLit b2 => b1 == b2
  | .gGen, .gGen => true
  | .advInit, .advInit => true
  | .gExp e1, .gExp e2 => ddhExprLinked a b c e1 e2
  | .gPow x1 y1, .gPow x2 y2 => ddhExprLinked a b c x1 x2 && ddhExprLinked a b c y1 y2
  | .gMul x1 y1, .gMul x2 y2 => ddhExprLinked a b c x1 x2 && ddhExprLinked a b c y1 y2
  | .gInv e1, .gInv e2 => ddhExprLinked a b c e1 e2
  | .natAdd x1 y1, .natAdd x2 y2 => ddhExprLinked a b c x1 x2 && ddhExprLinked a b c y1 y2
  | .natMul x1 y1, .natMul x2 y2 => ddhExprLinked a b c x1 x2 && ddhExprLinked a b c y1 y2
  | .pair x1 y1, .pair x2 y2 => ddhExprLinked a b c x1 x2 && ddhExprLinked a b c y1 y2
  | .fst e1, .fst e2 => ddhExprLinked a b c e1 e2
  | .snd e1, .snd e2 => ddhExprLinked a b c e1 e2
  | .eqBool x1 y1, .eqBool x2 y2 => ddhExprLinked a b c x1 x2 && ddhExprLinked a b c y1 y2
  | .eqGroup x1 y1, .eqGroup x2 y2 => ddhExprLinked a b c x1 x2 && ddhExprLinked a b c y1 y2
  | .ite c1 t1 f1, .ite c2 t2 f2 =>
      ddhExprLinked a b c c1 c2 && ddhExprLinked a b c t1 t2 && ddhExprLinked a b c f1 f2
  | _, _ => false

/-- Check whether two statements arise from the same DDH reduction body under
    `(g^a, g^b, g^(a*b))` vs `(g^a, g^b, g^c)`, forbidding overwriting `a`, `b`, `c`. -/
def ddhStmtLinked (a b c : String) : CoreStmt → CoreStmt → Bool
  | .sampleScalar v1, .sampleScalar v2 =>
      v1 == v2 && v1 != a && v1 != b && v1 != c
  | .sampleBool v1, .sampleBool v2 =>
      v1 == v2 && v1 != a && v1 != b && v1 != c
  | .letBind v1 e1, .letBind v2 e2 =>
      v1 == v2 && v1 != a && v1 != b && v1 != c && ddhExprLinked a b c e1 e2
  | .advChoose m0_1 m1_1 s1 stIn1 arg1, .advChoose m0_2 m1_2 s2 stIn2 arg2 =>
      m0_1 == m0_2 && m1_1 == m1_2 && s1 == s2 &&
      m0_1 != a && m0_1 != b && m0_1 != c &&
      m1_1 != a && m1_1 != b && m1_1 != c &&
      s1 != a && s1 != b && s1 != c &&
      ddhExprLinked a b c stIn1 stIn2 && ddhExprLinked a b c arg1 arg2
  | .advGuess o1 s1 stIn1 c1_1 c2_1, .advGuess o2 s2 stIn2 c1_2 c2_2 =>
      o1 == o2 && s1 == s2 &&
      o1 != a && o1 != b && o1 != c &&
      s1 != a && s1 != b && s1 != c &&
      ddhExprLinked a b c stIn1 stIn2 &&
      ddhExprLinked a b c c1_1 c1_2 &&
      ddhExprLinked a b c c2_1 c2_2
  | .returnBool e1, .returnBool e2 => ddhExprLinked a b c e1 e2
  | _, _ => false

def ddhProgBodyLinked (a b c : String) : CoreProg → CoreProg → Bool
  | [], [] => true
  | s1 :: r1, s2 :: r2 => ddhStmtLinked a b c s1 s2 && ddhProgBodyLinked a b c r1 r2
  | _, _ => false

/-- Shared-reduction structural link verifier (`R2-LEAN-03`):
    verifies that `ddhRealComposed` and `ddhIdealComposed` arise from composing the
    EXACT SAME reduction body `R(X, Y, Z)` with DDH-Real `(g^a, g^b, g^(a*b))` vs
    DDH-Ideal `(g^a, g^b, g^c)` (rejecting decoupled pairs such as `realGame = [return true]`). -/
def checkDdhSharedReduction (ddhReal ddhIdeal : CoreProg) : Bool :=
  match ddhReal, ddhIdeal with
  | .sampleScalar a1 :: .sampleScalar b1 :: bodyReal,
    .sampleScalar a2 :: .sampleScalar b2 :: .sampleScalar c :: bodyIdeal =>
      a1 == a2 && b1 == b2 &&
      a1 != b1 && c != a1 && c != b1 &&
      !bodyReal.isEmpty &&
      ddhProgBodyLinked a1 b1 c bodyReal bodyIdeal
  | _, _ => false

/-! ## 12. Kernel-Reducible Metadata & `trusted_instance` Validation (`DS:EXT-GW5-130`, `Opus:RT-4-7`) -/

/-- Returns `true` iff `c` is a Unicode `White_Space` character, matching Rust `char::is_whitespace()`. -/
def isWsChar (c : Char) : Bool :=
  let n := c.toNat
  (n >= 0x0009 && n <= 0x000D) ||
  n == 0x0020 ||
  n == 0x0085 ||
  n == 0x00A0 ||
  n == 0x1680 ||
  (n >= 0x2000 && n <= 0x200A) ||
  n == 0x2028 ||
  n == 0x2029 ||
  n == 0x202F ||
  n == 0x205F ||
  n == 0x3000

def isBlankStr (s : String) : Bool :=
  s.data.all isWsChar

def asciiToUpperChar (c : Char) : Char :=
  let n := c.toNat
  if 97 ≤ n && n ≤ 122 then Char.ofNat (n - 32) else c

def asciiToLowerChar (c : Char) : Char :=
  let n := c.toNat
  if 65 ≤ n && n ≤ 90 then Char.ofNat (n + 32) else c

def isAsciiAlphaNum (c : Char) : Bool :=
  let n := c.toNat
  (97 ≤ n && n ≤ 122) || (65 ≤ n && n ≤ 90) || (48 ≤ n && n ≤ 57)

def strToUpper (s : String) : String :=
  String.mk (s.data.map asciiToUpperChar)

def listStartsWith {α : Type} [BEq α] : List α → List α → Bool
  | _, [] => true
  | [], _ :: _ => false
  | x :: xs, p :: ps => (x == p) && listStartsWith xs ps

def strStartsWith (s pfx : String) : Bool :=
  listStartsWith s.data pfx.data

def dropLeadingWs : List Char → List Char
  | [] => []
  | c :: cs => if isWsChar c then dropLeadingWs cs else c :: cs

def trimChars (cs : List Char) : List Char :=
  (dropLeadingWs (dropLeadingWs cs).reverse).reverse

def splitOnceCharsAux (sep : List Char) (revAcc : List Char) :
    List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs =>
    if listStartsWith (c :: cs) sep then
      some (revAcc.reverse, (c :: cs).drop sep.length)
    else
      splitOnceCharsAux sep (c :: revAcc) cs

def splitOnceChars (sep : List Char) (hay : List Char) : Option (List Char × List Char) :=
  if sep.isEmpty then none else splitOnceCharsAux sep [] hay

def ddhAssumptionOk (s : String) : Bool :=
  let u := strToUpper s
  (u == "DDH") || strStartsWith u "DDH("

def isKnownPrimeOrderGroupNorm (norm : String) : Bool :=
  norm == "p192" || norm == "nistp192" || norm == "secp192r1" ||
  norm == "p224" || norm == "nistp224" || norm == "secp224r1" ||
  norm == "p256" || norm == "nistp256" || norm == "secp256r1" ||
  norm == "p384" || norm == "nistp384" || norm == "secp384r1" ||
  norm == "p521" || norm == "nistp521" || norm == "secp521r1" ||
  norm == "secp256k1" || norm == "ristretto255" || norm == "decaf448" ||
  norm == "pallas" || norm == "vesta" || norm == "starkcurve" || norm == "bn254"

/-- Exact Lean 4 mirror of Rust `validate_trusted_instance_v3` (`DS:EXT-GW5-130`):
    accepts only genuine prime-order (cofactor-1) groups, rejecting cofactor > 1
    curves (`Curve25519`, `Ed25519`, `X25519`, `Curve448`, `Ed448`, `X448`,
    `BabyJubJub`, `JubJub`), raw `BLS12-381`, `Goldilocks`, and unknown/composite groups. -/
def validateTrustedInstanceV3 (inst : String) : Bool :=
  let trimmed := trimChars inst.data
  if trimmed.isEmpty then
    false
  else
    let (rawGroup, boundOk) :=
      match splitOnceChars " satisfies ".data trimmed with
      | some (lhs, rhs) =>
        let b := String.mk (trimChars rhs)
        (trimChars lhs,
          b == "PrimeOrderGroup" || b == "CyclicGroup" ||
          b == "EllipticCurve" || b == "PrimeOrderCyclicGroup")
      | none => (trimmed, true)
    if !boundOk then
      false
    else
      let (groupToken, nsOk) :=
        match splitOnceChars ".".data rawGroup with
        | some (ns, g) =>
          let nsLower := String.mk ((trimChars ns).map asciiToLowerChar)
          (trimChars g,
            nsLower == "curve" || nsLower == "group" ||
            nsLower == "curves" || nsLower == "groups" || nsLower == "ec")
        | none => (rawGroup, true)
      if !nsOk || groupToken.isEmpty then
        false
      else if !groupToken.all (fun c => isAsciiAlphaNum c || c == '-' || c == '_') then
        false
      else
        let norm := String.mk ((groupToken.filter isAsciiAlphaNum).map asciiToLowerChar)
        isKnownPrimeOrderGroupNorm norm

def validateTrustedInstanceOpt : Option String → Bool
  | none => true
  | some inst => validateTrustedInstanceV3 inst

/-- V3 Reduction Certificate binding metadata, optional `trustedInstance`, real game,
    DDH-real/DDH-ideal compositions, step witnesses, and source Core digest. -/
structure ReductionCertV3 where
  schemaVersion : Nat := 3
  theoremName : String := "ind_cpa_ddh"
  schemeName : String := "PKE"
  notionName : String := "IND_CPA"
  assumptionName : String := "DDH"
  reductionName : String := "R"
  costSummary : String := "t(R) = t(A)"
  trustedInstance : Option String := none
  realGame : CoreProg
  ddhRealComposed : CoreProg
  ddhIdealComposed : CoreProg
  realSteps : List CoreStepV3
  idealSteps : List CoreStepV3
  coreDigest : String
  deriving Repr, DecidableEq

/-- Top-level V3 DDH reduction certificate checker (`R2-LEAN-03`, `DS:EXT-GW5-130`, `Opus:RT-4-7`):
    1. `schemaVersion == 3`, non-blank metadata, `notionName == "IND_CPA"`, `assumptionName` is `DDH`/`DDH(...)`;
    2. `trustedInstance` (when present) passes `validateTrustedInstanceV3`;
    3. Non-blank `coreDigest`;
    4. Shared-reduction structural linking between `ddhRealComposed` and `ddhIdealComposed`;
    5. Verified step-by-step equivalence `realGame ≡ ddhRealComposed`;
    6. Verified ideal-half balance `Pr[ddhIdealComposed = 1] = 1/2`. -/
def checkReductionCertV3 (cert : ReductionCertV3) : Bool :=
  (cert.schemaVersion == 3) &&
  !isBlankStr cert.theoremName &&
  !isBlankStr cert.schemeName &&
  (cert.notionName == "IND_CPA") &&
  ddhAssumptionOk cert.assumptionName &&
  !isBlankStr cert.reductionName &&
  !isBlankStr cert.costSummary &&
  validateTrustedInstanceOpt cert.trustedInstance &&
  !isBlankStr cert.coreDigest &&
  checkDdhSharedReduction cert.ddhRealComposed cert.ddhIdealComposed &&
  checkEquivSteps cert.realGame cert.ddhRealComposed cert.realSteps &&
  checkIdealHalf cert.ddhIdealComposed cert.idealSteps

/-- Main Soundness Theorem for V3 Reduction Certificates:
    For EVERY lawful cyclic group `Γ` and EVERY isolated stateful randomized adversary `A`,
    a verified `ReductionCertV3` guarantees exact equivalence of the real experiment with the
    reduction on DDH-real, and exact probability `1/2` on DDH-ideal. -/
theorem checkReductionCertV3_sound (cert : ReductionCertV3)
    (h : checkReductionCertV3 cert = true)
    (Γ : CycGroup) (A : CoreAdversary Γ) :
    evalProg Γ A emptyEnv cert.realGame = evalProg Γ A emptyEnv cert.ddhRealComposed ∧
    2 * evalProg Γ A emptyEnv cert.ddhIdealComposed = totalOutcomes Γ A cert.ddhIdealComposed := by
  simp only [checkReductionCertV3, Bool.and_eq_true] at h
  exact ⟨(checkEquivSteps_sound cert.realGame cert.ddhRealComposed cert.realSteps h.1.2 Γ A).1,
         checkIdealHalf_sound cert.ddhIdealComposed cert.idealSteps h.2 Γ A⟩

/-- Strengthened linked soundness theorem (`R2-LEAN-03`):
    in addition to `checkReductionCertV3_sound`, guarantees non-empty `coreDigest` and
    shared-reduction structural linking (`checkDdhSharedReduction = true`). -/
theorem checkReductionCertV3_ddh_linked_sound (cert : ReductionCertV3)
    (h : checkReductionCertV3 cert = true)
    (Γ : CycGroup) (A : CoreAdversary Γ) :
    cert.coreDigest ≠ "" ∧
    checkDdhSharedReduction cert.ddhRealComposed cert.ddhIdealComposed = true ∧
    evalProg Γ A emptyEnv cert.realGame = evalProg Γ A emptyEnv cert.ddhRealComposed ∧
    2 * evalProg Γ A emptyEnv cert.ddhIdealComposed = totalOutcomes Γ A cert.ddhIdealComposed := by
  simp only [checkReductionCertV3, Bool.and_eq_true, Bool.not_eq_true'] at h
  have hne : cert.coreDigest ≠ "" := by
    intro heq
    have hblank := h.1.1.1.2
    rw [heq] at hblank
    simp [isBlankStr] at hblank
  exact ⟨hne, h.1.1.2,
    (checkEquivSteps_sound cert.realGame cert.ddhRealComposed cert.realSteps h.1.2 Γ A).1,
    checkIdealHalf_sound cert.ddhIdealComposed cert.idealSteps h.2 Γ A⟩

end ProofOven.Kernel.CoreV3
