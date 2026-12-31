/-
  ProofOven.Kernel.CryptoExpr
  Zero-TCB deep-embedded cryptographic expression AST (`CryptoExpr`), verified
  pattern-matching & substitution engine (`matchPat`, `substExpr`, `applyRule`),
  canonical 152-rule AST rewrite table, and verified replayer (`replayCryptoExprSteps`).
  Takes `proofoven-rewrite` completely out of the L3 Trusted Computing Base.
  Tier-A kernel leaf module (zero Mathlib imports, zero `sorry`, standard axioms only).
-/

namespace ProofOven.Kernel

/-- Returns `true` iff `c` is a Unicode `White_Space` character, matching Rust `char::is_whitespace()`. -/
def isUnicodeWhitespace (c : Char) : Bool :=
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

/-- Returns `true` iff `s` is empty or contains only Unicode `White_Space` characters,
    matching Rust `str::trim().is_empty()` 1-to-1 (`R3-BRG-06`). -/
def isBlankUnicode (s : String) : Bool :=
  s.data.all isUnicodeWhitespace

/-!
## 1. Deep-Embedded `CryptoExpr` AST
-/

/-- Symbolic or numeric constants in `CryptoExpr`. -/
inductive CryptoConst where
  | zero
  | one
  | id
  | bot
  | allOnes
  | nat (n : Nat)
  | sym (name : String)
  deriving DecidableEq, Repr

/-- Unary cryptographic, algebraic, MBA, oracle, frame, and game operators. -/
inductive CryptoUnOp where
  | neg
  | bvNeg
  | bvNot
  | grpInv
  | ntt
  | intt
  | roHash
  | spongePad
  | mdChop
  | blindHandle
  | projFst
  | projSnd
  deriving DecidableEq, Repr

/-- Binary cryptographic, algebraic, MBA, oracle, frame, and game operators. -/
inductive CryptoBinOp where
  -- Bitwise / MBA
  | xor
  | bvAnd
  | bvOr
  | bvAdd
  | bvSub
  | bvShl
  | bvShr
  | rotl
  | rotr
  -- Modular arithmetic
  | modAdd
  | modSub
  | modMul
  -- Group / Pairing / Homomorphic / Crypto
  | gmul
  | gexp
  | pairing
  | ctMul
  | dec
  | tdpEval
  | tdpInv
  | pedersenCom
  | glInnerProd
  -- Oracle / Frame / Package / Paradigm ops
  | roQuery
  | roDomainSplit
  | pkgSeq
  | pkgPar
  | frameSep
  | presampleCommit
  | presampleReprogram
  | rejectUnroll
  | hcoeffSplit
  | indiffSim
  | agmLinRep
  | agmPairCheck
  | kzgOpen
  deriving DecidableEq, Repr

/-- Deep-embedded cryptographic expression AST covering variables, constants,
    unary/binary algebraic/MBA/crypto/oracle/frame/game ops, `letBind`, `sample`,
    and n-ary function/game application `app`. -/
inductive CryptoExpr where
  | var     (name : String)
  | const   (c : CryptoConst)
  | unOp    (op : CryptoUnOp) (e : CryptoExpr)
  | binOp   (op : CryptoBinOp) (lhs rhs : CryptoExpr)
  | letBind (x : String) (rhs body : CryptoExpr)
  | sample  (x : String) (dist : String) (body : CryptoExpr)
  | app     (fn : String) (args : List CryptoExpr)
  deriving Repr

namespace CryptoExpr

-- Structural decidable equality on `CryptoExpr` and `List CryptoExpr`.
mutual
  def decEq : (a b : CryptoExpr) → Decidable (a = b)
    | .var x, .var y =>
        match inferInstanceAs (Decidable (x = y)) with
        | isTrue h  => isTrue (by subst h; rfl)
        | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
    | .const c₁, .const c₂ =>
        match inferInstanceAs (Decidable (c₁ = c₂)) with
        | isTrue h  => isTrue (by subst h; rfl)
        | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
    | .unOp o₁ e₁, .unOp o₂ e₂ =>
        match inferInstanceAs (Decidable (o₁ = o₂)), decEq e₁ e₂ with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁; subst h₂; rfl)
        | isFalse h, _         => isFalse (by intro heq; cases heq; exact h rfl)
        | _, isFalse h         => isFalse (by intro heq; cases heq; exact h rfl)
    | .binOp o₁ a₁ b₁, .binOp o₂ a₂ b₂ =>
        match inferInstanceAs (Decidable (o₁ = o₂)), decEq a₁ a₂, decEq b₁ b₂ with
        | isTrue h₁, isTrue h₂, isTrue h₃ => isTrue (by subst h₁; subst h₂; subst h₃; rfl)
        | isFalse h, _, _                 => isFalse (by intro heq; cases heq; exact h rfl)
        | _, isFalse h, _                 => isFalse (by intro heq; cases heq; exact h rfl)
        | _, _, isFalse h                 => isFalse (by intro heq; cases heq; exact h rfl)
    | .letBind x₁ r₁ b₁, .letBind x₂ r₂ b₂ =>
        match inferInstanceAs (Decidable (x₁ = x₂)), decEq r₁ r₂, decEq b₁ b₂ with
        | isTrue h₁, isTrue h₂, isTrue h₃ => isTrue (by subst h₁; subst h₂; subst h₃; rfl)
        | isFalse h, _, _                 => isFalse (by intro heq; cases heq; exact h rfl)
        | _, isFalse h, _                 => isFalse (by intro heq; cases heq; exact h rfl)
        | _, _, isFalse h                 => isFalse (by intro heq; cases heq; exact h rfl)
    | .sample x₁ d₁ b₁, .sample x₂ d₂ b₂ =>
        match inferInstanceAs (Decidable (x₁ = x₂)), inferInstanceAs (Decidable (d₁ = d₂)), decEq b₁ b₂ with
        | isTrue h₁, isTrue h₂, isTrue h₃ => isTrue (by subst h₁; subst h₂; subst h₃; rfl)
        | isFalse h, _, _                 => isFalse (by intro heq; cases heq; exact h rfl)
        | _, isFalse h, _                 => isFalse (by intro heq; cases heq; exact h rfl)
        | _, _, isFalse h                 => isFalse (by intro heq; cases heq; exact h rfl)
    | .app f₁ as₁, .app f₂ as₂ =>
        match inferInstanceAs (Decidable (f₁ = f₂)), decEqList as₁ as₂ with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁; subst h₂; rfl)
        | isFalse h, _         => isFalse (by intro heq; cases heq; exact h rfl)
        | _, isFalse h         => isFalse (by intro heq; cases heq; exact h rfl)
    | .var _, .const _ | .var _, .unOp _ _ | .var _, .binOp _ _ _
    | .var _, .letBind _ _ _ | .var _, .sample _ _ _ | .var _, .app _ _
    | .const _, .var _ | .const _, .unOp _ _ | .const _, .binOp _ _ _
    | .const _, .letBind _ _ _ | .const _, .sample _ _ _ | .const _, .app _ _
    | .unOp _ _, .var _ | .unOp _ _, .const _ | .unOp _ _, .binOp _ _ _
    | .unOp _ _, .letBind _ _ _ | .unOp _ _, .sample _ _ _ | .unOp _ _, .app _ _
    | .binOp _ _ _, .var _ | .binOp _ _ _, .const _ | .binOp _ _ _, .unOp _ _
    | .binOp _ _ _, .letBind _ _ _ | .binOp _ _ _, .sample _ _ _ | .binOp _ _ _, .app _ _
    | .letBind _ _ _, .var _ | .letBind _ _ _, .const _ | .letBind _ _ _, .unOp _ _
    | .letBind _ _ _, .binOp _ _ _ | .letBind _ _ _, .sample _ _ _ | .letBind _ _ _, .app _ _
    | .sample _ _ _, .var _ | .sample _ _ _, .const _ | .sample _ _ _, .unOp _ _
    | .sample _ _ _, .binOp _ _ _ | .sample _ _ _, .letBind _ _ _ | .sample _ _ _, .app _ _
    | .app _ _, .var _ | .app _ _, .const _ | .app _ _, .unOp _ _
    | .app _ _, .binOp _ _ _ | .app _ _, .letBind _ _ _ | .app _ _, .sample _ _ _ =>
        isFalse (by intro h; cases h)

  def decEqList : (xs ys : List CryptoExpr) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | _ :: _, [] => isFalse (by intro h; cases h)
    | [], _ :: _ => isFalse (by intro h; cases h)
    | x :: xs, y :: ys =>
        match decEq x y, decEqList xs ys with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁; subst h₂; rfl)
        | isFalse h, _         => isFalse (by intro heq; cases heq; exact h rfl)
        | _, isFalse h         => isFalse (by intro heq; cases heq; exact h rfl)
end

instance : DecidableEq CryptoExpr := decEq

/-!
## 2. Substitution & Verified Pattern-Matching Engine (`substExpr`, `matchPat`)
-/

/-- Association-list substitution mapping pattern metavariables to `CryptoExpr`s. -/
abbrev Subst := List (String × CryptoExpr)

/-- Lookup a pattern variable binding in `σ`. -/
def lookupSubst : Subst → String → Option CryptoExpr
  | [], _ => none
  | (k, v) :: rest, x => if k == x then some v else lookupSubst rest x

/-- Predicate asserting `σ'` extends every existing binding of `σ`. -/
def SubstExtends (σ σ' : Subst) : Prop :=
  ∀ x e, lookupSubst σ x = some e → lookupSubst σ' x = some e

theorem SubstExtends.refl (σ : Subst) : SubstExtends σ σ :=
  fun _ _ h => h

theorem SubstExtends.trans {σ₁ σ₂ σ₃ : Subst}
    (h₁ : SubstExtends σ₁ σ₂) (h₂ : SubstExtends σ₂ σ₃) : SubstExtends σ₁ σ₃ :=
  fun x e hx => h₂ x e (h₁ x e hx)

theorem SubstExtends.cons_fresh {σ : Subst} {x : String} {e : CryptoExpr}
    (hnone : lookupSubst σ x = none) :
    SubstExtends σ ((x, e) :: σ) := by
  intro y v hy
  simp only [lookupSubst]
  by_cases hxy : x = y
  · subst hxy
    rw [hnone] at hy
    cases hy
  · have hbeq : (x == y) = false := beq_false_of_ne hxy
    rw [hbeq]
    exact hy

-- Apply a pattern substitution `σ` simultaneously to a `CryptoExpr` pattern.
mutual
  def substExpr (σ : Subst) : CryptoExpr → CryptoExpr
    | .var x            => match lookupSubst σ x with
                           | some e => e
                           | none   => .var x
    | .const c          => .const c
    | .unOp op e        => .unOp op (substExpr σ e)
    | .binOp op l r     => .binOp op (substExpr σ l) (substExpr σ r)
    | .letBind x r b    => .letBind x (substExpr σ r) (substExpr σ b)
    | .sample x d b     => .sample x d (substExpr σ b)
    | .app fn args      => .app fn (substExprList σ args)

  def substExprList (σ : Subst) : List CryptoExpr → List CryptoExpr
    | []      => []
    | e :: es => substExpr σ e :: substExprList σ es
end

-- Pattern matcher: matches pattern `pat` against concrete expression `target`,
-- extending substitution `σ` without overwriting existing bindings.
mutual
  def matchPat : CryptoExpr → CryptoExpr → Subst → Option Subst
    | .var x, target, σ =>
        match lookupSubst σ x with
        | some existing => if existing == target then some σ else none
        | none          => some ((x, target) :: σ)
    | .const c₁, .const c₂, σ =>
        if c₁ == c₂ then some σ else none
    | .unOp o₁ p, .unOp o₂ t, σ =>
        if o₁ == o₂ then matchPat p t σ else none
    | .binOp o₁ p₁ p₂, .binOp o₂ t₁ t₂, σ =>
        if o₁ == o₂ then
          match matchPat p₁ t₁ σ with
          | some σ₁ => matchPat p₂ t₂ σ₁
          | none    => none
        else none
    | .letBind x₁ r₁ b₁, .letBind x₂ r₂ b₂, σ =>
        if x₁ == x₂ then
          match matchPat r₁ r₂ σ with
          | some σ₁ => matchPat b₁ b₂ σ₁
          | none    => none
        else none
    | .sample x₁ d₁ b₁, .sample x₂ d₂ b₂, σ =>
        if x₁ == x₂ && d₁ == d₂ then matchPat b₁ b₂ σ else none
    | .app f₁ ps, .app f₂ ts, σ =>
        if f₁ == f₂ then matchPatList ps ts σ else none
    | _, _, _ => none

  def matchPatList : List CryptoExpr → List CryptoExpr → Subst → Option Subst
    | [], [], σ => some σ
    | p :: ps, t :: ts, σ =>
        match matchPat p t σ with
        | some σ₁ => matchPatList ps ts σ₁
        | none    => none
    | _, _, _ => none
end

mutual
  theorem matchPat_sound_aux :
      ∀ (pat target : CryptoExpr) (σ σ' : Subst),
        matchPat pat target σ = some σ' →
        SubstExtends σ σ' ∧ ∀ σ'', SubstExtends σ' σ'' → substExpr σ'' pat = target
    | .var x, target, σ, σ', h => by
        simp only [matchPat] at h
        cases hlook : lookupSubst σ x with
        | none =>
            rw [hlook] at h
            cases h
            refine ⟨SubstExtends.cons_fresh hlook, ?_⟩
            intro σ'' hext
            simp only [substExpr]
            have hx : lookupSubst ((x, target) :: σ) x = some target := by
              simp [lookupSubst]
            rw [hext x target hx]
        | some existing =>
            rw [hlook] at h
            by_cases heq : existing = target
            · subst heq
              simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
              subst h
              refine ⟨SubstExtends.refl σ, ?_⟩
              intro σ'' hext
              simp only [substExpr]
              rw [hext x existing hlook]
            · have hbeq : (existing == target) = false := beq_false_of_ne heq
              simp only [hbeq] at h
              cases h
    | .const c₁, .const c₂, σ, σ', h => by
        simp only [matchPat] at h
        by_cases hc : c₁ = c₂
        · subst hc
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact ⟨SubstExtends.refl σ, fun _ _ => rfl⟩
        · have hbeq : (c₁ == c₂) = false := beq_false_of_ne hc
          rw [hbeq] at h
          cases h
    | .unOp o₁ p, .unOp o₂ t, σ, σ', h => by
        simp only [matchPat] at h
        by_cases ho : o₁ = o₂
        · subst ho
          simp only [beq_self_eq_true, ↓reduceIte] at h
          have ⟨hext, hsub⟩ := matchPat_sound_aux p t σ σ' h
          refine ⟨hext, fun σ'' hext' => ?_⟩
          simp only [substExpr, hsub σ'' hext']
        · have hbeq : (o₁ == o₂) = false := beq_false_of_ne ho
          rw [hbeq] at h
          cases h
    | .binOp o₁ p₁ p₂, .binOp o₂ t₁ t₂, σ, σ', h => by
        simp only [matchPat] at h
        by_cases ho : o₁ = o₂
        · subst ho
          simp only [beq_self_eq_true, ↓reduceIte] at h
          cases hm₁ : matchPat p₁ t₁ σ with
          | none => rw [hm₁] at h; cases h
          | some σ₁ =>
              rw [hm₁] at h
              have ⟨hext₁, hsub₁⟩ := matchPat_sound_aux p₁ t₁ σ σ₁ hm₁
              have ⟨hext₂, hsub₂⟩ := matchPat_sound_aux p₂ t₂ σ₁ σ' h
              refine ⟨SubstExtends.trans hext₁ hext₂, fun σ'' hext' => ?_⟩
              simp only [substExpr]
              rw [hsub₁ σ'' (SubstExtends.trans hext₂ hext'), hsub₂ σ'' hext']
        · have hbeq : (o₁ == o₂) = false := beq_false_of_ne ho
          rw [hbeq] at h
          cases h
    | .letBind x₁ r₁ b₁, .letBind x₂ r₂ b₂, σ, σ', h => by
        simp only [matchPat] at h
        by_cases hx : x₁ = x₂
        · subst hx
          simp only [beq_self_eq_true, ↓reduceIte] at h
          cases hm₁ : matchPat r₁ r₂ σ with
          | none => rw [hm₁] at h; cases h
          | some σ₁ =>
              rw [hm₁] at h
              have ⟨hext₁, hsub₁⟩ := matchPat_sound_aux r₁ r₂ σ σ₁ hm₁
              have ⟨hext₂, hsub₂⟩ := matchPat_sound_aux b₁ b₂ σ₁ σ' h
              refine ⟨SubstExtends.trans hext₁ hext₂, fun σ'' hext' => ?_⟩
              simp only [substExpr]
              rw [hsub₁ σ'' (SubstExtends.trans hext₂ hext'), hsub₂ σ'' hext']
        · have hbeq : (x₁ == x₂) = false := beq_false_of_ne hx
          rw [hbeq] at h
          cases h
    | .sample x₁ d₁ b₁, .sample x₂ d₂ b₂, σ, σ', h => by
        simp only [matchPat] at h
        by_cases hx : x₁ = x₂
        · subst hx
          by_cases hd : d₁ = d₂
          · subst hd
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte] at h
            have ⟨hext, hsub⟩ := matchPat_sound_aux b₁ b₂ σ σ' h
            refine ⟨hext, fun σ'' hext' => ?_⟩
            simp only [substExpr, hsub σ'' hext']
          · have hbeq : (d₁ == d₂) = false := beq_false_of_ne hd
            simp [hbeq] at h
        · have hbeq : (x₁ == x₂) = false := beq_false_of_ne hx
          simp [hbeq] at h
    | .app f₁ ps, .app f₂ ts, σ, σ', h => by
        simp only [matchPat] at h
        by_cases hf : f₁ = f₂
        · subst hf
          simp only [beq_self_eq_true, ↓reduceIte] at h
          have ⟨hext, hsub⟩ := matchPatList_sound_aux ps ts σ σ' h
          refine ⟨hext, fun σ'' hext' => ?_⟩
          simp only [substExpr, hsub σ'' hext']
        · have hbeq : (f₁ == f₂) = false := beq_false_of_ne hf
          rw [hbeq] at h
          cases h
    | .const _, .var _, _, _, h | .const _, .unOp _ _, _, _, h | .const _, .binOp _ _ _, _, _, h
    | .const _, .letBind _ _ _, _, _, h | .const _, .sample _ _ _, _, _, h | .const _, .app _ _, _, _, h
    | .unOp _ _, .var _, _, _, h | .unOp _ _, .const _, _, _, h | .unOp _ _, .binOp _ _ _, _, _, h
    | .unOp _ _, .letBind _ _ _, _, _, h | .unOp _ _, .sample _ _ _, _, _, h | .unOp _ _, .app _ _, _, _, h
    | .binOp _ _ _, .var _, _, _, h | .binOp _ _ _, .const _, _, _, h | .binOp _ _ _, .unOp _ _, _, _, h
    | .binOp _ _ _, .letBind _ _ _, _, _, h | .binOp _ _ _, .sample _ _ _, _, _, h | .binOp _ _ _, .app _ _, _, _, h
    | .letBind _ _ _, .var _, _, _, h | .letBind _ _ _, .const _, _, _, h | .letBind _ _ _, .unOp _ _, _, _, h
    | .letBind _ _ _, .binOp _ _ _, _, _, h | .letBind _ _ _, .sample _ _ _, _, _, h | .letBind _ _ _, .app _ _, _, _, h
    | .sample _ _ _, .var _, _, _, h | .sample _ _ _, .const _, _, _, h | .sample _ _ _, .unOp _ _, _, _, h
    | .sample _ _ _, .binOp _ _ _, _, _, h | .sample _ _ _, .letBind _ _ _, _, _, h | .sample _ _ _, .app _ _, _, _, h
    | .app _ _, .var _, _, _, h | .app _ _, .const _, _, _, h | .app _ _, .unOp _ _, _, _, h
    | .app _ _, .binOp _ _ _, _, _, h | .app _ _, .letBind _ _ _, _, _, h | .app _ _, .sample _ _ _, _, _, h => by
        simp [matchPat] at h

  theorem matchPatList_sound_aux :
      ∀ (ps ts : List CryptoExpr) (σ σ' : Subst),
        matchPatList ps ts σ = some σ' →
        SubstExtends σ σ' ∧ ∀ σ'', SubstExtends σ' σ'' → substExprList σ'' ps = ts
    | [], [], σ, σ', h => by
        simp only [matchPatList, Option.some.injEq] at h
        subst h
        exact ⟨SubstExtends.refl σ, fun _ _ => rfl⟩
    | p :: ps, t :: ts, σ, σ', h => by
        simp only [matchPatList] at h
        cases hm : matchPat p t σ with
        | none => rw [hm] at h; cases h
        | some σ₁ =>
            rw [hm] at h
            have ⟨hext₁, hsub₁⟩ := matchPat_sound_aux p t σ σ₁ hm
            have ⟨hext₂, hsub₂⟩ := matchPatList_sound_aux ps ts σ₁ σ' h
            refine ⟨SubstExtends.trans hext₁ hext₂, fun σ'' hext' => ?_⟩
            simp only [substExprList]
            rw [hsub₁ σ'' (SubstExtends.trans hext₂ hext'), hsub₂ σ'' hext']
    | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by
        simp [matchPatList] at h
end

/-- Core soundness theorem for `matchPat`: whenever `matchPat pat target σ = some σ'`,
    substituting `σ'` into `pat` reproduces `target` identically. -/
theorem matchPat_sound (pat target : CryptoExpr) (σ σ' : Subst)
    (h : matchPat pat target σ = some σ') :
    substExpr σ' pat = target :=
  (matchPat_sound_aux pat target σ σ' h).2 σ' (SubstExtends.refl σ')

/-!
## 3. Free/All Variables, Capture-Avoiding Alpha-Renaming & Semantic Evaluation
-/

-- Check whether variable `x` occurs free in `e` (respecting `letBind` and `sample` binders).
mutual
  def hasFreeVar (x : String) : CryptoExpr → Bool
    | .var y           => y == x
    | .const _         => false
    | .unOp _ e        => hasFreeVar x e
    | .binOp _ l r     => hasFreeVar x l || hasFreeVar x r
    | .letBind y r b   => hasFreeVar x r || (if y == x then false else hasFreeVar x b)
    | .sample y _ b    => if y == x then false else hasFreeVar x b
    | .app _ args      => hasFreeVarList x args

  def hasFreeVarList (x : String) : List CryptoExpr → Bool
    | []      => false
    | e :: es => hasFreeVar x e || hasFreeVarList x es
end

-- Check whether variable `x` occurs anywhere (free OR bound) in `e`.
mutual
  def hasAnyVar (x : String) : CryptoExpr → Bool
    | .var y           => y == x
    | .const _         => false
    | .unOp _ e        => hasAnyVar x e
    | .binOp _ l r     => hasAnyVar x l || hasAnyVar x r
    | .letBind y r b   => (y == x) || hasAnyVar x r || hasAnyVar x b
    | .sample y _ b    => (y == x) || hasAnyVar x b
    | .app _ args      => hasAnyVarList x args

  def hasAnyVarList (x : String) : List CryptoExpr → Bool
    | []      => false
    | e :: es => hasAnyVar x e || hasAnyVarList x es
end

-- Rename free occurrences of `oldName` to `newName`.
mutual
  def renameFreeVar (oldName newName : String) : CryptoExpr → CryptoExpr
    | .var y           => if y == oldName then .var newName else .var y
    | .const c         => .const c
    | .unOp op e       => .unOp op (renameFreeVar oldName newName e)
    | .binOp op l r    => .binOp op (renameFreeVar oldName newName l) (renameFreeVar oldName newName r)
    | .letBind y r b   =>
        let r' := renameFreeVar oldName newName r
        let b' := if y == oldName then b else renameFreeVar oldName newName b
        .letBind y r' b'
    | .sample y d b    =>
        let b' := if y == oldName then b else renameFreeVar oldName newName b
        .sample y d b'
    | .app fn args     => .app fn (renameFreeVarList oldName newName args)

  def renameFreeVarList (oldName newName : String) : List CryptoExpr → List CryptoExpr
    | []      => []
    | e :: es => renameFreeVar oldName newName e :: renameFreeVarList oldName newName es
end

/-- Abstract semantic domain for evaluating `CryptoExpr` terms under an environment. -/
structure EvalAlgebra (V : Type) where
  evalConst  : CryptoConst → V
  evalUnOp   : CryptoUnOp → V → V
  evalBinOp  : CryptoBinOp → V → V → V
  evalSample : String → (V → V) → V
  evalApp    : String → List V → V

/-- Update an environment `ρ : String → V` at variable `x`. -/
def updateEnv {V : Type} (ρ : String → V) (x : String) (v : V) : String → V :=
  fun y => if y == x then v else ρ y

private theorem updateEnv_comm {V : Type} (ρ : String → V) (x y : String) (vx vy : V)
    (hne : x ≠ y) :
    updateEnv (updateEnv ρ x vx) y vy = updateEnv (updateEnv ρ y vy) x vx := by
  funext z
  simp only [updateEnv]
  by_cases hzy : z = y
  · subst hzy
    have hzx : (z == x) = false := beq_false_of_ne (Ne.symm hne)
    simp [hzx]
  · have hbeq : (z == y) = false := beq_false_of_ne hzy
    simp [hbeq]

-- Denotational evaluator for `CryptoExpr` in `EvalAlgebra V`.
mutual
  def evalExpr {V : Type} (A : EvalAlgebra V) (ρ : String → V) : CryptoExpr → V
    | .var x          => ρ x
    | .const c        => A.evalConst c
    | .unOp op e      => A.evalUnOp op (evalExpr A ρ e)
    | .binOp op l r   => A.evalBinOp op (evalExpr A ρ l) (evalExpr A ρ r)
    | .letBind x r b  => evalExpr A (updateEnv ρ x (evalExpr A ρ r)) b
    | .sample x d b   => A.evalSample d (fun v => evalExpr A (updateEnv ρ x v) b)
    | .app fn args    => A.evalApp fn (evalExprList A ρ args)

  def evalExprList {V : Type} (A : EvalAlgebra V) (ρ : String → V) : List CryptoExpr → List V
    | []      => []
    | e :: es => evalExpr A ρ e :: evalExprList A ρ es
end

mutual
  theorem hasFreeVar_false_of_hasAnyVar_false (x : String) :
      ∀ (e : CryptoExpr), hasAnyVar x e = false → hasFreeVar x e = false
    | .var y, h => h
    | .const _, _ => rfl
    | .unOp _ e, h => hasFreeVar_false_of_hasAnyVar_false x e h
    | .binOp _ l r, h => by
        simp only [hasAnyVar, Bool.or_eq_false_iff] at h
        simp [hasFreeVar, hasFreeVar_false_of_hasAnyVar_false x l h.1,
              hasFreeVar_false_of_hasAnyVar_false x r h.2]
    | .letBind y r b, h => by
        simp only [hasAnyVar, Bool.or_eq_false_iff] at h
        have hr := hasFreeVar_false_of_hasAnyVar_false x r h.1.2
        have hb := hasFreeVar_false_of_hasAnyVar_false x b h.2
        simp [hasFreeVar, hr, hb]
    | .sample y _ b, h => by
        simp only [hasAnyVar, Bool.or_eq_false_iff] at h
        have hb := hasFreeVar_false_of_hasAnyVar_false x b h.2
        simp [hasFreeVar, hb]
    | .app _ args, h => hasFreeVarList_false_of_hasAnyVarList_false x args h

  theorem hasFreeVarList_false_of_hasAnyVarList_false (x : String) :
      ∀ (es : List CryptoExpr), hasAnyVarList x es = false → hasFreeVarList x es = false
    | [], _ => rfl
    | e :: es, h => by
        simp only [hasAnyVarList, Bool.or_eq_false_iff] at h
        simp [hasFreeVarList, hasFreeVar_false_of_hasAnyVar_false x e h.1,
              hasFreeVarList_false_of_hasAnyVarList_false x es h.2]
end

-- Environment irrelevance for non-free variables.
mutual
  theorem evalExpr_env_irrel {V : Type} (A : EvalAlgebra V) :
      ∀ (e : CryptoExpr) (ρ₁ ρ₂ : String → V),
        (∀ y, hasFreeVar y e = true → ρ₁ y = ρ₂ y) →
        evalExpr A ρ₁ e = evalExpr A ρ₂ e
    | .var x, ρ₁, ρ₂, h => h x (by simp [hasFreeVar])
    | .const _, _, _, _ => rfl
    | .unOp op e, ρ₁, ρ₂, h =>
        congrArg (A.evalUnOp op) (evalExpr_env_irrel A e ρ₁ ρ₂ h)
    | .binOp op l r, ρ₁, ρ₂, h => by
        simp only [evalExpr]
        have hl := evalExpr_env_irrel A l ρ₁ ρ₂ (fun y hy => h y (by simp [hasFreeVar, hy]))
        have hr := evalExpr_env_irrel A r ρ₁ ρ₂ (fun y hy => h y (by simp [hasFreeVar, hy]))
        rw [hl, hr]
    | .letBind x r b, ρ₁, ρ₂, h => by
        simp only [evalExpr]
        have hr := evalExpr_env_irrel A r ρ₁ ρ₂ (fun y hy => h y (by simp [hasFreeVar, hy]))
        rw [hr]
        apply evalExpr_env_irrel A b
        intro y hy
        simp only [updateEnv]
        by_cases hyx : y = x
        · subst hyx; simp
        · have hbeq1 : (y == x) = false := beq_false_of_ne hyx
          have hbeq2 : (x == y) = false := beq_false_of_ne (Ne.symm hyx)
          simp only [hbeq1, ↓reduceIte]
          exact h y (by simp [hasFreeVar, hbeq2, hy])
    | .sample x d b, ρ₁, ρ₂, h => by
        simp only [evalExpr]
        congr 1
        funext v
        apply evalExpr_env_irrel A b
        intro y hy
        simp only [updateEnv]
        by_cases hyx : y = x
        · subst hyx; simp
        · have hbeq1 : (y == x) = false := beq_false_of_ne hyx
          have hbeq2 : (x == y) = false := beq_false_of_ne (Ne.symm hyx)
          simp only [hbeq1, ↓reduceIte]
          exact h y (by simp [hasFreeVar, hbeq2, hy])
    | .app fn args, ρ₁, ρ₂, h =>
        congrArg (A.evalApp fn) (evalExprList_env_irrel A args ρ₁ ρ₂ h)

  theorem evalExprList_env_irrel {V : Type} (A : EvalAlgebra V) :
      ∀ (es : List CryptoExpr) (ρ₁ ρ₂ : String → V),
        (∀ y, hasFreeVarList y es = true → ρ₁ y = ρ₂ y) →
        evalExprList A ρ₁ es = evalExprList A ρ₂ es
    | [], _, _, _ => rfl
    | e :: es, ρ₁, ρ₂, h => by
        simp only [evalExprList]
        have he := evalExpr_env_irrel A e ρ₁ ρ₂ (fun y hy => h y (by simp [hasFreeVarList, hy]))
        have hes := evalExprList_env_irrel A es ρ₁ ρ₂ (fun y hy => h y (by simp [hasFreeVarList, hy]))
        rw [he, hes]
end

/-- Dead assignment elimination on `CryptoExpr`: if `x` is not free in `body`, then
    `letBind x rhs body` evaluates identically to `body`. -/
theorem evalExpr_dead_letBind {V : Type} (A : EvalAlgebra V) (ρ : String → V)
    (x : String) (rhs body : CryptoExpr) (hnotfree : hasFreeVar x body = false) :
    evalExpr A ρ (.letBind x rhs body) = evalExpr A ρ body := by
  simp only [evalExpr]
  apply evalExpr_env_irrel A body
  intro y hy
  simp only [updateEnv]
  by_cases hyx : y = x
  · subst hyx
    rw [hnotfree] at hy
    cases hy
  · have hbeq : (y == x) = false := beq_false_of_ne hyx
    simp [hbeq]

-- Capture-avoiding renaming lemma: when `newName` does not occur anywhere (free or bound)
-- in `e`, evaluating `renameFreeVar oldName newName e` under `updateEnv ρ newName v`
-- equals evaluating `e` under `updateEnv ρ oldName v`.
mutual
  theorem evalExpr_renameFreeVar {V : Type} (A : EvalAlgebra V) (oldName newName : String) :
      ∀ (e : CryptoExpr) (ρ : String → V) (v : V),
        hasAnyVar newName e = false →
        evalExpr A (updateEnv ρ newName v) (renameFreeVar oldName newName e) =
        evalExpr A (updateEnv ρ oldName v) e
    | .var y, ρ, v, hfresh => by
        simp only [renameFreeVar]
        by_cases hyo : y = oldName
        · subst hyo
          simp [evalExpr, updateEnv]
        · have hbeq : (y == oldName) = false := beq_false_of_ne hyo
          simp only [hbeq, ↓reduceIte, evalExpr, updateEnv]
          by_cases hyn : y = newName
          · subst hyn
            simp [hasAnyVar] at hfresh
          · have hbeq2 : (y == newName) = false := beq_false_of_ne hyn
            simp [evalExpr, updateEnv, hbeq2]
    | .const _, _, _, _ => rfl
    | .unOp op e, ρ, v, hfresh =>
        congrArg (A.evalUnOp op) (evalExpr_renameFreeVar A oldName newName e ρ v hfresh)
    | .binOp op l r, ρ, v, hfresh => by
        simp only [hasAnyVar, Bool.or_eq_false_iff] at hfresh
        simp only [renameFreeVar, evalExpr]
        rw [evalExpr_renameFreeVar A oldName newName l ρ v hfresh.1,
            evalExpr_renameFreeVar A oldName newName r ρ v hfresh.2]
    | .letBind y r b, ρ, v, hfresh => by
        simp only [hasAnyVar, Bool.or_eq_false_iff] at hfresh
        have hy_ne_new : y ≠ newName := by
          intro heq
          subst heq
          simp at hfresh
        simp only [renameFreeVar, evalExpr]
        rw [evalExpr_renameFreeVar A oldName newName r ρ v hfresh.1.2]
        by_cases hyo : y = oldName
        · subst hyo
          simp only [beq_self_eq_true, ↓reduceIte]
          apply evalExpr_env_irrel A b
          intro z hz
          simp only [updateEnv]
          by_cases hzy : z = y
          · subst hzy; simp
          · have hbeq1 : (z == y) = false := beq_false_of_ne hzy
            simp only [hbeq1, ↓reduceIte]
            by_cases hzn : z = newName
            · subst hzn
              have hnf := hasFreeVar_false_of_hasAnyVar_false z b hfresh.2
              rw [hnf] at hz
              cases hz
            · have hbeq2 : (z == newName) = false := beq_false_of_ne hzn
              simp [hbeq2]
        · have hbeq_yo : (y == oldName) = false := beq_false_of_ne hyo
          simp only [hbeq_yo, ↓reduceIte]
          rw [updateEnv_comm ρ newName y v (evalExpr A (updateEnv ρ oldName v) r) (Ne.symm hy_ne_new),
              updateEnv_comm ρ oldName y v (evalExpr A (updateEnv ρ oldName v) r) (Ne.symm hyo)]
          exact evalExpr_renameFreeVar A oldName newName b
            (updateEnv ρ y (evalExpr A (updateEnv ρ oldName v) r)) v hfresh.2
    | .sample y d b, ρ, v, hfresh => by
        simp only [hasAnyVar, Bool.or_eq_false_iff] at hfresh
        have hy_ne_new : y ≠ newName := by
          intro heq
          subst heq
          simp at hfresh
        simp only [renameFreeVar, evalExpr]
        congr 1
        funext s
        by_cases hyo : y = oldName
        · subst hyo
          simp only [beq_self_eq_true, ↓reduceIte]
          apply evalExpr_env_irrel A b
          intro z hz
          simp only [updateEnv]
          by_cases hzy : z = y
          · subst hzy; simp
          · have hbeq1 : (z == y) = false := beq_false_of_ne hzy
            simp only [hbeq1, ↓reduceIte]
            by_cases hzn : z = newName
            · subst hzn
              have hnf := hasFreeVar_false_of_hasAnyVar_false z b hfresh.2
              rw [hnf] at hz
              cases hz
            · have hbeq2 : (z == newName) = false := beq_false_of_ne hzn
              simp [hbeq2]
        · have hbeq_yo : (y == oldName) = false := beq_false_of_ne hyo
          simp only [hbeq_yo, ↓reduceIte]
          rw [updateEnv_comm ρ newName y v s (Ne.symm hy_ne_new),
              updateEnv_comm ρ oldName y v s (Ne.symm hyo)]
          exact evalExpr_renameFreeVar A oldName newName b (updateEnv ρ y s) v hfresh.2
    | .app fn args, ρ, v, hfresh =>
        congrArg (A.evalApp fn) (evalExprList_renameFreeVar A oldName newName args ρ v hfresh)

  theorem evalExprList_renameFreeVar {V : Type} (A : EvalAlgebra V) (oldName newName : String) :
      ∀ (es : List CryptoExpr) (ρ : String → V) (v : V),
        hasAnyVarList newName es = false →
        evalExprList A (updateEnv ρ newName v) (renameFreeVarList oldName newName es) =
        evalExprList A (updateEnv ρ oldName v) es
    | [], _, _, _ => rfl
    | e :: es, ρ, v, hfresh => by
        simp only [hasAnyVarList, Bool.or_eq_false_iff] at hfresh
        simp only [renameFreeVarList, evalExprList]
        rw [evalExpr_renameFreeVar A oldName newName e ρ v hfresh.1,
            evalExprList_renameFreeVar A oldName newName es ρ v hfresh.2]
end

/-- Alpha-renaming soundness for `letBind`: renaming binder `x` to any fresh `y`
    (`hasAnyVar y body = false`) preserves exact semantics. -/
theorem evalExpr_alpha_rename_letBind {V : Type} (A : EvalAlgebra V) (ρ : String → V)
    (x y : String) (rhs body : CryptoExpr) (hfresh : hasAnyVar y body = false) :
    evalExpr A ρ (.letBind x rhs body) =
    evalExpr A ρ (.letBind y rhs (renameFreeVar x y body)) := by
  simp only [evalExpr]
  exact (evalExpr_renameFreeVar A x y body ρ (evalExpr A ρ rhs) hfresh).symm

/-- Alpha-renaming soundness for `sample`: renaming binder `x` to any fresh `y`
    (`hasAnyVar y body = false`) preserves exact semantics. -/
theorem evalExpr_alpha_rename_sample {V : Type} (A : EvalAlgebra V) (ρ : String → V)
    (x y dist : String) (body : CryptoExpr) (hfresh : hasAnyVar y body = false) :
    evalExpr A ρ (.sample x dist body) =
    evalExpr A ρ (.sample y dist (renameFreeVar x y body)) := by
  simp only [evalExpr]
  congr 1
  funext v
  exact (evalExpr_renameFreeVar A x y body ρ v hfresh).symm

-- Check whether `e` contains any `.sample` node (pure / deterministic expressions have `hasSample = false`).
mutual
  def hasSample : CryptoExpr → Bool
    | .var _           => false
    | .const _         => false
    | .unOp _ e        => hasSample e
    | .binOp _ l r     => hasSample l || hasSample r
    | .letBind _ r b   => hasSample r || hasSample b
    | .sample _ _ _    => true
    | .app _ args      => hasSampleList args

  def hasSampleList : List CryptoExpr → Bool
    | []      => false
    | e :: es => hasSample e || hasSampleList es
end

-- Structural AST size of a `CryptoExpr` (used as fuel for capture-avoiding substitution).
mutual
  def exprSize : CryptoExpr → Nat
    | .var _           => 1
    | .const _         => 1
    | .unOp _ e        => 1 + exprSize e
    | .binOp _ l r     => 1 + exprSize l + exprSize r
    | .letBind _ r b   => 1 + exprSize r + exprSize b
    | .sample _ _ b    => 1 + exprSize b
    | .app _ args      => 1 + exprSizeList args

  def exprSizeList : List CryptoExpr → Nat
    | []      => 0
    | e :: es => exprSize e + exprSizeList es
end

def freshVarSearch (base : String) (avoid1 avoid2 : CryptoExpr) : Nat → Nat → String
  | 0, idx => base ++ "_" ++ toString idx
  | fuel + 1, idx =>
      let cand := base ++ "_" ++ toString idx
      if !hasAnyVar cand avoid1 && !hasAnyVar cand avoid2 then cand
      else freshVarSearch base avoid1 avoid2 fuel (idx + 1)

/-- Deterministic fresh variable name generator (`base_0`, `base_1`, ...) avoiding all
    variables in `avoid1` and `avoid2` (matching Rust `R3-BRG-02` capture-avoiding naming). -/
def freshVarName (base : String) (avoid1 avoid2 : CryptoExpr) : String :=
  freshVarSearch base avoid1 avoid2 64 0

-- Fuel-indexed capture-avoiding single-variable substitution (`R3-BRG-02`):
-- respects shadowing at `.letBind`/`.sample` binders and alpha-renames binders that would
-- capture a free variable of `rep`. Pure structural recursion on `fuel : Nat` (no `WellFounded.fix`)
-- so Lean 4's kernel `by decide` reduces it directly.
def substVarCaptureAvoidingAux : Nat → String → CryptoExpr → CryptoExpr → CryptoExpr
  | 0, _, _, e => e
  | fuel' + 1, x, rep, e =>
      match e with
      | .var y => if y == x then rep else .var y
      | .const c => .const c
      | .unOp op sub => .unOp op (substVarCaptureAvoidingAux fuel' x rep sub)
      | .binOp op l r =>
          .binOp op (substVarCaptureAvoidingAux fuel' x rep l)
                    (substVarCaptureAvoidingAux fuel' x rep r)
      | .letBind y r b =>
          let r' := substVarCaptureAvoidingAux fuel' x rep r
          if y == x then
            .letBind y r' b
          else if hasFreeVar y rep then
            let y' := freshVarName y b rep
            .letBind y' r' (substVarCaptureAvoidingAux fuel' x rep (renameFreeVar y y' b))
          else
            .letBind y r' (substVarCaptureAvoidingAux fuel' x rep b)
      | .sample y d b =>
          if y == x then
            .sample y d b
          else if hasFreeVar y rep then
            let y' := freshVarName y b rep
            .sample y' d (substVarCaptureAvoidingAux fuel' x rep (renameFreeVar y y' b))
          else
            .sample y d (substVarCaptureAvoidingAux fuel' x rep b)
      | .app fn args => .app fn (args.map (substVarCaptureAvoidingAux fuel' x rep))

/-- Capture-avoiding object-level substitution `e[x := rep]` (`R3-BRG-02`). -/
def substVarCaptureAvoiding (x : String) (rep : CryptoExpr) (e : CryptoExpr) : CryptoExpr :=
  substVarCaptureAvoidingAux (exprSize e + 1) x rep e

/-!
## 4. Rewrite Rule Side Conditions, Application (`applyRuleRoot`, `applyRuleAt`) & Guarded Soundness
-/

/-- Direction in which a rewrite rule is applied. -/
inductive RewriteDir where
  | forward
  | backward
  deriving DecidableEq, Repr

/-- Returns `true` iff `c` is an ASCII alphanumeric character or `'_'`. -/
def isAsciiAlnumOrUnderscore (c : Char) : Bool :=
  let n := c.toNat
  (n >= 48 && n <= 57) || (n >= 65 && n <= 90) || (n >= 97 && n <= 122) || n == 95

/-- Strip an exact prefix from a `List Char`, returning `some rest` on match. -/
def stripPrefixChars : List Char → List Char → Option (List Char)
  | [], ys => some ys
  | x :: xs, y :: ys => if x == y then stripPrefixChars xs ys else none
  | _ :: _, [] => none

/-- Extract the canonical key-pair provenance tag `<id>` from a variable name with exact
    role prefix `<role>$kp$<id>` where `<id>` is non-empty ASCII alphanumeric/underscore
    (matching Rust `extract_canonical_key_pair_id` 1-to-1, closing `RT3-2-1`). -/
def extractCanonicalKeyPairId (role : String) (s : String) : Option String :=
  match stripPrefixChars (role ++ "$kp$").data s.data with
  | some idChars =>
      if !idChars.isEmpty && idChars.all isAsciiAlnumOrUnderscore then
        some (String.mk idChars)
      else none
  | none => none

-- Closedness check: returns `true` iff `e` contains ZERO free variables (`Opus R2-5`).
mutual
  def isClosedExpr (bound : List String) : CryptoExpr → Bool
    | .var x         => bound.contains x
    | .const _       => true
    | .unOp _ e      => isClosedExpr bound e
    | .binOp _ l r   => isClosedExpr bound l && isClosedExpr bound r
    | .letBind x r b => isClosedExpr bound r && isClosedExpr (x :: bound) b
    | .sample x _ b  => isClosedExpr (x :: bound) b
    | .app _ args    => isClosedExprList bound args

  def isClosedExprList (bound : List String) : List CryptoExpr → Bool
    | []      => true
    | e :: es => isClosedExpr bound e && isClosedExprList bound es
end

/-- Machine-checkable side conditions guarding rewrite rules against variable capture,
    non-deterministic duplication, zero-divisor masking, and AAD/key collisions (`R2-LEAN-01`,
    `W1-P2-08`, `W1-P2-09`, `W1-P2-10`). -/
inductive RuleSideCond where
  | none
  | notFreeIn (binder metaVar : String)
  | isBoundVar (binder : String)
  | pureMeta (metaVar : String)
  | distinctConstMeta (metaA metaB : String)
  | unitConstMeta (metaVar : String)
  | isFreshFrame (metaVar : String)
  | isUnusedFrame (metaVar : String)
  | isIndepRejectParam (metaVar : String)
  | distinctVarMeta (metaA metaB : String)
  | varMetaNotFreeIn (varMeta targetMeta : String)
  | keyPairMeta (pkMeta skMeta : String)
  | both (c1 c2 : RuleSideCond)
  deriving DecidableEq, Repr

/-- Resolve a metavariable `m` under substitution `σ` (defaulting to `.var m`). -/
def resolveMeta (σ : Subst) (m : String) : CryptoExpr :=
  match lookupSubst σ m with
  | some e => e
  | none   => .var m

/-- Pure concrete public constants permitted in `indep_reject_param(...)` (`EXT-GW5-79`).
    Strictly rejects variables, opaque nullary applications, and symbolic/sentinel constants. -/
def isPurePublicConst : CryptoExpr → Bool
  | .const .zero    => true
  | .const .one     => true
  | .const (.nat _) => true
  | _               => false

/-- Executable side-condition checker evaluated during `applyRuleRoot` and required by
    `GuardedRuleValid`. -/
def evalSideCond (σ : Subst) : RuleSideCond → Bool
  | .none => true
  | .notFreeIn binder metaVar => !hasFreeVar binder (resolveMeta σ metaVar)
  | .isBoundVar binder => resolveMeta σ binder == .var binder
  | .pureMeta metaVar => !hasSample (resolveMeta σ metaVar)
  | .distinctConstMeta metaA metaB =>
      match resolveMeta σ metaA, resolveMeta σ metaB with
      | .const (.sym s1), .const (.sym s2) => s1 != s2
      | .const .zero, .const .one => true
      | .const .one, .const .zero => true
      | _, _ => false
  | .unitConstMeta metaVar =>
      match resolveMeta σ metaVar with
      | .const .one => true
      | _ => false
  | .isFreshFrame metaVar =>
      match resolveMeta σ metaVar with
      | .app "fresh_frame" _ => true
      | _ => false
  | .isUnusedFrame metaVar =>
      match resolveMeta σ metaVar with
      | .app "unused_frame" _ => true
      | _ => false
  | .isIndepRejectParam metaVar =>
      match resolveMeta σ metaVar with
      | .app "indep_reject_param" [arg] => isPurePublicConst arg
      | _ => false
  | .distinctVarMeta metaA metaB =>
      match resolveMeta σ metaA, resolveMeta σ metaB with
      | .var va, .var vb => va != vb
      | _, _ => false
  | .varMetaNotFreeIn varMeta targetMeta =>
      match resolveMeta σ varMeta with
      | .var v => !hasFreeVar v (resolveMeta σ targetMeta)
      | _ => false
  | .keyPairMeta pkMeta skMeta =>
      match resolveMeta σ pkMeta, resolveMeta σ skMeta with
      | .var pkName, .var skName =>
          match extractCanonicalKeyPairId pkMeta pkName, extractCanonicalKeyPairId skMeta skName with
          | some id1, some id2 => id1 == id2
          | _, _ => false
      | _, _ => false
  | .both c1 c2 => evalSideCond σ c1 && evalSideCond σ c2

/-- Deep-embedded AST rewrite rule `(ruleId, lhs ⇔ rhs)` with explicit soundness `sideCond`. -/
structure RewriteRule where
  ruleId   : String
  lhs      : CryptoExpr
  rhs      : CryptoExpr
  sideCond : RuleSideCond := .none
  deriving DecidableEq, Repr

/-- Path of child indices addressing a subexpression inside a `CryptoExpr`. -/
abbrev ExprPath := List Nat

-- General kernel-level metavariable closedness check (`G10`, `RT-2-4`):
-- every free metavariable appearing in `repl` (excluding binders introduced by `letBind`/`sample`
-- inside `repl`) MUST be present in `σ`. Universally prevents erasing rules from being applied
-- backward to synthesize unbound variables or capture caller bindings.
mutual
  def allFreeMetasBound (σ : Subst) (bound : List String) : CryptoExpr → Bool
    | .var x          => bound.contains x || (lookupSubst σ x).isSome
    | .const _        => true
    | .unOp _ e       => allFreeMetasBound σ bound e
    | .binOp _ l r    => allFreeMetasBound σ bound l && allFreeMetasBound σ bound r
    | .letBind x r b  => allFreeMetasBound σ bound r && allFreeMetasBound σ (x :: bound) b
    | .sample x _ b   => allFreeMetasBound σ (x :: bound) b
    | .app _ args     => allFreeMetasBoundList σ bound args

  def allFreeMetasBoundList (σ : Subst) (bound : List String) : List CryptoExpr → Bool
    | []      => true
    | e :: es => allFreeMetasBound σ bound e && allFreeMetasBoundList σ bound es
end

/-- Apply `rule` in direction `dir` at the root of `target` using the verified `matchPat` engine,
    enforcing metavariable closedness (`allFreeMetasBound σ [] repl = true`) and
    `evalSideCond σ rule.sideCond = true`. -/
def applyRuleRoot (rule : RewriteRule) (dir : RewriteDir) (target : CryptoExpr) :
    Option CryptoExpr :=
  let (pat, repl) := match dir with
    | .forward  => (rule.lhs, rule.rhs)
    | .backward => (rule.rhs, rule.lhs)
  match matchPat pat target [] with
  | some σ =>
      if allFreeMetasBound σ [] repl && evalSideCond σ rule.sideCond then some (substExpr σ repl)
      else none
  | none   => none

/-- Apply `rule` at index `idx` inside a list of argument expressions. -/
def applyRuleAtList (f : CryptoExpr → Option CryptoExpr) :
    Nat → List CryptoExpr → Option (List CryptoExpr)
  | _, []          => none
  | 0, e :: es     => match f e with
                      | some e' => some (e' :: es)
                      | none    => none
  | n + 1, e :: es => match applyRuleAtList f n es with
                      | some es' => some (e :: es')
                      | none     => none

/-- Apply `rule` in direction `dir` at the subexpression addressed by `path`. -/
def applyRuleAt (rule : RewriteRule) (dir : RewriteDir) :
    ExprPath → CryptoExpr → Option CryptoExpr
  | [], target => applyRuleRoot rule dir target
  | 0 :: rest, .unOp op e =>
      match applyRuleAt rule dir rest e with
      | some e' => some (.unOp op e')
      | none    => none
  | 0 :: rest, .binOp op l r =>
      match applyRuleAt rule dir rest l with
      | some l' => some (.binOp op l' r)
      | none    => none
  | 1 :: rest, .binOp op l r =>
      match applyRuleAt rule dir rest r with
      | some r' => some (.binOp op l r')
      | none    => none
  | 0 :: rest, .letBind x r b =>
      match applyRuleAt rule dir rest r with
      | some r' => some (.letBind x r' b)
      | none    => none
  | 1 :: rest, .letBind x r b =>
      match applyRuleAt rule dir rest b with
      | some b' => some (.letBind x r b')
      | none    => none
  | 0 :: rest, .sample x d b =>
      match applyRuleAt rule dir rest b with
      | some b' => some (.sample x d b')
      | none    => none
  | idx :: rest, .app fn args =>
      match applyRuleAtList (applyRuleAt rule dir rest) idx args with
      | some args' => some (.app fn args')
      | none       => none
  | _, _ => none

/-- Convenience wrapper applying `rule` at `path` (defaulting to root `[]`). -/
def applyRule (rule : RewriteRule) (dir : RewriteDir) (target : CryptoExpr)
    (path : ExprPath := []) : Option CryptoExpr :=
  applyRuleAt rule dir path target

/-- Pointwise lifting of a binary relation `R` over lists of `CryptoExpr`. -/
inductive ExprListRel (R : CryptoExpr → CryptoExpr → Prop) :
    List CryptoExpr → List CryptoExpr → Prop where
  | nil  : ExprListRel R [] []
  | cons : ∀ {x y xs ys}, R x y → ExprListRel R xs ys → ExprListRel R (x :: xs) (y :: ys)

/-- Equivalence relation on `CryptoExpr` closed under all AST constructors (congruence). -/
structure CryptoCongruence where
  equiv      : CryptoExpr → CryptoExpr → Prop
  refl       : ∀ e, equiv e e
  symm       : ∀ {a b}, equiv a b → equiv b a
  trans      : ∀ {a b c}, equiv a b → equiv b c → equiv a c
  congUnOp   : ∀ op {a b}, equiv a b → equiv (.unOp op a) (.unOp op b)
  congBinOpL : ∀ op {a₁ a₂} b, equiv a₁ a₂ → equiv (.binOp op a₁ b) (.binOp op a₂ b)
  congBinOpR : ∀ op a {b₁ b₂}, equiv b₁ b₂ → equiv (.binOp op a b₁) (.binOp op a b₂)
  congLetRhs : ∀ x {r₁ r₂} b, equiv r₁ r₂ → equiv (.letBind x r₁ b) (.letBind x r₂ b)
  congLetBdy : ∀ x r {b₁ b₂}, equiv b₁ b₂ → equiv (.letBind x r b₁) (.letBind x r b₂)
  congSample : ∀ x d {b₁ b₂}, equiv b₁ b₂ → equiv (.sample x d b₁) (.sample x d b₂)
  congApp    : ∀ fn {xs ys}, ExprListRel equiv xs ys → equiv (.app fn xs) (.app fn ys)

/-- Side-condition-guarded rule validity (`R2-LEAN-01`):
    a rewrite rule `rule` is valid under congruence `E` if every substitution `σ`
    satisfying `evalSideCond σ rule.sideCond = true` makes `substExpr σ rule.lhs` and
    `substExpr σ rule.rhs` equivalent under `E`. -/
def GuardedRuleValid (E : CryptoCongruence) (rule : RewriteRule) : Prop :=
  ∀ σ : Subst, evalSideCond σ rule.sideCond = true →
    E.equiv (substExpr σ rule.lhs) (substExpr σ rule.rhs)

/-- Backward-compatible alias for `GuardedRuleValid`. -/
abbrev RuleValidIn (E : CryptoCongruence) (rule : RewriteRule) : Prop :=
  GuardedRuleValid E rule

/-- Soundness of root rule application via `matchPat_sound` and side-condition check. -/
theorem applyRuleRoot_sound (E : CryptoCongruence) (rule : RewriteRule)
    (hvalid : GuardedRuleValid E rule) (dir : RewriteDir) (e e' : CryptoExpr)
    (h : applyRuleRoot rule dir e = some e') :
    E.equiv e e' := by
  cases dir with
  | forward =>
      simp only [applyRuleRoot] at h
      cases hm : matchPat rule.lhs e [] with
      | none => rw [hm] at h; cases h
      | some σ =>
          rw [hm] at h
          cases hcond : (allFreeMetasBound σ [] rule.rhs && evalSideCond σ rule.sideCond) with
          | false => simp [hcond] at h
          | true =>
              simp only [hcond, ↓reduceIte, Option.some.injEq] at h
              subst h
              simp only [Bool.and_eq_true] at hcond
              have hpat := matchPat_sound rule.lhs e [] σ hm
              rw [← hpat]
              exact hvalid σ hcond.2
  | backward =>
      simp only [applyRuleRoot] at h
      cases hm : matchPat rule.rhs e [] with
      | none => rw [hm] at h; cases h
      | some σ =>
          rw [hm] at h
          cases hcond : (allFreeMetasBound σ [] rule.lhs && evalSideCond σ rule.sideCond) with
          | false => simp [hcond] at h
          | true =>
              simp only [hcond, ↓reduceIte, Option.some.injEq] at h
              subst h
              simp only [Bool.and_eq_true] at hcond
              have hpat := matchPat_sound rule.rhs e [] σ hm
              rw [← hpat]
              exact E.symm (hvalid σ hcond.2)

private theorem exprListRel_refl (E : CryptoCongruence) (xs : List CryptoExpr) :
    ExprListRel E.equiv xs xs := by
  induction xs with
  | nil => exact ExprListRel.nil
  | cons x rest ih => exact ExprListRel.cons (E.refl x) ih

private theorem applyRuleAtList_sound (E : CryptoCongruence)
    (f : CryptoExpr → Option CryptoExpr)
    (hf : ∀ a b, f a = some b → E.equiv a b) :
    ∀ (idx : Nat) (xs ys : List CryptoExpr),
      applyRuleAtList f idx xs = some ys → ExprListRel E.equiv xs ys
  | _, [], _, h => by simp [applyRuleAtList] at h
  | 0, x :: xs, ys, h => by
      simp only [applyRuleAtList] at h
      cases hfx : f x with
      | none => rw [hfx] at h; cases h
      | some x' =>
          rw [hfx] at h
          cases h
          exact ExprListRel.cons (hf x x' hfx) (exprListRel_refl E xs)
  | n + 1, x :: xs, ys, h => by
      simp only [applyRuleAtList] at h
      cases hrest : applyRuleAtList f n xs with
      | none => rw [hrest] at h; cases h
      | some xs' =>
          rw [hrest] at h
          cases h
          exact ExprListRel.cons (E.refl x) (applyRuleAtList_sound E f hf n xs xs' hrest)

/-- Soundness of subexpression rule application `applyRuleAt` under any congruence `E`. -/
theorem applyRuleAt_sound (E : CryptoCongruence) (rule : RewriteRule)
    (hvalid : RuleValidIn E rule) (dir : RewriteDir) :
    ∀ (path : ExprPath) (e e' : CryptoExpr),
      applyRuleAt rule dir path e = some e' → E.equiv e e'
  | [], e, e', h => applyRuleRoot_sound E rule hvalid dir e e' h
  | 0 :: rest, .unOp op e, e', h => by
      simp only [applyRuleAt] at h
      cases hrec : applyRuleAt rule dir rest e with
      | none => rw [hrec] at h; cases h
      | some e₁ =>
          rw [hrec] at h; cases h
          exact E.congUnOp op (applyRuleAt_sound E rule hvalid dir rest e e₁ hrec)
  | 0 :: rest, .binOp op l r, e', h => by
      simp only [applyRuleAt] at h
      cases hrec : applyRuleAt rule dir rest l with
      | none => rw [hrec] at h; cases h
      | some l₁ =>
          rw [hrec] at h; cases h
          exact E.congBinOpL op r (applyRuleAt_sound E rule hvalid dir rest l l₁ hrec)
  | 1 :: rest, .binOp op l r, e', h => by
      simp only [applyRuleAt] at h
      cases hrec : applyRuleAt rule dir rest r with
      | none => rw [hrec] at h; cases h
      | some r₁ =>
          rw [hrec] at h; cases h
          exact E.congBinOpR op l (applyRuleAt_sound E rule hvalid dir rest r r₁ hrec)
  | 0 :: rest, .letBind x r b, e', h => by
      simp only [applyRuleAt] at h
      cases hrec : applyRuleAt rule dir rest r with
      | none => rw [hrec] at h; cases h
      | some r₁ =>
          rw [hrec] at h; cases h
          exact E.congLetRhs x b (applyRuleAt_sound E rule hvalid dir rest r r₁ hrec)
  | 1 :: rest, .letBind x r b, e', h => by
      simp only [applyRuleAt] at h
      cases hrec : applyRuleAt rule dir rest b with
      | none => rw [hrec] at h; cases h
      | some b₁ =>
          rw [hrec] at h; cases h
          exact E.congLetBdy x r (applyRuleAt_sound E rule hvalid dir rest b b₁ hrec)
  | 0 :: rest, .sample x d b, e', h => by
      simp only [applyRuleAt] at h
      cases hrec : applyRuleAt rule dir rest b with
      | none => rw [hrec] at h; cases h
      | some b₁ =>
          rw [hrec] at h; cases h
          exact E.congSample x d (applyRuleAt_sound E rule hvalid dir rest b b₁ hrec)
  | idx :: rest, .app fn args, e', h => by
      simp only [applyRuleAt] at h
      cases hrec : applyRuleAtList (applyRuleAt rule dir rest) idx args with
      | none => rw [hrec] at h; cases h
      | some args' =>
          rw [hrec] at h; cases h
          exact E.congApp fn (applyRuleAtList_sound E (applyRuleAt rule dir rest)
            (applyRuleAt_sound E rule hvalid dir rest) idx args args' hrec)
  | _ :: _, .var _, _, h
  | _ :: _, .const _, _, h
  | (_ + 1) :: _, .unOp _ _, _, h
  | (_ + 2) :: _, .binOp _ _ _, _, h
  | (_ + 2) :: _, .letBind _ _ _, _, h
  | (_ + 1) :: _, .sample _ _ _, _, h => by
      simp [applyRuleAt] at h

/-!
## 5. Canonical 152-Rule AST Table & Verified Replayer (`replayCryptoExprSteps`)
-/

private abbrev v (s : String) : CryptoExpr := .var s
private abbrev c0 : CryptoExpr := .const .zero
private abbrev c1 : CryptoExpr := .const .one
private abbrev c2 : CryptoExpr := .const (.nat 2)
private abbrev cid : CryptoExpr := .const .id
private abbrev call1 : CryptoExpr := .const .allOnes
private abbrev cbot : CryptoExpr := .const .bot

private abbrev p1 (a : String) : RuleSideCond := .pureMeta a
private abbrev p2 (a b : String) : RuleSideCond := .both (.pureMeta a) (.pureMeta b)

def rules_s1 : List RewriteRule := [
  -- Stratum 1: Algebraic / Bitwise / Group (20)
  ⟨"rw_xor_comm", .binOp .xor (v "a") (v "b"), .binOp .xor (v "b") (v "a"), .none⟩,
  ⟨"rw_xor_assoc", .binOp .xor (.binOp .xor (v "a") (v "b")) (v "c"),
                   .binOp .xor (v "a") (.binOp .xor (v "b") (v "c")), .none⟩,
  ⟨"rw_xor_zero_right", .binOp .xor (v "a") c0, v "a", .none⟩,
  ⟨"rw_xor_zero_left", .binOp .xor c0 (v "a"), v "a", .none⟩,
  ⟨"rw_xor_self", .binOp .xor (v "a") (v "a"), c0, p1 "a"⟩,
  ⟨"rw_xor_cancel_right", .binOp .xor (.binOp .xor (v "a") (v "b")) (v "b"), v "a", p1 "b"⟩,
  ⟨"rw_add_comm", .binOp .modAdd (v "a") (v "b"), .binOp .modAdd (v "b") (v "a"), .none⟩,
  ⟨"rw_add_assoc", .binOp .modAdd (.binOp .modAdd (v "a") (v "b")) (v "c"),
                   .binOp .modAdd (v "a") (.binOp .modAdd (v "b") (v "c")), .none⟩,
  ⟨"rw_add_zero_right", .binOp .modAdd (v "a") c0, v "a", .none⟩,
  ⟨"rw_sub_self", .binOp .modSub (v "a") (v "a"), c0, p1 "a"⟩,
  ⟨"rw_mul_comm", .binOp .modMul (v "a") (v "b"), .binOp .modMul (v "b") (v "a"), .none⟩,
  ⟨"rw_mul_assoc", .binOp .modMul (.binOp .modMul (v "a") (v "b")) (v "c"),
                   .binOp .modMul (v "a") (.binOp .modMul (v "b") (v "c")), .none⟩,
  ⟨"rw_mul_one_right", .binOp .modMul (v "a") c1, v "a", .none⟩,
  ⟨"rw_gmul_comm", .binOp .gmul (v "a") (v "b"), .binOp .gmul (v "b") (v "a"), .none⟩,
  ⟨"rw_gmul_assoc", .binOp .gmul (.binOp .gmul (v "a") (v "b")) (v "c"),
                    .binOp .gmul (v "a") (.binOp .gmul (v "b") (v "c")), .none⟩,
  ⟨"rw_gmul_id_right", .binOp .gmul (v "a") cid, v "a", .none⟩,
  ⟨"rw_gmul_inv_right", .binOp .gmul (v "a") (.unOp .grpInv (v "a")), cid, p1 "a"⟩,
  ⟨"rw_gexp_add", .binOp .gmul (.binOp .gexp (v "g") (v "a")) (.binOp .gexp (v "g") (v "b")),
                  .binOp .gexp (v "g") (.binOp .modAdd (v "a") (v "b")), p1 "g"⟩,
  ⟨"rw_gexp_mul", .binOp .gexp (.binOp .gexp (v "g") (v "a")) (v "b"),
                  .binOp .gexp (v "g") (.binOp .modMul (v "a") (v "b")), .none⟩,
  ⟨"rw_gexp_zero", .binOp .gexp (v "g") c0, cid, .none⟩
]

def rules_4a : List RewriteRule := [
  -- Phase 4A: BitVec / XOR / Masking / ARX (8)
  ⟨"rw_bv_and_idemp", .binOp .bvAnd (v "x") (v "x"), v "x", p1 "x"⟩,
  ⟨"rw_bv_or_idemp", .binOp .bvOr (v "x") (v "x"), v "x", p1 "x"⟩,
  ⟨"rw_bv_and_zero", .binOp .bvAnd (v "x") c0, c0, .none⟩,
  ⟨"rw_bv_or_zero", .binOp .bvOr (v "x") c0, v "x", .none⟩,
  ⟨"rw_bv_xor_cancel_right", .binOp .xor (.binOp .xor (v "x") (v "y")) (v "y"), v "x", p1 "y"⟩,
  ⟨"rw_bv_xor_cancel_left", .binOp .xor (v "y") (.binOp .xor (v "y") (v "x")), v "x", p1 "y"⟩,
  ⟨"rw_bv_rotl_rotr_inv", .binOp .rotr (.binOp .rotl (v "x") (v "k")) (v "k"), v "x", p1 "k"⟩,
  ⟨"rw_bv_not_inv", .unOp .bvNot (.unOp .bvNot (v "x")), v "x", .none⟩,

  -- Phase 4A: Modular Arithmetic, Group & Pairing (12)
  ⟨"rw_mod_add_zero", .binOp .modAdd c0 (v "a"), v "a", .none⟩,
  ⟨"rw_mod_mul_one", .binOp .modMul c1 (v "a"), v "a", .none⟩,
  ⟨"rw_mod_mul_zero", .binOp .modMul (v "a") c0, c0, .none⟩,
  ⟨"rw_mod_neg_inv", .unOp .neg (.unOp .neg (v "a")), v "a", .none⟩,
  ⟨"rw_mod_sub_self", .binOp .modSub (v "a") (v "a"), c0, p1 "a"⟩,
  ⟨"rw_mod_sub_cancel", .binOp .modSub (.binOp .modAdd (v "a") (v "b")) (v "b"), v "a", p1 "b"⟩,
  ⟨"rw_grp_inv_inv", .unOp .grpInv (.unOp .grpInv (v "a")), v "a", .none⟩,
  ⟨"rw_grp_mul_inv_self", .binOp .gmul (.unOp .grpInv (v "a")) (v "a"), cid, p1 "a"⟩,
  ⟨"rw_grp_exp_zero", .binOp .gexp (v "g") c0, cid, .none⟩,
  ⟨"rw_grp_exp_one", .binOp .gexp (v "g") c1, v "g", .none⟩,
  ⟨"rw_pairing_bilin_left", .binOp .pairing (.binOp .gexp (v "g1") (v "a")) (v "g2"),
                            .binOp .gexp (.binOp .pairing (v "g1") (v "g2")) (v "a"), .none⟩,
  ⟨"rw_pairing_bilin_right", .binOp .pairing (v "g1") (.binOp .gexp (v "g2") (v "b")),
                             .binOp .gexp (.binOp .pairing (v "g1") (v "g2")) (v "b"), .none⟩,

  -- Phase 4A: TDP, NTT & Homomorphic Algebra (7)
  ⟨"rw_tdp_eval_invert", .binOp .tdpInv (v "td") (.binOp .tdpEval (v "pk") (v "x")), v "x",
    .keyPairMeta "pk" "td"⟩,
  ⟨"rw_tdp_invert_eval", .binOp .tdpEval (v "pk") (.binOp .tdpInv (v "td") (v "y")), v "y",
    .keyPairMeta "pk" "td"⟩,
  ⟨"rw_ntt_intt_inv", .unOp .intt (.unOp .ntt (v "x")), v "x", .none⟩,
  ⟨"rw_intt_ntt_inv", .unOp .ntt (.unOp .intt (v "x")), v "x", .none⟩,
  ⟨"rw_paillier_add_hom",
    .app "paillier_dec" [v "sk", .app "paillier_ct_mul" [v "c1", v "c2"]],
    .binOp .modAdd (.app "paillier_dec" [v "sk", v "c1"]) (.app "paillier_dec" [v "sk", v "c2"]), p1 "sk"⟩,
  ⟨"rw_gm_xor_hom",
    .app "gm_dec" [v "sk", .app "gm_ct_mul" [v "c1", v "c2"]],
    .binOp .xor (.app "gm_dec" [v "sk", v "c1"]) (.app "gm_dec" [v "sk", v "c2"]), p1 "sk"⟩,
  ⟨"rw_elgamal_mul_hom",
    .app "elgamal_dec" [v "sk", .app "elgamal_ct_mul" [v "c1", v "c2"]],
    .binOp .gmul (.app "elgamal_dec" [v "sk", v "c1"]) (.app "elgamal_dec" [v "sk", v "c2"]), p1 "sk"⟩
]

def rules_4b_bv : List RewriteRule := [
  -- Phase 4B: BitVec / Masking / Shift / DeMorgan / ARX (16)
  ⟨"rw_bv_and_comm", .binOp .bvAnd (v "a") (v "b"), .binOp .bvAnd (v "b") (v "a"), .none⟩,
  ⟨"rw_bv_or_comm", .binOp .bvOr (v "a") (v "b"), .binOp .bvOr (v "b") (v "a"), .none⟩,
  ⟨"rw_bv_and_assoc", .binOp .bvAnd (.binOp .bvAnd (v "a") (v "b")) (v "c"),
                      .binOp .bvAnd (v "a") (.binOp .bvAnd (v "b") (v "c")), .none⟩,
  ⟨"rw_bv_or_assoc", .binOp .bvOr (.binOp .bvOr (v "a") (v "b")) (v "c"),
                     .binOp .bvOr (v "a") (.binOp .bvOr (v "b") (v "c")), .none⟩,
  ⟨"rw_bv_and_absorb_or", .binOp .bvAnd (v "a") (.binOp .bvOr (v "a") (v "b")), v "a", p1 "a"⟩,
  ⟨"rw_bv_or_absorb_and", .binOp .bvOr (v "a") (.binOp .bvAnd (v "a") (v "b")), v "a", p1 "a"⟩,
  ⟨"rw_bv_demorgan_and", .unOp .bvNot (.binOp .bvAnd (v "a") (v "b")),
                         .binOp .bvOr (.unOp .bvNot (v "a")) (.unOp .bvNot (v "b")), .none⟩,
  ⟨"rw_bv_demorgan_or", .unOp .bvNot (.binOp .bvOr (v "a") (v "b")),
                        .binOp .bvAnd (.unOp .bvNot (v "a")) (.unOp .bvNot (v "b")), .none⟩,
  ⟨"rw_bv_xor_not_left", .binOp .xor (.unOp .bvNot (v "a")) (v "b"),
                         .unOp .bvNot (.binOp .xor (v "a") (v "b")), .none⟩,
  ⟨"rw_bv_xor_not_right", .binOp .xor (v "a") (.unOp .bvNot (v "b")),
                          .unOp .bvNot (.binOp .xor (v "a") (v "b")), .none⟩,
  ⟨"rw_bv_rotl_zero", .binOp .rotl (v "x") c0, v "x", .none⟩,
  ⟨"rw_bv_rotr_zero", .binOp .rotr (v "x") c0, v "x", .none⟩,
  ⟨"rw_bv_shl_zero", .binOp .bvShl (v "x") c0, v "x", .none⟩,
  ⟨"rw_bv_shr_zero", .binOp .bvShr (v "x") c0, v "x", .none⟩,
  ⟨"rw_bv_and_mask_idemp", .binOp .bvAnd (.binOp .bvAnd (v "x") (v "m")) (v "m"),
                           .binOp .bvAnd (v "x") (v "m"), p1 "m"⟩,
  ⟨"rw_bv_sub_self", .binOp .bvSub (v "x") (v "x"), c0, p1 "x"⟩
]

def rules_4b_mod : List RewriteRule := [
  -- Phase 4B: Modular Ring / Field / Group / Pairing (18)
  ⟨"rw_mod_add_zero_left", .binOp .modAdd c0 (v "a"), v "a", .none⟩,
  ⟨"rw_mod_mul_one_left", .binOp .modMul c1 (v "a"), v "a", .none⟩,
  ⟨"rw_mod_mul_zero_left", .binOp .modMul c0 (v "a"), c0, .none⟩,
  ⟨"rw_mod_sub_zero", .binOp .modSub (v "a") c0, v "a", .none⟩,
  ⟨"rw_mod_neg_zero", .unOp .neg c0, c0, .none⟩,
  ⟨"rw_mod_add_neg_left", .binOp .modAdd (.unOp .neg (v "a")) (v "a"), c0, p1 "a"⟩,
  ⟨"rw_mod_dist_left", .binOp .modMul (v "a") (.binOp .modAdd (v "b") (v "c")),
                       .binOp .modAdd (.binOp .modMul (v "a") (v "b")) (.binOp .modMul (v "a") (v "c")), p1 "a"⟩,
  ⟨"rw_mod_dist_right", .binOp .modMul (.binOp .modAdd (v "a") (v "b")) (v "c"),
                        .binOp .modAdd (.binOp .modMul (v "a") (v "c")) (.binOp .modMul (v "b") (v "c")), p1 "c"⟩,
  ⟨"rw_grp_mul_id_left", .binOp .gmul cid (v "a"), v "a", .none⟩,
  ⟨"rw_grp_inv_id", .unOp .grpInv cid, cid, .none⟩,
  ⟨"rw_grp_mul_inv_left", .binOp .gmul (.unOp .grpInv (v "a")) (v "a"), cid, p1 "a"⟩,
  ⟨"rw_grp_exp_mul_dist", .binOp .gexp (.binOp .gmul (v "g") (v "h")) (v "a"),
                          .binOp .gmul (.binOp .gexp (v "g") (v "a")) (.binOp .gexp (v "h") (v "a")), p1 "a"⟩,
  ⟨"rw_grp_exp_neg", .binOp .gexp (v "g") (.unOp .neg (v "a")),
                     .unOp .grpInv (.binOp .gexp (v "g") (v "a")), .none⟩,
  ⟨"rw_pairing_inv_left", .binOp .pairing (.unOp .grpInv (v "g1")) (v "g2"),
                          .unOp .grpInv (.binOp .pairing (v "g1") (v "g2")), .none⟩,
  ⟨"rw_pairing_inv_right", .binOp .pairing (v "g1") (.unOp .grpInv (v "g2")),
                           .unOp .grpInv (.binOp .pairing (v "g1") (v "g2")), .none⟩,
  ⟨"rw_pairing_id_left", .binOp .pairing cid (v "g2"), cid, .none⟩,
  ⟨"rw_pairing_id_right", .binOp .pairing (v "g1") cid, cid, .none⟩,
  ⟨"rw_pairing_mul_left", .binOp .pairing (.binOp .gmul (v "g1") (v "g2")) (v "h"),
                          .binOp .gmul (.binOp .pairing (v "g1") (v "h")) (.binOp .pairing (v "g2") (v "h")), p1 "h"⟩
]

def rules_4b_com : List RewriteRule := [
  -- Phase 4B: Commitments / NTT / LWE / Rerandomization / Goldreich-Levin (10)
  ⟨"rw_commit_pedersen_hom",
    .binOp .gmul (.binOp .pedersenCom (v "m1") (v "r1")) (.binOp .pedersenCom (v "m2") (v "r2")),
    .binOp .pedersenCom (.binOp .modAdd (v "m1") (v "m2")) (.binOp .modAdd (v "r1") (v "r2")), .none⟩,
  ⟨"rw_commit_pedersen_zero", .binOp .pedersenCom c0 c0, cid, .none⟩,
  ⟨"rw_ntt_add_hom", .unOp .ntt (.binOp .modAdd (v "a") (v "b")),
                     .binOp .modAdd (.unOp .ntt (v "a")) (.unOp .ntt (v "b")), .none⟩,
  ⟨"rw_ntt_zero", .unOp .ntt c0, c0, .none⟩,
  ⟨"rw_intt_zero", .unOp .intt c0, c0, .none⟩,
  ⟨"rw_lwe_sample_add_zero",
    .binOp .modAdd (.binOp .modAdd (.binOp .modMul (v "a") (v "s")) (v "e")) c0,
    .binOp .modAdd (.binOp .modMul (v "a") (v "s")) (v "e"), .none⟩,
  ⟨"rw_paillier_rerand_dec", .binOp .dec (v "sk") (.app "paillier_rerand" [v "pk", v "c", v "r"]),
                             .binOp .dec (v "sk") (v "c"),
                             .both (.keyPairMeta "pk" "sk") (.both (p2 "pk" "c") (p1 "r"))⟩,
  ⟨"rw_elgamal_rerand_dec", .binOp .dec (v "sk") (.app "elgamal_rerand" [v "pk", v "c", v "r"]),
                            .binOp .dec (v "sk") (v "c"),
                            .both (.keyPairMeta "pk" "sk") (.both (p2 "pk" "c") (p1 "r"))⟩,
  ⟨"rw_gm_rerand_dec", .binOp .dec (v "sk") (.app "gm_rerand" [v "pk", v "c", v "r"]),
                       .binOp .dec (v "sk") (v "c"),
                       .both (.keyPairMeta "pk" "sk") (.both (p2 "pk" "c") (p1 "r"))⟩,
  ⟨"rw_gl_bit_zero", .binOp .glInnerProd (v "x") c0, c0, .none⟩
]

def rules_s2 : List RewriteRule := [
  -- Stratum 2: Guarded Distributional / IT Masking (10)
  ⟨"rw_otp_mask_elim", .sample "k" "BitVec" (.binOp .xor (v "k") (v "m")),
                       .sample "k" "BitVec" (v "k"),
                       .both (.isBoundVar "k") (.notFreeIn "k" "m")⟩,
  ⟨"rw_add_mask_elim", .sample "k" "ZMod" (.binOp .modAdd (v "k") (v "m")),
                       .sample "k" "ZMod" (v "k"),
                       .both (.isBoundVar "k") (.notFreeIn "k" "m")⟩,
  ⟨"rw_gexp_blind", .sample "r" "ZMod" (.binOp .gexp (v "g") (.binOp .modAdd (v "r") (v "x"))),
                    .sample "r" "ZMod" (.binOp .gexp (v "g") (v "r")),
                    .both (.isBoundVar "r") (.both (.notFreeIn "r" "g") (.notFreeIn "r" "x"))⟩,
  ⟨"rw_dead_sample_elim", .sample "k" "BitVec" (v "body"), v "body", .notFreeIn "k" "body"⟩,
  ⟨"rw_dead_sample_elim_zq", .sample "k" "ZMod" (v "body"), v "body", .notFreeIn "k" "body"⟩,
  ⟨"rw_sample_commute", .sample "x" "D1" (.sample "y" "D2" (v "body")),
                        .sample "y" "D2" (.sample "x" "D1" (v "body")), .none⟩,
  ⟨"rw_sample_unused_elim", .sample "x" "U" (v "body"), v "body", .notFreeIn "x" "body"⟩,
  ⟨"rw_xor_mask_left_elim", .sample "k" "BitVec" (.binOp .xor (v "m") (v "k")),
                            .sample "k" "BitVec" (v "k"),
                            .both (.isBoundVar "k") (.notFreeIn "k" "m")⟩,
  ⟨"rw_add_mask_left_elim", .sample "k" "ZMod" (.binOp .modAdd (v "m") (v "k")),
                            .sample "k" "ZMod" (v "k"),
                            .both (.isBoundVar "k") (.notFreeIn "k" "m")⟩,
  ⟨"rw_mul_mask_left_elim", .sample "k" "ZMod" (.binOp .modMul (v "m") (v "k")),
                            .sample "k" "ZMod" (v "k"),
                            .both (.isBoundVar "k") (.both (.notFreeIn "k" "m") (.unitConstMeta "m"))⟩
]

def rules_s34 : List RewriteRule := [
  -- Stratum 3: Guarded Oracle / ROM (5)
  ⟨"rw_ro_lazy_eager", .app "eager_ro" [v "T", v "qs"], .app "lazy_ro" [v "T", v "qs"], .none⟩,
  ⟨"rw_ro_presample", .app "lazy_ro" [v "T", v "qs"], .app "presample_ro" [v "T", v "qs"], .none⟩,
  ⟨"rw_ro_domain_split", .binOp .roDomainSplit (v "H") (v "tags"),
                         .app "indep_ro_pair" [v "H", v "tags"], .none⟩,
  ⟨"rw_ro_consistent_repeat", .app "ro_repeat" [v "T", v "q", v "rest"],
                              .app "ro_cached" [v "T", v "q", v "rest"], .none⟩,
  ⟨"rw_ro_domain_sep_comm", .app "split_oracle" [v "f", v "t1", v "t2"],
                            .app "swap_pair" [.app "split_oracle" [v "f", v "t2", v "t1"]], .none⟩,

  -- Stratum 4: SSP Package / AEAD / KEM / FO / QROM Composition (14)
  ⟨"rw_ssp_comp_assoc", .binOp .pkgSeq (.binOp .pkgSeq (v "P") (v "Q")) (v "R"),
                        .binOp .pkgSeq (v "P") (.binOp .pkgSeq (v "Q") (v "R")), .none⟩,
  ⟨"rw_ssp_comp_id_left", .binOp .pkgSeq cid (v "P"), v "P", .none⟩,
  ⟨"rw_ssp_comp_id_right", .binOp .pkgSeq (v "P") cid, v "P", .none⟩,
  ⟨"rw_ssp_par_comm", .binOp .pkgPar (v "P") (v "Q"), .binOp .pkgPar (v "Q") (v "P"), .none⟩,
  ⟨"rw_aead_enc_dec_roundtrip",
    .app "aead_dec" [v "k", v "n", v "ad", .app "aead_enc" [v "k", v "n", v "ad", v "m"]],
    v "m", .both (p1 "k") (p2 "n" "ad")⟩,
  ⟨"rw_kem_encaps_decaps_roundtrip",
    .app "kem_decaps" [v "sk", .unOp .projFst (.app "kem_encaps" [v "pk", v "r"])],
    .app "some" [.unOp .projSnd (.app "kem_encaps" [v "pk", v "r"])],
    .both (.keyPairMeta "pk" "sk") (p2 "pk" "r")⟩,
  ⟨"rw_pkg_seq_assoc", .binOp .pkgSeq (.binOp .pkgSeq (v "P") (v "Q")) (v "R"),
                       .binOp .pkgSeq (v "P") (.binOp .pkgSeq (v "Q") (v "R")), .none⟩,
  ⟨"rw_pkg_seq_id_left", .binOp .pkgSeq cid (v "P"), v "P", .none⟩,
  ⟨"rw_pkg_seq_id_right", .binOp .pkgSeq (v "P") cid, v "P", .none⟩,
  ⟨"rw_aead_aad_mismatch_reject",
    .app "aead_dec" [v "k", v "n", v "ad2", .app "aead_enc" [v "k", v "n", v "ad1", v "m"]],
    cbot, .both (.distinctConstMeta "ad1" "ad2") (.both (p2 "k" "n") (p1 "m"))⟩,
  ⟨"rw_kem_implicit_reject_uniform",
    .sample "s" "BitVec" (.app "kem_reject" [v "s", v "ct"]),
    .sample "s" "BitVec" (v "s"),
    .both (.isBoundVar "s") (.both (.notFreeIn "s" "ct") (p1 "ct"))⟩,
  ⟨"rw_fo_derand_enc_equiv",
    .app "pke_enc" [v "pk", v "m", .binOp .roQuery (v "tag") (v "m")],
    .app "fo_derand_enc" [v "pk", v "tag", v "m"], p2 "pk" "m"⟩,
  ⟨"rw_prf_prg_stretch_equiv", .app "prf_stretch" [v "k", v "x"], .app "prg_stretch" [v "k", v "x"], .none⟩,
  ⟨"rw_hybrid_step_id", .app "hybrid_step" [v "P"], v "P", .none⟩
]

def rules_p6_mba : List RewriteRule := [
  -- Phase 6: MBA — Mixed Boolean-Arithmetic (12)
  ⟨"rw_mba_add_to_xor_and",
    .binOp .bvAdd (v "x") (v "y"),
    .binOp .bvAdd (.binOp .xor (v "x") (v "y"))
                  (.binOp .bvAdd (.binOp .bvAnd (v "x") (v "y")) (.binOp .bvAnd (v "x") (v "y"))),
    p2 "x" "y"⟩,
  ⟨"rw_mba_xor_and_to_add",
    .binOp .bvAdd (.binOp .xor (v "x") (v "y"))
                  (.binOp .bvAdd (.binOp .bvAnd (v "x") (v "y")) (.binOp .bvAnd (v "x") (v "y"))),
    .binOp .bvAdd (v "x") (v "y"),
    p2 "x" "y"⟩,
  ⟨"rw_mba_or_to_xor_and",
    .binOp .bvOr (v "x") (v "y"),
    .binOp .bvAdd (.binOp .xor (v "x") (v "y")) (.binOp .bvAnd (v "x") (v "y")),
    p2 "x" "y"⟩,
  ⟨"rw_mba_xor_to_or_sub_and",
    .binOp .xor (v "x") (v "y"),
    .binOp .bvSub (.binOp .bvOr (v "x") (v "y")) (.binOp .bvAnd (v "x") (v "y")),
    p2 "x" "y"⟩,
  ⟨"rw_mba_sub_to_xor_andnot",
    .binOp .bvSub (v "x") (v "y"),
    .binOp .bvSub (.binOp .xor (v "x") (v "y"))
                  (.binOp .bvAdd (.binOp .bvAnd (.unOp .bvNot (v "x")) (v "y"))
                                 (.binOp .bvAnd (.unOp .bvNot (v "x")) (v "y"))),
    p2 "x" "y"⟩,
  ⟨"rw_mba_neg_to_not_inc", .unOp .bvNeg (v "x"), .binOp .bvAdd (.unOp .bvNot (v "x")) c1, .none⟩,
  ⟨"rw_mba_not_to_neg_dec", .unOp .bvNot (v "x"), .binOp .bvSub (.unOp .bvNeg (v "x")) c1, .none⟩,
  ⟨"rw_mba_add_not_cancel", .binOp .bvAdd (v "x") (.unOp .bvNot (v "x")), call1, p1 "x"⟩,
  ⟨"rw_mba_and_or_sum",
    .binOp .bvAdd (.binOp .bvAnd (v "x") (v "y")) (.binOp .bvOr (v "x") (v "y")),
    .binOp .bvAdd (v "x") (v "y"),
    p2 "x" "y"⟩,
  ⟨"rw_mba_xor_double_and",
    .binOp .xor (v "x") (v "y"),
    .binOp .bvSub (.binOp .bvAdd (v "x") (v "y"))
                  (.binOp .bvAdd (.binOp .bvAnd (v "x") (v "y")) (.binOp .bvAnd (v "x") (v "y"))),
    p2 "x" "y"⟩,
  ⟨"rw_mba_rotl_rotr_cancel", .binOp .rotr (.binOp .rotl (v "x") (v "k")) (v "k"), v "x", p1 "k"⟩,
  ⟨"rw_mba_rotr_rotl_cancel", .binOp .rotl (.binOp .rotr (v "x") (v "k")) (v "k"), v "x", p1 "k"⟩
]

def rules_p6_rest : List RewriteRule := [
  -- Phase 6: Relational Frames / Presampling / ITree / Game AST (10)
  ⟨"rw_frame_fresh_comm", .binOp .frameSep (v "s1") (v "s2"), .binOp .frameSep (v "s2") (v "s1"),
    .both (.isFreshFrame "s1") (.isFreshFrame "s2")⟩,
  ⟨"rw_frame_disjoint_table_swap",
    .app "tbl_upd" [.app "tbl_upd" [v "t", v "k1", v "v1"], v "k2", v "v2"],
    .app "tbl_upd" [.app "tbl_upd" [v "t", v "k2", v "v2"], v "k1", v "v1"],
    .distinctConstMeta "k1" "k2"⟩,
  ⟨"rw_frame_indep_drop_unused", .unOp .projFst (.binOp .frameSep (v "m") (v "s")), v "m",
    .both (.isUnusedFrame "s") (p1 "s")⟩,
  ⟨"rw_presample_ro_commit", .binOp .presampleCommit (v "t") (v "k"),
                             .app "lazy_ro_draw" [v "t", v "k"], .none⟩,
  ⟨"rw_presample_tape_advance", .app "tape_advance" [.app "tape_push" [v "k", v "val", v "t"]],
                                v "t", p2 "k" "val"⟩,
  ⟨"rw_presample_reprogram_disjoint",
    .app "tape_lookup" [.binOp .presampleReprogram (v "t") (v "kv"), v "k"],
    .app "tape_lookup" [v "t", v "k"],
    .distinctConstMeta "kv" "k"⟩,
  ⟨"rw_itree_reject_unroll", .binOp .rejectUnroll (v "rs") (v "k"),
                             .app "reject_step" [v "rs", v "k"], .none⟩,
  ⟨"rw_itree_reject_uniform", .app "reject_cond_dist" [v "rs", v "k"],
                              .app "uniform_accepted" [v "rs"],
                              .both (p1 "rs") (.isIndepRejectParam "k")⟩,
  ⟨"rw_game_alpha_rename", .letBind "x" (v "r") (v "b"), .letBind "y" (v "r") (v "b"),
    .both (.notFreeIn "x" "b") (.notFreeIn "y" "b")⟩,
  ⟨"rw_game_dead_assign_elim", .letBind "x" (v "r") (v "b"), v "b",
    .both (.notFreeIn "x" "b") (p1 "r")⟩,

  -- Phase 6: H-Coeff / Indiff / AGM / GGM (10)
  ⟨"rw_hcoeff_good_bad_split", .binOp .hcoeffSplit (v "E") (v "bad"),
                               .app "good_plus_bad" [v "E", v "bad"], .none⟩,
  ⟨"rw_hcoeff_em_key_mask",
    .binOp .xor (.app "perm" [.binOp .xor (v "x") (v "k1")]) (v "k2"),
    .app "em_cipher" [v "k1", v "k2", v "x"], .none⟩,
  ⟨"rw_hcoeff_cbc_iv_xor",
    .sample "iv" "BitVec" (.app "bc_enc" [v "k", .binOp .xor (v "m") (v "iv")]),
    .sample "iv" "BitVec" (.app "bc_enc" [v "k", v "iv"]),
    .both (.isBoundVar "iv") (.both (.notFreeIn "iv" "k") (.notFreeIn "iv" "m"))⟩,
  ⟨"rw_indiff_sponge_absorb_pad", .app "sponge_absorb" [v "s", .unOp .spongePad (v "m")],
                                  .app "sponge_ro_view" [v "s", v "m"], .none⟩,
  ⟨"rw_indiff_md_chop_domain", .unOp .mdChop (.app "md_iter" [v "iv", v "m"]),
                               .app "md_chop_ro" [v "iv", v "m"], .none⟩,
  ⟨"rw_indiff_sim_lazy_perm", .binOp .indiffSim (v "P") (.app "pinv" [v "P", v "y"]), v "y", p1 "P"⟩,
  ⟨"rw_agm_linear_rep_expand", .binOp .agmLinRep (v "srs") (v "coeffs"),
                               .binOp .gexp (.app "srs_gen" [v "srs"])
                                 (.app "eval_poly" [v "coeffs", .app "srs_tau" [v "srs"]]), p1 "srs"⟩,
  ⟨"rw_agm_pairing_poly_check", .binOp .agmPairCheck (v "p1") (v "p2"),
                                .app "poly_zero_at_tau" [v "p1", v "p2"], .none⟩,
  ⟨"rw_agm_kzg_eval_open", .binOp .kzgOpen (v "C") (v "pi"),
                           .app "kzg_verified" [v "C", v "pi"], .none⟩,
  ⟨"rw_ggm_blind_handle_iso", .unOp .blindHandle (.unOp .blindHandle (v "h")), v "h", .none⟩,
  -- KI-02 Part 3 / W1-P2-08: Commutative Probability + State Monad (1)
  ⟨"rw_effect_sample_swap",
    .app "effect_bind" [v "y", v "e", .app "sample" [v "x", v "D", v "b"]],
    .app "sample" [v "x", v "D", .app "effect_bind" [v "y", v "e", v "b"]],
    .both (.distinctVarMeta "x" "y")
      (.both (.varMetaNotFreeIn "x" "e") (.varMetaNotFreeIn "y" "D"))⟩
]

/-- Canonical 153-rule deep-embedded AST rewrite table matching every theorem in
    `ProofOven.Metatheory.RewriteSoundness` (120 baseline + 32 Phase 6 + 1 KI-02 rule),
    with explicit soundness side conditions (`R2-LEAN-01`). -/
def canonicalRuleTable : List RewriteRule :=
  rules_s1 ++ rules_4a ++ rules_4b_bv ++ rules_4b_mod ++ rules_4b_com ++
  rules_s2 ++ rules_s34 ++ rules_p6_mba ++ rules_p6_rest

/-- Exact rule count check: `canonicalRuleTable` contains 153 rules. -/
theorem canonicalRuleTable_length : canonicalRuleTable.length = 153 := by
  rfl

/-- Look up a deep-embedded `RewriteRule` by its identifier in `canonicalRuleTable`. -/
def lookupRule (ruleId : String) : Option RewriteRule :=
  canonicalRuleTable.find? (fun r => r.ruleId == ruleId)

/-- Soundness of `lookupRule`: any returned rule belongs to `canonicalRuleTable` and has the
    requested `ruleId`. -/
theorem lookupRule_mem {ruleId : String} {rule : RewriteRule}
    (h : lookupRule ruleId = some rule) :
    rule ∈ canonicalRuleTable ∧ rule.ruleId = ruleId := by
  unfold lookupRule at h
  have hmem : rule ∈ canonicalRuleTable := List.mem_of_find?_eq_some h
  have hpred : (fun r : RewriteRule => r.ruleId == ruleId) rule = true :=
    List.find?_some (p := fun r : RewriteRule => r.ruleId == ruleId) h
  exact ⟨hmem, eq_of_beq hpred⟩

/-- A single verified deep-embedded AST rewrite step inside a zero-TCB proof trace. -/
structure CryptoExprStep where
  ruleId : String
  dir    : RewriteDir
  path   : ExprPath
  before : CryptoExpr
  after  : CryptoExpr
  deriving DecidableEq, Repr

/-- Zero-TCB AST rewrite trace replayer:
    For each step `s`, looks up `s.ruleId` in `canonicalRuleTable`, checks `s.before == cur`,
    runs `applyRuleAt rule s.dir s.path cur` inside the Lean kernel, and verifies the computed
    result AST equals `s.after`, chaining continuously to `target`. -/
def replayCryptoExprSteps (cur target : CryptoExpr) : List CryptoExprStep → Bool
  | [] => cur == target
  | s :: rest =>
      match lookupRule s.ruleId with
      | none => false
      | some rule =>
          (s.before == cur) &&
          (applyRuleAt rule s.dir s.path cur == some s.after) &&
          replayCryptoExprSteps s.after target rest

/-- Side-condition-guarded congruence validity across the entire 152-rule canonical table (`R2-LEAN-01`). -/
def GuardedCanonicalTableValid (E : CryptoCongruence) : Prop :=
  ∀ r, r ∈ canonicalRuleTable → GuardedRuleValid E r

/-- Backward-compatible alias for `GuardedCanonicalTableValid`. -/
abbrev CanonicalTableValid (E : CryptoCongruence) : Prop :=
  GuardedCanonicalTableValid E

/-- Core zero-TCB soundness theorem for `replayCryptoExprSteps`:
    whenever `replayCryptoExprSteps lhs rhs steps = true`, then for EVERY congruence
    equivalence `E` validating `canonicalRuleTable` under `GuardedCanonicalTableValid`,
    `E.equiv lhs rhs` holds! `proofoven-rewrite` is completely outside the L3 TCB. -/
theorem replayCryptoExprSteps_sound (E : CryptoCongruence) (hE : GuardedCanonicalTableValid E)
    (lhs rhs : CryptoExpr) (steps : List CryptoExprStep)
    (h : replayCryptoExprSteps lhs rhs steps = true) :
    E.equiv lhs rhs := by
  induction steps generalizing lhs with
  | nil =>
      simp only [replayCryptoExprSteps] at h
      have heq : lhs = rhs := eq_of_beq h
      subst heq
      exact E.refl lhs
  | cons s rest ih =>
      simp only [replayCryptoExprSteps] at h
      cases hlook : lookupRule s.ruleId with
      | none => rw [hlook] at h; cases h
      | some rule =>
          rw [hlook] at h
          simp only [Bool.and_eq_true] at h
          have hruleMem : rule ∈ canonicalRuleTable := (lookupRule_mem hlook).1
          have happEq : applyRuleAt rule s.dir s.path lhs = some s.after := eq_of_beq h.1.2
          have hstep : E.equiv lhs s.after :=
            applyRuleAt_sound E rule (hE rule hruleMem) s.dir s.path lhs s.after happEq
          have htail : E.equiv s.after rhs := ih s.after h.2
          exact E.trans hstep htail

/-- Every step in an accepted `CryptoExprStep` trace cites a rule in `canonicalRuleTable`. -/
theorem replayCryptoExprSteps_all_registered (lhs rhs : CryptoExpr) (steps : List CryptoExprStep)
    (h : replayCryptoExprSteps lhs rhs steps = true) :
    ∀ s, s ∈ steps → ∃ r ∈ canonicalRuleTable, r.ruleId = s.ruleId := by
  induction steps generalizing lhs with
  | nil => intro s hs; cases hs
  | cons st rest ih =>
      simp only [replayCryptoExprSteps] at h
      cases hlook : lookupRule st.ruleId with
      | none => rw [hlook] at h; cases h
      | some rule =>
          rw [hlook] at h
          simp only [Bool.and_eq_true] at h
          intro s hs
          cases hs with
          | head =>
              have ⟨hm, hid⟩ := lookupRule_mem hlook
              exact ⟨rule, hm, hid⟩
          | tail _ htail =>
              exact ih st.after h.2 s htail

/-!
## 6. Non-Vacuity Witness Model (`BoolDist` — Proves `R2-LEAN-01` Non-Collapse)
-/

/-- Exact rational Bernoulli distribution `p = num / den ∈ [0, 1]` over `Bool` (`GF(2)`). -/
structure BoolDist where
  num  : Nat
  den  : Nat
  hle  : num ≤ den
  hpos : 0 < den

namespace BoolDist

def ofBool (b : Bool) : BoolDist :=
  if b then ⟨1, 1, Nat.le_refl 1, Nat.zero_lt_one⟩
  else ⟨0, 1, Nat.zero_le 1, Nat.zero_lt_one⟩

def equiv (a b : BoolDist) : Prop :=
  a.num * b.den = b.num * a.den

theorem equiv_refl (a : BoolDist) : equiv a a := rfl

theorem equiv_symm {a b : BoolDist} (h : equiv a b) : equiv b a := h.symm

theorem equiv_trans {a b c : BoolDist} (h1 : equiv a b) (h2 : equiv b c) : equiv a c := by
  unfold equiv at h1 h2 ⊢
  have hmul : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by ac_rfl
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = c.num * a.den * b.den := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right b.hpos hmul

def bNot (a : BoolDist) : BoolDist :=
  ⟨a.den - a.num, a.den, Nat.sub_le a.den a.num, a.hpos⟩

def bAnd (a b : BoolDist) : BoolDist :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_le_mul a.hle b.hle, Nat.mul_pos a.hpos b.hpos⟩

def bXor (a b : BoolDist) : BoolDist :=
  ⟨a.num * (b.den - b.num) + (a.den - a.num) * b.num,
   a.den * b.den,
   by
     have h1 : a.num * (b.den - b.num) + (a.den - a.num) * b.num ≤
               a.num * (b.den - b.num) + (a.den - a.num) * b.den :=
       Nat.add_le_add_left (Nat.mul_le_mul_left _ b.hle) _
     have h2 : a.num * (b.den - b.num) ≤ a.num * b.den :=
       Nat.mul_le_mul_left _ (Nat.sub_le _ _)
     have h3 : a.num * b.den + (a.den - a.num) * b.den = a.den * b.den := by
       rw [← Nat.add_mul, Nat.add_sub_of_le a.hle]
     omega,
   Nat.mul_pos a.hpos b.hpos⟩

def bOr (a b : BoolDist) : BoolDist :=
  ⟨a.num * b.den + (a.den - a.num) * b.num,
   a.den * b.den,
   by
     have h1 : (a.den - a.num) * b.num ≤ (a.den - a.num) * b.den :=
       Nat.mul_le_mul_left _ b.hle
     have h2 : a.num * b.den + (a.den - a.num) * b.den = a.den * b.den := by
       rw [← Nat.add_mul, Nat.add_sub_of_le a.hle]
     omega,
   Nat.mul_pos a.hpos b.hpos⟩

def avg (a b : BoolDist) : BoolDist :=
  ⟨a.num * b.den + b.num * a.den,
   2 * (a.den * b.den),
   by
     have h1 : a.num * b.den ≤ a.den * b.den := Nat.mul_le_mul_right _ a.hle
     have h2 : b.num * a.den ≤ b.den * a.den := Nat.mul_le_mul_right _ b.hle
     have h3 : b.den * a.den = a.den * b.den := Nat.mul_comm _ _
     omega,
   Nat.mul_pos (by decide : 0 < 2) (Nat.mul_pos a.hpos b.hpos)⟩

def mix (r b0 b1 : BoolDist) : BoolDist :=
  ⟨(r.den - r.num) * b0.num * b1.den + r.num * b1.num * b0.den,
   r.den * (b0.den * b1.den),
   by
     have h1 : (r.den - r.num) * b0.num * b1.den ≤ (r.den - r.num) * (b0.den * b1.den) := by
       rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ b0.hle)
     have h2 : r.num * b1.num * b0.den ≤ r.num * (b0.den * b1.den) := by
       have : r.num * b1.num * b0.den = r.num * (b0.den * b1.num) := by ac_rfl
       rw [this]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b1.hle)
     have h3 : (r.den - r.num) * (b0.den * b1.den) + r.num * (b0.den * b1.den) =
               r.den * (b0.den * b1.den) := by
       rw [← Nat.add_mul, Nat.sub_add_cancel r.hle]
     omega,
   Nat.mul_pos r.hpos (Nat.mul_pos b0.hpos b1.hpos)⟩

theorem bNot_congr {a1 a2 : BoolDist} (h : equiv a1 a2) : equiv (bNot a1) (bNot a2) := by
  unfold equiv at h
  unfold equiv bNot
  dsimp only
  have h1 : (a1.den - a1.num) * a2.den + a1.num * a2.den = a1.den * a2.den := by
    rw [← Nat.add_mul, Nat.sub_add_cancel a1.hle]
  have h2 : (a2.den - a2.num) * a1.den + a2.num * a1.den = a2.den * a1.den := by
    rw [← Nat.add_mul, Nat.sub_add_cancel a2.hle]
  have hc : a1.den * a2.den = a2.den * a1.den := Nat.mul_comm _ _
  omega

theorem bAnd_congr {a1 a2 b1 b2 : BoolDist} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (bAnd a1 b1) (bAnd a2 b2) := by
  unfold equiv at ha hb
  unfold equiv bAnd
  dsimp only
  calc a1.num * b1.num * (a2.den * b2.den)
      = (a1.num * a2.den) * (b1.num * b2.den) := by ac_rfl
    _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ha, hb]
    _ = a2.num * b2.num * (a1.den * b1.den) := by ac_rfl

theorem bXor_congr {a1 a2 b1 b2 : BoolDist} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (bXor a1 b1) (bXor a2 b2) := by
  have hna : (a1.den - a1.num) * a2.den = (a2.den - a2.num) * a1.den := bNot_congr ha
  have hnb : (b1.den - b1.num) * b2.den = (b2.den - b2.num) * b1.den := bNot_congr hb
  unfold equiv at ha hb
  unfold equiv bXor
  dsimp only
  simp only [Nat.add_mul]
  have t1 : a1.num * (b1.den - b1.num) * (a2.den * b2.den) =
            a2.num * (b2.den - b2.num) * (a1.den * b1.den) := by
    calc a1.num * (b1.den - b1.num) * (a2.den * b2.den)
        = (a1.num * a2.den) * ((b1.den - b1.num) * b2.den) := by ac_rfl
      _ = (a2.num * a1.den) * ((b2.den - b2.num) * b1.den) := by rw [ha, hnb]
      _ = a2.num * (b2.den - b2.num) * (a1.den * b1.den) := by ac_rfl
  have t2 : (a1.den - a1.num) * b1.num * (a2.den * b2.den) =
            (a2.den - a2.num) * b2.num * (a1.den * b1.den) := by
    calc (a1.den - a1.num) * b1.num * (a2.den * b2.den)
        = ((a1.den - a1.num) * a2.den) * (b1.num * b2.den) := by ac_rfl
      _ = ((a2.den - a2.num) * a1.den) * (b2.num * b1.den) := by rw [hna, hb]
      _ = (a2.den - a2.num) * b2.num * (a1.den * b1.den) := by ac_rfl
  rw [t1, t2]

theorem bOr_congr {a1 a2 b1 b2 : BoolDist} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (bOr a1 b1) (bOr a2 b2) := by
  have hna : (a1.den - a1.num) * a2.den = (a2.den - a2.num) * a1.den := bNot_congr ha
  unfold equiv at ha hb
  unfold equiv bOr
  dsimp only
  simp only [Nat.add_mul]
  have t1 : a1.num * b1.den * (a2.den * b2.den) = a2.num * b2.den * (a1.den * b1.den) := by
    calc a1.num * b1.den * (a2.den * b2.den)
        = (a1.num * a2.den) * (b1.den * b2.den) := by ac_rfl
      _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
      _ = a2.num * b2.den * (a1.den * b1.den) := by ac_rfl
  have t2 : (a1.den - a1.num) * b1.num * (a2.den * b2.den) =
            (a2.den - a2.num) * b2.num * (a1.den * b1.den) := by
    calc (a1.den - a1.num) * b1.num * (a2.den * b2.den)
        = ((a1.den - a1.num) * a2.den) * (b1.num * b2.den) := by ac_rfl
      _ = ((a2.den - a2.num) * a1.den) * (b2.num * b1.den) := by rw [hna, hb]
      _ = (a2.den - a2.num) * b2.num * (a1.den * b1.den) := by ac_rfl
  rw [t1, t2]

theorem avg_congr {a1 a2 b1 b2 : BoolDist} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (avg a1 b1) (avg a2 b2) := by
  unfold equiv at ha hb
  unfold equiv avg
  dsimp only
  simp only [Nat.add_mul]
  have t1 : a1.num * b1.den * (2 * (a2.den * b2.den)) =
            a2.num * b2.den * (2 * (a1.den * b1.den)) := by
    calc a1.num * b1.den * (2 * (a2.den * b2.den))
        = (a1.num * a2.den) * (2 * (b1.den * b2.den)) := by ac_rfl
      _ = (a2.num * a1.den) * (2 * (b1.den * b2.den)) := by rw [ha]
      _ = a2.num * b2.den * (2 * (a1.den * b1.den)) := by ac_rfl
  have t2 : b1.num * a1.den * (2 * (a2.den * b2.den)) =
            b2.num * a2.den * (2 * (a1.den * b1.den)) := by
    calc b1.num * a1.den * (2 * (a2.den * b2.den))
        = (b1.num * b2.den) * (2 * (a1.den * a2.den)) := by ac_rfl
      _ = (b2.num * b1.den) * (2 * (a1.den * a2.den)) := by rw [hb]
      _ = b2.num * a2.den * (2 * (a1.den * b1.den)) := by ac_rfl
  rw [t1, t2]

theorem mix_congr {r1 r2 a1 a2 b1 b2 : BoolDist}
    (hr : equiv r1 r2) (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (mix r1 a1 b1) (mix r2 a2 b2) := by
  have hnr : (r1.den - r1.num) * r2.den = (r2.den - r2.num) * r1.den := bNot_congr hr
  unfold equiv at hr ha hb
  unfold equiv mix
  dsimp only
  simp only [Nat.add_mul]
  have t1 : (r1.den - r1.num) * a1.num * b1.den * (r2.den * (a2.den * b2.den)) =
            (r2.den - r2.num) * a2.num * b2.den * (r1.den * (a1.den * b1.den)) := by
    calc (r1.den - r1.num) * a1.num * b1.den * (r2.den * (a2.den * b2.den))
        = ((r1.den - r1.num) * r2.den) * (a1.num * a2.den) * (b1.den * b2.den) := by ac_rfl
      _ = ((r2.den - r2.num) * r1.den) * (a2.num * a1.den) * (b1.den * b2.den) := by rw [hnr, ha]
      _ = (r2.den - r2.num) * a2.num * b2.den * (r1.den * (a1.den * b1.den)) := by ac_rfl
  have t2 : r1.num * b1.num * a1.den * (r2.den * (a2.den * b2.den)) =
            r2.num * b2.num * a2.den * (r1.den * (a1.den * b1.den)) := by
    calc r1.num * b1.num * a1.den * (r2.den * (a2.den * b2.den))
        = (r1.num * r2.den) * (b1.num * b2.den) * (a1.den * a2.den) := by ac_rfl
      _ = (r2.num * r1.den) * (b2.num * b1.den) * (a1.den * a2.den) := by rw [hr, hb]
      _ = r2.num * b2.num * a2.den * (r1.den * (a1.den * b1.den)) := by ac_rfl
  rw [t1, t2]

-- Algebraic laws on `BoolDist`
theorem bXor_comm (a b : BoolDist) : equiv (bXor a b) (bXor b a) := by
  unfold equiv bXor; dsimp only; ac_rfl

theorem bXor_assoc (a b c : BoolDist) : equiv (bXor (bXor a b) c) (bXor a (bXor b c)) := by
  unfold equiv bXor; dsimp only
  have h1 : a.den * b.den - (a.num * (b.den - b.num) + (a.den - a.num) * b.num) =
            a.num * b.num + (a.den - a.num) * (b.den - b.num) := by
    have ha := a.hle; have hb := b.hle
    have hsplit : a.den * b.den =
        (a.num + (a.den - a.num)) * (b.num + (b.den - b.num)) := by
      rw [Nat.add_sub_of_le ha, Nat.add_sub_of_le hb]
    simp only [Nat.add_mul, Nat.mul_add] at hsplit
    omega
  have h2 : b.den * c.den - (b.num * (c.den - c.num) + (b.den - b.num) * c.num) =
            b.num * c.num + (b.den - b.num) * (c.den - c.num) := by
    have hb := b.hle; have hc := c.hle
    have hsplit : b.den * c.den =
        (b.num + (b.den - b.num)) * (c.num + (c.den - c.num)) := by
      rw [Nat.add_sub_of_le hb, Nat.add_sub_of_le hc]
    simp only [Nat.add_mul, Nat.mul_add] at hsplit
    omega
  rw [h1, h2]
  have hden : a.den * b.den * c.den = a.den * (b.den * c.den) := Nat.mul_assoc _ _ _
  rw [hden]
  apply congrArg (· * (a.den * (b.den * c.den)))
  simp only [Nat.add_mul, Nat.mul_add]
  have s1 : a.num * (b.den - b.num) * (c.den - c.num) = a.num * ((b.den - b.num) * (c.den - c.num)) := by ac_rfl
  have s2 : (a.den - a.num) * b.num * (c.den - c.num) = (a.den - a.num) * (b.num * (c.den - c.num)) := by ac_rfl
  have s3 : a.num * b.num * c.num = a.num * (b.num * c.num) := by ac_rfl
  have s4 : (a.den - a.num) * (b.den - b.num) * c.num = (a.den - a.num) * ((b.den - b.num) * c.num) := by ac_rfl
  omega

theorem bXor_zero_right (a : BoolDist) : equiv (bXor a (ofBool false)) a := by
  unfold equiv bXor ofBool; simp

theorem bXor_zero_left (a : BoolDist) : equiv (bXor (ofBool false) a) a := by
  unfold equiv bXor ofBool; simp

theorem bAnd_comm (a b : BoolDist) : equiv (bAnd a b) (bAnd b a) := by
  unfold equiv bAnd; dsimp only; ac_rfl

theorem bAnd_assoc (a b c : BoolDist) : equiv (bAnd (bAnd a b) c) (bAnd a (bAnd b c)) := by
  unfold equiv bAnd; dsimp only; ac_rfl

theorem bAnd_one_right (a : BoolDist) : equiv (bAnd a (ofBool true)) a := by
  unfold equiv bAnd ofBool; simp

theorem bAnd_one_left (a : BoolDist) : equiv (bAnd (ofBool true) a) a := by
  unfold equiv bAnd ofBool; simp

theorem bAnd_zero_right (a : BoolDist) : equiv (bAnd a (ofBool false)) (ofBool false) := by
  unfold equiv bAnd ofBool; simp

theorem bAnd_zero_left (a : BoolDist) : equiv (bAnd (ofBool false) a) (ofBool false) := by
  unfold equiv bAnd ofBool; simp

theorem bOr_comm (a b : BoolDist) : equiv (bOr a b) (bOr b a) := by
  unfold equiv bOr; dsimp only
  have h1 : a.num * b.den + (a.den - a.num) * b.num = b.num * a.den + (b.den - b.num) * a.num := by
    have ha := a.hle; have hb := b.hle
    have hA : a.num * b.den = a.num * b.num + a.num * (b.den - b.num) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hb]
    have hB : b.num * a.den = b.num * a.num + b.num * (a.den - a.num) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le ha]
    have c1 : a.num * b.num = b.num * a.num := Nat.mul_comm _ _
    have c2 : (a.den - a.num) * b.num = b.num * (a.den - a.num) := Nat.mul_comm _ _
    have c3 : (b.den - b.num) * a.num = a.num * (b.den - b.num) := Nat.mul_comm _ _
    omega
  rw [h1, Nat.mul_comm a.den b.den]

theorem bOr_assoc (a b c : BoolDist) : equiv (bOr (bOr a b) c) (bOr a (bOr b c)) := by
  unfold equiv bOr; dsimp only
  have h1 : a.den * b.den - (a.num * b.den + (a.den - a.num) * b.num) =
            (a.den - a.num) * (b.den - b.num) := by
    have ha := a.hle; have hb := b.hle
    have hs : a.den * b.den = a.num * b.den + (a.den - a.num) * b.den := by
      rw [← Nat.add_mul, Nat.add_sub_of_le ha]
    have hs2 : (a.den - a.num) * b.den = (a.den - a.num) * b.num + (a.den - a.num) * (b.den - b.num) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hb]
    omega
  rw [h1, Nat.mul_assoc a.den b.den c.den]
  apply congrArg (· * (a.den * (b.den * c.den)))
  simp only [Nat.add_mul, Nat.mul_add]
  have s1 : a.num * b.den * c.den = a.num * (b.den * c.den) := Nat.mul_assoc _ _ _
  have s2 : (a.den - a.num) * b.num * c.den = (a.den - a.num) * (b.num * c.den) := Nat.mul_assoc _ _ _
  have s3 : (a.den - a.num) * (b.den - b.num) * c.num = (a.den - a.num) * ((b.den - b.num) * c.num) := Nat.mul_assoc _ _ _
  omega

theorem bOr_zero_right (a : BoolDist) : equiv (bOr a (ofBool false)) a := by
  unfold equiv bOr ofBool; simp

theorem bNot_inv (a : BoolDist) : equiv (bNot (bNot a)) a := by
  unfold equiv bNot; dsimp only
  rw [Nat.sub_sub_self a.hle]

theorem bNot_and (a b : BoolDist) : equiv (bNot (bAnd a b)) (bOr (bNot a) (bNot b)) := by
  unfold equiv bNot bAnd bOr; dsimp only
  have hsub : a.den - (a.den - a.num) = a.num := Nat.sub_sub_self a.hle
  rw [hsub]
  have heq : a.den * b.den - a.num * b.num = (a.den - a.num) * b.den + a.num * (b.den - b.num) := by
    have h1 : a.den * b.den = (a.den - a.num) * b.den + a.num * b.den := by
      rw [← Nat.add_mul, Nat.sub_add_cancel a.hle]
    have h2 : a.num * b.den = a.num * (b.den - b.num) + a.num * b.num := by
      rw [← Nat.mul_add, Nat.sub_add_cancel b.hle]
    omega
  rw [heq]

theorem bNot_or (a b : BoolDist) : equiv (bNot (bOr a b)) (bAnd (bNot a) (bNot b)) := by
  unfold equiv bNot bOr bAnd; dsimp only
  have heq : a.den * b.den - (a.num * b.den + (a.den - a.num) * b.num) =
             (a.den - a.num) * (b.den - b.num) := by
    have h1 : a.den * b.den = a.num * b.den + (a.den - a.num) * b.den := by
      rw [← Nat.add_mul, Nat.add_sub_of_le a.hle]
    have h2 : (a.den - a.num) * b.den = (a.den - a.num) * b.num + (a.den - a.num) * (b.den - b.num) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le b.hle]
    omega
  rw [heq]

theorem bXor_not_left (a b : BoolDist) : equiv (bXor (bNot a) b) (bNot (bXor a b)) := by
  unfold equiv bXor bNot; dsimp only
  rw [Nat.sub_sub_self a.hle]
  have heq : a.den * b.den - (a.num * (b.den - b.num) + (a.den - a.num) * b.num) =
             (a.den - a.num) * (b.den - b.num) + a.num * b.num := by
    have hsplit : a.den * b.den =
        (a.num + (a.den - a.num)) * (b.num + (b.den - b.num)) := by
      rw [Nat.add_sub_of_le a.hle, Nat.add_sub_of_le b.hle]
    simp only [Nat.add_mul, Nat.mul_add] at hsplit
    omega
  rw [heq]

theorem bXor_not_right (a b : BoolDist) : equiv (bXor a (bNot b)) (bNot (bXor a b)) :=
  equiv_trans (bXor_comm a (bNot b))
    (equiv_trans (bXor_not_left b a) (bNot_congr (bXor_comm b a)))

theorem bXor_one_right (a : BoolDist) : equiv (bXor a (ofBool true)) (bNot a) := by
  unfold equiv bXor bNot ofBool; simp

theorem avg_self (a : BoolDist) : equiv (avg a a) a := by
  unfold equiv avg; dsimp only
  have h : (a.num * a.den + a.num * a.den) * a.den = a.num * (2 * (a.den * a.den)) := by
    rw [Nat.add_mul, ← Nat.two_mul]; ac_rfl
  exact h

theorem avg_otp_right (m : BoolDist) :
    equiv (avg (bXor (ofBool false) m) (bXor (ofBool true) m))
          (avg (ofBool false) (ofBool true)) := by
  unfold equiv avg bXor ofBool
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.one_mul,
    Nat.sub_zero, Nat.sub_self, Nat.zero_add, Nat.add_zero]
  have h1 : m.num * m.den + (m.den - m.num) * m.den = m.den * m.den := by
    rw [← Nat.add_mul, Nat.add_sub_of_le m.hle]
  rw [h1]
  ac_rfl

theorem avg_otp_left (m : BoolDist) :
    equiv (avg (bXor m (ofBool false)) (bXor m (ofBool true)))
          (avg (ofBool false) (ofBool true)) :=
  equiv_trans (avg_congr (bXor_comm m (ofBool false)) (bXor_comm m (ofBool true)))
    (avg_otp_right m)

theorem avg_gexp_blind (g x : BoolDist) :
    equiv (avg (bAnd g (bXor (ofBool false) x)) (bAnd g (bXor (ofBool true) x)))
          (avg (bAnd g (ofBool false)) (bAnd g (ofBool true))) := by
  unfold equiv avg bAnd bXor ofBool
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.one_mul,
    Nat.sub_zero, Nat.sub_self, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.mul_one]
  have h1 : g.num * x.num * (g.den * x.den) + g.num * (x.den - x.num) * (g.den * x.den) =
            g.num * x.den * (g.den * x.den) := by
    rw [← Nat.add_mul, ← Nat.mul_add, Nat.add_sub_of_le x.hle]
  rw [h1]
  ac_rfl

theorem avg_comm (a b c d : BoolDist) :
    equiv (avg (avg a b) (avg c d)) (avg (avg a c) (avg b d)) := by
  unfold equiv avg; dsimp only
  simp only [Nat.add_mul, Nat.mul_add]
  have t1 : a.num * b.den * (2 * (c.den * d.den)) * (2 * (2 * (a.den * c.den) * (2 * (b.den * d.den)))) =
            a.num * c.den * (2 * (b.den * d.den)) * (2 * (2 * (a.den * b.den) * (2 * (c.den * d.den)))) := by ac_rfl
  have t2 : b.num * a.den * (2 * (c.den * d.den)) * (2 * (2 * (a.den * c.den) * (2 * (b.den * d.den)))) =
            b.num * d.den * (2 * (a.den * c.den)) * (2 * (2 * (a.den * b.den) * (2 * (c.den * d.den)))) := by ac_rfl
  have t3 : c.num * d.den * (2 * (a.den * b.den)) * (2 * (2 * (a.den * c.den) * (2 * (b.den * d.den)))) =
            c.num * a.den * (2 * (b.den * d.den)) * (2 * (2 * (a.den * b.den) * (2 * (c.den * d.den)))) := by ac_rfl
  have t4 : d.num * c.den * (2 * (a.den * b.den)) * (2 * (2 * (a.den * c.den) * (2 * (b.den * d.den)))) =
            d.num * b.den * (2 * (a.den * c.den)) * (2 * (2 * (a.den * b.den) * (2 * (c.den * d.den)))) := by ac_rfl
  omega

theorem mix_const (r b : BoolDist) : equiv (mix r b b) b := by
  unfold equiv mix; dsimp only
  have h : (r.den - r.num) * b.num * b.den + r.num * b.num * b.den =
           r.den * (b.num * b.den) := by
    have t1 : (r.den - r.num) * b.num * b.den = (r.den - r.num) * (b.num * b.den) := Nat.mul_assoc _ _ _
    have t2 : r.num * b.num * b.den = r.num * (b.num * b.den) := Nat.mul_assoc _ _ _
    rw [t1, t2, ← Nat.add_mul, Nat.sub_add_cancel r.hle]
  rw [h]
  ac_rfl

end BoolDist

private def evalConstVec : CryptoConst → List Nat → Bool
  | .zero    => fun _ => false
  | .one     => fun _ => true
  | .id      => fun _ => false
  | .bot     => fun _ => false
  | .allOnes => fun _ => true
  | .nat n   => fun _ => n % 2 == 1
  | .sym s   => fun p => p == (2 :: s.data.map Char.toNat)

private abbrev VecDist := List Nat → BoolDist

private def VecDist.equiv (a b : VecDist) : Prop :=
  ∀ p : List Nat, BoolDist.equiv (a p) (b p)

private theorem VecDist.equiv_refl (a : VecDist) : VecDist.equiv a a :=
  fun p => BoolDist.equiv_refl (a p)

private theorem VecDist.equiv_symm {a b : VecDist} (h : VecDist.equiv a b) : VecDist.equiv b a :=
  fun p => BoolDist.equiv_symm (h p)

private theorem VecDist.equiv_trans {a b c : VecDist}
    (h1 : VecDist.equiv a b) (h2 : VecDist.equiv b c) : VecDist.equiv a c :=
  fun p => BoolDist.equiv_trans (h1 p) (h2 p)

private def evalUnOpBoolDist : CryptoUnOp → BoolDist → BoolDist
  | .bvNot, d  => BoolDist.bNot d
  | .mdChop, _ => BoolDist.ofBool false
  | _, d       => d

private def evalBinOpBoolDist : CryptoBinOp → BoolDist → BoolDist → BoolDist
  | .xor, a, b         => BoolDist.bXor a b
  | .modAdd, a, b      => BoolDist.bXor a b
  | .modSub, a, b      => BoolDist.bXor a b
  | .bvAdd, a, b       => BoolDist.bXor a b
  | .bvSub, a, b       => BoolDist.bXor a b
  | .gmul, a, b        => BoolDist.bXor a b
  | .ctMul, a, b       => BoolDist.bXor a b
  | .pedersenCom, a, b => BoolDist.bXor a b
  | .pkgSeq, a, b      => BoolDist.bXor a b
  | .pkgPar, a, b      => BoolDist.bXor a b
  | .bvAnd, a, b       => BoolDist.bAnd a b
  | .modMul, a, b      => BoolDist.bAnd a b
  | .gexp, a, b        => BoolDist.bAnd a b
  | .pairing, a, b     => BoolDist.bAnd a b
  | .glInnerProd, a, b => BoolDist.bAnd a b
  | .bvOr, a, b        => BoolDist.bOr a b
  | .bvShl, a, _       => a
  | .bvShr, a, _       => a
  | .rotl, a, _        => a
  | .rotr, a, _        => a
  | .frameSep, a, _    => a
  | .dec, _, b         => b
  | .tdpEval, _, b     => b
  | .tdpInv, _, b      => b
  | .indiffSim, _, b   => b
  | _, _, _            => BoolDist.ofBool false

private def evalAppBoolDist (fn : String) (args : List BoolDist) : BoolDist :=
  match args with
  | [p] =>
      if fn == "hybrid_step" || fn == "tape_advance" || fn == "perm" then p
      else BoolDist.ofBool false
  | [a, b] =>
      if fn == "kem_reject" then a
      else if fn == "bc_enc" || fn == "pinv" then b
      else BoolDist.ofBool false
  | [a, b, c] =>
      if fn == "paillier_rerand" || fn == "elgamal_rerand" || fn == "gm_rerand" then b
      else if fn == "tape_push" then c
      else if fn == "em_cipher" then BoolDist.bXor (BoolDist.bXor c a) b
      else BoolDist.ofBool false
  | _ => BoolDist.ofBool false

private theorem evalUnOpBoolDist_congr (op : CryptoUnOp) {a b : BoolDist}
    (h : BoolDist.equiv a b) : BoolDist.equiv (evalUnOpBoolDist op a) (evalUnOpBoolDist op b) := by
  cases op <;> simp only [evalUnOpBoolDist]
  · exact h
  · exact h
  · exact BoolDist.bNot_congr h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact BoolDist.equiv_refl _
  · exact h
  · exact h
  · exact h

private theorem evalBinOpBoolDist_congr (op : CryptoBinOp) {a1 a2 b1 b2 : BoolDist}
    (ha : BoolDist.equiv a1 a2) (hb : BoolDist.equiv b1 b2) :
    BoolDist.equiv (evalBinOpBoolDist op a1 b1) (evalBinOpBoolDist op a2 b2) := by
  cases op <;> simp only [evalBinOpBoolDist]
  all_goals first
    | exact BoolDist.bXor_congr ha hb
    | exact BoolDist.bAnd_congr ha hb
    | exact BoolDist.bOr_congr ha hb
    | exact ha
    | exact hb
    | exact BoolDist.equiv_refl _

private inductive DistListRel : List BoolDist → List BoolDist → Prop where
  | nil  : DistListRel [] []
  | cons : ∀ {x y xs ys}, BoolDist.equiv x y → DistListRel xs ys → DistListRel (x :: xs) (y :: ys)

private theorem evalAppBoolDist_congr (fn : String) {xs ys : List BoolDist}
    (h : DistListRel xs ys) : BoolDist.equiv (evalAppBoolDist fn xs) (evalAppBoolDist fn ys) := by
  cases h with
  | nil => exact BoolDist.equiv_refl _
  | cons h1 hr1 =>
    cases hr1 with
    | nil =>
      simp only [evalAppBoolDist]
      split <;> first | exact h1 | exact BoolDist.equiv_refl _
    | cons h2 hr2 =>
      cases hr2 with
      | nil =>
        simp only [evalAppBoolDist]
        split
        · exact h1
        · split <;> first | exact h2 | exact BoolDist.equiv_refl _
      | cons h3 hr3 =>
        cases hr3 with
        | nil =>
          simp only [evalAppBoolDist]
          split
          · exact h2
          · split
            · exact h3
            · split
              · exact BoolDist.bXor_congr (BoolDist.bXor_congr h3 h1) h2
              · exact BoolDist.equiv_refl _
        | cons _ _ =>
          exact BoolDist.equiv_refl _

private noncomputable def evalAppVec (fn : String) (args : List VecDist) : VecDist :=
  match args with
  | [p] => fun q => evalAppBoolDist fn [p q]
  | [a, b] => fun q => evalAppBoolDist fn [a q, b q]
  | [a, b, c] => fun q => evalAppBoolDist fn [a q, b q, c q]
  | [_, _, ad, m] =>
      if fn == "aead_enc" then
        fun q => match q with
          | 0 :: r => ad r
          | 1 :: r => m r
          | _      => BoolDist.ofBool false
      else if fn == "aead_dec" then
        @ite _ (∀ r : List Nat, BoolDist.equiv (ad r) (m (0 :: r)))
          (Classical.propDecidable _)
          (fun r => m (1 :: r))
          (fun _ => BoolDist.ofBool false)
      else
        fun _ => BoolDist.ofBool false
  | _ => fun _ => BoolDist.ofBool false

private inductive VecListRel : List VecDist → List VecDist → Prop where
  | nil  : VecListRel [] []
  | cons : ∀ {x y xs ys}, VecDist.equiv x y → VecListRel xs ys → VecListRel (x :: xs) (y :: ys)

private theorem evalAppVec_congr (fn : String) {xs ys : List VecDist}
    (h : VecListRel xs ys) : VecDist.equiv (evalAppVec fn xs) (evalAppVec fn ys) := by
  cases h with
  | nil => exact VecDist.equiv_refl _
  | cons h1 hr1 =>
    cases hr1 with
    | nil =>
      intro q
      exact evalAppBoolDist_congr fn (DistListRel.cons (h1 q) DistListRel.nil)
    | cons h2 hr2 =>
      match hr2 with
      | .nil =>
        intro q
        exact evalAppBoolDist_congr fn (DistListRel.cons (h1 q) (DistListRel.cons (h2 q) DistListRel.nil))
      | @VecListRel.cons x3 y3 _ _ h3 hr3 =>
        match hr3 with
        | .nil =>
          intro q
          exact evalAppBoolDist_congr fn
            (DistListRel.cons (h1 q) (DistListRel.cons (h2 q) (DistListRel.cons (h3 q) DistListRel.nil)))
        | @VecListRel.cons x4 y4 _ _ h4 hr4 =>
          match hr4 with
          | .nil =>
            simp only [evalAppVec]
            by_cases hEnc : fn == "aead_enc"
            · simp only [hEnc, ↓reduceIte]
              intro q
              cases q with
              | nil => exact BoolDist.equiv_refl _
              | cons k r =>
                cases k with
                | zero => exact h3 r
                | succ k' =>
                  cases k' with
                  | zero => exact h4 r
                  | succ _ => exact BoolDist.equiv_refl _
            · simp only [hEnc, ↓reduceIte]
              by_cases hDec : fn == "aead_dec"
              · simp only [hDec, ↓reduceIte]
                have hiff : (∀ r, BoolDist.equiv (x3 r) (x4 (0 :: r))) ↔
                            (∀ r, BoolDist.equiv (y3 r) (y4 (0 :: r))) := by
                  constructor
                  · intro hA r
                    exact BoolDist.equiv_trans (BoolDist.equiv_symm (h3 r))
                      (BoolDist.equiv_trans (hA r) (h4 (0 :: r)))
                  · intro hB r
                    exact BoolDist.equiv_trans (h3 r)
                      (BoolDist.equiv_trans (hB r) (BoolDist.equiv_symm (h4 (0 :: r))))
                by_cases hCond : ∀ r, BoolDist.equiv (x3 r) (x4 (0 :: r))
                · have hCond' := hiff.mp hCond
                  rw [if_pos hCond, if_pos hCond']
                  intro r; exact h4 (1 :: r)
                · have hCond' : ¬ (∀ r, BoolDist.equiv (y3 r) (y4 (0 :: r))) :=
                    fun hc => hCond (hiff.mpr hc)
                  rw [if_neg hCond, if_neg hCond']
                  exact VecDist.equiv_refl _
              · simp only [hDec, ↓reduceIte]
                exact VecDist.equiv_refl _
          | .cons _ _ =>
            exact VecDist.equiv_refl _

-- Evaluate a `CryptoExpr` in the non-trivial coordinate-indexed Bernoulli `VecDist` model.
mutual
  private noncomputable def evalBoolDist (ρ : String → List Nat → Bool) : CryptoExpr → VecDist
    | .var x         => fun p => BoolDist.ofBool (ρ x p)
    | .const c       => fun p => BoolDist.ofBool (evalConstVec c p)
    | .unOp op e     => fun p => evalUnOpBoolDist op (evalBoolDist ρ e p)
    | .binOp op l r  => fun p => evalBinOpBoolDist op (evalBoolDist ρ l p) (evalBoolDist ρ r p)
    | .letBind x r b => fun p =>
        BoolDist.mix (evalBoolDist ρ r p)
          (evalBoolDist (updateEnv ρ x (fun _ => false)) b p)
          (evalBoolDist (updateEnv ρ x (fun _ => true)) b p)
    | .sample x _ b  => fun p =>
        BoolDist.avg (evalBoolDist (updateEnv ρ x (fun _ => false)) b p)
                     (evalBoolDist (updateEnv ρ x (fun _ => true)) b p)
    | .app fn args   => evalAppVec fn (evalBoolDistList ρ args)

  private noncomputable def evalBoolDistList (ρ : String → List Nat → Bool) : List CryptoExpr → List VecDist
    | []      => []
    | e :: es => evalBoolDist ρ e :: evalBoolDistList ρ es
end

mutual
  private theorem evalBoolDist_env_irrel :
      ∀ (e : CryptoExpr) (ρ1 ρ2 : String → List Nat → Bool),
        (∀ y, hasFreeVar y e = true → ρ1 y = ρ2 y) →
        evalBoolDist ρ1 e = evalBoolDist ρ2 e
    | .var x, ρ1, ρ2, h => by simp [evalBoolDist, h x (by simp [hasFreeVar])]
    | .const _, _, _, _ => rfl
    | .unOp op e, ρ1, ρ2, h => by
        funext p
        exact congrArg (evalUnOpBoolDist op) (congrFun (evalBoolDist_env_irrel e ρ1 ρ2 h) p)
    | .binOp op l r, ρ1, ρ2, h => by
        funext p
        simp only [evalBoolDist]
        rw [evalBoolDist_env_irrel l ρ1 ρ2 (fun y hy => h y (by simp [hasFreeVar, hy])),
            evalBoolDist_env_irrel r ρ1 ρ2 (fun y hy => h y (by simp [hasFreeVar, hy]))]
    | .letBind x r b, ρ1, ρ2, h => by
        funext p
        simp only [evalBoolDist]
        rw [evalBoolDist_env_irrel r ρ1 ρ2 (fun y hy => h y (by simp [hasFreeVar, hy]))]
        have hf : ∀ v, evalBoolDist (updateEnv ρ1 x v) b = evalBoolDist (updateEnv ρ2 x v) b := by
          intro v
          apply evalBoolDist_env_irrel b
          intro y hy
          simp only [updateEnv]
          by_cases hyx : y = x
          · subst hyx; simp
          · have h1 : (y == x) = false := beq_false_of_ne hyx
            have h2 : (x == y) = false := beq_false_of_ne (Ne.symm hyx)
            simp only [h1, ↓reduceIte]
            exact h y (by simp [hasFreeVar, h2, hy])
        rw [hf (fun _ => false), hf (fun _ => true)]
    | .sample x d b, ρ1, ρ2, h => by
        funext p
        simp only [evalBoolDist]
        have hf : ∀ v, evalBoolDist (updateEnv ρ1 x v) b = evalBoolDist (updateEnv ρ2 x v) b := by
          intro v
          apply evalBoolDist_env_irrel b
          intro y hy
          simp only [updateEnv]
          by_cases hyx : y = x
          · subst hyx; simp
          · have h1 : (y == x) = false := beq_false_of_ne hyx
            have h2 : (x == y) = false := beq_false_of_ne (Ne.symm hyx)
            simp only [h1, ↓reduceIte]
            exact h y (by simp [hasFreeVar, h2, hy])
        rw [hf (fun _ => false), hf (fun _ => true)]
    | .app fn args, ρ1, ρ2, h =>
        congrArg (evalAppVec fn) (evalBoolDistList_env_irrel args ρ1 ρ2 h)

  private theorem evalBoolDistList_env_irrel :
      ∀ (es : List CryptoExpr) (ρ1 ρ2 : String → List Nat → Bool),
        (∀ y, hasFreeVarList y es = true → ρ1 y = ρ2 y) →
        evalBoolDistList ρ1 es = evalBoolDistList ρ2 es
    | [], _, _, _ => rfl
    | e :: es, ρ1, ρ2, h => by
        simp only [evalBoolDistList]
        rw [evalBoolDist_env_irrel e ρ1 ρ2 (fun y hy => h y (by simp [hasFreeVarList, hy])),
            evalBoolDistList_env_irrel es ρ1 ρ2 (fun y hy => h y (by simp [hasFreeVarList, hy]))]
end

private theorem evalBoolDist_update_unused (ρ : String → List Nat → Bool) (x : String) (v : List Nat → Bool)
    (e : CryptoExpr) (hnf : hasFreeVar x e = false) :
    evalBoolDist (updateEnv ρ x v) e = evalBoolDist ρ e := by
  apply evalBoolDist_env_irrel
  intro y hy
  simp only [updateEnv]
  by_cases hyx : y = x
  · subst hyx; rw [hnf] at hy; cases hy
  · simp [beq_false_of_ne hyx]

-- Pure (sample-free) expressions always evaluate to a point mass `ofBool b`!
private def isPointMass (d : BoolDist) : Prop :=
  ∃ b : Bool, BoolDist.equiv d (BoolDist.ofBool b)

private theorem isPointMass_ofBool (b : Bool) : isPointMass (BoolDist.ofBool b) :=
  ⟨b, BoolDist.equiv_refl _⟩

private theorem isPointMass_unOp (op : CryptoUnOp) {d : BoolDist} (h : isPointMass d) :
    isPointMass (evalUnOpBoolDist op d) := by
  rcases h with ⟨b, hb⟩
  cases op <;> simp only [evalUnOpBoolDist]
  · exact ⟨b, hb⟩
  · exact ⟨b, hb⟩
  · exact ⟨!b, BoolDist.equiv_trans (BoolDist.bNot_congr hb) (by cases b <;> rfl)⟩
  · exact ⟨b, hb⟩
  · exact ⟨b, hb⟩
  · exact ⟨b, hb⟩
  · exact ⟨b, hb⟩
  · exact ⟨b, hb⟩
  · exact isPointMass_ofBool false
  · exact ⟨b, hb⟩
  · exact ⟨b, hb⟩
  · exact ⟨b, hb⟩

private theorem isPointMass_binOp (op : CryptoBinOp) {d1 d2 : BoolDist}
    (h1 : isPointMass d1) (h2 : isPointMass d2) :
    isPointMass (evalBinOpBoolDist op d1 d2) := by
  rcases h1 with ⟨b1, hb1⟩
  rcases h2 with ⟨b2, hb2⟩
  cases op <;> simp only [evalBinOpBoolDist]
  all_goals first
    | exact ⟨b1 != b2, BoolDist.equiv_trans (BoolDist.bXor_congr hb1 hb2) (by cases b1 <;> cases b2 <;> rfl)⟩
    | exact ⟨b1 && b2, BoolDist.equiv_trans (BoolDist.bAnd_congr hb1 hb2) (by cases b1 <;> cases b2 <;> rfl)⟩
    | exact ⟨b1 || b2, BoolDist.equiv_trans (BoolDist.bOr_congr hb1 hb2) (by cases b1 <;> cases b2 <;> rfl)⟩
    | exact ⟨b1, hb1⟩
    | exact ⟨b2, hb2⟩
    | exact isPointMass_ofBool false

private theorem isPointMass_mix {r a b : BoolDist}
    (hr : isPointMass r) (ha : isPointMass a) (hb : isPointMass b) :
    isPointMass (BoolDist.mix r a b) := by
  rcases hr with ⟨br, hbr⟩
  rcases ha with ⟨ba, hba⟩
  rcases hb with ⟨bb, hbb⟩
  cases br with
  | false =>
      exact ⟨ba, BoolDist.equiv_trans (BoolDist.mix_congr hbr hba hbb) (by cases ba <;> cases bb <;> rfl)⟩
  | true =>
      exact ⟨bb, BoolDist.equiv_trans (BoolDist.mix_congr hbr hba hbb) (by cases ba <;> cases bb <;> rfl)⟩

private theorem isPointMass_app (fn : String) (args : List BoolDist)
    (hall : ∀ d, d ∈ args → isPointMass d) :
    isPointMass (evalAppBoolDist fn args) := by
  match args with
  | [] =>
      simp only [evalAppBoolDist]
      exact isPointMass_ofBool false
  | [a1] =>
      have h1 := hall a1 (by simp)
      simp only [evalAppBoolDist]
      split
      · exact h1
      · exact isPointMass_ofBool false
  | [a1, a2] =>
      have h1 := hall a1 (by simp)
      have h2 := hall a2 (by simp)
      simp only [evalAppBoolDist]
      split
      · exact h1
      · split
        · exact h2
        · exact isPointMass_ofBool false
  | [a1, a2, a3] =>
      have h1 := hall a1 (by simp)
      have h2 := hall a2 (by simp)
      have h3 := hall a3 (by simp)
      simp only [evalAppBoolDist]
      split
      · exact h2
      · split
        · exact h3
        · split
          · rcases h1 with ⟨b1, hb1⟩; rcases h2 with ⟨b2, hb2⟩; rcases h3 with ⟨b3, hb3⟩
            exact ⟨(b3 != b1) != b2, BoolDist.equiv_trans
              (BoolDist.bXor_congr (BoolDist.bXor_congr hb3 hb1) hb2)
              (by cases b1 <;> cases b2 <;> cases b3 <;> rfl)⟩
          · exact isPointMass_ofBool false
  | _ :: _ :: _ :: _ :: _ =>
      simp only [evalAppBoolDist]
      exact isPointMass_ofBool false

private theorem isPointMass_appVec (fn : String) (args : List VecDist)
    (hall : ∀ d, d ∈ args → ∀ p, isPointMass (d p)) :
    ∀ p, isPointMass (evalAppVec fn args p) := by
  match args with
  | [] =>
      intro _; simp only [evalAppVec]; exact isPointMass_ofBool false
  | [a1] =>
      intro p; simp only [evalAppVec]
      exact isPointMass_app fn [a1 p] (fun d hd => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; exact hall a1 (by simp) p)
  | [a1, a2] =>
      intro p; simp only [evalAppVec]
      exact isPointMass_app fn [a1 p, a2 p] (fun d hd => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact hall a1 (by simp) p
        · exact hall a2 (by simp) p)
  | [a1, a2, a3] =>
      intro p; simp only [evalAppVec]
      exact isPointMass_app fn [a1 p, a2 p, a3 p] (fun d hd => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · exact hall a1 (by simp) p
        · exact hall a2 (by simp) p
        · exact hall a3 (by simp) p)
  | [a1, a2, a3, a4] =>
      intro p; simp only [evalAppVec]
      by_cases hEnc : fn == "aead_enc"
      · simp only [hEnc, ↓reduceIte]
        cases p with
        | nil => exact isPointMass_ofBool false
        | cons k r =>
          cases k with
          | zero => exact hall a3 (by simp) r
          | succ k' =>
            cases k' with
            | zero => exact hall a4 (by simp) r
            | succ _ => exact isPointMass_ofBool false
      · simp only [hEnc, ↓reduceIte]
        by_cases hDec : fn == "aead_dec"
        · simp only [hDec, ↓reduceIte]
          by_cases hCond : ∀ r, BoolDist.equiv (a3 r) (a4 (0 :: r))
          · rw [if_pos hCond]; exact hall a4 (by simp) (1 :: p)
          · rw [if_neg hCond]; exact isPointMass_ofBool false
        · simp only [hDec, ↓reduceIte]; exact isPointMass_ofBool false
  | _ :: _ :: _ :: _ :: _ :: _ =>
      intro _; simp only [evalAppVec]; exact isPointMass_ofBool false

mutual
  private theorem evalBoolDist_pure_pointMass :
      ∀ (e : CryptoExpr) (ρ : String → List Nat → Bool),
        hasSample e = false → ∀ p, isPointMass (evalBoolDist ρ e p)
    | .var x, ρ, _, p => isPointMass_ofBool (ρ x p)
    | .const c, _, _, p => isPointMass_ofBool (evalConstVec c p)
    | .unOp op e, ρ, h, p => isPointMass_unOp op (evalBoolDist_pure_pointMass e ρ h p)
    | .binOp op l r, ρ, h, p => by
        simp only [hasSample, Bool.or_eq_false_iff] at h
        exact isPointMass_binOp op (evalBoolDist_pure_pointMass l ρ h.1 p)
          (evalBoolDist_pure_pointMass r ρ h.2 p)
    | .letBind x r b, ρ, h, p => by
        simp only [hasSample, Bool.or_eq_false_iff] at h
        exact isPointMass_mix (evalBoolDist_pure_pointMass r ρ h.1 p)
          (evalBoolDist_pure_pointMass b (updateEnv ρ x (fun _ => false)) h.2 p)
          (evalBoolDist_pure_pointMass b (updateEnv ρ x (fun _ => true)) h.2 p)
    | .sample _ _ _, _, h, _ => by simp [hasSample] at h
    | .app fn args, ρ, h, p =>
        isPointMass_appVec fn (evalBoolDistList ρ args) (evalBoolDistList_pure_pointMass args ρ h) p

  private theorem evalBoolDistList_pure_pointMass :
      ∀ (es : List CryptoExpr) (ρ : String → List Nat → Bool),
        hasSampleList es = false → ∀ d, d ∈ evalBoolDistList ρ es → ∀ p, isPointMass (d p)
    | [], _, _, _, hd, _ => by cases hd
    | e :: es, ρ, h, d, hd, p => by
        simp only [hasSampleList, Bool.or_eq_false_iff] at h
        simp only [evalBoolDistList, List.mem_cons] at hd
        rcases hd with rfl | htail
        · exact evalBoolDist_pure_pointMass e ρ h.1 p
        · exact evalBoolDistList_pure_pointMass es ρ h.2 d htail p
end

private theorem exprListRel_to_vecListRel (ρ : String → List Nat → Bool) {xs ys : List CryptoExpr}
    (h : ExprListRel (fun a b => ∀ ρ', VecDist.equiv (evalBoolDist ρ' a) (evalBoolDist ρ' b)) xs ys) :
    VecListRel (evalBoolDistList ρ xs) (evalBoolDistList ρ ys) := by
  induction h with
  | nil => exact VecListRel.nil
  | cons hx _ ih => exact VecListRel.cons (hx ρ) ih

/-- Concrete non-trivial `CryptoCongruence` induced by the coordinate-indexed Bernoulli `VecDist` semantics. -/
noncomputable def boolDistCongruence : CryptoCongruence where
  equiv a b := ∀ ρ : String → List Nat → Bool, VecDist.equiv (evalBoolDist ρ a) (evalBoolDist ρ b)
  refl _ _ := VecDist.equiv_refl _
  symm h ρ := VecDist.equiv_symm (h ρ)
  trans h1 h2 ρ := VecDist.equiv_trans (h1 ρ) (h2 ρ)
  congUnOp := fun op _ _ h ρ p => evalUnOpBoolDist_congr op (h ρ p)
  congBinOpL := fun op _ _ _ h ρ p => evalBinOpBoolDist_congr op (h ρ p) (BoolDist.equiv_refl _)
  congBinOpR := fun op _ _ _ h ρ p => evalBinOpBoolDist_congr op (BoolDist.equiv_refl _) (h ρ p)
  congLetRhs := fun _ _ _ _ h ρ p => BoolDist.mix_congr (h ρ p) (BoolDist.equiv_refl _) (BoolDist.equiv_refl _)
  congLetBdy := fun _ _ _ _ h _ p => BoolDist.mix_congr (BoolDist.equiv_refl _) (h _ p) (h _ p)
  congSample := fun _ _ _ _ h _ p => BoolDist.avg_congr (h _ p) (h _ p)
  congApp := fun fn _ _ h ρ => evalAppVec_congr fn (exprListRel_to_vecListRel ρ h)

private theorem substExpr_var_eq_resolveMeta (σ : Subst) (m : String) :
    substExpr σ (.var m) = resolveMeta σ m := rfl

-- Helper lemmas for pure-point-mass rules
private theorem pm_xor_self {a : BoolDist} (ha : isPointMass a) :
    BoolDist.equiv (BoolDist.bXor a a) (BoolDist.ofBool false) := by
  rcases ha with ⟨b, hb⟩
  exact BoolDist.equiv_trans (BoolDist.bXor_congr hb hb) (by cases b <;> rfl)

private theorem pm_xor_cancel_right (a : BoolDist) {b : BoolDist} (hb : isPointMass b) :
    BoolDist.equiv (BoolDist.bXor (BoolDist.bXor a b) b) a :=
  BoolDist.equiv_trans (BoolDist.bXor_assoc a b b)
    (BoolDist.equiv_trans (BoolDist.bXor_congr (BoolDist.equiv_refl a) (pm_xor_self hb))
      (BoolDist.bXor_zero_right a))

private theorem pm_xor_cancel_left (a : BoolDist) {b : BoolDist} (hb : isPointMass b) :
    BoolDist.equiv (BoolDist.bXor b (BoolDist.bXor b a)) a :=
  BoolDist.equiv_trans (BoolDist.equiv_symm (BoolDist.bXor_assoc b b a))
    (BoolDist.equiv_trans (BoolDist.bXor_congr (pm_xor_self hb) (BoolDist.equiv_refl a))
      (BoolDist.bXor_zero_left a))

private theorem pm_and_idemp {a : BoolDist} (ha : isPointMass a) :
    BoolDist.equiv (BoolDist.bAnd a a) a := by
  rcases ha with ⟨b, hb⟩
  exact BoolDist.equiv_trans (BoolDist.bAnd_congr hb hb)
    (BoolDist.equiv_trans (by cases b <;> rfl) (BoolDist.equiv_symm hb))

private theorem pm_or_idemp {a : BoolDist} (ha : isPointMass a) :
    BoolDist.equiv (BoolDist.bOr a a) a := by
  rcases ha with ⟨b, hb⟩
  exact BoolDist.equiv_trans (BoolDist.bOr_congr hb hb)
    (BoolDist.equiv_trans (by cases b <;> rfl) (BoolDist.equiv_symm hb))

private theorem pm_and_dist_xor {a : BoolDist} (b c : BoolDist) (ha : isPointMass a) :
    BoolDist.equiv (BoolDist.bAnd a (BoolDist.bXor b c))
                   (BoolDist.bXor (BoolDist.bAnd a b) (BoolDist.bAnd a c)) := by
  rcases ha with ⟨ba, hba⟩
  cases ba with
  | false =>
      have hL := BoolDist.equiv_trans (BoolDist.bAnd_congr hba (BoolDist.equiv_refl (BoolDist.bXor b c)))
        (BoolDist.bAnd_zero_left (BoolDist.bXor b c))
      have hR1 := BoolDist.equiv_trans (BoolDist.bAnd_congr hba (BoolDist.equiv_refl b))
        (BoolDist.bAnd_zero_left b)
      have hR2 := BoolDist.equiv_trans (BoolDist.bAnd_congr hba (BoolDist.equiv_refl c))
        (BoolDist.bAnd_zero_left c)
      exact BoolDist.equiv_trans hL
        (BoolDist.equiv_symm (BoolDist.equiv_trans (BoolDist.bXor_congr hR1 hR2) (BoolDist.bXor_zero_left (BoolDist.ofBool false))))
  | true =>
      have hL := BoolDist.equiv_trans (BoolDist.bAnd_congr hba (BoolDist.equiv_refl (BoolDist.bXor b c)))
        (BoolDist.bAnd_one_left (BoolDist.bXor b c))
      have hR1 := BoolDist.equiv_trans (BoolDist.bAnd_congr hba (BoolDist.equiv_refl b))
        (BoolDist.bAnd_one_left b)
      have hR2 := BoolDist.equiv_trans (BoolDist.bAnd_congr hba (BoolDist.equiv_refl c))
        (BoolDist.bAnd_one_left c)
      exact BoolDist.equiv_trans hL (BoolDist.equiv_symm (BoolDist.bXor_congr hR1 hR2))

private theorem pm_and_dist_xor_right (a b : BoolDist) {c : BoolDist} (hc : isPointMass c) :
    BoolDist.equiv (BoolDist.bAnd (BoolDist.bXor a b) c)
                   (BoolDist.bXor (BoolDist.bAnd a c) (BoolDist.bAnd b c)) :=
  BoolDist.equiv_trans (BoolDist.bAnd_comm _ c)
    (BoolDist.equiv_trans (pm_and_dist_xor a b hc)
      (BoolDist.bXor_congr (BoolDist.bAnd_comm c a) (BoolDist.bAnd_comm c b)))

private theorem pm_and_absorb_or {a : BoolDist} (b : BoolDist) (ha : isPointMass a) :
    BoolDist.equiv (BoolDist.bAnd a (BoolDist.bOr a b)) a := by
  rcases ha with ⟨ba, hba⟩
  cases ba with
  | false =>
      exact BoolDist.equiv_trans (BoolDist.bAnd_congr hba (BoolDist.equiv_refl _))
        (BoolDist.equiv_trans (BoolDist.bAnd_zero_left _) (BoolDist.equiv_symm hba))
  | true =>
      have hOr : BoolDist.equiv (BoolDist.bOr a b) (BoolDist.ofBool true) := by
        have h1 := BoolDist.bOr_congr hba (BoolDist.equiv_refl b)
        refine BoolDist.equiv_trans h1 ?_
        unfold BoolDist.equiv BoolDist.bOr BoolDist.ofBool; simp
      exact BoolDist.equiv_trans (BoolDist.bAnd_congr (BoolDist.equiv_refl a) hOr)
        (BoolDist.bAnd_one_right a)

private theorem pm_or_absorb_and {a : BoolDist} (b : BoolDist) (ha : isPointMass a) :
    BoolDist.equiv (BoolDist.bOr a (BoolDist.bAnd a b)) a := by
  rcases ha with ⟨ba, hba⟩
  cases ba with
  | false =>
      have hAnd := BoolDist.equiv_trans (BoolDist.bAnd_congr hba (BoolDist.equiv_refl b))
        (BoolDist.bAnd_zero_left b)
      exact BoolDist.equiv_trans (BoolDist.bOr_congr (BoolDist.equiv_refl a) hAnd)
        (BoolDist.bOr_zero_right a)
  | true =>
      have hOr : BoolDist.equiv (BoolDist.bOr a (BoolDist.bAnd a b)) (BoolDist.ofBool true) := by
        have h1 := BoolDist.bOr_congr hba (BoolDist.equiv_refl (BoolDist.bAnd a b))
        refine BoolDist.equiv_trans h1 ?_
        unfold BoolDist.equiv BoolDist.bOr BoolDist.ofBool; simp
      exact BoolDist.equiv_trans hOr (BoolDist.equiv_symm hba)

private theorem pm_and_mask_idemp (x : BoolDist) {m : BoolDist} (hm : isPointMass m) :
    BoolDist.equiv (BoolDist.bAnd (BoolDist.bAnd x m) m) (BoolDist.bAnd x m) :=
  BoolDist.equiv_trans (BoolDist.bAnd_assoc x m m)
    (BoolDist.bAnd_congr (BoolDist.equiv_refl x) (pm_and_idemp hm))

private theorem pm_add_not_cancel {x : BoolDist} (hx : isPointMass x) :
    BoolDist.equiv (BoolDist.bXor x (BoolDist.bNot x)) (BoolDist.ofBool true) := by
  rcases hx with ⟨bx, hbx⟩
  exact BoolDist.equiv_trans (BoolDist.bXor_congr hbx (BoolDist.bNot_congr hbx))
    (by cases bx <;> rfl)

private theorem pm_mba_2 {x y : BoolDist} (hx : isPointMass x) (hy : isPointMass y) :
    BoolDist.equiv (BoolDist.bXor x y)
      (BoolDist.bXor (BoolDist.bXor x y) (BoolDist.bXor (BoolDist.bAnd x y) (BoolDist.bAnd x y))) := by
  rcases hx with ⟨bx, hbx⟩; rcases hy with ⟨byy, hby⟩
  have hL := BoolDist.bXor_congr hbx hby
  have hAnd := BoolDist.bAnd_congr hbx hby
  have hR := BoolDist.bXor_congr hL (BoolDist.bXor_congr hAnd hAnd)
  exact BoolDist.equiv_trans hL
    (BoolDist.equiv_trans (by cases bx <;> cases byy <;> rfl) (BoolDist.equiv_symm hR))

private theorem pm_mba_or {x y : BoolDist} (hx : isPointMass x) (hy : isPointMass y) :
    BoolDist.equiv (BoolDist.bOr x y) (BoolDist.bXor (BoolDist.bXor x y) (BoolDist.bAnd x y)) := by
  rcases hx with ⟨bx, hbx⟩; rcases hy with ⟨byy, hby⟩
  have hL := BoolDist.bOr_congr hbx hby
  have hR := BoolDist.bXor_congr (BoolDist.bXor_congr hbx hby) (BoolDist.bAnd_congr hbx hby)
  exact BoolDist.equiv_trans hL
    (BoolDist.equiv_trans (by cases bx <;> cases byy <;> rfl) (BoolDist.equiv_symm hR))

private theorem pm_mba_xor_or_and {x y : BoolDist} (hx : isPointMass x) (hy : isPointMass y) :
    BoolDist.equiv (BoolDist.bXor x y) (BoolDist.bXor (BoolDist.bOr x y) (BoolDist.bAnd x y)) := by
  rcases hx with ⟨bx, hbx⟩; rcases hy with ⟨byy, hby⟩
  have hL := BoolDist.bXor_congr hbx hby
  have hR := BoolDist.bXor_congr (BoolDist.bOr_congr hbx hby) (BoolDist.bAnd_congr hbx hby)
  exact BoolDist.equiv_trans hL
    (BoolDist.equiv_trans (by cases bx <;> cases byy <;> rfl) (BoolDist.equiv_symm hR))

private theorem pm_mba_sub_andnot {x y : BoolDist} (hx : isPointMass x) (hy : isPointMass y) :
    BoolDist.equiv (BoolDist.bXor x y)
      (BoolDist.bXor (BoolDist.bXor x y)
        (BoolDist.bXor (BoolDist.bAnd (BoolDist.bNot x) y) (BoolDist.bAnd (BoolDist.bNot x) y))) := by
  rcases hx with ⟨bx, hbx⟩; rcases hy with ⟨byy, hby⟩
  have hL := BoolDist.bXor_congr hbx hby
  have hA := BoolDist.bAnd_congr (BoolDist.bNot_congr hbx) hby
  have hR := BoolDist.bXor_congr hL (BoolDist.bXor_congr hA hA)
  exact BoolDist.equiv_trans hL
    (BoolDist.equiv_trans (by cases bx <;> cases byy <;> rfl) (BoolDist.equiv_symm hR))

private theorem pm_mba_and_or_sum {x y : BoolDist} (hx : isPointMass x) (hy : isPointMass y) :
    BoolDist.equiv (BoolDist.bXor (BoolDist.bAnd x y) (BoolDist.bOr x y)) (BoolDist.bXor x y) := by
  rcases hx with ⟨bx, hbx⟩; rcases hy with ⟨byy, hby⟩
  have hL := BoolDist.bXor_congr (BoolDist.bAnd_congr hbx hby) (BoolDist.bOr_congr hbx hby)
  have hR := BoolDist.bXor_congr hbx hby
  exact BoolDist.equiv_trans hL
    (BoolDist.equiv_trans (by cases bx <;> cases byy <;> rfl) (BoolDist.equiv_symm hR))

private theorem evalAppVec_fresh_frame (args : List VecDist) (p : List Nat) :
    evalAppVec "fresh_frame" args p = BoolDist.ofBool false := by
  match args with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | [_, _, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ => rfl

private theorem isFreshFrame_eval_false {σ : Subst} {m : String} {ρ : String → List Nat → Bool}
    (h : evalSideCond σ (.isFreshFrame m) = true) (p : List Nat) :
    evalBoolDist ρ (resolveMeta σ m) p = BoolDist.ofBool false := by
  unfold evalSideCond at h
  cases hm : resolveMeta σ m <;> rw [hm] at h <;> try cases h
  rename_i fn args
  cases hfn : fn == "fresh_frame" with
  | true =>
      have hfeq : fn = "fresh_frame" := eq_of_beq hfn
      subst hfeq
      simp only [evalBoolDist, evalAppVec_fresh_frame]
  | false =>
      have hne : fn ≠ "fresh_frame" := fun heq => by subst heq; simp at hfn
      simp [hne] at h

private theorem distinctConstMeta_not_equiv {σ : Subst} {a b : String} {ρ : String → List Nat → Bool}
    (h : evalSideCond σ (.distinctConstMeta a b) = true) :
    ¬ (∀ r : List Nat, BoolDist.equiv (evalBoolDist ρ (resolveMeta σ b) r)
                                      (evalBoolDist ρ (resolveMeta σ a) r)) := by
  intro hall
  unfold evalSideCond at h
  cases ha : resolveMeta σ a with
  | const c1 =>
    cases hb : resolveMeta σ b with
    | const c2 =>
      rw [ha, hb] at h hall
      cases c1 with
      | zero =>
        cases c2 with
        | one =>
          have h0 := hall []
          simp only [evalBoolDist, evalConstVec] at h0
          cases h0
        | _ => cases h
      | one =>
        cases c2 with
        | zero =>
          have h0 := hall []
          simp only [evalBoolDist, evalConstVec] at h0
          cases h0
        | _ => cases h
      | sym s1 =>
        cases c2 with
        | sym s2 =>
          have hne : s1 ≠ s2 := by
            intro heq; subst heq; simp at h
          have hq := hall (2 :: s1.data.map Char.toNat)
          simp only [evalBoolDist, evalConstVec, beq_self_eq_true] at hq
          have hbeq : ((2 :: s1.data.map Char.toNat) == (2 :: s2.data.map Char.toNat)) = false := by
            cases hc : ((2 :: s1.data.map Char.toNat) == (2 :: s2.data.map Char.toNat)) with
            | false => rfl
            | true =>
                have hlist : s1.data.map Char.toNat = s2.data.map Char.toNat :=
                  (List.cons.inj (eq_of_beq hc)).2
                have hdata : s1.data = s2.data := by
                  have aux : ∀ (l1 l2 : List Char), l1.map Char.toNat = l2.map Char.toNat → l1 = l2 := by
                    intro l1
                    induction l1 with
                    | nil => intro l2 hm; cases l2 with | nil => rfl | cons _ _ => cases hm
                    | cons x1 t1 ih =>
                      intro l2 hm; cases l2 with
                      | nil => cases hm
                      | cons x2 t2 =>
                        have hpair := List.cons.inj hm
                        have hx : x1 = x2 := by
                          have hval : x1.val = x2.val := by
                            cases hv1 : x1.val with | mk b1 =>
                            cases hv2 : x2.val with | mk b2 =>
                            have hto : b1.toNat = b2.toNat := by
                              have h := hpair.1
                              simp only [Char.toNat, hv1, hv2, UInt32.toNat] at h
                              exact h
                            exact congrArg UInt32.mk (BitVec.eq_of_toNat_eq hto)
                          exact Char.eq_of_val_eq hval
                        rw [hx, ih t2 hpair.2]
                  exact aux s1.data s2.data hlist
                exact absurd (String.ext hdata) hne
          rw [hbeq] at hq
          cases hq
        | _ => cases h
      | _ => cases h
    | _ => rw [ha, hb] at h; cases c1 <;> cases h
  | _ => rw [ha] at h; cases h

private theorem boolDist_valid_s1 : ∀ r ∈ rules_s1, GuardedRuleValid boolDistCongruence r := by
  intro r hr
  simp only [rules_s1, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro σ hsc ρ p
    simp only [boolDistCongruence, VecDist.equiv, substExpr, substExprList, evalBoolDist,
               evalBoolDistList, evalUnOpBoolDist, evalBinOpBoolDist, evalAppVec, evalAppBoolDist,
               evalConstVec]
  · exact BoolDist.bXor_comm _ _
  · exact BoolDist.bXor_assoc _ _ _
  · exact BoolDist.bXor_zero_right _
  · exact BoolDist.bXor_zero_left _
  · exact pm_xor_self (evalBoolDist_pure_pointMass _ ρ (by simpa [evalSideCond, resolveMeta] using hsc) p)
  · exact pm_xor_cancel_right _ (evalBoolDist_pure_pointMass _ ρ (by simpa [evalSideCond, resolveMeta] using hsc) p)
  · exact BoolDist.bXor_comm _ _
  · exact BoolDist.bXor_assoc _ _ _
  · exact BoolDist.bXor_zero_right _
  · exact pm_xor_self (evalBoolDist_pure_pointMass _ ρ (by simpa [evalSideCond, resolveMeta] using hsc) p)
  · exact BoolDist.bAnd_comm _ _
  · exact BoolDist.bAnd_assoc _ _ _
  · exact BoolDist.bAnd_one_right _
  · exact BoolDist.bXor_comm _ _
  · exact BoolDist.bXor_assoc _ _ _
  · exact BoolDist.bXor_zero_right _
  · exact pm_xor_self (evalBoolDist_pure_pointMass _ ρ (by simpa [evalSideCond, resolveMeta] using hsc) p)
  · exact BoolDist.equiv_symm (pm_and_dist_xor _ _ (evalBoolDist_pure_pointMass _ ρ (by simpa [evalSideCond, resolveMeta] using hsc) p))
  · exact BoolDist.bAnd_assoc _ _ _
  · exact BoolDist.bAnd_zero_right _

private theorem boolDist_valid_4a : ∀ r ∈ rules_4a, GuardedRuleValid boolDistCongruence r := by
  intro r hr
  simp only [rules_4a, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro σ hsc ρ p
    simp only [boolDistCongruence, VecDist.equiv, substExpr, substExprList, evalBoolDist,
               evalBoolDistList, evalUnOpBoolDist, evalBinOpBoolDist, evalAppVec, evalAppBoolDist,
               evalConstVec]
  · exact pm_and_idemp (evalBoolDist_pure_pointMass _ ρ (by simpa [evalSideCond, resolveMeta] using hsc) p)
  · exact pm_or_idemp (evalBoolDist_pure_pointMass _ ρ (by simpa [evalSideCond, resolveMeta] using hsc) p)
  · exact BoolDist.bAnd_zero_right _
  · exact BoolDist.bOr_zero_right _
  · exact pm_xor_cancel_right _ (evalBoolDist_pure_pointMass _ ρ (by simpa [evalSideCond, resolveMeta] using hsc) p)
  · exact pm_xor_cancel_left _ (evalBoolDist_pure_pointMass _ ρ (by simpa [evalSideCond, resolveMeta] using hsc) p)
  · exact BoolDist.equiv_refl _
  · exact BoolDist.bNot_inv _
  · exact BoolDist.bXor_zero_left _
  · exact BoolDist.bAnd_one_left _
  · exact BoolDist.bAnd_zero_right _
  · exact BoolDist.equiv_refl _
  · exact pm_xor_self (evalBoolDist_pure_pointMass _ ρ (by simpa [evalSideCond, resolveMeta] using hsc) p)
  · exact pm_xor_cancel_right _ (evalBoolDist_pure_pointMass _ ρ (by simpa [evalSideCond, resolveMeta] using hsc) p)
  · exact BoolDist.equiv_refl _
  · exact pm_xor_self (evalBoolDist_pure_pointMass _ ρ (by simpa [evalSideCond, resolveMeta] using hsc) p)
  · exact BoolDist.bAnd_zero_right _
  · exact BoolDist.bAnd_one_right _
  · exact BoolDist.equiv_trans (BoolDist.bAnd_assoc _ _ _)
      (BoolDist.equiv_trans (BoolDist.bAnd_congr (BoolDist.equiv_refl _) (BoolDist.bAnd_comm _ _))
        (BoolDist.equiv_symm (BoolDist.bAnd_assoc _ _ _)))
  · exact BoolDist.equiv_symm (BoolDist.bAnd_assoc _ _ _)
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _

private theorem boolDist_valid_4b_bv : ∀ r ∈ rules_4b_bv, GuardedRuleValid boolDistCongruence r := by
  intro r hr
  simp only [rules_4b_bv, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro σ hsc ρ p
    simp only [boolDistCongruence, VecDist.equiv, substExpr, substExprList, evalBoolDist,
               evalBoolDistList, evalUnOpBoolDist, evalBinOpBoolDist, evalAppVec, evalAppBoolDist,
               evalConstVec]
  · exact BoolDist.bAnd_comm _ _
  · exact BoolDist.bOr_comm _ _
  · exact BoolDist.bAnd_assoc _ _ _
  · exact BoolDist.bOr_assoc _ _ _
  · exact pm_and_absorb_or _ (evalBoolDist_pure_pointMass _ ρ (by simpa [evalSideCond, resolveMeta] using hsc) p)
  · exact pm_or_absorb_and _ (evalBoolDist_pure_pointMass _ ρ (by simpa [evalSideCond, resolveMeta] using hsc) p)
  · exact BoolDist.bNot_and _ _
  · exact BoolDist.bNot_or _ _
  · exact BoolDist.bXor_not_left _ _
  · exact BoolDist.bXor_not_right _ _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact pm_and_mask_idemp _ (evalBoolDist_pure_pointMass _ ρ (by simpa [evalSideCond, resolveMeta] using hsc) p)
  · exact pm_xor_self (evalBoolDist_pure_pointMass _ ρ (by simpa [evalSideCond, resolveMeta] using hsc) p)

private theorem boolDist_valid_4b_mod : ∀ r ∈ rules_4b_mod, GuardedRuleValid boolDistCongruence r := by
  intro r hr
  simp only [rules_4b_mod, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro σ hsc ρ p
    simp only [boolDistCongruence, VecDist.equiv, substExpr, substExprList, evalBoolDist,
               evalBoolDistList, evalUnOpBoolDist, evalBinOpBoolDist, evalAppVec, evalAppBoolDist,
               evalConstVec]
  · exact BoolDist.bXor_zero_left _
  · exact BoolDist.bAnd_one_left _
  · exact BoolDist.bAnd_zero_left _
  · exact BoolDist.bXor_zero_right _
  · exact BoolDist.equiv_refl _
  · exact pm_xor_self (evalBoolDist_pure_pointMass _ ρ (by simpa [evalSideCond, resolveMeta] using hsc) p)
  · exact pm_and_dist_xor _ _ (evalBoolDist_pure_pointMass _ ρ (by simpa [evalSideCond, resolveMeta] using hsc) p)
  · exact pm_and_dist_xor_right _ _ (evalBoolDist_pure_pointMass _ ρ (by simpa [evalSideCond, resolveMeta] using hsc) p)
  · exact BoolDist.bXor_zero_left _
  · exact BoolDist.equiv_refl _
  · exact pm_xor_self (evalBoolDist_pure_pointMass _ ρ (by simpa [evalSideCond, resolveMeta] using hsc) p)
  · exact pm_and_dist_xor_right _ _ (evalBoolDist_pure_pointMass _ ρ (by simpa [evalSideCond, resolveMeta] using hsc) p)
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.bAnd_zero_left _
  · exact BoolDist.bAnd_zero_right _
  · exact pm_and_dist_xor_right _ _ (evalBoolDist_pure_pointMass _ ρ (by simpa [evalSideCond, resolveMeta] using hsc) p)

private theorem boolDist_valid_4b_com : ∀ r ∈ rules_4b_com, GuardedRuleValid boolDistCongruence r := by
  intro r hr
  simp only [rules_4b_com, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro σ hsc ρ p
    simp only [boolDistCongruence, VecDist.equiv, substExpr, substExprList, evalBoolDist,
               evalBoolDistList, evalUnOpBoolDist, evalBinOpBoolDist, evalAppVec, evalAppBoolDist,
               evalConstVec]
  · exact BoolDist.equiv_trans (BoolDist.bXor_assoc _ _ _)
      (BoolDist.equiv_trans (BoolDist.bXor_congr (BoolDist.equiv_refl _)
        (BoolDist.equiv_trans (BoolDist.equiv_symm (BoolDist.bXor_assoc _ _ _))
          (BoolDist.equiv_trans (BoolDist.bXor_congr (BoolDist.bXor_comm _ _) (BoolDist.equiv_refl _))
            (BoolDist.bXor_assoc _ _ _))))
        (BoolDist.equiv_symm (BoolDist.bXor_assoc _ _ _)))
  · exact BoolDist.bXor_zero_right _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.bXor_zero_right _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.bAnd_zero_right _

private theorem boolDist_valid_s2 : ∀ r ∈ rules_s2, GuardedRuleValid boolDistCongruence r := by
  intro r hr
  simp only [rules_s2, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro σ hsc ρ p
    simp only [boolDistCongruence, VecDist.equiv, substExpr, substExprList, evalBoolDist,
               evalBoolDistList, evalUnOpBoolDist, evalBinOpBoolDist, evalAppVec, evalAppBoolDist,
               evalConstVec]
  · simp only [evalSideCond, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsc
    have hk : resolveMeta σ "k" = .var "k" := hsc.1
    have hnf : hasFreeVar "k" (resolveMeta σ "m") = false := hsc.2
    change BoolDist.equiv
      (BoolDist.avg (BoolDist.bXor (evalBoolDist (updateEnv ρ "k" (fun _ => false)) (resolveMeta σ "k") p)
                      (evalBoolDist (updateEnv ρ "k" (fun _ => false)) (resolveMeta σ "m") p))
                    (BoolDist.bXor (evalBoolDist (updateEnv ρ "k" (fun _ => true)) (resolveMeta σ "k") p)
                      (evalBoolDist (updateEnv ρ "k" (fun _ => true)) (resolveMeta σ "m") p)))
      (BoolDist.avg (evalBoolDist (updateEnv ρ "k" (fun _ => false)) (resolveMeta σ "k") p)
                    (evalBoolDist (updateEnv ρ "k" (fun _ => true)) (resolveMeta σ "k") p))
    rw [hk, evalBoolDist_update_unused ρ "k" (fun _ => false) _ hnf,
        evalBoolDist_update_unused ρ "k" (fun _ => true) _ hnf]
    simp only [evalBoolDist, updateEnv, beq_self_eq_true, ↓reduceIte]
    exact BoolDist.avg_otp_right _
  · simp only [evalSideCond, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsc
    have hk : resolveMeta σ "k" = .var "k" := hsc.1
    have hnf : hasFreeVar "k" (resolveMeta σ "m") = false := hsc.2
    change BoolDist.equiv
      (BoolDist.avg (BoolDist.bXor (evalBoolDist (updateEnv ρ "k" (fun _ => false)) (resolveMeta σ "k") p)
                      (evalBoolDist (updateEnv ρ "k" (fun _ => false)) (resolveMeta σ "m") p))
                    (BoolDist.bXor (evalBoolDist (updateEnv ρ "k" (fun _ => true)) (resolveMeta σ "k") p)
                      (evalBoolDist (updateEnv ρ "k" (fun _ => true)) (resolveMeta σ "m") p)))
      (BoolDist.avg (evalBoolDist (updateEnv ρ "k" (fun _ => false)) (resolveMeta σ "k") p)
                    (evalBoolDist (updateEnv ρ "k" (fun _ => true)) (resolveMeta σ "k") p))
    rw [hk, evalBoolDist_update_unused ρ "k" (fun _ => false) _ hnf,
        evalBoolDist_update_unused ρ "k" (fun _ => true) _ hnf]
    simp only [evalBoolDist, updateEnv, beq_self_eq_true, ↓reduceIte]
    exact BoolDist.avg_otp_right _
  · simp only [evalSideCond, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsc
    have hr : resolveMeta σ "r" = .var "r" := hsc.1
    have hng : hasFreeVar "r" (resolveMeta σ "g") = false := hsc.2.1
    have hnx : hasFreeVar "r" (resolveMeta σ "x") = false := hsc.2.2
    change BoolDist.equiv
      (BoolDist.avg (BoolDist.bAnd (evalBoolDist (updateEnv ρ "r" (fun _ => false)) (resolveMeta σ "g") p)
                      (BoolDist.bXor (evalBoolDist (updateEnv ρ "r" (fun _ => false)) (resolveMeta σ "r") p)
                                     (evalBoolDist (updateEnv ρ "r" (fun _ => false)) (resolveMeta σ "x") p)))
                    (BoolDist.bAnd (evalBoolDist (updateEnv ρ "r" (fun _ => true)) (resolveMeta σ "g") p)
                      (BoolDist.bXor (evalBoolDist (updateEnv ρ "r" (fun _ => true)) (resolveMeta σ "r") p)
                                     (evalBoolDist (updateEnv ρ "r" (fun _ => true)) (resolveMeta σ "x") p))))
      (BoolDist.avg (BoolDist.bAnd (evalBoolDist (updateEnv ρ "r" (fun _ => false)) (resolveMeta σ "g") p)
                      (evalBoolDist (updateEnv ρ "r" (fun _ => false)) (resolveMeta σ "r") p))
                    (BoolDist.bAnd (evalBoolDist (updateEnv ρ "r" (fun _ => true)) (resolveMeta σ "g") p)
                      (evalBoolDist (updateEnv ρ "r" (fun _ => true)) (resolveMeta σ "r") p)))
    rw [hr, evalBoolDist_update_unused ρ "r" (fun _ => false) _ hng,
        evalBoolDist_update_unused ρ "r" (fun _ => true) _ hng,
        evalBoolDist_update_unused ρ "r" (fun _ => false) _ hnx,
        evalBoolDist_update_unused ρ "r" (fun _ => true) _ hnx]
    simp only [evalBoolDist, updateEnv, beq_self_eq_true, ↓reduceIte]
    exact BoolDist.avg_gexp_blind _ _
  · simp only [evalSideCond, Bool.not_eq_true'] at hsc
    change BoolDist.equiv
      (BoolDist.avg (evalBoolDist (updateEnv ρ "k" (fun _ => false)) (resolveMeta σ "body") p)
                    (evalBoolDist (updateEnv ρ "k" (fun _ => true)) (resolveMeta σ "body") p))
      (evalBoolDist ρ (resolveMeta σ "body") p)
    rw [evalBoolDist_update_unused ρ "k" (fun _ => false) _ hsc,
        evalBoolDist_update_unused ρ "k" (fun _ => true) _ hsc]
    exact BoolDist.avg_self _
  · simp only [evalSideCond, Bool.not_eq_true'] at hsc
    change BoolDist.equiv
      (BoolDist.avg (evalBoolDist (updateEnv ρ "k" (fun _ => false)) (resolveMeta σ "body") p)
                    (evalBoolDist (updateEnv ρ "k" (fun _ => true)) (resolveMeta σ "body") p))
      (evalBoolDist ρ (resolveMeta σ "body") p)
    rw [evalBoolDist_update_unused ρ "k" (fun _ => false) _ hsc,
        evalBoolDist_update_unused ρ "k" (fun _ => true) _ hsc]
    exact BoolDist.avg_self _
  · rw [updateEnv_comm ρ "x" "y" (fun _ => false) (fun _ => false) (by decide),
        updateEnv_comm ρ "x" "y" (fun _ => false) (fun _ => true) (by decide),
        updateEnv_comm ρ "x" "y" (fun _ => true) (fun _ => false) (by decide),
        updateEnv_comm ρ "x" "y" (fun _ => true) (fun _ => true) (by decide)]
    exact BoolDist.avg_comm _ _ _ _
  · simp only [evalSideCond, Bool.not_eq_true'] at hsc
    change BoolDist.equiv
      (BoolDist.avg (evalBoolDist (updateEnv ρ "x" (fun _ => false)) (resolveMeta σ "body") p)
                    (evalBoolDist (updateEnv ρ "x" (fun _ => true)) (resolveMeta σ "body") p))
      (evalBoolDist ρ (resolveMeta σ "body") p)
    rw [evalBoolDist_update_unused ρ "x" (fun _ => false) _ hsc,
        evalBoolDist_update_unused ρ "x" (fun _ => true) _ hsc]
    exact BoolDist.avg_self _
  · simp only [evalSideCond, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsc
    have hk : resolveMeta σ "k" = .var "k" := hsc.1
    have hnf : hasFreeVar "k" (resolveMeta σ "m") = false := hsc.2
    change BoolDist.equiv
      (BoolDist.avg (BoolDist.bXor (evalBoolDist (updateEnv ρ "k" (fun _ => false)) (resolveMeta σ "m") p)
                      (evalBoolDist (updateEnv ρ "k" (fun _ => false)) (resolveMeta σ "k") p))
                    (BoolDist.bXor (evalBoolDist (updateEnv ρ "k" (fun _ => true)) (resolveMeta σ "m") p)
                      (evalBoolDist (updateEnv ρ "k" (fun _ => true)) (resolveMeta σ "k") p)))
      (BoolDist.avg (evalBoolDist (updateEnv ρ "k" (fun _ => false)) (resolveMeta σ "k") p)
                    (evalBoolDist (updateEnv ρ "k" (fun _ => true)) (resolveMeta σ "k") p))
    rw [hk, evalBoolDist_update_unused ρ "k" (fun _ => false) _ hnf,
        evalBoolDist_update_unused ρ "k" (fun _ => true) _ hnf]
    simp only [evalBoolDist, updateEnv, beq_self_eq_true, ↓reduceIte]
    exact BoolDist.avg_otp_left _
  · simp only [evalSideCond, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsc
    have hk : resolveMeta σ "k" = .var "k" := hsc.1
    have hnf : hasFreeVar "k" (resolveMeta σ "m") = false := hsc.2
    change BoolDist.equiv
      (BoolDist.avg (BoolDist.bXor (evalBoolDist (updateEnv ρ "k" (fun _ => false)) (resolveMeta σ "m") p)
                      (evalBoolDist (updateEnv ρ "k" (fun _ => false)) (resolveMeta σ "k") p))
                    (BoolDist.bXor (evalBoolDist (updateEnv ρ "k" (fun _ => true)) (resolveMeta σ "m") p)
                      (evalBoolDist (updateEnv ρ "k" (fun _ => true)) (resolveMeta σ "k") p)))
      (BoolDist.avg (evalBoolDist (updateEnv ρ "k" (fun _ => false)) (resolveMeta σ "k") p)
                    (evalBoolDist (updateEnv ρ "k" (fun _ => true)) (resolveMeta σ "k") p))
    rw [hk, evalBoolDist_update_unused ρ "k" (fun _ => false) _ hnf,
        evalBoolDist_update_unused ρ "k" (fun _ => true) _ hnf]
    simp only [evalBoolDist, updateEnv, beq_self_eq_true, ↓reduceIte]
    exact BoolDist.avg_otp_left _
  · simp only [evalSideCond, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsc
    have hk : resolveMeta σ "k" = .var "k" := hsc.1
    have hunit : resolveMeta σ "m" = .const .one := by
      cases hm : resolveMeta σ "m" <;> rw [hm] at hsc <;> try cases hsc.2.2
      rename_i c
      cases c <;> try cases hsc.2.2
      rfl
    change BoolDist.equiv
      (BoolDist.avg (BoolDist.bAnd (evalBoolDist (updateEnv ρ "k" (fun _ => false)) (resolveMeta σ "m") p)
                      (evalBoolDist (updateEnv ρ "k" (fun _ => false)) (resolveMeta σ "k") p))
                    (BoolDist.bAnd (evalBoolDist (updateEnv ρ "k" (fun _ => true)) (resolveMeta σ "m") p)
                      (evalBoolDist (updateEnv ρ "k" (fun _ => true)) (resolveMeta σ "k") p)))
      (BoolDist.avg (evalBoolDist (updateEnv ρ "k" (fun _ => false)) (resolveMeta σ "k") p)
                    (evalBoolDist (updateEnv ρ "k" (fun _ => true)) (resolveMeta σ "k") p))
    rw [hk, hunit]
    simp only [evalBoolDist, evalConstVec, updateEnv, beq_self_eq_true, ↓reduceIte]
    exact BoolDist.avg_congr (BoolDist.bAnd_one_left _) (BoolDist.bAnd_one_left _)

private theorem boolDist_valid_s34 : ∀ r ∈ rules_s34, GuardedRuleValid boolDistCongruence r := by
  intro r hr
  simp only [rules_s34, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro σ hsc ρ p
    simp only [boolDistCongruence, VecDist.equiv, substExpr, substExprList, evalBoolDist,
               evalBoolDistList, evalUnOpBoolDist, evalBinOpBoolDist, evalAppVec, evalAppBoolDist,
               evalConstVec]
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.bXor_assoc _ _ _
  · exact BoolDist.bXor_zero_left _
  · exact BoolDist.bXor_zero_right _
  · exact BoolDist.bXor_comm _ _
  · -- rw_aead_enc_dec_roundtrip: aead_dec(k, n, ad, aead_enc(k, n, ad, m)) = m
    have hmatch : ∀ r : List Nat,
        BoolDist.equiv (evalBoolDist ρ (resolveMeta σ "ad") r)
                       (evalBoolDist ρ (resolveMeta σ "ad") r) :=
      fun _ => BoolDist.equiv_refl _
    simp only [show ("aead_dec" == "aead_enc") = false from rfl,
               show ("aead_dec" == "aead_dec") = true from rfl,
               show ("aead_enc" == "aead_enc") = true from rfl,
               Bool.false_eq_true, ↓reduceIte]
    change BoolDist.equiv
      ((@ite _ (∀ r : List Nat, BoolDist.equiv (evalBoolDist ρ (resolveMeta σ "ad") r)
                                               (evalBoolDist ρ (resolveMeta σ "ad") r))
        (Classical.propDecidable _)
        (fun r => evalBoolDist ρ (resolveMeta σ "m") r)
        (fun _ => BoolDist.ofBool false)) p)
      (evalBoolDist ρ (resolveMeta σ "m") p)
    rw [if_pos hmatch]
    exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.bXor_assoc _ _ _
  · exact BoolDist.bXor_zero_left _
  · exact BoolDist.bXor_zero_right _
  · -- rw_aead_aad_mismatch_reject: distinctConstMeta ad1 ad2 => aead_dec returns bot (false)
    simp only [evalSideCond, Bool.and_eq_true] at hsc
    have hne := distinctConstMeta_not_equiv (ρ := ρ) hsc.1
    simp only [show ("aead_dec" == "aead_enc") = false from rfl,
               show ("aead_dec" == "aead_dec") = true from rfl,
               show ("aead_enc" == "aead_enc") = true from rfl,
               Bool.false_eq_true, ↓reduceIte]
    change BoolDist.equiv
      ((@ite _ (∀ r : List Nat, BoolDist.equiv (evalBoolDist ρ (resolveMeta σ "ad2") r)
                                               (evalBoolDist ρ (resolveMeta σ "ad1") r))
        (Classical.propDecidable _)
        (fun r => evalBoolDist ρ (resolveMeta σ "m") r)
        (fun _ => BoolDist.ofBool false)) p)
      (BoolDist.ofBool false)
    rw [if_neg hne]
    exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _

private theorem boolDist_valid_p6_mba : ∀ r ∈ rules_p6_mba, GuardedRuleValid boolDistCongruence r := by
  intro r hr
  simp only [rules_p6_mba, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro σ hsc ρ p
    simp only [boolDistCongruence, VecDist.equiv, substExpr, substExprList, evalBoolDist,
               evalBoolDistList, evalUnOpBoolDist, evalBinOpBoolDist, evalAppVec, evalAppBoolDist,
               evalConstVec]
  · simp only [evalSideCond, Bool.and_eq_true, Bool.not_eq_true'] at hsc
    exact pm_mba_2 (evalBoolDist_pure_pointMass _ ρ hsc.1 p) (evalBoolDist_pure_pointMass _ ρ hsc.2 p)
  · simp only [evalSideCond, Bool.and_eq_true, Bool.not_eq_true'] at hsc
    exact BoolDist.equiv_symm (pm_mba_2 (evalBoolDist_pure_pointMass _ ρ hsc.1 p) (evalBoolDist_pure_pointMass _ ρ hsc.2 p))
  · simp only [evalSideCond, Bool.and_eq_true, Bool.not_eq_true'] at hsc
    exact pm_mba_or (evalBoolDist_pure_pointMass _ ρ hsc.1 p) (evalBoolDist_pure_pointMass _ ρ hsc.2 p)
  · simp only [evalSideCond, Bool.and_eq_true, Bool.not_eq_true'] at hsc
    exact pm_mba_xor_or_and (evalBoolDist_pure_pointMass _ ρ hsc.1 p) (evalBoolDist_pure_pointMass _ ρ hsc.2 p)
  · simp only [evalSideCond, Bool.and_eq_true, Bool.not_eq_true'] at hsc
    exact pm_mba_sub_andnot (evalBoolDist_pure_pointMass _ ρ hsc.1 p) (evalBoolDist_pure_pointMass _ ρ hsc.2 p)
  · exact BoolDist.equiv_symm (BoolDist.equiv_trans (BoolDist.bXor_one_right _) (BoolDist.bNot_inv _))
  · exact BoolDist.equiv_symm (BoolDist.bXor_one_right _)
  · exact pm_add_not_cancel (evalBoolDist_pure_pointMass _ ρ (by simpa [evalSideCond, resolveMeta] using hsc) p)
  · simp only [evalSideCond, Bool.and_eq_true, Bool.not_eq_true'] at hsc
    exact pm_mba_and_or_sum (evalBoolDist_pure_pointMass _ ρ hsc.1 p) (evalBoolDist_pure_pointMass _ ρ hsc.2 p)
  · simp only [evalSideCond, Bool.and_eq_true, Bool.not_eq_true'] at hsc
    exact pm_mba_2 (evalBoolDist_pure_pointMass _ ρ hsc.1 p) (evalBoolDist_pure_pointMass _ ρ hsc.2 p)
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _

private theorem boolDist_valid_p6_rest : ∀ r ∈ rules_p6_rest, GuardedRuleValid boolDistCongruence r := by
  intro r hr
  simp only [rules_p6_rest, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro σ hsc ρ p
    simp only [boolDistCongruence, VecDist.equiv, substExpr, substExprList, evalBoolDist,
               evalBoolDistList, evalUnOpBoolDist, evalBinOpBoolDist, evalAppVec, evalAppBoolDist,
               evalConstVec]
  · simp only [evalSideCond, Bool.and_eq_true] at hsc
    change BoolDist.equiv (evalBoolDist ρ (resolveMeta σ "s1") p) (evalBoolDist ρ (resolveMeta σ "s2") p)
    rw [isFreshFrame_eval_false hsc.1 p, isFreshFrame_eval_false hsc.2 p]
    exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · simp only [evalSideCond, Bool.and_eq_true, Bool.not_eq_true'] at hsc
    change BoolDist.equiv
      (BoolDist.mix (evalBoolDist ρ (resolveMeta σ "r") p)
        (evalBoolDist (updateEnv ρ "x" (fun _ => false)) (resolveMeta σ "b") p)
        (evalBoolDist (updateEnv ρ "x" (fun _ => true)) (resolveMeta σ "b") p))
      (BoolDist.mix (evalBoolDist ρ (resolveMeta σ "r") p)
        (evalBoolDist (updateEnv ρ "y" (fun _ => false)) (resolveMeta σ "b") p)
        (evalBoolDist (updateEnv ρ "y" (fun _ => true)) (resolveMeta σ "b") p))
    rw [evalBoolDist_update_unused ρ "x" (fun _ => false) _ hsc.1,
        evalBoolDist_update_unused ρ "x" (fun _ => true) _ hsc.1,
        evalBoolDist_update_unused ρ "y" (fun _ => false) _ hsc.2,
        evalBoolDist_update_unused ρ "y" (fun _ => true) _ hsc.2]
    exact BoolDist.equiv_refl _
  · simp only [evalSideCond, Bool.and_eq_true, Bool.not_eq_true'] at hsc
    change BoolDist.equiv
      (BoolDist.mix (evalBoolDist ρ (resolveMeta σ "r") p)
        (evalBoolDist (updateEnv ρ "x" (fun _ => false)) (resolveMeta σ "b") p)
        (evalBoolDist (updateEnv ρ "x" (fun _ => true)) (resolveMeta σ "b") p))
      (evalBoolDist ρ (resolveMeta σ "b") p)
    rw [evalBoolDist_update_unused ρ "x" (fun _ => false) _ hsc.1,
        evalBoolDist_update_unused ρ "x" (fun _ => true) _ hsc.1]
    exact BoolDist.mix_const _ _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · simp only [evalSideCond, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsc
    have hiv : resolveMeta σ "iv" = .var "iv" := hsc.1
    have hnm : hasFreeVar "iv" (resolveMeta σ "m") = false := hsc.2.2
    change BoolDist.equiv
      (BoolDist.avg (BoolDist.bXor (evalBoolDist (updateEnv ρ "iv" (fun _ => false)) (resolveMeta σ "m") p)
                      (evalBoolDist (updateEnv ρ "iv" (fun _ => false)) (resolveMeta σ "iv") p))
                    (BoolDist.bXor (evalBoolDist (updateEnv ρ "iv" (fun _ => true)) (resolveMeta σ "m") p)
                      (evalBoolDist (updateEnv ρ "iv" (fun _ => true)) (resolveMeta σ "iv") p)))
      (BoolDist.avg (evalBoolDist (updateEnv ρ "iv" (fun _ => false)) (resolveMeta σ "iv") p)
                    (evalBoolDist (updateEnv ρ "iv" (fun _ => true)) (resolveMeta σ "iv") p))
    rw [hiv, evalBoolDist_update_unused ρ "iv" (fun _ => false) _ hnm,
        evalBoolDist_update_unused ρ "iv" (fun _ => true) _ hnm]
    simp only [evalBoolDist, updateEnv, beq_self_eq_true, ↓reduceIte]
    exact BoolDist.avg_otp_left _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_symm (BoolDist.bAnd_zero_right _)
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _
  · exact BoolDist.equiv_refl _

private theorem boolDist_guarded_valid : GuardedCanonicalTableValid boolDistCongruence := by
  intro r hr
  simp only [canonicalRuleTable, List.mem_append] at hr
  rcases hr with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · exact boolDist_valid_s1 r h
  · exact boolDist_valid_4a r h
  · exact boolDist_valid_4b_bv r h
  · exact boolDist_valid_4b_mod r h
  · exact boolDist_valid_4b_com r h
  · exact boolDist_valid_s2 r h
  · exact boolDist_valid_s34 r h
  · exact boolDist_valid_p6_mba r h
  · exact boolDist_valid_p6_rest r h

/-- **Explicit Non-Vacuity / Non-Collapse Witness Theorem (`R2-LEAN-01`):**
    There exists a concrete `CryptoCongruence` (`boolDistCongruence`) validating all
    153 guarded rules in `canonicalRuleTable` that strictly distinguishes `0` from `1`
    (both `.const .zero` vs `.const .one` and `.const (.nat 0)` vs `.const (.nat 1)`).
    Consequently, `GuardedCanonicalTableValid` CANNOT collapse arbitrary expressions. -/
theorem guardedCanonicalTableValid_non_trivial :
    ∃ E : CryptoCongruence,
      ¬ E.equiv (.const .zero) (.const .one) ∧
      ¬ E.equiv (.const (.nat 0)) (.const (.nat 1)) ∧
      GuardedCanonicalTableValid E := by
  refine ⟨boolDistCongruence, ?_, ?_, boolDist_guarded_valid⟩
  · intro h
    have h0 := h (fun _ _ => false) []
    cases h0
  · intro h
    have h0 := h (fun _ _ => false) []
    cases h0

end CryptoExpr

end ProofOven.Kernel
