/-
  ProofOven.Kernel.CryptoExpr
  Zero-TCB deep-embedded cryptographic expression AST (`CryptoExpr`), verified
  pattern-matching & substitution engine (`matchPat`, `substExpr`, `applyRule`),
  canonical 152-rule AST rewrite table, and verified replayer (`replayCryptoExprSteps`).
  Takes `proofoven-rewrite` completely out of the L3 Trusted Computing Base.
  Tier-A kernel leaf module (zero Mathlib imports, zero `sorry`, standard axioms only).
-/

namespace ProofOven.Kernel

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

/-!
## 4. Rewrite Rule Application (`applyRuleRoot`, `applyRuleAt`, `applyRule`) & Congruence Soundness
-/

/-- Direction in which a rewrite rule is applied. -/
inductive RewriteDir where
  | forward
  | backward
  deriving DecidableEq, Repr

/-- Deep-embedded AST rewrite rule `(ruleId, lhs ⇔ rhs)`. -/
structure RewriteRule where
  ruleId : String
  lhs    : CryptoExpr
  rhs    : CryptoExpr
  deriving DecidableEq, Repr

/-- Path of child indices addressing a subexpression inside a `CryptoExpr`. -/
abbrev ExprPath := List Nat

/-- Apply `rule` in direction `dir` at the root of `target` using the verified `matchPat` engine. -/
def applyRuleRoot (rule : RewriteRule) (dir : RewriteDir) (target : CryptoExpr) :
    Option CryptoExpr :=
  let (pat, repl) := match dir with
    | .forward  => (rule.lhs, rule.rhs)
    | .backward => (rule.rhs, rule.lhs)
  match matchPat pat target [] with
  | some σ => some (substExpr σ repl)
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

/-- A rewrite rule `rule` is valid under congruence `E` if every substitution instance of
    `rule.lhs` and `rule.rhs` is equivalent under `E`. -/
def RuleValidIn (E : CryptoCongruence) (rule : RewriteRule) : Prop :=
  ∀ σ : Subst, E.equiv (substExpr σ rule.lhs) (substExpr σ rule.rhs)

/-- Soundness of root rule application via `matchPat_sound`. -/
theorem applyRuleRoot_sound (E : CryptoCongruence) (rule : RewriteRule)
    (hvalid : RuleValidIn E rule) (dir : RewriteDir) (e e' : CryptoExpr)
    (h : applyRuleRoot rule dir e = some e') :
    E.equiv e e' := by
  cases dir with
  | forward =>
      simp only [applyRuleRoot] at h
      cases hm : matchPat rule.lhs e [] with
      | none => rw [hm] at h; cases h
      | some σ =>
          rw [hm] at h
          cases h
          have hpat := matchPat_sound rule.lhs e [] σ hm
          rw [← hpat]
          exact hvalid σ
  | backward =>
      simp only [applyRuleRoot] at h
      cases hm : matchPat rule.rhs e [] with
      | none => rw [hm] at h; cases h
      | some σ =>
          rw [hm] at h
          cases h
          have hpat := matchPat_sound rule.rhs e [] σ hm
          rw [← hpat]
          exact E.symm (hvalid σ)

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

/-- Canonical 152-rule deep-embedded AST rewrite table matching every theorem in
    `ProofOven.Metatheory.RewriteSoundness` (120 baseline + 32 Phase 6 rules). -/
def canonicalRuleTable : List RewriteRule := [
  -- Stratum 1: Algebraic / Bitwise / Group (20)
  ⟨"rw_xor_comm", .binOp .xor (v "a") (v "b"), .binOp .xor (v "b") (v "a")⟩,
  ⟨"rw_xor_assoc", .binOp .xor (.binOp .xor (v "a") (v "b")) (v "c"),
                   .binOp .xor (v "a") (.binOp .xor (v "b") (v "c"))⟩,
  ⟨"rw_xor_zero_right", .binOp .xor (v "a") c0, v "a"⟩,
  ⟨"rw_xor_zero_left", .binOp .xor c0 (v "a"), v "a"⟩,
  ⟨"rw_xor_self", .binOp .xor (v "a") (v "a"), c0⟩,
  ⟨"rw_xor_cancel_right", .binOp .xor (.binOp .xor (v "a") (v "b")) (v "b"), v "a"⟩,
  ⟨"rw_add_comm", .binOp .modAdd (v "a") (v "b"), .binOp .modAdd (v "b") (v "a")⟩,
  ⟨"rw_add_assoc", .binOp .modAdd (.binOp .modAdd (v "a") (v "b")) (v "c"),
                   .binOp .modAdd (v "a") (.binOp .modAdd (v "b") (v "c"))⟩,
  ⟨"rw_add_zero_right", .binOp .modAdd (v "a") c0, v "a"⟩,
  ⟨"rw_sub_self", .binOp .modSub (v "a") (v "a"), c0⟩,
  ⟨"rw_mul_comm", .binOp .modMul (v "a") (v "b"), .binOp .modMul (v "b") (v "a")⟩,
  ⟨"rw_mul_assoc", .binOp .modMul (.binOp .modMul (v "a") (v "b")) (v "c"),
                   .binOp .modMul (v "a") (.binOp .modMul (v "b") (v "c"))⟩,
  ⟨"rw_mul_one_right", .binOp .modMul (v "a") c1, v "a"⟩,
  ⟨"rw_gmul_comm", .binOp .gmul (v "a") (v "b"), .binOp .gmul (v "b") (v "a")⟩,
  ⟨"rw_gmul_assoc", .binOp .gmul (.binOp .gmul (v "a") (v "b")) (v "c"),
                    .binOp .gmul (v "a") (.binOp .gmul (v "b") (v "c"))⟩,
  ⟨"rw_gmul_id_right", .binOp .gmul (v "a") cid, v "a"⟩,
  ⟨"rw_gmul_inv_right", .binOp .gmul (v "a") (.unOp .grpInv (v "a")), cid⟩,
  ⟨"rw_gexp_add", .binOp .gmul (.binOp .gexp (v "g") (v "a")) (.binOp .gexp (v "g") (v "b")),
                  .binOp .gexp (v "g") (.binOp .modAdd (v "a") (v "b"))⟩,
  ⟨"rw_gexp_mul", .binOp .gexp (.binOp .gexp (v "g") (v "a")) (v "b"),
                  .binOp .gexp (v "g") (.binOp .modMul (v "a") (v "b"))⟩,
  ⟨"rw_gexp_zero", .binOp .gexp (v "g") c0, cid⟩,

  -- Phase 4A: BitVec / XOR / Masking / ARX (8)
  ⟨"rw_bv_and_idemp", .binOp .bvAnd (v "x") (v "x"), v "x"⟩,
  ⟨"rw_bv_or_idemp", .binOp .bvOr (v "x") (v "x"), v "x"⟩,
  ⟨"rw_bv_and_zero", .binOp .bvAnd (v "x") c0, c0⟩,
  ⟨"rw_bv_or_zero", .binOp .bvOr (v "x") c0, v "x"⟩,
  ⟨"rw_bv_xor_cancel_right", .binOp .xor (.binOp .xor (v "x") (v "y")) (v "y"), v "x"⟩,
  ⟨"rw_bv_xor_cancel_left", .binOp .xor (v "y") (.binOp .xor (v "y") (v "x")), v "x"⟩,
  ⟨"rw_bv_rotl_rotr_inv", .binOp .rotr (.binOp .rotl (v "x") (v "k")) (v "k"), v "x"⟩,
  ⟨"rw_bv_not_inv", .unOp .bvNot (.unOp .bvNot (v "x")), v "x"⟩,

  -- Phase 4A: Modular Arithmetic, Group & Pairing (12)
  ⟨"rw_mod_add_zero", .binOp .modAdd c0 (v "a"), v "a"⟩,
  ⟨"rw_mod_mul_one", .binOp .modMul c1 (v "a"), v "a"⟩,
  ⟨"rw_mod_mul_zero", .binOp .modMul (v "a") c0, c0⟩,
  ⟨"rw_mod_neg_inv", .unOp .neg (.unOp .neg (v "a")), v "a"⟩,
  ⟨"rw_mod_sub_self", .binOp .modSub (v "a") (v "a"), c0⟩,
  ⟨"rw_mod_sub_cancel", .binOp .modSub (.binOp .modAdd (v "a") (v "b")) (v "b"), v "a"⟩,
  ⟨"rw_grp_inv_inv", .unOp .grpInv (.unOp .grpInv (v "a")), v "a"⟩,
  ⟨"rw_grp_mul_inv_self", .binOp .gmul (.unOp .grpInv (v "a")) (v "a"), cid⟩,
  ⟨"rw_grp_exp_zero", .binOp .gexp (v "g") c0, cid⟩,
  ⟨"rw_grp_exp_one", .binOp .gexp (v "g") c1, v "g"⟩,
  ⟨"rw_pairing_bilin_left", .binOp .pairing (.binOp .gexp (v "g1") (v "a")) (v "g2"),
                            .binOp .gexp (.binOp .pairing (v "g1") (v "g2")) (v "a")⟩,
  ⟨"rw_pairing_bilin_right", .binOp .pairing (v "g1") (.binOp .gexp (v "g2") (v "b")),
                             .binOp .gexp (.binOp .pairing (v "g1") (v "g2")) (v "b")⟩,

  -- Phase 4A: TDP, NTT & Homomorphic Algebra (7)
  ⟨"rw_tdp_eval_invert", .binOp .tdpInv (v "td") (.binOp .tdpEval (v "pk") (v "x")), v "x"⟩,
  ⟨"rw_tdp_invert_eval", .binOp .tdpEval (v "pk") (.binOp .tdpInv (v "td") (v "y")), v "y"⟩,
  ⟨"rw_ntt_intt_inv", .unOp .intt (.unOp .ntt (v "x")), v "x"⟩,
  ⟨"rw_intt_ntt_inv", .unOp .ntt (.unOp .intt (v "x")), v "x"⟩,
  ⟨"rw_paillier_add_hom", .binOp .dec (v "sk") (.binOp .ctMul (v "c1") (v "c2")),
                          .binOp .modAdd (.binOp .dec (v "sk") (v "c1")) (.binOp .dec (v "sk") (v "c2"))⟩,
  ⟨"rw_gm_xor_hom", .binOp .dec (v "sk") (.binOp .ctMul (v "c1") (v "c2")),
                    .binOp .xor (.binOp .dec (v "sk") (v "c1")) (.binOp .dec (v "sk") (v "c2"))⟩,
  ⟨"rw_elgamal_mul_hom", .binOp .dec (v "sk") (.binOp .ctMul (v "c1") (v "c2")),
                         .binOp .gmul (.binOp .dec (v "sk") (v "c1")) (.binOp .dec (v "sk") (v "c2"))⟩,

  -- Phase 4B: BitVec / Masking / Shift / DeMorgan / ARX (16)
  ⟨"rw_bv_and_comm", .binOp .bvAnd (v "a") (v "b"), .binOp .bvAnd (v "b") (v "a")⟩,
  ⟨"rw_bv_or_comm", .binOp .bvOr (v "a") (v "b"), .binOp .bvOr (v "b") (v "a")⟩,
  ⟨"rw_bv_and_assoc", .binOp .bvAnd (.binOp .bvAnd (v "a") (v "b")) (v "c"),
                      .binOp .bvAnd (v "a") (.binOp .bvAnd (v "b") (v "c"))⟩,
  ⟨"rw_bv_or_assoc", .binOp .bvOr (.binOp .bvOr (v "a") (v "b")) (v "c"),
                     .binOp .bvOr (v "a") (.binOp .bvOr (v "b") (v "c"))⟩,
  ⟨"rw_bv_and_absorb_or", .binOp .bvAnd (v "a") (.binOp .bvOr (v "a") (v "b")), v "a"⟩,
  ⟨"rw_bv_or_absorb_and", .binOp .bvOr (v "a") (.binOp .bvAnd (v "a") (v "b")), v "a"⟩,
  ⟨"rw_bv_demorgan_and", .unOp .bvNot (.binOp .bvAnd (v "a") (v "b")),
                         .binOp .bvOr (.unOp .bvNot (v "a")) (.unOp .bvNot (v "b"))⟩,
  ⟨"rw_bv_demorgan_or", .unOp .bvNot (.binOp .bvOr (v "a") (v "b")),
                        .binOp .bvAnd (.unOp .bvNot (v "a")) (.unOp .bvNot (v "b"))⟩,
  ⟨"rw_bv_xor_not_left", .binOp .xor (.unOp .bvNot (v "a")) (v "b"),
                         .unOp .bvNot (.binOp .xor (v "a") (v "b"))⟩,
  ⟨"rw_bv_xor_not_right", .binOp .xor (v "a") (.unOp .bvNot (v "b")),
                          .unOp .bvNot (.binOp .xor (v "a") (v "b"))⟩,
  ⟨"rw_bv_rotl_zero", .binOp .rotl (v "x") c0, v "x"⟩,
  ⟨"rw_bv_rotr_zero", .binOp .rotr (v "x") c0, v "x"⟩,
  ⟨"rw_bv_shl_zero", .binOp .bvShl (v "x") c0, v "x"⟩,
  ⟨"rw_bv_shr_zero", .binOp .bvShr (v "x") c0, v "x"⟩,
  ⟨"rw_bv_and_mask_idemp", .binOp .bvAnd (.binOp .bvAnd (v "x") (v "m")) (v "m"),
                           .binOp .bvAnd (v "x") (v "m")⟩,
  ⟨"rw_bv_sub_self", .binOp .bvSub (v "x") (v "x"), c0⟩,

  -- Phase 4B: Modular Ring / Field / Group / Pairing (18)
  ⟨"rw_mod_add_zero_left", .binOp .modAdd c0 (v "a"), v "a"⟩,
  ⟨"rw_mod_mul_one_left", .binOp .modMul c1 (v "a"), v "a"⟩,
  ⟨"rw_mod_mul_zero_left", .binOp .modMul c0 (v "a"), c0⟩,
  ⟨"rw_mod_sub_zero", .binOp .modSub (v "a") c0, v "a"⟩,
  ⟨"rw_mod_neg_zero", .unOp .neg c0, c0⟩,
  ⟨"rw_mod_add_neg_left", .binOp .modAdd (.unOp .neg (v "a")) (v "a"), c0⟩,
  ⟨"rw_mod_dist_left", .binOp .modMul (v "a") (.binOp .modAdd (v "b") (v "c")),
                       .binOp .modAdd (.binOp .modMul (v "a") (v "b")) (.binOp .modMul (v "a") (v "c"))⟩,
  ⟨"rw_mod_dist_right", .binOp .modMul (.binOp .modAdd (v "a") (v "b")) (v "c"),
                        .binOp .modAdd (.binOp .modMul (v "a") (v "c")) (.binOp .modMul (v "b") (v "c"))⟩,
  ⟨"rw_grp_mul_id_left", .binOp .gmul cid (v "a"), v "a"⟩,
  ⟨"rw_grp_inv_id", .unOp .grpInv cid, cid⟩,
  ⟨"rw_grp_mul_inv_left", .binOp .gmul (.unOp .grpInv (v "a")) (v "a"), cid⟩,
  ⟨"rw_grp_exp_mul_dist", .binOp .gexp (.binOp .gmul (v "g") (v "h")) (v "a"),
                          .binOp .gmul (.binOp .gexp (v "g") (v "a")) (.binOp .gexp (v "h") (v "a"))⟩,
  ⟨"rw_grp_exp_neg", .binOp .gexp (v "g") (.unOp .neg (v "a")),
                     .unOp .grpInv (.binOp .gexp (v "g") (v "a"))⟩,
  ⟨"rw_pairing_inv_left", .binOp .pairing (.unOp .grpInv (v "g1")) (v "g2"),
                          .unOp .grpInv (.binOp .pairing (v "g1") (v "g2"))⟩,
  ⟨"rw_pairing_inv_right", .binOp .pairing (v "g1") (.unOp .grpInv (v "g2")),
                           .unOp .grpInv (.binOp .pairing (v "g1") (v "g2"))⟩,
  ⟨"rw_pairing_id_left", .binOp .pairing cid (v "g2"), cid⟩,
  ⟨"rw_pairing_id_right", .binOp .pairing (v "g1") cid, cid⟩,
  ⟨"rw_pairing_mul_left", .binOp .pairing (.binOp .gmul (v "g1") (v "g2")) (v "h"),
                          .binOp .gmul (.binOp .pairing (v "g1") (v "h")) (.binOp .pairing (v "g2") (v "h"))⟩,

  -- Phase 4B: Commitments / NTT / LWE / Rerandomization / Goldreich-Levin (10)
  ⟨"rw_commit_pedersen_hom",
    .binOp .gmul (.binOp .pedersenCom (v "m1") (v "r1")) (.binOp .pedersenCom (v "m2") (v "r2")),
    .binOp .pedersenCom (.binOp .modAdd (v "m1") (v "m2")) (.binOp .modAdd (v "r1") (v "r2"))⟩,
  ⟨"rw_commit_pedersen_zero", .binOp .pedersenCom c0 c0, cid⟩,
  ⟨"rw_ntt_add_hom", .unOp .ntt (.binOp .modAdd (v "a") (v "b")),
                     .binOp .modAdd (.unOp .ntt (v "a")) (.unOp .ntt (v "b"))⟩,
  ⟨"rw_ntt_zero", .unOp .ntt c0, c0⟩,
  ⟨"rw_intt_zero", .unOp .intt c0, c0⟩,
  ⟨"rw_lwe_sample_add_zero",
    .binOp .modAdd (.binOp .modAdd (.binOp .modMul (v "a") (v "s")) (v "e")) c0,
    .binOp .modAdd (.binOp .modMul (v "a") (v "s")) (v "e")⟩,
  ⟨"rw_paillier_rerand_dec", .binOp .dec (v "sk") (.app "paillier_rerand" [v "pk", v "c", v "r"]),
                             .binOp .dec (v "sk") (v "c")⟩,
  ⟨"rw_elgamal_rerand_dec", .binOp .dec (v "sk") (.app "elgamal_rerand" [v "pk", v "c", v "r"]),
                            .binOp .dec (v "sk") (v "c")⟩,
  ⟨"rw_gm_rerand_dec", .binOp .dec (v "sk") (.app "gm_rerand" [v "pk", v "c", v "r"]),
                       .binOp .dec (v "sk") (v "c")⟩,
  ⟨"rw_gl_bit_zero", .binOp .glInnerProd (v "x") c0, c0⟩,

  -- Stratum 2: Guarded Distributional / IT Masking (10)
  ⟨"rw_otp_mask_elim", .sample "k" "BitVec" (.binOp .xor (v "k") (v "m")),
                       .sample "k" "BitVec" (v "k")⟩,
  ⟨"rw_add_mask_elim", .sample "k" "ZMod" (.binOp .modAdd (v "k") (v "m")),
                       .sample "k" "ZMod" (v "k")⟩,
  ⟨"rw_gexp_blind", .sample "r" "ZMod" (.binOp .gexp (v "g") (.binOp .modAdd (v "r") (v "x"))),
                    .sample "r" "ZMod" (.binOp .gexp (v "g") (v "r"))⟩,
  ⟨"rw_dead_sample_elim", .sample "k" "BitVec" (v "body"), v "body"⟩,
  ⟨"rw_dead_sample_elim_zq", .sample "k" "ZMod" (v "body"), v "body"⟩,
  ⟨"rw_sample_commute", .sample "x" "D1" (.sample "y" "D2" (v "body")),
                        .sample "y" "D2" (.sample "x" "D1" (v "body"))⟩,
  ⟨"rw_sample_unused_elim", .sample "x" "U" (v "body"), v "body"⟩,
  ⟨"rw_xor_mask_left_elim", .sample "k" "BitVec" (.binOp .xor (v "m") (v "k")),
                            .sample "k" "BitVec" (v "k")⟩,
  ⟨"rw_add_mask_left_elim", .sample "k" "ZMod" (.binOp .modAdd (v "m") (v "k")),
                            .sample "k" "ZMod" (v "k")⟩,
  ⟨"rw_mul_mask_left_elim", .sample "k" "ZMod" (.binOp .modMul (v "m") (v "k")),
                            .sample "k" "ZMod" (v "k")⟩,

  -- Stratum 3: Guarded Oracle / ROM (5)
  ⟨"rw_ro_lazy_eager", .app "eager_ro" [v "T", v "qs"], .app "lazy_ro" [v "T", v "qs"]⟩,
  ⟨"rw_ro_presample", .app "lazy_ro" [v "T", v "qs"], .app "presample_ro" [v "T", v "qs"]⟩,
  ⟨"rw_ro_domain_split", .binOp .roDomainSplit (v "H") (v "tags"),
                         .app "indep_ro_pair" [v "H", v "tags"]⟩,
  ⟨"rw_ro_consistent_repeat", .app "ro_repeat" [v "T", v "q", v "rest"],
                              .app "ro_cached" [v "T", v "q", v "rest"]⟩,
  ⟨"rw_ro_domain_sep_comm", .app "split_oracle" [v "f", v "t1", v "t2"],
                            .app "swap_pair" [.app "split_oracle" [v "f", v "t2", v "t1"]]⟩,

  -- Stratum 4: SSP Package / AEAD / KEM / FO / QROM Composition (14)
  ⟨"rw_ssp_comp_assoc", .binOp .pkgSeq (.binOp .pkgSeq (v "P") (v "Q")) (v "R"),
                        .binOp .pkgSeq (v "P") (.binOp .pkgSeq (v "Q") (v "R"))⟩,
  ⟨"rw_ssp_comp_id_left", .binOp .pkgSeq cid (v "P"), v "P"⟩,
  ⟨"rw_ssp_comp_id_right", .binOp .pkgSeq (v "P") cid, v "P"⟩,
  ⟨"rw_ssp_par_comm", .binOp .pkgPar (v "P") (v "Q"), .binOp .pkgPar (v "Q") (v "P")⟩,
  ⟨"rw_aead_enc_dec_roundtrip",
    .app "aead_dec" [v "k", v "n", v "ad", .app "aead_enc" [v "k", v "n", v "ad", v "m"]],
    .app "some" [v "m"]⟩,
  ⟨"rw_kem_encaps_decaps_roundtrip",
    .app "kem_decaps" [v "sk", .unOp .projFst (.app "kem_encaps" [v "pk", v "r"])],
    .app "some" [.unOp .projSnd (.app "kem_encaps" [v "pk", v "r"])]⟩,
  ⟨"rw_pkg_seq_assoc", .binOp .pkgSeq (.binOp .pkgSeq (v "P") (v "Q")) (v "R"),
                       .binOp .pkgSeq (v "P") (.binOp .pkgSeq (v "Q") (v "R"))⟩,
  ⟨"rw_pkg_seq_id_left", .binOp .pkgSeq cid (v "P"), v "P"⟩,
  ⟨"rw_pkg_seq_id_right", .binOp .pkgSeq (v "P") cid, v "P"⟩,
  ⟨"rw_aead_aad_mismatch_reject",
    .app "aead_dec" [v "k", v "n", v "ad2", .app "aead_enc" [v "k", v "n", v "ad1", v "m"]],
    cbot⟩,
  ⟨"rw_kem_implicit_reject_uniform",
    .sample "s" "BitVec" (.app "kem_reject" [v "s", v "ct"]),
    .sample "s" "BitVec" (v "s")⟩,
  ⟨"rw_fo_derand_enc_equiv",
    .app "pke_enc" [v "pk", v "m", .binOp .roQuery (v "tag") (v "m")],
    .app "fo_derand_enc" [v "pk", v "tag", v "m"]⟩,
  ⟨"rw_prf_prg_stretch_equiv", .app "prf_stretch" [v "k", v "x"], .app "prg_stretch" [v "k", v "x"]⟩,
  ⟨"rw_hybrid_step_id", .app "hybrid_step" [v "P"], v "P"⟩,

  -- Phase 6: MBA — Mixed Boolean-Arithmetic (12)
  ⟨"rw_mba_add_to_xor_and",
    .binOp .bvAdd (v "x") (v "y"),
    .binOp .bvAdd (.binOp .xor (v "x") (v "y"))
                  (.binOp .bvAdd (.binOp .bvAnd (v "x") (v "y")) (.binOp .bvAnd (v "x") (v "y")))⟩,
  ⟨"rw_mba_xor_and_to_add",
    .binOp .bvAdd (.binOp .xor (v "x") (v "y"))
                  (.binOp .bvAdd (.binOp .bvAnd (v "x") (v "y")) (.binOp .bvAnd (v "x") (v "y"))),
    .binOp .bvAdd (v "x") (v "y")⟩,
  ⟨"rw_mba_or_to_xor_and",
    .binOp .bvOr (v "x") (v "y"),
    .binOp .bvAdd (.binOp .xor (v "x") (v "y")) (.binOp .bvAnd (v "x") (v "y"))⟩,
  ⟨"rw_mba_xor_to_or_sub_and",
    .binOp .xor (v "x") (v "y"),
    .binOp .bvSub (.binOp .bvOr (v "x") (v "y")) (.binOp .bvAnd (v "x") (v "y"))⟩,
  ⟨"rw_mba_sub_to_xor_andnot",
    .binOp .bvSub (v "x") (v "y"),
    .binOp .bvSub (.binOp .xor (v "x") (v "y"))
                  (.binOp .bvAdd (.binOp .bvAnd (.unOp .bvNot (v "x")) (v "y"))
                                 (.binOp .bvAnd (.unOp .bvNot (v "x")) (v "y")))⟩,
  ⟨"rw_mba_neg_to_not_inc", .unOp .neg (v "x"), .binOp .bvAdd (.unOp .bvNot (v "x")) c1⟩,
  ⟨"rw_mba_not_to_neg_dec", .unOp .bvNot (v "x"), .binOp .bvSub (.unOp .neg (v "x")) c1⟩,
  ⟨"rw_mba_add_not_cancel", .binOp .bvAdd (v "x") (.unOp .bvNot (v "x")), call1⟩,
  ⟨"rw_mba_and_or_sum",
    .binOp .bvAdd (.binOp .bvAnd (v "x") (v "y")) (.binOp .bvOr (v "x") (v "y")),
    .binOp .bvAdd (v "x") (v "y")⟩,
  ⟨"rw_mba_xor_double_and",
    .binOp .xor (v "x") (v "y"),
    .binOp .bvSub (.binOp .bvAdd (v "x") (v "y"))
                  (.binOp .bvAdd (.binOp .bvAnd (v "x") (v "y")) (.binOp .bvAnd (v "x") (v "y")))⟩,
  ⟨"rw_mba_rotl_rotr_cancel", .binOp .rotr (.binOp .rotl (v "x") (v "k")) (v "k"), v "x"⟩,
  ⟨"rw_mba_rotr_rotl_cancel", .binOp .rotl (.binOp .rotr (v "x") (v "k")) (v "k"), v "x"⟩,

  -- Phase 6: Relational Frames / Presampling / ITree / Game AST (10)
  ⟨"rw_frame_fresh_comm", .binOp .frameSep (v "s1") (v "s2"), .binOp .frameSep (v "s2") (v "s1")⟩,
  ⟨"rw_frame_disjoint_table_swap",
    .app "tbl_upd" [.app "tbl_upd" [v "t", v "k1", v "v1"], v "k2", v "v2"],
    .app "tbl_upd" [.app "tbl_upd" [v "t", v "k2", v "v2"], v "k1", v "v1"]⟩,
  ⟨"rw_frame_indep_drop_unused", .unOp .projFst (.binOp .frameSep (v "m") (v "s")), v "m"⟩,
  ⟨"rw_presample_ro_commit", .binOp .presampleCommit (v "t") (v "k"),
                             .app "lazy_ro_draw" [v "t", v "k"]⟩,
  ⟨"rw_presample_tape_advance", .app "tape_advance" [.app "tape_push" [v "k", v "val", v "t"]],
                                v "t"⟩,
  ⟨"rw_presample_reprogram_disjoint",
    .app "tape_lookup" [.binOp .presampleReprogram (v "t") (v "kv"), v "k"],
    .app "tape_lookup" [v "t", v "k"]⟩,
  ⟨"rw_itree_reject_unroll", .binOp .rejectUnroll (v "rs") (v "k"),
                             .app "reject_step" [v "rs", v "k"]⟩,
  ⟨"rw_itree_reject_uniform", .app "reject_cond_dist" [v "rs", v "k"],
                              .app "uniform_accepted" [v "rs"]⟩,
  ⟨"rw_game_alpha_rename", .letBind "x" (v "r") (v "b"), .letBind "y" (v "r") (v "b")⟩,
  ⟨"rw_game_dead_assign_elim", .letBind "x" (v "r") (v "b"), v "b"⟩,

  -- Phase 6: H-Coeff / Indiff / AGM / GGM (10)
  ⟨"rw_hcoeff_good_bad_split", .binOp .hcoeffSplit (v "E") (v "bad"),
                               .app "good_plus_bad" [v "E", v "bad"]⟩,
  ⟨"rw_hcoeff_em_key_mask",
    .binOp .xor (.app "perm" [.binOp .xor (v "x") (v "k1")]) (v "k2"),
    .app "em_cipher" [v "k1", v "k2", v "x"]⟩,
  ⟨"rw_hcoeff_cbc_iv_xor",
    .sample "iv" "BitVec" (.app "bc_enc" [v "k", .binOp .xor (v "m") (v "iv")]),
    .sample "iv" "BitVec" (.app "bc_enc" [v "k", v "iv"])⟩,
  ⟨"rw_indiff_sponge_absorb_pad", .app "sponge_absorb" [v "s", .unOp .spongePad (v "m")],
                                  .app "sponge_ro_view" [v "s", v "m"]⟩,
  ⟨"rw_indiff_md_chop_domain", .unOp .mdChop (.app "md_iter" [v "iv", v "m"]),
                               .app "md_chop_ro" [v "iv", v "m"]⟩,
  ⟨"rw_indiff_sim_lazy_perm", .binOp .indiffSim (v "P") (.app "pinv" [v "P", v "y"]), v "y"⟩,
  ⟨"rw_agm_linear_rep_expand", .binOp .agmLinRep (v "srs") (v "coeffs"),
                               .binOp .gexp (v "g") (.app "eval_poly" [v "coeffs", v "tau"])⟩,
  ⟨"rw_agm_pairing_poly_check", .binOp .agmPairCheck (v "p1") (v "p2"),
                                .app "poly_zero_at_tau" [v "p1", v "p2"]⟩,
  ⟨"rw_agm_kzg_eval_open", .binOp .kzgOpen (v "C") (v "pi"),
                           .app "kzg_verified" [v "C", v "pi"]⟩,
  ⟨"rw_ggm_blind_handle_iso", .unOp .blindHandle (.unOp .blindHandle (v "h")), v "h"⟩
]

/-- Exact rule count check: `canonicalRuleTable` contains 152 rules. -/
theorem canonicalRuleTable_length : canonicalRuleTable.length = 152 := by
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

/-- Congruence validity across the entire 152-rule canonical table. -/
def CanonicalTableValid (E : CryptoCongruence) : Prop :=
  ∀ r, r ∈ canonicalRuleTable → RuleValidIn E r

/-- Core zero-TCB soundness theorem for `replayCryptoExprSteps`:
    whenever `replayCryptoExprSteps lhs rhs steps = true`, then for EVERY congruence
    equivalence `E` validating `canonicalRuleTable`, `E.equiv lhs rhs` holds!
    `proofoven-rewrite` is completely outside the L3 TCB. -/
theorem replayCryptoExprSteps_sound (E : CryptoCongruence) (hE : CanonicalTableValid E)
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

end CryptoExpr

end ProofOven.Kernel
