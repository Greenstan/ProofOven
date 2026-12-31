/-
  ProofOven.Kernel.GameIr
  EasyCrypt-grade deep-embedded Game Intermediate Representation (`GameIr`),
  executable `FinSPMF` denotational semantics on top of `ProofOven.Kernel.PRHL`,
  variable footprints, capture-avoiding renaming/substitution, oracle inlining,
  verified pRHL transformation replayer (`PrhlStep`, `replayPrhlSteps`), and
  syntactic identical-until-bad checker (`isIdenticalUntilBad`).
  Tier-A kernel module (zero Mathlib imports, zero `sorry`, standard axioms only).
-/

import ProofOven.Kernel.PRHL
import ProofOven.Kernel.CryptoExpr

namespace ProofOven.Kernel

/-!
## 1. Domains, `GameStmt` AST, and `GameIr`
-/

/-- Returns `true` iff `s` is empty or contains only Unicode `White_Space` characters
    (matching Rust `str::trim().is_empty()` 1-to-1, closing `R3-BRG-06`). -/
def isBlankStr (s : String) : Bool :=
  isBlankUnicode s

/-- Drop leading Unicode whitespace characters from a character list. -/
def dropLeadingWs : List Char → List Char
  | [] => []
  | c :: cs => if isUnicodeWhitespace c then dropLeadingWs cs else c :: cs

/-- Trim leading and trailing Unicode whitespace, matching Rust `str::trim()` 1-to-1. -/
def trimUnicode (s : String) : String :=
  String.mk (dropLeadingWs (dropLeadingWs s.data).reverse).reverse

/-- Check whether `"$kp$"` occurs anywhere in a character list (`RT3-2-1`). -/
def hasKpTagChars : List Char → Bool
  | [] => false
  | '$' :: 'k' :: 'p' :: '$' :: _ => true
  | _ :: rest => hasKpTagChars rest

/-- Returns `true` iff `s` contains the key-pair provenance tag `"$kp$"` (`RT3-2-1`). -/
def containsKpTag (s : String) : Bool :=
  hasKpTagChars s.data

/-- Canonical keygen function names permitted to define `$kp$`-tagged keys (`RT3-2-1`). -/
def isCanonicalKeygenFn (fn : String) : Bool :=
  fn == "keygen" || fn == "kem_keygen" || fn == "pke_keygen" || fn == "tdp_keygen"

/-- Validate that any `GameStmt.assign` targeting a `"$kp$"`-tagged identifier uses an exact
    canonical role (`pk$kp$<id>` / `sk$kp$<id>` / `td$kp$<id>`) and pure keygen projection (`RT3-2-1`). -/
def validKpAssign (var : String) (expr : CryptoExpr) : Bool :=
  if !containsKpTag var then true
  else
    match expr with
    | .unOp .projFst (.app fn _) =>
        (CryptoExpr.extractCanonicalKeyPairId "pk" var).isSome &&
        isCanonicalKeygenFn fn &&
        !CryptoExpr.hasSample expr
    | .unOp .projSnd (.app fn _) =>
        ((CryptoExpr.extractCanonicalKeyPairId "sk" var).isSome ||
         (CryptoExpr.extractCanonicalKeyPairId "td" var).isSome) &&
        isCanonicalKeygenFn fn &&
        !CryptoExpr.hasSample expr
    | _ => false

/-- Extract the canonical `<id>` if `v` is `pk$kp$<id>`, `sk$kp$<id>`, or `td$kp$<id>`. -/
def kpIdOfVar (v : String) : Option String :=
  match CryptoExpr.extractCanonicalKeyPairId "pk" v with
  | some id => some id
  | none =>
      match CryptoExpr.extractCanonicalKeyPairId "sk" v with
      | some id => some id
      | none => CryptoExpr.extractCanonicalKeyPairId "td" v

/-- Parse a non-empty string of pure ASCII decimal digits (`'0'..'9'`) into a `Nat`. -/
def parseDecimalDigitsAux : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: cs, acc =>
      let n := c.toNat
      if n >= 48 && n <= 57 then
        parseDecimalDigitsAux cs (acc * 10 + (n - 48))
      else none

def parseDecimalNat (s : String) : Option Nat :=
  match s.data with
  | [] => none
  | cs => parseDecimalDigitsAux cs 0

def isAsciiIdentStart (c : Char) : Bool :=
  let n := c.toNat
  (n >= 65 && n <= 90) || (n >= 97 && n <= 122) || n == 95

/-- Returns `true` iff `s` is a valid single identifier `[A-Za-z_][A-Za-z0-9_]*`. -/
def isLoopBoundIdent (s : String) : Bool :=
  match s.data with
  | [] => false
  | c :: cs => isAsciiIdentStart c && cs.all CryptoExpr.isAsciiAlnumOrUnderscore

/-- If `boundExpr` (trimmed) is a symbolic identifier (not a numeric literal), return `some ident`
    so `stmtReads`, `stmtAllVars`, `calleeIsClosed`, and `renameVarInStmt` track it (`RT3-2-2`). -/
def loopBoundVar (boundExpr : String) : Option String :=
  let t := trimUnicode boundExpr
  if isLoopBoundIdent t then some t else none

/-- Validate `GameStmt.loop` `boundExpr` ↔ `boundVal` consistency (`RT3-2-2`):
    `boundExpr` trimmed must be non-empty, and either:
    - a non-negative ASCII decimal literal equal to `boundVal`, OR
    - a single valid symbolic identifier (which cannot be unrolled by `loopUnroll`). -/
def isValidLoopBound (boundExpr : String) (boundVal : Nat) : Bool :=
  let t := trimUnicode boundExpr
  if t.isEmpty then false
  else
    match parseDecimalNat t with
    | some n => n == boundVal
    | none => isLoopBoundIdent t

/-- Sampling domain for cryptographic random variables in `GameIr`. -/
inductive Domain where
  | bits  (n : Nat)
  | fin   (q : Nat)
  | group (name : String) (orderBits : Nat)
  | named (name : String) (card : Nat)
  deriving DecidableEq, Repr

namespace Domain

/-- Domain well-formedness matching Rust `proofoven-certcheck` V2 exactly. -/
def isValid : Domain → Bool
  | .bits n              => decide (n > 0) && decide (n ≤ 1024)
  | .fin q               => decide (q > 0)
  | .group name ordBits  => !isBlankStr name && decide (ordBits > 0) && decide (ordBits ≤ 1024)
  | .named name card     => !isBlankStr name && decide (card > 0)

/-- Bounded positive discrete support size for executable `FinSPMF` evaluation. -/
def sampleSize : Domain → Nat
  | .bits n           => Nat.max 1 (Nat.min (Nat.pow 2 (Nat.min n 4)) 16)
  | .fin q            => Nat.max 1 (Nat.min q 16)
  | .group _ ordBits  => Nat.max 1 (Nat.min (Nat.pow 2 (Nat.min ordBits 4)) 16)
  | .named _ card     => Nat.max 1 (Nat.min card 16)

theorem sampleSize_pos (d : Domain) : 0 < d.sampleSize := by
  cases d <;> exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)

end Domain

/-- Imperative probabilistic game statement AST (EasyCrypt-style pRHL core). -/
inductive GameStmt where
  | assign     (var : String) (expr : CryptoExpr)
  | sample     (var : String) (dom : Domain)
  | ite        (cond : CryptoExpr) (thenStmts elseStmts : List GameStmt)
  | loop       (boundExpr : String) (boundVal : Nat) (idxVar : String) (body : List GameStmt)
  | oracleCall (dst : String) (oracleName : String) (args : List CryptoExpr)
  | advCall    (dst : String) (advId : String) (args : List CryptoExpr)
               (readState writeState : List String)
  | setFlag    (badFlag : String)
  | ret        (expr : CryptoExpr)
  deriving Repr

namespace GameStmt

mutual
  def decEq : (a b : GameStmt) → Decidable (a = b)
    | .assign v₁ e₁, .assign v₂ e₂ =>
        match inferInstanceAs (Decidable (v₁ = v₂)), inferInstanceAs (Decidable (e₁ = e₂)) with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁; subst h₂; rfl)
        | isFalse h, _         => isFalse (by intro heq; cases heq; exact h rfl)
        | _, isFalse h         => isFalse (by intro heq; cases heq; exact h rfl)
    | .sample v₁ d₁, .sample v₂ d₂ =>
        match inferInstanceAs (Decidable (v₁ = v₂)), inferInstanceAs (Decidable (d₁ = d₂)) with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁; subst h₂; rfl)
        | isFalse h, _         => isFalse (by intro heq; cases heq; exact h rfl)
        | _, isFalse h         => isFalse (by intro heq; cases heq; exact h rfl)
    | .ite c₁ t₁ f₁, .ite c₂ t₂ f₂ =>
        match inferInstanceAs (Decidable (c₁ = c₂)), decEqList t₁ t₂, decEqList f₁ f₂ with
        | isTrue h₁, isTrue h₂, isTrue h₃ => isTrue (by subst h₁; subst h₂; subst h₃; rfl)
        | isFalse h, _, _                 => isFalse (by intro heq; cases heq; exact h rfl)
        | _, isFalse h, _                 => isFalse (by intro heq; cases heq; exact h rfl)
        | _, _, isFalse h                 => isFalse (by intro heq; cases heq; exact h rfl)
    | .loop be₁ bv₁ iv₁ b₁, .loop be₂ bv₂ iv₂ b₂ =>
        match inferInstanceAs (Decidable (be₁ = be₂)),
              inferInstanceAs (Decidable (bv₁ = bv₂)),
              inferInstanceAs (Decidable (iv₁ = iv₂)),
              decEqList b₁ b₂ with
        | isTrue h₁, isTrue h₂, isTrue h₃, isTrue h₄ =>
            isTrue (by subst h₁; subst h₂; subst h₃; subst h₄; rfl)
        | isFalse h, _, _, _ => isFalse (by intro heq; cases heq; exact h rfl)
        | _, isFalse h, _, _ => isFalse (by intro heq; cases heq; exact h rfl)
        | _, _, isFalse h, _ => isFalse (by intro heq; cases heq; exact h rfl)
        | _, _, _, isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
    | .oracleCall d₁ o₁ a₁, .oracleCall d₂ o₂ a₂ =>
        match inferInstanceAs (Decidable (d₁ = d₂)),
              inferInstanceAs (Decidable (o₁ = o₂)),
              inferInstanceAs (Decidable (a₁ = a₂)) with
        | isTrue h₁, isTrue h₂, isTrue h₃ => isTrue (by subst h₁; subst h₂; subst h₃; rfl)
        | isFalse h, _, _                 => isFalse (by intro heq; cases heq; exact h rfl)
        | _, isFalse h, _                 => isFalse (by intro heq; cases heq; exact h rfl)
        | _, _, isFalse h                 => isFalse (by intro heq; cases heq; exact h rfl)
    | .advCall d₁ id₁ a₁ r₁ w₁, .advCall d₂ id₂ a₂ r₂ w₂ =>
        match inferInstanceAs (Decidable (d₁ = d₂)),
              inferInstanceAs (Decidable (id₁ = id₂)),
              inferInstanceAs (Decidable (a₁ = a₂)),
              inferInstanceAs (Decidable (r₁ = r₂)),
              inferInstanceAs (Decidable (w₁ = w₂)) with
        | isTrue h₁, isTrue h₂, isTrue h₃, isTrue h₄, isTrue h₅ =>
            isTrue (by subst h₁; subst h₂; subst h₃; subst h₄; subst h₅; rfl)
        | isFalse h, _, _, _, _ => isFalse (by intro heq; cases heq; exact h rfl)
        | _, isFalse h, _, _, _ => isFalse (by intro heq; cases heq; exact h rfl)
        | _, _, isFalse h, _, _ => isFalse (by intro heq; cases heq; exact h rfl)
        | _, _, _, isFalse h, _ => isFalse (by intro heq; cases heq; exact h rfl)
        | _, _, _, _, isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
    | .setFlag f₁, .setFlag f₂ =>
        match inferInstanceAs (Decidable (f₁ = f₂)) with
        | isTrue h  => isTrue (by subst h; rfl)
        | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
    | .ret e₁, .ret e₂ =>
        match inferInstanceAs (Decidable (e₁ = e₂)) with
        | isTrue h  => isTrue (by subst h; rfl)
        | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
    | .assign _ _, .sample _ _ | .assign _ _, .ite _ _ _ | .assign _ _, .loop _ _ _ _
    | .assign _ _, .oracleCall _ _ _ | .assign _ _, .advCall _ _ _ _ _ | .assign _ _, .setFlag _
    | .assign _ _, .ret _
    | .sample _ _, .assign _ _ | .sample _ _, .ite _ _ _ | .sample _ _, .loop _ _ _ _
    | .sample _ _, .oracleCall _ _ _ | .sample _ _, .advCall _ _ _ _ _ | .sample _ _, .setFlag _
    | .sample _ _, .ret _
    | .ite _ _ _, .assign _ _ | .ite _ _ _, .sample _ _ | .ite _ _ _, .loop _ _ _ _
    | .ite _ _ _, .oracleCall _ _ _ | .ite _ _ _, .advCall _ _ _ _ _ | .ite _ _ _, .setFlag _
    | .ite _ _ _, .ret _
    | .loop _ _ _ _, .assign _ _ | .loop _ _ _ _, .sample _ _ | .loop _ _ _ _, .ite _ _ _
    | .loop _ _ _ _, .oracleCall _ _ _ | .loop _ _ _ _, .advCall _ _ _ _ _ | .loop _ _ _ _, .setFlag _
    | .loop _ _ _ _, .ret _
    | .oracleCall _ _ _, .assign _ _ | .oracleCall _ _ _, .sample _ _ | .oracleCall _ _ _, .ite _ _ _
    | .oracleCall _ _ _, .loop _ _ _ _ | .oracleCall _ _ _, .advCall _ _ _ _ _
    | .oracleCall _ _ _, .setFlag _ | .oracleCall _ _ _, .ret _
    | .advCall _ _ _ _ _, .assign _ _ | .advCall _ _ _ _ _, .sample _ _ | .advCall _ _ _ _ _, .ite _ _ _
    | .advCall _ _ _ _ _, .loop _ _ _ _ | .advCall _ _ _ _ _, .oracleCall _ _ _
    | .advCall _ _ _ _ _, .setFlag _ | .advCall _ _ _ _ _, .ret _
    | .setFlag _, .assign _ _ | .setFlag _, .sample _ _ | .setFlag _, .ite _ _ _
    | .setFlag _, .loop _ _ _ _ | .setFlag _, .oracleCall _ _ _ | .setFlag _, .advCall _ _ _ _ _
    | .setFlag _, .ret _
    | .ret _, .assign _ _ | .ret _, .sample _ _ | .ret _, .ite _ _ _
    | .ret _, .loop _ _ _ _ | .ret _, .oracleCall _ _ _ | .ret _, .advCall _ _ _ _ _
    | .ret _, .setFlag _ =>
        isFalse (by intro h; cases h)

  def decEqList : (xs ys : List GameStmt) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | _ :: _, [] => isFalse (by intro h; cases h)
    | [], _ :: _ => isFalse (by intro h; cases h)
    | x :: xs, y :: ys =>
        match decEq x y, decEqList xs ys with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁; subst h₂; rfl)
        | isFalse h, _         => isFalse (by intro heq; cases heq; exact h rfl)
        | _, isFalse h         => isFalse (by intro heq; cases heq; exact h rfl)
end

instance : DecidableEq GameStmt := decEq

end GameStmt

/-- Deep-embedded cryptographic game program in V2 certificates. -/
structure GameIr where
  name         : String
  params       : List String
  privateState : List String
  stmts        : List GameStmt
  deriving DecidableEq, Repr

/-!
## 2. Denotational `FinSPMF` Semantics on Top of `PRHL.lean`
-/

/-- Imperative variable environment mapping variable names to `Nat` values. -/
abbrev GameEnv := String → Nat

namespace GameEnv

def empty : GameEnv := fun _ => 0

def update (ρ : GameEnv) (x : String) (v : Nat) : GameEnv :=
  fun y => if y == x then v else ρ y

theorem update_same (ρ : GameEnv) (x : String) (v : Nat) :
    (ρ.update x v) x = v := by
  simp [update]

theorem update_ne (ρ : GameEnv) (x y : String) (v : Nat) (hne : y ≠ x) :
    (ρ.update x v) y = ρ y := by
  have hbeq : (y == x) = false := beq_false_of_ne hne
  simp [update, hbeq]

theorem update_comm (ρ : GameEnv) (x y : String) (vx vy : Nat) (hne : x ≠ y) :
    (ρ.update x vx).update y vy = (ρ.update y vy).update x vx := by
  funext z
  simp only [update]
  by_cases hzy : z = y
  · subst hzy
    have hzx : (z == x) = false := beq_false_of_ne (Ne.symm hne)
    simp [hzx]
  · have hbeq : (z == y) = false := beq_false_of_ne hzy
    simp [hbeq]

end GameEnv

/-- Default pure-`Init` `Nat` evaluation algebra for `CryptoExpr`. -/
def defaultNatAlgebra : CryptoExpr.EvalAlgebra Nat where
  evalConst := fun
    | .zero    => 0
    | .one     => 1
    | .id      => 1
    | .bot     => 0
    | .allOnes => 1
    | .nat n   => n
    | .sym _   => 0
  evalUnOp := fun
    | .neg, x         => x
    | .bvNeg, x       => x
    | .bvNot, x       => if x == 0 then 1 else 0
    | .grpInv, x      => x
    | .ntt, x         => x
    | .intt, x        => x
    | .roHash, x      => x
    | .spongePad, x   => x
    | .mdChop, x      => x
    | .blindHandle, x => x
    | .projFst, x     => x
    | .projSnd, x     => x
  evalBinOp := fun
    | .xor, a, b     => Nat.xor a b
    | .bvAnd, a, b   => Nat.land a b
    | .bvOr, a, b    => Nat.lor a b
    | .bvAdd, a, b   => a + b
    | .bvSub, a, b   => a - b
    | .modAdd, a, b  => a + b
    | .modSub, a, b  => a - b
    | .modMul, a, b  => a * b
    | .gmul, a, b    => a * b
    | .gexp, a, b    => a + b
    | _, a, b        => a + b
  evalSample := fun _ f => f 0
  evalApp    := fun _ args => args.foldl (· + ·) 0

/-- Semantic interpretation of oracles, adversaries, and `CryptoExpr` terms. -/
structure OracleSem where
  evalOracle : String → List Nat → GameEnv → FinSPMF (Nat × GameEnv)
  evalAdv    : String → List Nat → GameEnv → FinSPMF (Nat × GameEnv)
  evalCrypto : CryptoExpr → GameEnv → Nat := fun e ρ => CryptoExpr.evalExpr defaultNatAlgebra ρ e

namespace GameIr

mutual
  /-- Fuel-bounded `FinSPMF` denotational semantics of a single `GameStmt`.
      Returns `(some v, ρ')` upon executing `.ret` and `(none, ρ')` otherwise. -/
  def evalStmt (fuel : Nat) (sem : OracleSem) (s : GameStmt) (ρ : GameEnv) :
      FinSPMF (Option Nat × GameEnv) :=
    match fuel with
    | 0 => FinSPMF.pure (none, ρ)
    | fuel' + 1 =>
      match s with
      | .assign v e =>
          FinSPMF.pure (none, ρ.update v (sem.evalCrypto e ρ))
      | .sample v dom =>
          let vals := List.range dom.sampleSize
          have hpos : 0 < vals.length := by
            rw [List.length_range]
            exact dom.sampleSize_pos
          (FinSPMF.uniform vals hpos).map (fun x => (none, ρ.update v x))
      | .ite cond thenStmts elseStmts =>
          if sem.evalCrypto cond ρ != 0 then
            evalStmtsOpt fuel' sem thenStmts ρ
          else
            evalStmtsOpt fuel' sem elseStmts ρ
      | .loop _ boundVal idxVar body =>
          evalLoop fuel' sem boundVal 0 idxVar body ρ
      | .oracleCall dst oName args =>
          let argVals := args.map (fun e => sem.evalCrypto e ρ)
          (sem.evalOracle oName argVals ρ).map (fun res => (none, res.2.update dst res.1))
      | .advCall dst advId args _ _ =>
          let argVals := args.map (fun e => sem.evalCrypto e ρ)
          (sem.evalAdv advId argVals ρ).map (fun res => (none, res.2.update dst res.1))
      | .setFlag badFlag =>
          FinSPMF.pure (none, ρ.update badFlag 1)
      | .ret e =>
          FinSPMF.pure (some (sem.evalCrypto e ρ), ρ)

  /-- Fuel-bounded sequential `FinSPMF` semantics of a statement list (short-circuiting on `.ret`). -/
  def evalStmtsOpt (fuel : Nat) (sem : OracleSem) (ss : List GameStmt) (ρ : GameEnv) :
      FinSPMF (Option Nat × GameEnv) :=
    match fuel with
    | 0 => FinSPMF.pure (none, ρ)
    | fuel' + 1 =>
      match ss with
      | [] => FinSPMF.pure (none, ρ)
      | s :: rest =>
          FinSPMF.bind (evalStmt fuel' sem s ρ) (fun res =>
            match res with
            | (some v, ρ') => FinSPMF.pure (some v, ρ')
            | (none, ρ')   => evalStmtsOpt fuel' sem rest ρ')

  /-- Fuel-bounded semantics of a bounded `loop`. -/
  def evalLoop (fuel : Nat) (sem : OracleSem) (remaining idx : Nat)
      (idxVar : String) (body : List GameStmt) (ρ : GameEnv) :
      FinSPMF (Option Nat × GameEnv) :=
    match fuel with
    | 0 => FinSPMF.pure (none, ρ)
    | fuel' + 1 =>
      match remaining with
      | 0 => FinSPMF.pure (none, ρ)
      | rem' + 1 =>
          FinSPMF.bind (evalStmtsOpt fuel' sem body (ρ.update idxVar idx)) (fun res =>
            match res with
            | (some v, ρ') => FinSPMF.pure (some v, ρ')
            | (none, ρ')   => evalLoop fuel' sem rem' (idx + 1) idxVar body ρ')
end

/-- Denotational `FinSPMF` semantics of a statement list returning `(output, finalEnv)`. -/
def evalStmts (fuel : Nat) (sem : OracleSem) (ss : List GameStmt) (ρ : GameEnv) :
    FinSPMF (Nat × GameEnv) :=
  (evalStmtsOpt fuel sem ss ρ).map (fun res => (res.1.getD 0, res.2))

/-- Denotational `FinSPMF` semantics of a `GameIr` program. -/
def evalGame (fuel : Nat) (sem : OracleSem) (g : GameIr) (ρ : GameEnv) :
    FinSPMF (Nat × GameEnv) :=
  evalStmts fuel sem g.stmts ρ

/-!
## 3. Variable Footprints, Disjointness, Renaming, Substitution & Inlining
-/

/-- Executable list disjointness check (`xs ∩ ys = ∅`). -/
def listsDisjoint (xs ys : List String) : Bool :=
  !xs.any (fun x => ys.contains x)

theorem mem_of_contains_true_str {xs : List String} {x : String}
    (h : xs.contains x = true) : x ∈ xs := by
  induction xs with
  | nil => cases h
  | cons a rest ih =>
      simp only [List.contains, List.elem] at h
      by_cases hxa : x = a
      · subst hxa; exact List.Mem.head rest
      · have hbeq : (x == a) = false := beq_false_of_ne hxa
        rw [hbeq] at h
        exact List.Mem.tail a (ih h)

theorem contains_true_of_mem_str {xs : List String} {x : String}
    (h : x ∈ xs) : xs.contains x = true := by
  induction xs with
  | nil => cases h
  | cons a rest ih =>
      simp only [List.contains, List.elem]
      cases h with
      | head => simp
      | tail _ htail =>
          by_cases hxa : x = a
          · subst hxa; simp
          · have hbeq : (x == a) = false := beq_false_of_ne hxa
            rw [hbeq]
            exact ih htail

/-- Soundness of `listsDisjoint`: accepted disjoint lists share no common variable name. -/
theorem listsDisjoint_sound {xs ys : List String} (h : listsDisjoint xs ys = true) :
    ∀ x, x ∈ xs → x ∉ ys := by
  unfold listsDisjoint at h
  simp only [Bool.not_eq_true'] at h
  intro x hx hy
  have hc : ys.contains x = true := contains_true_of_mem_str hy
  have hany : xs.any (fun z => ys.contains z) = true :=
    List.any_eq_true.mpr ⟨x, hx, hc⟩
  rw [hany] at h
  cases h

-- Free variables of a `CryptoExpr` (respecting `letBind` and `sample` binders).
mutual
  def exprFreeVars : CryptoExpr → List String
    | .var x           => [x]
    | .const _         => []
    | .unOp _ e        => exprFreeVars e
    | .binOp _ l r     => exprFreeVars l ++ exprFreeVars r
    | .letBind x r b   => exprFreeVars r ++ (exprFreeVars b).filter (· != x)
    | .sample x _ b    => (exprFreeVars b).filter (· != x)
    | .app _ args      => exprFreeVarsList args

  def exprFreeVarsList : List CryptoExpr → List String
    | []      => []
    | e :: es => exprFreeVars e ++ exprFreeVarsList es
end

-- Variable read footprint of `GameStmt` / `List GameStmt`.
mutual
  def stmtReads : GameStmt → List String
    | .assign _ e          => exprFreeVars e
    | .sample _ _          => []
    | .ite c t f           => exprFreeVars c ++ stmtsReads t ++ stmtsReads f
    | .loop be _ iv b       =>
        let bReads := (stmtsReads b).filter (· != iv)
        match loopBoundVar be with
        | some v => v :: bReads
        | none   => bReads
    | .oracleCall _ _ args => exprFreeVarsList args
    | .advCall _ _ args rs _ => exprFreeVarsList args ++ rs
    | .setFlag _           => []
    | .ret e               => exprFreeVars e

  def stmtsReads : List GameStmt → List String
    | []      => []
    | s :: ss => stmtReads s ++ stmtsReads ss
end

-- Variable write footprint of `GameStmt` / `List GameStmt`.
mutual
  def stmtWrites : GameStmt → List String
    | .assign v _          => [v]
    | .sample v _          => [v]
    | .ite _ t f           => stmtsWrites t ++ stmtsWrites f
    | .loop _ _ iv b       => iv :: stmtsWrites b
    | .oracleCall dst _ _  => [dst]
    | .advCall dst _ _ _ ws => dst :: ws
    | .setFlag f           => [f]
    | .ret _               => []

  def stmtsWrites : List GameStmt → List String
    | []      => []
    | s :: ss => stmtWrites s ++ stmtsWrites ss
end

-- All variables (free and bound) occurring anywhere in a `CryptoExpr`.
mutual
  def exprAllVars : CryptoExpr → List String
    | .var x           => [x]
    | .const _         => []
    | .unOp _ e        => exprAllVars e
    | .binOp _ l r     => exprAllVars l ++ exprAllVars r
    | .letBind x r b   => x :: exprAllVars r ++ exprAllVars b
    | .sample x _ b    => x :: exprAllVars b
    | .app _ args      => exprAllVarsList args

  def exprAllVarsList : List CryptoExpr → List String
    | []      => []
    | e :: es => exprAllVars e ++ exprAllVarsList es
end

-- All variables occurring anywhere in `GameStmt` / `List GameStmt` (matching Rust `collect_stmts_all_vars`).
mutual
  def stmtAllVars : GameStmt → List String
    | .assign v e           => v :: exprAllVars e
    | .sample v _           => [v]
    | .ite c t f            => exprAllVars c ++ stmtsAllVars t ++ stmtsAllVars f
    | .loop be _ iv b        =>
        match loopBoundVar be with
        | some v => v :: iv :: stmtsAllVars b
        | none   => iv :: stmtsAllVars b
    | .oracleCall dst _ args => dst :: exprAllVarsList args
    | .advCall dst _ args rs ws => dst :: exprAllVarsList args ++ rs ++ ws
    | .setFlag f            => [f]
    | .ret e                => exprAllVars e

  def stmtsAllVars : List GameStmt → List String
    | []      => []
    | s :: ss => stmtAllVars s ++ stmtsAllVars ss
end

-- Structural well-formedness of `GameStmt` / `GameIr` matching Rust `validate_game_limits`.
mutual
  def stmtIsValid : GameStmt → Bool
    | .assign v e              => !isBlankStr v && validKpAssign v e
    | .sample v dom            => !isBlankStr v && !containsKpTag v && dom.isValid
    | .ite _ t f               => stmtsAreValid t && stmtsAreValid f
    | .loop be bv iv b         =>
        !isBlankStr iv && !containsKpTag iv && isValidLoopBound be bv && stmtsAreValid b
    | .oracleCall dst oName _  => !isBlankStr dst && !containsKpTag dst && !isBlankStr oName
    | .advCall dst advId _ _ ws =>
        !isBlankStr dst && !containsKpTag dst && !isBlankStr advId && !ws.any containsKpTag
    | .setFlag f               => !isBlankStr f && !containsKpTag f
    | .ret _                   => true

  def stmtsAreValid : List GameStmt → Bool
    | []      => true
    | s :: ss => stmtIsValid s && stmtsAreValid ss
end

-- Collect `(kpId, keygenApp)` pairs from canonical `$kp$` assignments so every `$kp$<id>`
-- key pair within a game must project from the exact same pure keygen call (`RT3-2-1`).
mutual
  def collectKpKeygensStmt : GameStmt → List (String × CryptoExpr)
    | .assign v (.unOp .projFst appExpr) =>
        match kpIdOfVar v with
        | some id => [(id, appExpr)]
        | none => []
    | .assign v (.unOp .projSnd appExpr) =>
        match kpIdOfVar v with
        | some id => [(id, appExpr)]
        | none => []
    | .ite _ t f => collectKpKeygensStmts t ++ collectKpKeygensStmts f
    | .loop _ _ _ b => collectKpKeygensStmts b
    | _ => []

  def collectKpKeygensStmts : List GameStmt → List (String × CryptoExpr)
    | [] => []
    | s :: ss => collectKpKeygensStmt s ++ collectKpKeygensStmts ss
end

def kpBindingsConsistent : List (String × CryptoExpr) → Bool
  | [] => true
  | (id, e) :: rest =>
      rest.all (fun p => if p.1 == id then p.2 == e else true) &&
      kpBindingsConsistent rest

/-- Check that a list of variable identifiers contains no duplicates. -/
def noDupStr : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && noDupStr xs

-- Check whether a statement list contains any opaque full-`GameEnv` callback
-- (`.oracleCall` OR `.advCall`), descending into `.ite` and `.loop`.
mutual
  def stmtHasOpaqueEnvEffect : GameStmt → Bool
    | .oracleCall _ _ _    => true
    | .advCall _ _ _ _ _   => true
    | .ite _ t f           => stmtsHasOpaqueEnvEffect t || stmtsHasOpaqueEnvEffect f
    | .loop _ _ _ b        => stmtsHasOpaqueEnvEffect b
    | _                    => false

  def stmtsHasOpaqueEnvEffect : List GameStmt → Bool
    | []      => false
    | s :: ss => stmtHasOpaqueEnvEffect s || stmtsHasOpaqueEnvEffect ss
end

-- Forward path-sensitive `$kp$` key-pair provenance check (`EXT-GW5-80`, `EXT-GW5-101`):
-- * Every read of a `$kp$`-tagged variable must be bound on ALL paths reaching that read.
-- * Every assignment to a `$kp$`-tagged variable must be a valid canonical keygen projection,
--   must not reassign an already-bound (on any path) `$kp$` variable, must match the exact
--   active `keygenApp` for its `<id>`, and no free variable of `keygenApp` may have been
--   mutated (or tainted by an opaque `oracleCall`/`advCall`) between assignments.
-- * Inside loops, assigning a `$kp$` variable is forbidden if any free variable of `keygenApp`
--   is mutated in the loop, equals `idxVar`, or if the loop has any opaque callback.
-- * Across `ite`, `mustBound` is the intersection, `maybeBound` is the union, and `active`
--   taints any binding invalidated/conflicted/mutated in either branch.
abbrev KpBinding := String × Option (CryptoExpr × List String)

def kpLookupBinding : List KpBinding → String → Option (Option (CryptoExpr × List String))
  | [], _ => none
  | (k, v) :: rest, id => if k == id then some v else kpLookupBinding rest id

def kpSetBinding : List KpBinding → String → Option (CryptoExpr × List String) → List KpBinding
  | [], id, val => [(id, val)]
  | (k, v) :: rest, id, val =>
      if k == id then (k, val) :: rest else (k, v) :: kpSetBinding rest id val

def kpTaintByVar (mutated : String) : List KpBinding → List KpBinding
  | [] => []
  | (k, some (e, fvs)) :: rest =>
      let val := if fvs.contains mutated then none else some (e, fvs)
      (k, val) :: kpTaintByVar mutated rest
  | (k, none) :: rest => (k, none) :: kpTaintByVar mutated rest

def kpTaintByVars (mutated : List String) (bs : List KpBinding) : List KpBinding :=
  bs.map (fun (k, v) =>
    match v with
    | some (e, fvs) => if fvs.any mutated.contains then (k, none) else (k, some (e, fvs))
    | none => (k, none))

def kpTaintAll (bs : List KpBinding) : List KpBinding :=
  bs.map (fun (k, _) => (k, none))

def kpAllIds (xs ys : List KpBinding) : List String :=
  (xs.map Prod.fst) ++ ((ys.map Prod.fst).filter (fun k => !xs.any (fun p => p.1 == k)))

def kpJoinBindings (b1 b2 : List KpBinding) (w1 w2 : List String)
    (opaque1 opaque2 : Bool) : List KpBinding :=
  (kpAllIds b1 b2).map (fun id =>
    match kpLookupBinding b1 id, kpLookupBinding b2 id with
    | some (some (e1, fvs1)), some (some (e2, _)) =>
        if e1 == e2 then (id, some (e1, fvs1)) else (id, none)
    | some (some (e1, fvs1)), none =>
        if opaque2 || fvs1.any w2.contains then (id, none) else (id, some (e1, fvs1))
    | none, some (some (e2, fvs2)) =>
        if opaque1 || fvs2.any w1.contains then (id, none) else (id, some (e2, fvs2))
    | _, _ => (id, none))

def kpReadsBound (mustBound : List String) (vars : List String) : Bool :=
  vars.all (fun x => !containsKpTag x || mustBound.contains x)

mutual
  def checkKpProvenanceStmt (mustBound maybeBound : List String) (active : List KpBinding)
      (loopMutated : Option (List String × Bool)) :
      GameStmt → Bool × List String × List String × List KpBinding
    | .assign v e =>
        if !kpReadsBound mustBound (exprFreeVars e) then
          (false, mustBound, maybeBound, active)
        else if containsKpTag v then
          if !validKpAssign v e || maybeBound.contains v then
            (false, mustBound, maybeBound, active)
          else
            match kpIdOfVar v, e with
            | some kpId, .unOp .projFst appExpr
            | some kpId, .unOp .projSnd appExpr =>
                let fvs := exprFreeVars appExpr
                let loopOk := match loopMutated with
                  | none => true
                  | some (muts, hasOpq) => !hasOpq && !fvs.any muts.contains
                if !loopOk then
                  (false, mustBound, maybeBound, active)
                else
                  let bindOk := match kpLookupBinding active kpId with
                    | none => true
                    | some (some (prevE, _)) => prevE == appExpr
                    | some none => false
                  if !bindOk then
                    (false, mustBound, maybeBound, active)
                  else
                    (true, v :: mustBound, v :: maybeBound,
                      kpSetBinding active kpId (some (appExpr, fvs)))
            | _, _ => (false, mustBound, maybeBound, active)
        else
          (true, mustBound, maybeBound, kpTaintByVar v active)
    | .sample v _ =>
        if containsKpTag v then (false, mustBound, maybeBound, active)
        else (true, mustBound, maybeBound, kpTaintByVar v active)
    | .ite c t f =>
        if !kpReadsBound mustBound (exprFreeVars c) then
          (false, mustBound, maybeBound, active)
        else
          let (okT, mustT, maybeT, actT) :=
            checkKpProvenanceStmts mustBound maybeBound active loopMutated t
          let (okF, mustF, maybeF, actF) :=
            checkKpProvenanceStmts mustBound maybeBound active loopMutated f
          if !okT || !okF then
            (false, mustBound, maybeBound, active)
          else
            let mustAfter := mustT.filter (fun x => mustF.contains x)
            let maybeAfter := maybeT ++ maybeF.filter (fun x => !maybeT.contains x)
            let actAfter := kpJoinBindings actT actF (stmtsWrites t) (stmtsWrites f)
              (stmtsHasOpaqueEnvEffect t) (stmtsHasOpaqueEnvEffect f)
            (true, mustAfter, maybeAfter, actAfter)
    | .loop be _ iv b =>
        let boundReadOk := match loopBoundVar be with
          | some u => !containsKpTag u || mustBound.contains u
          | none   => true
        if !boundReadOk || containsKpTag iv then
          (false, mustBound, maybeBound, active)
        else
          let loopWrites := iv :: stmtsWrites b
          let loopOpaque := stmtsHasOpaqueEnvEffect b
          let actInLoop := if loopOpaque then kpTaintAll active else kpTaintByVars loopWrites active
          let innerMutated := match loopMutated with
            | none => (loopWrites, loopOpaque)
            | some (outerWrites, outerOpaque) =>
                (outerWrites ++ loopWrites, outerOpaque || loopOpaque)
          let (okB, _, maybeB, actB) :=
            checkKpProvenanceStmts mustBound maybeBound actInLoop (some innerMutated) b
          if !okB then
            (false, mustBound, maybeBound, active)
          else
            let actAfter := kpJoinBindings active actB [] loopWrites false loopOpaque
            (true, mustBound, maybeB, actAfter)
    | .oracleCall dst _ args =>
        if containsKpTag dst || !kpReadsBound mustBound (exprFreeVarsList args) then
          (false, mustBound, maybeBound, active)
        else
          (true, mustBound, maybeBound, kpTaintAll active)
    | .advCall dst _ args rs ws =>
        if containsKpTag dst || ws.any containsKpTag ||
           !kpReadsBound mustBound (exprFreeVarsList args ++ rs) then
          (false, mustBound, maybeBound, active)
        else
          (true, mustBound, maybeBound, kpTaintAll active)
    | .setFlag f =>
        if containsKpTag f then (false, mustBound, maybeBound, active)
        else (true, mustBound, maybeBound, kpTaintByVar f active)
    | .ret e =>
        if !kpReadsBound mustBound (exprFreeVars e) then
          (false, mustBound, maybeBound, active)
        else
          (true, mustBound, maybeBound, active)

  def checkKpProvenanceStmts (mustBound maybeBound : List String) (active : List KpBinding)
      (loopMutated : Option (List String × Bool)) :
      List GameStmt → Bool × List String × List String × List KpBinding
    | [] => (true, mustBound, maybeBound, active)
    | s :: ss =>
        let (ok1, must1, maybe1, act1) :=
          checkKpProvenanceStmt mustBound maybeBound active loopMutated s
        if !ok1 then (false, must1, maybe1, act1)
        else checkKpProvenanceStmts must1 maybe1 act1 loopMutated ss
end

/-- Structural well-formedness of a `GameIr` (non-blank/distinct `params` and `privateState`,
    non-blank statement identifiers, valid sampling domains, canonical `$kp$` provenance, and
    loop `boundExpr` ↔ `boundVal` consistency; matching Rust `validate_game_limits` 1-to-1,
    closing `RT2-2-2`, `RT3-2-1`, `RT3-2-2`, `EXT-GW5-80`, `EXT-GW5-101`). -/
def isValid (g : GameIr) : Bool :=
  !g.params.any isBlankStr &&
  !g.params.any containsKpTag &&
  noDupStr g.params &&
  !g.privateState.any isBlankStr &&
  !g.privateState.any containsKpTag &&
  noDupStr g.privateState &&
  stmtsAreValid g.stmts &&
  kpBindingsConsistent (collectKpKeygensStmts g.stmts) &&
  (checkKpProvenanceStmts [] [] [] none g.stmts).1

/-- All variable names referenced or declared anywhere in a `GameIr`. -/
def gameAllVars (g : GameIr) : List String :=
  g.params ++ g.privateState ++ stmtsAllVars g.stmts

/-- Rename free variable `oldVar` to `newVar` in `CryptoExpr`. -/
def renameVarInExpr (oldVar newVar : String) (e : CryptoExpr) : CryptoExpr :=
  CryptoExpr.renameFreeVar oldVar newVar e

-- Rename variable `oldVar` to `newVar` throughout `GameStmt` / `List GameStmt`.
mutual
  def renameVarInStmt (oldVar newVar : String) : GameStmt → GameStmt
    | .assign v e =>
        .assign (if v == oldVar then newVar else v) (renameVarInExpr oldVar newVar e)
    | .sample v d =>
        .sample (if v == oldVar then newVar else v) d
    | .ite c t f =>
        .ite (renameVarInExpr oldVar newVar c)
          (renameVarInStmts oldVar newVar t)
          (renameVarInStmts oldVar newVar f)
    | .loop be bv iv b =>
        let be' := match loopBoundVar be with
          | some v => if v == oldVar then newVar else be
          | none   => be
        .loop be' bv (if iv == oldVar then newVar else iv) (renameVarInStmts oldVar newVar b)
    | .oracleCall dst oName args =>
        .oracleCall (if dst == oldVar then newVar else dst) oName
          (args.map (renameVarInExpr oldVar newVar))
    | .advCall dst advId args rs ws =>
        .advCall (if dst == oldVar then newVar else dst) advId
          (args.map (renameVarInExpr oldVar newVar))
          (rs.map (fun s => if s == oldVar then newVar else s))
          (ws.map (fun s => if s == oldVar then newVar else s))
    | .setFlag f =>
        .setFlag (if f == oldVar then newVar else f)
    | .ret e =>
        .ret (renameVarInExpr oldVar newVar e)

  def renameVarInStmts (oldVar newVar : String) : List GameStmt → List GameStmt
    | []      => []
    | s :: ss => renameVarInStmt oldVar newVar s :: renameVarInStmts oldVar newVar ss
end

/-- Capture-avoiding object-level substitution of variable `x` with `CryptoExpr` `rep`
    (`R3-BRG-02`). -/
def substVarInExpr (x : String) (rep : CryptoExpr) (e : CryptoExpr) : CryptoExpr :=
  CryptoExpr.substVarCaptureAvoiding x rep e

-- Substitute reads of variable `x` with `rep` across `GameStmt` / `List GameStmt`,
-- stopping substitution in a block once `x` is shadowed/overwritten (matching Rust 1-to-1).
mutual
  def substVarInStmt (x : String) (rep : CryptoExpr) : GameStmt → GameStmt
    | .assign v e =>
        .assign v (substVarInExpr x rep e)
    | .sample v d =>
        .sample v d
    | .ite c t f =>
        .ite (substVarInExpr x rep c)
          (substVarInStmts x rep t)
          (substVarInStmts x rep f)
    | .loop be bv iv b =>
        if iv == x then .loop be bv iv b
        else .loop be bv iv (substVarInStmts x rep b)
    | .oracleCall dst oName args =>
        .oracleCall dst oName (args.map (substVarInExpr x rep))
    | .advCall dst advId args rs ws =>
        .advCall dst advId (args.map (substVarInExpr x rep)) rs ws
    | .setFlag f =>
        .setFlag f
    | .ret e =>
        .ret (substVarInExpr x rep e)

  def substVarInStmts (x : String) (rep : CryptoExpr) : List GameStmt → List GameStmt
    | []      => []
    | s :: ss =>
        let s' := substVarInStmt x rep s
        let shadowed := match s with
          | .assign v _           => v == x
          | .sample v _           => v == x
          | .oracleCall dst _ _   => dst == x
          | .advCall dst _ _ _ ws => dst == x || ws.contains x
          | .setFlag f            => f == x
          | .ite _ t f            => (stmtsWrites t).contains x || (stmtsWrites f).contains x
          | .loop _ _ iv b        => iv == x || (stmtsWrites b).contains x
          | _                     => false
        if shadowed then s' :: ss
        else s' :: substVarInStmts x rep ss
end

-- Check that a statement list contains no `.ret` statement anywhere.
mutual
  def stmtHasNoRet : GameStmt → Bool
    | .ret _         => false
    | .ite _ t f     => stmtsHaveNoRet t && stmtsHaveNoRet f
    | .loop _ _ _ b  => stmtsHaveNoRet b
    | _              => true

  def stmtsHaveNoRet : List GameStmt → Bool
    | []      => true
    | s :: ss => stmtHasNoRet s && stmtsHaveNoRet ss
end

/-- Split a well-formed callee body into `(prefixStmts, retExpr)` iff `stmts` is non-empty,
    ends with `.ret retExpr`, and contains no earlier `.ret` statement. -/
def splitCalleeBody : List GameStmt → Option (List GameStmt × CryptoExpr)
  | []         => none
  | [.ret e]   => some ([], e)
  | [_]        => none
  | s :: rest  =>
      if stmtHasNoRet s then
        match splitCalleeBody rest with
        | some (pref, e) => some (s :: pref, e)
        | none           => none
      else none

/-- Build the spliced statement sequence for calling `callee` with `args`, storing
    its return expression into `dst`. -/
def spliceCalleeCall (dst : String) (args : List CryptoExpr) (callee : GameIr) :
    Option (List GameStmt) :=
  if args.length == callee.params.length then
    match splitCalleeBody callee.stmts with
    | some (calleePrefix, retExpr) =>
        let paramAssigns := (callee.params.zip args).map (fun p => GameStmt.assign p.1 p.2)
        some (paramAssigns ++ calleePrefix ++ [.assign dst retExpr])
    | none => none
  else none

-- Forward path-sensitive closedness check for callee inlining (`G9`, `RT-2-2`):
-- verifies every variable read in `stmts` before being written belongs to `bound`.
mutual
  def stmtClosedUnder (bound : List String) : GameStmt → Bool × List String
    | .assign v e =>
        if (exprFreeVars e).all (fun x => bound.contains x) then (true, v :: bound)
        else (false, bound)
    | .sample v _ =>
        (true, v :: bound)
    | .ite c t f =>
        if !(exprFreeVars c).all (fun x => bound.contains x) then (false, bound)
        else
          let (okT, boundT) := stmtsClosedUnder bound t
          let (okF, boundF) := stmtsClosedUnder bound f
          if !okT || !okF then (false, bound)
          else
            let common := boundT.filter (fun x => boundF.contains x)
            (true, bound ++ common)
    | .loop be _ iv b =>
        let boundOk := match loopBoundVar be with
          | some v => bound.contains v
          | none   => true
        if !boundOk then (false, bound)
        else
          let (okB, _) := stmtsClosedUnder (iv :: bound) b
          (okB, bound)
    | .oracleCall dst _ args =>
        if args.all (fun a => (exprFreeVars a).all (fun x => bound.contains x)) then
          (true, dst :: bound)
        else (false, bound)
    | .advCall dst _ args rs ws =>
        if args.all (fun a => (exprFreeVars a).all (fun x => bound.contains x)) &&
           rs.all (fun r => bound.contains r) then
          (true, dst :: (ws ++ bound))
        else (false, bound)
    | .setFlag f =>
        (true, f :: bound)
    | .ret e =>
        if (exprFreeVars e).all (fun x => bound.contains x) then (true, bound)
        else (false, bound)

  def stmtsClosedUnder (bound : List String) : List GameStmt → Bool × List String
    | [] => (true, bound)
    | s :: ss =>
        let (ok1, bound1) := stmtClosedUnder bound s
        if !ok1 then (false, bound1)
        else stmtsClosedUnder bound1 ss
end

/-- A callee `GameIr` is closed iff every variable read before being written on any path
    in `callee.stmts` belongs to `callee.params ∪ callee.privateState` (`G9`, `RT-2-2`). -/
def calleeIsClosed (callee : GameIr) : Bool :=
  (stmtsClosedUnder (callee.params ++ callee.privateState) callee.stmts).1

/-- Inline a single `.oracleCall` at index `idx` of `stmts` with `callee`,
    verifying oracle name match (`callee.name == oName`), distinct params, callee closedness,
    arity match, single terminal `.ret`, and strict disjointness of ALL callee params, private
    state, and written locals from caller variables (`R4-PRV-01`, `G9`). -/
def inlineOracleAt (stmts : List GameStmt) (idx : Nat) (callee : GameIr)
    (ctxPrivate : List String) : Option (List GameStmt) :=
  match stmts[idx]? with
  | some (.oracleCall dst oName args) =>
      let callerVars := stmtsAllVars stmts ++ ctxPrivate
      let calleeFootprint := callee.params ++ callee.privateState ++ stmtsWrites callee.stmts
      let tail := stmts.drop (idx + 1)
      let leaksScope := stmtsHasOpaqueEnvEffect tail &&
        (!callee.params.isEmpty || (stmtsWrites callee.stmts).any (· != dst))
      if !leaksScope &&
         callee.name == oName && (noDupStr callee.params && noDupStr callee.privateState) &&
         calleeIsClosed callee &&
         listsDisjoint callee.privateState callerVars &&
         listsDisjoint calleeFootprint callerVars then
        match spliceCalleeCall dst args callee with
        | some spliced => some (stmts.take idx ++ spliced ++ tail)
        | none         => none
      else none
  | _ => none

/-- Check that sequential parameter assignments `p_i := a_i` do not clobber any parameter
    referenced by a later argument `a_j` (`j > i`), matching Rust `splice_callee_call` (`R4-PRV-01`). -/
def paramsClobberLaterArgsAux : List String → List CryptoExpr → Bool
  | [], _ => false
  | _, [] => false
  | p :: ps, _ :: restArgs =>
      restArgs.any (fun a => (exprFreeVars a).contains p) ||
      paramsClobberLaterArgsAux ps restArgs

/-- Build the spliced statement sequence for calling `callee` with `args`, storing
    its return expression into `dst`, enforcing distinct params, no sequential arg clobbering,
    and no clobbering of `callerLiveAfter` (`R4-PRV-01`, `RT3-W1-06`). -/
def spliceCalleeCallChecked (dst : String) (args : List CryptoExpr) (callee : GameIr)
    (callerLiveAfter : List String) : Option (List GameStmt) :=
  if args.length == callee.params.length && noDupStr callee.params &&
     !paramsClobberLaterArgsAux callee.params args then
    match splitCalleeBody callee.stmts with
    | some (calleePrefix, retExpr) =>
        let calleeWrites := callee.params ++ stmtsWrites calleePrefix
        let clobbersLive := calleeWrites.any (fun w => w != dst && callerLiveAfter.contains w)
        if clobbersLive then none
        else
          let paramAssigns := (callee.params.zip args).map (fun p => GameStmt.assign p.1 p.2)
          some (paramAssigns ++ calleePrefix ++ [.assign dst retExpr])
    | none => none
  else none

-- Recursively inline `.oracleCall _ oracleName _` sites inside a statement list,
-- forbidding oracle calls inside `.loop` and forbidding `count > 1` uncharged multi-call
-- amplification (`R4-PRV-02`, `RT3-W1-06`), returning `(newStmts, replacedCount)`.
mutual
  def inlineCallsInStmt (oracleName : String) (callee : GameIr)
      (liveAfter : List String) (inLoop : Bool) :
      GameStmt → Option (List GameStmt × Nat)
    | .oracleCall dst oName args =>
        if oName == oracleName then
          if inLoop then none
          else
            match spliceCalleeCallChecked dst args callee liveAfter with
            | some spliced => some (spliced, 1)
            | none         => none
        else
          some ([.oracleCall dst oName args], 0)
    | .ite c t f =>
        match inlineCallsInStmts oracleName callee liveAfter inLoop t,
              inlineCallsInStmts oracleName callee liveAfter inLoop f with
        | some (t', ct), some (f', cf) =>
            let tot := ct + cf
            if tot > 1 then none else some ([.ite c t' f'], tot)
        | _, _ => none
    | .loop be bv iv b =>
        match inlineCallsInStmts oracleName callee (liveAfter ++ stmtsReads b) true b with
        | some (b', cb) =>
            if cb > 0 then none else some ([.loop be bv iv b'], 0)
        | none => none
    | s => some ([s], 0)

  def inlineCallsInStmts (oracleName : String) (callee : GameIr)
      (outerLive : List String) (inLoop : Bool) :
      List GameStmt → Option (List GameStmt × Nat)
    | [] => some ([], 0)
    | s :: ss =>
        let liveAfter := outerLive ++ stmtsReads ss
        match inlineCallsInStmt oracleName callee liveAfter inLoop s,
              inlineCallsInStmts oracleName callee outerLive inLoop ss with
        | some (s', c1), some (ss', c2) =>
            let tot := c1 + c2
            if tot > 1 then none else some (s' ++ ss', tot)
        | _, _ => none
end

/-- Inline the unique call to `oracleName` in reduction context `ctx` with `callee`,
    enforcing callee closedness (`G9`), strict private-state isolation
    (`callee.privateState ∩ gameAllVars ctx = ∅`), prohibiting loop/multi-call amplification
    (`count == 1`, `!inLoop`), and prohibiting caller-variable clobbering (`R4-PRV-01/02`, `RT3-W1-06`). -/
def inlineAllOracleCalls (ctx : GameIr) (oracleName : String) (callee : GameIr) :
    Option GameIr :=
  if !isBlankStr oracleName &&
     noDupStr ctx.privateState &&
     noDupStr callee.privateState &&
     calleeIsClosed callee &&
     listsDisjoint callee.privateState (gameAllVars ctx) then
    match inlineCallsInStmts oracleName callee (ctx.params ++ ctx.privateState) false ctx.stmts with
    | some (newStmts, 1) =>
        some { ctx with
          privateState := ctx.privateState ++ callee.privateState
          stmts        := newStmts }
    | _ => none
  else none

/-- Soundness of `inlineAllOracleCalls`: whenever it succeeds, `callee.privateState` is
    strictly disjoint from every variable in `gameAllVars ctx` and `callee` is closed. -/
theorem inlineAllOracleCalls_isolated (ctx callee gOut : GameIr) (oracleName : String)
    (h : inlineAllOracleCalls ctx oracleName callee = some gOut) :
    listsDisjoint callee.privateState (gameAllVars ctx) = true ∧
    gOut.params = ctx.params := by
  unfold inlineAllOracleCalls at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    cases hi : inlineCallsInStmts oracleName callee (ctx.params ++ ctx.privateState) false ctx.stmts with
    | none => rw [hi] at h; cases h
    | some res =>
        rcases res with ⟨newStmts, cnt⟩
        rw [hi] at h
        cases cnt with
        | zero => cases h
        | succ k =>
            cases k with
            | zero =>
                cases h
                exact ⟨hcond.2, rfl⟩
            | succ _ => cases h
  · cases h

/-!
## 4. Verified pRHL Transformation Steps (`PrhlStep`, `applyPrhlStep`, `replayPrhlSteps`)
-/

/-- Machine-checkable EasyCrypt-style pRHL game-transformation step. -/
inductive PrhlStep where
  | alphaRename     (oldVar newVar : String)
  | deadAssignElim  (stmtIdx : Nat)
  | swapIndependent (stmtIdx : Nat)
  | bijectiveSample (stmtIdx : Nat) (var : String) (paramVar : String)
                    (fwdExpr invExpr : CryptoExpr)
                    (fwdInvSteps invFwdSteps : List CryptoExpr.CryptoExprStep)
  | exprRewriteAt   (stmtIdx : Nat) (expectedRhs : CryptoExpr)
                    (steps : List CryptoExpr.CryptoExprStep)
  | inlineCall      (stmtIdx : Nat) (callee : GameIr)
  | loopUnroll      (stmtIdx : Nat)
  | branchCollapse  (stmtIdx : Nat)
  deriving DecidableEq, Repr

/-- Pure local statement check for `swapIndependent` (only `.assign` and `.sample`). -/
def isPureLocalStmt : GameStmt → Bool
  | .assign _ _ => true
  | .sample _ _ => true
  | _           => false

-- Check whether a statement list contains any `.oracleCall` (which may observe state).
mutual
  def stmtHasOracleCall : GameStmt → Bool
    | .oracleCall _ _ _ => true
    | .ite _ t f        => stmtsHasOracleCall t || stmtsHasOracleCall f
    | .loop _ _ _ b     => stmtsHasOracleCall b
    | _                 => false

  def stmtsHasOracleCall : List GameStmt → Bool
    | []      => false
    | s :: ss => stmtHasOracleCall s || stmtsHasOracleCall ss
end

-- Exact 1-to-1 mirror of Rust `is_locally_bound_in_stmts` (`R4-PRV-03`, `RT3-W1-06`):
-- verifies `v` is bound on EVERY path before any read (an `.ite` binds `v` after the branch
-- ONLY when BOTH `t` and `f` bind `v`; `.loop` never unconditionally binds `v` outside).
mutual
  def checkLocallyBoundStmt (v : String) (bound : Bool) : GameStmt → Bool × Bool
    | .assign w e =>
        if !bound && (exprFreeVars e).contains v then (false, bound)
        else (true, bound || (w == v))
    | .sample w _ =>
        (true, bound || (w == v))
    | .ite c t f =>
        if !bound && (exprFreeVars c).contains v then (false, bound)
        else
          let (okT, boundT) := checkLocallyBoundStmts v bound t
          let (okF, boundF) := checkLocallyBoundStmts v bound f
          if !okT || !okF then (false, bound)
          else (true, bound || (boundT && boundF))
    | .loop be _ iv b =>
        let readsV := match loopBoundVar be with
          | some u => u == v
          | none   => false
        if !bound && readsV then (false, bound)
        else if iv == v then (true, bound)
        else
          let (okB, _) := checkLocallyBoundStmts v bound b
          (okB, bound)
    | .oracleCall dst _ args =>
        if !bound && args.any (fun a => (exprFreeVars a).contains v) then (false, bound)
        else (true, bound || (dst == v))
    | .advCall dst _ args rs ws =>
        if !bound && (args.any (fun a => (exprFreeVars a).contains v) || rs.contains v) then
          (false, bound)
        else (true, bound || (dst == v) || ws.contains v)
    | .setFlag f =>
        (true, bound || (f == v))
    | .ret e =>
        if !bound && (exprFreeVars e).contains v then (false, bound)
        else (true, bound)

  def checkLocallyBoundStmts (v : String) (bound : Bool) : List GameStmt → Bool × Bool
    | [] => (true, bound)
    | s :: ss =>
        match s with
        | .ret e =>
            if !bound && (exprFreeVars e).contains v then (false, bound)
            else (true, bound)
        | _ =>
            let (ok1, bound1) := checkLocallyBoundStmt v bound s
            if !ok1 then (false, bound1)
            else checkLocallyBoundStmts v bound1 ss
end

/-- Check that `v` is locally bound (assigned or sampled) before any read on every path
    in `stmts`, matching Rust `is_locally_bound_in_stmts` 1-to-1 (`R4-PRV-03`, `RT3-W1-06`). -/
def isLocallyBoundInStmts (v : String) (stmts : List GameStmt) : Bool :=
  if !(stmtsWrites stmts).contains v then false
  else (checkLocallyBoundStmts v false stmts).1

/-- Find the domain of a previously sampled variable in a prefix of statements. -/
def lookupSampleDomain (v : String) : List GameStmt → Option Domain
  | [] => none
  | .sample x dom :: rest =>
      match lookupSampleDomain v rest with
      | some d => some d
      | none   => if x == v then some dom else none
  | _ :: rest => lookupSampleDomain v rest

/-- Infer the proven bit-width of variable `v` from a reversed statement prefix (`RT-W1-9`, `Opus R2-3`).
    Follows `.sample x (.bits n)` and `.assign x (.var u)` / `.assign x (.const ...)` chains
    by pure structural recursion on the reversed prefix (kernel-reducible by `by decide`),
    stopping immediately at any opaque `.oracleCall` (including inside `ite`/`loop`) and
    returning `none` (fail closed!) for any untracked or non-`Bits` variable. -/
def inferVarBitsRev (v : String) : List GameStmt → Option Nat
  | [] => none
  | .oracleCall _ _ _ :: _ => none
  | .advCall _ _ _ _ _ :: _ => none
  | .sample x dom :: earlier =>
      if x == v then
        match dom with
        | .bits n => some n
        | _ => none
      else inferVarBitsRev v earlier
  | .assign x rhs :: earlier =>
      if x == v then
        match rhs with
        | .var u => inferVarBitsRev u earlier
        | .const .zero => some 0
        | .const .one => some 1
        | _ => none
      else inferVarBitsRev v earlier
  | s :: earlier =>
      if stmtHasOpaqueEnvEffect s || (stmtWrites s).contains v then none
      else inferVarBitsRev v earlier

/-- Kernel-reducible check that `c < 2 ^ n` without invoking `@[irreducible] Nat.log2` (`RT-5-14`). -/
def natFitsInBits (c n : Nat) : Bool :=
  if n == 0 then c == 0
  else if decide (n ≥ 64) && decide (c < 18446744073709551616) then true
  else if decide (n ≤ 4096) then decide (c < 2 ^ n)
  else false

/-- Domain-preservation check for `bijectiveSample` (`R2-LEAN-05`, `RT-W1-9`, `RT-5-14`):
    ensures `fwdExpr` maps `dom` into `dom` (preventing domain escape such as `x ↦ x ^ 5` on `fin 3`
    or XORing a 256-bit secret alias `u = m` into a 1-bit key `k`).
    Strictly fail-closed: unknown/untyped variables are REJECTED (`none => false`). -/
def exprPreservesDomain (prefixStmts : List GameStmt) (dom : Domain)
    (paramVar : String) (fwdExpr : CryptoExpr) : Bool :=
  if fwdExpr == .var paramVar then true
  else
    match dom, fwdExpr with
    | .bits n, .binOp .xor l r =>
        let otherOpt : Option CryptoExpr :=
          if l == .var paramVar then some r
          else if r == .var paramVar then some l
          else none
        match otherOpt with
        | some (.const .zero) => true
        | some (.const .one) => decide (n ≥ 1)
        | some (.const (.nat c)) => natFitsInBits c n
        | some (.var u) =>
            match inferVarBitsRev u prefixStmts.reverse with
            | some n' => decide (n' ≤ n)
            | none => false
        | _ => false
    | _, _ => false

/-- Execute a single verified pRHL transformation step on `g`, returning `some g'` iff
    every soundness side-condition holds. -/
def applyPrhlStep (g : GameIr) (step : PrhlStep) : Option GameIr :=
  match step with
  | .alphaRename oldVar newVar =>
      if isBlankStr oldVar || isBlankStr newVar || oldVar == newVar ||
         g.params.contains oldVar || (gameAllVars g).contains newVar ||
         (!isLocallyBoundInStmts oldVar g.stmts ||
          stmtsHasOpaqueEnvEffect g.stmts ||
          containsKpTag oldVar || containsKpTag newVar) then
        none
      else
        some { g with
          privateState := g.privateState.map (fun s => if s == oldVar then newVar else s)
          stmts        := renameVarInStmts oldVar newVar g.stmts }
  | .deadAssignElim stmtIdx =>
      match g.stmts[stmtIdx]? with
      | some (.assign v _) | some (.sample v _) =>
          let tail := g.stmts.drop (stmtIdx + 1)
          if (stmtsReads tail).contains v || stmtsHasOpaqueEnvEffect tail then
            none
          else
            some { g with stmts := g.stmts.take stmtIdx ++ tail }
      | _ => none
  | .swapIndependent stmtIdx =>
      match g.stmts[stmtIdx]?, g.stmts[stmtIdx + 1]? with
      | some s1, some s2 =>
          if isPureLocalStmt s1 && isPureLocalStmt s2 then
            let r1 := stmtReads s1
            let w1 := stmtWrites s1
            let r2 := stmtReads s2
            let w2 := stmtWrites s2
            if listsDisjoint w1 r2 && listsDisjoint w1 w2 && listsDisjoint w2 r1 then
              some { g with stmts := g.stmts.take stmtIdx ++ [s2, s1] ++ g.stmts.drop (stmtIdx + 2) }
            else none
          else none
      | _, _ => none
  | .bijectiveSample stmtIdx var paramVar fwdExpr invExpr fwdInvSteps invFwdSteps =>
      if isBlankStr var || isBlankStr paramVar then none
      else
        match g.stmts[stmtIdx]? with
        | some (.sample v dom) =>
            if !(v == var && dom.isValid) then none
            else
              let pref := g.stmts.take stmtIdx
              let tail := g.stmts.drop (stmtIdx + 1)
              let tailWrites := stmtsWrites tail
              let fwdFree := (exprFreeVars fwdExpr).filter (· != paramVar)
              let invFree := (exprFreeVars invExpr).filter (· != paramVar)
              let tailHasOpaque := stmtsHasOpaqueEnvEffect tail
              if !exprPreservesDomain pref dom paramVar fwdExpr ||
                 tailWrites.contains var ||
                 tailHasOpaque ||
                 fwdFree.any (fun u => u == var || tailWrites.contains u) ||
                 invFree.any (fun u => u == var || tailWrites.contains u) then
                none
              else
                let comp1 := substVarInExpr paramVar invExpr fwdExpr
                let comp2 := substVarInExpr paramVar fwdExpr invExpr
                if CryptoExpr.replayCryptoExprSteps comp1 (.var paramVar) fwdInvSteps &&
                   CryptoExpr.replayCryptoExprSteps comp2 (.var paramVar) invFwdSteps then
                  let repExpr := substVarInExpr paramVar (.var var) fwdExpr
                  let tail' := substVarInStmts var repExpr tail
                  some { g with stmts := g.stmts.take (stmtIdx + 1) ++ tail' }
                else none
        | _ => none
  | .exprRewriteAt stmtIdx expectedRhs steps =>
      match g.stmts[stmtIdx]? with
      | some (.assign v e) =>
          if CryptoExpr.replayCryptoExprSteps e expectedRhs steps then
            some { g with stmts := g.stmts.take stmtIdx ++ [.assign v expectedRhs] ++ g.stmts.drop (stmtIdx + 1) }
          else none
      | some (.ret e) =>
          if CryptoExpr.replayCryptoExprSteps e expectedRhs steps then
            some { g with stmts := g.stmts.take stmtIdx ++ [.ret expectedRhs] ++ g.stmts.drop (stmtIdx + 1) }
          else none
      | some (.ite c t f) =>
          if CryptoExpr.replayCryptoExprSteps c expectedRhs steps then
            some { g with stmts := g.stmts.take stmtIdx ++ [.ite expectedRhs t f] ++ g.stmts.drop (stmtIdx + 1) }
          else none
      | _ => none
  | .inlineCall stmtIdx callee =>
      if !callee.isValid then none
      else
        match inlineOracleAt g.stmts stmtIdx callee (g.params ++ g.privateState) with
        | some newStmts =>
            some { g with
              privateState := g.privateState ++ callee.privateState
              stmts        := newStmts }
        | none => none
  | .loopUnroll stmtIdx =>
      match g.stmts[stmtIdx]? with
      | some (.loop be boundVal idxVar body) =>
          let tail := g.stmts.drop (stmtIdx + 1)
          if !isBlankStr idxVar && decide (0 < boundVal) && decide (boundVal ≤ 16) &&
             !(stmtsReads tail).contains idxVar &&
             (trimUnicode be == toString boundVal &&
              !(stmtsWrites body).contains idxVar &&
              !(stmtsHasOpaqueEnvEffect body || stmtsHasOpaqueEnvEffect tail)) then
            let unrolled := (List.range boundVal).flatMap (fun i =>
              substVarInStmts idxVar (.const (.nat i)) body)
            some { g with stmts := g.stmts.take stmtIdx ++ unrolled ++ tail }
          else none
      | _ => none
  | .branchCollapse stmtIdx =>
      match g.stmts[stmtIdx]? with
      | some (.ite cond t f) =>
          if cond == .const .one then
            some { g with stmts := g.stmts.take stmtIdx ++ t ++ g.stmts.drop (stmtIdx + 1) }
          else if cond == .const .zero then
            some { g with stmts := g.stmts.take stmtIdx ++ f ++ g.stmts.drop (stmtIdx + 1) }
          else if t == f then
            some { g with stmts := g.stmts.take stmtIdx ++ t ++ g.stmts.drop (stmtIdx + 1) }
          else none
      | _ => none

/-- Fold `applyPrhlStep` across a list of `PrhlStep`s. -/
def replayPrhlStepsList (g : GameIr) : List PrhlStep → Option GameIr
  | []      => some g
  | s :: ss =>
      match applyPrhlStep g s with
      | some g' => replayPrhlStepsList g' ss
      | none    => none

/-- Verify a pRHL program-equivalence trace from `gFrom` to `gTo`:
    validates both games, replays all `steps` via `applyPrhlStep`, and checks
    `params`, `privateState`, and `stmts` (`W1-P2-12`). -/
def replayPrhlSteps (gFrom gTo : GameIr) (steps : List PrhlStep) : Bool :=
  gFrom.isValid && gTo.isValid &&
  match replayPrhlStepsList gFrom steps with
  | some gFinal =>
      gFinal.isValid &&
      gFinal.params == gTo.params &&
      gFinal.privateState == gTo.privateState &&
      gFinal.stmts == gTo.stmts
  | none        => false

/-!
## 5. Syntactic Identical-Until-Bad Checker (`isIdenticalUntilBad`)
-/

-- Verify `flag` is strictly monotonic (never reset or overwritten with non-`1`).
mutual
  def isFlagMonotonicStmt (flag : String) : GameStmt → Bool
    | .assign v e           => if v == flag then e == .const .one else true
    | .sample v _           => v != flag
    | .oracleCall dst _ _   => dst != flag
    | .advCall dst _ _ _ ws => dst != flag && !ws.contains flag
    | .setFlag _            => true
    | .ret _                => true
    | .ite _ t f            => isFlagMonotonicStmts flag t && isFlagMonotonicStmts flag f
    | .loop _ _ iv b        => iv != flag && isFlagMonotonicStmts flag b

  def isFlagMonotonicStmts (flag : String) : List GameStmt → Bool
    | []      => true
    | s :: ss => isFlagMonotonicStmt flag s && isFlagMonotonicStmts flag ss
end

-- Check whether `flag` is ever set inside a statement list.
mutual
  def containsFlagSetStmt (flag : String) : GameStmt → Bool
    | .setFlag f              => f == flag
    | .assign v (.const .one) => v == flag
    | .ite _ t f              => containsFlagSet flag t || containsFlagSet flag f
    | .loop _ _ _ b           => containsFlagSet flag b
    | _                       => false

  def containsFlagSet (flag : String) : List GameStmt → Bool
    | []      => false
    | s :: ss => containsFlagSetStmt flag s || containsFlagSet flag ss
end

-- Check whether a statement list unconditionally guarantees `flag` is set.
mutual
  def stmtGuaranteesBad (flag : String) : GameStmt → Bool
    | .setFlag f              => f == flag
    | .assign v (.const .one) => v == flag
    | .ite _ t f              => stmtsGuaranteeBad flag t && stmtsGuaranteeBad flag f
    | _                       => false

  def stmtsGuaranteeBad (flag : String) : List GameStmt → Bool
    | []      => false
    | s :: ss => stmtGuaranteesBad flag s || stmtsGuaranteeBad flag ss
end

-- Syntactic identical-until-bad comparison of two statement lists with respect to `flag`,
-- written by structural recursion so Lean 4's kernel `by decide` reduces it directly.
-- Returns `some badOut` iff the lists are identical until `flag` is guaranteed set, where
-- `badOut` records whether `flag` is guaranteed set upon exiting the block.
mutual
  def stmtPairIdenticalUntilBad (flag : String) : GameStmt → GameStmt → Option Bool
    | .ite c1 t1 e1, .ite c2 t2 e2 =>
        if c1 == c2 && t1 == t2 && e1 == e2 then
          some (stmtsGuaranteeBad flag t1 && stmtsGuaranteeBad flag e1)
        else if c1 == c2 then
          if c1 == .var flag then
            stmtsIdenticalUntilBad flag false e1 e2
          else
            match stmtsIdenticalUntilBad flag false t1 t2,
                  stmtsIdenticalUntilBad flag false e1 e2 with
            | some tb, some eb => some (tb && eb)
            | _, _             => none
        else none
    | .loop be1 bv1 iv1 b1, .loop be2 bv2 iv2 b2 =>
        if be1 == be2 && bv1 == bv2 && iv1 == iv2 then
          if b1 == b2 then some false
          else
            match stmtsIdenticalUntilBad flag false b1 b2 with
            | some _ => some false
            | none   => none
        else none
    | a, b =>
        if a == b then
          let nowBad := match a with
            | .setFlag f              => f == flag
            | .assign v (.const .one) => v == flag
            | _                       => false
          some nowBad
        else none

  def stmtsIdenticalUntilBad (flag : String) (badGuaranteed : Bool) :
      List GameStmt → List GameStmt → Option Bool
    | [], [] => some badGuaranteed
    | [], _ :: _ => if badGuaranteed then some true else none
    | _ :: _, [] => if badGuaranteed then some true else none
    | a :: as, b :: bs =>
        if badGuaranteed then some true
        else
          match stmtPairIdenticalUntilBad flag a b with
          | some nowBad => stmtsIdenticalUntilBad flag nowBad as bs
          | none        => none
end

/-- Top-level syntactic identical-until-bad check between `gFrom` and `gTo` on `flag`. -/
def isIdenticalUntilBad (gFrom gTo : GameIr) (flag : String) : Bool :=
  !isBlankStr flag &&
  gFrom.params == gTo.params &&
  !(gFrom.params.contains flag || gTo.params.contains flag) &&
  isFlagMonotonicStmts flag gFrom.stmts &&
  isFlagMonotonicStmts flag gTo.stmts &&
  (containsFlagSet flag gFrom.stmts || containsFlagSet flag gTo.stmts) &&
  (stmtsIdenticalUntilBad flag false gFrom.stmts gTo.stmts).isSome

end GameIr

end ProofOven.Kernel
