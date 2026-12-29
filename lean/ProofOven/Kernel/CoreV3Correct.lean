/-
  ProofOven.Kernel.CoreV3Correct
  Phase 11 Step 7 (Wave 7) — Tier D L3 scheme correctness certificates for
  hand-written `decrypt` methods.

  Pure core Lean 4 (zero Mathlib, zero `sorry`, only `[propext, Quot.sound]`).
-/

namespace ProofOven.Kernel.CoreV3Correct

/-! ## 1. Core Values, Domains, Expressions -/

inductive CVal where
  | nat (n : Nat)
  | bool (b : Bool)
  | pair (a b : CVal)
  | list (xs : List CVal)
  | err
  deriving Repr

mutual
def cvalDecEq : (a b : CVal) → Decidable (a = b)
  | .nat x, .nat y =>
    if h : x = y then isTrue (by rw [h])
    else isFalse (by intro he; exact h (by cases he; rfl))
  | .nat _, .bool _ => isFalse (by intro he; cases he)
  | .nat _, .pair _ _ => isFalse (by intro he; cases he)
  | .nat _, .list _ => isFalse (by intro he; cases he)
  | .nat _, .err => isFalse (by intro he; cases he)
  | .bool x, .bool y =>
    if h : x = y then isTrue (by rw [h])
    else isFalse (by intro he; exact h (by cases he; rfl))
  | .bool _, .nat _ => isFalse (by intro he; cases he)
  | .bool _, .pair _ _ => isFalse (by intro he; cases he)
  | .bool _, .list _ => isFalse (by intro he; cases he)
  | .bool _, .err => isFalse (by intro he; cases he)
  | .pair a1 b1, .pair a2 b2 =>
    match cvalDecEq a1 a2, cvalDecEq b1 b2 with
    | isTrue ha, isTrue hb => isTrue (by rw [ha, hb])
    | isFalse ha, _ => isFalse (by intro he; exact ha (by cases he; rfl))
    | _, isFalse hb => isFalse (by intro he; exact hb (by cases he; rfl))
  | .pair _ _, .nat _ => isFalse (by intro he; cases he)
  | .pair _ _, .bool _ => isFalse (by intro he; cases he)
  | .pair _ _, .list _ => isFalse (by intro he; cases he)
  | .pair _ _, .err => isFalse (by intro he; cases he)
  | .list xs, .list ys =>
    match cvalListDecEq xs ys with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by intro he; exact h (by cases he; rfl))
  | .list _, .nat _ => isFalse (by intro he; cases he)
  | .list _, .bool _ => isFalse (by intro he; cases he)
  | .list _, .pair _ _ => isFalse (by intro he; cases he)
  | .list _, .err => isFalse (by intro he; cases he)
  | .err, .err => isTrue rfl
  | .err, .nat _ => isFalse (by intro he; cases he)
  | .err, .bool _ => isFalse (by intro he; cases he)
  | .err, .pair _ _ => isFalse (by intro he; cases he)
  | .err, .list _ => isFalse (by intro he; cases he)

def cvalListDecEq : (xs ys : List CVal) → Decidable (xs = ys)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro h; cases h)
  | _ :: _, [] => isFalse (by intro h; cases h)
  | x :: xs, y :: ys =>
    match cvalDecEq x y, cvalListDecEq xs ys with
    | isTrue hx, isTrue hxs => isTrue (by rw [hx, hxs])
    | isFalse hx, _ => isFalse (by intro h; exact hx (by cases h; rfl))
    | _, isFalse hxs => isFalse (by intro h; exact hxs (by cases h; rfl))
end

instance : DecidableEq CVal := cvalDecEq
instance : BEq CVal := ⟨fun a b => decide (a = b)⟩

inductive CDomain where
  | nat (bound : Nat)
  | bool
  | pair (a b : CDomain)
  | listOf (elem : CDomain) (len : Option Nat)
  | anyNat
  deriving Repr, DecidableEq

inductive CExpr where
  | var (name : String)
  | natLit (n : Nat)
  | boolLit (b : Bool)
  | pair (a b : CExpr)
  | fst (e : CExpr)
  | snd (e : CExpr)
  | listNil
  | listCons (head tail : CExpr)
  | mapList (var : String) (list : CExpr) (body : CExpr)
  | mapRange (var : String) (bound : CExpr) (body : CExpr)
  | zipMap (varA : String) (varB : String) (listA : CExpr) (listB : CExpr) (body : CExpr)
  | len (e : CExpr)
  | index (e : CExpr) (i : CExpr)
  | add (a b : CExpr)
  | sub (a b : CExpr)
  | mul (a b : CExpr)
  | mod (a b : CExpr)
  | xor (a b : CExpr)
  | bitAnd (a b : CExpr)
  | bitOr (a b : CExpr)
  | shl (a b : CExpr)
  | shr (a b : CExpr)
  | eq (a b : CExpr)
  | lt (a b : CExpr)
  | le (a b : CExpr)
  | bnot (e : CExpr)
  | band (a b : CExpr)
  | bor (a b : CExpr)
  | ite (c t f : CExpr)
  | letIn (name : String) (value : CExpr) (body : CExpr)
  | modAdd (a b : CExpr) (q : Nat)
  | modSub (a b : CExpr) (q : Nat)
  | err
  deriving Repr, DecidableEq

structure CCMethod where
  params : List String
  body : CExpr
  precondition : Option CExpr
  deriving Repr, DecidableEq

inductive CCKind where
  | symEnc
  | blockCipher
  | pke
  | kem
  | codec
  deriving Repr, DecidableEq

structure CCScheme where
  schemeName : String
  kind : CCKind
  keyDomain : CDomain
  msgDomain : CDomain
  encrypt : CCMethod
  decrypt : CCMethod
  deriving Repr, DecidableEq

/-! ## 2. Environment and Expression Semantics -/

def envSet (env : String → CVal) (k : String) (v : CVal) : String → CVal :=
  fun x => if x == k then v else env x

def bindParams : List String → List CVal → (String → CVal) → (String → CVal)
  | [], _, env => env
  | p :: ps, a :: args, env => bindParams ps args (envSet env p a)
  | _ :: _, [], env => env

def evalExpr (env : String → CVal) : CExpr → CVal
  | .var name => env name
  | .natLit n => .nat n
  | .boolLit b => .bool b
  | .pair a b => .pair (evalExpr env a) (evalExpr env b)
  | .fst e =>
    match evalExpr env e with
    | .pair x _ => x
    | _ => .err
  | .snd e =>
    match evalExpr env e with
    | .pair _ y => y
    | _ => .err
  | .listNil => .list []
  | .listCons head tail =>
    match evalExpr env head, evalExpr env tail with
    | x, .list xs => .list (x :: xs)
    | _, _ => .err
  | .mapList var list body =>
    match evalExpr env list with
    | .list xs => .list (xs.map (fun x => evalExpr (envSet env var x) body))
    | _ => .err
  | .mapRange var bound body =>
    match evalExpr env bound with
    | .nat n => .list ((List.range n).map (fun i => evalExpr (envSet env var (.nat i)) body))
    | _ => .err
  | .zipMap varA varB listA listB body =>
    match evalExpr env listA, evalExpr env listB with
    | .list xs, .list ys =>
      .list (List.zipWith (fun a b => evalExpr (envSet (envSet env varA a) varB b) body) xs ys)
    | _, _ => .err
  | .len e =>
    match evalExpr env e with
    | .list xs => .nat xs.length
    | _ => .err
  | .index e i =>
    match evalExpr env e, evalExpr env i with
    | .list xs, .nat idx => xs.getD idx .err
    | _, _ => .err
  | .add a b =>
    match evalExpr env a, evalExpr env b with
    | .nat x, .nat y => .nat (x + y)
    | _, _ => .err
  | .sub a b =>
    match evalExpr env a, evalExpr env b with
    | .nat x, .nat y => .nat (x - y)
    | _, _ => .err
  | .mul a b =>
    match evalExpr env a, evalExpr env b with
    | .nat x, .nat y => .nat (x * y)
    | _, _ => .err
  | .mod a b =>
    match evalExpr env a, evalExpr env b with
    | .nat x, .nat y => if y == 0 then .err else .nat (x % y)
    | _, _ => .err
  | .xor a b =>
    match evalExpr env a, evalExpr env b with
    | .nat x, .nat y => .nat (x ^^^ y)
    | _, _ => .err
  | .bitAnd a b =>
    match evalExpr env a, evalExpr env b with
    | .nat x, .nat y => .nat (x &&& y)
    | _, _ => .err
  | .bitOr a b =>
    match evalExpr env a, evalExpr env b with
    | .nat x, .nat y => .nat (x ||| y)
    | _, _ => .err
  | .shl a b =>
    match evalExpr env a, evalExpr env b with
    | .nat x, .nat y => .nat (x <<< y)
    | _, _ => .err
  | .shr a b =>
    match evalExpr env a, evalExpr env b with
    | .nat x, .nat y => .nat (x >>> y)
    | _, _ => .err
  | .eq a b => .bool (evalExpr env a == evalExpr env b)
  | .lt a b =>
    match evalExpr env a, evalExpr env b with
    | .nat x, .nat y => .bool (x < y)
    | _, _ => .err
  | .le a b =>
    match evalExpr env a, evalExpr env b with
    | .nat x, .nat y => .bool (x ≤ y)
    | _, _ => .err
  | .bnot e =>
    match evalExpr env e with
    | .bool b => .bool (!b)
    | _ => .err
  | .band a b =>
    match evalExpr env a, evalExpr env b with
    | .bool x, .bool y => .bool (x && y)
    | _, _ => .err
  | .bor a b =>
    match evalExpr env a, evalExpr env b with
    | .bool x, .bool y => .bool (x || y)
    | _, _ => .err
  | .ite c t f =>
    match evalExpr env c with
    | .bool true => evalExpr env t
    | .bool false => evalExpr env f
    | _ => .err
  | .letIn name value body =>
    evalExpr (envSet env name (evalExpr env value)) body
  | .modAdd a b q =>
    match evalExpr env a, evalExpr env b with
    | .nat x, .nat y => if q == 0 then .err else .nat ((x + y) % q)
    | _, _ => .err
  | .modSub a b q =>
    match evalExpr env a, evalExpr env b with
    | .nat x, .nat y => if q == 0 then .err else .nat ((x + q - (y % q)) % q)
    | _, _ => .err
  | .err => .err

def evalMethod (m : CCMethod) (args : List CVal) : CVal :=
  evalExpr (bindParams m.params args (fun _ => .err)) m.body

def evalPre (m : CCMethod) (args : List CVal) : Bool :=
  match m.precondition with
  | none => true
  | some e => evalExpr (bindParams m.params args (fun _ => .err)) e == .bool true

/-! ## 3. Domain Membership and Finite Enumeration -/

def domainHolds : CDomain → CVal → Prop
  | .nat bound, v => ∃ n, v = .nat n ∧ n < bound
  | .bool, v => ∃ b, v = .bool b
  | .pair a b, v => ∃ x y, v = .pair x y ∧ domainHolds a x ∧ domainHolds b y
  | .listOf elem none, v => ∃ xs, v = .list xs ∧ ∀ x, x ∈ xs → domainHolds elem x
  | .listOf elem (some n), v =>
    ∃ xs, v = .list xs ∧ xs.length = n ∧ ∀ x, x ∈ xs → domainHolds elem x
  | .anyNat, v => ∃ n, v = .nat n

def domainNatOnly : CDomain → Bool
  | .nat _ => true
  | .anyNat => true
  | _ => false

def domainIsListNat (d : CDomain) : Bool :=
  match d with
  | .listOf elem _ => domainNatOnly elem
  | _ => false

def domainIsListNatLen (d : CDomain) (n : Nat) : Bool :=
  match d with
  | .listOf elem (some l) => domainNatOnly elem && l == n
  | _ => false

def domainIsListBelowLen (q n : Nat) (d : CDomain) : Bool :=
  match d with
  | .listOf elem (some l) =>
    match elem with
    | .nat bound => bound ≤ q && l == n
    | _ => false
  | _ => false

def domainNatBelow (q : Nat) (d : CDomain) : Bool :=
  match d with
  | .nat bound => bound ≤ q
  | _ => false

def listCartesian (vals : List CVal) : Nat → List (List CVal)
  | 0 => [[]]
  | n + 1 =>
    (listCartesian vals n).flatMap (fun tail => vals.map (fun x => x :: tail))

def CDomain.finiteValues : CDomain → Option (List CVal)
  | .nat bound => some ((List.range bound).map .nat)
  | .bool => some [.bool false, .bool true]
  | .pair a b =>
    match a.finiteValues, b.finiteValues with
    | some xs, some ys => some (xs.flatMap (fun x => ys.map (fun y => .pair x y)))
    | _, _ => none
  | .listOf elem (some n) =>
    match elem.finiteValues with
    | some xs => some ((listCartesian xs n).map .list)
    | none => none
  | .listOf _ none => none
  | .anyNat => none

def domainSizeCapped (cap : Nat) : CDomain → Option Nat
  | .nat bound => if bound ≤ cap then some bound else none
  | .bool => if 2 ≤ cap then some 2 else none
  | .pair a b =>
    match domainSizeCapped cap a, domainSizeCapped cap b with
    | some sa, some sb =>
      let p := sa * sb
      if p ≤ cap then some p else none
    | _, _ => none
  | .listOf elem (some n) =>
    match domainSizeCapped cap elem with
    | some se =>
      let p := se ^ n
      if p ≤ cap then some p else none
    | none => none
  | .listOf _ none => none
  | .anyNat => none

theorem listCartesian_sound {vals : List CVal} :
    ∀ n ys, ys ∈ listCartesian vals n →
      ys.length = n ∧ ∀ v, v ∈ ys → v ∈ vals := by
  intro n
  induction n with
  | zero =>
    intro ys hys
    simp [listCartesian] at hys
    subst hys
    exact ⟨rfl, by simp⟩
  | succ n ih =>
    intro ys hys
    simp only [listCartesian, List.mem_flatMap, List.mem_map] at hys
    rcases hys with ⟨tail, htail, x, hx, rfl⟩
    obtain ⟨hlen, hmem⟩ := ih tail htail
    constructor
    · simp [hlen]
    · intro v hv
      simp at hv
      rcases hv with rfl | hv
      · exact hx
      · exact hmem v hv

theorem listCartesian_complete {vals : List CVal} :
    ∀ n ys, ys.length = n → (∀ v, v ∈ ys → v ∈ vals) →
      ys ∈ listCartesian vals n := by
  intro n
  induction n with
  | zero =>
    intro ys hlen _
    cases ys with
    | nil => simp [listCartesian]
    | cons head tail => simp only [List.length_cons] at hlen; exact False.elim (Nat.succ_ne_zero tail.length hlen)
  | succ n ih =>
    intro ys hlen hmem
    cases ys with
    | nil => simp only [List.length_nil] at hlen; exact False.elim (Nat.succ_ne_zero n hlen.symm)
    | cons x xs =>
      have hxslen : xs.length = n := by simpa using hlen
      simp only [listCartesian, List.mem_flatMap, List.mem_map]
      refine ⟨xs, ih xs hxslen (fun v hv => hmem v (by simp [hv])), x, ?_, rfl⟩
      exact hmem x (by simp)

theorem finiteValues_mem {d : CDomain} {vals : List CVal}
    (h : d.finiteValues = some vals) :
    ∀ v, domainHolds d v ↔ v ∈ vals := by
  induction d generalizing vals with
  | nat bound =>
    intro v
    simp [CDomain.finiteValues] at h
    subst h
    simp only [domainHolds, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨n, rfl, hn⟩; exact ⟨n, hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩; exact ⟨n, rfl, hn⟩
  | bool =>
    intro v
    simp [CDomain.finiteValues] at h
    subst h
    simp only [domainHolds, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨b, rfl⟩
      cases b <;> simp
    · intro hv
      rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩
  | pair a b ihA ihB =>
    intro v
    simp only [CDomain.finiteValues] at h
    cases ha : a.finiteValues with
    | none => rw [ha] at h; cases h
    | some xs =>
      cases hb : b.finiteValues with
      | none => rw [ha, hb] at h; cases h
      | some ys =>
        rw [ha, hb] at h
        simp only [Option.some.injEq] at h
        subst h
        simp only [domainHolds, List.mem_flatMap, List.mem_map]
        constructor
        · rintro ⟨x, y, rfl, hx, hy⟩
          have hx' := (ihA ha x).mp hx
          have hy' := (ihB hb y).mp hy
          exact ⟨x, hx', y, hy', rfl⟩
        · rintro ⟨x, hx, y, hy, rfl⟩
          exact ⟨x, y, rfl, (ihA ha x).mpr hx, (ihB hb y).mpr hy⟩
  | listOf elem len ih =>
    intro v
    cases len with
    | none => simp [CDomain.finiteValues] at h
    | some n =>
      simp only [CDomain.finiteValues] at h
      cases he : elem.finiteValues with
      | none => rw [he] at h; cases h
      | some xs =>
        rw [he] at h
        simp only [Option.some.injEq] at h
        subst h
        simp only [domainHolds, List.mem_map]
        constructor
        · rintro ⟨ys, rfl, hlen, hmem⟩
          refine ⟨ys, ?_, rfl⟩
          apply listCartesian_complete n ys hlen
          intro y hy
          exact (ih he y).mp (hmem y hy)
        · rintro ⟨ys, hys, rfl⟩
          obtain ⟨hlen, hmem⟩ := listCartesian_sound n ys hys
          exact ⟨ys, rfl, hlen, fun y hy => (ih he y).mpr (hmem y hy)⟩
  | anyNat =>
    intro v
    simp [CDomain.finiteValues] at h

theorem domainNatOnly_sound {d : CDomain} (h : domainNatOnly d = true) :
    ∀ v, domainHolds d v → ∃ n, v = .nat n := by
  cases d with
  | nat bound =>
    intro v hv
    rcases hv with ⟨n, rfl, _⟩
    exact ⟨n, rfl⟩
  | anyNat =>
    intro v hv
    rcases hv with ⟨n, rfl⟩
    exact ⟨n, rfl⟩
  | bool => simp [domainNatOnly] at h
  | pair _ _ => simp [domainNatOnly] at h
  | listOf _ _ => simp [domainNatOnly] at h

theorem domainNatBelow_sound {q : Nat} {d : CDomain} (h : domainNatBelow q d = true) :
    ∀ v, domainHolds d v → ∃ n, v = .nat n ∧ n < q := by
  cases d with
  | nat bound =>
    simp only [domainNatBelow, decide_eq_true_eq] at h
    intro v hv
    rcases hv with ⟨n, rfl, hn⟩
    exact ⟨n, rfl, by omega⟩
  | bool => simp [domainNatBelow] at h
  | pair _ _ => simp [domainNatBelow] at h
  | listOf _ _ => simp [domainNatBelow] at h
  | anyNat => simp [domainNatBelow] at h

theorem domainListElem_sound {elem : CDomain} {len : Option Nat} {v : CVal}
    (hv : domainHolds (.listOf elem len) v) :
    ∃ xs, v = .list xs ∧ (match len with | some n => xs.length = n | none => True) ∧
      ∀ x, x ∈ xs → domainHolds elem x := by
  cases len with
  | none =>
    rcases hv with ⟨xs, rfl, hmem⟩
    exact ⟨xs, rfl, trivial, hmem⟩
  | some n =>
    rcases hv with ⟨xs, rfl, hlen, hmem⟩
    exact ⟨xs, rfl, hlen, hmem⟩


/-! ## 4. Helper Lemmas for Algebraic Families -/

theorem envSet_eq (env : String → CVal) (k : String) (v : CVal) :
    envSet env k v k = v := by
  simp [envSet]

theorem envSet_ne (env : String → CVal) (k x : String) (v : CVal) (h : x ≠ k) :
    envSet env k v x = env x := by
  simp [envSet, h]

theorem nat_xor_cancel (a b : Nat) : (a ^^^ b) ^^^ b = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem evalExpr_xor_canon (env : String → CVal) (a b : CExpr) :
    evalExpr env (.xor a b) =
      match evalExpr env a, evalExpr env b with
      | .nat x, .nat y => .nat (x ^^^ y)
      | _, _ => .err := rfl

theorem evalExpr_xor_swapped (env : String → CVal) (a b : CExpr) :
    evalExpr env (.xor b a) =
      match evalExpr env a, evalExpr env b with
      | .nat x, .nat y => .nat (x ^^^ y)
      | _, _ => .err := by
  simp only [evalExpr]
  cases ha : evalExpr env a with
  | nat x =>
    cases hb : evalExpr env b with
    | nat y => simp [Nat.xor_comm]
    | _ => rfl
  | _ =>
    cases evalExpr env b <;> rfl

theorem evalExpr_xor_comm (env : String → CVal) (a b : CExpr) :
    evalExpr env (.xor a b) = evalExpr env (.xor b a) := by
  rw [evalExpr_xor_canon, evalExpr_xor_swapped]

def bodyXor (e a b : CExpr) : Bool :=
  decide (e = .xor a b) || decide (e = .xor b a)

theorem eval_bodyXor {env : String → CVal} {e a b : CExpr}
    (h : bodyXor e a b = true) :
    evalExpr env e =
      match evalExpr env a, evalExpr env b with
      | .nat x, .nat y => .nat (x ^^^ y)
      | _, _ => .err := by
  simp [bodyXor] at h
  rcases h with h | h
  · subst h; exact evalExpr_xor_canon env a b
  · subst h; exact evalExpr_xor_swapped env a b

def bodyMapListXor (e listE a b : CExpr) : Bool :=
  decide (e = .mapList "x" listE (.xor a b)) ||
  decide (e = .mapList "x" listE (.xor b a))

theorem eval_bodyMapListXor {env : String → CVal} {e listE a b : CExpr}
    (h : bodyMapListXor e listE a b = true) :
    evalExpr env e =
      match evalExpr env listE with
      | .list xs =>
        .list (xs.map (fun v => evalExpr (envSet env "x" v) (.xor a b)))
      | _ => .err := by
  simp [bodyMapListXor] at h
  rcases h with h | h
  · subst h; rfl
  · subst h
    simp only [evalExpr]
    cases evalExpr env listE with
    | list xs =>
      apply congrArg CVal.list
      apply List.map_congr_left
      intro v _
      exact (evalExpr_xor_comm (envSet env "x" v) a b).symm
    | _ => rfl

def bodyZipMapXor (e listA listB a b : CExpr) : Bool :=
  decide (e = .zipMap "x" "y" listA listB (.xor a b)) ||
  decide (e = .zipMap "x" "y" listA listB (.xor b a))

theorem zipWith_fun_congr {α β γ : Type} {f g : α → β → γ}
    (h : ∀ a b, f a b = g a b) : ∀ xs ys, List.zipWith f xs ys = List.zipWith g xs ys := by
  intro xs
  induction xs with
  | nil => intro ys; cases ys <;> rfl
  | cons x xs ih =>
    intro ys
    cases ys with
    | nil => rfl
    | cons y ys => simp [List.zipWith, h x y, ih ys]

theorem eval_bodyZipMapXor {env : String → CVal} {e listA listB a b : CExpr}
    (h : bodyZipMapXor e listA listB a b = true) :
    evalExpr env e =
      match evalExpr env listA, evalExpr env listB with
      | .list xs, .list ys =>
        .list (List.zipWith (fun x y => evalExpr (envSet (envSet env "x" x) "y" y) (.xor a b)) xs ys)
      | _, _ => .err := by
  simp [bodyZipMapXor] at h
  rcases h with h | h
  · subst h; rfl
  · subst h
    simp only [evalExpr]
    cases evalExpr env listA with
    | list xs =>
      cases evalExpr env listB with
      | list ys =>
        apply congrArg CVal.list
        apply zipWith_fun_congr
        intro x y
        exact (evalExpr_xor_comm (envSet (envSet env "x" x) "y" y) a b).symm
      | _ => rfl
    | _ => rfl

def xorStep (k : Nat) : CVal → CVal
  | .nat n => .nat (n ^^^ k)
  | _ => .err

theorem xorStep_invol (v : CVal) (k : Nat) (h : ∃ n, v = .nat n) :
    xorStep k (xorStep k v) = v := by
  rcases h with ⟨n, rfl⟩
  simp [xorStep, nat_xor_cancel]

theorem xorStep_map_invol (xs : List CVal) (k : Nat)
    (h : ∀ x, x ∈ xs → ∃ n, x = .nat n) :
    (xs.map (xorStep k)).map (xorStep k) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs : ∀ y, y ∈ xs → ∃ n, y = .nat n := fun y hy => h y (by simp [hy])
    simp [xorStep_invol x k hx, ih hxs]

def xorPair : CVal → CVal → CVal
  | .nat x, .nat y => .nat (x ^^^ y)
  | _, _ => .err

theorem xorPair_invol (a b : CVal) (ha : ∃ n, a = .nat n) (hb : ∃ n, b = .nat n) :
    xorPair (xorPair a b) b = a := by
  rcases ha with ⟨m, rfl⟩
  rcases hb with ⟨n, rfl⟩
  simp [xorPair, nat_xor_cancel]

theorem xorZip_invol : ∀ (xs ys : List CVal), xs.length = ys.length →
    (∀ x, x ∈ xs → ∃ n, x = .nat n) →
    (∀ y, y ∈ ys → ∃ n, y = .nat n) →
    List.zipWith xorPair (List.zipWith xorPair xs ys) ys = xs := by
  intro xs
  induction xs with
  | nil =>
    intro ys hlen _ _
    cases ys with
    | nil => rfl
    | cons y0 ys0 => simp only [List.length_cons, List.length_nil] at hlen; exact False.elim (Nat.succ_ne_zero ys0.length hlen.symm)
  | cons x xs ih =>
    intro ys hlen hx hy
    cases ys with
    | nil => simp only [List.length_nil, List.length_cons] at hlen; exact False.elim (Nat.succ_ne_zero xs.length hlen)
    | cons y ys =>
      have hlen' : xs.length = ys.length := by simpa using hlen
      simp only [List.zipWith, List.cons.injEq]
      constructor
      · exact xorPair_invol x y (hx x (by simp)) (hy y (by simp))
      · exact ih ys hlen' (fun v hv => hx v (by simp [hv])) (fun v hv => hy v (by simp [hv]))

theorem nat_mod_add_sub (q m k : Nat) (hq : 0 < q) (hm : m < q) :
    (((m + k) % q + q - (k % q)) % q) = m := by
  have hr : k % q < q := Nat.mod_lt k hq
  have h1 : (m + k) % q = (m + k % q) % q := by
    rw [← Nat.add_mod_mod]
  rw [h1]
  by_cases hlt : m + k % q < q
  · rw [Nat.mod_eq_of_lt hlt]
    have h2 : m + k % q + q - k % q = m + q := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
  · have hge : q ≤ m + k % q := by omega
    rw [Nat.mod_eq_sub_mod hge]
    rw [Nat.mod_eq_of_lt (show m + k % q - q < q by omega)]
    rw [show m + k % q - q + q - k % q = m by omega]
    rw [Nat.mod_eq_of_lt hm]

def addStep (q : Nat) (k : Nat) : CVal → CVal
  | .nat n => if q == 0 then .err else .nat ((n + k) % q)
  | _ => .err

def subStep (q : Nat) (k : Nat) : CVal → CVal
  | .nat n => if q == 0 then .err else .nat ((n + q - (k % q)) % q)
  | _ => .err

theorem addStep_subStep_cancel (v : CVal) (q k : Nat) (hq : 0 < q) (hv : ∃ n, v = .nat n ∧ n < q) :
    subStep q k (addStep q k v) = v := by
  rcases hv with ⟨n, rfl, hn⟩
  have hq0 : (q == 0) = false := by simp; exact Nat.ne_of_gt hq
  simp only [addStep, subStep, hq0, Bool.false_eq_true, ↓reduceIte]
  rw [nat_mod_add_sub q n k hq hn]

theorem addStep_map_subStep_map_cancel (xs : List CVal) (q k : Nat) (hq : 0 < q)
    (h : ∀ x, x ∈ xs → ∃ n, x = .nat n ∧ n < q) :
    (xs.map (addStep q k)).map (subStep q k) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs : ∀ y, y ∈ xs → ∃ n, y = .nat n ∧ n < q := fun y hy => h y (by simp [hy])
    simp [addStep_subStep_cancel x q k hq hx, ih hxs]

def addPair (q : Nat) : CVal → CVal → CVal
  | .nat x, .nat y => if q == 0 then .err else .nat ((x + y) % q)
  | _, _ => .err

def subPair (q : Nat) : CVal → CVal → CVal
  | .nat x, .nat y => if q == 0 then .err else .nat ((x + q - (y % q)) % q)
  | _, _ => .err

theorem addPair_subPair_cancel (a b : CVal) (q : Nat) (hq : 0 < q)
    (ha : ∃ n, a = .nat n ∧ n < q) (hb : ∃ n, b = .nat n) :
    subPair q (addPair q a b) b = a := by
  rcases ha with ⟨m, rfl, hm⟩
  rcases hb with ⟨k, rfl⟩
  have hq0 : (q == 0) = false := by simp; exact Nat.ne_of_gt hq
  simp only [addPair, subPair, hq0, Bool.false_eq_true, ↓reduceIte]
  rw [nat_mod_add_sub q m k hq hm]

theorem addZip_subZip_cancel (q : Nat) (hq : 0 < q) :
    ∀ (xs ys : List CVal), xs.length = ys.length →
    (∀ x, x ∈ xs → ∃ n, x = .nat n ∧ n < q) →
    (∀ y, y ∈ ys → ∃ n, y = .nat n) →
    List.zipWith (subPair q) (List.zipWith (addPair q) xs ys) ys = xs := by
  intro xs
  induction xs with
  | nil =>
    intro ys hlen _ _
    cases ys with
    | nil => rfl
    | cons y0 ys0 => simp only [List.length_cons, List.length_nil] at hlen; exact False.elim (Nat.succ_ne_zero ys0.length hlen.symm)
  | cons x xs ih =>
    intro ys hlen hx hy
    cases ys with
    | nil => simp only [List.length_nil, List.length_cons] at hlen; exact False.elim (Nat.succ_ne_zero xs.length hlen)
    | cons y ys =>
      have hlen' : xs.length = ys.length := by simpa using hlen
      simp only [List.zipWith, List.cons.injEq]
      constructor
      · exact addPair_subPair_cancel x y q hq (hx x (by simp)) (hy y (by simp))
      · exact ih ys hlen' (fun v hv => hx v (by simp [hv])) (fun v hv => hy v (by simp [hv]))

/-! ## 5. Correctness Obligation and Checker-Soundness Theorem -/

def SymObligation (s : CCScheme) : Prop :=
  ∀ k, domainHolds s.keyDomain k →
  ∀ m, domainHolds s.msgDomain m →
    evalPre s.encrypt [m, k] = true →
    match evalMethod s.encrypt [m, k] with
    | .err => False
    | c =>
      evalPre s.decrypt [c, k] = true →
      match evalMethod s.decrypt [c, k] with
      | .err => False
      | out => out = m

def CorrectObligation (s : CCScheme) : Prop :=
  match s.kind with
  | .symEnc | .blockCipher | .codec => SymObligation s
  | .pke | .kem => True

inductive CorrectProof where
  | exhaustive
  | xorScalar
  | xorListScalarKey
  | xorZipKey
  | addModScalar (q : Nat)
  | addModListScalarKey (q : Nat)
  | addModZipKey (q : Nat)
  deriving Repr, DecidableEq

def CORRECT_MAX_EXHAUSTIVE : Nat := 100000

def paramsOk (s : CCScheme) : Bool :=
  s.encrypt.params == ["m", "k"] && s.decrypt.params == ["c", "k"]

def noPre (s : CCScheme) : Bool :=
  s.encrypt.precondition == none && s.decrypt.precondition == none

def checkPairExhaustive (s : CCScheme) (k m : CVal) : Bool :=
  if !(evalPre s.encrypt [m, k]) then true
  else
    match evalMethod s.encrypt [m, k] with
    | .err => false
    | c =>
      if !(evalPre s.decrypt [c, k]) then true
      else
        match evalMethod s.decrypt [c, k] with
        | .err => false
        | out => out == m

def kindOk (s : CCScheme) : Bool :=
  decide (s.kind = .symEnc) || decide (s.kind = .blockCipher) || decide (s.kind = .codec)

def exhaustiveCheck (s : CCScheme) : Bool :=
  match domainSizeCapped CORRECT_MAX_EXHAUSTIVE s.keyDomain,
        domainSizeCapped CORRECT_MAX_EXHAUSTIVE s.msgDomain with
  | some sk, some sm =>
    if sk * sm > CORRECT_MAX_EXHAUSTIVE then false
    else
      match s.keyDomain.finiteValues, s.msgDomain.finiteValues with
      | some ks, some ms =>
        ks.all (fun k => ms.all (fun m => checkPairExhaustive s k m))
      | _, _ => false
  | _, _ => false

def keyListNatAndMsgListNatSameLen (s : CCScheme) : Bool :=
  match s.keyDomain, s.msgDomain with
  | .listOf ek (some n), .listOf em (some m) =>
    domainNatOnly ek && domainNatOnly em && n == m
  | _, _ => false

def keyListNatAndMsgListBelowSameLen (q : Nat) (s : CCScheme) : Bool :=
  match s.keyDomain, s.msgDomain with
  | .listOf ek (some n), .listOf em (some m) =>
    domainNatOnly ek && domainNatBelow q em && n == m
  | _, _ => false

def domainListBelow (q : Nat) : CDomain → Bool
  | .listOf elem _ => domainNatBelow q elem
  | _ => false

def msgListNat (s : CCScheme) : Bool := domainIsListNat s.msgDomain

def msgListBelow (q : Nat) (s : CCScheme) : Bool :=
  domainListBelow q s.msgDomain

def checkProof (s : CCScheme) : CorrectProof → Bool
  | .exhaustive => kindOk s && exhaustiveCheck s
  | .xorScalar =>
    kindOk s && paramsOk s && noPre s && domainNatOnly s.keyDomain && domainNatOnly s.msgDomain &&
    bodyXor s.encrypt.body (.var "m") (.var "k") &&
    bodyXor s.decrypt.body (.var "c") (.var "k")
  | .xorListScalarKey =>
    kindOk s && paramsOk s && noPre s && domainNatOnly s.keyDomain && msgListNat s &&
    bodyMapListXor s.encrypt.body (.var "m") (.var "x") (.var "k") &&
    bodyMapListXor s.decrypt.body (.var "c") (.var "x") (.var "k")
  | .xorZipKey =>
    kindOk s && paramsOk s && noPre s && keyListNatAndMsgListNatSameLen s &&
    bodyZipMapXor s.encrypt.body (.var "m") (.var "k") (.var "x") (.var "y") &&
    bodyZipMapXor s.decrypt.body (.var "c") (.var "k") (.var "x") (.var "y")
  | .addModScalar q =>
    kindOk s && q > 0 && paramsOk s && noPre s && domainNatOnly s.keyDomain &&
    domainNatBelow q s.msgDomain &&
    decide (s.encrypt.body = .modAdd (.var "k") (.var "m") q) &&
    decide (s.decrypt.body = .modSub (.var "c") (.var "k") q)
  | .addModListScalarKey q =>
    kindOk s && q > 0 && paramsOk s && noPre s && domainNatOnly s.keyDomain &&
    msgListBelow q s &&
    decide (s.encrypt.body = .mapList "x" (.var "m") (.modAdd (.var "k") (.var "x") q)) &&
    decide (s.decrypt.body = .mapList "x" (.var "c") (.modSub (.var "x") (.var "k") q))
  | .addModZipKey q =>
    kindOk s && q > 0 && paramsOk s && noPre s && keyListNatAndMsgListBelowSameLen q s &&
    decide (s.encrypt.body =
      .zipMap "x" "y" (.var "m") (.var "k") (.modAdd (.var "x") (.var "y") q)) &&
    decide (s.decrypt.body =
      .zipMap "x" "y" (.var "c") (.var "k") (.modSub (.var "x") (.var "y") q))


/-! ## 6. Domain Extraction Lemmas for Algebraic Proofs -/

theorem domainListNat_sound {elem : CDomain} {len : Option Nat} {v : CVal}
    (he : domainNatOnly elem = true) (hv : domainHolds (.listOf elem len) v) :
    ∃ xs, v = .list xs ∧
      (match len with | some n => xs.length = n | none => True) ∧
      ∀ x, x ∈ xs → ∃ n, x = .nat n := by
  rcases domainListElem_sound (elem := elem) (len := len) hv with ⟨xs, rfl, hlen, hmem⟩
  exact ⟨xs, rfl, hlen, fun x hx => domainNatOnly_sound he x (hmem x hx)⟩

theorem domainListBelow_sound {q : Nat} {d : CDomain} {v : CVal}
    (h : domainListBelow q d = true) (hv : domainHolds d v) :
    ∃ xs, v = .list xs ∧ ∀ x, x ∈ xs → ∃ n, x = .nat n ∧ n < q := by
  cases d with
  | listOf elem len =>
    cases len with
    | none =>
      rcases hv with ⟨xs, rfl, hmem⟩
      exact ⟨xs, rfl, fun x hx => domainNatBelow_sound h x (hmem x hx)⟩
    | some n =>
      rcases hv with ⟨xs, rfl, _, hmem⟩
      exact ⟨xs, rfl, fun x hx => domainNatBelow_sound h x (hmem x hx)⟩
  | nat _ => simp [domainListBelow] at h
  | bool => simp [domainListBelow] at h
  | pair _ _ => simp [domainListBelow] at h
  | anyNat => simp [domainListBelow] at h

theorem domainListNatLen_sound {elem : CDomain} {n : Nat} {len : Option Nat} {v : CVal}
    (he : domainNatOnly elem = true) (hlen : len = some n)
    (hv : domainHolds (.listOf elem len) v) :
    ∃ xs, v = .list xs ∧ xs.length = n ∧ ∀ x, x ∈ xs → ∃ m, x = .nat m := by
  subst hlen
  rcases domainListNat_sound he hv with ⟨xs, rfl, hlen, hmem⟩
  exact ⟨xs, rfl, by simpa using hlen, hmem⟩

theorem domainListBelowLen_sound {q : Nat} {elem : CDomain} {n : Nat} {len : Option Nat} {v : CVal}
    (h : domainNatBelow q elem = true) (hlen : len = some n)
    (hv : domainHolds (.listOf elem len) v) :
    ∃ xs, v = .list xs ∧ xs.length = n ∧ ∀ x, x ∈ xs → ∃ m, x = .nat m ∧ m < q := by
  subst hlen
  rcases domainListElem_sound (elem := elem) (len := some n) hv with ⟨xs, rfl, hlen, hmem⟩
  exact ⟨xs, rfl, hlen, fun x hx => domainNatBelow_sound h x (hmem x hx)⟩

theorem bind_mk2 (m k : CVal) (env : String → CVal) :
    bindParams ["m", "k"] [m, k] env = envSet (envSet env "m" m) "k" k := rfl

theorem bind_c2 (c k : CVal) (env : String → CVal) :
    bindParams ["c", "k"] [c, k] env = envSet (envSet env "c" c) "k" k := rfl


/-! ## 7. Exhaustive Proof Soundness -/

theorem checkPairExhaustive_sound (s : CCScheme) (k m : CVal)
    (hpre : evalPre s.encrypt [m, k] = true)
    (hpair : checkPairExhaustive s k m = true) :
    match evalMethod s.encrypt [m, k] with
    | .err => False
    | c =>
      evalPre s.decrypt [c, k] = true →
      match evalMethod s.decrypt [c, k] with
      | .err => False
      | out => out = m := by
  simp only [checkPairExhaustive, hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpair
  cases hc : evalMethod s.encrypt [m, k] with
  | err => rw [hc] at hpair; cases hpair
  | nat n =>
    simp only [hc] at hpair
    intro hpreD
    simp only [hpreD, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpair
    cases hd : evalMethod s.decrypt [.nat n, k] with
    | err => rw [hd] at hpair; cases hpair
    | nat n2 => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; simpa using hpair
    | bool _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; simpa using hpair
    | pair _ _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; simpa using hpair
    | list _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; simpa using hpair
  | bool b =>
    simp only [hc] at hpair
    intro hpreD
    simp only [hpreD, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpair
    cases hd : evalMethod s.decrypt [.bool b, k] with
    | err => rw [hd] at hpair; cases hpair
    | nat _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; simpa using hpair
    | bool _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; simpa using hpair
    | pair _ _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; simpa using hpair
    | list _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; simpa using hpair
  | pair a b =>
    simp only [hc] at hpair
    intro hpreD
    simp only [hpreD, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpair
    cases hd : evalMethod s.decrypt [.pair a b, k] with
    | err => rw [hd] at hpair; cases hpair
    | nat _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; simpa using hpair
    | bool _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; simpa using hpair
    | pair _ _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; simpa using hpair
    | list _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; simpa using hpair
  | list xs =>
    simp only [hc] at hpair
    intro hpreD
    simp only [hpreD, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpair
    cases hd : evalMethod s.decrypt [.list xs, k] with
    | err => rw [hd] at hpair; cases hpair
    | nat _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; simpa using hpair
    | bool _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; simpa using hpair
    | pair _ _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; simpa using hpair
    | list _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; simpa using hpair

theorem exhaustiveCheck_pair (s : CCScheme) (hf : exhaustiveCheck s = true)
    {k m : CVal} (hk : domainHolds s.keyDomain k) (hm : domainHolds s.msgDomain m) :
    checkPairExhaustive s k m = true := by
  unfold exhaustiveCheck at hf
  cases h1 : domainSizeCapped CORRECT_MAX_EXHAUSTIVE s.keyDomain with
  | none => rw [h1] at hf; cases hf
  | some sk =>
    cases h2 : domainSizeCapped CORRECT_MAX_EXHAUSTIVE s.msgDomain with
    | none => rw [h1, h2] at hf; cases hf
    | some sm =>
      rw [h1, h2] at hf
      by_cases hsize : sk * sm > CORRECT_MAX_EXHAUSTIVE
      · simp [hsize] at hf
      · simp only [hsize, ↓reduceIte] at hf
        cases h3 : s.keyDomain.finiteValues with
        | none => rw [h3] at hf; cases hf
        | some ks =>
          cases h4 : s.msgDomain.finiteValues with
          | none => rw [h3, h4] at hf; cases hf
          | some ms =>
            rw [h3, h4] at hf
            have hkmem : k ∈ ks := (finiteValues_mem h3 k).mp hk
            have hmmem : m ∈ ms := (finiteValues_mem h4 m).mp hm
            rw [List.all_eq_true] at hf
            have hkall := hf k hkmem
            rw [List.all_eq_true] at hkall
            exact hkall m hmmem

theorem checkProof_exhaustive_sound (s : CCScheme) (h : kindOk s = true ∧ exhaustiveCheck s = true) :
    CorrectObligation s := by
  obtain ⟨hkind, hcheck⟩ := h
  cases hk : s.kind with
  | pke => simp [kindOk, hk] at hkind
  | kem => simp [kindOk, hk] at hkind
  | symEnc =>
    simp only [CorrectObligation, hk]
    intro k hkdom m hmdom hpre
    exact checkPairExhaustive_sound s k m hpre (exhaustiveCheck_pair s hcheck hkdom hmdom)
  | blockCipher =>
    simp only [CorrectObligation, hk]
    intro k hkdom m hmdom hpre
    exact checkPairExhaustive_sound s k m hpre (exhaustiveCheck_pair s hcheck hkdom hmdom)
  | codec =>
    simp only [CorrectObligation, hk]
    intro k hkdom m hmdom hpre
    exact checkPairExhaustive_sound s k m hpre (exhaustiveCheck_pair s hcheck hkdom hmdom)

/-! ## 8. Canonical Method Evaluation Lemmas -/

theorem evalMethod_canon_mk_xor (body : CExpr) (mVal kVal : CVal)
    (h : bodyXor body (.var "m") (.var "k") = true) :
    evalMethod { params := ["m", "k"], body := body, precondition := none } [mVal, kVal] =
      (match mVal, kVal with
       | .nat x, .nat y => .nat (x ^^^ y)
       | _, _ => .err) := by
  unfold evalMethod
  rw [bind_mk2]
  rw [eval_bodyXor (env := envSet (envSet (fun _ => .err) "m" mVal) "k" kVal) h]
  have hm : evalExpr (envSet (envSet (fun _ => .err) "m" mVal) "k" kVal) (.var "m") = mVal := by
    simp [evalExpr, envSet]
  have hk : evalExpr (envSet (envSet (fun _ => .err) "m" mVal) "k" kVal) (.var "k") = kVal := by
    simp [evalExpr, envSet]
  rw [hm, hk]

theorem evalMethod_canon_ck_xor (body : CExpr) (cVal kVal : CVal)
    (h : bodyXor body (.var "c") (.var "k") = true) :
    evalMethod { params := ["c", "k"], body := body, precondition := none } [cVal, kVal] =
      (match cVal, kVal with
       | .nat x, .nat y => .nat (x ^^^ y)
       | _, _ => .err) := by
  unfold evalMethod
  rw [bind_c2]
  rw [eval_bodyXor (env := envSet (envSet (fun _ => .err) "c" cVal) "k" kVal) h]
  have hc : evalExpr (envSet (envSet (fun _ => .err) "c" cVal) "k" kVal) (.var "c") = cVal := by
    simp [evalExpr, envSet]
  have hk : evalExpr (envSet (envSet (fun _ => .err) "c" cVal) "k" kVal) (.var "k") = kVal := by
    simp [evalExpr, envSet]
  rw [hc, hk]

theorem evalMethod_canon_mk_mapList_xor (body : CExpr) (mVal : CVal) (k : Nat)
    (h : bodyMapListXor body (.var "m") (.var "x") (.var "k") = true) :
    evalMethod { params := ["m", "k"], body := body, precondition := none } [mVal, .nat k] =
      (match mVal with
       | .list xs => .list (xs.map (xorStep k))
       | _ => .err) := by
  unfold evalMethod
  rw [bind_mk2]
  rw [eval_bodyMapListXor (env := envSet (envSet (fun _ => .err) "m" mVal) "k" (.nat k)) h]
  have hm : evalExpr (envSet (envSet (fun _ => .err) "m" mVal) "k" (.nat k)) (.var "m") = mVal := by
    simp [evalExpr, envSet]
  rw [hm]
  cases mVal with
  | list xs =>
    simp only [evalExpr]
    congr 1
    apply List.map_congr_left
    intro v _
    cases v with
    | nat n => simp [evalExpr, envSet, xorStep]
    | bool _ => simp [evalExpr, envSet, xorStep]
    | pair _ _ => simp [evalExpr, envSet, xorStep]
    | list _ => simp [evalExpr, envSet, xorStep]
    | err => simp [evalExpr, envSet, xorStep]
  | nat _ => rfl
  | bool _ => rfl
  | pair _ _ => rfl
  | err => rfl


theorem evalMethod_canon_ck_mapList_xor (body : CExpr) (cVal : CVal) (k : Nat)
    (h : bodyMapListXor body (.var "c") (.var "x") (.var "k") = true) :
    evalMethod { params := ["c", "k"], body := body, precondition := none } [cVal, .nat k] =
      (match cVal with
       | .list xs => .list (xs.map (xorStep k))
       | _ => .err) := by
  unfold evalMethod
  rw [bind_c2]
  rw [eval_bodyMapListXor (env := envSet (envSet (fun _ => .err) "c" cVal) "k" (.nat k)) h]
  have hc : evalExpr (envSet (envSet (fun _ => .err) "c" cVal) "k" (.nat k)) (.var "c") = cVal := by
    simp [evalExpr, envSet]
  rw [hc]
  cases cVal with
  | list xs =>
    simp only [evalExpr]
    congr 1
    apply List.map_congr_left
    intro v _
    cases v with
    | nat n => simp [evalExpr, envSet, xorStep]
    | bool _ => simp [evalExpr, envSet, xorStep]
    | pair _ _ => simp [evalExpr, envSet, xorStep]
    | list _ => simp [evalExpr, envSet, xorStep]
    | err => simp [evalExpr, envSet, xorStep]
  | nat _ => rfl
  | bool _ => rfl
  | pair _ _ => rfl
  | err => rfl

theorem evalMethod_canon_mk_zip_xor (body : CExpr) (mVal kVal : CVal)
    (h : bodyZipMapXor body (.var "m") (.var "k") (.var "x") (.var "y") = true) :
    evalMethod { params := ["m", "k"], body := body, precondition := none } [mVal, kVal] =
      (match mVal, kVal with
       | .list xs, .list ys => .list (List.zipWith xorPair xs ys)
       | _, _ => .err) := by
  unfold evalMethod
  rw [bind_mk2]
  rw [eval_bodyZipMapXor (env := envSet (envSet (fun _ => .err) "m" mVal) "k" kVal) h]
  have hm : evalExpr (envSet (envSet (fun _ => .err) "m" mVal) "k" kVal) (.var "m") = mVal := by
    simp [evalExpr, envSet]
  have hk : evalExpr (envSet (envSet (fun _ => .err) "m" mVal) "k" kVal) (.var "k") = kVal := by
    simp [evalExpr, envSet]
  rw [hm, hk]
  cases mVal with
  | list xs =>
    cases kVal with
    | list ys =>
      apply congrArg CVal.list
      apply zipWith_fun_congr
      intro x y
      cases x <;> cases y <;> simp [evalExpr, envSet, xorPair]
    | _ => simp [evalExpr]
  | _ => simp [evalExpr]

theorem evalMethod_canon_ck_zip_xor (body : CExpr) (cVal kVal : CVal)
    (h : bodyZipMapXor body (.var "c") (.var "k") (.var "x") (.var "y") = true) :
    evalMethod { params := ["c", "k"], body := body, precondition := none } [cVal, kVal] =
      (match cVal, kVal with
       | .list xs, .list ys => .list (List.zipWith xorPair xs ys)
       | _, _ => .err) := by
  unfold evalMethod
  rw [bind_c2]
  rw [eval_bodyZipMapXor (env := envSet (envSet (fun _ => .err) "c" cVal) "k" kVal) h]
  have hc : evalExpr (envSet (envSet (fun _ => .err) "c" cVal) "k" kVal) (.var "c") = cVal := by
    simp [evalExpr, envSet]
  have hk : evalExpr (envSet (envSet (fun _ => .err) "c" cVal) "k" kVal) (.var "k") = kVal := by
    simp [evalExpr, envSet]
  rw [hc, hk]
  cases cVal with
  | list xs =>
    cases kVal with
    | list ys =>
      apply congrArg CVal.list
      apply zipWith_fun_congr
      intro x y
      cases x <;> cases y <;> simp [evalExpr, envSet, xorPair]
    | _ => simp [evalExpr]
  | _ => simp [evalExpr]

theorem evalMethod_canon_mk_modAdd (body : CExpr) (mVal kVal : CVal) (q : Nat)
    (h : decide (body = .modAdd (.var "k") (.var "m") q) = true) :
    evalMethod { params := ["m", "k"], body := body, precondition := none } [mVal, kVal] =
      addPair q mVal kVal := by
  simp only [decide_eq_true_eq] at h
  subst h
  unfold evalMethod
  rw [bind_mk2]
  simp only [evalExpr]
  have hm : (envSet (envSet (fun _ => .err) "m" mVal) "k" kVal) "m" = mVal := by simp [envSet]
  have hk : (envSet (envSet (fun _ => .err) "m" mVal) "k" kVal) "k" = kVal := by simp [envSet]
  rw [hm, hk]
  cases mVal <;> cases kVal <;> simp [addPair, Nat.add_comm]

theorem evalMethod_canon_ck_modSub (body : CExpr) (cVal kVal : CVal) (q : Nat)
    (h : decide (body = .modSub (.var "c") (.var "k") q) = true) :
    evalMethod { params := ["c", "k"], body := body, precondition := none } [cVal, kVal] =
      subPair q cVal kVal := by
  simp only [decide_eq_true_eq] at h
  subst h
  unfold evalMethod
  rw [bind_c2]
  simp only [evalExpr]
  have hc : (envSet (envSet (fun _ => .err) "c" cVal) "k" kVal) "c" = cVal := by simp [envSet]
  have hk : (envSet (envSet (fun _ => .err) "c" cVal) "k" kVal) "k" = kVal := by simp [envSet]
  rw [hc, hk]
  cases cVal <;> cases kVal <;> simp [subPair]

theorem evalMethod_canon_mk_mapList_modAdd (body : CExpr) (mVal : CVal) (k : Nat) (q : Nat)
    (h : decide (body = .mapList "x" (.var "m") (.modAdd (.var "k") (.var "x") q)) = true) :
    evalMethod { params := ["m", "k"], body := body, precondition := none } [mVal, .nat k] =
      (match mVal with
       | .list xs => .list (xs.map (addStep q k))
       | _ => .err) := by
  simp only [decide_eq_true_eq] at h
  subst h
  unfold evalMethod
  rw [bind_mk2]
  simp only [evalExpr]
  have hm : (envSet (envSet (fun _ => .err) "m" mVal) "k" (.nat k)) "m" = mVal := by simp [envSet]
  rw [hm]
  cases mVal with
  | list xs =>
    simp only [List.map_congr_left]
    congr 1
    apply List.map_congr_left
    intro v _
    cases v <;> simp [evalExpr, envSet, addStep, Nat.add_comm]
  | nat _ => rfl
  | bool _ => rfl
  | pair _ _ => rfl
  | err => rfl

theorem evalMethod_canon_ck_mapList_modSub (body : CExpr) (cVal : CVal) (k : Nat) (q : Nat)
    (h : decide (body = .mapList "x" (.var "c") (.modSub (.var "x") (.var "k") q)) = true) :
    evalMethod { params := ["c", "k"], body := body, precondition := none } [cVal, .nat k] =
      (match cVal with
       | .list xs => .list (xs.map (subStep q k))
       | _ => .err) := by
  simp only [decide_eq_true_eq] at h
  subst h
  unfold evalMethod
  rw [bind_c2]
  simp only [evalExpr]
  have hc : (envSet (envSet (fun _ => .err) "c" cVal) "k" (.nat k)) "c" = cVal := by simp [envSet]
  rw [hc]
  cases cVal with
  | list xs =>
    dsimp only
    congr 1
    apply List.map_congr_left
    intro v _
    cases v <;> simp [evalExpr, envSet, subStep]
  | nat _ => rfl
  | bool _ => rfl
  | pair _ _ => rfl
  | err => rfl

theorem evalMethod_canon_mk_zip_modAdd (body : CExpr) (mVal kVal : CVal) (q : Nat)
    (h : decide (body = .zipMap "x" "y" (.var "m") (.var "k") (.modAdd (.var "x") (.var "y") q)) = true) :
    evalMethod { params := ["m", "k"], body := body, precondition := none } [mVal, kVal] =
      (match mVal, kVal with
       | .list xs, .list ys => .list (List.zipWith (addPair q) xs ys)
       | _, _ => .err) := by
  simp only [decide_eq_true_eq] at h
  subst h
  unfold evalMethod
  rw [bind_mk2]
  simp only [evalExpr]
  have hm : (envSet (envSet (fun _ => .err) "m" mVal) "k" kVal) "m" = mVal := by simp [envSet]
  have hk : (envSet (envSet (fun _ => .err) "m" mVal) "k" kVal) "k" = kVal := by simp [envSet]
  rw [hm, hk]
  cases mVal with
  | list xs =>
    cases kVal with
    | list ys =>
      apply congrArg CVal.list
      apply zipWith_fun_congr
      intro x y
      cases x <;> cases y <;> simp [evalExpr, envSet, addPair, Nat.add_comm]
    | _ => rfl
  | _ => rfl

theorem evalMethod_canon_ck_zip_modSub (body : CExpr) (cVal kVal : CVal) (q : Nat)
    (h : decide (body = .zipMap "x" "y" (.var "c") (.var "k") (.modSub (.var "x") (.var "y") q)) = true) :
    evalMethod { params := ["c", "k"], body := body, precondition := none } [cVal, kVal] =
      (match cVal, kVal with
       | .list xs, .list ys => .list (List.zipWith (subPair q) xs ys)
       | _, _ => .err) := by
  simp only [decide_eq_true_eq] at h
  subst h
  unfold evalMethod
  rw [bind_c2]
  simp only [evalExpr]
  have hc : (envSet (envSet (fun _ => .err) "c" cVal) "k" kVal) "c" = cVal := by simp [envSet]
  have hk : (envSet (envSet (fun _ => .err) "c" cVal) "k" kVal) "k" = kVal := by simp [envSet]
  rw [hc, hk]
  cases cVal with
  | list xs =>
    cases kVal with
    | list ys =>
      apply congrArg CVal.list
      apply zipWith_fun_congr
      intro x y
      cases x <;> cases y <;> simp [evalExpr, envSet, subPair]
    | _ => rfl
  | _ => rfl


theorem symObligation_to_correct {s : CCScheme} (h : SymObligation s) : CorrectObligation s := by
  unfold CorrectObligation
  split <;> first | exact h | trivial

theorem evalPre_none_true (m : CCMethod) (args : List CVal) (h : m.precondition = none) :
    evalPre m args = true := by
  simp [evalPre, h]

theorem checkProof_xorScalar_sound (s : CCScheme) (h : checkProof s .xorScalar = true) :
    CorrectObligation s := by
  rcases s with ⟨sname, skind, kd, md, enc, dec⟩
  rcases enc with ⟨ep, eb, epre⟩
  rcases dec with ⟨dp, db, dpre⟩
  simp only [checkProof, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hkind, hparams⟩, hpre⟩, hkeynat⟩, hmsgnat⟩, hbodyE⟩, hbodyD⟩
  simp only [paramsOk, Bool.and_eq_true, beq_iff_eq] at hparams
  rcases hparams with ⟨hep, hdp⟩
  simp only [noPre, Bool.and_eq_true, beq_iff_eq] at hpre
  rcases hpre with ⟨hpreE, hpreD⟩
  subst hep; subst hdp; subst hpreE; subst hpreD
  apply symObligation_to_correct (s := { schemeName := sname, kind := skind, keyDomain := kd, msgDomain := md, encrypt := { params := ["m", "k"], body := eb, precondition := none }, decrypt := { params := ["c", "k"], body := db, precondition := none } })
  intro k hkdom m hmdom hpre
  obtain ⟨kn, rfl⟩ := domainNatOnly_sound hkeynat k hkdom
  obtain ⟨mn, rfl⟩ := domainNatOnly_sound hmsgnat m hmdom
  have henc : evalMethod { params := ["m", "k"], body := eb, precondition := none } [.nat mn, .nat kn]
      = .nat (mn ^^^ kn) := by
    simpa using evalMethod_canon_mk_xor eb (.nat mn) (.nat kn) hbodyE
  have hdec : evalMethod { params := ["c", "k"], body := db, precondition := none } [.nat (mn ^^^ kn), .nat kn]
      = .nat ((mn ^^^ kn) ^^^ kn) := by
    simpa using evalMethod_canon_ck_xor db (.nat (mn ^^^ kn)) (.nat kn) hbodyD
  rw [henc]
  simp [evalPre]
  rw [hdec]
  simp [nat_xor_cancel]

theorem keyListNatSameLen_elim {kd md : CDomain}
    (h : (match kd, md with
          | .listOf ek (some n), .listOf em (some m) =>
            domainNatOnly ek && domainNatOnly em && n == m
          | _, _ => false) = true) :
    ∃ ek n em, kd = .listOf ek (some n) ∧ md = .listOf em (some n) ∧
      domainNatOnly ek = true ∧ domainNatOnly em = true := by
  cases kd with
  | nat _ => simp at h
  | bool => simp at h
  | pair _ _ => simp at h
  | anyNat => simp at h
  | listOf ek lk =>
    cases lk with
    | none => simp at h
    | some n =>
      cases md with
      | nat _ => simp at h
      | bool => simp at h
      | pair _ _ => simp at h
      | anyNat => simp at h
      | listOf em lm =>
        cases lm with
        | none => simp at h
        | some m =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨⟨hek, hem⟩, hnm⟩
          subst hnm
          exact ⟨ek, n, em, rfl, rfl, hek, hem⟩

theorem checkProof_xorListScalarKey_sound (s : CCScheme)
    (h : checkProof s .xorListScalarKey = true) : CorrectObligation s := by
  rcases s with ⟨sname, skind, kd, md, enc, dec⟩
  rcases enc with ⟨ep, eb, epre⟩
  rcases dec with ⟨dp, db, dpre⟩
  simp only [checkProof, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hkind, hparams⟩, hpre⟩, hkeynat⟩, hmsgnat⟩, hbodyE⟩, hbodyD⟩
  simp only [paramsOk, Bool.and_eq_true, beq_iff_eq] at hparams
  rcases hparams with ⟨hep, hdp⟩
  simp only [noPre, Bool.and_eq_true, beq_iff_eq] at hpre
  rcases hpre with ⟨hpreE, hpreD⟩
  subst hep; subst hdp; subst hpreE; subst hpreD
  simp only [msgListNat, domainIsListNat] at hmsgnat
  cases md with
  | nat _ => simp at hmsgnat
  | bool => simp at hmsgnat
  | pair _ _ => simp at hmsgnat
  | anyNat => simp at hmsgnat
  | listOf elem len =>
    apply symObligation_to_correct
      (s := { schemeName := sname, kind := skind, keyDomain := kd,
              msgDomain := .listOf elem len,
              encrypt := { params := ["m", "k"], body := eb, precondition := none },
              decrypt := { params := ["c", "k"], body := db, precondition := none } })
    intro k hkdom m hmdom hpre
    obtain ⟨kn, rfl⟩ := domainNatOnly_sound hkeynat k hkdom
    obtain ⟨xs, rfl, _, hxs⟩ := domainListNat_sound (elem := elem) (len := len) (v := m) hmsgnat hmdom
    have henc : evalMethod { params := ["m", "k"], body := eb, precondition := none }
        [.list xs, .nat kn] = .list (xs.map (xorStep kn)) := by
      simpa using evalMethod_canon_mk_mapList_xor eb (.list xs) kn hbodyE
    have hdec : evalMethod { params := ["c", "k"], body := db, precondition := none }
        [.list (xs.map (xorStep kn)), .nat kn] = .list ((xs.map (xorStep kn)).map (xorStep kn)) := by
      simpa using evalMethod_canon_ck_mapList_xor db (.list (xs.map (xorStep kn))) kn hbodyD
    rw [henc]
    simp [evalPre]
    rw [hdec]
    simp [xorStep_map_invol xs kn hxs]

theorem checkProof_xorZipKey_sound (s : CCScheme)
    (h : checkProof s .xorZipKey = true) : CorrectObligation s := by
  rcases s with ⟨sname, skind, kd, md, enc, dec⟩
  rcases enc with ⟨ep, eb, epre⟩
  rcases dec with ⟨dp, db, dpre⟩
  simp only [checkProof, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hkind, hparams⟩, hpre⟩, hkeylist⟩, hbodyE⟩, hbodyD⟩
  simp only [paramsOk, Bool.and_eq_true, beq_iff_eq] at hparams
  rcases hparams with ⟨hep, hdp⟩
  simp only [noPre, Bool.and_eq_true, beq_iff_eq] at hpre
  rcases hpre with ⟨hpreE, hpreD⟩
  subst hep; subst hdp; subst hpreE; subst hpreD
  unfold keyListNatAndMsgListNatSameLen at hkeylist
  obtain ⟨ek, n, em, rfl, rfl, hnatK, hnatM⟩ := keyListNatSameLen_elim hkeylist
  apply symObligation_to_correct
    (s := { schemeName := sname, kind := skind,
            keyDomain := .listOf ek (some n), msgDomain := .listOf em (some n),
            encrypt := { params := ["m", "k"], body := eb, precondition := none },
            decrypt := { params := ["c", "k"], body := db, precondition := none } })
  intro k hkdom m hmdom hpre
  obtain ⟨ys, rfl, hyLen, hys⟩ := domainListNat_sound (elem := ek) (len := some n) (v := k) hnatK hkdom
  obtain ⟨xs, rfl, hxLen, hxs⟩ := domainListNat_sound (elem := em) (len := some n) (v := m) hnatM hmdom
  have hlen : xs.length = ys.length := by rw [hxLen, hyLen]
  have henc : evalMethod { params := ["m", "k"], body := eb, precondition := none }
      [.list xs, .list ys] = .list (List.zipWith xorPair xs ys) := by
    have hb : bodyZipMapXor eb (.var "m") (.var "k") (.var "x") (.var "y") = true := hbodyE
    simpa using evalMethod_canon_mk_zip_xor eb (.list xs) (.list ys) hb
  have hdec : evalMethod { params := ["c", "k"], body := db, precondition := none }
      [.list (List.zipWith xorPair xs ys), .list ys] =
      .list (List.zipWith xorPair (List.zipWith xorPair xs ys) ys) := by
    have hb : bodyZipMapXor db (.var "c") (.var "k") (.var "x") (.var "y") = true := hbodyD
    simpa using evalMethod_canon_ck_zip_xor db (.list (List.zipWith xorPair xs ys)) (.list ys) hb
  rw [henc]
  simp [evalPre]
  rw [hdec]
  simp [xorZip_invol xs ys hlen hxs hys]

theorem keyListNatMsgBelowSameLen_elim {q : Nat} {kd md : CDomain}
    (h : (match kd, md with
          | .listOf ek (some n), .listOf em (some m) =>
            domainNatOnly ek && domainNatBelow q em && n == m
          | _, _ => false) = true) :
    ∃ ek n em, kd = .listOf ek (some n) ∧ md = .listOf em (some n) ∧
      domainNatOnly ek = true ∧ domainNatBelow q em = true := by
  cases kd with
  | nat _ => simp at h
  | bool => simp at h
  | pair _ _ => simp at h
  | anyNat => simp at h
  | listOf ek lk =>
    cases lk with
    | none => simp at h
    | some n =>
      cases md with
      | nat _ => simp at h
      | bool => simp at h
      | pair _ _ => simp at h
      | anyNat => simp at h
      | listOf em lm =>
        cases lm with
        | none => simp at h
        | some m =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨⟨hek, hem⟩, hnm⟩
          subst hnm
          exact ⟨ek, n, em, rfl, rfl, hek, hem⟩

theorem checkProof_addModScalar_sound (s : CCScheme) (q : Nat)
    (h : checkProof s (.addModScalar q) = true) : CorrectObligation s := by
  rcases s with ⟨sname, skind, kd, md, enc, dec⟩
  rcases enc with ⟨ep, eb, epre⟩
  rcases dec with ⟨dp, db, dpre⟩
  simp only [checkProof, Bool.and_eq_true] at h
  rcases h with ⟨h7, hbodyD⟩
  rcases h7 with ⟨h6, hbodyE⟩
  rcases h6 with ⟨h5, hmsgbound⟩
  rcases h5 with ⟨h4, hkeynat⟩
  rcases h4 with ⟨h3, hpre⟩
  rcases h3 with ⟨h2, hparams⟩
  rcases h2 with ⟨hkind, hq⟩
  simp only [paramsOk, Bool.and_eq_true, beq_iff_eq] at hparams
  rcases hparams with ⟨hep, hdp⟩
  simp only [noPre, Bool.and_eq_true, beq_iff_eq] at hpre
  rcases hpre with ⟨hpreE, hpreD⟩
  subst hep; subst hdp; subst hpreE; subst hpreD
  have hqpos : 0 < q := of_decide_eq_true hq
  apply symObligation_to_correct
    (s := { schemeName := sname, kind := skind, keyDomain := kd, msgDomain := md,
            encrypt := { params := ["m", "k"], body := eb, precondition := none },
            decrypt := { params := ["c", "k"], body := db, precondition := none } })
  intro k hkdom m hmdom hpre
  obtain ⟨kn, rfl⟩ := domainNatOnly_sound hkeynat k hkdom
  obtain ⟨mn, rfl, hmn⟩ := domainNatBelow_sound hmsgbound m hmdom
  have hq0 : (q == 0) = false := by simp; exact Nat.ne_of_gt hqpos
  have henc : evalMethod { params := ["m", "k"], body := eb, precondition := none }
      [.nat mn, .nat kn] = .nat ((mn + kn) % q) := by
    simpa [addPair, hq0] using evalMethod_canon_mk_modAdd eb (.nat mn) (.nat kn) q hbodyE
  have hdec : evalMethod { params := ["c", "k"], body := db, precondition := none }
      [.nat ((mn + kn) % q), .nat kn] = .nat ((((mn + kn) % q) + q - (kn % q)) % q) := by
    simpa [subPair, hq0] using evalMethod_canon_ck_modSub db (.nat ((mn + kn) % q)) (.nat kn) q hbodyD
  rw [henc]
  simp [evalPre]
  rw [hdec]
  rw [nat_mod_add_sub q mn kn hqpos hmn]

theorem checkProof_addModListScalarKey_sound (s : CCScheme) (q : Nat)
    (h : checkProof s (.addModListScalarKey q) = true) : CorrectObligation s := by
  rcases s with ⟨sname, skind, kd, md, enc, dec⟩
  rcases enc with ⟨ep, eb, epre⟩
  rcases dec with ⟨dp, db, dpre⟩
  simp only [checkProof, Bool.and_eq_true] at h
  rcases h with ⟨h7, hbodyD⟩
  rcases h7 with ⟨h6, hbodyE⟩
  rcases h6 with ⟨h5, hmsgbound⟩
  rcases h5 with ⟨h4, hkeynat⟩
  rcases h4 with ⟨h3, hpre⟩
  rcases h3 with ⟨h2, hparams⟩
  rcases h2 with ⟨hkind, hq⟩
  simp only [paramsOk, Bool.and_eq_true, beq_iff_eq] at hparams
  rcases hparams with ⟨hep, hdp⟩
  simp only [noPre, Bool.and_eq_true, beq_iff_eq] at hpre
  rcases hpre with ⟨hpreE, hpreD⟩
  subst hep; subst hdp; subst hpreE; subst hpreD
  have hqpos : 0 < q := of_decide_eq_true hq
  have hmsgbound' : domainListBelow q md = true := by simpa [msgListBelow] using hmsgbound
  apply symObligation_to_correct
    (s := { schemeName := sname, kind := skind, keyDomain := kd, msgDomain := md,
            encrypt := { params := ["m", "k"], body := eb, precondition := none },
            decrypt := { params := ["c", "k"], body := db, precondition := none } })
  intro k hkdom m hmdom hpre
  obtain ⟨kn, rfl⟩ := domainNatOnly_sound hkeynat k hkdom
  obtain ⟨xs, rfl, hxs⟩ := domainListBelow_sound (q := q) (d := md) (v := m) hmsgbound' hmdom
  have hq0 : (q == 0) = false := by simp; exact Nat.ne_of_gt hqpos
  have henc : evalMethod { params := ["m", "k"], body := eb, precondition := none }
      [.list xs, .nat kn] = .list (xs.map (addStep q kn)) := by
    simpa using evalMethod_canon_mk_mapList_modAdd eb (.list xs) kn q hbodyE
  have hdec : evalMethod { params := ["c", "k"], body := db, precondition := none }
      [.list (xs.map (addStep q kn)), .nat kn] =
      .list ((xs.map (addStep q kn)).map (subStep q kn)) := by
    simpa using evalMethod_canon_ck_mapList_modSub db (.list (xs.map (addStep q kn))) kn q hbodyD
  rw [henc]
  simp [evalPre]
  rw [hdec]
  simp [addStep_map_subStep_map_cancel xs q kn hqpos hxs]

theorem checkProof_addModZipKey_sound (s : CCScheme) (q : Nat)
    (h : checkProof s (.addModZipKey q) = true) : CorrectObligation s := by
  rcases s with ⟨sname, skind, kd, md, enc, dec⟩
  rcases enc with ⟨ep, eb, epre⟩
  rcases dec with ⟨dp, db, dpre⟩
  simp only [checkProof, Bool.and_eq_true] at h
  rcases h with ⟨h6, hbodyD⟩
  rcases h6 with ⟨h5, hbodyE⟩
  rcases h5 with ⟨h4, hkeylist⟩
  rcases h4 with ⟨h3, hpre⟩
  rcases h3 with ⟨h2, hparams⟩
  rcases h2 with ⟨hkind, hq⟩
  simp only [paramsOk, Bool.and_eq_true, beq_iff_eq] at hparams
  rcases hparams with ⟨hep, hdp⟩
  simp only [noPre, Bool.and_eq_true, beq_iff_eq] at hpre
  rcases hpre with ⟨hpreE, hpreD⟩
  subst hep; subst hdp; subst hpreE; subst hpreD
  have hqpos : 0 < q := of_decide_eq_true hq
  unfold keyListNatAndMsgListBelowSameLen at hkeylist
  obtain ⟨ek, n, em, rfl, rfl, hnatK, hbelowM⟩ :=
    keyListNatMsgBelowSameLen_elim (q := q) hkeylist
  apply symObligation_to_correct
    (s := { schemeName := sname, kind := skind,
            keyDomain := .listOf ek (some n), msgDomain := .listOf em (some n),
            encrypt := { params := ["m", "k"], body := eb, precondition := none },
            decrypt := { params := ["c", "k"], body := db, precondition := none } })
  intro k hkdom m hmdom hpre
  obtain ⟨ys, rfl, hyLen, hys⟩ :=
    domainListNatLen_sound (elem := ek) (n := n) (len := some n) (v := k) hnatK rfl hkdom
  obtain ⟨xs, rfl, hxLen, hxs⟩ :=
    domainListBelowLen_sound (q := q) (elem := em) (n := n) (len := some n) (v := m) hbelowM rfl hmdom
  have hlen : xs.length = ys.length := by rw [hxLen, hyLen]
  have hq0 : (q == 0) = false := by simp; exact Nat.ne_of_gt hqpos
  have henc : evalMethod { params := ["m", "k"], body := eb, precondition := none }
      [.list xs, .list ys] = .list (List.zipWith (addPair q) xs ys) := by
    simpa using evalMethod_canon_mk_zip_modAdd eb (.list xs) (.list ys) q hbodyE
  have hdec : evalMethod { params := ["c", "k"], body := db, precondition := none }
      [.list (List.zipWith (addPair q) xs ys), .list ys] =
      .list (List.zipWith (subPair q) (List.zipWith (addPair q) xs ys) ys) := by
    simpa using evalMethod_canon_ck_zip_modSub db (.list (List.zipWith (addPair q) xs ys)) (.list ys) q hbodyD
  rw [henc]
  simp [evalPre]
  rw [hdec]
  simp [addZip_subZip_cancel q hqpos xs ys hlen hxs hys]

theorem checkProof_sound (s : CCScheme) (p : CorrectProof)
    (h : checkProof s p = true) : CorrectObligation s := by
  cases p with
  | exhaustive =>
    simp only [checkProof, Bool.and_eq_true] at h
    exact checkProof_exhaustive_sound s h
  | xorScalar => exact checkProof_xorScalar_sound s h
  | xorListScalarKey => exact checkProof_xorListScalarKey_sound s h
  | xorZipKey => exact checkProof_xorZipKey_sound s h
  | addModScalar q => exact checkProof_addModScalar_sound s q h
  | addModListScalarKey q => exact checkProof_addModListScalarKey_sound s q h
  | addModZipKey q => exact checkProof_addModZipKey_sound s q h
