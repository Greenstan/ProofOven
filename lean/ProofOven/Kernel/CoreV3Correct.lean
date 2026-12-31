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

inductive BvOpKind where
  | add
  | mul
  | shl
  | shr
  deriving Repr, DecidableEq

set_option maxHeartbeats 400000 in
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
  | bvOp (op : BvOpKind) (w : Nat) (a b : CExpr)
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
  | rotList (left : Bool) (list amount : CExpr)
  | reverseList (e : CExpr)
  | natList (xs : List Nat)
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
    | .nat x, .nat y =>
      if y >= 128 then .nat 0 else .nat ((x <<< y) % (2 ^ 128))
    | _, _ => .err
  | .shr a b =>
    match evalExpr env a, evalExpr env b with
    | .nat x, .nat y =>
      if y >= 128 then .nat 0 else .nat ((x % (2 ^ 128)) >>> y)
    | _, _ => .err
  | .bvOp op w a b =>
    match evalExpr env a, evalExpr env b with
    | .nat x, .nat y =>
      if w == 0 then .err
      else
        match op with
        | .add => .nat ((x + y) % (2 ^ w))
        | .mul => .nat ((x * y) % (2 ^ w))
        | .shl => if y >= w then .nat 0 else .nat (((x % (2 ^ w)) <<< y) % (2 ^ w))
        | .shr => if y >= w then .nat 0 else .nat ((x % (2 ^ w)) >>> y)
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
  | .rotList left list amount =>
    match evalExpr env list, evalExpr env amount with
    | .list xs, .nat k =>
      .list (if left then List.rotateLeft xs k else List.rotateRight xs k)
    | _, _ => .err
  | .reverseList e =>
    match evalExpr env e with
    | .list xs => .list xs.reverse
    | _ => .err
  | .natList xs => .list (xs.map CVal.nat)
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

/-- Global list-length cap for non-exhaustive domains (`MAX_CORRECT_LIST_LEN = 10_000`). -/
def MAX_CORRECT_LIST_LEN : Nat := 10000

/-- Uniform Lean-safe exhaustive list-length cap matching Rust `MAX_EXHAUSTIVE_LIST_LEN` 1-to-1 (`RT3-2-3`). -/
def MAX_EXHAUSTIVE_LIST_LEN : Nat := 64

/-- Tail-recursive capped exponentiation `base ^ n` returning `none` as soon as it exceeds `cap`. -/
def powCappedAux (cap base : Nat) : Nat → Nat → Option Nat
  | 0, acc => if acc ≤ cap then some acc else none
  | n + 1, acc =>
    let next := acc * base
    if next > cap then none else powCappedAux cap base n next

/-- Tail-recursive Cartesian power `vals^n` (prevents C-stack overflow in Lean 4 kernel `by decide`, `RT3-2-3`). -/
def listCartesianAux (vals : List CVal) : Nat → List (List CVal) → List (List CVal)
  | 0, acc => acc
  | n + 1, acc =>
    listCartesianAux vals n (acc.flatMap (fun tail => vals.map (fun x => x :: tail)))

def listCartesian (vals : List CVal) (n : Nat) : List (List CVal) :=
  listCartesianAux vals n [[]]

def CDomain.finiteValues : CDomain → Option (List CVal)
  | .nat 0 => none
  | .nat bound => some ((List.range bound).map .nat)
  | .bool => some [.bool false, .bool true]
  | .pair a b =>
    match a.finiteValues, b.finiteValues with
    | some xs, some ys => some (xs.flatMap (fun x => ys.map (fun y => .pair x y)))
    | _, _ => none
  | .listOf elem (some n) =>
    if n > MAX_EXHAUSTIVE_LIST_LEN then none
    else
      match elem.finiteValues with
      | some xs => some ((listCartesian xs n).map .list)
      | none => none
  | .listOf _ none => none
  | .anyNat => none

def domainSizeCapped (cap : Nat) : CDomain → Option Nat
  | .nat bound => if bound > 0 && bound ≤ cap then some bound else none
  | .bool => if 2 ≤ cap then some 2 else none
  | .pair a b =>
    match domainSizeCapped cap a, domainSizeCapped cap b with
    | some sa, some sb =>
      let p := sa * sb
      if p ≤ cap then some p else none
    | _, _ => none
  | .listOf elem (some n) =>
    if n > MAX_EXHAUSTIVE_LIST_LEN then none
    else
      match domainSizeCapped cap elem with
      | some se =>
        if se == 0 then none
        else if se == 1 then (if 1 ≤ cap then some 1 else none)
        else powCappedAux cap se n 1
      | none => none
  | .listOf _ none => none
  | .anyNat => none

theorem listCartesianAux_sound {vals : List CVal} :
    ∀ n k acc, (∀ ts, ts ∈ acc → ts.length = k ∧ ∀ v, v ∈ ts → v ∈ vals) →
      ∀ ys, ys ∈ listCartesianAux vals n acc →
        ys.length = k + n ∧ ∀ v, v ∈ ys → v ∈ vals := by
  intro n
  induction n with
  | zero =>
    intro k acc hacc ys hys
    simpa [listCartesianAux] using hacc ys hys
  | succ n ih =>
    intro k acc hacc ys hys
    simp only [listCartesianAux] at hys
    have hacc' : ∀ ts, ts ∈ acc.flatMap (fun tail => vals.map (fun x => x :: tail)) →
        ts.length = k + 1 ∧ ∀ v, v ∈ ts → v ∈ vals := by
      intro ts hts
      simp only [List.mem_flatMap, List.mem_map] at hts
      rcases hts with ⟨tail, htail, x, hx, rfl⟩
      obtain ⟨hlen, hmem⟩ := hacc tail htail
      constructor
      · simp [hlen]
      · intro v hv
        simp at hv
        rcases hv with rfl | hv
        · exact hx
        · exact hmem v hv
    have hres := ih (k + 1) _ hacc' ys hys
    have hadd : k + 1 + n = k + (n + 1) := by omega
    rw [hadd] at hres
    exact hres

theorem listCartesian_sound {vals : List CVal} :
    ∀ n ys, ys ∈ listCartesian vals n →
      ys.length = n ∧ ∀ v, v ∈ ys → v ∈ vals := by
  intro n ys hys
  have h := listCartesianAux_sound (vals := vals) n 0 [[]] (by
    intro ts hts
    simp at hts
    subst hts
    exact ⟨rfl, by simp⟩) ys hys
  simpa using h

theorem listCartesianAux_complete {vals : List CVal} :
    ∀ n k acc, (∀ ts, ts.length = k → (∀ v, v ∈ ts → v ∈ vals) → ts ∈ acc) →
      ∀ ys, ys.length = n + k → (∀ v, v ∈ ys → v ∈ vals) →
        ys ∈ listCartesianAux vals n acc := by
  intro n
  induction n with
  | zero =>
    intro k acc hacc ys hlen hmem
    simp only [listCartesianAux]
    exact hacc ys (by simpa using hlen) hmem
  | succ n ih =>
    intro k acc hacc ys hlen hmem
    simp only [listCartesianAux]
    apply ih (k + 1) _ ?_ ys (by omega) hmem
    intro ts htslen htsmem
    cases ts with
    | nil => simp only [List.length_nil] at htslen; exact False.elim (Nat.succ_ne_zero k htslen.symm)
    | cons x xs =>
      have hxslen : xs.length = k := by simpa using htslen
      simp only [List.mem_flatMap, List.mem_map]
      refine ⟨xs, hacc xs hxslen (fun v hv => htsmem v (by simp [hv])), x, ?_, rfl⟩
      exact htsmem x (by simp)

theorem listCartesian_complete {vals : List CVal} :
    ∀ n ys, ys.length = n → (∀ v, v ∈ ys → v ∈ vals) →
      ys ∈ listCartesian vals n := by
  intro n ys hlen hmem
  apply listCartesianAux_complete n 0 [[]]
  · intro ts htslen _
    cases ts with
    | nil => simp
    | cons _ tail => simp only [List.length_cons] at htslen; exact False.elim (Nat.succ_ne_zero tail.length htslen)
  · simpa using hlen
  · exact hmem

theorem finiteValues_mem {d : CDomain} {vals : List CVal}
    (h : d.finiteValues = some vals) :
    ∀ v, domainHolds d v ↔ v ∈ vals := by
  induction d generalizing vals with
  | nat bound =>
    cases bound with
    | zero => simp [CDomain.finiteValues] at h
    | succ b =>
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
      by_cases hgt : n > MAX_EXHAUSTIVE_LIST_LEN
      · simp [hgt] at h
      · simp only [hgt, ↓reduceIte] at h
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

/-- Non-emptiness & list-length check rejecting `CDomain.nat 0`, any empty product/list domain,
    and fixed-length lists exceeding `MAX_CORRECT_LIST_LEN` (`R2-LEAN-06`, `RT3-2-3`), matching
    Rust `core_v3_correct::domain_non_empty` 1-to-1. -/
def CDomain.isNonEmpty : CDomain → Bool
  | .nat bound => bound > 0
  | .bool => true
  | .pair a b => a.isNonEmpty && b.isNonEmpty
  | .listOf elem none => elem.isNonEmpty
  | .listOf elem (some 0) => elem.isNonEmpty
  | .listOf elem (some (n + 1)) => decide (n + 1 ≤ MAX_CORRECT_LIST_LEN) && elem.isNonEmpty
  | .anyNat => true

theorem CDomain.isNonEmpty_sound : ∀ (d : CDomain), d.isNonEmpty = true → ∃ v, domainHolds d v
  | .nat bound, h => by
      simp only [CDomain.isNonEmpty, decide_eq_true_eq] at h
      exact ⟨.nat 0, 0, rfl, h⟩
  | .bool, _ => ⟨.bool false, false, rfl⟩
  | .pair a b, h => by
      simp only [CDomain.isNonEmpty, Bool.and_eq_true] at h
      obtain ⟨va, hva⟩ := CDomain.isNonEmpty_sound a h.1
      obtain ⟨vb, hvb⟩ := CDomain.isNonEmpty_sound b h.2
      exact ⟨.pair va vb, va, vb, rfl, hva, hvb⟩
  | .listOf _ none, _ => ⟨.list [], [], rfl, fun _ hx => by cases hx⟩
  | .listOf _ (some 0), _ => ⟨.list [], [], rfl, rfl, fun _ hx => by cases hx⟩
  | .listOf elem (some (n + 1)), h => by
      simp only [CDomain.isNonEmpty, Bool.and_eq_true] at h
      obtain ⟨v, hv⟩ := CDomain.isNonEmpty_sound elem h.2
      exact ⟨.list (List.replicate (n + 1) v), List.replicate (n + 1) v, rfl,
             List.length_replicate (n + 1) v, fun x hx => by
               have heq : x = v := List.eq_of_mem_replicate hx
               rw [heq]; exact hv⟩
  | .anyNat, _ => ⟨.nat 0, 0, rfl⟩

/-- Decidable domain membership check (used to verify fixed-width ciphertext bounds). -/
def domainHoldsBool : CDomain → CVal → Bool
  | .nat bound, .nat n => decide (n < bound)
  | .bool, .bool _ => true
  | .pair a b, .pair x y => domainHoldsBool a x && domainHoldsBool b y
  | .listOf elem none, .list xs => xs.all (domainHoldsBool elem)
  | .listOf elem (some n), .list xs => (xs.length == n) && xs.all (domainHoldsBool elem)
  | .anyNat, .nat _ => true
  | _, _ => false

def exprHasShift : CExpr → Bool
  | .shl _ _ | .shr _ _ => true
  | .bvOp .shl _ _ _ | .bvOp .shr _ _ _ => true
  | .bvOp _ _ a b => exprHasShift a || exprHasShift b
  | .pair a b | .listCons a b | .index a b | .add a b | .sub a b | .mul a b
  | .mod a b | .xor a b | .bitAnd a b | .bitOr a b | .eq a b | .lt a b | .le a b
  | .band a b | .bor a b | .modAdd a b _ | .modSub a b _ | .rotList _ a b =>
      exprHasShift a || exprHasShift b
  | .fst e | .snd e | .len e | .bnot e | .reverseList e => exprHasShift e
  | .mapList _ l b | .mapRange _ l b | .letIn _ l b => exprHasShift l || exprHasShift b
  | .zipMap _ _ a b body => exprHasShift a || exprHasShift b || exprHasShift body
  | .ite c t f => exprHasShift c || exprHasShift t || exprHasShift f
  | _ => false

def SymObligation (s : CCScheme) : Prop :=
  ∀ k, domainHolds s.keyDomain k →
  ∀ m, domainHolds s.msgDomain m →
    evalPre s.encrypt [m, k] = true ∧
    match evalMethod s.encrypt [m, k] with
    | .err => False
    | c =>
      evalPre s.decrypt [c, k] = true ∧
      match evalMethod s.decrypt [c, k] with
      | .err => False
      | out => out = m

/-- Genuine PKE decrypt-after-encrypt round-trip correctness (`DEEP-KRN-08`, `W1-P2-02`, never vacuous). -/
def PkeObligation (s : CCScheme) : Prop :=
  (∃ kp, domainHolds s.keyDomain kp) ∧
  (∃ m, domainHolds s.msgDomain m) ∧
  ∀ pk sk, domainHolds s.keyDomain (.pair pk sk) →
  ∀ m, domainHolds s.msgDomain m →
    evalPre s.encrypt [m, pk] = true ∧
    match evalMethod s.encrypt [m, pk] with
    | .err => False
    | c =>
      evalPre s.decrypt [c, sk] = true ∧
      match evalMethod s.decrypt [c, sk] with
      | .err => False
      | out => out = m

/-- Genuine KEM decaps-after-encaps round-trip correctness (`DEEP-KRN-08`, `W1-P2-02`, never vacuous). -/
def KemObligation (s : CCScheme) : Prop :=
  (∃ kp, domainHolds s.keyDomain kp) ∧
  (∃ r, domainHolds s.msgDomain r) ∧
  ∀ pk sk, domainHolds s.keyDomain (.pair pk sk) →
  ∀ r, domainHolds s.msgDomain r →
    evalPre s.encrypt [r, pk] = true ∧
    match evalMethod s.encrypt [r, pk] with
    | .pair ct ss =>
      evalPre s.decrypt [ct, sk] = true ∧
      match evalMethod s.decrypt [ct, sk] with
      | .err => False
      | out => out = ss
    | _ => False

def CorrectObligation (s : CCScheme) : Prop :=
  match s.kind with
  | .symEnc | .blockCipher | .codec => SymObligation s
  | .pke => PkeObligation s
  | .kem => KemObligation s

inductive DerivedRule where
  | xorScalar (other : CExpr)
  | xorList (other : CExpr)
  | addMod (q : Nat) (other : CExpr) (lhsData : Bool)
  | subMod (q : Nat) (other : CExpr) (lhsData : Bool)
  | mapList (inner : DerivedRule)
  | rotList (left : Bool) (amount : CExpr)
  | reverseList
  | permute (perm inv : List Nat)
  | sbox (table invTable : List Nat)
  | feistel (f : CExpr)
  | swapPair
  | loop (values : List Nat) (var : String) (body : List DerivedRule)
  | unsupported
  deriving Repr

inductive CorrectProof where
  | exhaustive
  | xorScalar
  | xorListScalarKey
  | xorZipKey
  | addModScalar (q : Nat)
  | addModListScalarKey (q : Nat)
  | addModZipKey (q : Nat)
  | derived (rules : List DerivedRule)
  deriving Repr

def CORRECT_MAX_EXHAUSTIVE : Nat := 100000

def paramsOk (s : CCScheme) : Bool :=
  s.encrypt.params == ["m", "k"] && s.decrypt.params == ["c", "k"]

def noPre (s : CCScheme) : Bool :=
  s.encrypt.precondition == none && s.decrypt.precondition == none

def checkPairExhaustive (s : CCScheme) (k m : CVal) : Bool :=
  if !(evalPre s.encrypt [m, k]) then false
  else
    match evalMethod s.encrypt [m, k] with
    | .err => false
    | c =>
      if exprHasShift s.encrypt.body && !(domainHoldsBool s.msgDomain c) then false
      else if !(evalPre s.decrypt [c, k]) then false
      else
        match evalMethod s.decrypt [c, k] with
        | .err => false
        | out => out == m

def kindOk (s : CCScheme) : Bool :=
  decide (s.kind = .symEnc) || decide (s.kind = .blockCipher) || decide (s.kind = .codec)

def domainsNonEmpty (s : CCScheme) : Bool :=
  s.keyDomain.isNonEmpty && s.msgDomain.isNonEmpty

def exhaustiveCheck (s : CCScheme) : Bool :=
  if !domainsNonEmpty s then false
  else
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

def lookupEnvDom (env : List (String × CDomain)) (name : String) : Option CDomain :=
  match env with
  | [] => none
  | (n, d) :: rest => if n == name then some d else lookupEnvDom rest name

def pow2Exp (b : Nat) : Option Nat :=
  (List.range 129).find? (fun e => (2 ^ e == b))

theorem pow2Exp_sound {b e : Nat} (h : pow2Exp b = some e) : b = 2 ^ e := by
  unfold pow2Exp at h
  have hp := List.find?_some h
  simp only [beq_iff_eq] at hp
  exact hp.symm

def exprDomain (env : List (String × CDomain)) : CExpr → Option CDomain
  | .var n => lookupEnvDom env n
  | .natLit _ => some .anyNat
  | .boolLit _ => some .bool
  | .pair a b =>
    match exprDomain env a, exprDomain env b with
    | some da, some db => some (.pair da db)
    | _, _ => none
  | .fst e =>
    match exprDomain env e with
    | some (.pair a _) => some a
    | _ => none
  | .snd e =>
    match exprDomain env e with
    | some (.pair _ b) => some b
    | _ => none
  | .listNil => some (.listOf .anyNat (some 0))
  | .listCons h t =>
    match exprDomain env h, exprDomain env t with
    | some dh, some (.listOf elem (some n)) =>
      if domainNatOnly dh && domainNatOnly elem then
        some (.listOf .anyNat (some (n + 1)))
      else none
    | _, _ => none
  | .len e =>
    match exprDomain env e with
    | some (.listOf _ _) => some .anyNat
    | _ => none
  | .index base idx =>
    match exprDomain env base with
    | some (.listOf elem (some len)) =>
      match idx with
      | .natLit i => if i < len then some elem else none
      | .var n =>
        match lookupEnvDom env n with
        | some (.nat bound) => if bound ≤ len then some elem else none
        | _ => none
      | _ => none
    | _ => none
  | .add a b | .sub a b | .mul a b | .xor a b | .bitAnd a b | .bitOr a b
  | .shl a b | .shr a b =>
    match exprDomain env a, exprDomain env b with
    | some da, some db => if domainNatOnly da && domainNatOnly db then some .anyNat else none
    | _, _ => none
  | .bvOp _ w a b =>
    if w == 0 then none
    else match exprDomain env a, exprDomain env b with
      | some da, some db => if domainNatOnly da && domainNatOnly db then some (.nat (2 ^ w)) else none
      | _, _ => none
  | .mod a b =>
    match b with
    | .natLit q =>
      match exprDomain env a with
      | some da => if q > 0 && domainNatOnly da then some (.nat q) else none
      | none => none
    | _ => none
  | .modAdd a b q | .modSub a b q =>
    if q == 0 then none
    else
      match exprDomain env a, exprDomain env b with
      | some da, some db =>
        if domainNatOnly da && domainNatOnly db then some (.nat q) else none
      | _, _ => none
  | .eq a b =>
    match exprDomain env a, exprDomain env b with
    | some _, some _ => some .bool
    | _, _ => none
  | .lt a b | .le a b =>
    match exprDomain env a, exprDomain env b with
    | some da, some db =>
      if domainNatOnly da && domainNatOnly db then some .bool else none
    | _, _ => none
  | .bnot e =>
    match exprDomain env e with
    | some .bool => some .bool
    | _ => none
  | .band a b | .bor a b =>
    match exprDomain env a, exprDomain env b with
    | some .bool, some .bool => some .bool
    | _, _ => none
  | .ite c t f =>
    match exprDomain env c, exprDomain env t, exprDomain env f with
    | some .bool, some dt, some df => if dt == df then some dt else none
    | _, _, _ => none
  | .letIn n value body =>
    match exprDomain env value with
    | some dv => exprDomain ((n, dv) :: env) body
    | none => none
  | _ => none

def packInv16 : List Nat → Nat
  | [] => 0
  | v :: rest => v + 65536 * packInv16 rest

def sboxCheckAux (invLen : Nat) (packed : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | v :: rest, i =>
    decide (v < invLen) && (((packed >>> (16 * v)) % 65536) == i) &&
      sboxCheckAux invLen packed rest (i + 1)

def sboxValid (table invTable : List Nat) : Bool :=
  table.length == invTable.length &&
  decide (table.length ≤ 65536) &&
  invTable.all (fun w => decide (w < 65536)) &&
  sboxCheckAux invTable.length (packInv16 invTable) table 0

def permValid (perm inv : List Nat) : Bool :=
  perm.length == inv.length &&
  perm.all (fun x => x < perm.length) &&
  inv.all (fun x => x < perm.length) &&
  (List.range perm.length).all (fun i =>
    perm.getD (inv.getD i 0) 0 == i)

def checkDerivedRule (keyDomain : CDomain) (extraEnv : List (String × CDomain))
    (dom : CDomain) (rule : DerivedRule) : Option CDomain :=
  let env := ("k", keyDomain) :: extraEnv
  match rule with
  | .xorScalar other =>
    if !domainNatOnly dom then none
    else match exprDomain env other with
      | some od =>
        if !domainNatOnly od then none
        else match dom, od with
          | .nat x, .nat y =>
            if x == y && (pow2Exp x).isSome then some (.nat x) else none
          | .anyNat, .anyNat => some .anyNat
          | _, _ => none
      | none => none
  | .xorList other =>
    match dom with
    | .listOf elem (some len) =>
      match exprDomain env other with
      | some (.listOf oe (some olen)) =>
        if olen != len then none
        else match elem, oe with
          | .nat x, .nat y =>
            if x == y && (pow2Exp x).isSome then some (.listOf (.nat x) (some len)) else none
          | .anyNat, .anyNat => some (.listOf .anyNat (some len))
          | _, _ => none
      | _ => none
    | _ => none
  | .addMod q other _ | .subMod q other _ =>
    if q == 0 || !domainNatBelow q dom then none
    else match exprDomain env other with
      | some od => if domainNatOnly od then some (.nat q) else none
      | none => none
  | .mapList inner =>
    match dom with
    | .listOf elem len =>
      match checkDerivedRule keyDomain extraEnv elem inner with
      | some out => some (.listOf out len)
      | none => none
    | _ => none
  | .rotList _ amount =>
    match exprDomain env amount with
    | some ad =>
      if !domainNatOnly ad then none
      else match dom with
        | .listOf _ _ => some dom
        | _ => none
    | none => none
  | .reverseList =>
    match dom with
    | .listOf _ _ => some dom
    | _ => none
  | .permute perm inv =>
    if !permValid perm inv then none
    else match dom with
    | .listOf elem (some len) =>
      if len == perm.length then some (.listOf elem (some len)) else none
    | _ => none
  | .sbox table invTable =>
    if !sboxValid table invTable then none
    else match dom with
    | .nat b => if b == table.length then some (.nat b) else none
    | _ => none
  | .feistel f =>
    match dom with
    | .pair a b =>
      if !domainNatOnly a || !domainNatOnly b then none
      else match exprDomain (("__x", .anyNat) :: env) f with
        | some fd => if domainNatOnly fd then some (.pair .anyNat .anyNat) else none
        | none => none
    | _ => none
  | .swapPair =>
    match dom with
    | .pair a b => some (.pair b a)
    | _ => none
  | .loop _ _ _ => none
  | .unsupported => none

def checkDerivedRules (keyDomain : CDomain) (rules : List DerivedRule)
    (dom : CDomain) : Option CDomain :=
  match rules with
  | [] => some dom
  | r :: rest =>
    match checkDerivedRule keyDomain [] dom r with
    | some d' => checkDerivedRules keyDomain rest d'
    | none => none

def listNatsExpr (ns : List Nat) : CExpr := .natList ns

def appRuleFwd (rule : DerivedRule) (x : CExpr) : CExpr :=
  match rule with
  | .xorScalar other => .xor x other
  | .xorList other =>
    .zipMap "x" "y" x other (.xor (.var "x") (.var "y"))
  | .addMod q other _ => .modAdd other x q
  | .subMod q other lhs =>
    if lhs then .modSub x other q else .modSub other x q
  | .mapList inner =>
    .mapList "x" x (appRuleFwd inner (.var "x"))
  | .rotList left amount => .rotList left x amount
  | .reverseList => .reverseList x
  | .permute perm _ =>
    .letIn "__s" x
      (.mapRange "__i" (.len (.var "__s"))
        (.index (.var "__s") (.index (listNatsExpr perm) (.var "__i"))))
  | .sbox table _ => .index (listNatsExpr table) x
  | .feistel f =>
    .pair (.snd x)
      (.xor (.fst x) (.letIn "__x" (.snd x) f))
  | .swapPair =>
    .pair (.snd x) (.fst x)
  | .loop _ _ _ | .unsupported => .err

def appRuleInv (rule : DerivedRule) (x : CExpr) : CExpr :=
  match rule with
  | .xorScalar _ | .xorList _ => appRuleFwd rule x
  | .addMod q other _ => .modSub x other q
  | .subMod q other lhs =>
    if lhs then .modAdd x other q else .modSub other x q
  | .mapList inner =>
    .mapList "x" x (appRuleInv inner (.var "x"))
  | .rotList left amount => .rotList (!left) x amount
  | .reverseList => .reverseList x
  | .permute _ inv =>
    .letIn "__s" x
      (.mapRange "__i" (.len (.var "__s"))
        (.index (.var "__s") (.index (listNatsExpr inv) (.var "__i"))))
  | .sbox _ invTable => .index (listNatsExpr invTable) x
  | .feistel f =>
    .pair (.xor (.snd x) (.letIn "__x" (.fst x) f)) (.fst x)
  | .swapPair => appRuleFwd rule x
  | .loop _ _ _ | .unsupported => .err

def normalizeCExpr : CExpr → CExpr
  | .var n => .var n
  | .natLit n => .natLit n
  | .boolLit b => .boolLit b
  | .pair a b => .pair (normalizeCExpr a) (normalizeCExpr b)
  | .fst e =>
    match normalizeCExpr e with
    | .pair a _ => a
    | ne => .fst ne
  | .snd e =>
    match normalizeCExpr e with
    | .pair _ b => b
    | ne => .snd ne
  | .listNil => .listNil
  | .listCons a b => .listCons (normalizeCExpr a) (normalizeCExpr b)
  | .mapList v l body => .mapList v (normalizeCExpr l) (normalizeCExpr body)
  | .mapRange v bound body => .mapRange v (normalizeCExpr bound) (normalizeCExpr body)
  | .zipMap va vb la lb body =>
    .zipMap va vb (normalizeCExpr la) (normalizeCExpr lb) (normalizeCExpr body)
  | .len e => .len (normalizeCExpr e)
  | .index a b => .index (normalizeCExpr a) (normalizeCExpr b)
  | .add a b => .add (normalizeCExpr a) (normalizeCExpr b)
  | .sub a b => .sub (normalizeCExpr a) (normalizeCExpr b)
  | .mul a b => .mul (normalizeCExpr a) (normalizeCExpr b)
  | .mod a b => .mod (normalizeCExpr a) (normalizeCExpr b)
  | .xor a b => .xor (normalizeCExpr a) (normalizeCExpr b)
  | .bitAnd a b => .bitAnd (normalizeCExpr a) (normalizeCExpr b)
  | .bitOr a b => .bitOr (normalizeCExpr a) (normalizeCExpr b)
  | .shl a b => .shl (normalizeCExpr a) (normalizeCExpr b)
  | .shr a b => .shr (normalizeCExpr a) (normalizeCExpr b)
  | .bvOp op w a b => .bvOp op w (normalizeCExpr a) (normalizeCExpr b)
  | .eq a b => .eq (normalizeCExpr a) (normalizeCExpr b)
  | .lt a b => .lt (normalizeCExpr a) (normalizeCExpr b)
  | .le a b => .le (normalizeCExpr a) (normalizeCExpr b)
  | .bnot e => .bnot (normalizeCExpr e)
  | .band a b => .band (normalizeCExpr a) (normalizeCExpr b)
  | .bor a b => .bor (normalizeCExpr a) (normalizeCExpr b)
  | .ite c t f => .ite (normalizeCExpr c) (normalizeCExpr t) (normalizeCExpr f)
  | .letIn n value body => .letIn n (normalizeCExpr value) (normalizeCExpr body)
  | .modAdd a b q => .modAdd (normalizeCExpr a) (normalizeCExpr b) q
  | .modSub a b q => .modSub (normalizeCExpr a) (normalizeCExpr b) q
  | .rotList left list amount =>
    .rotList left (normalizeCExpr list) (normalizeCExpr amount)
  | .reverseList e => .reverseList (normalizeCExpr e)
  | .natList xs => .natList xs
  | .err => .err

def composeDerivedFwd (rules : List DerivedRule) (input : CExpr) : CExpr :=
  rules.reverse.foldl (fun acc r => appRuleFwd r acc) input

def composeDerivedInv (rules : List DerivedRule) (input : CExpr) : CExpr :=
  rules.foldl (fun acc r => appRuleInv r acc) input

def checkDerivedProof (s : CCScheme) (rules : List DerivedRule) : Bool :=
  kindOk s && paramsOk s && noPre s &&
  (match checkDerivedRules s.keyDomain rules.reverse s.msgDomain with
   | some _ => true
   | none => false) &&
  decide (normalizeCExpr s.encrypt.body =
    normalizeCExpr (composeDerivedFwd rules (.var "m"))) &&
  decide (normalizeCExpr s.decrypt.body =
    normalizeCExpr (composeDerivedInv rules (.var "c")))

def checkProofCore (s : CCScheme) : CorrectProof → Bool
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
  | .derived rules => checkDerivedProof s rules

/-- Top-level correctness certificate checker (`R2-LEAN-06`):
    enforces non-empty key & message domains (`domainsNonEmpty`, rejecting `CDomain.nat 0`)
    before dispatching to `checkProofCore`. -/
def checkProof (s : CCScheme) (p : CorrectProof) : Bool :=
  domainsNonEmpty s && checkProofCore s p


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
    (hpair : checkPairExhaustive s k m = true) :
    evalPre s.encrypt [m, k] = true ∧
    match evalMethod s.encrypt [m, k] with
    | .err => False
    | c =>
      evalPre s.decrypt [c, k] = true ∧
      match evalMethod s.decrypt [c, k] with
      | .err => False
      | out => out = m := by
  unfold checkPairExhaustive at hpair
  cases hpreE : evalPre s.encrypt [m, k] with
  | false => simp [hpreE] at hpair
  | true =>
    refine ⟨rfl, ?_⟩
    simp only [hpreE, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpair
    cases hc : evalMethod s.encrypt [m, k] with
    | err => rw [hc] at hpair; cases hpair
    | nat n =>
      simp only [hc] at hpair
      by_cases hsh : (exprHasShift s.encrypt.body && !(domainHoldsBool s.msgDomain (.nat n))) = true
      · simp only [hsh, ↓reduceIte] at hpair; cases hpair
      · simp only [hsh, Bool.false_eq_true, ↓reduceIte] at hpair
        cases hpreD : evalPre s.decrypt [.nat n, k] with
        | false => simp [hpreD] at hpair
        | true =>
          refine ⟨hpreD, ?_⟩
          simp only [hpreD, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpair
          cases hd : evalMethod s.decrypt [.nat n, k] with
          | err => rw [hd] at hpair; cases hpair
          | nat _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; exact hpair
          | bool _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; exact hpair
          | pair _ _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; exact hpair
          | list _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; exact hpair
    | bool b =>
      simp only [hc] at hpair
      by_cases hsh : (exprHasShift s.encrypt.body && !(domainHoldsBool s.msgDomain (.bool b))) = true
      · simp only [hsh, ↓reduceIte] at hpair; cases hpair
      · simp only [hsh, Bool.false_eq_true, ↓reduceIte] at hpair
        cases hpreD : evalPre s.decrypt [.bool b, k] with
        | false => simp [hpreD] at hpair
        | true =>
          refine ⟨hpreD, ?_⟩
          simp only [hpreD, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpair
          cases hd : evalMethod s.decrypt [.bool b, k] with
          | err => rw [hd] at hpair; cases hpair
          | nat _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; exact hpair
          | bool _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; exact hpair
          | pair _ _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; exact hpair
          | list _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; exact hpair
    | pair a b =>
      simp only [hc] at hpair
      by_cases hsh : (exprHasShift s.encrypt.body && !(domainHoldsBool s.msgDomain (.pair a b))) = true
      · simp only [hsh, ↓reduceIte] at hpair; cases hpair
      · simp only [hsh, Bool.false_eq_true, ↓reduceIte] at hpair
        cases hpreD : evalPre s.decrypt [.pair a b, k] with
        | false => simp [hpreD] at hpair
        | true =>
          refine ⟨hpreD, ?_⟩
          simp only [hpreD, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpair
          cases hd : evalMethod s.decrypt [.pair a b, k] with
          | err => rw [hd] at hpair; cases hpair
          | nat _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; exact hpair
          | bool _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; exact hpair
          | pair _ _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; exact hpair
          | list _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; exact hpair
    | list xs =>
      simp only [hc] at hpair
      by_cases hsh : (exprHasShift s.encrypt.body && !(domainHoldsBool s.msgDomain (.list xs))) = true
      · simp only [hsh, ↓reduceIte] at hpair; cases hpair
      · simp only [hsh, Bool.false_eq_true, ↓reduceIte] at hpair
        cases hpreD : evalPre s.decrypt [.list xs, k] with
        | false => simp [hpreD] at hpair
        | true =>
          refine ⟨hpreD, ?_⟩
          simp only [hpreD, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpair
          cases hd : evalMethod s.decrypt [.list xs, k] with
          | err => rw [hd] at hpair; cases hpair
          | nat _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; exact hpair
          | bool _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; exact hpair
          | pair _ _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; exact hpair
          | list _ => rw [hd] at hpair; simp only [beq_iff_eq] at hpair; exact hpair

theorem exhaustiveCheck_pair (s : CCScheme) (hf : exhaustiveCheck s = true)
    {k m : CVal} (hk : domainHolds s.keyDomain k) (hm : domainHolds s.msgDomain m) :
    checkPairExhaustive s k m = true := by
  unfold exhaustiveCheck at hf
  by_cases hne : domainsNonEmpty s = true
  · simp only [hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hf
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
  · simp only [hne, Bool.not_false, ↓reduceIte] at hf; cases hf

theorem checkProof_exhaustive_sound (s : CCScheme) (h : kindOk s = true ∧ exhaustiveCheck s = true) :
    CorrectObligation s := by
  obtain ⟨hkind, hcheck⟩ := h
  cases hk : s.kind with
  | pke => simp [kindOk, hk] at hkind
  | kem => simp [kindOk, hk] at hkind
  | symEnc =>
    simp only [CorrectObligation, hk]
    intro k hkdom m hmdom
    exact checkPairExhaustive_sound s k m (exhaustiveCheck_pair s hcheck hkdom hmdom)
  | blockCipher =>
    simp only [CorrectObligation, hk]
    intro k hkdom m hmdom
    exact checkPairExhaustive_sound s k m (exhaustiveCheck_pair s hcheck hkdom hmdom)
  | codec =>
    simp only [CorrectObligation, hk]
    intro k hkdom m hmdom
    exact checkPairExhaustive_sound s k m (exhaustiveCheck_pair s hcheck hkdom hmdom)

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


theorem symObligation_to_correct {s : CCScheme} (hkind : kindOk s = true) (h : SymObligation s) :
    CorrectObligation s := by
  cases hk : s.kind with
  | pke => simp [kindOk, hk] at hkind
  | kem => simp [kindOk, hk] at hkind
  | symEnc => simp only [CorrectObligation, hk]; exact h
  | blockCipher => simp only [CorrectObligation, hk]; exact h
  | codec => simp only [CorrectObligation, hk]; exact h

theorem evalPre_none_true (m : CCMethod) (args : List CVal) (h : m.precondition = none) :
    evalPre m args = true := by
  simp [evalPre, h]

theorem checkProof_xorScalar_sound (s : CCScheme) (h : checkProofCore s .xorScalar = true) :
    CorrectObligation s := by
  rcases s with ⟨sname, skind, kd, md, enc, dec⟩
  rcases enc with ⟨ep, eb, epre⟩
  rcases dec with ⟨dp, db, dpre⟩
  simp only [checkProofCore, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hkind, hparams⟩, hpre⟩, hkeynat⟩, hmsgnat⟩, hbodyE⟩, hbodyD⟩
  simp only [paramsOk, Bool.and_eq_true, beq_iff_eq] at hparams
  rcases hparams with ⟨hep, hdp⟩
  simp only [noPre, Bool.and_eq_true, beq_iff_eq] at hpre
  rcases hpre with ⟨hpreE, hpreD⟩
  subst hep; subst hdp; subst hpreE; subst hpreD
  apply symObligation_to_correct (s := { schemeName := sname, kind := skind, keyDomain := kd, msgDomain := md, encrypt := { params := ["m", "k"], body := eb, precondition := none }, decrypt := { params := ["c", "k"], body := db, precondition := none } }) hkind
  intro k hkdom m hmdom
  refine ⟨rfl, ?_⟩
  obtain ⟨kn, rfl⟩ := domainNatOnly_sound hkeynat k hkdom
  obtain ⟨mn, rfl⟩ := domainNatOnly_sound hmsgnat m hmdom
  have henc : evalMethod { params := ["m", "k"], body := eb, precondition := none } [.nat mn, .nat kn]
      = .nat (mn ^^^ kn) := by
    simpa using evalMethod_canon_mk_xor eb (.nat mn) (.nat kn) hbodyE
  have hdec : evalMethod { params := ["c", "k"], body := db, precondition := none } [.nat (mn ^^^ kn), .nat kn]
      = .nat ((mn ^^^ kn) ^^^ kn) := by
    simpa using evalMethod_canon_ck_xor db (.nat (mn ^^^ kn)) (.nat kn) hbodyD
  rw [henc]
  refine ⟨rfl, ?_⟩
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
    (h : checkProofCore s .xorListScalarKey = true) : CorrectObligation s := by
  rcases s with ⟨sname, skind, kd, md, enc, dec⟩
  rcases enc with ⟨ep, eb, epre⟩
  rcases dec with ⟨dp, db, dpre⟩
  simp only [checkProofCore, Bool.and_eq_true] at h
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
              decrypt := { params := ["c", "k"], body := db, precondition := none } }) hkind
    intro k hkdom m hmdom
    refine ⟨rfl, ?_⟩
    obtain ⟨kn, rfl⟩ := domainNatOnly_sound hkeynat k hkdom
    obtain ⟨xs, rfl, _, hxs⟩ := domainListNat_sound (elem := elem) (len := len) (v := m) hmsgnat hmdom
    have henc : evalMethod { params := ["m", "k"], body := eb, precondition := none }
        [.list xs, .nat kn] = .list (xs.map (xorStep kn)) := by
      simpa using evalMethod_canon_mk_mapList_xor eb (.list xs) kn hbodyE
    have hdec : evalMethod { params := ["c", "k"], body := db, precondition := none }
        [.list (xs.map (xorStep kn)), .nat kn] = .list ((xs.map (xorStep kn)).map (xorStep kn)) := by
      simpa using evalMethod_canon_ck_mapList_xor db (.list (xs.map (xorStep kn))) kn hbodyD
    rw [henc]
    refine ⟨rfl, ?_⟩
    rw [hdec]
    simp [xorStep_map_invol xs kn hxs]

theorem checkProof_xorZipKey_sound (s : CCScheme)
    (h : checkProofCore s .xorZipKey = true) : CorrectObligation s := by
  rcases s with ⟨sname, skind, kd, md, enc, dec⟩
  rcases enc with ⟨ep, eb, epre⟩
  rcases dec with ⟨dp, db, dpre⟩
  simp only [checkProofCore, Bool.and_eq_true] at h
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
            decrypt := { params := ["c", "k"], body := db, precondition := none } }) hkind
  intro k hkdom m hmdom
  refine ⟨rfl, ?_⟩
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
  refine ⟨rfl, ?_⟩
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
    (h : checkProofCore s (.addModScalar q) = true) : CorrectObligation s := by
  rcases s with ⟨sname, skind, kd, md, enc, dec⟩
  rcases enc with ⟨ep, eb, epre⟩
  rcases dec with ⟨dp, db, dpre⟩
  simp only [checkProofCore, Bool.and_eq_true] at h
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
            decrypt := { params := ["c", "k"], body := db, precondition := none } }) hkind
  intro k hkdom m hmdom
  refine ⟨rfl, ?_⟩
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
  refine ⟨rfl, ?_⟩
  rw [hdec]
  rw [nat_mod_add_sub q mn kn hqpos hmn]

theorem checkProof_addModListScalarKey_sound (s : CCScheme) (q : Nat)
    (h : checkProofCore s (.addModListScalarKey q) = true) : CorrectObligation s := by
  rcases s with ⟨sname, skind, kd, md, enc, dec⟩
  rcases enc with ⟨ep, eb, epre⟩
  rcases dec with ⟨dp, db, dpre⟩
  simp only [checkProofCore, Bool.and_eq_true] at h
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
            decrypt := { params := ["c", "k"], body := db, precondition := none } }) hkind
  intro k hkdom m hmdom
  refine ⟨rfl, ?_⟩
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
  refine ⟨rfl, ?_⟩
  rw [hdec]
  simp [addStep_map_subStep_map_cancel xs q kn hqpos hxs]

theorem checkProof_addModZipKey_sound (s : CCScheme) (q : Nat)
    (h : checkProofCore s (.addModZipKey q) = true) : CorrectObligation s := by
  rcases s with ⟨sname, skind, kd, md, enc, dec⟩
  rcases enc with ⟨ep, eb, epre⟩
  rcases dec with ⟨dp, db, dpre⟩
  simp only [checkProofCore, Bool.and_eq_true] at h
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
            decrypt := { params := ["c", "k"], body := db, precondition := none } }) hkind
  intro k hkdom m hmdom
  refine ⟨rfl, ?_⟩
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
  refine ⟨rfl, ?_⟩
  rw [hdec]
  simp [addZip_subZip_cancel q hqpos xs ys hlen hxs hys]

/-! ## 8b. Derived-rule Expression Domain Soundness and Environment Agreement -/

def EnvConsistent (envDom : List (String × CDomain)) (varEnv : String → CVal) : Prop :=
  ∀ name d, lookupEnvDom envDom name = some d → domainHolds d (varEnv name)

theorem list_getD_eq_getElem {α : Type} (l : List α) (i : Nat) (d : α)
    (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

set_option maxHeartbeats 1000000 in
theorem exprDomain_sound :
    ∀ (e : CExpr) (envDom : List (String × CDomain)) (varEnv : String → CVal),
      EnvConsistent envDom varEnv → ∀ d,
      exprDomain envDom e = some d → domainHolds d (evalExpr varEnv e) := by
  intro e
  induction e with
  | var n =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    exact hcons n d h
  | natLit n =>
    intro envDom varEnv hcons d h
    simp only [exprDomain, Option.some.injEq] at h
    subst h
    exact ⟨n, rfl⟩
  | boolLit b =>
    intro envDom varEnv hcons d h
    simp only [exprDomain, Option.some.injEq] at h
    subst h
    exact ⟨b, rfl⟩
  | pair a b iha ihb =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        simp only [ha, hb] at h
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨evalExpr varEnv a, evalExpr varEnv b, rfl,
          iha envDom varEnv hcons da ha, ihb envDom varEnv hcons db hb⟩
  | fst e ih =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases he : exprDomain envDom e with
    | none => simp only [he] at h; cases h
    | some de =>
      simp only [he] at h
      cases de with
      | pair a b =>
        simp only [Option.some.injEq] at h
        subst h
        have hv := ih envDom varEnv hcons (.pair a b) he
        rcases hv with ⟨x, y, hpair, hx, hy⟩
        simp only [evalExpr, hpair]
        exact hx
      | _ => cases h
  | snd e ih =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases he : exprDomain envDom e with
    | none => simp only [he] at h; cases h
    | some de =>
      simp only [he] at h
      cases de with
      | pair a b =>
        simp only [Option.some.injEq] at h
        subst h
        have hv := ih envDom varEnv hcons (.pair a b) he
        rcases hv with ⟨x, y, hpair, hx, hy⟩
        simp only [evalExpr, hpair]
        exact hy
      | _ => cases h
  | listNil =>
    intro envDom varEnv hcons d h
    simp only [exprDomain, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, rfl, by intro x hx; simp at hx⟩
  | listCons hd tl ihh iht =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases hh : exprDomain envDom hd with
    | none => simp only [hh] at h; cases h
    | some dh =>
      cases ht : exprDomain envDom tl with
      | none => simp only [hh, ht] at h; cases h
      | some dt =>
        cases dt with
        | listOf elem len =>
          cases len with
          | none => simp only [hh, ht] at h; cases h
          | some n =>
            simp only [hh, ht] at h
            by_cases hcond : (domainNatOnly dh && domainNatOnly elem) = true
            · rw [if_pos hcond] at h
              simp only [Option.some.injEq] at h
              subst h
              have hdval := ihh envDom varEnv hcons dh hh
              have hhonly : domainNatOnly dh = true := (Bool.and_eq_true _ _ |>.mp hcond).1
              have heonly : domainNatOnly elem = true := (Bool.and_eq_true _ _ |>.mp hcond).2
              have htail := iht envDom varEnv hcons (.listOf elem (some n)) ht
              rcases htail with ⟨xs, hxs, hlen, hmem⟩
              rcases domainNatOnly_sound hhonly (evalExpr varEnv hd) hdval with ⟨m, hm⟩
              simp only [evalExpr, hm, hxs]
              refine ⟨CVal.nat m :: xs, rfl, ?_, ?_⟩
              · simp [hlen]
              · intro x hx
                simp only [List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact ⟨m, rfl⟩
                · exact domainNatOnly_sound heonly x (hmem x hx)
            · simp only [if_neg hcond] at h; cases h
        | _ => simp only [hh, ht] at h; cases h
  | len e ih =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases he : exprDomain envDom e with
    | none => simp only [he] at h; cases h
    | some de =>
      simp only [he] at h
      cases de with
      | listOf elem len =>
        simp only [Option.some.injEq] at h
        subst h
        have hv := ih envDom varEnv hcons (.listOf elem len) he
        rcases domainListElem_sound hv with ⟨xs, hxs, _, _⟩
        simp only [evalExpr, hxs]
        exact ⟨xs.length, rfl⟩
      | _ => cases h
  | index base idx ihb ihi =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases hb : exprDomain envDom base with
    | none => simp only [hb] at h; cases h
    | some db =>
      cases db with
      | listOf elem len =>
        cases len with
        | none => simp only [exprDomain, hb] at h; cases h
        | some n =>
          cases idx with
          | natLit i =>
            simp only [exprDomain, hb] at h
            by_cases hi : i < n
            · rw [if_pos hi] at h
              simp only [Option.some.injEq] at h
              subst h
              have hv := ihb envDom varEnv hcons (.listOf elem (some n)) hb
              rcases hv with ⟨xs, hxs, hlen, hmem⟩
              simp only [evalExpr, hxs]
              have hlen' : i < xs.length := by omega
              rw [list_getD_eq_getElem xs i .err hlen']
              exact hmem xs[i] (List.getElem_mem hlen')
            · simp only [if_neg hi] at h; cases h
          | var nm =>
            cases hlook : lookupEnvDom envDom nm with
            | none => simp only [exprDomain, hb, hlook] at h; cases h
            | some idom =>
              cases idom with
              | nat bound =>
                simp only [exprDomain, hb, hlook] at h
                by_cases hle : bound ≤ n
                · rw [if_pos hle] at h
                  simp only [Option.some.injEq] at h
                  subst h
                  have hv := ihb envDom varEnv hcons (.listOf elem (some n)) hb
                  rcases hv with ⟨xs, hxs, hlen, hmem⟩
                  have hd := hcons nm (.nat bound) hlook
                  rcases hd with ⟨m, hm, hmlt⟩
                  simp only [evalExpr, hxs, hm]
                  change domainHolds elem (xs.getD m CVal.err)
                  have hlen' : m < xs.length := by omega
                  rw [list_getD_eq_getElem xs m .err hlen']
                  exact hmem xs[m] (List.getElem_mem hlen')
                · simp only [if_neg hle] at h; cases h
              | _ => simp only [exprDomain, hb, hlook] at h; cases h
          | _ => simp only [exprDomain, hb] at h; cases h
      | _ => simp only [exprDomain, hb] at h; cases h
  | add a b iha ihb =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        simp only [ha, hb] at h
        by_cases hc : (domainNatOnly da && domainNatOnly db) = true
        · rw [if_pos hc] at h
          simp only [Option.some.injEq] at h
          subst h
          have han := (Bool.and_eq_true _ _ |>.mp hc).1
          have hbn := (Bool.and_eq_true _ _ |>.mp hc).2
          rcases domainNatOnly_sound han (evalExpr varEnv a) (iha envDom varEnv hcons da ha) with ⟨x, hx⟩
          rcases domainNatOnly_sound hbn (evalExpr varEnv b) (ihb envDom varEnv hcons db hb) with ⟨y, hy⟩
          simp only [evalExpr]
          rw [hx, hy]
          exact ⟨x + y, rfl⟩
        · simp only [if_neg hc] at h; cases h
  | sub a b iha ihb =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        simp only [ha, hb] at h
        by_cases hc : (domainNatOnly da && domainNatOnly db) = true
        · rw [if_pos hc] at h
          simp only [Option.some.injEq] at h
          subst h
          have han := (Bool.and_eq_true _ _ |>.mp hc).1
          have hbn := (Bool.and_eq_true _ _ |>.mp hc).2
          rcases domainNatOnly_sound han (evalExpr varEnv a) (iha envDom varEnv hcons da ha) with ⟨x, hx⟩
          rcases domainNatOnly_sound hbn (evalExpr varEnv b) (ihb envDom varEnv hcons db hb) with ⟨y, hy⟩
          simp only [evalExpr]
          rw [hx, hy]
          exact ⟨x - y, rfl⟩
        · simp only [if_neg hc] at h; cases h
  | mul a b iha ihb =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        simp only [ha, hb] at h
        by_cases hc : (domainNatOnly da && domainNatOnly db) = true
        · rw [if_pos hc] at h
          simp only [Option.some.injEq] at h
          subst h
          have han := (Bool.and_eq_true _ _ |>.mp hc).1
          have hbn := (Bool.and_eq_true _ _ |>.mp hc).2
          rcases domainNatOnly_sound han (evalExpr varEnv a) (iha envDom varEnv hcons da ha) with ⟨x, hx⟩
          rcases domainNatOnly_sound hbn (evalExpr varEnv b) (ihb envDom varEnv hcons db hb) with ⟨y, hy⟩
          simp only [evalExpr]
          rw [hx, hy]
          exact ⟨x * y, rfl⟩
        · simp only [if_neg hc] at h; cases h
  | mod a b iha ihb =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases b with
    | natLit q =>
      cases ha : exprDomain envDom a with
      | none => simp only [ha] at h; cases h
      | some da =>
        simp only [ha] at h
        by_cases hcond : (q > 0 && domainNatOnly da) = true
        · rw [if_pos hcond] at h
          simp only [Option.some.injEq] at h
          subst h
          have hq : q > 0 := by
            have hdec := (Bool.and_eq_true _ _ |>.mp hcond).1
            simpa using hdec
          have hda : domainNatOnly da = true := (Bool.and_eq_true _ _ |>.mp hcond).2
          rcases domainNatOnly_sound hda (evalExpr varEnv a) (iha envDom varEnv hcons da ha) with ⟨x, hx⟩
          simp only [evalExpr]
          rw [hx]
          have hq0 : (q == 0) = false := by simp; omega
          simp only [hq0, Bool.false_eq_true, ↓reduceIte]
          exact ⟨x % q, rfl, Nat.mod_lt x hq⟩
        · simp only [if_neg hcond] at h; cases h
    | _ => cases h
  | xor a b iha ihb =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        simp only [ha, hb] at h
        by_cases hc : (domainNatOnly da && domainNatOnly db) = true
        · rw [if_pos hc] at h
          simp only [Option.some.injEq] at h
          subst h
          have han := (Bool.and_eq_true _ _ |>.mp hc).1
          have hbn := (Bool.and_eq_true _ _ |>.mp hc).2
          rcases domainNatOnly_sound han (evalExpr varEnv a) (iha envDom varEnv hcons da ha) with ⟨x, hx⟩
          rcases domainNatOnly_sound hbn (evalExpr varEnv b) (ihb envDom varEnv hcons db hb) with ⟨y, hy⟩
          simp only [evalExpr]
          rw [hx, hy]
          exact ⟨x ^^^ y, rfl⟩
        · simp only [if_neg hc] at h; cases h
  | bitAnd a b iha ihb =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        simp only [ha, hb] at h
        by_cases hc : (domainNatOnly da && domainNatOnly db) = true
        · rw [if_pos hc] at h
          simp only [Option.some.injEq] at h
          subst h
          have han := (Bool.and_eq_true _ _ |>.mp hc).1
          have hbn := (Bool.and_eq_true _ _ |>.mp hc).2
          rcases domainNatOnly_sound han (evalExpr varEnv a) (iha envDom varEnv hcons da ha) with ⟨x, hx⟩
          rcases domainNatOnly_sound hbn (evalExpr varEnv b) (ihb envDom varEnv hcons db hb) with ⟨y, hy⟩
          simp only [evalExpr]
          rw [hx, hy]
          exact ⟨x &&& y, rfl⟩
        · simp only [if_neg hc] at h; cases h
  | bitOr a b iha ihb =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        simp only [ha, hb] at h
        by_cases hc : (domainNatOnly da && domainNatOnly db) = true
        · rw [if_pos hc] at h
          simp only [Option.some.injEq] at h
          subst h
          have han := (Bool.and_eq_true _ _ |>.mp hc).1
          have hbn := (Bool.and_eq_true _ _ |>.mp hc).2
          rcases domainNatOnly_sound han (evalExpr varEnv a) (iha envDom varEnv hcons da ha) with ⟨x, hx⟩
          rcases domainNatOnly_sound hbn (evalExpr varEnv b) (ihb envDom varEnv hcons db hb) with ⟨y, hy⟩
          simp only [evalExpr]
          rw [hx, hy]
          exact ⟨x ||| y, rfl⟩
        · simp only [if_neg hc] at h; cases h
  | shl a b iha ihb =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        simp only [ha, hb] at h
        by_cases hc : (domainNatOnly da && domainNatOnly db) = true
        · rw [if_pos hc] at h
          simp only [Option.some.injEq] at h
          subst h
          have han := (Bool.and_eq_true _ _ |>.mp hc).1
          have hbn := (Bool.and_eq_true _ _ |>.mp hc).2
          rcases domainNatOnly_sound han (evalExpr varEnv a) (iha envDom varEnv hcons da ha) with ⟨x, hx⟩
          rcases domainNatOnly_sound hbn (evalExpr varEnv b) (ihb envDom varEnv hcons db hb) with ⟨y, hy⟩
          simp only [evalExpr]
          rw [hx, hy]
          by_cases hge : y ≥ 128
          · simp only [hge, ↓reduceIte]; exact ⟨0, rfl⟩
          · simp only [hge, ↓reduceIte]; exact ⟨(x <<< y) % 2 ^ 128, rfl⟩
        · simp only [if_neg hc] at h; cases h
  | shr a b iha ihb =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        simp only [ha, hb] at h
        by_cases hc : (domainNatOnly da && domainNatOnly db) = true
        · rw [if_pos hc] at h
          simp only [Option.some.injEq] at h
          subst h
          have han := (Bool.and_eq_true _ _ |>.mp hc).1
          have hbn := (Bool.and_eq_true _ _ |>.mp hc).2
          rcases domainNatOnly_sound han (evalExpr varEnv a) (iha envDom varEnv hcons da ha) with ⟨x, hx⟩
          rcases domainNatOnly_sound hbn (evalExpr varEnv b) (ihb envDom varEnv hcons db hb) with ⟨y, hy⟩
          simp only [evalExpr]
          rw [hx, hy]
          by_cases hge : y ≥ 128
          · simp only [hge, ↓reduceIte]; exact ⟨0, rfl⟩
          · simp only [hge, ↓reduceIte]; exact ⟨(x % 2 ^ 128) >>> y, rfl⟩
        · simp only [if_neg hc] at h; cases h
  | bvOp op w a b iha ihb =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    by_cases hw0 : (w == 0) = true
    · simp only [hw0, ↓reduceIte] at h; cases h
    · simp only [hw0, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : exprDomain envDom a with
      | none => simp only [ha] at h; cases h
      | some da =>
        cases hb : exprDomain envDom b with
        | none => simp only [ha, hb] at h; cases h
        | some db =>
          simp only [ha, hb] at h
          by_cases hc : (domainNatOnly da && domainNatOnly db) = true
          · rw [if_pos hc] at h; simp only [Option.some.injEq] at h; subst h
            have han := (Bool.and_eq_true _ _ |>.mp hc).1
            have hbn := (Bool.and_eq_true _ _ |>.mp hc).2
            rcases domainNatOnly_sound han (evalExpr varEnv a) (iha envDom varEnv hcons da ha) with ⟨x, hx⟩
            rcases domainNatOnly_sound hbn (evalExpr varEnv b) (ihb envDom varEnv hcons db hb) with ⟨y, hy⟩
            simp only [evalExpr, hx, hy, hw0, Bool.false_eq_true, ↓reduceIte]
            have hp : 0 < 2 ^ w := Nat.pow_pos (by decide : 0 < 2)
            cases op with
            | add => exact ⟨(x + y) % 2 ^ w, rfl, Nat.mod_lt _ hp⟩
            | mul => exact ⟨(x * y) % 2 ^ w, rfl, Nat.mod_lt _ hp⟩
            | shl =>
              by_cases hge : y ≥ w
              · simp only [hge, ↓reduceIte]; exact ⟨0, rfl, hp⟩
              · simp only [hge, ↓reduceIte]; exact ⟨((x % 2 ^ w) <<< y) % 2 ^ w, rfl, Nat.mod_lt _ hp⟩
            | shr =>
              by_cases hge : y ≥ w
              · simp only [hge, ↓reduceIte]; exact ⟨0, rfl, hp⟩
              · simp only [hge, ↓reduceIte]
                have hlt : (x % 2 ^ w) >>> y < 2 ^ w := by
                  rw [Nat.shiftRight_eq_div_pow]
                  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ hp)
                exact ⟨(x % 2 ^ w) >>> y, rfl, hlt⟩
          · simp only [if_neg hc] at h; cases h
  | eq a b iha ihb =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        simp only [ha, hb] at h
        simp only [Option.some.injEq] at h
        subst h
        simp only [evalExpr]
        exact ⟨_, rfl⟩
  | lt a b iha ihb =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        simp only [ha, hb] at h
        by_cases hc : (domainNatOnly da && domainNatOnly db) = true
        · rw [if_pos hc] at h
          simp only [Option.some.injEq] at h
          subst h
          have han := (Bool.and_eq_true _ _ |>.mp hc).1
          have hbn := (Bool.and_eq_true _ _ |>.mp hc).2
          rcases domainNatOnly_sound han (evalExpr varEnv a) (iha envDom varEnv hcons da ha) with ⟨x, hx⟩
          rcases domainNatOnly_sound hbn (evalExpr varEnv b) (ihb envDom varEnv hcons db hb) with ⟨y, hy⟩
          simp only [evalExpr]
          rw [hx, hy]
          exact ⟨x < y, rfl⟩
        · simp only [if_neg hc] at h; cases h
  | le a b iha ihb =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        simp only [ha, hb] at h
        by_cases hc : (domainNatOnly da && domainNatOnly db) = true
        · rw [if_pos hc] at h
          simp only [Option.some.injEq] at h
          subst h
          have han := (Bool.and_eq_true _ _ |>.mp hc).1
          have hbn := (Bool.and_eq_true _ _ |>.mp hc).2
          rcases domainNatOnly_sound han (evalExpr varEnv a) (iha envDom varEnv hcons da ha) with ⟨x, hx⟩
          rcases domainNatOnly_sound hbn (evalExpr varEnv b) (ihb envDom varEnv hcons db hb) with ⟨y, hy⟩
          simp only [evalExpr]
          rw [hx, hy]
          exact ⟨x ≤ y, rfl⟩
        · simp only [if_neg hc] at h; cases h
  | bnot e ih =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases he : exprDomain envDom e with
    | none => simp only [he] at h; cases h
    | some de =>
      simp only [he] at h
      cases de with
      | bool =>
        simp only [Option.some.injEq] at h
        subst h
        have hv := ih envDom varEnv hcons .bool he
        rcases hv with ⟨b, hb⟩
        simp only [evalExpr, hb]
        exact ⟨!b, rfl⟩
      | _ => cases h
  | band a b iha ihb =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        cases da with
        | bool =>
          cases db with
          | bool =>
            simp only [exprDomain, ha, hb] at h
            simp only [Option.some.injEq] at h
            subst h
            have hva := iha envDom varEnv hcons .bool ha
            have hvb := ihb envDom varEnv hcons .bool hb
            rcases hva with ⟨ba, hba⟩
            rcases hvb with ⟨bb, hbb⟩
            simp only [evalExpr, hba, hbb]
            exact ⟨ba && bb, rfl⟩
          | _ => simp only [exprDomain, ha, hb] at h; cases h
        | _ => simp only [exprDomain, ha, hb] at h; cases h
  | bor a b iha ihb =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        cases da with
        | bool =>
          cases db with
          | bool =>
            simp only [exprDomain, ha, hb] at h
            simp only [Option.some.injEq] at h
            subst h
            have hva := iha envDom varEnv hcons .bool ha
            have hvb := ihb envDom varEnv hcons .bool hb
            rcases hva with ⟨ba, hba⟩
            rcases hvb with ⟨bb, hbb⟩
            simp only [evalExpr, hba, hbb]
            exact ⟨ba || bb, rfl⟩
          | _ => simp only [exprDomain, ha, hb] at h; cases h
        | _ => simp only [exprDomain, ha, hb] at h; cases h
  | ite c t f ihc iht ihf =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases hc : exprDomain envDom c with
    | none => simp only [hc] at h; cases h
    | some dc =>
      cases ht : exprDomain envDom t with
      | none => simp only [hc, ht] at h; cases h
      | some dt =>
        cases hf : exprDomain envDom f with
        | none => simp only [hc, ht, hf] at h; cases h
        | some df =>
          cases dc with
          | bool =>
            simp only [exprDomain, hc, ht, hf] at h
            by_cases heq : (dt == df) = true
            · rw [if_pos heq] at h
              simp only [Option.some.injEq] at h
              subst h
              have hdtf : dt = df := beq_iff_eq.mp heq
              have hvc := ihc envDom varEnv hcons .bool hc
              rcases hvc with ⟨bc, hbc⟩
              cases bc with
              | true =>
                simp only [evalExpr, hbc]
                exact iht envDom varEnv hcons dt ht
              | false =>
                simp only [evalExpr, hbc]
                rw [hdtf]
                exact ihf envDom varEnv hcons df hf
            · simp only [if_neg heq] at h; cases h
          | _ => simp only [exprDomain, hc, ht, hf] at h; cases h
  | letIn nm value body ihv ihb =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases hv : exprDomain envDom value with
    | none => simp only [hv] at h; cases h
    | some dv =>
      simp only [hv] at h
      have hvaldom := ihv envDom varEnv hcons dv hv
      have hcons2 : EnvConsistent ((nm, dv) :: envDom)
          (envSet varEnv nm (evalExpr varEnv value)) := by
        intro name dname hlook
        by_cases hnm : nm = name
        · subst hnm
          simp only [lookupEnvDom, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlook
          subst hlook
          rw [envSet_eq]
          exact hvaldom
        · have hlook2 : lookupEnvDom envDom name = some dname := by
            simp only [lookupEnvDom] at hlook
            have hbeq : (nm == name) = false := by
              simp; exact hnm
            rw [hbeq] at hlook
            simpa using hlook
          have hd := hcons name dname hlook2
          have hne : name ≠ nm := fun he => hnm he.symm
          rwa [envSet_ne varEnv nm name _ hne]
      have hbody := ihb ((nm, dv) :: envDom)
        (envSet varEnv nm (evalExpr varEnv value)) hcons2 d h
      simpa only [evalExpr] using hbody
  | modAdd a b q iha ihb =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    by_cases hq : (q == 0) = true
    · simp only [if_pos hq] at h; cases h
    · rw [if_neg hq] at h
      cases ha : exprDomain envDom a with
      | none => simp only [ha] at h; cases h
      | some da =>
        cases hb : exprDomain envDom b with
        | none => simp only [ha, hb] at h; cases h
        | some db =>
          simp only [ha, hb] at h
          by_cases hc : (domainNatOnly da && domainNatOnly db) = true
          · rw [if_pos hc] at h
            simp only [Option.some.injEq] at h
            subst h
            have hqpos : 0 < q := by simp at hq; omega
            have han := (Bool.and_eq_true _ _ |>.mp hc).1
            have hbn := (Bool.and_eq_true _ _ |>.mp hc).2
            rcases domainNatOnly_sound han (evalExpr varEnv a) (iha envDom varEnv hcons da ha) with ⟨x, hx⟩
            rcases domainNatOnly_sound hbn (evalExpr varEnv b) (ihb envDom varEnv hcons db hb) with ⟨y, hy⟩
            simp only [evalExpr]
            rw [hx, hy]
            have hq0b : (q == 0) = false := by simp; omega
            simp only [hq0b, Bool.false_eq_true, ↓reduceIte]
            exact ⟨(x + y) % q, rfl, Nat.mod_lt (x + y) hqpos⟩
          · simp only [if_neg hc] at h; cases h
  | modSub a b q iha ihb =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    by_cases hq : (q == 0) = true
    · simp only [if_pos hq] at h; cases h
    · rw [if_neg hq] at h
      cases ha : exprDomain envDom a with
      | none => simp only [ha] at h; cases h
      | some da =>
        cases hb : exprDomain envDom b with
        | none => simp only [ha, hb] at h; cases h
        | some db =>
          simp only [ha, hb] at h
          by_cases hc : (domainNatOnly da && domainNatOnly db) = true
          · rw [if_pos hc] at h
            simp only [Option.some.injEq] at h
            subst h
            have hqpos : 0 < q := by simp at hq; omega
            have han := (Bool.and_eq_true _ _ |>.mp hc).1
            have hbn := (Bool.and_eq_true _ _ |>.mp hc).2
            rcases domainNatOnly_sound han (evalExpr varEnv a) (iha envDom varEnv hcons da ha) with ⟨x, hx⟩
            rcases domainNatOnly_sound hbn (evalExpr varEnv b) (ihb envDom varEnv hcons db hb) with ⟨y, hy⟩
            simp only [evalExpr]
            rw [hx, hy]
            have hq0b : (q == 0) = false := by simp; omega
            simp only [hq0b, Bool.false_eq_true, ↓reduceIte]
            exact ⟨(x + q - (y % q)) % q, rfl, Nat.mod_lt _ hqpos⟩
          · simp only [if_neg hc] at h; cases h
  | mapList v list body ihl ihb =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases h
  | mapRange v bound body ihb ihbody =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases h
  | zipMap va vb la lb body ihla ihlb ihbody =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases h
  | rotList left list amount ihl iha =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases h
  | natList xs =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases h
  | reverseList e ih =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases h
  | err =>
    intro envDom varEnv hcons d h
    simp only [exprDomain] at h
    cases h

def EnvAgree (envDom : List (String × CDomain)) (env1 env2 : String → CVal) : Prop :=
  ∀ name d, lookupEnvDom envDom name = some d → env1 name = env2 name

set_option maxHeartbeats 1000000 in
theorem exprDomain_agree :
    ∀ (e : CExpr) (envDom : List (String × CDomain)) (env1 env2 : String → CVal),
      EnvAgree envDom env1 env2 → ∀ d,
      exprDomain envDom e = some d → evalExpr env1 e = evalExpr env2 e := by
  intro e
  induction e with
  | var n =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    exact hagree n d h
  | natLit n =>
    intro envDom env1 env2 hagree d h
    rfl
  | boolLit b =>
    intro envDom env1 env2 hagree d h
    rfl
  | pair a b iha ihb =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        simp only [exprDomain, ha, hb, Option.some.injEq] at h
        subst h
        simp only [evalExpr]
        rw [iha envDom env1 env2 hagree da ha, ihb envDom env1 env2 hagree db hb]
  | fst e ih =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases he : exprDomain envDom e with
    | none => simp only [he] at h; cases h
    | some de =>
      cases de with
      | pair a b =>
        simp only [exprDomain, he, Option.some.injEq] at h
        subst h
        simp only [evalExpr]
        rw [ih envDom env1 env2 hagree (.pair a b) he]
      | _ => simp only [exprDomain, he] at h; cases h
  | snd e ih =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases he : exprDomain envDom e with
    | none => simp only [he] at h; cases h
    | some de =>
      cases de with
      | pair a b =>
        simp only [exprDomain, he, Option.some.injEq] at h
        subst h
        simp only [evalExpr]
        rw [ih envDom env1 env2 hagree (.pair a b) he]
      | _ => simp only [exprDomain, he] at h; cases h
  | listNil =>
    intro envDom env1 env2 hagree d h
    rfl
  | listCons hd tl ihh iht =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases hh : exprDomain envDom hd with
    | none => simp only [hh] at h; cases h
    | some dh =>
      cases ht : exprDomain envDom tl with
      | none => simp only [hh, ht] at h; cases h
      | some dt =>
        cases dt with
        | listOf elem len =>
          cases len with
          | none => simp only [exprDomain, hh, ht] at h; cases h
          | some n =>
            simp only [exprDomain, hh, ht] at h
            by_cases hc : (domainNatOnly dh && domainNatOnly elem) = true
            · rw [if_pos hc] at h
              simp only [Option.some.injEq] at h
              subst h
              simp only [evalExpr]
              rw [ihh envDom env1 env2 hagree dh hh, iht envDom env1 env2 hagree (.listOf elem (some n)) ht]
            · rw [if_neg hc] at h; cases h
        | _ => simp only [exprDomain, hh, ht] at h; cases h
  | len e ih =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases he : exprDomain envDom e with
    | none => simp only [he] at h; cases h
    | some de =>
      cases de with
      | listOf elem len =>
        simp only [exprDomain, he, Option.some.injEq] at h
        subst h
        simp only [evalExpr]
        rw [ih envDom env1 env2 hagree (.listOf elem len) he]
      | _ => simp only [exprDomain, he] at h; cases h
  | index base idx ihb ihi =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases hb : exprDomain envDom base with
    | none => simp only [hb] at h; cases h
    | some db =>
      cases db with
      | listOf elem len =>
        cases len with
        | none => simp only [exprDomain, hb] at h; cases h
        | some n =>
          cases idx with
          | natLit i =>
            simp only [exprDomain, hb] at h
            by_cases hi : i < n
            · rw [if_pos hi] at h
              simp only [Option.some.injEq] at h
              subst h
              simp only [evalExpr]
              rw [ihb envDom env1 env2 hagree (.listOf elem (some n)) hb]
            · rw [if_neg hi] at h; cases h
          | var nm =>
            cases hlook : lookupEnvDom envDom nm with
            | none => simp only [exprDomain, hb, hlook] at h; cases h
            | some idom =>
              cases idom with
              | nat bound =>
                simp only [exprDomain, hb, hlook] at h
                by_cases hle : bound ≤ n
                · rw [if_pos hle] at h
                  simp only [Option.some.injEq] at h
                  subst h
                  simp only [evalExpr]
                  rw [ihb envDom env1 env2 hagree (.listOf elem (some n)) hb]
                  have hnm := hagree nm (.nat bound) hlook
                  simp only [hnm]
                · rw [if_neg hle] at h; cases h
              | _ => simp only [exprDomain, hb, hlook] at h; cases h
          | _ => simp only [exprDomain, hb] at h; cases h
      | _ => simp only [exprDomain, hb] at h; cases h
  | add a b iha ihb =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        simp only [exprDomain, ha, hb] at h
        by_cases hc : (domainNatOnly da && domainNatOnly db) = true
        · rw [if_pos hc] at h
          simp only [Option.some.injEq] at h
          subst h
          simp only [evalExpr]
          rw [iha envDom env1 env2 hagree da ha, ihb envDom env1 env2 hagree db hb]
        · rw [if_neg hc] at h; cases h
  | sub a b iha ihb =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        simp only [exprDomain, ha, hb] at h
        by_cases hc : (domainNatOnly da && domainNatOnly db) = true
        · rw [if_pos hc] at h
          simp only [Option.some.injEq] at h
          subst h
          simp only [evalExpr]
          rw [iha envDom env1 env2 hagree da ha, ihb envDom env1 env2 hagree db hb]
        · rw [if_neg hc] at h; cases h
  | mul a b iha ihb =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        simp only [exprDomain, ha, hb] at h
        by_cases hc : (domainNatOnly da && domainNatOnly db) = true
        · rw [if_pos hc] at h
          simp only [Option.some.injEq] at h
          subst h
          simp only [evalExpr]
          rw [iha envDom env1 env2 hagree da ha, ihb envDom env1 env2 hagree db hb]
        · rw [if_neg hc] at h; cases h
  | mod a b iha ihb =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases b with
    | natLit q =>
      cases ha : exprDomain envDom a with
      | none => simp only [ha] at h; cases h
      | some da =>
        simp only [exprDomain, ha] at h
        by_cases hc : (q > 0 && domainNatOnly da) = true
        · rw [if_pos hc] at h
          simp only [Option.some.injEq] at h
          subst h
          simp only [evalExpr]
          rw [iha envDom env1 env2 hagree da ha]
        · rw [if_neg hc] at h; cases h
    | _ => simp only [exprDomain] at h; cases h
  | xor a b iha ihb =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        simp only [exprDomain, ha, hb] at h
        by_cases hc : (domainNatOnly da && domainNatOnly db) = true
        · rw [if_pos hc] at h
          simp only [Option.some.injEq] at h
          subst h
          simp only [evalExpr]
          rw [iha envDom env1 env2 hagree da ha, ihb envDom env1 env2 hagree db hb]
        · rw [if_neg hc] at h; cases h
  | bitAnd a b iha ihb =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        simp only [exprDomain, ha, hb] at h
        by_cases hc : (domainNatOnly da && domainNatOnly db) = true
        · rw [if_pos hc] at h
          simp only [Option.some.injEq] at h
          subst h
          simp only [evalExpr]
          rw [iha envDom env1 env2 hagree da ha, ihb envDom env1 env2 hagree db hb]
        · rw [if_neg hc] at h; cases h
  | bitOr a b iha ihb =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        simp only [exprDomain, ha, hb] at h
        by_cases hc : (domainNatOnly da && domainNatOnly db) = true
        · rw [if_pos hc] at h
          simp only [Option.some.injEq] at h
          subst h
          simp only [evalExpr]
          rw [iha envDom env1 env2 hagree da ha, ihb envDom env1 env2 hagree db hb]
        · rw [if_neg hc] at h; cases h
  | shl a b iha ihb =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        simp only [exprDomain, ha, hb] at h
        by_cases hc : (domainNatOnly da && domainNatOnly db) = true
        · rw [if_pos hc] at h
          simp only [Option.some.injEq] at h
          subst h
          simp only [evalExpr]
          rw [iha envDom env1 env2 hagree da ha, ihb envDom env1 env2 hagree db hb]
        · rw [if_neg hc] at h; cases h
  | shr a b iha ihb =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        simp only [exprDomain, ha, hb] at h
        by_cases hc : (domainNatOnly da && domainNatOnly db) = true
        · rw [if_pos hc] at h
          simp only [Option.some.injEq] at h
          subst h
          simp only [evalExpr]
          rw [iha envDom env1 env2 hagree da ha, ihb envDom env1 env2 hagree db hb]
        · rw [if_neg hc] at h; cases h
  | bvOp op w a b iha ihb =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    by_cases hw0 : (w == 0) = true
    · simp only [hw0, ↓reduceIte] at h; cases h
    · simp only [hw0, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : exprDomain envDom a with
      | none => simp only [ha] at h; cases h
      | some da =>
        cases hb : exprDomain envDom b with
        | none => simp only [ha, hb] at h; cases h
        | some db =>
          simp only [ha, hb] at h
          by_cases hc : (domainNatOnly da && domainNatOnly db) = true
          · rw [if_pos hc] at h; simp only [Option.some.injEq] at h; subst h
            simp only [evalExpr]
            rw [iha envDom env1 env2 hagree da ha, ihb envDom env1 env2 hagree db hb]
          · rw [if_neg hc] at h; cases h
  | eq a b iha ihb =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        simp only [exprDomain, ha, hb, Option.some.injEq] at h
        subst h
        simp only [evalExpr]
        rw [iha envDom env1 env2 hagree da ha, ihb envDom env1 env2 hagree db hb]
  | lt a b iha ihb =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        simp only [exprDomain, ha, hb] at h
        by_cases hc : (domainNatOnly da && domainNatOnly db) = true
        · rw [if_pos hc] at h
          simp only [Option.some.injEq] at h
          subst h
          simp only [evalExpr]
          rw [iha envDom env1 env2 hagree da ha, ihb envDom env1 env2 hagree db hb]
        · rw [if_neg hc] at h; cases h
  | le a b iha ihb =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        simp only [exprDomain, ha, hb] at h
        by_cases hc : (domainNatOnly da && domainNatOnly db) = true
        · rw [if_pos hc] at h
          simp only [Option.some.injEq] at h
          subst h
          simp only [evalExpr]
          rw [iha envDom env1 env2 hagree da ha, ihb envDom env1 env2 hagree db hb]
        · rw [if_neg hc] at h; cases h
  | bnot e ih =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases he : exprDomain envDom e with
    | none => simp only [he] at h; cases h
    | some de =>
      cases de with
      | bool =>
        simp only [exprDomain, he, Option.some.injEq] at h
        subst h
        simp only [evalExpr]
        rw [ih envDom env1 env2 hagree .bool he]
      | _ => simp only [exprDomain, he] at h; cases h
  | band a b iha ihb =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        cases da with
        | bool =>
          cases db with
          | bool =>
            simp only [exprDomain, ha, hb, Option.some.injEq] at h
            subst h
            simp only [evalExpr]
            rw [iha envDom env1 env2 hagree .bool ha, ihb envDom env1 env2 hagree .bool hb]
          | _ => simp only [exprDomain, ha, hb] at h; cases h
        | _ => simp only [exprDomain, ha, hb] at h; cases h
  | bor a b iha ihb =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases ha : exprDomain envDom a with
    | none => simp only [ha] at h; cases h
    | some da =>
      cases hb : exprDomain envDom b with
      | none => simp only [ha, hb] at h; cases h
      | some db =>
        cases da with
        | bool =>
          cases db with
          | bool =>
            simp only [exprDomain, ha, hb, Option.some.injEq] at h
            subst h
            simp only [evalExpr]
            rw [iha envDom env1 env2 hagree .bool ha, ihb envDom env1 env2 hagree .bool hb]
          | _ => simp only [exprDomain, ha, hb] at h; cases h
        | _ => simp only [exprDomain, ha, hb] at h; cases h
  | ite c t f ihc iht ihf =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases hc : exprDomain envDom c with
    | none => simp only [hc] at h; cases h
    | some dc =>
      cases ht : exprDomain envDom t with
      | none => simp only [hc, ht] at h; cases h
      | some dt =>
        cases hf : exprDomain envDom f with
        | none => simp only [hc, ht, hf] at h; cases h
        | some df =>
          cases dc with
          | bool =>
            simp only [exprDomain, hc, ht, hf] at h
            by_cases heq : (dt == df) = true
            · rw [if_pos heq] at h
              simp only [Option.some.injEq] at h
              subst h
              have heqc : evalExpr env1 c = evalExpr env2 c :=
                ihc envDom env1 env2 hagree .bool hc
              have heqt := iht envDom env1 env2 hagree dt ht
              have heqf := ihf envDom env1 env2 hagree df hf
              simp only [evalExpr]
              rw [heqc, heqt, heqf]
            · rw [if_neg heq] at h; cases h
          | _ => simp only [exprDomain, hc, ht, hf] at h; cases h
  | letIn nm value body ihv ihb =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases hv : exprDomain envDom value with
    | none => simp only [hv] at h; cases h
    | some dv =>
      simp only [exprDomain, hv] at h
      have hval := ihv envDom env1 env2 hagree dv hv
      have hagree2 : EnvAgree ((nm, dv) :: envDom)
          (envSet env1 nm (evalExpr env1 value))
          (envSet env2 nm (evalExpr env2 value)) := by
        intro name dname hlook
        by_cases hnm : nm = name
        · subst hnm
          simp only [lookupEnvDom, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlook
          subst hlook
          rw [envSet_eq, envSet_eq, hval]
        · have hlook2 : lookupEnvDom envDom name = some dname := by
            simp only [lookupEnvDom] at hlook
            have hbeq : (nm == name) = false := by
              simp; exact hnm
            rw [hbeq] at hlook
            simpa using hlook
          have hne : name ≠ nm := fun he => hnm he.symm
          rw [envSet_ne env1 nm name _ hne, envSet_ne env2 nm name _ hne]
          exact hagree name dname hlook2
      have hbody := ihb ((nm, dv) :: envDom)
        (envSet env1 nm (evalExpr env1 value))
        (envSet env2 nm (evalExpr env2 value)) hagree2 d h
      simpa only [evalExpr] using hbody
  | modAdd a b q iha ihb =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    by_cases hq : (q == 0) = true
    · rw [if_pos hq] at h; cases h
    · rw [if_neg hq] at h
      cases ha : exprDomain envDom a with
      | none => simp only [ha] at h; cases h
      | some da =>
        cases hb : exprDomain envDom b with
        | none => simp only [ha, hb] at h; cases h
        | some db =>
          simp only [exprDomain, ha, hb] at h
          by_cases hc : (domainNatOnly da && domainNatOnly db) = true
          · rw [if_pos hc] at h
            simp only [Option.some.injEq] at h
            subst h
            simp only [evalExpr]
            rw [iha envDom env1 env2 hagree da ha, ihb envDom env1 env2 hagree db hb]
          · rw [if_neg hc] at h; cases h
  | modSub a b q iha ihb =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    by_cases hq : (q == 0) = true
    · rw [if_pos hq] at h; cases h
    · rw [if_neg hq] at h
      cases ha : exprDomain envDom a with
      | none => simp only [ha] at h; cases h
      | some da =>
        cases hb : exprDomain envDom b with
        | none => simp only [ha, hb] at h; cases h
        | some db =>
          simp only [exprDomain, ha, hb] at h
          by_cases hc : (domainNatOnly da && domainNatOnly db) = true
          · rw [if_pos hc] at h
            simp only [Option.some.injEq] at h
            subst h
            simp only [evalExpr]
            rw [iha envDom env1 env2 hagree da ha, ihb envDom env1 env2 hagree db hb]
          · rw [if_neg hc] at h; cases h
  | rotList left list amount ihl iha =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases h
  | natList xs =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases h
  | reverseList e ih =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases h
  | mapList v list body ihl ihb =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases h
  | mapRange v bound body ihb ihbody =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases h
  | zipMap va vb la lb body ihla ihlb ihbody =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases h
  | err =>
    intro envDom env1 env2 hagree d h
    simp only [exprDomain] at h
    cases h

/-! ## 8c. Derived Inverse Rule Soundness -/



def cvFst : CVal → CVal
  | .pair a _ => a
  | _ => .err

def cvSnd : CVal → CVal
  | .pair _ b => b
  | _ => .err

def cvModAdd (q : Nat) : CVal → CVal → CVal
  | .nat x, .nat y => if q == 0 then .err else .nat ((x + y) % q)
  | _, _ => .err

def cvModSub (q : Nat) : CVal → CVal → CVal
  | .nat x, .nat y => if q == 0 then .err else .nat ((x + q - (y % q)) % q)
  | _, _ => .err

def permIndexVal (perm : List Nat) (i : Nat) : CVal :=
  match perm[i]? with
  | .some p => .nat p
  | .none => .err

def indexVal (xs : List CVal) (idx : CVal) : CVal :=
  match idx with
  | .nat n => xs.getD n .err
  | _ => .err

def permuteVal (xs : List CVal) (perm : List Nat) : List CVal :=
  (List.range xs.length).map (fun i => indexVal xs (permIndexVal perm i))

def sboxEntry (table : List Nat) (n : Nat) : CVal :=
  match table[n]? with
  | .some v => .nat v
  | .none => .err

def evalFeistelF (env : String → CVal) (f : CExpr) (_v r : CVal) : CVal :=
  evalExpr (envSet env "__x" r) f

def ruleFwdVal (env : String → CVal) : DerivedRule → CVal → CVal
  | .xorScalar other, v => xorPair v (evalExpr env other)
  | .xorList other, v =>
    match v, evalExpr env other with
    | .list xs, .list ys => .list (List.zipWith xorPair xs ys)
    | _, _ => .err
  | .addMod q other _, v => cvModAdd q (evalExpr env other) v
  | .subMod q other lhs, v =>
    if lhs then cvModSub q v (evalExpr env other) else cvModSub q (evalExpr env other) v
  | .mapList inner, v =>
    match v with
    | .list xs => .list (xs.map (fun x => ruleFwdVal (envSet env "x" x) inner x))
    | _ => .err
  | .rotList left amount, v =>
    match v, evalExpr env amount with
    | .list xs, .nat k => .list (if left then List.rotateLeft xs k else List.rotateRight xs k)
    | _, _ => .err
  | .reverseList, v =>
    match v with
    | .list xs => .list xs.reverse
    | _ => .err
  | .permute perm _ , v =>
    match v with
    | .list xs => .list (permuteVal xs perm)
    | _ => .err
  | .sbox table _ , v =>
    match v with
    | .nat n => sboxEntry table n
    | _ => .err
  | .feistel f, v => .pair (cvSnd v) (xorPair (cvFst v) (evalFeistelF env f v (cvSnd v)))
  | .swapPair, v => .pair (cvSnd v) (cvFst v)
  | .loop _ _ _, _ => .err
  | .unsupported, _ => .err

def ruleInvVal (env : String → CVal) : DerivedRule → CVal → CVal
  | .xorScalar other, v => xorPair v (evalExpr env other)
  | .xorList other, v =>
    match v, evalExpr env other with
    | .list xs, .list ys => .list (List.zipWith xorPair xs ys)
    | _, _ => .err
  | .addMod q other _, v => cvModSub q v (evalExpr env other)
  | .subMod q other lhs, v =>
    if lhs then cvModAdd q v (evalExpr env other) else cvModSub q (evalExpr env other) v
  | .mapList inner, v =>
    match v with
    | .list xs => .list (xs.map (fun x => ruleInvVal (envSet env "x" x) inner x))
    | _ => .err
  | .rotList left amount, v =>
    match v, evalExpr env amount with
    | .list xs, .nat k => .list (if left then List.rotateRight xs k else List.rotateLeft xs k)
    | _, _ => .err
  | .reverseList, v =>
    match v with
    | .list xs => .list xs.reverse
    | _ => .err
  | .permute _ inv, v =>
    match v with
    | .list xs => .list (permuteVal xs inv)
    | _ => .err
  | .sbox _ invTable, v =>
    match v with
    | .nat n => sboxEntry invTable n
    | _ => .err
  | .feistel f, v => .pair (xorPair (cvSnd v) (evalFeistelF env f v (cvFst v))) (cvFst v)
  | .swapPair, v => .pair (cvSnd v) (cvFst v)
  | .loop _ _ _, _ => .err
  | .unsupported, _ => .err

theorem eval_listNatsExpr (env : String → CVal) (ns : List Nat) :
    evalExpr env (listNatsExpr ns) = .list (ns.map CVal.nat) := rfl

theorem getD_map_nat (ns : List Nat) (i : Nat) :
    (ns.map CVal.nat).getD i CVal.err =
      match ns[i]? with
      | some v => CVal.nat v
      | none => CVal.err := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : ns[i]? <;> rfl


theorem eval_permute_body (env : String → CVal) (perm : List Nat) (xs : List CVal) (i : Nat) :
    evalExpr (envSet (envSet env "__s" (.list xs)) "__i" (.nat i))
      (.index (.var "__s") (.index (listNatsExpr perm) (.var "__i"))) =
    indexVal xs (permIndexVal perm i) := by
  simp only [evalExpr]
  rw [envSet_ne (envSet env "__s" (.list xs)) "__i" "__s" (.nat i) (by decide)]
  rw [envSet_eq]
  rw [envSet_eq]
  simp only [eval_listNatsExpr, getD_map_nat, indexVal, permIndexVal]
  cases perm[i]? <;> rfl

theorem eval_permute_expr (env : String → CVal) (perm inv : List Nat) (x : CExpr) :
    evalExpr env (appRuleFwd (.permute perm inv) x) =
      match evalExpr env x with
      | .list xs => .list (permuteVal xs perm)
      | _ => .err := by
  simp only [appRuleFwd, evalExpr]
  cases hx : evalExpr env x with
  | list xs =>
    simp only [envSet_eq] at *
    apply congrArg CVal.list
    apply List.map_congr_left
    intro i hi
    exact eval_permute_body env perm xs i
  | nat _ => simp only [envSet_eq, eval_listNatsExpr]
  | bool _ => simp only [envSet_eq, eval_listNatsExpr]
  | pair _ _ => simp only [envSet_eq, eval_listNatsExpr]
  | err => simp only [envSet_eq, eval_listNatsExpr]

theorem evalExpr_appRuleFwd : (rule : DerivedRule) → (env : String → CVal) → (x : CExpr) →
    evalExpr env (appRuleFwd rule x) = ruleFwdVal env rule (evalExpr env x)
  | .xorScalar other => fun env x => by
    simp only [appRuleFwd, ruleFwdVal, evalExpr]
    rfl
  | .xorList other => fun env x => by
    simp only [appRuleFwd, ruleFwdVal, evalExpr]
    cases hx : evalExpr env x with
    | list xs =>
      cases ho : evalExpr env other with
      | list ys =>
        apply congrArg CVal.list
        apply zipWith_fun_congr
        intro a b
        cases a <;> cases b <;> simp [evalExpr, envSet, xorPair]
      | nat _ => rfl
      | bool _ => rfl
      | pair _ _ => rfl
      | err => rfl
    | nat _ => rfl
    | bool _ => rfl
    | pair _ _ => rfl
    | err => rfl
  | .addMod q other lhs => fun env x => by
    simp only [appRuleFwd, ruleFwdVal, evalExpr]
    rfl
  | .subMod q other lhs => fun env x => by
    simp only [appRuleFwd, ruleFwdVal, evalExpr]
    cases lhs <;> rfl
  | .mapList inner => fun env x => by
    simp only [appRuleFwd, ruleFwdVal, evalExpr]
    cases hx : evalExpr env x with
    | list xs =>
      apply congrArg CVal.list
      apply List.map_congr_left
      intro y _
      have h := evalExpr_appRuleFwd inner (envSet env "x" y) (.var "x")
      simp only [evalExpr, envSet_eq] at h
      exact h
    | nat _ => rfl
    | bool _ => rfl
    | pair _ _ => rfl
    | err => rfl
  | .rotList left amount => fun env x => by
    simp only [appRuleFwd, ruleFwdVal, evalExpr]
  | .reverseList => fun env x => by
    simp only [appRuleFwd, ruleFwdVal, evalExpr]
  | .permute perm inv => fun env x => by
    simpa only [ruleFwdVal] using eval_permute_expr env perm inv x
  | .sbox table invTable => fun env x => by
    simp only [appRuleFwd, ruleFwdVal, evalExpr]
    cases hx : evalExpr env x with
    | nat n =>
      simp only [evalExpr, eval_listNatsExpr, getD_map_nat]
      rfl
    | bool _ => simp only [evalExpr, eval_listNatsExpr]
    | pair _ _ => simp only [evalExpr, eval_listNatsExpr]
    | list _ => simp only [evalExpr, eval_listNatsExpr]
    | err => simp only [evalExpr, eval_listNatsExpr]
  | .feistel f => fun env x => by
    simp only [appRuleFwd, ruleFwdVal, evalExpr, cvFst, cvSnd]
    cases evalExpr env x <;> rfl
  | .swapPair => fun env x => by
    simp only [appRuleFwd, ruleFwdVal, evalExpr, cvFst, cvSnd]
  | .loop values var body => fun env x => rfl
  | .unsupported => fun env x => rfl

theorem evalExpr_appRuleInv : (rule : DerivedRule) → (env : String → CVal) → (x : CExpr) →
    evalExpr env (appRuleInv rule x) = ruleInvVal env rule (evalExpr env x)
  | .xorScalar other => fun env x => by
    simpa only [appRuleInv, ruleInvVal, ruleFwdVal] using
      (evalExpr_appRuleFwd (.xorScalar other) env x)
  | .xorList other => fun env x => by
    simpa only [appRuleInv, ruleInvVal, ruleFwdVal] using
      (evalExpr_appRuleFwd (.xorList other) env x)
  | .addMod q other lhs => fun env x => by
    simp only [appRuleInv, ruleInvVal, evalExpr]
    rfl
  | .subMod q other lhs => fun env x => by
    simp only [appRuleInv, ruleInvVal, evalExpr]
    cases lhs <;> rfl
  | .mapList inner => fun env x => by
    simp only [appRuleInv, ruleInvVal, evalExpr]
    cases hx : evalExpr env x with
    | list xs =>
      apply congrArg CVal.list
      apply List.map_congr_left
      intro y _
      have h := evalExpr_appRuleInv inner (envSet env "x" y) (.var "x")
      simp only [evalExpr, envSet_eq] at h
      exact h
    | nat _ => rfl
    | bool _ => rfl
    | pair _ _ => rfl
    | err => rfl
  | .rotList left amount => fun env x => by
    cases left with
    | true =>
      simpa only [appRuleInv, ruleInvVal, ruleFwdVal] using
        (evalExpr_appRuleFwd (.rotList false amount) env x)
    | false =>
      simpa only [appRuleInv, ruleInvVal, ruleFwdVal] using
        (evalExpr_appRuleFwd (.rotList true amount) env x)
  | .reverseList => fun env x => by
    simpa only [appRuleInv, ruleInvVal, ruleFwdVal] using
      (evalExpr_appRuleFwd (.reverseList) env x)
  | .permute perm inv => fun env x => by
    simpa only [appRuleInv, ruleInvVal, ruleFwdVal] using
      (evalExpr_appRuleFwd (.permute inv perm) env x)
  | .sbox table invTable => fun env x => by
    simpa only [appRuleInv, ruleInvVal, ruleFwdVal] using
      (evalExpr_appRuleFwd (.sbox invTable table) env x)
  | .feistel f => fun env x => by
    simp only [appRuleInv, ruleInvVal, evalExpr, cvFst, cvSnd]
    cases evalExpr env x <;> rfl
  | .swapPair => fun env x => by
    simpa only [appRuleInv, ruleInvVal, ruleFwdVal] using
      (evalExpr_appRuleFwd (.swapPair) env x)
  | .loop values var body => fun env x => rfl
  | .unsupported => fun env x => rfl

/-! ## Cancellation helpers -/

theorem rotateLeft_length {α : Type} (xs : List α) (k : Nat) :
    (List.rotateLeft xs k).length = xs.length := by
  unfold List.rotateLeft
  by_cases h : xs.length ≤ 1
  · simp [h]
  · simp only [h, ↓reduceIte]
    rw [List.length_append, List.length_drop, List.length_take]
    have hlt : k % xs.length ≤ xs.length := Nat.le_of_lt (Nat.mod_lt k (by omega))
    omega

theorem rotateRight_length {α : Type} (xs : List α) (k : Nat) :
    (List.rotateRight xs k).length = xs.length := by
  unfold List.rotateRight
  by_cases h : xs.length ≤ 1
  · simp [h]
  · simp only [h, ↓reduceIte]
    rw [List.length_append, List.length_drop, List.length_take]
    have hlt : xs.length - k % xs.length ≤ xs.length := Nat.sub_le _ _
    omega

theorem mem_rotateLeft {α : Type} {x : α} (xs : List α) (k : Nat)
    (h : x ∈ List.rotateLeft xs k) : x ∈ xs := by
  unfold List.rotateLeft at h
  by_cases hlen : xs.length ≤ 1
  · simpa [hlen] using h
  · simp only [hlen, ↓reduceIte] at h
    rcases List.mem_append.mp h with h | h
    · exact List.mem_of_mem_drop h
    · exact List.mem_of_mem_take h

theorem mem_rotateRight {α : Type} {x : α} (xs : List α) (k : Nat)
    (h : x ∈ List.rotateRight xs k) : x ∈ xs := by
  unfold List.rotateRight at h
  by_cases hlen : xs.length ≤ 1
  · simpa [hlen] using h
  · simp only [hlen, ↓reduceIte] at h
    rcases List.mem_append.mp h with h | h
    · exact List.mem_of_mem_drop h
    · exact List.mem_of_mem_take h

theorem rotateLeft_eq_of_gt_one {α : Type} (xs : List α) (k : Nat) (h : 1 < xs.length) :
    List.rotateLeft xs k = List.drop (k % xs.length) xs ++ List.take (k % xs.length) xs := by
  unfold List.rotateLeft
  have : ¬ xs.length ≤ 1 := by omega
  simp [this]

theorem rotateRight_eq_of_gt_one {α : Type} (xs : List α) (k : Nat) (h : 1 < xs.length) :
    List.rotateRight xs k =
      List.drop (xs.length - k % xs.length) xs ++ List.take (xs.length - k % xs.length) xs := by
  unfold List.rotateRight
  have : ¬ xs.length ≤ 1 := by omega
  simp [this]

theorem rotateLeft_rotateRight_cancel {α : Type} (xs : List α) (k : Nat) :
    List.rotateLeft (List.rotateRight xs k) k = xs := by
  by_cases hlen : xs.length ≤ 1
  · unfold List.rotateLeft List.rotateRight
    simp [hlen]
  · have hgt : 1 < xs.length := by omega
    rw [rotateRight_eq_of_gt_one xs k hgt]
    let n := xs.length
    let r := k % n
    have hn : 0 < n := by omega
    have hr : r < n := Nat.mod_lt k hn
    let A := List.drop (n - r) xs
    let B := List.take (n - r) xs
    have hA_len : A.length = r := by
      dsimp [A]
      rw [List.length_drop]
      omega
    have hlen_y : (A ++ B).length = n := by
      dsimp [A, B]
      rw [List.length_append, List.length_drop, List.length_take]
      omega
    have hgt_y : 1 < (A ++ B).length := by omega
    rw [rotateLeft_eq_of_gt_one (A ++ B) k hgt_y, hlen_y]
    change List.drop (k % n) (A ++ B) ++ List.take (k % n) (A ++ B) = xs
    have hk : k % n = r := rfl
    rw [hk]
    have hdrop : List.drop r (A ++ B) = B := by
      have hrew : r = A.length := hA_len.symm
      rw [hrew]
      exact List.drop_left A B
    have htake : List.take r (A ++ B) = A := by
      have hrew : r = A.length := hA_len.symm
      rw [hrew]
      exact List.take_left A B
    rw [hdrop, htake]
    dsimp [A, B]
    exact List.take_append_drop (n - r) xs

theorem rotateRight_rotateLeft_cancel {α : Type} (xs : List α) (k : Nat) :
    List.rotateRight (List.rotateLeft xs k) k = xs := by
  by_cases hlen : xs.length ≤ 1
  · unfold List.rotateLeft List.rotateRight
    simp [hlen]
  · have hgt : 1 < xs.length := by omega
    rw [rotateLeft_eq_of_gt_one xs k hgt]
    let n := xs.length
    let r := k % n
    have hn : 0 < n := by omega
    have hr : r < n := Nat.mod_lt k hn
    let A := List.drop r xs
    let B := List.take r xs
    have hA_len : A.length = n - r := by
      dsimp [A]
      rw [List.length_drop]
    have hlen_y : (A ++ B).length = n := by
      dsimp [A, B]
      rw [List.length_append, List.length_drop, List.length_take]
      omega
    have hgt_y : 1 < (A ++ B).length := by omega
    rw [rotateRight_eq_of_gt_one (A ++ B) k hgt_y, hlen_y]
    change List.drop (n - k % n) (A ++ B) ++ List.take (n - k % n) (A ++ B) = xs
    have hk : n - k % n = n - r := rfl
    rw [hk]
    have hdrop : List.drop (n - r) (A ++ B) = B := by
      have hrew : n - r = A.length := hA_len.symm
      rw [hrew]
      exact List.drop_left A B
    have htake : List.take (n - r) (A ++ B) = A := by
      have hrew : n - r = A.length := hA_len.symm
      rw [hrew]
      exact List.take_left A B
    rw [hdrop, htake]
    dsimp [A, B]
    exact List.take_append_drop r xs

theorem list_getD_eq_getElem' {α : Type} (l : List α) (i : Nat) (d : α)
    (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem length_zipWith_eq {α β γ : Type} (f : α → β → γ) (xs : List α) (ys : List β)
    (h : xs.length = ys.length) :
    (List.zipWith f xs ys).length = xs.length := by
  rw [List.length_zipWith, h, Nat.min_self]

theorem mem_zipWith_of_lengths {α β γ : Type} {f : α → β → γ} {xs : List α} {ys : List β}
    {z : γ} (h : z ∈ List.zipWith f xs ys) :
    ∃ x y, x ∈ xs ∧ y ∈ ys ∧ z = f x y := by
  rw [List.mem_iff_getElem] at h
  rcases h with ⟨i, hi, rfl⟩
  rw [List.getElem_zipWith] at *
  rw [List.length_zipWith] at hi
  have hix : i < xs.length := by
    have := Nat.min_le_left xs.length ys.length
    omega
  have hiy : i < ys.length := by
    have := Nat.min_le_right xs.length ys.length
    omega
  exact ⟨xs[i], ys[i], List.getElem_mem hix, List.getElem_mem hiy, rfl⟩

theorem map_fwd_inv (xs : List CVal) (f g : CVal → CVal)
    (h : ∀ x, x ∈ xs → g (f x) = x) : (xs.map f).map g = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map, List.cons.injEq]
    constructor
    · exact h x (by simp)
    · apply ih
      intro y hy
      exact h y (by simp [hy])

theorem permuteVal_length (xs : List CVal) (p : List Nat) :
    (permuteVal xs p).length = xs.length := by
  simp only [permuteVal, List.length_map, List.length_range]

theorem permuteVal_mem {xs : List CVal} {p : List Nat} {z : CVal}
    (h : z ∈ permuteVal xs p) :
    ∃ i, i < xs.length ∧ z = indexVal xs (permIndexVal p i) := by
  simp only [permuteVal] at h
  rw [List.mem_map] at h
  rcases h with ⟨i, hi, rfl⟩
  exact ⟨i, List.mem_range.mp hi, rfl⟩

theorem permValid_length {p inv : List Nat} (h : permValid p inv = true) :
    p.length = inv.length := by
  simp only [permValid, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1

theorem permValid_perm_lt {p inv : List Nat} (h : permValid p inv = true) :
    ∀ x ∈ p, x < p.length := by
  simp only [permValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  intro x hx
  have hx' := h.1.1.2 x hx
  simpa using hx'

theorem permValid_inv_lt {p inv : List Nat} (h : permValid p inv = true) :
    ∀ x ∈ inv, x < p.length := by
  simp only [permValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  intro x hx
  have hx' := h.1.2 x hx
  simpa using hx'

theorem permValid_comp {p inv : List Nat} (h : permValid p inv = true) :
    ∀ i, i < p.length → p.getD (inv.getD i 0) 0 = i := by
  simp only [permValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  intro i hi
  have := h.2 i (List.mem_range.mpr hi)
  simpa [beq_iff_eq] using this

theorem permuteVal_cancel (xs : List CVal) (p inv : List Nat)
    (hp : permValid p inv = true) (hlen : xs.length = p.length) :
    permuteVal (permuteVal xs p) inv = xs := by
  have hinvlen : inv.length = p.length := (permValid_length hp).symm
  have hlen' : (permuteVal xs p).length = inv.length := by
    rw [permuteVal_length, hlen, hinvlen]
  apply List.ext_getElem
  · rw [permuteVal_length, permuteVal_length]
  · intro i hi1 hi2
    have hi_xs : i < xs.length := by simpa [permuteVal_length] using hi1
    have hi_inv : i < inv.length := by rw [hinvlen, ← hlen]; exact hi_xs
    have hi_perm : i < p.length := by rw [← hlen]; exact hi_xs
    have hinv_lt : inv[i] < p.length := permValid_inv_lt hp (inv[i]) (List.getElem_mem hi_inv)
    have hinv_getD : inv.getD i 0 = inv[i] :=
      list_getD_eq_getElem' inv i 0 hi_inv
    have hlhs : (permuteVal (permuteVal xs p) inv)[i] =
        indexVal (permuteVal xs p) (permIndexVal inv i) := by
      change ((List.range (permuteVal xs p).length).map
        (fun j => indexVal (permuteVal xs p) (permIndexVal inv j)))[i] = _
      rw [List.getElem_map, List.getElem_range _ (by rw [List.length_range, hlen']; exact hi_inv)]
    have hpiv : permIndexVal inv i = .nat inv[i] := by
      simp only [permIndexVal]
      rw [List.getElem?_eq_getElem hi_inv]
    rw [hlhs, hpiv]
    simp only [indexVal]
    have hi_pv : inv[i] < (permuteVal xs p).length := by
      rw [permuteVal_length, hlen]; exact hinv_lt
    rw [list_getD_eq_getElem' _ _ _ hi_pv]
    have hinv_xs : inv[i] < xs.length := by rw [hlen]; exact hinv_lt
    have hmid : (permuteVal xs p)[inv[i]] = indexVal xs (permIndexVal p inv[i]) := by
      change ((List.range xs.length).map (fun j => indexVal xs (permIndexVal p j)))[inv[i]] = _
      rw [List.getElem_map, List.getElem_range _ (by simpa [List.length_range] using hinv_xs)]
    rw [hmid]
    have hpiv2 : permIndexVal p inv[i] = .nat (p.getD inv[i] 0) := by
      have hpinv : inv[i] < p.length := hinv_lt
      simp only [permIndexVal]
      rw [List.getElem?_eq_getElem hpinv]
      simp only
      congr 1
      exact (list_getD_eq_getElem' p inv[i] 0 hpinv).symm
    rw [hpiv2]
    simp only [indexVal]
    have hpcomp := permValid_comp hp i hi_perm
    rw [hinv_getD] at hpcomp
    rw [hpcomp]
    exact list_getD_eq_getElem' xs i .err hi_xs

theorem packInv16_lookup (xs : List Nat) (hbound : ∀ w, w ∈ xs → w < 65536) :
    ∀ (i : Nat), i < xs.length →
      ((packInv16 xs >>> (16 * i)) % 65536) = xs.getD i 0 := by
  induction xs with
  | nil => intro i hi; cases hi
  | cons x xs ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [packInv16, Nat.shiftRight_zero, Nat.mul_zero, List.getD_cons_zero]
      have hxlt : x < 65536 := hbound x (by simp)
      rw [Nat.mul_comm 65536 (packInv16 xs)]
      rw [Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt hxlt
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      have hxlt : x < 65536 := hbound x (by simp)
      have hbound' : ∀ w, w ∈ xs → w < 65536 := by
        intro w hw; exact hbound w (by simp [hw])
      have hshift : 16 * (i + 1) = 16 + 16 * i := by omega
      simp only [packInv16]
      rw [hshift, Nat.shiftRight_add]
      have hdiv : (x + 65536 * packInv16 xs) >>> 16 = packInv16 xs := by
        rw [Nat.shiftRight_eq_div_pow]
        rw [show (2 : Nat) ^ 16 = 65536 from rfl]
        rw [Nat.mul_comm 65536 (packInv16 xs)]
        rw [Nat.add_mul_div_right x (packInv16 xs) (by decide : 0 < 65536)]
        have : x / 65536 = 0 := Nat.div_eq_of_lt hxlt
        rw [this, Nat.zero_add]
      rw [hdiv]
      rw [ih hbound' i hi']
      simp only [List.getD_cons_succ]

theorem sboxCheckAux_sound {invLen packed : Nat} :
    ∀ (t : List Nat) (idx : Nat),
      sboxCheckAux invLen packed t idx = true →
      ∀ j, j < t.length →
        t.getD j 0 < invLen ∧
        ((packed >>> (16 * t.getD j 0)) % 65536) = idx + j := by
  intro t
  induction t with
  | nil => intro idx h j hj; cases hj
  | cons v rest ih =>
    intro idx h j hj
    simp only [sboxCheckAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨hvlt, hbyte⟩, hrest⟩
    cases j with
    | zero =>
      simp only [List.getD_cons_zero, List.length_cons] at *
      exact ⟨hvlt, hbyte⟩
    | succ j =>
      have hj' : j < rest.length := by simpa using hj
      have hrec := ih (idx + 1) hrest j hj'
      constructor
      · simpa only [List.getD_cons_succ] using hrec.1
      · simpa only [List.getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 j] using hrec.2

theorem sboxValid_length {t inv : List Nat} (h : sboxValid t inv = true) :
    t.length = inv.length := by
  simp only [sboxValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

theorem sboxValid_lt {t inv : List Nat} (h : sboxValid t inv = true) :
    ∀ i, i < t.length → t.getD i 0 < t.length := by
  simp only [sboxValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hlen, _⟩, _⟩, haux⟩
  intro i hi
  have haux' : sboxCheckAux inv.length (packInv16 inv) t 0 = true := haux
  have hs := sboxCheckAux_sound t 0 haux' i hi
  rw [hlen]
  exact hs.1

theorem sboxValid_inv {t inv : List Nat} (h : sboxValid t inv = true) :
    ∀ i, i < t.length → inv.getD (t.getD i 0) 0 = i := by
  simp only [sboxValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hlen, _⟩, hinvbound⟩, haux⟩
  intro i hi
  have hs := sboxCheckAux_sound t 0 haux i hi
  have hvlt : t.getD i 0 < inv.length := hs.1
  have hlook := packInv16_lookup inv hinvbound (t.getD i 0) hvlt
  have hbyte : ((packInv16 inv >>> (16 * t.getD i 0)) % 65536) = i := by
    simpa using hs.2
  rw [hlook] at hbyte
  exact hbyte


def feistelEnv (env : String → CVal) (_v r : CVal) : String → CVal :=
  envSet env "__x" r

theorem evalFeistelF_eq (env : String → CVal) (f : CExpr) (v r : CVal) :
    evalFeistelF env f v r = evalExpr (feistelEnv env v r) f := rfl

theorem feistelEnv_k (env : String → CVal) (v r : CVal) :
    feistelEnv env v r "k" = env "k" := by
  unfold feistelEnv
  rw [envSet_ne _ "__x" "k" _ (by decide)]

theorem feistelEnv_x (env : String → CVal) (v r : CVal) :
    feistelEnv env v r "__x" = r := by
  unfold feistelEnv
  rw [envSet_eq]

theorem envConsistent_key {keyDomain : CDomain} {keyVal : CVal} {env : String → CVal}
    (hk : env "k" = keyVal) (hd : domainHolds keyDomain keyVal) :
    EnvConsistent [("k", keyDomain)] env := by
  intro name d hlook
  by_cases hname : name = "k"
  · subst hname
    simp only [lookupEnvDom, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlook
    subst hlook
    simpa [hk] using hd
  · have hbeq : ("k" == name) = false := by
      simp; intro h; exact hname h.symm
    simp only [lookupEnvDom, hbeq, Bool.false_eq_true, ↓reduceIte] at hlook
    cases hlook

theorem envAgree_key (keyDomain : CDomain) {envF envI : String → CVal}
    (hk : envF "k" = envI "k") :
    EnvAgree [("k", keyDomain)] envF envI := by
  intro name d hlook
  by_cases hname : name = "k"
  · subst hname
    exact hk
  · have hbeq : ("k" == name) = false := by
      simp; intro h; exact hname h.symm
    simp only [lookupEnvDom, hbeq, Bool.false_eq_true, ↓reduceIte] at hlook
    cases hlook

theorem envConsistent_feistel (keyDomain : CDomain) {keyVal : CVal} {envF : String → CVal}
    (hkF : envF "k" = keyVal) (hkdom : domainHolds keyDomain keyVal)
    (v r : CVal) (hr : domainHolds .anyNat r) :
    EnvConsistent [("__x", .anyNat), ("k", keyDomain)] (feistelEnv envF v r) := by
  intro name d hlook
  by_cases hx : name = "__x"
  · subst hx
    simp only [lookupEnvDom, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlook
    subst hlook
    rw [feistelEnv_x]
    exact hr
  · have hbeq : ("__x" == name) = false := by
      simp; intro h; exact hx h.symm
    simp only [lookupEnvDom, hbeq, Bool.false_eq_true, ↓reduceIte] at hlook
    by_cases hk : name = "k"
    · subst hk
      simp only [lookupEnvDom, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlook
      subst hlook
      rw [feistelEnv_k, hkF]
      exact hkdom
    · have hbeq2 : ("k" == name) = false := by
        simp; intro h; exact hk h.symm
      simp only [lookupEnvDom, hbeq2, Bool.false_eq_true, ↓reduceIte] at hlook
      cases hlook

theorem envAgree_feistel (keyDomain : CDomain) {keyVal : CVal} {envF envI : String → CVal}
    (hkF : envF "k" = keyVal) (hkI : envI "k" = keyVal)
    (v w r : CVal) :
    EnvAgree [("__x", .anyNat), ("k", keyDomain)]
      (feistelEnv envF v r) (feistelEnv envI w r) := by
  intro name d hlook
  by_cases hx : name = "__x"
  · subst hx
    simp only [lookupEnvDom, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlook
    subst hlook
    rw [feistelEnv_x, feistelEnv_x]
  · have hbeq : ("__x" == name) = false := by
      simp; intro h; exact hx h.symm
    simp only [lookupEnvDom, hbeq, Bool.false_eq_true, ↓reduceIte] at hlook
    by_cases hk : name = "k"
    · subst hk
      simp only [lookupEnvDom, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlook
      subst hlook
      rw [feistelEnv_k, feistelEnv_k]
      exact hkF.trans hkI.symm
    · have hbeq2 : ("k" == name) = false := by
        simp; intro h; exact hk h.symm
      simp only [lookupEnvDom, hbeq2, Bool.false_eq_true, ↓reduceIte] at hlook
      cases hlook

theorem nat_mod_sub_add_cancel (q n k : Nat) (hq : 0 < q) (hn : n < q) :
    (((n + q - (k % q)) % q) + k) % q = n := by
  have hrlt : k % q < q := Nat.mod_lt k hq
  have hkmod : (n + q - k % q) % q = if n < k % q then n + q - k % q else n - k % q := by
    by_cases h : n < k % q
    · rw [if_pos h]
      have hlt : n + q - k % q < q := by omega
      exact Nat.mod_eq_of_lt hlt
    · rw [if_neg h]
      have hge : n + q - k % q = (n - k % q) + q := by omega
      rw [hge, Nat.add_mod_right]
      have hlt : n - k % q < q := by omega
      exact Nat.mod_eq_of_lt hlt
  have hstep : (((n + q - k % q) % q) + k) % q =
      (((n + q - k % q) % q) + k % q) % q := by
    exact (Nat.add_mod_mod ((n + q - k % q) % q) k q).symm
  rw [hstep, hkmod]
  by_cases h : n < k % q
  · rw [if_pos h]
    have heq : n + q - k % q + k % q = n + q := by omega
    rw [heq, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt hn
  · rw [if_neg h]
    have heq : n - k % q + k % q = n := by omega
    rw [heq]
    exact Nat.mod_eq_of_lt hn

theorem nat_mod_sub_sub_cancel (q n k : Nat) (hq : 0 < q) (hn : n < q) :
    (k + q - ((k + q - n) % q)) % q = n := by
  have hrlt : (k + q - n) % q < q := Nat.mod_lt _ hq
  have hkn : k + q = (k + q - n) + n := by omega
  have hrle : (k + q - n) % q ≤ (k + q - n) := Nat.mod_le _ _
  have hsub : k + q - ((k + q - n) % q) =
      ((k + q - n) - ((k + q - n) % q)) + n := by omega
  rw [hsub]
  have hdecomp : q * ((k + q - n) / q) + ((k + q - n) % q) = k + q - n :=
    Nat.div_add_mod (k + q - n) q
  have hrawsub : (k + q - n) - ((k + q - n) % q) = q * ((k + q - n) / q) := by omega
  rw [hrawsub]
  have hmulmod : (q * ((k + q - n) / q)) % q = 0 :=
    Nat.mul_mod_right q ((k + q - n) / q)
  rw [Nat.add_mod, hmulmod, Nat.zero_add, Nat.mod_mod]
  exact Nat.mod_eq_of_lt hn

theorem sboxEntry_nat {t : List Nat} {n : Nat} (h : n < t.length) :
    sboxEntry t n = .nat t[n] := by
  simp only [sboxEntry]
  rw [List.getElem?_eq_getElem h]

theorem domainHolds_pair_nat {a b : CDomain} {v : CVal}
    (h : domainHolds (.pair a b) v) : ∃ x y, v = .pair x y ∧ domainHolds a x ∧ domainHolds b y := h

theorem domainHolds_list_nat {elem : CDomain} {len : Option Nat} {v : CVal}
    (h : domainHolds (.listOf elem len) v) :
    ∃ xs, v = .list xs ∧ (match len with | some n => xs.length = n | none => True) ∧
      ∀ x, x ∈ xs → domainHolds elem x := domainListElem_sound h

theorem natOnly_call {d : CDomain} (h : domainNatOnly d = true) {v : CVal}
    (hv : domainHolds d v) : ∃ n, v = .nat n := domainNatOnly_sound h v hv

theorem natBelow_call {q : Nat} {d : CDomain} (h : domainNatBelow q d = true) {v : CVal}
    (hv : domainHolds d v) : ∃ n, v = .nat n ∧ n < q := domainNatBelow_sound h v hv


theorem hlen_clean3 {len : Option Nat} {xs : List CVal} {a b c : Prop}
    (h : match len, a, b, c with
      | some n, _, _, _ => xs.length = n
      | none, _, _, _ => True) :
    match len with | some n => xs.length = n | none => True := by
  cases len with
  | none => trivial
  | some _ => exact h

theorem listOfDom_reverse {elem : CDomain} {len : Option Nat} {xs : List CVal}
    (hlen : match len with | some n => xs.length = n | none => True)
    (hmem : ∀ x, x ∈ xs → domainHolds elem x) :
    domainHolds (.listOf elem len) (.list xs.reverse) := by
  cases len with
  | none =>
    refine ⟨xs.reverse, rfl, ?_⟩
    intro x hx
    exact hmem x ((List.mem_reverse).mp hx)
  | some n =>
    refine ⟨xs.reverse, rfl, ?_, ?_⟩
    · rw [List.length_reverse]
      exact hlen
    · intro x hx
      exact hmem x ((List.mem_reverse).mp hx)

theorem listOfDom_rotate {elem : CDomain} {len : Option Nat} {xs : List CVal}
    (hlen : match len with | some n => xs.length = n | none => True)
    (hmem : ∀ x, x ∈ xs → domainHolds elem x) (left : Bool) (m : Nat) :
    domainHolds (.listOf elem len)
      (.list (if left then List.rotateLeft xs m else List.rotateRight xs m)) := by
  cases hleft : left with
  | true =>
    simp only [Bool.true_eq_false, ↓reduceIte]
    cases len with
    | none =>
      refine ⟨List.rotateLeft xs m, rfl, ?_⟩
      intro x hx
      exact hmem x (mem_rotateLeft xs m hx)
    | some n =>
      refine ⟨List.rotateLeft xs m, rfl, ?_, ?_⟩
      · rw [rotateLeft_length]
        exact hlen
      · intro x hx
        exact hmem x (mem_rotateLeft xs m hx)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases len with
    | none =>
      refine ⟨List.rotateRight xs m, rfl, ?_⟩
      intro x hx
      exact hmem x (mem_rotateRight xs m hx)
    | some n =>
      refine ⟨List.rotateRight xs m, rfl, ?_, ?_⟩
      · rw [rotateRight_length]
        exact hlen
      · intro x hx
        exact hmem x (mem_rotateRight xs m hx)

theorem checkDerivedRule_cancel :
    (rule : DerivedRule) → (keyDomain : CDomain) → (dom dom' : CDomain) →
      checkDerivedRule keyDomain [] dom rule = some dom' →
      (keyVal : CVal) → domainHolds keyDomain keyVal →
      (envF envI : String → CVal) → envF "k" = keyVal → envI "k" = keyVal →
      (v : CVal) → domainHolds dom v →
      domainHolds dom' (ruleFwdVal envF rule v) ∧
        ruleInvVal envI rule (ruleFwdVal envF rule v) = v
  | .xorScalar other => fun keyDomain dom dom' hcheck keyVal hkdom envF envI hkF hkI v hv => by
    have henvF := envConsistent_key hkF hkdom
    have henvAgree : EnvAgree [("k", keyDomain)] envF envI :=
      envAgree_key keyDomain (by rw [hkF, hkI])
    cases dom with
    | nat x =>
      cases hother : exprDomain [("k", keyDomain)] other with
      | none => simp only [checkDerivedRule, domainNatOnly, hother, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck
      | some od =>
        cases od with
        | nat y =>
          simp only [checkDerivedRule, domainNatOnly, hother, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
          by_cases hcond : (x == y && (pow2Exp x).isSome) = true
          · simp only [hcond, ↓reduceIte, Option.some.injEq] at hcheck
            rw [← hcheck]
            have hxy : x = y := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hcond).1
            have hpows : (pow2Exp x).isSome = true := (Bool.and_eq_true _ _ |>.mp hcond).2
            cases hp : pow2Exp x with
            | none => simp [hp] at hpows
            | some e =>
              have hxpow : x = 2 ^ e := pow2Exp_sound hp
              rcases hv with ⟨n, rfl, hn⟩
              have hotherdom := exprDomain_sound other [("k", keyDomain)] envF henvF (.nat y) hother
              rcases hotherdom with ⟨m, hm, hmlt⟩
              have hotherI : evalExpr envI other = .nat m := by
                rw [← exprDomain_agree other [("k", keyDomain)] envF envI henvAgree (.nat y) hother]
                exact hm
              constructor
              · simp only [ruleFwdVal, hm, xorPair]
                refine ⟨n ^^^ m, rfl, ?_⟩
                rw [hxpow]
                have hn2 : n < 2 ^ e := by rw [← hxpow]; exact hn
                have hm2 : m < 2 ^ e := by
                  rw [← hxpow, hxy]
                  exact hmlt
                exact Nat.xor_lt_two_pow hn2 hm2
              · simp only [ruleFwdVal, ruleInvVal, hm, hotherI, xorPair, nat_xor_cancel]
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck
        | bool => simp only [checkDerivedRule, domainNatOnly, hother, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck
        | pair _ _ => simp only [checkDerivedRule, domainNatOnly, hother, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck
        | listOf _ _ => simp only [checkDerivedRule, domainNatOnly, hother, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck
        | anyNat => simp only [checkDerivedRule, domainNatOnly, hother, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck
    | anyNat =>
      cases hother : exprDomain [("k", keyDomain)] other with
      | none => simp only [checkDerivedRule, domainNatOnly, hother, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck
      | some od =>
        cases od with
        | anyNat =>
          simp only [checkDerivedRule, domainNatOnly, hother, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
          simp only [Option.some.injEq] at hcheck
          rw [← hcheck]
          rcases hv with ⟨n, rfl⟩
          have hotherdom := exprDomain_sound other [("k", keyDomain)] envF henvF .anyNat hother
          rcases hotherdom with ⟨m, hm⟩
          have hotherI : evalExpr envI other = .nat m := by
            rw [← exprDomain_agree other [("k", keyDomain)] envF envI henvAgree .anyNat hother]
            exact hm
          constructor
          · simp only [ruleFwdVal, hm, xorPair]
            exact ⟨n ^^^ m, rfl⟩
          · simp only [ruleFwdVal, ruleInvVal, hm, hotherI, xorPair, nat_xor_cancel]
        | nat _ => simp only [checkDerivedRule, domainNatOnly, hother, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck
        | bool => simp only [checkDerivedRule, domainNatOnly, hother, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck
        | pair _ _ => simp only [checkDerivedRule, domainNatOnly, hother, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck
        | listOf _ _ => simp only [checkDerivedRule, domainNatOnly, hother, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck
    | bool => simp only [checkDerivedRule, domainNatOnly, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck
    | pair _ _ => simp only [checkDerivedRule, domainNatOnly, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck
    | listOf _ _ => simp only [checkDerivedRule, domainNatOnly, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck
  | .xorList other => fun keyDomain dom dom' hcheck keyVal hkdom envF envI hkF hkI v hv => by
    have henvF := envConsistent_key hkF hkdom
    have henvAgree : EnvAgree [("k", keyDomain)] envF envI :=
      envAgree_key keyDomain (by rw [hkF, hkI])
    cases dom with
    | listOf elem len =>
      cases len with
      | none => simp [checkDerivedRule] at hcheck
      | some len =>
        cases hother : exprDomain [("k", keyDomain)] other with
        | none => simp [checkDerivedRule, hother] at hcheck
        | some od =>
          cases od with
          | listOf oe olen =>
            cases olen with
            | none => simp [checkDerivedRule, hother] at hcheck
            | some olen =>
              by_cases hle : olen = len
              · have hne : (olen != len) = false := by simp [hle]
                cases elem with
                | nat x =>
                  cases oe with
                  | nat y =>
                    simp only [checkDerivedRule, hother, hne, Bool.false_eq_true, ↓reduceIte] at hcheck
                    by_cases hcond : (x == y && (pow2Exp x).isSome) = true
                    · simp only [hcond, ↓reduceIte, Option.some.injEq] at hcheck
                      rw [← hcheck]
                      have hxy : x = y := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hcond).1
                      have hpows : (pow2Exp x).isSome = true := (Bool.and_eq_true _ _ |>.mp hcond).2
                      cases hp : pow2Exp x with
                      | none => simp [hp] at hpows
                      | some e =>
                        have hxpow : x = 2 ^ e := pow2Exp_sound hp
                        rcases hv with ⟨xs, rfl, hxlen, hxmem⟩
                        have hotherdom := exprDomain_sound other [("k", keyDomain)] envF henvF ((.listOf (.nat y) (some olen))) hother
                        rcases hotherdom with ⟨ys, hys, hylen, hymem⟩
                        have hylen' : ys.length = len := by rw [hylen, hle]
                        have hxy_len : xs.length = ys.length := by rw [hxlen, hylen']
                        have hotherI : evalExpr envI other = .list ys := by
                          rw [← exprDomain_agree other [("k", keyDomain)] envF envI henvAgree ((.listOf (.nat y) (some olen))) hother]
                          exact hys
                        have hxnat : ∀ a, a ∈ xs → ∃ n, a = .nat n := by
                          intro a ha
                          rcases hxmem a ha with ⟨na, hna, _⟩
                          exact ⟨na, hna⟩
                        have hynat : ∀ b, b ∈ ys → ∃ n, b = .nat n := by
                          intro b hb
                          rcases hymem b hb with ⟨nb, hnb, _⟩
                          exact ⟨nb, hnb⟩
                        constructor
                        · simp only [ruleFwdVal, hys]
                          refine ⟨List.zipWith xorPair xs ys, rfl, ?_, ?_⟩
                          · rw [length_zipWith_eq xorPair xs ys hxy_len, hxlen]
                          · intro z hz
                            rcases mem_zipWith_of_lengths hz with ⟨a, b, ha, hb, rfl⟩
                            rcases hxmem a ha with ⟨na, hna, hnalt⟩
                            rcases hymem b hb with ⟨nb, hnb, hnblt⟩
                            rw [hna, hnb]
                            simp only [xorPair]
                            refine ⟨na ^^^ nb, rfl, ?_⟩
                            rw [hxpow]
                            have hna2 : na < 2 ^ e := by rw [← hxpow]; exact hnalt
                            have hnb2 : nb < 2 ^ e := by
                              have : nb < y := hnblt
                              rw [← hxpow, hxy]
                              exact this
                            exact Nat.xor_lt_two_pow hna2 hnb2
                        · simp only [ruleFwdVal, ruleInvVal, hys, hotherI]
                          rw [xorZip_invol xs ys hxy_len hxnat hynat]
                    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck
                  | bool => simp only [checkDerivedRule, hother, hne, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck
                  | pair _ _ => simp only [checkDerivedRule, hother, hne, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck
                  | listOf _ _ => simp only [checkDerivedRule, hother, hne, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck
                  | anyNat => simp only [checkDerivedRule, hother, hne, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck
                | anyNat =>
                  cases oe with
                  | anyNat =>
                    simp only [checkDerivedRule, hother, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hcheck
                    rw [← hcheck]
                    rcases hv with ⟨xs, rfl, hxlen, hxmem⟩
                    have hotherdom := exprDomain_sound other [("k", keyDomain)] envF henvF (.listOf .anyNat (some olen)) hother
                    rcases hotherdom with ⟨ys, hys, hylen, hymem⟩
                    have hylen' : ys.length = len := by rw [hylen, hle]
                    have hxy_len : xs.length = ys.length := by rw [hxlen, hylen']
                    have hotherI : evalExpr envI other = .list ys := by
                      rw [← exprDomain_agree other [("k", keyDomain)] envF envI henvAgree (.listOf .anyNat (some olen)) hother]
                      exact hys
                    have hxnat : ∀ a, a ∈ xs → ∃ n, a = .nat n := by
                      intro a ha
                      rcases hxmem a ha with ⟨na, hna⟩
                      exact ⟨na, hna⟩
                    have hynat : ∀ b, b ∈ ys → ∃ n, b = .nat n := by
                      intro b hb
                      rcases hymem b hb with ⟨nb, hnb⟩
                      exact ⟨nb, hnb⟩
                    constructor
                    · simp only [ruleFwdVal, hys]
                      refine ⟨List.zipWith xorPair xs ys, rfl, ?_, ?_⟩
                      · rw [length_zipWith_eq xorPair xs ys hxy_len, hxlen]
                      · intro z hz
                        rcases mem_zipWith_of_lengths hz with ⟨a, b, ha, hb, rfl⟩
                        rcases hxmem a ha with ⟨na, hna⟩
                        rcases hymem b hb with ⟨nb, hnb⟩
                        rw [hna, hnb]
                        simp only [xorPair]
                        exact ⟨na ^^^ nb, rfl⟩
                    · simp only [ruleFwdVal, ruleInvVal, hys, hotherI]
                      rw [xorZip_invol xs ys hxy_len hxnat hynat]
                  | nat _ => simp only [checkDerivedRule, hother, hne, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck
                  | bool => simp only [checkDerivedRule, hother, hne, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck
                  | pair _ _ => simp only [checkDerivedRule, hother, hne, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck
                  | listOf _ _ => simp only [checkDerivedRule, hother, hne, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck
                | bool =>
                  cases oe <;> (simp only [checkDerivedRule, hother, hne, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck)
                | pair _ _ =>
                  cases oe <;> (simp only [checkDerivedRule, hother, hne, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck)
                | listOf _ _ =>
                  cases oe <;> (simp only [checkDerivedRule, hother, hne, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck)
              · have hne : (olen != len) = true := by simp [hle]
                simp only [checkDerivedRule, hother, hne, ↓reduceIte] at hcheck
                cases hcheck
          | nat _ => simp [checkDerivedRule, hother] at hcheck
          | bool => simp [checkDerivedRule, hother] at hcheck
          | pair _ _ => simp [checkDerivedRule, hother] at hcheck
          | anyNat => simp [checkDerivedRule, hother] at hcheck
    | nat _ => simp [checkDerivedRule] at hcheck
    | bool => simp [checkDerivedRule] at hcheck
    | pair _ _ => simp [checkDerivedRule] at hcheck
    | anyNat => simp [checkDerivedRule] at hcheck
  | .addMod q other lhs => fun keyDomain dom dom' hcheck keyVal hkdom envF envI hkF hkI v hv => by
    have henvF := envConsistent_key hkF hkdom
    have henvAgree : EnvAgree [("k", keyDomain)] envF envI :=
      envAgree_key keyDomain (by rw [hkF, hkI])
    cases dom with
    | nat bound =>
      simp only [checkDerivedRule] at hcheck
      by_cases hq0 : (q == 0) = true
      · simp only [hq0, Bool.true_or, ↓reduceIte] at hcheck; cases hcheck
      have hq0f : (q == 0) = false := by cases h : (q == 0) <;> simp_all
      have hqne : q ≠ 0 := by intro hq; subst hq; simp at hq0f
      have hqpos : 0 < q := Nat.pos_of_ne_zero hqne
      by_cases hbel : domainNatBelow q (.nat bound) = true
      · have hcondf : (q == 0 || !domainNatBelow q (.nat bound)) = false := by
          simp [hq0f, hbel]
        simp only [hcondf, Bool.false_eq_true, ↓reduceIte] at hcheck
        cases hother : exprDomain [("k", keyDomain)] other with
        | none => simp only [hother] at hcheck; cases hcheck
        | some od =>
          simp only [hother] at hcheck
          by_cases hd : domainNatOnly od = true
          · simp only [hd, ↓reduceIte, Option.some.injEq] at hcheck
            rw [← hcheck]
            rcases domainNatBelow_sound hbel v hv with ⟨n, rfl, hn⟩
            have hotherdom := exprDomain_sound other [("k", keyDomain)] envF henvF od hother
            rcases domainNatOnly_sound hd (evalExpr envF other) hotherdom with ⟨m, hm⟩
            have hotherI : evalExpr envI other = .nat m := by
              rw [← exprDomain_agree other [("k", keyDomain)] envF envI henvAgree od hother]
              exact hm
            constructor
            · simp only [ruleFwdVal, hm, cvModAdd, hq0f, Bool.false_eq_true, ↓reduceIte]
              exact ⟨(m + n) % q, rfl, Nat.mod_lt (m + n) hqpos⟩
            · simp only [ruleFwdVal, ruleInvVal, hm, hotherI, cvModAdd, cvModSub, hq0f, Bool.false_eq_true, ↓reduceIte]
              rw [Nat.add_comm m n]
              rw [nat_mod_add_sub q n m hqpos hn]
          · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck
      · have hbelf : domainNatBelow q (.nat bound) = false := by cases h : domainNatBelow q (.nat bound) <;> simp_all
        simp [hbelf] at hcheck
    | anyNat => simp only [checkDerivedRule, domainNatBelow, Bool.not_false, Bool.or_true, ↓reduceIte] at hcheck; cases hcheck
    | bool => simp only [checkDerivedRule, domainNatBelow, Bool.not_false, Bool.or_true, ↓reduceIte] at hcheck; cases hcheck
    | pair _ _ => simp only [checkDerivedRule, domainNatBelow, Bool.not_false, Bool.or_true, ↓reduceIte] at hcheck; cases hcheck
    | listOf _ _ => simp only [checkDerivedRule, domainNatBelow, Bool.not_false, Bool.or_true, ↓reduceIte] at hcheck; cases hcheck
  | .subMod q other lhs => fun keyDomain dom dom' hcheck keyVal hkdom envF envI hkF hkI v hv => by
    have henvF := envConsistent_key hkF hkdom
    have henvAgree : EnvAgree [("k", keyDomain)] envF envI :=
      envAgree_key keyDomain (by rw [hkF, hkI])
    cases dom with
    | nat bound =>
      simp only [checkDerivedRule] at hcheck
      by_cases hq0 : (q == 0) = true
      · simp only [hq0, Bool.true_or, ↓reduceIte] at hcheck; cases hcheck
      have hq0f : (q == 0) = false := by cases h : (q == 0) <;> simp_all
      have hqne : q ≠ 0 := by intro hq; subst hq; simp at hq0f
      have hqpos : 0 < q := Nat.pos_of_ne_zero hqne
      by_cases hbel : domainNatBelow q (.nat bound) = true
      · have hcondf : (q == 0 || !domainNatBelow q (.nat bound)) = false := by
          simp [hq0f, hbel]
        simp only [hcondf, Bool.false_eq_true, ↓reduceIte] at hcheck
        cases hother : exprDomain [("k", keyDomain)] other with
        | none => simp only [hother] at hcheck; cases hcheck
        | some od =>
          simp only [hother] at hcheck
          by_cases hd : domainNatOnly od = true
          · simp only [hd, ↓reduceIte, Option.some.injEq] at hcheck
            rw [← hcheck]
            rcases domainNatBelow_sound hbel v hv with ⟨n, rfl, hn⟩
            have hotherdom := exprDomain_sound other [("k", keyDomain)] envF henvF od hother
            rcases domainNatOnly_sound hd (evalExpr envF other) hotherdom with ⟨m, hm⟩
            have hotherI : evalExpr envI other = .nat m := by
              rw [← exprDomain_agree other [("k", keyDomain)] envF envI henvAgree od hother]
              exact hm
            cases lhs with
            | true =>
              constructor
              · simp only [ruleFwdVal, hm, cvModSub, hq0f, Bool.false_eq_true, ↓reduceIte]
                exact ⟨(n + q - m % q) % q, rfl, Nat.mod_lt _ hqpos⟩
              · simp only [ruleFwdVal, ruleInvVal, hm, hotherI, cvModSub, cvModAdd, hq0f, Bool.false_eq_true, ↓reduceIte]
                rw [nat_mod_sub_add_cancel q n m hqpos hn]
            | false =>
              constructor
              · simp only [ruleFwdVal, hm, cvModSub, hq0f, Bool.false_eq_true, ↓reduceIte]
                rw [Nat.mod_eq_of_lt hn]
                exact ⟨(m + q - n) % q, rfl, Nat.mod_lt _ hqpos⟩
              · simp only [ruleFwdVal, ruleInvVal, hm, hotherI, cvModSub, hq0f, Bool.false_eq_true, ↓reduceIte]
                rw [Nat.mod_eq_of_lt hn]
                have hwlt : (m + q - n) % q < q := Nat.mod_lt _ hqpos
                rw [Nat.mod_eq_of_lt hwlt]
                rw [nat_mod_sub_sub_cancel q n m hqpos hn]
          · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcheck; cases hcheck
      · have hbelf : domainNatBelow q (.nat bound) = false := by cases h : domainNatBelow q (.nat bound) <;> simp_all
        simp [hbelf] at hcheck
    | anyNat => simp only [checkDerivedRule, domainNatBelow, Bool.not_false, Bool.or_true, ↓reduceIte] at hcheck; cases hcheck
    | bool => simp only [checkDerivedRule, domainNatBelow, Bool.not_false, Bool.or_true, ↓reduceIte] at hcheck; cases hcheck
    | pair _ _ => simp only [checkDerivedRule, domainNatBelow, Bool.not_false, Bool.or_true, ↓reduceIte] at hcheck; cases hcheck
    | listOf _ _ => simp only [checkDerivedRule, domainNatBelow, Bool.not_false, Bool.or_true, ↓reduceIte] at hcheck; cases hcheck
  | .mapList inner => fun keyDomain dom dom' hcheck keyVal hkdom envF envI hkF hkI v hv => by
    cases dom with
    | listOf elem len =>
      cases hinner : checkDerivedRule keyDomain [] elem inner with
      | none => simp [checkDerivedRule, hinner] at hcheck
      | some out =>
        simp [checkDerivedRule, hinner] at hcheck
        rw [← hcheck]
        cases len with
        | none =>
          rcases hv with ⟨xs, rfl, hmem⟩
          have hmemfwd : ∀ x, x ∈ xs →
              domainHolds out (ruleFwdVal (envSet envF "x" x) inner x) := by
            intro x hx
            have hkFv : envSet envF "x" x "k" = keyVal := by
              rw [envSet_ne envF "x" "k" x (by decide), hkF]
            have hkIv : envSet envI "x" (ruleFwdVal (envSet envF "x" x) inner x) "k" = keyVal := by
              rw [envSet_ne envI "x" "k" _ (by decide), hkI]
            exact (checkDerivedRule_cancel inner keyDomain elem out hinner keyVal hkdom
              (envSet envF "x" x)
              (envSet envI "x" (ruleFwdVal (envSet envF "x" x) inner x))
              hkFv hkIv x (hmem x hx)).1
          have hmap := map_fwd_inv xs
            (fun x => ruleFwdVal (envSet envF "x" x) inner x)
            (fun y => ruleInvVal (envSet envI "x" y) inner y)
            (by
              intro x hx
              have hkFv : envSet envF "x" x "k" = keyVal := by
                rw [envSet_ne envF "x" "k" x (by decide), hkF]
              have hkIv : envSet envI "x" (ruleFwdVal (envSet envF "x" x) inner x) "k" = keyVal := by
                rw [envSet_ne envI "x" "k" _ (by decide), hkI]
              exact (checkDerivedRule_cancel inner keyDomain elem out hinner keyVal hkdom
                (envSet envF "x" x)
                (envSet envI "x" (ruleFwdVal (envSet envF "x" x) inner x))
                hkFv hkIv x (hmem x hx)).2)
          constructor
          · simp only [ruleFwdVal]
            refine ⟨xs.map (fun x => ruleFwdVal (envSet envF "x" x) inner x), rfl, ?_⟩
            intro y hy
            rw [List.mem_map] at hy
            rcases hy with ⟨x, hx, rfl⟩
            exact hmemfwd x hx
          · simp only [ruleFwdVal, ruleInvVal]
            exact congrArg CVal.list hmap
        | some n =>
          rcases hv with ⟨xs, rfl, hlen, hmem⟩
          have hmemfwd : ∀ x, x ∈ xs →
              domainHolds out (ruleFwdVal (envSet envF "x" x) inner x) := by
            intro x hx
            have hkFv : envSet envF "x" x "k" = keyVal := by
              rw [envSet_ne envF "x" "k" x (by decide), hkF]
            have hkIv : envSet envI "x" (ruleFwdVal (envSet envF "x" x) inner x) "k" = keyVal := by
              rw [envSet_ne envI "x" "k" _ (by decide), hkI]
            exact (checkDerivedRule_cancel inner keyDomain elem out hinner keyVal hkdom
              (envSet envF "x" x)
              (envSet envI "x" (ruleFwdVal (envSet envF "x" x) inner x))
              hkFv hkIv x (hmem x hx)).1
          have hmap := map_fwd_inv xs
            (fun x => ruleFwdVal (envSet envF "x" x) inner x)
            (fun y => ruleInvVal (envSet envI "x" y) inner y)
            (by
              intro x hx
              have hkFv : envSet envF "x" x "k" = keyVal := by
                rw [envSet_ne envF "x" "k" x (by decide), hkF]
              have hkIv : envSet envI "x" (ruleFwdVal (envSet envF "x" x) inner x) "k" = keyVal := by
                rw [envSet_ne envI "x" "k" _ (by decide), hkI]
              exact (checkDerivedRule_cancel inner keyDomain elem out hinner keyVal hkdom
                (envSet envF "x" x)
                (envSet envI "x" (ruleFwdVal (envSet envF "x" x) inner x))
                hkFv hkIv x (hmem x hx)).2)
          constructor
          · simp only [ruleFwdVal]
            refine ⟨xs.map (fun x => ruleFwdVal (envSet envF "x" x) inner x), rfl, ?_, ?_⟩
            · rw [List.length_map]
              exact hlen
            · intro y hy
              rw [List.mem_map] at hy
              rcases hy with ⟨x, hx, rfl⟩
              exact hmemfwd x hx
          · simp only [ruleFwdVal, ruleInvVal]
            exact congrArg CVal.list hmap
    | nat _ => simp [checkDerivedRule] at hcheck
    | bool => simp [checkDerivedRule] at hcheck
    | pair _ _ => simp [checkDerivedRule] at hcheck
    | anyNat => simp [checkDerivedRule] at hcheck
  | .rotList left amount => fun keyDomain dom dom' hcheck keyVal hkdom envF envI hkF hkI v hv => by
    have henvF := envConsistent_key hkF hkdom
    have henvAgree : EnvAgree [("k", keyDomain)] envF envI :=
      envAgree_key keyDomain (by rw [hkF, hkI])
    cases dom with
    | listOf elem len =>
      cases hother : exprDomain [("k", keyDomain)] amount with
      | none => simp [checkDerivedRule, hother] at hcheck
      | some ad =>
        by_cases hd : domainNatOnly ad = true
        · simp [checkDerivedRule, hother, hd] at hcheck
          rw [← hcheck]
          have had := exprDomain_sound amount [("k", keyDomain)] envF henvF ad hother
          rcases domainNatOnly_sound hd (evalExpr envF amount) had with ⟨m, hm⟩
          have hotherI : evalExpr envI amount = .nat m := by
            rw [← exprDomain_agree amount [("k", keyDomain)] envF envI henvAgree ad hother]
            exact hm
          cases len with
          | none =>
            rcases hv with ⟨xs, rfl, hmem⟩
            constructor
            · simp only [ruleFwdVal, hm]
              refine ⟨if left then List.rotateLeft xs m else List.rotateRight xs m, rfl, ?_⟩
              intro x hx
              cases left with
              | true =>
                simp only [Bool.true_eq_false, ↓reduceIte] at hx
                exact hmem x (mem_rotateLeft xs m hx)
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hx
                exact hmem x (mem_rotateRight xs m hx)
            · simp only [ruleFwdVal, ruleInvVal, hm, hotherI]
              cases left with
              | true => exact congrArg CVal.list (rotateRight_rotateLeft_cancel xs m)
              | false => exact congrArg CVal.list (rotateLeft_rotateRight_cancel xs m)
          | some n =>
            rcases hv with ⟨xs, rfl, hlen, hmem⟩
            constructor
            · simp only [ruleFwdVal, hm]
              refine ⟨if left then List.rotateLeft xs m else List.rotateRight xs m, rfl, ?_, ?_⟩
              · cases left with
                | true =>
                  simp only [Bool.true_eq_false, ↓reduceIte]
                  rw [rotateLeft_length]
                  exact hlen
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [rotateRight_length]
                  exact hlen
              · intro x hx
                cases left with
                | true =>
                  simp only [Bool.true_eq_false, ↓reduceIte] at hx
                  exact hmem x (mem_rotateLeft xs m hx)
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hx
                  exact hmem x (mem_rotateRight xs m hx)
            · simp only [ruleFwdVal, ruleInvVal, hm, hotherI]
              cases left with
              | true => exact congrArg CVal.list (rotateRight_rotateLeft_cancel xs m)
              | false => exact congrArg CVal.list (rotateLeft_rotateRight_cancel xs m)
        · have hdf : domainNatOnly ad = false := by cases h : domainNatOnly ad <;> simp_all
          simp [checkDerivedRule, hother, hdf] at hcheck
    | nat _ =>
      cases hother : exprDomain [("k", keyDomain)] amount with
      | none => simp [checkDerivedRule, hother] at hcheck
      | some ad =>
        by_cases hd : domainNatOnly ad = true
        · simp [checkDerivedRule, hother, hd] at hcheck
        · have hdf : domainNatOnly ad = false := by cases h : domainNatOnly ad <;> simp_all
          simp [checkDerivedRule, hother, hdf] at hcheck
    | bool =>
      cases hother : exprDomain [("k", keyDomain)] amount with
      | none => simp [checkDerivedRule, hother] at hcheck
      | some ad =>
        by_cases hd : domainNatOnly ad = true
        · simp [checkDerivedRule, hother, hd] at hcheck
        · have hdf : domainNatOnly ad = false := by cases h : domainNatOnly ad <;> simp_all
          simp [checkDerivedRule, hother, hdf] at hcheck
    | pair _ _ =>
      cases hother : exprDomain [("k", keyDomain)] amount with
      | none => simp [checkDerivedRule, hother] at hcheck
      | some ad =>
        by_cases hd : domainNatOnly ad = true
        · simp [checkDerivedRule, hother, hd] at hcheck
        · have hdf : domainNatOnly ad = false := by cases h : domainNatOnly ad <;> simp_all
          simp [checkDerivedRule, hother, hdf] at hcheck
    | anyNat =>
      cases hother : exprDomain [("k", keyDomain)] amount with
      | none => simp [checkDerivedRule, hother] at hcheck
      | some ad =>
        by_cases hd : domainNatOnly ad = true
        · simp [checkDerivedRule, hother, hd] at hcheck
        · have hdf : domainNatOnly ad = false := by cases h : domainNatOnly ad <;> simp_all
          simp [checkDerivedRule, hother, hdf] at hcheck
  | .reverseList => fun keyDomain dom dom' hcheck keyVal hkdom envF envI hkF hkI v hv => by
    cases dom with
    | listOf elem len =>
      cases len with
      | none =>
        simp only [checkDerivedRule, Option.some.injEq] at hcheck
        rw [← hcheck]
        rcases hv with ⟨xs, rfl, hmem⟩
        constructor
        · simp only [ruleFwdVal]
          refine ⟨xs.reverse, rfl, ?_⟩
          intro x hx
          exact hmem x ((List.mem_reverse).mp hx)
        · simp only [ruleFwdVal, ruleInvVal, List.reverse_reverse]
      | some n =>
        simp only [checkDerivedRule, Option.some.injEq] at hcheck
        rw [← hcheck]
        rcases hv with ⟨xs, rfl, hlen, hmem⟩
        constructor
        · simp only [ruleFwdVal]
          refine ⟨xs.reverse, rfl, ?_, ?_⟩
          · rw [List.length_reverse]
            exact hlen
          · intro x hx
            exact hmem x ((List.mem_reverse).mp hx)
        · simp only [ruleFwdVal, ruleInvVal, List.reverse_reverse]
    | nat _ => simp [checkDerivedRule] at hcheck
    | bool => simp [checkDerivedRule] at hcheck
    | pair _ _ => simp [checkDerivedRule] at hcheck
    | anyNat => simp [checkDerivedRule] at hcheck
  | .permute perm inv => fun keyDomain dom dom' hcheck keyVal hkdom envF envI hkF hkI v hv => by
    cases dom with
    | listOf elem len =>
      cases len with
      | none =>
        by_cases hp : permValid perm inv = true <;> simp [checkDerivedRule, hp] at hcheck
      | some len =>
        by_cases hp : permValid perm inv = true
        · by_cases hle : len = perm.length
          · have hbeq : (len == perm.length) = true := by simp [hle]
            simp [checkDerivedRule, hp, hbeq] at hcheck
            rw [← hcheck]
            rcases hv with ⟨xs, rfl, hlen, hmem⟩
            have hlen_perm : xs.length = perm.length := hlen.trans hle
            constructor
            · simp only [ruleFwdVal]
              refine ⟨permuteVal xs perm, rfl, ?_, ?_⟩
              · rw [permuteVal_length]
                exact hlen
              · intro z hz
                rcases permuteVal_mem hz with ⟨i, hi, rfl⟩
                have hi_perm : i < perm.length := by rw [← hlen_perm]; exact hi
                have hp_lt : perm[i] < perm.length :=
                  permValid_perm_lt hp (perm[i]) (List.getElem_mem hi_perm)
                have hpg : perm.getD i 0 = perm[i] :=
                  list_getD_eq_getElem' perm i 0 hi_perm
                have hp_xs : perm.getD i 0 < xs.length := by
                  rw [hpg, hlen_perm]
                  exact hp_lt
                have hpiv : permIndexVal perm i = .nat (perm.getD i 0) := by
                  simp only [permIndexVal]
                  rw [List.getElem?_eq_getElem hi_perm]
                  simp only
                  congr 1
                  exact (list_getD_eq_getElem' perm i 0 hi_perm).symm
                simp only [hpiv, indexVal]
                rw [list_getD_eq_getElem' xs (perm.getD i 0) .err hp_xs]
                exact hmem xs[perm.getD i 0] (List.getElem_mem hp_xs)
            · simp only [ruleFwdVal, ruleInvVal]
              rw [permuteVal_cancel xs perm inv hp hlen_perm]
          · have hbeq : (len == perm.length) = false := by simp [hle]
            simp [checkDerivedRule, hp, hbeq] at hcheck
        · have hpf : permValid perm inv = false := by cases h : permValid perm inv <;> simp_all
          simp [checkDerivedRule, hpf] at hcheck
    | nat _ => simp [checkDerivedRule] at hcheck
    | bool => simp [checkDerivedRule] at hcheck
    | pair _ _ => simp [checkDerivedRule] at hcheck
    | anyNat => simp [checkDerivedRule] at hcheck
  | .sbox table invTable => fun keyDomain dom dom' hcheck keyVal hkdom envF envI hkF hkI v hv => by
    by_cases hs : sboxValid table invTable = true
    · cases dom with
      | nat b =>
        by_cases hb : b = table.length
        · have hbeq : (b == table.length) = true := by simp [hb]
          simp [checkDerivedRule, hs, hbeq] at hcheck
          rw [← hcheck]
          rcases hv with ⟨n, rfl, hn⟩
          have hlt : n < table.length := by rw [← hb]; exact hn
          have hentry : sboxEntry table n = .nat table[n] := sboxEntry_nat hlt
          have htabget : table.getD n 0 = table[n] := list_getD_eq_getElem' table n 0 hlt
          have htablt : table[n] < table.length := by
            have := sboxValid_lt hs n hlt
            rwa [htabget] at this
          constructor
          · simp only [ruleFwdVal, hentry]
            exact ⟨table[n], rfl, by rw [hb]; exact htablt⟩
          · have hlen_tab : table.length = invTable.length := sboxValid_length hs
            have hlt_inv : table[n] < invTable.length := by rw [← hlen_tab]; exact htablt
            have hinvget : invTable.getD table[n] 0 = invTable[table[n]] :=
              list_getD_eq_getElem' invTable table[n] 0 hlt_inv
            have hinv : invTable[table[n]] = n := by
              have h := sboxValid_inv hs n hlt
              rw [htabget, hinvget] at h
              exact h
            simp only [ruleFwdVal, ruleInvVal, hentry]
            rw [sboxEntry_nat hlt_inv]
            rw [hinv]
        · have hbeq : (b == table.length) = false := by simp [hb]
          simp [checkDerivedRule, hs, hbeq] at hcheck
      | bool => simp [checkDerivedRule, hs] at hcheck
      | pair _ _ => simp [checkDerivedRule, hs] at hcheck
      | listOf _ _ => simp [checkDerivedRule, hs] at hcheck
      | anyNat => simp [checkDerivedRule, hs] at hcheck
    · have hsf : sboxValid table invTable = false := by cases h : sboxValid table invTable <;> simp_all
      have hnone : checkDerivedRule keyDomain [] dom (.sbox table invTable) = none := by
        unfold checkDerivedRule
        dsimp only
        rw [hsf]
        simp
      rw [hnone] at hcheck
      cases hcheck
  | .feistel f => fun keyDomain dom dom' hcheck keyVal hkdom envF envI hkF hkI v hv => by
    cases dom with
    | pair a b =>
      by_cases hda : domainNatOnly a = true
      · by_cases hdb : domainNatOnly b = true
        · cases hother : exprDomain [("__x", .anyNat), ("k", keyDomain)] f with
          | none =>
            unfold checkDerivedRule at hcheck
            dsimp only at hcheck
            simp [hda, hdb, hother] at hcheck
          | some fd =>
            by_cases hfd : domainNatOnly fd = true
            · unfold checkDerivedRule at hcheck
              dsimp only at hcheck
              simp [hda, hdb, hother, hfd] at hcheck
              rw [← hcheck]
              rcases domainHolds_pair_nat hv with ⟨l, r, rfl, hl, hr⟩
              rcases domainNatOnly_sound hda l hl with ⟨nl, rfl⟩
              rcases domainNatOnly_sound hdb r hr with ⟨nr, rfl⟩
              have hr_any : domainHolds .anyNat (.nat nr) := ⟨nr, rfl⟩
              have henvFf : EnvConsistent [("__x", .anyNat), ("k", keyDomain)]
                  (feistelEnv envF (.pair (.nat nl) (.nat nr)) (.nat nr)) :=
                envConsistent_feistel keyDomain hkF hkdom (.pair (.nat nl) (.nat nr)) (.nat nr) hr_any
              have hfddom := exprDomain_sound f [("__x", .anyNat), ("k", keyDomain)]
                (feistelEnv envF (.pair (.nat nl) (.nat nr)) (.nat nr)) henvFf fd hother
              rcases domainNatOnly_sound hfd (evalExpr (feistelEnv envF (.pair (.nat nl) (.nat nr)) (.nat nr)) f) hfddom with ⟨mf, hmf⟩
              have hfwdEval : evalFeistelF envF f (.pair (.nat nl) (.nat nr)) (.nat nr) = .nat mf := by
                rw [evalFeistelF_eq]
                exact hmf
              constructor
              · change domainHolds (.pair .anyNat .anyNat)
                    (ruleFwdVal envF (.feistel f) (.pair (.nat nl) (.nat nr)))
                simp only [ruleFwdVal, cvFst, cvSnd, hfwdEval, xorPair]
                exact ⟨.nat nr, .nat (nl ^^^ mf), rfl, ⟨nr, rfl⟩, ⟨nl ^^^ mf, rfl⟩⟩
              · have hw : ruleFwdVal envF (.feistel f) (.pair (.nat nl) (.nat nr)) =
                    .pair (.nat nr) (.nat (nl ^^^ mf)) := by
                  simp only [ruleFwdVal, cvFst, cvSnd, hfwdEval, xorPair]
                rw [hw]
                have hagree := envAgree_feistel keyDomain hkF hkI
                  (.pair (.nat nl) (.nat nr)) (.pair (.nat nr) (.nat (nl ^^^ mf))) (.nat nr)
                have hEqF := exprDomain_agree f [("__x", .anyNat), ("k", keyDomain)]
                  (feistelEnv envF (.pair (.nat nl) (.nat nr)) (.nat nr))
                  (feistelEnv envI (.pair (.nat nr) (.nat (nl ^^^ mf))) (.nat nr))
                  hagree fd hother
                have hfInv : evalFeistelF envI f (.pair (.nat nr) (.nat (nl ^^^ mf))) (.nat nr) = .nat mf := by
                  rw [evalFeistelF_eq, ← hEqF]
                  exact hmf
                simp only [ruleInvVal, cvFst, cvSnd, hfInv, xorPair, nat_xor_cancel]
            · have hfdf : domainNatOnly fd = false := by cases h : domainNatOnly fd <;> simp_all
              unfold checkDerivedRule at hcheck
              dsimp only at hcheck
              simp [hda, hdb, hother, hfdf] at hcheck
        · have hdbf : domainNatOnly b = false := by cases h : domainNatOnly b <;> simp_all
          unfold checkDerivedRule at hcheck
          dsimp only at hcheck
          simp [hda, hdbf] at hcheck
      · have hdaf : domainNatOnly a = false := by cases h : domainNatOnly a <;> simp_all
        unfold checkDerivedRule at hcheck
        dsimp only at hcheck
        simp [hdaf] at hcheck
    | nat _ =>
      unfold checkDerivedRule at hcheck
      dsimp only at hcheck
      cases hcheck
    | bool =>
      unfold checkDerivedRule at hcheck
      dsimp only at hcheck
      cases hcheck
    | listOf _ _ =>
      unfold checkDerivedRule at hcheck
      dsimp only at hcheck
      cases hcheck
    | anyNat =>
      unfold checkDerivedRule at hcheck
      dsimp only at hcheck
      cases hcheck
  | .swapPair => fun keyDomain dom dom' hcheck keyVal hkdom envF envI hkF hkI v hv => by
    cases dom with
    | pair a b =>
      simp only [checkDerivedRule, Option.some.injEq] at hcheck
      rw [← hcheck]
      rcases hv with ⟨x, y, rfl, hx, hy⟩
      constructor
      · simp only [ruleFwdVal, cvSnd, cvFst]
        exact ⟨y, x, rfl, hy, hx⟩
      · simp only [ruleFwdVal, ruleInvVal, cvSnd, cvFst]
    | nat _ => simp [checkDerivedRule] at hcheck
    | bool => simp [checkDerivedRule] at hcheck
    | listOf _ _ => simp [checkDerivedRule] at hcheck
    | anyNat => simp [checkDerivedRule] at hcheck
  | .loop values var body => fun keyDomain dom dom' hcheck keyVal hkdom envF envI hkF hkI v hv => by
    simp only [checkDerivedRule] at hcheck
    cases hcheck
  | .unsupported => fun keyDomain dom dom' hcheck keyVal hkdom envF envI hkF hkI v hv => by
    simp only [checkDerivedRule] at hcheck
    cases hcheck

theorem domainHolds_not_err {d : CDomain} {v : CVal} (h : domainHolds d v) : v ≠ .err := by
  cases d with
  | nat bound => rcases h with ⟨n, rfl, _⟩; intro he; cases he
  | bool => rcases h with ⟨b, rfl⟩; intro he; cases he
  | pair a b => rcases domainHolds_pair_nat h with ⟨x, y, rfl, _, _⟩; intro he; cases he
  | listOf elem len => rcases domainListElem_sound h with ⟨xs, rfl, _, _⟩; intro he; cases he
  | anyNat => rcases h with ⟨n, rfl⟩; intro he; cases he

theorem checkDerivedRules_cancel (keyDomain : CDomain) :
    (rules : List DerivedRule) → (dom dom' : CDomain) →
      checkDerivedRules keyDomain rules dom = some dom' →
      (keyVal : CVal) → domainHolds keyDomain keyVal →
      (envF envI : String → CVal) → envF "k" = keyVal → envI "k" = keyVal →
      (v : CVal) → domainHolds dom v →
      domainHolds dom'
        (rules.foldl (fun acc r => ruleFwdVal envF r acc) v) ∧
      rules.reverse.foldl (fun acc r => ruleInvVal envI r acc)
        (rules.foldl (fun acc r => ruleFwdVal envF r acc) v) = v
  | [], dom, dom', hcheck, keyVal, hkdom, envF, envI, hkF, hkI, v, hv => by
    simp only [checkDerivedRules, Option.some.injEq] at hcheck
    rw [← hcheck]
    exact ⟨hv, rfl⟩
  | r :: rest, dom, dom', hcheck, keyVal, hkdom, envF, envI, hkF, hkI, v, hv => by
    simp only [checkDerivedRules] at hcheck
    cases hstep : checkDerivedRule keyDomain [] dom r with
    | none => simp only [hstep] at hcheck; cases hcheck
    | some mid =>
      simp only [hstep] at hcheck
      have hsingle := checkDerivedRule_cancel r keyDomain dom mid hstep keyVal hkdom
        envF envI hkF hkI v hv
      have hrest := checkDerivedRules_cancel keyDomain rest mid dom' hcheck keyVal hkdom
        envF envI hkF hkI (ruleFwdVal envF r v) hsingle.1
      constructor
      · exact hrest.1
      · rw [List.reverse_cons, List.foldl_append]
        have hinner : List.foldl (fun acc x => ruleInvVal envI x acc)
            ((r :: rest).foldl (fun acc x => ruleFwdVal envF x acc) v)
            rest.reverse =
            ruleFwdVal envF r v := by
          change List.foldl (fun acc x => ruleInvVal envI x acc)
            (rest.foldl (fun acc x => ruleFwdVal envF x acc) (ruleFwdVal envF r v))
            rest.reverse = ruleFwdVal envF r v
          exact hrest.2
        rw [hinner]
        change ruleInvVal envI r (ruleFwdVal envF r v) = v
        exact hsingle.2

theorem evalExpr_foldl_appRuleFwd (env : String → CVal) :
    (rules : List DerivedRule) → (x : CExpr) →
      evalExpr env (rules.foldl (fun acc r => appRuleFwd r acc) x) =
      rules.foldl (fun acc r => ruleFwdVal env r acc) (evalExpr env x)
  | [], x => rfl
  | r :: rest, x => by
    simp only [List.foldl_cons]
    rw [evalExpr_foldl_appRuleFwd env rest (appRuleFwd r x)]
    rw [evalExpr_appRuleFwd r env x]

theorem evalExpr_foldl_appRuleInv (env : String → CVal) :
    (rules : List DerivedRule) → (x : CExpr) →
      evalExpr env (rules.foldl (fun acc r => appRuleInv r acc) x) =
      rules.foldl (fun acc r => ruleInvVal env r acc) (evalExpr env x)
  | [], x => rfl
  | r :: rest, x => by
    simp only [List.foldl_cons]
    rw [evalExpr_foldl_appRuleInv env rest (appRuleInv r x)]
    rw [evalExpr_appRuleInv r env x]

theorem match_self_of_ne_err (m : CVal) :
    m ≠ .err → (match m with | .err => False | out => out = m) := by
  cases m with
  | err => intro h; exact h rfl
  | nat _ => intro _; rfl
  | bool _ => intro _; rfl
  | pair _ _ => intro _; rfl
  | list _ => intro _; rfl

theorem normalizeCExpr_sound (e : CExpr) (env : String → CVal) :
    evalExpr env (normalizeCExpr e) = evalExpr env e := by
  induction e generalizing env with
  | var n => rfl
  | natLit n => rfl
  | boolLit b => rfl
  | pair a b iha ihb =>
    simp only [normalizeCExpr, evalExpr, iha env, ihb env]
  | fst e ih =>
    simp only [normalizeCExpr]
    cases h : normalizeCExpr e with
    | pair a b =>
      have he : evalExpr env e = .pair (evalExpr env a) (evalExpr env b) := by
        have := ih env
        rw [h] at this
        exact this.symm
      simp only [h, evalExpr, he]
    | _ =>
      have hieq := ih env
      rw [h] at hieq
      simp only [h, evalExpr]
      rw [← hieq]
      rfl
  | snd e ih =>
    simp only [normalizeCExpr]
    cases h : normalizeCExpr e with
    | pair a b =>
      have he : evalExpr env e = .pair (evalExpr env a) (evalExpr env b) := by
        have := ih env
        rw [h] at this
        exact this.symm
      simp only [h, evalExpr, he]
    | _ =>
      have hieq := ih env
      rw [h] at hieq
      simp only [h, evalExpr]
      rw [← hieq]
      rfl
  | listNil => rfl
  | listCons a b iha ihb =>
    simp only [normalizeCExpr, evalExpr, iha env, ihb env]
  | mapList v l body ihl ihb =>
    simp only [normalizeCExpr, evalExpr]
    rw [ihl env]
    cases evalExpr env l with
    | list xs =>
      apply congrArg CVal.list
      apply List.map_congr_left
      intro x _
      exact ihb (envSet env v x)
    | nat _ => rfl
    | bool _ => rfl
    | pair _ _ => rfl
    | err => rfl
  | mapRange v bound body ihbound ihbody =>
    simp only [normalizeCExpr, evalExpr]
    rw [ihbound env]
    cases evalExpr env bound with
    | nat n =>
      apply congrArg CVal.list
      apply List.map_congr_left
      intro i _
      exact ihbody (envSet env v (.nat i))
    | bool _ => rfl
    | pair _ _ => rfl
    | list _ => rfl
    | err => rfl
  | zipMap va vb la lb body ihla ihlb ihbody =>
    simp only [normalizeCExpr, evalExpr]
    rw [ihla env, ihlb env]
    cases evalExpr env la with
    | list xs =>
      cases evalExpr env lb with
      | list ys =>
        apply congrArg CVal.list
        apply zipWith_fun_congr
        intro x y
        exact ihbody (envSet (envSet env va x) vb y)
      | nat _ => rfl
      | bool _ => rfl
      | pair _ _ => rfl
      | err => rfl
    | nat _ => rfl
    | bool _ => rfl
    | pair _ _ => rfl
    | err => rfl
  | len e ih =>
    simp only [normalizeCExpr, evalExpr]
    rw [ih env]
  | index a b iha ihb =>
    simp only [normalizeCExpr, evalExpr, iha env, ihb env]
  | add a b iha ihb =>
    simp only [normalizeCExpr, evalExpr, iha env, ihb env]
  | sub a b iha ihb =>
    simp only [normalizeCExpr, evalExpr, iha env, ihb env]
  | mul a b iha ihb =>
    simp only [normalizeCExpr, evalExpr, iha env, ihb env]
  | mod a b iha ihb =>
    simp only [normalizeCExpr, evalExpr, iha env, ihb env]
  | xor a b iha ihb =>
    simp only [normalizeCExpr, evalExpr, iha env, ihb env]
  | bitAnd a b iha ihb =>
    simp only [normalizeCExpr, evalExpr, iha env, ihb env]
  | bitOr a b iha ihb =>
    simp only [normalizeCExpr, evalExpr, iha env, ihb env]
  | shl a b iha ihb =>
    simp only [normalizeCExpr, evalExpr, iha env, ihb env]
  | shr a b iha ihb =>
    simp only [normalizeCExpr, evalExpr, iha env, ihb env]
  | bvOp op w a b iha ihb =>
    simp only [normalizeCExpr, evalExpr, iha env, ihb env]
  | eq a b iha ihb =>
    simp only [normalizeCExpr, evalExpr, iha env, ihb env]
  | lt a b iha ihb =>
    simp only [normalizeCExpr, evalExpr, iha env, ihb env]
  | le a b iha ihb =>
    simp only [normalizeCExpr, evalExpr, iha env, ihb env]
  | bnot e ih =>
    simp only [normalizeCExpr, evalExpr, ih env]
  | band a b iha ihb =>
    simp only [normalizeCExpr, evalExpr, iha env, ihb env]
  | bor a b iha ihb =>
    simp only [normalizeCExpr, evalExpr, iha env, ihb env]
  | ite c t f ihc iht ihf =>
    simp only [normalizeCExpr, evalExpr, ihc env, iht env, ihf env]
  | letIn n value body ihv ihb =>
    simp only [normalizeCExpr, evalExpr]
    rw [ihv env]
    exact ihb _
  | modAdd a b q iha ihb =>
    simp only [normalizeCExpr, evalExpr, iha env, ihb env]
  | modSub a b q iha ihb =>
    simp only [normalizeCExpr, evalExpr, iha env, ihb env]
  | rotList left list amount ihl iha =>
    simp only [normalizeCExpr, evalExpr, ihl env, iha env]
  | reverseList e ih =>
    simp only [normalizeCExpr, evalExpr, ih env]
  | natList xs => rfl
  | err => rfl

theorem checkDerivedProof_sym_sound (s : CCScheme) (rules : List DerivedRule)
    (_hkind : kindOk s = true) (hparams : paramsOk s = true) (hnoPre : noPre s = true)
    (hdom : (match checkDerivedRules s.keyDomain rules.reverse s.msgDomain with
      | some _ => true
      | none => false) = true)
    (henc : normalizeCExpr s.encrypt.body =
      normalizeCExpr (composeDerivedFwd rules (.var "m")))
    (hdec : normalizeCExpr s.decrypt.body =
      normalizeCExpr (composeDerivedInv rules (.var "c"))) :
    SymObligation s := by
  simp only [paramsOk, Bool.and_eq_true, beq_iff_eq] at hparams
  rcases hparams with ⟨hparamsEnc, hparamsDec⟩
  simp only [noPre, Bool.and_eq_true, beq_iff_eq] at hnoPre
  rcases hnoPre with ⟨hnoPreEnc, hnoPreDec⟩
  cases hcheck : checkDerivedRules s.keyDomain rules.reverse s.msgDomain with
  | none =>
    simp only [hcheck] at hdom
    cases hdom
  | some outDom =>
    intro k hkdom m hmdom
    refine ⟨evalPre_none_true s.encrypt [m, k] hnoPreEnc, ?_⟩
    let envMk : String → CVal := envSet (envSet (fun _ => .err) "m" m) "k" k
    have hkMk : envMk "k" = k := by
      dsimp only [envMk]
      rw [envSet_eq]
    have hmMk : envMk "m" = m := by
      dsimp only [envMk]
      rw [envSet_ne _ "k" "m" _ (by decide), envSet_eq]
    have hfold : ∃ c, c = rules.reverse.foldl (fun acc r => ruleFwdVal envMk r acc) m :=
      ⟨_, rfl⟩
    rcases hfold with ⟨cVal, hcVal⟩
    let envCk : String → CVal := envSet (envSet (fun _ => .err) "c" cVal) "k" k
    have hkCk : envCk "k" = k := by
      dsimp only [envCk]
      rw [envSet_eq]
    have hcCk : envCk "c" = cVal := by
      dsimp only [envCk]
      rw [envSet_ne _ "k" "c" _ (by decide), envSet_eq]
    have hcancel := checkDerivedRules_cancel s.keyDomain rules.reverse s.msgDomain outDom
      hcheck k hkdom envMk envCk hkMk hkCk m hmdom
    have hdomC : domainHolds outDom cVal := by
      rw [hcVal]
      exact hcancel.1
    have hcancelInv : rules.reverse.reverse.foldl (fun acc r => ruleInvVal envCk r acc) cVal = m := by
      rw [hcVal]
      exact hcancel.2
    rw [List.reverse_reverse] at hcancelInv
    have hbodyEnc : evalExpr envMk s.encrypt.body =
        evalExpr envMk (composeDerivedFwd rules (.var "m")) := by
      rw [← normalizeCExpr_sound s.encrypt.body envMk,
          ← normalizeCExpr_sound (composeDerivedFwd rules (.var "m")) envMk]
      rw [henc]
    have hbodyDec : evalExpr envCk s.decrypt.body =
        evalExpr envCk (composeDerivedInv rules (.var "c")) := by
      rw [← normalizeCExpr_sound s.decrypt.body envCk,
          ← normalizeCExpr_sound (composeDerivedInv rules (.var "c")) envCk]
      rw [hdec]
    have hEncEq : evalMethod s.encrypt [m, k] = cVal := by
      unfold evalMethod
      rw [hparamsEnc, bind_mk2]
      change evalExpr envMk s.encrypt.body = cVal
      rw [hbodyEnc]
      unfold composeDerivedFwd
      rw [evalExpr_foldl_appRuleFwd]
      simp only [evalExpr, envSet_ne _ "k" "m" _ (by decide), envSet_eq]
      exact hcVal.symm
    have hDecEq : evalMethod s.decrypt [cVal, k] = m := by
      unfold evalMethod
      rw [hparamsDec, bind_c2]
      change evalExpr envCk s.decrypt.body = m
      rw [hbodyDec]
      unfold composeDerivedInv
      rw [evalExpr_foldl_appRuleInv]
      simp only [evalExpr, envSet_ne _ "k" "c" _ (by decide), envSet_eq]
      exact hcancelInv
    rw [hEncEq]
    cases cVal with
    | err => exact domainHolds_not_err hdomC rfl
    | nat n =>
      refine ⟨evalPre_none_true s.decrypt [.nat n, k] hnoPreDec, ?_⟩
      rw [hDecEq]
      exact match_self_of_ne_err m (domainHolds_not_err hmdom)
    | bool b =>
      refine ⟨evalPre_none_true s.decrypt [.bool b, k] hnoPreDec, ?_⟩
      rw [hDecEq]
      exact match_self_of_ne_err m (domainHolds_not_err hmdom)
    | pair x y =>
      refine ⟨evalPre_none_true s.decrypt [.pair x y, k] hnoPreDec, ?_⟩
      rw [hDecEq]
      exact match_self_of_ne_err m (domainHolds_not_err hmdom)
    | list xs =>
      refine ⟨evalPre_none_true s.decrypt [.list xs, k] hnoPreDec, ?_⟩
      rw [hDecEq]
      exact match_self_of_ne_err m (domainHolds_not_err hmdom)

theorem checkDerivedProof_sound (s : CCScheme) (rules : List DerivedRule)
    (h : checkDerivedProof s rules = true) : CorrectObligation s := by
  unfold checkDerivedProof at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hkind, hparams⟩, hnoPre⟩, hdom⟩, henc⟩, hdec⟩
  cases hk : s.kind with
  | pke => simp [kindOk, hk] at hkind
  | kem => simp [kindOk, hk] at hkind
  | symEnc =>
    simp only [CorrectObligation, hk]
    exact checkDerivedProof_sym_sound s rules hkind hparams hnoPre hdom henc hdec
  | blockCipher =>
    simp only [CorrectObligation, hk]
    exact checkDerivedProof_sym_sound s rules hkind hparams hnoPre hdom henc hdec
  | codec =>
    simp only [CorrectObligation, hk]
    exact checkDerivedProof_sym_sound s rules hkind hparams hnoPre hdom henc hdec

theorem checkProof_sound (s : CCScheme) (p : CorrectProof)
    (h : checkProof s p = true) : CorrectObligation s := by
  unfold checkProof at h
  simp only [Bool.and_eq_true] at h
  have hcore := h.2
  cases p with
  | exhaustive =>
    simp only [checkProofCore, Bool.and_eq_true] at hcore
    exact checkProof_exhaustive_sound s hcore
  | xorScalar => exact checkProof_xorScalar_sound s hcore
  | xorListScalarKey => exact checkProof_xorListScalarKey_sound s hcore
  | xorZipKey => exact checkProof_xorZipKey_sound s hcore
  | addModScalar q => exact checkProof_addModScalar_sound s q hcore
  | addModListScalarKey q => exact checkProof_addModListScalarKey_sound s q hcore
  | addModZipKey q => exact checkProof_addModZipKey_sound s q hcore
  | derived rules => exact checkDerivedProof_sound s rules hcore

/-- Non-vacuity guarantee for `checkProof`: every accepted correctness proof also certifies
    non-empty key and message domains (`∃ k, domainHolds s.keyDomain k` and
    `∃ m, domainHolds s.msgDomain m`, closing `R2-LEAN-06`). -/
theorem checkProof_sound_nonEmpty (s : CCScheme) (p : CorrectProof)
    (h : checkProof s p = true) :
    CorrectObligation s ∧
    (∃ k, domainHolds s.keyDomain k) ∧
    (∃ m, domainHolds s.msgDomain m) := by
  have hcor := checkProof_sound s p h
  unfold checkProof domainsNonEmpty at h
  simp only [Bool.and_eq_true] at h
  exact ⟨hcor, CDomain.isNonEmpty_sound s.keyDomain h.1.1,
               CDomain.isNonEmpty_sound s.msgDomain h.1.2⟩

/-! ## 9. Slice 5 Metadata Wrapper (`CorrectCertV3`, `Opus:RT-4-7`) -/

/-- Returns `true` iff `c` is a Unicode `White_Space` character, matching Rust `char::is_whitespace()`. -/
def correctIsWsChar (c : Char) : Bool :=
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

def correctIsBlankStr (s : String) : Bool :=
  s.data.all correctIsWsChar

def endsWithStr (s suf : String) : Bool :=
  (s.data.reverse.take suf.data.length) == suf.data.reverse

def schemeKindMatchesLabel : CCKind → String → Bool
  | .symEnc, label => label == "SymEnc"
  | .blockCipher, label => label == "BlockCipher"
  | .pke, label => label == "PKE" || label == "Pke"
  | .kem, label => label == "KEM" || label == "Kem"
  | .codec, label => label == "Codec"

/-- Full Slice 5 correctness certificate mirroring Rust `ProofCertificateV3Correct`
    (`Opus:RT-4-7`). -/
structure CorrectCertV3 where
  schemaVersion : Nat := 3
  kind : String := "correctness"
  theoremName : String
  schemeName : String
  schemeKind : String
  core : CCScheme
  proof : CorrectProof
  coreDigest : String
  deriving Repr

/-- Decidable Slice 5 certificate checker mirroring Rust `check_correct_cert_v3` metadata checks
    plus `checkProof cert.core cert.proof` as the rightmost conjunct. -/
def checkCorrectCertV3 (cert : CorrectCertV3) : Bool :=
  ((cert.schemaVersion == 3) &&
   (cert.kind == "correctness") &&
   !correctIsBlankStr cert.theoremName &&
   !correctIsBlankStr cert.schemeName &&
   !correctIsBlankStr cert.schemeKind &&
   (cert.core.schemeName == cert.schemeName) &&
   schemeKindMatchesLabel cert.core.kind cert.schemeKind &&
   endsWithStr cert.theoremName "_correct" &&
   !correctIsBlankStr cert.coreDigest) &&
  checkProof cert.core cert.proof

theorem checkCorrectCertV3_sound (cert : CorrectCertV3)
    (h : checkCorrectCertV3 cert = true) : CorrectObligation cert.core := by
  simp only [checkCorrectCertV3, Bool.and_eq_true] at h
  exact checkProof_sound cert.core cert.proof h.2
