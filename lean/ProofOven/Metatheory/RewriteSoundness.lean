/-
  ProofOven.Metatheory.RewriteSoundness
  1-to-1 mechanized soundness proofs for every rewrite rule in `proofoven-rewrite::rule_manifest()`.
  Pure Lean 4 `Init` + `ProofOven.Kernel.StatePkg` — zero `sorry`, zero custom axioms.
-/

import ProofOven.Kernel.StatePkg
import ProofOven.Kernel.PRHL
import ProofOven.Kernel.CryptoExpr
import ProofOven.Kernel.HCoeff
import ProofOven.Kernel.Indiff
import ProofOven.Kernel.Agm

namespace ProofOven.Metatheory.RewriteSoundness

-- ════════════════════════════════════════════════════════════════════════════
-- Auxiliary structures for finite modular rings, commutative groups,
-- finite uniform distributions, random oracles, and SSP package bisimulation.
-- ════════════════════════════════════════════════════════════════════════════

/-- Finite cyclic/modular ring `Z_q` (`q > 0`) for modular arithmetic & blinding. -/
abbrev ZModN (q : Nat) := Fin q

namespace ZModN

def add {q : Nat} (a b : ZModN q) : ZModN q :=
  ⟨(a.val + b.val) % q, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)⟩

def sub {q : Nat} (a b : ZModN q) : ZModN q :=
  ⟨(a.val + (q - b.val)) % q, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)⟩

def mul {q : Nat} (a b : ZModN q) : ZModN q :=
  ⟨(a.val * b.val) % q, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)⟩

def zero (q : Nat) (hq : 0 < q) : ZModN q :=
  ⟨0, hq⟩

def one (q : Nat) (hq : 0 < q) : ZModN q :=
  ⟨1 % q, Nat.mod_lt _ hq⟩

def neg {q : Nat} (a : ZModN q) : ZModN q :=
  ⟨(q - a.val) % q, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)⟩

theorem add_comm {q : Nat} (a b : ZModN q) : add a b = add b a := by
  apply Fin.ext
  simp [add, Nat.add_comm]

theorem add_assoc {q : Nat} (a b c : ZModN q) : add (add a b) c = add a (add b c) := by
  apply Fin.ext
  simp only [add]
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem add_zero_right {q : Nat} (hq : 0 < q) (a : ZModN q) : add a (zero q hq) = a := by
  apply Fin.ext
  simp [add, zero, Nat.mod_eq_of_lt a.isLt]

theorem add_neg_right {q : Nat} (hq : 0 < q) (a : ZModN q) : add a (neg a) = zero q hq := by
  apply Fin.ext
  simp only [add, neg, zero]
  rw [Nat.add_mod_mod]
  have hsum : a.val + (q - a.val) = q := Nat.add_sub_of_le (Nat.le_of_lt a.isLt)
  rw [hsum, Nat.mod_self]

theorem neg_add_left {q : Nat} (hq : 0 < q) (a : ZModN q) : add (neg a) a = zero q hq := by
  rw [add_comm]
  exact add_neg_right hq a

theorem sub_self {q : Nat} (hq : 0 < q) (a : ZModN q) : sub a a = zero q hq := by
  apply Fin.ext
  simp only [sub, zero]
  have hsum : a.val + (q - a.val) = q := Nat.add_sub_of_le (Nat.le_of_lt a.isLt)
  rw [hsum, Nat.mod_self]

theorem mul_comm {q : Nat} (a b : ZModN q) : mul a b = mul b a := by
  apply Fin.ext
  simp [mul, Nat.mul_comm]

theorem mul_assoc {q : Nat} (a b c : ZModN q) : mul (mul a b) c = mul a (mul b c) := by
  apply Fin.ext
  simp only [mul]
  rw [Nat.mul_mod (a.val * b.val % q) c.val q, Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.mul_mod a.val (b.val * c.val % q) q, Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.mul_assoc]

theorem mul_one_right {q : Nat} (hq : 0 < q) (a : ZModN q) : mul a (one q hq) = a := by
  apply Fin.ext
  simp only [mul, one]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_one, Nat.mod_eq_of_lt a.isLt]

end ZModN

/-- Commutative multiplicative group with modular exponentiation over `Z_q` (`q > 0`). -/
structure CommCryptoGroup (G : Type) (q : Nat) where
  hq        : 0 < q
  mul       : G → G → G
  inv       : G → G
  id        : G
  gexp      : G → ZModN q → G
  mul_comm  : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_id    : ∀ a, mul a id = a
  mul_inv   : ∀ a, mul a (inv a) = id
  gexp_add  : ∀ g a b, mul (gexp g a) (gexp g b) = gexp g (ZModN.add a b)
  gexp_mul  : ∀ g a b, gexp (gexp g a) b = gexp g (ZModN.mul a b)
  gexp_zero : ∀ g, gexp g (ZModN.zero q hq) = id

/-- Exact finite unnormalized probability mass function over a discrete list support. -/
def uniformWeight {α β : Type} [DecidableEq β] (xs : List α) (f : α → β) (y : β) : Nat :=
  xs.countP (fun x => decide (f x = y))

/-- Normalized exact discrete distribution equality over finite uniform supports `xs`. -/
def SameUniformDist {α β : Type} [DecidableEq β] (xs : List α) (f g : α → β) : Prop :=
  ∀ y : β, uniformWeight xs f y = uniformWeight xs g y

/-- Point-mass (deterministic) unnormalized weight scaled by `n`. -/
def pointWeight {β : Type} [DecidableEq β] (n : Nat) (c y : β) : Nat :=
  if c = y then n else 0

/-- Helper: `countP` commutes across `List.map` when the predicate composes. -/
private theorem countP_map_eq {α β : Type} (xs : List α) (f : α → β) (p : β → Bool) :
    (xs.map f).countP p = xs.countP (fun x => p (f x)) := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    simp [List.countP_cons, ih]

/-- Helper: any permutation of a list preserves `countP`. -/
private theorem perm_countP_eq {α : Type} {xs ys : List α} (h : xs.Perm ys) (p : α → Bool) :
    xs.countP p = ys.countP p := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.countP_cons, ih]
  | swap x y _ =>
    simp only [List.countP_cons]
    split <;> split <;> omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Helper: membership in `ys.erase x` for a duplicate-free list `ys` implies `a ≠ x`. -/
private theorem ne_of_mem_erase_nodup {α : Type} [BEq α] [LawfulBEq α]
    {ys : List α} {x a : α} (hy : ys.Nodup) (ha : a ∈ ys.erase x) : a ≠ x := by
  induction ys with
  | nil => cases ha
  | cons y yt ih =>
    have ⟨hyn, hyt⟩ := List.nodup_cons.mp hy
    by_cases hyx : y == x
    · have heq : y = x := eq_of_beq hyx
      have ys_eq : (y :: yt).erase x = yt := by simp [List.erase_cons, hyx]
      rw [ys_eq] at ha
      intro hax
      exact hyn (heq ▸ hax ▸ ha)
    · have ys_eq : (y :: yt).erase x = y :: yt.erase x := by simp [List.erase_cons, hyx]
      rw [ys_eq] at ha
      rcases List.mem_cons.mp ha with rfl | hrest
      · intro hax; exact hyx (beq_of_eq hax)
      · exact ih hyt hrest

/-- Helper: a nodup list with the exact same elements as another nodup list is a permutation of it. -/
private theorem perm_of_nodup_iff_mem {α : Type} [DecidableEq α]
    {xs ys : List α} (hx : xs.Nodup) (hy : ys.Nodup)
    (hmem : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact List.Perm.nil
    | cons y yt =>
      have : y ∈ ([] : List α) := (hmem y).mpr (List.mem_cons_self y yt)
      cases this
  | cons x xt ih =>
    have hx_mem_y : x ∈ ys := (hmem x).mp (List.mem_cons_self x xt)
    have ⟨hxn, hxt⟩ := List.nodup_cons.mp hx
    have hperm_erase : (x :: ys.erase x).Perm ys := (List.perm_cons_erase hx_mem_y).symm
    have hy_erase : (ys.erase x).Nodup := hy.erase x
    have hmem_rest : ∀ a, a ∈ xt ↔ a ∈ ys.erase x := by
      intro a
      constructor
      · intro ha
        have hax : a ≠ x := fun heq => hxn (heq ▸ ha)
        have hay : a ∈ ys := (hmem a).mp (List.mem_cons_of_mem x ha)
        exact (List.mem_erase_of_ne hax).mpr hay
      · intro ha
        have hax : a ≠ x := ne_of_mem_erase_nodup hy ha
        have hay : a ∈ ys := List.mem_of_mem_erase ha
        have hcons : a ∈ x :: xt := (hmem a).mpr hay
        exact (List.mem_cons.mp hcons).resolve_left hax
    exact ((ih hxt hy_erase hmem_rest).cons x).trans hperm_erase

/-- Core bijection reparameterization lemma: any bijection `f` on a finite duplicate-free
    uniform support `xs` preserves the exact output probability mass function. -/
theorem uniform_bijection_preserves_dist {α : Type} [DecidableEq α]
    (xs : List α) (f g : α → α)
    (hfg : ∀ x, f (g x) = x)
    (hgf : ∀ x, g (f x) = x)
    (hmem_f : ∀ x, x ∈ xs → f x ∈ xs)
    (hmem_g : ∀ x, x ∈ xs → g x ∈ xs)
    (hnodup : xs.Nodup) :
    SameUniformDist xs f id := by
  have hmap_nodup : (xs.map f).Nodup := by
    refine List.Pairwise.map f ?_ hnodup
    intro a b hne hab
    have := congrArg g hab
    exact hne (by simpa [hgf] using this)
  have hmap_mem : ∀ a, a ∈ xs.map f ↔ a ∈ xs := by
    intro a
    constructor
    · intro ha
      rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
      exact hmem_f x hx
    · intro ha
      exact List.mem_map.mpr ⟨g a, hmem_g a ha, hfg a⟩
  have hperm : (xs.map f).Perm xs := perm_of_nodup_iff_mem hmap_nodup hnodup hmap_mem
  intro y
  unfold uniformWeight
  rw [← countP_map_eq xs f (fun z => decide (z = y))]
  exact perm_countP_eq hperm (fun z => decide (z = y))

/-- Corollary: composing a post-processing function `h` after a bijection `f` preserves
    the exact output distribution. -/
theorem uniform_bijection_postcomp {α β : Type} [DecidableEq α] [DecidableEq β]
    (xs : List α) (f g : α → α) (h : α → β)
    (hfg : ∀ x, f (g x) = x)
    (hgf : ∀ x, g (f x) = x)
    (hmem_f : ∀ x, x ∈ xs → f x ∈ xs)
    (hmem_g : ∀ x, x ∈ xs → g x ∈ xs)
    (hnodup : xs.Nodup) :
    SameUniformDist xs (fun x => h (f x)) h := by
  have hmap_nodup : (xs.map f).Nodup := by
    refine List.Pairwise.map f ?_ hnodup
    intro a b hne hab
    have := congrArg g hab
    exact hne (by simpa [hgf] using this)
  have hmap_mem : ∀ a, a ∈ xs.map f ↔ a ∈ xs := by
    intro a
    constructor
    · intro ha
      rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
      exact hmem_f x hx
    · intro ha
      exact List.mem_map.mpr ⟨g a, hmem_g a ha, hfg a⟩
  have hperm : (xs.map f).Perm xs := perm_of_nodup_iff_mem hmap_nodup hnodup hmap_mem
  intro y
  unfold uniformWeight
  rw [← countP_map_eq xs f (fun z => decide (h z = y))]
  exact perm_countP_eq hperm (fun z => decide (h z = y))

/-- Helper: `xs.map f` is duplicate-free when `f` is injective and `xs` is duplicate-free. -/
private theorem nodup_map_of_inv {α β : Type} {xs : List α} (f : α → β) (g : β → α)
    (hgf : ∀ x, g (f x) = x) (hnodup : xs.Nodup) : (xs.map f).Nodup := by
  refine List.Pairwise.map f ?_ hnodup
  intro a b hne hab
  exact hne (by have := congrArg g hab; simpa [hgf] using this)

/-- Duplicate-free complete enumeration of `Fin n`. -/
def allFin (n : Nat) : List (Fin n) :=
  (List.range n).attach.map (fun x => ⟨x.val, List.mem_range.mp x.property⟩)

private theorem allFin_mem {n : Nat} (i : Fin n) : i ∈ allFin n := by
  have hi : i.val ∈ List.range n := List.mem_range.mpr i.isLt
  refine List.mem_map.mpr ⟨⟨i.val, hi⟩, List.mem_attach _ _, rfl⟩

private theorem allFin_nodup (n : Nat) : (allFin n).Nodup := by
  have hmap : ((List.range n).attach.map Subtype.val).Nodup := by
    rw [List.attach_map_subtype_val]
    exact List.nodup_range n
  have hattach : (List.range n).attach.Nodup := by
    unfold List.Nodup at hmap ⊢
    rw [List.pairwise_map] at hmap
    exact hmap.imp (fun {a b} hne heq => hne (congrArg Subtype.val heq))
  refine List.Pairwise.map (fun x => (⟨x.val, List.mem_range.mp x.property⟩ : Fin n)) ?_ hattach
  intro a b hne hab
  exact hne (Subtype.ext (congrArg Fin.val hab))

/-- Canonical finite support of all `n`-bit vectors `BitVec n`. -/
def allBitVecs (n : Nat) : List (BitVec n) :=
  (allFin (2 ^ n)).map (fun i => BitVec.ofFin i)

theorem allBitVecs_nodup (n : Nat) : (allBitVecs n).Nodup :=
  nodup_map_of_inv (fun i => BitVec.ofFin i) BitVec.toFin (fun _ => rfl) (allFin_nodup (2 ^ n))

theorem mem_allBitVecs {n : Nat} (v : BitVec n) : v ∈ allBitVecs n := by
  refine List.mem_map.mpr ⟨v.toFin, allFin_mem v.toFin, ?_⟩
  cases v
  rfl

/-- Canonical finite support of `ZModN q`. -/
def allZMod (q : Nat) : List (ZModN q) :=
  allFin q

theorem allZMod_nodup (q : Nat) : (allZMod q).Nodup :=
  allFin_nodup q

theorem mem_allZMod {q : Nat} (x : ZModN q) : x ∈ allZMod q :=
  allFin_mem x

/-- Unnormalized double sum over two independent finite lists. -/
def doubleCount {α β γ : Type} [DecidableEq γ]
    (xs : List α) (ys : List β) (f : α → β → γ) (z : γ) : Nat :=
  (xs.map (fun a => (ys.map (fun b => if f a b = z then 1 else 0)).sum)).sum

private theorem list_sum_map_add {β : Type} (ys : List β) (u v : β → Nat) :
    (ys.map u).sum + (ys.map v).sum = (ys.map (fun b => u b + v b)).sum := by
  induction ys with
  | nil => rfl
  | cons y yt ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem list_sum_zero {β : Type} (ys : List β) :
    (ys.map (fun _ => (0 : Nat))).sum = 0 := by
  induction ys with
  | nil => rfl
  | cons _ _ ih => simp [List.map_cons, List.sum_cons, ih]

private theorem list_sum_map_swap {α β : Type} (xs : List α) (ys : List β) (w : α → β → Nat) :
    (xs.map (fun a => (ys.map (fun b => w a b)).sum)).sum =
    (ys.map (fun b => (xs.map (fun a => w a b)).sum)).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact (list_sum_zero ys).symm
  | cons x xt ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact list_sum_map_add ys (fun b => w x b) (fun b => (xt.map (fun a => w a b)).sum)

/-- Exact Random Oracle models: eager full table, lazy memoized table, and presampling tape. -/
structure TaggedQuery (Tag Dom : Type) where
  tag : Tag
  arg : Dom
  deriving DecidableEq, Repr

/-- Eager RO answers from a pre-populated total function `table`. -/
def evalEagerRO {Tag Dom Cod : Type}
    (table : Tag → Dom → Cod) (qs : List (TaggedQuery Tag Dom)) : List Cod :=
  qs.map (fun q => table q.tag q.arg)

/-- Lazy RO inserts `(tag, arg) ↦ table tag arg` on first query and reuses cached entries. -/
def evalLazyROAux {Tag Dom Cod : Type} [DecidableEq Tag] [DecidableEq Dom]
    (table : Tag → Dom → Cod) (cache : List (TaggedQuery Tag Dom × Cod))
    (qs : List (TaggedQuery Tag Dom)) : List Cod :=
  match qs with
  | [] => []
  | q :: rest =>
    match cache.find? (fun entry => decide (entry.1 = q)) with
    | some (_, v) => v :: evalLazyROAux table cache rest
    | none =>
      let v := table q.tag q.arg
      v :: evalLazyROAux table ((q, v) :: cache) rest

def evalLazyRO {Tag Dom Cod : Type} [DecidableEq Tag] [DecidableEq Dom]
    (table : Tag → Dom → Cod) (qs : List (TaggedQuery Tag Dom)) : List Cod :=
  evalLazyROAux table [] qs

/-- Cache consistency invariant: every cached entry matches the underlying oracle `table`. -/
private theorem evalLazyROAux_eq_eager {Tag Dom Cod : Type} [DecidableEq Tag] [DecidableEq Dom]
    (table : Tag → Dom → Cod)
    (cache : List (TaggedQuery Tag Dom × Cod))
    (hcons : ∀ p ∈ cache, p.2 = table p.1.tag p.1.arg)
    (qs : List (TaggedQuery Tag Dom)) :
    evalLazyROAux table cache qs = evalEagerRO table qs := by
  induction qs generalizing cache with
  | nil => rfl
  | cons q rest ih =>
    simp only [evalLazyROAux, evalEagerRO, List.map_cons]
    cases hfind : cache.find? (fun entry => decide (entry.1 = q)) with
    | none =>
      have hcons' : ∀ p ∈ ((q, table q.tag q.arg) :: cache), p.2 = table p.1.tag p.1.arg := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · rfl
        · exact hcons p hmem
      simp [evalEagerRO, ih ((q, table q.tag q.arg) :: cache) hcons']
    | some entry =>
      have hmem : entry ∈ cache := List.mem_of_find?_eq_some hfind
      have hpred : (fun entry : TaggedQuery Tag Dom × Cod => decide (entry.1 = q)) entry = true :=
        List.find?_some (p := fun entry : TaggedQuery Tag Dom × Cod => decide (entry.1 = q)) hfind
      have heq : entry.1 = q := of_decide_eq_true hpred
      have hval : entry.2 = table q.tag q.arg := by
        rw [← heq]
        exact hcons entry hmem
      cases entry with
      | mk ek ev =>
        dsimp only at hval
        rw [hval]
        simp [evalEagerRO, ih cache hcons]

/-- Presampling tape RO: serves each distinct query from a pre-assigned tape indexed by query key. -/
def evalPresampleRO {Tag Dom Cod : Type} [DecidableEq Tag] [DecidableEq Dom]
    (tape : TaggedQuery Tag Dom → Cod) (qs : List (TaggedQuery Tag Dom)) : List Cod :=
  evalLazyROAux (fun t x => tape ⟨t, x⟩) [] qs

/-- Independent RO pair keyed by distinct domain tags. -/
def splitOraclePair {Tag Dom Cod : Type} [DecidableEq Tag]
    (f : Tag → Dom → Cod) (t₁ t₂ : Tag) :
    (Dom → Cod) × (Dom → Cod) :=
  (f t₁, f t₂)

/-- Pointwise update of a domain-separated random oracle table at `(tag, arg)`. -/
def updateOracle {Tag Dom Cod : Type} [DecidableEq Tag] [DecidableEq Dom]
    (f : Tag → Dom → Cod) (t : Tag) (x : Dom) (v : Cod) : Tag → Dom → Cod :=
  fun t' x' => if t' = t ∧ x' = x then v else f t' x'

/-- Observable interaction tree for a `GradedComp` after private state `S` has been threaded
    through all `get` and `put` operations. Captures return value, final state, probabilistic
    samples, imported oracle queries, cost ticks, and aborts. -/
inductive CompTree (I : ProofOven.Kernel.Interface) : Type → Type 1 where
  | ret    : α → CompTree I α
  | abort  : CompTree I α
  | sample : {β : Type} → ProofOven.Kernel.FinSPMF β → (β → CompTree I α) → CompTree I α
  | query  : (op : I.Op) → I.Dom op → (I.Cod op → CompTree I α) → CompTree I α
  | tick   : ProofOven.Kernel.CostAtom → CompTree I α → CompTree I α

namespace CompTree

def map {I : ProofOven.Kernel.Interface} {α β : Type} (φ : α → β) :
    CompTree I α → CompTree I β
  | .ret a        => .ret (φ a)
  | .abort        => .abort
  | .sample d f   => .sample d (fun x => map φ (f x))
  | .query op x f => .query op x (fun r => map φ (f r))
  | .tick a next  => .tick a (map φ next)

def bind {I : ProofOven.Kernel.Interface} {α β : Type} :
    CompTree I α → (α → CompTree I β) → CompTree I β
  | .ret a, k        => k a
  | .abort, _        => .abort
  | .sample d f, k   => .sample d (fun x => bind (f x) k)
  | .query op x f, k => .query op x (fun r => bind (f r) k)
  | .tick a next, k  => .tick a (bind next k)

/-- Inject queries from `I₁` into `SumIface I₁ I₂` on the left. -/
def liftQueryLeft {I₁ I₂ : ProofOven.Kernel.Interface} {α : Type} :
    CompTree I₁ α → CompTree (ProofOven.Kernel.SumIface I₁ I₂) α
  | .ret a        => .ret a
  | .abort        => .abort
  | .sample d f   => .sample d (fun x => liftQueryLeft (f x))
  | .query op x f => .query (Sum.inl op) x (fun r => liftQueryLeft (f r))
  | .tick a next  => .tick a (liftQueryLeft next)

/-- Inject queries from `I₂` into `SumIface I₁ I₂` on the right. -/
def liftQueryRight {I₁ I₂ : ProofOven.Kernel.Interface} {α : Type} :
    CompTree I₂ α → CompTree (ProofOven.Kernel.SumIface I₁ I₂) α
  | .ret a        => .ret a
  | .abort        => .abort
  | .sample d f   => .sample d (fun x => liftQueryRight (f x))
  | .query op x f => .query (Sum.inr op) x (fun r => liftQueryRight (f r))
  | .tick a next  => .tick a (liftQueryRight next)

/-- Swap the two sides of a disjoint-sum imported interface (`SumIface I₁ I₂ → SumIface I₂ I₁`). -/
def swapSum {I₁ I₂ : ProofOven.Kernel.Interface} {α : Type} :
    CompTree (ProofOven.Kernel.SumIface I₁ I₂) α →
    CompTree (ProofOven.Kernel.SumIface I₂ I₁) α
  | .ret a               => .ret a
  | .abort               => .abort
  | .sample d f          => .sample d (fun x => swapSum (f x))
  | .query (Sum.inl op) x f => .query (Sum.inr op) x (fun r => swapSum (f r))
  | .query (Sum.inr op) x f => .query (Sum.inl op) x (fun r => swapSum (f r))
  | .tick a next         => .tick a (swapSum next)

private theorem map_id {I : ProofOven.Kernel.Interface} {α : Type} (t : CompTree I α) :
    map (fun x => x) t = t := by
  induction t with
  | ret a => rfl
  | abort => rfl
  | sample d f ih => exact congrArg (CompTree.sample d) (funext ih)
  | query op x f ih => exact congrArg (CompTree.query op x) (funext ih)
  | tick a next ih => exact congrArg (CompTree.tick a) ih

private theorem map_comp {I : ProofOven.Kernel.Interface} {α β γ : Type}
    (g : β → γ) (f : α → β) (t : CompTree I α) :
    map g (map f t) = map (fun x => g (f x)) t := by
  induction t with
  | ret a => rfl
  | abort => rfl
  | sample d k ih => exact congrArg (CompTree.sample d) (funext ih)
  | query op x k ih => exact congrArg (CompTree.query op x) (funext ih)
  | tick a next ih => exact congrArg (CompTree.tick a) ih

private theorem bind_map {I : ProofOven.Kernel.Interface} {α β γ : Type}
    (φ : α → β) (t : CompTree I α) (k : β → CompTree I γ) :
    bind (map φ t) k = bind t (fun a => k (φ a)) := by
  induction t with
  | ret a => rfl
  | abort => rfl
  | sample d f ih => exact congrArg (CompTree.sample d) (funext ih)
  | query op x f ih => exact congrArg (CompTree.query op x) (funext ih)
  | tick a next ih => exact congrArg (CompTree.tick a) ih

private theorem map_bind {I : ProofOven.Kernel.Interface} {α β γ : Type}
    (φ : β → γ) (t : CompTree I α) (k : α → CompTree I β) :
    map φ (bind t k) = bind t (fun a => map φ (k a)) := by
  induction t with
  | ret a => rfl
  | abort => rfl
  | sample d f ih => exact congrArg (CompTree.sample d) (funext ih)
  | query op x f ih => exact congrArg (CompTree.query op x) (funext ih)
  | tick a next ih => exact congrArg (CompTree.tick a) ih

private theorem bind_assoc {I : ProofOven.Kernel.Interface} {α β γ : Type}
    (t : CompTree I α) (k₁ : α → CompTree I β) (k₂ : β → CompTree I γ) :
    bind (bind t k₁) k₂ = bind t (fun a => bind (k₁ a) k₂) := by
  induction t with
  | ret a => rfl
  | abort => rfl
  | sample d f ih => exact congrArg (CompTree.sample d) (funext ih)
  | query op x f ih => exact congrArg (CompTree.query op x) (funext ih)
  | tick a next ih => exact congrArg (CompTree.tick a) ih

private theorem bind_ret_map {I : ProofOven.Kernel.Interface} {α β : Type}
    (t : CompTree I α) (φ : α → β) :
    bind t (fun a => .ret (φ a)) = map φ t := by
  induction t with
  | ret a => rfl
  | abort => rfl
  | sample d f ih => exact congrArg (CompTree.sample d) (funext ih)
  | query op x f ih => exact congrArg (CompTree.query op x) (funext ih)
  | tick a next ih => exact congrArg (CompTree.tick a) ih

private theorem swapSum_map {I₁ I₂ : ProofOven.Kernel.Interface} {α β : Type}
    (φ : α → β) (t : CompTree (ProofOven.Kernel.SumIface I₁ I₂) α) :
    swapSum (map φ t) = map φ (swapSum t) := by
  induction t with
  | ret a => rfl
  | abort => rfl
  | sample d f ih => exact congrArg (CompTree.sample d) (funext ih)
  | query op x f ih =>
      cases op with
      | inl op₁ =>
          exact congrArg (CompTree.query (I := ProofOven.Kernel.SumIface I₂ I₁) (Sum.inr op₁) x) (funext ih)
      | inr op₂ =>
          exact congrArg (CompTree.query (I := ProofOven.Kernel.SumIface I₂ I₁) (Sum.inl op₂) x) (funext ih)
  | tick a next ih => exact congrArg (CompTree.tick a) ih

private theorem swapSum_liftQueryLeft {I₁ I₂ : ProofOven.Kernel.Interface} {α : Type}
    (t : CompTree I₁ α) :
    swapSum (liftQueryLeft (I₂ := I₂) t) = liftQueryRight (I₁ := I₂) t := by
  induction t with
  | ret a => rfl
  | abort => rfl
  | sample d f ih => exact congrArg (CompTree.sample d) (funext ih)
  | query op x f ih =>
      exact congrArg (CompTree.query (I := ProofOven.Kernel.SumIface I₂ I₁) (Sum.inr op) x) (funext ih)
  | tick a next ih => exact congrArg (CompTree.tick a) ih

private theorem swapSum_liftQueryRight {I₁ I₂ : ProofOven.Kernel.Interface} {α : Type}
    (t : CompTree I₂ α) :
    swapSum (liftQueryRight (I₁ := I₁) t) = liftQueryLeft (I₂ := I₁) t := by
  induction t with
  | ret a => rfl
  | abort => rfl
  | sample d f ih => exact congrArg (CompTree.sample d) (funext ih)
  | query op x f ih =>
      exact congrArg (CompTree.query (I := ProofOven.Kernel.SumIface I₂ I₁) (Sum.inl op) x) (funext ih)
  | tick a next ih => exact congrArg (CompTree.tick a) ih

end CompTree

/-- Thread private state `s : S` through a `GradedComp I S α`, producing its observable
    `CompTree I (α × S)` recording both returned value and final private state. -/
def runState {I : ProofOven.Kernel.Interface} {S α : Type} :
    ProofOven.Kernel.GradedComp I S α → S → CompTree I (α × S)
  | .ret a, s        => .ret (a, s)
  | .abort, _        => .abort
  | .sample d f, s   => .sample d (fun x => runState (f x) s)
  | .get f, s        => runState (f s) s
  | .put s' next, _  => runState next s'
  | .query op x f, s => .query op x (fun r => runState (f r) s)
  | .tick a next, s  => .tick a (runState next s)

/-- Interpret an outer observable tree importing `M` against inner package `Q : StatePkg I M`. -/
def interpTree {I M : ProofOven.Kernel.Interface} {S₁ α : Type}
    (Q : ProofOven.Kernel.StatePkg I M) :
    CompTree M (α × S₁) → Q.State → CompTree I (α × (S₁ × Q.State))
  | .ret (a, s₁), sq  => .ret (a, (s₁, sq))
  | .abort, _         => .abort
  | .sample d f, sq   => .sample d (fun x => interpTree Q (f x) sq)
  | .query op x f, sq =>
      CompTree.bind (runState (Q.handler op x) sq) (fun p => interpTree Q (f p.1) p.2)
  | .tick a next, sq  => .tick a (interpTree Q next sq)

private theorem runState_bind {I : ProofOven.Kernel.Interface} {S α β : Type}
    (c : ProofOven.Kernel.GradedComp I S α) (k : α → ProofOven.Kernel.GradedComp I S β) (s : S) :
    runState (ProofOven.Kernel.GradedComp.bind c k) s =
    CompTree.bind (runState c s) (fun p => runState (k p.1) p.2) := by
  induction c generalizing s with
  | ret a => rfl
  | abort => rfl
  | sample d f ih => exact congrArg (CompTree.sample d) (funext fun x => ih x s)
  | get f ih => exact ih s s
  | put s' next ih => exact ih s'
  | query op x f ih => exact congrArg (CompTree.query op x) (funext fun r => ih r s)
  | tick a next ih => exact congrArg (CompTree.tick a) (ih s)

private theorem runState_liftStateRight {I : ProofOven.Kernel.Interface} {S₁ S₂ α : Type}
    (c : ProofOven.Kernel.GradedComp I S₂ α) (s₁ : S₁) (s₂ : S₂) :
    runState (ProofOven.Kernel.GradedComp.liftStateRight (S₁ := S₁) c) (s₁, s₂) =
    CompTree.map (fun p => (p.1, (s₁, p.2))) (runState c s₂) := by
  induction c generalizing s₂ with
  | ret a => rfl
  | abort => rfl
  | sample d f ih => exact congrArg (CompTree.sample d) (funext fun x => ih x s₂)
  | get f ih => exact ih s₂ s₂
  | put s₂' next ih => exact ih s₂'
  | query op x f ih => exact congrArg (CompTree.query op x) (funext fun r => ih r s₂)
  | tick a next ih => exact congrArg (CompTree.tick a) (ih s₂)

private theorem runState_liftParLeft {I₁ I₂ : ProofOven.Kernel.Interface} {S₁ S₂ α : Type}
    (c : ProofOven.Kernel.GradedComp I₁ S₁ α) (s₁ : S₁) (s₂ : S₂) :
    runState (ProofOven.Kernel.GradedComp.liftParLeft (I₂ := I₂) (S₂ := S₂) c) (s₁, s₂) =
    CompTree.map (fun p => (p.1, (p.2, s₂))) (CompTree.liftQueryLeft (runState c s₁)) := by
  induction c generalizing s₁ with
  | ret a => rfl
  | abort => rfl
  | sample d f ih => exact congrArg (CompTree.sample d) (funext fun x => ih x s₁)
  | get f ih => exact ih s₁ s₁
  | put s₁' next ih => exact ih s₁'
  | query op x f ih => exact congrArg (CompTree.query (Sum.inl op) x) (funext fun r => ih r s₁)
  | tick a next ih => exact congrArg (CompTree.tick a) (ih s₁)

private theorem runState_liftParRight {I₁ I₂ : ProofOven.Kernel.Interface} {S₁ S₂ α : Type}
    (c : ProofOven.Kernel.GradedComp I₂ S₂ α) (s₁ : S₁) (s₂ : S₂) :
    runState (ProofOven.Kernel.GradedComp.liftParRight (I₁ := I₁) (S₁ := S₁) c) (s₁, s₂) =
    CompTree.map (fun p => (p.1, (s₁, p.2))) (CompTree.liftQueryRight (runState c s₂)) := by
  induction c generalizing s₂ with
  | ret a => rfl
  | abort => rfl
  | sample d f ih => exact congrArg (CompTree.sample d) (funext fun x => ih x s₂)
  | get f ih => exact ih s₂ s₂
  | put s₂' next ih => exact ih s₂'
  | query op x f ih => exact congrArg (CompTree.query (Sum.inr op) x) (funext fun r => ih r s₂)
  | tick a next ih => exact congrArg (CompTree.tick a) (ih s₂)

private theorem runState_interpComp {I M : ProofOven.Kernel.Interface} {S₁ α : Type}
    (Q : ProofOven.Kernel.StatePkg I M) (c : ProofOven.Kernel.GradedComp M S₁ α)
    (s₁ : S₁) (sq : Q.State) :
    runState (ProofOven.Kernel.StatePkg.interpComp Q c) (s₁, sq) =
    interpTree Q (runState c s₁) sq := by
  induction c generalizing s₁ sq with
  | ret a => rfl
  | abort => rfl
  | sample d f ih => exact congrArg (CompTree.sample d) (funext fun x => ih x s₁ sq)
  | get f ih => exact ih s₁ s₁ sq
  | put s₁' next ih => exact ih s₁' sq
  | query op x f ih =>
      simp only [ProofOven.Kernel.StatePkg.interpComp, runState, interpTree]
      rw [runState_bind, runState_liftStateRight, CompTree.bind_map]
      congr 1
      funext p
      exact ih p.1 s₁ p.2
  | tick a next ih => exact congrArg (CompTree.tick a) (ih s₁ sq)

private theorem interpTree_bind {I M : ProofOven.Kernel.Interface} {S₁ S₂ α β : Type}
    (R : ProofOven.Kernel.StatePkg I M)
    (u : CompTree M (β × S₁)) (k : β × S₁ → CompTree M (α × S₂)) (sr : R.State) :
    interpTree R (CompTree.bind u k) sr =
    CompTree.bind (interpTree R u sr) (fun p => interpTree R (k (p.1, p.2.1)) p.2.2) := by
  induction u generalizing sr with
  | ret p => cases p; rfl
  | abort => rfl
  | sample d f ih => exact congrArg (CompTree.sample d) (funext fun x => ih x sr)
  | query op x f ih =>
      simp only [CompTree.bind, interpTree]
      rw [CompTree.bind_assoc]
      congr 1
      funext p
      exact ih p.1 p.2
  | tick a next ih => exact congrArg (CompTree.tick a) (ih sr)

/-- Full state-bisimulation equivalence on `ProofOven.Kernel.StatePkg` (matching Hopscotch Fig. 8).
    Requires a bijection between private state spaces preserving `init` AND full handler
    commutation: for every operation `op`, input `x`, and state `s`, running `P.handler op x`
    from `s` and pushing the final state through `toState` equals running `Q.handler op x`
    from `toState s` (preserving output, next state, samples, queries, cost ticks, and aborts). -/
structure PkgEquiv {I E : ProofOven.Kernel.Interface}
    (P Q : ProofOven.Kernel.StatePkg I E) where
  toState     : P.State → Q.State
  invState    : Q.State → P.State
  leftInv     : ∀ s, invState (toState s) = s
  rightInv    : ∀ s, toState (invState s) = s
  initEq      : toState P.init = Q.init
  handlerComm : ∀ (op : E.Op) (x : E.Dom op) (s : P.State),
    CompTree.map (fun p => (p.1, toState p.2)) (runState (P.handler op x) s) =
    runState (Q.handler op x) (toState s)

/-- Identity package for interface `I` (passes every query straight through). -/
def idPkg (I : ProofOven.Kernel.Interface) : ProofOven.Kernel.StatePkg I I where
  State   := Unit
  init    := ()
  handler := fun op x => .query op x (fun r => .ret r)

-- ════════════════════════════════════════════════════════════════════════════
-- STRATUM 1: Algebraic / Bitwise / Group (20 theorems)
-- ════════════════════════════════════════════════════════════════════════════

theorem rw_xor_comm_sound {n : Nat} (a b : BitVec n) :
    a ^^^ b = b ^^^ a :=
  BitVec.xor_comm a b

theorem rw_xor_assoc_sound {n : Nat} (a b c : BitVec n) :
    (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) :=
  BitVec.xor_assoc a b c

theorem rw_xor_zero_right_sound {n : Nat} (a : BitVec n) :
    a ^^^ (0#n) = a :=
  BitVec.xor_zero

theorem rw_xor_zero_left_sound {n : Nat} (a : BitVec n) :
    (0#n) ^^^ a = a :=
  BitVec.zero_xor

theorem rw_xor_self_sound {n : Nat} (a : BitVec n) :
    a ^^^ a = 0#n :=
  BitVec.xor_self

theorem rw_xor_cancel_right_sound {n : Nat} (a b : BitVec n) :
    (a ^^^ b) ^^^ b = a := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem rw_add_comm_sound {q : Nat} (a b : ZModN q) :
    ZModN.add a b = ZModN.add b a :=
  ZModN.add_comm a b

theorem rw_add_assoc_sound {q : Nat} (a b c : ZModN q) :
    ZModN.add (ZModN.add a b) c = ZModN.add a (ZModN.add b c) :=
  ZModN.add_assoc a b c

theorem rw_add_zero_right_sound {q : Nat} (hq : 0 < q) (a : ZModN q) :
    ZModN.add a (ZModN.zero q hq) = a :=
  ZModN.add_zero_right hq a

theorem rw_sub_self_sound {q : Nat} (hq : 0 < q) (a : ZModN q) :
    ZModN.sub a a = ZModN.zero q hq :=
  ZModN.sub_self hq a

theorem rw_mul_comm_sound {q : Nat} (a b : ZModN q) :
    ZModN.mul a b = ZModN.mul b a :=
  ZModN.mul_comm a b

theorem rw_mul_assoc_sound {q : Nat} (a b c : ZModN q) :
    ZModN.mul (ZModN.mul a b) c = ZModN.mul a (ZModN.mul b c) :=
  ZModN.mul_assoc a b c

theorem rw_mul_one_right_sound {q : Nat} (hq : 0 < q) (a : ZModN q) :
    ZModN.mul a (ZModN.one q hq) = a :=
  ZModN.mul_one_right hq a

theorem rw_gmul_comm_sound {G : Type} {q : Nat} (grp : CommCryptoGroup G q) (a b : G) :
    grp.mul a b = grp.mul b a :=
  grp.mul_comm a b

theorem rw_gmul_assoc_sound {G : Type} {q : Nat} (grp : CommCryptoGroup G q) (a b c : G) :
    grp.mul (grp.mul a b) c = grp.mul a (grp.mul b c) :=
  grp.mul_assoc a b c

theorem rw_gmul_id_right_sound {G : Type} {q : Nat} (grp : CommCryptoGroup G q) (a : G) :
    grp.mul a grp.id = a :=
  grp.mul_id a

theorem rw_gmul_inv_right_sound {G : Type} {q : Nat} (grp : CommCryptoGroup G q) (a : G) :
    grp.mul a (grp.inv a) = grp.id :=
  grp.mul_inv a

theorem rw_gexp_add_sound {G : Type} {q : Nat} (grp : CommCryptoGroup G q)
    (g : G) (a b : ZModN q) :
    grp.mul (grp.gexp g a) (grp.gexp g b) = grp.gexp g (ZModN.add a b) :=
  grp.gexp_add g a b

theorem rw_gexp_mul_sound {G : Type} {q : Nat} (grp : CommCryptoGroup G q)
    (g : G) (a b : ZModN q) :
    grp.gexp (grp.gexp g a) b = grp.gexp g (ZModN.mul a b) :=
  grp.gexp_mul g a b

theorem rw_gexp_zero_sound {G : Type} {q : Nat} (grp : CommCryptoGroup G q) (g : G) :
    grp.gexp g (ZModN.zero q grp.hq) = grp.id :=
  grp.gexp_zero g

-- ════════════════════════════════════════════════════════════════════════════
-- STRATUM 2: Guarded Distributional / IT Masking (6 theorems)
-- Side-condition `k ∉ free_vars(m)` is enforced structurally by `m` not taking `k`.
-- ════════════════════════════════════════════════════════════════════════════

theorem rw_otp_mask_elim_sound {n : Nat} (m : BitVec n) :
    SameUniformDist (allBitVecs n) (fun k => k ^^^ m) id := by
  refine uniform_bijection_preserves_dist (allBitVecs n) (fun k => k ^^^ m) (fun k => k ^^^ m)
    ?_ ?_ ?_ ?_ (allBitVecs_nodup n)
  · intro x; exact rw_xor_cancel_right_sound x m
  · intro x; exact rw_xor_cancel_right_sound x m
  · intro x _; exact mem_allBitVecs (x ^^^ m)
  · intro x _; exact mem_allBitVecs (x ^^^ m)

theorem rw_add_mask_elim_sound {q : Nat} (hq : 0 < q) (m : ZModN q) :
    SameUniformDist (allZMod q) (fun k => ZModN.add k m) id := by
  refine uniform_bijection_preserves_dist
    (allZMod q)
    (fun k => ZModN.add k m)
    (fun k => ZModN.add k (ZModN.neg m))
    ?_ ?_ ?_ ?_ (allZMod_nodup q)
  · intro x
    dsimp only
    rw [ZModN.add_assoc, ZModN.neg_add_left hq m, ZModN.add_zero_right hq x]
  · intro x
    dsimp only
    rw [ZModN.add_assoc, ZModN.add_neg_right hq m, ZModN.add_zero_right hq x]
  · intro x _; exact mem_allZMod _
  · intro x _; exact mem_allZMod _

theorem rw_gexp_blind_sound {G : Type} [DecidableEq G] {q : Nat}
    (grp : CommCryptoGroup G q) (g : G) (x : ZModN q) :
    SameUniformDist (allZMod q) (fun r => grp.gexp g (ZModN.add r x)) (fun r => grp.gexp g r) := by
  refine uniform_bijection_postcomp
    (allZMod q)
    (fun r => ZModN.add r x)
    (fun r => ZModN.add r (ZModN.neg x))
    (fun r => grp.gexp g r)
    ?_ ?_ ?_ ?_ (allZMod_nodup q)
  · intro r
    dsimp only
    rw [ZModN.add_assoc, ZModN.neg_add_left grp.hq x, ZModN.add_zero_right grp.hq r]
  · intro r
    dsimp only
    rw [ZModN.add_assoc, ZModN.add_neg_right grp.hq x, ZModN.add_zero_right grp.hq r]
  · intro r _; exact mem_allZMod _
  · intro r _; exact mem_allZMod _

theorem rw_dead_sample_elim_sound {n : Nat} {β : Type} [DecidableEq β] (body : β) :
    ∀ y : β, uniformWeight (allBitVecs n) (fun _ => body) y =
      pointWeight (allBitVecs n).length body y := by
  intro y
  unfold uniformWeight pointWeight
  by_cases h : body = y
  · simp [h, List.countP_eq_length]
  · simp [h]

theorem rw_dead_sample_elim_zq_sound {q : Nat} {β : Type} [DecidableEq β] (body : β) :
    ∀ y : β, uniformWeight (allZMod q) (fun _ => body) y =
      pointWeight (allZMod q).length body y := by
  intro y
  unfold uniformWeight pointWeight
  by_cases h : body = y
  · simp [h, List.countP_eq_length]
  · simp [h]

theorem rw_sample_commute_sound {α β γ : Type} [DecidableEq γ]
    (xs : List α) (ys : List β) (body : α → β → γ) (z : γ) :
    doubleCount xs ys body z = doubleCount ys xs (fun b a => body a b) z := by
  unfold doubleCount
  exact list_sum_map_swap xs ys (fun a b => if body a b = z then 1 else 0)

-- ════════════════════════════════════════════════════════════════════════════
-- STRATUM 3: Guarded Oracle / ROM (3 theorems)
-- ════════════════════════════════════════════════════════════════════════════

theorem rw_ro_lazy_eager_sound {Tag Dom Cod : Type} [DecidableEq Tag] [DecidableEq Dom]
    (table : Tag → Dom → Cod) (qs : List (TaggedQuery Tag Dom)) :
    evalEagerRO table qs = evalLazyRO table qs := by
  symm
  exact evalLazyROAux_eq_eager table [] (by intro p hp; cases hp) qs

theorem rw_ro_presample_sound {Tag Dom Cod : Type} [DecidableEq Tag] [DecidableEq Dom]
    (table : Tag → Dom → Cod) (qs : List (TaggedQuery Tag Dom)) :
    evalLazyRO table qs = evalPresampleRO (fun q => table q.tag q.arg) qs := by
  rfl

theorem rw_ro_domain_split_sound {Tag Dom Cod : Type} [DecidableEq Tag] [DecidableEq Dom]
    (f : Tag → Dom → Cod) (t₁ t₂ : Tag) (hdist : t₁ ≠ t₂)
    (x : Dom) (v : Cod) :
    (splitOraclePair (updateOracle f t₁ x v) t₁ t₂).2 = (splitOraclePair f t₁ t₂).2 ∧
    (splitOraclePair (updateOracle f t₂ x v) t₁ t₂).1 = (splitOraclePair f t₁ t₂).1 := by
  constructor
  · funext y
    simp [splitOraclePair, updateOracle, Ne.symm hdist]
  · funext y
    simp [splitOraclePair, updateOracle, hdist]

-- ════════════════════════════════════════════════════════════════════════════
-- STRATUM 4: SSP Package Composition (4 theorems on `ProofOven.Kernel.StatePkg`)
-- Full handler commutation proofs (matching Hopscotch Fig. 8).
-- ════════════════════════════════════════════════════════════════════════════

private theorem interpTree_assoc_helper {I M₁ M₂ : ProofOven.Kernel.Interface} {S₁ α : Type}
    (Q : ProofOven.Kernel.StatePkg M₁ M₂)
    (R : ProofOven.Kernel.StatePkg I M₁)
    (t : CompTree M₂ (α × S₁)) (sq : Q.State) (sr : R.State) :
    CompTree.map (fun p => (p.1, (p.2.1.1, (p.2.1.2, p.2.2))))
      (interpTree R (interpTree Q t sq) sr) =
    interpTree (ProofOven.Kernel.StatePkg.comp Q R) t (sq, sr) := by
  induction t generalizing sq sr with
  | ret p => cases p; rfl
  | abort => rfl
  | sample d f ih => exact congrArg (CompTree.sample d) (funext fun x => ih x sq sr)
  | query op x f ih =>
      simp only [interpTree]
      rw [interpTree_bind, CompTree.map_bind]
      simp only [ProofOven.Kernel.StatePkg.comp]
      rw [runState_interpComp]
      congr 1
      funext p
      exact ih p.1 p.2.1 p.2.2
  | tick a next ih => exact congrArg (CompTree.tick a) (ih sq sr)

theorem rw_ssp_comp_assoc_sound {I M₁ M₂ E : ProofOven.Kernel.Interface}
    (P : ProofOven.Kernel.StatePkg M₂ E)
    (Q : ProofOven.Kernel.StatePkg M₁ M₂)
    (R : ProofOven.Kernel.StatePkg I M₁) :
    Nonempty (PkgEquiv
      (ProofOven.Kernel.StatePkg.comp (ProofOven.Kernel.StatePkg.comp P Q) R)
      (ProofOven.Kernel.StatePkg.comp P (ProofOven.Kernel.StatePkg.comp Q R))) :=
  ⟨{
    toState     := fun ((sp, sq), sr) => (sp, (sq, sr))
    invState    := fun (sp, (sq, sr)) => ((sp, sq), sr)
    leftInv     := fun ((_, _), _) => rfl
    rightInv    := fun (_, (_, _)) => rfl
    initEq      := rfl
    handlerComm := fun op x ((sp, sq), sr) => by
      simp only [ProofOven.Kernel.StatePkg.comp]
      rw [runState_interpComp, runState_interpComp, runState_interpComp]
      exact interpTree_assoc_helper Q R (runState (P.handler op x) sp) sq sr
  }⟩

theorem rw_ssp_comp_id_left_sound {I E : ProofOven.Kernel.Interface}
    (P : ProofOven.Kernel.StatePkg I E) :
    Nonempty (PkgEquiv (ProofOven.Kernel.StatePkg.comp (idPkg E) P) P) :=
  ⟨{
    toState     := fun ((), sp) => sp
    invState    := fun sp => ((), sp)
    leftInv     := fun ((), _) => rfl
    rightInv    := fun _ => rfl
    initEq      := rfl
    handlerComm := fun op x ((), sp) => by
      simp only [ProofOven.Kernel.StatePkg.comp, idPkg]
      rw [runState_interpComp]
      simp only [runState, interpTree]
      rw [CompTree.bind_ret_map, CompTree.map_comp]
      exact CompTree.map_id (runState (P.handler op x) sp)
  }⟩

private theorem interpTree_idRight_helper {I : ProofOven.Kernel.Interface} {S₁ α : Type}
    (t : CompTree I (α × S₁)) :
    CompTree.map (fun p => (p.1, p.2.1)) (interpTree (idPkg I) t ()) = t := by
  induction t with
  | ret p => cases p; rfl
  | abort => rfl
  | sample d f ih => exact congrArg (CompTree.sample d) (funext ih)
  | query op x f ih =>
      simp only [interpTree, idPkg, runState, CompTree.bind, CompTree.map]
      exact congrArg (CompTree.query op x) (funext ih)
  | tick a next ih => exact congrArg (CompTree.tick a) ih

theorem rw_ssp_comp_id_right_sound {I E : ProofOven.Kernel.Interface}
    (P : ProofOven.Kernel.StatePkg I E) :
    Nonempty (PkgEquiv (ProofOven.Kernel.StatePkg.comp P (idPkg I)) P) :=
  ⟨{
    toState     := fun (sp, ()) => sp
    invState    := fun sp => (sp, ())
    leftInv     := fun (_, ()) => rfl
    rightInv    := fun _ => rfl
    initEq      := rfl
    handlerComm := fun op x (sp, ()) => by
      simp only [ProofOven.Kernel.StatePkg.comp]
      rw [runState_interpComp]
      exact interpTree_idRight_helper (runState (P.handler op x) sp)
  }⟩

theorem rw_ssp_par_comm_sound {I₁ I₂ E₁ E₂ : ProofOven.Kernel.Interface}
    (P : ProofOven.Kernel.StatePkg I₁ E₁)
    (Q : ProofOven.Kernel.StatePkg I₂ E₂) :
    ∃ (toState : (ProofOven.Kernel.StatePkg.par P Q).State →
                 (ProofOven.Kernel.StatePkg.par Q P).State)
      (invState : (ProofOven.Kernel.StatePkg.par Q P).State →
                  (ProofOven.Kernel.StatePkg.par P Q).State),
      (∀ s, invState (toState s) = s) ∧
      (∀ s, toState (invState s) = s) ∧
      toState (ProofOven.Kernel.StatePkg.par P Q).init =
        (ProofOven.Kernel.StatePkg.par Q P).init ∧
      (∀ (op₁ : E₁.Op) (x₁ : E₁.Dom op₁) (s : (ProofOven.Kernel.StatePkg.par P Q).State),
        CompTree.map (fun p => (p.1, toState p.2))
          (CompTree.swapSum (runState ((ProofOven.Kernel.StatePkg.par P Q).handler (Sum.inl op₁) x₁) s)) =
        runState ((ProofOven.Kernel.StatePkg.par Q P).handler (Sum.inr op₁) x₁) (toState s)) ∧
      (∀ (op₂ : E₂.Op) (x₂ : E₂.Dom op₂) (s : (ProofOven.Kernel.StatePkg.par P Q).State),
        CompTree.map (fun p => (p.1, toState p.2))
          (CompTree.swapSum (runState ((ProofOven.Kernel.StatePkg.par P Q).handler (Sum.inr op₂) x₂) s)) =
        runState ((ProofOven.Kernel.StatePkg.par Q P).handler (Sum.inl op₂) x₂) (toState s)) :=
  ⟨fun (sp, sq) => (sq, sp),
   fun (sq, sp) => (sp, sq),
   fun (_, _) => rfl,
   fun (_, _) => rfl,
   rfl,
   fun op₁ x₁ (sp, sq) => by
     simp only [ProofOven.Kernel.StatePkg.par]
     rw [runState_liftParLeft, runState_liftParRight,
         CompTree.swapSum_map, CompTree.map_comp, CompTree.swapSum_liftQueryLeft]
     rfl,
   fun op₂ x₂ (sp, sq) => by
     simp only [ProofOven.Kernel.StatePkg.par]
     rw [runState_liftParRight, runState_liftParLeft,
         CompTree.swapSum_map, CompTree.map_comp, CompTree.swapSum_liftQueryRight]
     rfl⟩

-- ════════════════════════════════════════════════════════════════════════════
-- PHASE 4A EXPANSION: 32 New Verified Rewrite Rules (33 -> 65)
-- ════════════════════════════════════════════════════════════════════════════

/-- Group with identity exponentiation law `g^1 = g`. -/
structure ExpOneGroup (G : Type) (q : Nat) extends CommCryptoGroup G q where
  gexp_one : ∀ g : G, gexp g (ZModN.one q hq) = g

/-- Bilinear pairing `e : G₁ × G₂ → GT` over groups of order `q`. -/
structure BilinearPairing (G₁ G₂ GT : Type) (q : Nat) where
  grp1        : CommCryptoGroup G₁ q
  grp2        : CommCryptoGroup G₂ q
  grpT        : CommCryptoGroup GT q
  pair        : G₁ → G₂ → GT
  bilin_left  : ∀ (g₁ : G₁) (g₂ : G₂) (a : ZModN q),
    pair (grp1.gexp g₁ a) g₂ = grpT.gexp (pair g₁ g₂) a
  bilin_right : ∀ (g₁ : G₁) (g₂ : G₂) (b : ZModN q),
    pair g₁ (grp2.gexp g₂ b) = grpT.gexp (pair g₁ g₂) b

/-- Trapdoor permutation family `(eval, invert)` with key-pair relation. -/
structure TrapdoorPerm (PK TD X : Type) where
  keyPair     : PK → TD → Prop
  eval        : PK → X → X
  invert      : TD → X → X
  eval_invert : ∀ pk td x, keyPair pk td → invert td (eval pk x) = x
  invert_eval : ∀ pk td y, keyPair pk td → eval pk (invert td y) = y

/-- Invertible Number-Theoretic Transform pair `(ntt, intt)` on ring `R`. -/
structure NttTransform (R : Type) where
  ntt      : R → R
  intt     : R → R
  intt_ntt : ∀ x, intt (ntt x) = x
  ntt_intt : ∀ x, ntt (intt x) = x

/-- Additively homomorphic Paillier cryptosystem over `Z_N`. -/
structure PaillierScheme (SK CT : Type) (N : Nat) where
  ctMul   : CT → CT → CT
  dec     : SK → CT → ZModN N
  add_hom : ∀ sk c₁ c₂, dec sk (ctMul c₁ c₂) = ZModN.add (dec sk c₁) (dec sk c₂)

/-- XOR-homomorphic Goldwasser-Micali cryptosystem over `BitVec n`. -/
structure GoldwasserMicaliScheme (SK CT : Type) (n : Nat) where
  ctMul   : CT → CT → CT
  dec     : SK → CT → BitVec n
  xor_hom : ∀ sk c₁ c₂, dec sk (ctMul c₁ c₂) = dec sk c₁ ^^^ dec sk c₂

/-- Multiplicatively homomorphic ElGamal cryptosystem over group `M`. -/
structure ElGamalScheme (SK CT M : Type) (q : Nat) where
  grpM    : CommCryptoGroup M q
  ctMul   : CT → CT → CT
  dec     : SK → CT → M
  mul_hom : ∀ sk c₁ c₂, dec sk (ctMul c₁ c₂) = grpM.mul (dec sk c₁) (dec sk c₂)

/-- Authenticated Encryption with Associated Data (AEAD) correctness interface. -/
structure AeadScheme (K N AD M CT : Type) where
  enc       : K → N → AD → M → CT
  dec       : K → N → AD → CT → Option M
  roundtrip : ∀ k n ad m, dec k n ad (enc k n ad m) = some m

/-- Key Encapsulation Mechanism (KEM) correctness interface. -/
structure KemScheme (PK SK R CT SS : Type) where
  keyPair   : PK → SK → Prop
  encaps    : PK → R → CT × SS
  decaps    : SK → CT → Option SS
  roundtrip : ∀ pk sk r, keyPair pk sk → decaps sk (encaps pk r).1 = some (encaps pk r).2

-- ── Phase 4A Stratum 1: BitVec / XOR / Masking / ARX (8 theorems) ──────────

theorem rw_bv_and_idemp_sound {n : Nat} (x : BitVec n) :
    x &&& x = x :=
  BitVec.and_self

theorem rw_bv_or_idemp_sound {n : Nat} (x : BitVec n) :
    x ||| x = x :=
  BitVec.or_self

theorem rw_bv_and_zero_sound {n : Nat} (x : BitVec n) :
    x &&& (0#n) = 0#n :=
  BitVec.and_zero

theorem rw_bv_or_zero_sound {n : Nat} (x : BitVec n) :
    x ||| (0#n) = x :=
  BitVec.or_zero

theorem rw_bv_xor_cancel_right_sound {n : Nat} (x y : BitVec n) :
    (x ^^^ y) ^^^ y = x := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem rw_bv_xor_cancel_left_sound {n : Nat} (y x : BitVec n) :
    y ^^^ (y ^^^ x) = x := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem rw_bv_rotl_rotr_inv_sound {n : Nat} (x : BitVec n) (k : Nat) :
    (x.rotateLeft k).rotateRight k = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have hk : k % n < n := Nat.mod_lt k hn
  rw [BitVec.getLsbD_rotateRight]
  by_cases h1 : i < n - k % n
  · simp only [h1, decide_true, cond_true, BitVec.getLsbD_rotateLeft]
    have h2 : ¬ (k % n + i < k % n) := by omega
    have h3 : k % n + i < n := by omega
    have h4 : k % n + i - k % n = i := by omega
    simp [h2, h3, h4]
  · simp only [h1, decide_false, cond_false, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_rotateLeft]
    have h2 : i - (n - k % n) < k % n := by omega
    have h3 : n - k % n + (i - (n - k % n)) = i := by omega
    simp [h2, h3]

theorem rw_bv_not_inv_sound {n : Nat} (x : BitVec n) :
    ~~~(~~~x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

-- ── Phase 4A Stratum 2: Modular Arithmetic, Group & Pairing (12 theorems) ──

theorem rw_mod_add_zero_sound {q : Nat} (hq : 0 < q) (a : ZModN q) :
    ZModN.add (ZModN.zero q hq) a = a := by
  rw [ZModN.add_comm]
  exact ZModN.add_zero_right hq a

theorem rw_mod_mul_one_sound {q : Nat} (hq : 0 < q) (a : ZModN q) :
    ZModN.mul (ZModN.one q hq) a = a := by
  rw [ZModN.mul_comm]
  exact ZModN.mul_one_right hq a

theorem rw_mod_mul_zero_sound {q : Nat} (hq : 0 < q) (a : ZModN q) :
    ZModN.mul a (ZModN.zero q hq) = ZModN.zero q hq := by
  apply Fin.ext
  simp [ZModN.mul, ZModN.zero]

theorem rw_mod_neg_inv_sound {q : Nat} (a : ZModN q) :
    ZModN.neg (ZModN.neg a) = a := by
  apply Fin.ext
  simp only [ZModN.neg]
  by_cases ha : a.val = 0
  · simp [ha]
  · have hpos : 0 < a.val := Nat.pos_of_ne_zero ha
    have hlt1 : q - a.val < q := Nat.sub_lt (Nat.lt_trans hpos a.isLt) hpos
    rw [Nat.mod_eq_of_lt hlt1]
    have hsub : q - (q - a.val) = a.val := Nat.sub_sub_self (Nat.le_of_lt a.isLt)
    rw [hsub, Nat.mod_eq_of_lt a.isLt]

theorem rw_mod_sub_self_sound {q : Nat} (hq : 0 < q) (a : ZModN q) :
    ZModN.sub a a = ZModN.zero q hq :=
  ZModN.sub_self hq a

theorem rw_mod_sub_cancel_sound {q : Nat} (a b : ZModN q) :
    ZModN.sub (ZModN.add a b) b = a := by
  apply Fin.ext
  simp only [ZModN.sub, ZModN.add]
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt b.isLt),
      Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

theorem rw_grp_inv_inv_sound {G : Type} {q : Nat} (grp : CommCryptoGroup G q) (a : G) :
    grp.inv (grp.inv a) = a := by
  calc grp.inv (grp.inv a)
      = grp.mul (grp.inv (grp.inv a)) grp.id := (grp.mul_id _).symm
    _ = grp.mul (grp.inv (grp.inv a)) (grp.mul (grp.inv a) a) := by
        rw [grp.mul_comm (grp.inv a) a, grp.mul_inv]
    _ = grp.mul (grp.mul (grp.inv (grp.inv a)) (grp.inv a)) a := (grp.mul_assoc _ _ _).symm
    _ = grp.mul (grp.mul (grp.inv a) (grp.inv (grp.inv a))) a := by
        rw [grp.mul_comm (grp.inv (grp.inv a)) (grp.inv a)]
    _ = grp.mul grp.id a := by rw [grp.mul_inv]
    _ = grp.mul a grp.id := grp.mul_comm _ _
    _ = a := grp.mul_id a

theorem rw_grp_mul_inv_self_sound {G : Type} {q : Nat} (grp : CommCryptoGroup G q) (a : G) :
    grp.mul (grp.inv a) a = grp.id := by
  rw [grp.mul_comm, grp.mul_inv]

theorem rw_grp_exp_zero_sound {G : Type} {q : Nat} (grp : CommCryptoGroup G q) (g : G) :
    grp.gexp g (ZModN.zero q grp.hq) = grp.id :=
  grp.gexp_zero g

theorem rw_grp_exp_one_sound {G : Type} {q : Nat} (grp : ExpOneGroup G q) (g : G) :
    grp.gexp g (ZModN.one q grp.hq) = g :=
  grp.gexp_one g

theorem rw_pairing_bilin_left_sound {G₁ G₂ GT : Type} {q : Nat}
    (bp : BilinearPairing G₁ G₂ GT q) (g₁ : G₁) (g₂ : G₂) (a : ZModN q) :
    bp.pair (bp.grp1.gexp g₁ a) g₂ = bp.grpT.gexp (bp.pair g₁ g₂) a :=
  bp.bilin_left g₁ g₂ a

theorem rw_pairing_bilin_right_sound {G₁ G₂ GT : Type} {q : Nat}
    (bp : BilinearPairing G₁ G₂ GT q) (g₁ : G₁) (g₂ : G₂) (b : ZModN q) :
    bp.pair g₁ (bp.grp2.gexp g₂ b) = bp.grpT.gexp (bp.pair g₁ g₂) b :=
  bp.bilin_right g₁ g₂ b

-- ── Phase 4A Stratum 3: TDP, NTT, Homomorphic & General Sampling (8 theorems) ──

theorem rw_tdp_eval_invert_sound {PK TD X : Type}
    (tdp : TrapdoorPerm PK TD X) (pk : PK) (td : TD) (x : X)
    (hkp : tdp.keyPair pk td) :
    tdp.invert td (tdp.eval pk x) = x :=
  tdp.eval_invert pk td x hkp

theorem rw_tdp_invert_eval_sound {PK TD X : Type}
    (tdp : TrapdoorPerm PK TD X) (pk : PK) (td : TD) (y : X)
    (hkp : tdp.keyPair pk td) :
    tdp.eval pk (tdp.invert td y) = y :=
  tdp.invert_eval pk td y hkp

theorem rw_ntt_intt_inv_sound {R : Type} (nt : NttTransform R) (x : R) :
    nt.intt (nt.ntt x) = x :=
  nt.intt_ntt x

theorem rw_intt_ntt_inv_sound {R : Type} (nt : NttTransform R) (x : R) :
    nt.ntt (nt.intt x) = x :=
  nt.ntt_intt x

theorem rw_paillier_add_hom_sound {SK CT : Type} {N : Nat}
    (P : PaillierScheme SK CT N) (sk : SK) (c₁ c₂ : CT) :
    P.dec sk (P.ctMul c₁ c₂) = ZModN.add (P.dec sk c₁) (P.dec sk c₂) :=
  P.add_hom sk c₁ c₂

theorem rw_gm_xor_hom_sound {SK CT : Type} {n : Nat}
    (GM : GoldwasserMicaliScheme SK CT n) (sk : SK) (c₁ c₂ : CT) :
    GM.dec sk (GM.ctMul c₁ c₂) = GM.dec sk c₁ ^^^ GM.dec sk c₂ :=
  GM.xor_hom sk c₁ c₂

theorem rw_elgamal_mul_hom_sound {SK CT M : Type} {q : Nat}
    (EG : ElGamalScheme SK CT M q) (sk : SK) (c₁ c₂ : CT) :
    EG.dec sk (EG.ctMul c₁ c₂) = EG.grpM.mul (EG.dec sk c₁) (EG.dec sk c₂) :=
  EG.mul_hom sk c₁ c₂

theorem rw_sample_unused_elim_sound {α β : Type} [DecidableEq β]
    (xs : List α) (body : β) :
    ∀ y : β, uniformWeight xs (fun _ => body) y = pointWeight xs.length body y := by
  intro y
  unfold uniformWeight pointWeight
  by_cases h : body = y
  · simp [h, List.countP_eq_length]
  · simp [h]

-- ── Phase 4A Stratum 4: Stateful RO / AEAD / KEM / Package Seq (4 theorems) ──

theorem rw_ro_consistent_repeat_sound {Tag Dom Cod : Type} [DecidableEq Tag] [DecidableEq Dom]
    (table : Tag → Dom → Cod) (q : TaggedQuery Tag Dom) (rest : List (TaggedQuery Tag Dom)) :
    evalLazyRO table (q :: q :: rest) = table q.tag q.arg :: evalLazyRO table (q :: rest) := by
  rw [← rw_ro_lazy_eager_sound, ← rw_ro_lazy_eager_sound]
  rfl

theorem rw_aead_enc_dec_roundtrip_sound {K N AD M CT : Type}
    (A : AeadScheme K N AD M CT) (k : K) (n : N) (ad : AD) (m : M) :
    A.dec k n ad (A.enc k n ad m) = some m :=
  A.roundtrip k n ad m

theorem rw_kem_encaps_decaps_roundtrip_sound {PK SK R CT SS : Type}
    (K : KemScheme PK SK R CT SS) (pk : PK) (sk : SK) (r : R)
    (hkp : K.keyPair pk sk) :
    K.decaps sk (K.encaps pk r).1 = some (K.encaps pk r).2 :=
  K.roundtrip pk sk r hkp

theorem rw_pkg_seq_assoc_sound {I M₁ M₂ E : ProofOven.Kernel.Interface}
    (P : ProofOven.Kernel.StatePkg M₂ E)
    (Q : ProofOven.Kernel.StatePkg M₁ M₂)
    (R : ProofOven.Kernel.StatePkg I M₁) :
    Nonempty (PkgEquiv
      (ProofOven.Kernel.StatePkg.comp (ProofOven.Kernel.StatePkg.comp P Q) R)
      (ProofOven.Kernel.StatePkg.comp P (ProofOven.Kernel.StatePkg.comp Q R))) :=
  rw_ssp_comp_assoc_sound P Q R

-- ════════════════════════════════════════════════════════════════════════════
-- PHASE 4B EXPANSION: 55 New Verified Rewrite Rules (65 -> 120)
-- ════════════════════════════════════════════════════════════════════════════

/-- Abelian group where exponentiation distributes over group multiplication `(g · h)^a = g^a · h^a`. -/
structure ExpDistGroup (G : Type) (q : Nat) extends CommCryptoGroup G q where
  gexp_mul_dist : ∀ (g h : G) (a : ZModN q), gexp (mul g h) a = mul (gexp g a) (gexp h a)

/-- Full bilinear pairing `e : G₁ × G₂ → GT` with multiplicativity in both arguments. -/
structure BilinearPairingFull (G₁ G₂ GT : Type) (q : Nat) extends BilinearPairing G₁ G₂ GT q where
  mul_left  : ∀ (g₁ g₂ : G₁) (h : G₂), pair (grp1.mul g₁ g₂) h = grpT.mul (pair g₁ h) (pair g₂ h)
  mul_right : ∀ (g : G₁) (h₁ h₂ : G₂), pair g (grp2.mul h₁ h₂) = grpT.mul (pair g h₁) (pair g h₂)

/-- Pedersen commitment scheme `Com(m, r) = g^m · h^r` over `CommCryptoGroup G q`. -/
structure PedersenScheme (G : Type) (q : Nat) where
  grp : CommCryptoGroup G q
  g   : G
  h   : G

def PedersenScheme.commit {G : Type} {q : Nat} (pc : PedersenScheme G q)
    (m r : ZModN q) : G :=
  pc.grp.mul (pc.grp.gexp pc.g m) (pc.grp.gexp pc.h r)

/-- Additive (linear) NTT transform over `ZModN q`. -/
structure LinearNttTransform (q : Nat) extends NttTransform (ZModN q) where
  hq      : 0 < q
  add_hom : ∀ a b : ZModN q, ntt (ZModN.add a b) = ZModN.add (ntt a) (ntt b)

/-- Re-randomizable Paillier cryptosystem preserving decryption under fresh randomness. -/
structure RerandPaillierScheme (PK SK CT R : Type) (N : Nat) extends PaillierScheme SK CT N where
  keyPair    : PK → SK → Prop
  rerand     : PK → CT → R → CT
  rerand_dec : ∀ pk sk c r, keyPair pk sk → dec sk (rerand pk c r) = dec sk c

/-- Re-randomizable ElGamal cryptosystem preserving decryption under fresh randomness. -/
structure RerandElGamalScheme (PK SK CT M R : Type) (q : Nat) extends ElGamalScheme SK CT M q where
  keyPair    : PK → SK → Prop
  rerand     : PK → CT → R → CT
  rerand_dec : ∀ pk sk c r, keyPair pk sk → dec sk (rerand pk c r) = dec sk c

/-- Re-randomizable Goldwasser-Micali cryptosystem preserving decryption under fresh randomness. -/
structure RerandGmScheme (PK SK CT R : Type) (n : Nat) extends GoldwasserMicaliScheme SK CT n where
  keyPair    : PK → SK → Prop
  rerand     : PK → CT → R → CT
  rerand_dec : ∀ pk sk c r, keyPair pk sk → dec sk (rerand pk c r) = dec sk c

/-- Concrete Goldreich-Levin hardcore inner product bit `<x, r> mod 2` on `BitVec n`. -/
def glInnerProdAux {n : Nat} (x r : BitVec n) : Nat → Bool
  | 0     => false
  | k + 1 => xor (glInnerProdAux x r k) (x.getLsbD k && r.getLsbD k)

def glInnerProd {n : Nat} (x r : BitVec n) : Bool :=
  glInnerProdAux x r n

/-- AEAD scheme with strict associated-data authentication (AAD mismatch rejects with `none`). -/
structure StrictAeadScheme (K N AD M CT : Type) extends AeadScheme K N AD M CT where
  aad_mismatch : ∀ k n ad₁ ad₂ m, ad₁ ≠ ad₂ → dec k n ad₂ (enc k n ad₁ m) = none

/-- FO-KEM implicit rejection oracle whose output is bijective in the uniform rejection key `s`. -/
structure ImplicitRejectKem (CT : Type) (n : Nat) where
  rejectFn  : BitVec n → CT → BitVec n
  rejectInv : BitVec n → CT → BitVec n
  left_inv  : ∀ s ct, rejectInv (rejectFn s ct) ct = s
  right_inv : ∀ y ct, rejectFn (rejectInv y ct) ct = y

/-- Fujisaki-Okamoto derandomized encryption wrapper `Enc(pk, m; H(tag, m))`. -/
structure FoTransform (PK Tag M R CT : Type) where
  pkeEnc : PK → M → R → CT
  roH    : Tag → M → R

def FoTransform.derandEnc {PK Tag M R CT : Type} (fo : FoTransform PK Tag M R CT)
    (pk : PK) (tag : Tag) (m : M) : CT :=
  fo.pkeEnc pk m (fo.roH tag m)

/-- PRF-to-PRG stretch equivalence interface (e.g., counter-mode PRF stretch = PRG stretch). -/
structure PrfPrgStretch (K X Y : Type) where
  prfStretch : K → X → Y
  prgStretch : K → X → Y
  stretch_eq : ∀ k x, prfStretch k x = prgStretch k x

-- ── Phase 4B Stratum 1: BitVec / Masking / Shift / DeMorgan / ARX (16 theorems) ──

theorem rw_bv_and_comm_sound {n : Nat} (a b : BitVec n) :
    a &&& b = b &&& a :=
  BitVec.and_comm a b

theorem rw_bv_or_comm_sound {n : Nat} (a b : BitVec n) :
    a ||| b = b ||| a :=
  BitVec.or_comm a b

theorem rw_bv_and_assoc_sound {n : Nat} (a b c : BitVec n) :
    (a &&& b) &&& c = a &&& (b &&& c) :=
  BitVec.and_assoc a b c

theorem rw_bv_or_assoc_sound {n : Nat} (a b c : BitVec n) :
    (a ||| b) ||| c = a ||| (b ||| c) :=
  BitVec.or_assoc a b c

theorem rw_bv_and_absorb_or_sound {n : Nat} (a b : BitVec n) :
    a &&& (a ||| b) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.getLsbD i <;> simp

theorem rw_bv_or_absorb_and_sound {n : Nat} (a b : BitVec n) :
    a ||| (a &&& b) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases a.getLsbD i <;> simp

theorem rw_bv_demorgan_and_sound {n : Nat} (a b : BitVec n) :
    ~~~(a &&& b) = ~~~a ||| ~~~b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_not, BitVec.getLsbD_and, BitVec.getLsbD_or, hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

theorem rw_bv_demorgan_or_sound {n : Nat} (a b : BitVec n) :
    ~~~(a ||| b) = ~~~a &&& ~~~b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_not, BitVec.getLsbD_and, BitVec.getLsbD_or, hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

theorem rw_bv_xor_not_left_sound {n : Nat} (a b : BitVec n) :
    (~~~a) ^^^ b = ~~~(a ^^^ b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

theorem rw_bv_xor_not_right_sound {n : Nat} (a b : BitVec n) :
    a ^^^ (~~~b) = ~~~(a ^^^ b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

theorem rw_bv_rotl_zero_sound {n : Nat} (x : BitVec n) :
    x.rotateLeft 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_rotateLeft, hi]

theorem rw_bv_rotr_zero_sound {n : Nat} (x : BitVec n) :
    x.rotateRight 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_rotateRight, hi]

theorem rw_bv_shl_zero_sound {n : Nat} (x : BitVec n) :
    x <<< 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp

theorem rw_bv_shr_zero_sound {n : Nat} (x : BitVec n) :
    x >>> 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp

theorem rw_bv_and_mask_idemp_sound {n : Nat} (x m : BitVec n) :
    (x &&& m) &&& m = x &&& m := by
  rw [BitVec.and_assoc, BitVec.and_self]

theorem rw_bv_sub_self_sound {n : Nat} (x : BitVec n) :
    x - x = 0#n :=
  BitVec.sub_self x

-- ── Phase 4B Stratum 2: Modular Ring / Field / Group / Pairing (18 theorems) ──

theorem rw_mod_add_zero_left_sound {q : Nat} (hq : 0 < q) (a : ZModN q) :
    ZModN.add (ZModN.zero q hq) a = a := by
  rw [ZModN.add_comm]
  exact ZModN.add_zero_right hq a

theorem rw_mod_mul_one_left_sound {q : Nat} (hq : 0 < q) (a : ZModN q) :
    ZModN.mul (ZModN.one q hq) a = a := by
  rw [ZModN.mul_comm]
  exact ZModN.mul_one_right hq a

theorem rw_mod_mul_zero_left_sound {q : Nat} (hq : 0 < q) (a : ZModN q) :
    ZModN.mul (ZModN.zero q hq) a = ZModN.zero q hq := by
  apply Fin.ext
  simp [ZModN.mul, ZModN.zero]

theorem rw_mod_sub_zero_sound {q : Nat} (hq : 0 < q) (a : ZModN q) :
    ZModN.sub a (ZModN.zero q hq) = a := by
  apply Fin.ext
  simp [ZModN.sub, ZModN.zero, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

theorem rw_mod_neg_zero_sound {q : Nat} (hq : 0 < q) :
    ZModN.neg (ZModN.zero q hq) = ZModN.zero q hq := by
  apply Fin.ext
  simp [ZModN.neg, ZModN.zero]

theorem rw_mod_add_neg_left_sound {q : Nat} (hq : 0 < q) (a : ZModN q) :
    ZModN.add (ZModN.neg a) a = ZModN.zero q hq :=
  ZModN.neg_add_left hq a

theorem rw_mod_dist_left_sound {q : Nat} (a b c : ZModN q) :
    ZModN.mul a (ZModN.add b c) = ZModN.add (ZModN.mul a b) (ZModN.mul a c) := by
  apply Fin.ext
  simp only [ZModN.mul, ZModN.add]
  rw [Nat.mul_mod a.val ((b.val + c.val) % q) q, Nat.mod_mod, ← Nat.mul_mod,
      Nat.mul_add, Nat.add_mod]

theorem rw_mod_dist_right_sound {q : Nat} (a b c : ZModN q) :
    ZModN.mul (ZModN.add a b) c = ZModN.add (ZModN.mul a c) (ZModN.mul b c) := by
  rw [ZModN.mul_comm, rw_mod_dist_left_sound, ZModN.mul_comm c a, ZModN.mul_comm c b]

theorem rw_grp_mul_id_left_sound {G : Type} {q : Nat} (grp : CommCryptoGroup G q) (a : G) :
    grp.mul grp.id a = a := by
  rw [grp.mul_comm]
  exact grp.mul_id a

theorem rw_grp_inv_id_sound {G : Type} {q : Nat} (grp : CommCryptoGroup G q) :
    grp.inv grp.id = grp.id := by
  calc grp.inv grp.id
      = grp.mul grp.id (grp.inv grp.id) := (rw_grp_mul_id_left_sound grp _).symm
    _ = grp.id := grp.mul_inv grp.id

theorem rw_grp_mul_inv_left_sound {G : Type} {q : Nat} (grp : CommCryptoGroup G q) (a : G) :
    grp.mul (grp.inv a) a = grp.id := by
  rw [grp.mul_comm, grp.mul_inv]

theorem rw_grp_exp_mul_dist_sound {G : Type} {q : Nat} (grp : ExpDistGroup G q)
    (g h : G) (a : ZModN q) :
    grp.gexp (grp.mul g h) a = grp.mul (grp.gexp g a) (grp.gexp h a) :=
  grp.gexp_mul_dist g h a

theorem rw_grp_exp_neg_sound {G : Type} {q : Nat} (grp : CommCryptoGroup G q)
    (g : G) (a : ZModN q) :
    grp.gexp g (ZModN.neg a) = grp.inv (grp.gexp g a) := by
  calc grp.gexp g (ZModN.neg a)
      = grp.mul (grp.gexp g (ZModN.neg a)) grp.id := (grp.mul_id _).symm
    _ = grp.mul (grp.gexp g (ZModN.neg a)) (grp.mul (grp.gexp g a) (grp.inv (grp.gexp g a))) := by
          rw [grp.mul_inv]
    _ = grp.mul (grp.mul (grp.gexp g (ZModN.neg a)) (grp.gexp g a)) (grp.inv (grp.gexp g a)) :=
          (grp.mul_assoc _ _ _).symm
    _ = grp.mul (grp.gexp g (ZModN.add (ZModN.neg a) a)) (grp.inv (grp.gexp g a)) := by
          rw [grp.gexp_add]
    _ = grp.mul (grp.gexp g (ZModN.zero q grp.hq)) (grp.inv (grp.gexp g a)) := by
          rw [ZModN.neg_add_left grp.hq a]
    _ = grp.mul grp.id (grp.inv (grp.gexp g a)) := by rw [grp.gexp_zero]
    _ = grp.inv (grp.gexp g a) := rw_grp_mul_id_left_sound grp _

theorem rw_pairing_id_left_sound {G₁ G₂ GT : Type} {q : Nat}
    (bp : BilinearPairingFull G₁ G₂ GT q) (g₂ : G₂) :
    bp.pair bp.grp1.id g₂ = bp.grpT.id := by
  have hsq : bp.pair bp.grp1.id g₂ =
      bp.grpT.mul (bp.pair bp.grp1.id g₂) (bp.pair bp.grp1.id g₂) := by
    calc bp.pair bp.grp1.id g₂
        = bp.pair (bp.grp1.mul bp.grp1.id bp.grp1.id) g₂ := by rw [bp.grp1.mul_id]
      _ = bp.grpT.mul (bp.pair bp.grp1.id g₂) (bp.pair bp.grp1.id g₂) := bp.mul_left _ _ _
  calc bp.pair bp.grp1.id g₂
      = bp.grpT.mul (bp.pair bp.grp1.id g₂) bp.grpT.id := (bp.grpT.mul_id _).symm
    _ = bp.grpT.mul (bp.pair bp.grp1.id g₂)
          (bp.grpT.mul (bp.pair bp.grp1.id g₂) (bp.grpT.inv (bp.pair bp.grp1.id g₂))) := by
          rw [bp.grpT.mul_inv]
    _ = bp.grpT.mul (bp.grpT.mul (bp.pair bp.grp1.id g₂) (bp.pair bp.grp1.id g₂))
          (bp.grpT.inv (bp.pair bp.grp1.id g₂)) := (bp.grpT.mul_assoc _ _ _).symm
    _ = bp.grpT.mul (bp.pair bp.grp1.id g₂) (bp.grpT.inv (bp.pair bp.grp1.id g₂)) := by
          rw [← hsq]
    _ = bp.grpT.id := bp.grpT.mul_inv _

theorem rw_pairing_id_right_sound {G₁ G₂ GT : Type} {q : Nat}
    (bp : BilinearPairingFull G₁ G₂ GT q) (g₁ : G₁) :
    bp.pair g₁ bp.grp2.id = bp.grpT.id := by
  have hsq : bp.pair g₁ bp.grp2.id =
      bp.grpT.mul (bp.pair g₁ bp.grp2.id) (bp.pair g₁ bp.grp2.id) := by
    calc bp.pair g₁ bp.grp2.id
        = bp.pair g₁ (bp.grp2.mul bp.grp2.id bp.grp2.id) := by rw [bp.grp2.mul_id]
      _ = bp.grpT.mul (bp.pair g₁ bp.grp2.id) (bp.pair g₁ bp.grp2.id) := bp.mul_right _ _ _
  calc bp.pair g₁ bp.grp2.id
      = bp.grpT.mul (bp.pair g₁ bp.grp2.id) bp.grpT.id := (bp.grpT.mul_id _).symm
    _ = bp.grpT.mul (bp.pair g₁ bp.grp2.id)
          (bp.grpT.mul (bp.pair g₁ bp.grp2.id) (bp.grpT.inv (bp.pair g₁ bp.grp2.id))) := by
          rw [bp.grpT.mul_inv]
    _ = bp.grpT.mul (bp.grpT.mul (bp.pair g₁ bp.grp2.id) (bp.pair g₁ bp.grp2.id))
          (bp.grpT.inv (bp.pair g₁ bp.grp2.id)) := (bp.grpT.mul_assoc _ _ _).symm
    _ = bp.grpT.mul (bp.pair g₁ bp.grp2.id) (bp.grpT.inv (bp.pair g₁ bp.grp2.id)) := by
          rw [← hsq]
    _ = bp.grpT.id := bp.grpT.mul_inv _

theorem rw_pairing_inv_left_sound {G₁ G₂ GT : Type} {q : Nat}
    (bp : BilinearPairingFull G₁ G₂ GT q) (g₁ : G₁) (g₂ : G₂) :
    bp.pair (bp.grp1.inv g₁) g₂ = bp.grpT.inv (bp.pair g₁ g₂) := by
  calc bp.pair (bp.grp1.inv g₁) g₂
      = bp.grpT.mul (bp.pair (bp.grp1.inv g₁) g₂) bp.grpT.id := (bp.grpT.mul_id _).symm
    _ = bp.grpT.mul (bp.pair (bp.grp1.inv g₁) g₂)
          (bp.grpT.mul (bp.pair g₁ g₂) (bp.grpT.inv (bp.pair g₁ g₂))) := by
          rw [bp.grpT.mul_inv]
    _ = bp.grpT.mul (bp.grpT.mul (bp.pair (bp.grp1.inv g₁) g₂) (bp.pair g₁ g₂))
          (bp.grpT.inv (bp.pair g₁ g₂)) := (bp.grpT.mul_assoc _ _ _).symm
    _ = bp.grpT.mul (bp.pair (bp.grp1.mul (bp.grp1.inv g₁) g₁) g₂)
          (bp.grpT.inv (bp.pair g₁ g₂)) := by rw [bp.mul_left]
    _ = bp.grpT.mul (bp.pair bp.grp1.id g₂) (bp.grpT.inv (bp.pair g₁ g₂)) := by
          rw [rw_grp_mul_inv_left_sound]
    _ = bp.grpT.mul bp.grpT.id (bp.grpT.inv (bp.pair g₁ g₂)) := by
          rw [rw_pairing_id_left_sound]
    _ = bp.grpT.inv (bp.pair g₁ g₂) := rw_grp_mul_id_left_sound bp.grpT _

theorem rw_pairing_inv_right_sound {G₁ G₂ GT : Type} {q : Nat}
    (bp : BilinearPairingFull G₁ G₂ GT q) (g₁ : G₁) (g₂ : G₂) :
    bp.pair g₁ (bp.grp2.inv g₂) = bp.grpT.inv (bp.pair g₁ g₂) := by
  calc bp.pair g₁ (bp.grp2.inv g₂)
      = bp.grpT.mul (bp.pair g₁ (bp.grp2.inv g₂)) bp.grpT.id := (bp.grpT.mul_id _).symm
    _ = bp.grpT.mul (bp.pair g₁ (bp.grp2.inv g₂))
          (bp.grpT.mul (bp.pair g₁ g₂) (bp.grpT.inv (bp.pair g₁ g₂))) := by
          rw [bp.grpT.mul_inv]
    _ = bp.grpT.mul (bp.grpT.mul (bp.pair g₁ (bp.grp2.inv g₂)) (bp.pair g₁ g₂))
          (bp.grpT.inv (bp.pair g₁ g₂)) := (bp.grpT.mul_assoc _ _ _).symm
    _ = bp.grpT.mul (bp.pair g₁ (bp.grp2.mul (bp.grp2.inv g₂) g₂))
          (bp.grpT.inv (bp.pair g₁ g₂)) := by rw [bp.mul_right]
    _ = bp.grpT.mul (bp.pair g₁ bp.grp2.id) (bp.grpT.inv (bp.pair g₁ g₂)) := by
          rw [rw_grp_mul_inv_left_sound]
    _ = bp.grpT.mul bp.grpT.id (bp.grpT.inv (bp.pair g₁ g₂)) := by
          rw [rw_pairing_id_right_sound]
    _ = bp.grpT.inv (bp.pair g₁ g₂) := rw_grp_mul_id_left_sound bp.grpT _

theorem rw_pairing_mul_left_sound {G₁ G₂ GT : Type} {q : Nat}
    (bp : BilinearPairingFull G₁ G₂ GT q) (g₁ g₂ : G₁) (h : G₂) :
    bp.pair (bp.grp1.mul g₁ g₂) h = bp.grpT.mul (bp.pair g₁ h) (bp.pair g₂ h) :=
  bp.mul_left g₁ g₂ h

-- ── Phase 4B Stratum 3: Commitments / NTT / LWE / Masking / Rerand / GL (13 theorems) ──

theorem rw_commit_pedersen_hom_sound {G : Type} {q : Nat} (pc : PedersenScheme G q)
    (m₁ r₁ m₂ r₂ : ZModN q) :
    pc.grp.mul (pc.commit m₁ r₁) (pc.commit m₂ r₂) =
      pc.commit (ZModN.add m₁ m₂) (ZModN.add r₁ r₂) := by
  unfold PedersenScheme.commit
  calc pc.grp.mul (pc.grp.mul (pc.grp.gexp pc.g m₁) (pc.grp.gexp pc.h r₁))
                  (pc.grp.mul (pc.grp.gexp pc.g m₂) (pc.grp.gexp pc.h r₂))
      = pc.grp.mul (pc.grp.gexp pc.g m₁)
          (pc.grp.mul (pc.grp.gexp pc.h r₁)
            (pc.grp.mul (pc.grp.gexp pc.g m₂) (pc.grp.gexp pc.h r₂))) :=
          pc.grp.mul_assoc _ _ _
    _ = pc.grp.mul (pc.grp.gexp pc.g m₁)
          (pc.grp.mul (pc.grp.mul (pc.grp.gexp pc.h r₁) (pc.grp.gexp pc.g m₂))
            (pc.grp.gexp pc.h r₂)) := by rw [pc.grp.mul_assoc]
    _ = pc.grp.mul (pc.grp.gexp pc.g m₁)
          (pc.grp.mul (pc.grp.mul (pc.grp.gexp pc.g m₂) (pc.grp.gexp pc.h r₁))
            (pc.grp.gexp pc.h r₂)) := by rw [pc.grp.mul_comm (pc.grp.gexp pc.h r₁)]
    _ = pc.grp.mul (pc.grp.gexp pc.g m₁)
          (pc.grp.mul (pc.grp.gexp pc.g m₂)
            (pc.grp.mul (pc.grp.gexp pc.h r₁) (pc.grp.gexp pc.h r₂))) := by
          rw [pc.grp.mul_assoc]
    _ = pc.grp.mul (pc.grp.mul (pc.grp.gexp pc.g m₁) (pc.grp.gexp pc.g m₂))
          (pc.grp.mul (pc.grp.gexp pc.h r₁) (pc.grp.gexp pc.h r₂)) :=
          (pc.grp.mul_assoc _ _ _).symm
    _ = pc.grp.mul (pc.grp.gexp pc.g (ZModN.add m₁ m₂))
          (pc.grp.gexp pc.h (ZModN.add r₁ r₂)) := by
          rw [pc.grp.gexp_add, pc.grp.gexp_add]

theorem rw_commit_pedersen_zero_sound {G : Type} {q : Nat} (pc : PedersenScheme G q) :
    pc.commit (ZModN.zero q pc.grp.hq) (ZModN.zero q pc.grp.hq) = pc.grp.id := by
  unfold PedersenScheme.commit
  rw [pc.grp.gexp_zero, pc.grp.gexp_zero, pc.grp.mul_id]

theorem rw_ntt_add_hom_sound {q : Nat} (nt : LinearNttTransform q) (a b : ZModN q) :
    nt.ntt (ZModN.add a b) = ZModN.add (nt.ntt a) (nt.ntt b) :=
  nt.add_hom a b

theorem rw_ntt_zero_sound {q : Nat} (nt : LinearNttTransform q) :
    nt.ntt (ZModN.zero q nt.hq) = ZModN.zero q nt.hq := by
  have hdup : nt.ntt (ZModN.zero q nt.hq) =
      ZModN.add (nt.ntt (ZModN.zero q nt.hq)) (nt.ntt (ZModN.zero q nt.hq)) := by
    calc nt.ntt (ZModN.zero q nt.hq)
        = nt.ntt (ZModN.add (ZModN.zero q nt.hq) (ZModN.zero q nt.hq)) := by
            rw [ZModN.add_zero_right]
      _ = ZModN.add (nt.ntt (ZModN.zero q nt.hq)) (nt.ntt (ZModN.zero q nt.hq)) :=
            nt.add_hom _ _
  calc nt.ntt (ZModN.zero q nt.hq)
      = ZModN.add (nt.ntt (ZModN.zero q nt.hq)) (ZModN.zero q nt.hq) :=
          (ZModN.add_zero_right nt.hq _).symm
    _ = ZModN.add (nt.ntt (ZModN.zero q nt.hq))
          (ZModN.add (nt.ntt (ZModN.zero q nt.hq)) (ZModN.neg (nt.ntt (ZModN.zero q nt.hq)))) := by
          rw [ZModN.add_neg_right nt.hq]
    _ = ZModN.add (ZModN.add (nt.ntt (ZModN.zero q nt.hq)) (nt.ntt (ZModN.zero q nt.hq)))
          (ZModN.neg (nt.ntt (ZModN.zero q nt.hq))) := (ZModN.add_assoc _ _ _).symm
    _ = ZModN.add (nt.ntt (ZModN.zero q nt.hq))
          (ZModN.neg (nt.ntt (ZModN.zero q nt.hq))) := by rw [← hdup]
    _ = ZModN.zero q nt.hq := ZModN.add_neg_right nt.hq _

theorem rw_intt_zero_sound {q : Nat} (nt : LinearNttTransform q) :
    nt.intt (ZModN.zero q nt.hq) = ZModN.zero q nt.hq := by
  calc nt.intt (ZModN.zero q nt.hq)
      = nt.intt (nt.ntt (ZModN.zero q nt.hq)) := by rw [rw_ntt_zero_sound nt]
    _ = ZModN.zero q nt.hq := nt.intt_ntt _

theorem rw_lwe_sample_add_zero_sound {q : Nat} (hq : 0 < q) (a s e : ZModN q) :
    ZModN.add (ZModN.add (ZModN.mul a s) e) (ZModN.zero q hq) = ZModN.add (ZModN.mul a s) e :=
  ZModN.add_zero_right hq _

theorem rw_xor_mask_left_elim_sound {n : Nat} (m : BitVec n) :
    SameUniformDist (allBitVecs n) (fun k => m ^^^ k) id := by
  refine uniform_bijection_preserves_dist (allBitVecs n) (fun k => m ^^^ k) (fun k => m ^^^ k)
    ?_ ?_ ?_ ?_ (allBitVecs_nodup n)
  · intro x; exact rw_bv_xor_cancel_left_sound m x
  · intro x; exact rw_bv_xor_cancel_left_sound m x
  · intro x _; exact mem_allBitVecs (m ^^^ x)
  · intro x _; exact mem_allBitVecs (m ^^^ x)

theorem rw_add_mask_left_elim_sound {q : Nat} (hq : 0 < q) (m : ZModN q) :
    SameUniformDist (allZMod q) (fun k => ZModN.add m k) id := by
  refine uniform_bijection_preserves_dist
    (allZMod q)
    (fun k => ZModN.add m k)
    (fun k => ZModN.add (ZModN.neg m) k)
    ?_ ?_ ?_ ?_ (allZMod_nodup q)
  · intro x
    dsimp only
    rw [← ZModN.add_assoc, ZModN.add_neg_right hq m, rw_mod_add_zero_left_sound hq x]
  · intro x
    dsimp only
    rw [← ZModN.add_assoc, ZModN.neg_add_left hq m, rw_mod_add_zero_left_sound hq x]
  · intro x _; exact mem_allZMod _
  · intro x _; exact mem_allZMod _

theorem rw_mul_mask_left_elim_sound {q : Nat} (hq : 0 < q) (m minv : ZModN q)
    (hm_left : ZModN.mul minv m = ZModN.one q hq)
    (hm_right : ZModN.mul m minv = ZModN.one q hq) :
    SameUniformDist (allZMod q) (fun k => ZModN.mul m k) id := by
  refine uniform_bijection_preserves_dist
    (allZMod q)
    (fun k => ZModN.mul m k)
    (fun k => ZModN.mul minv k)
    ?_ ?_ ?_ ?_ (allZMod_nodup q)
  · intro x
    dsimp only
    rw [← ZModN.mul_assoc, hm_right, rw_mod_mul_one_left_sound hq x]
  · intro x
    dsimp only
    rw [← ZModN.mul_assoc, hm_left, rw_mod_mul_one_left_sound hq x]
  · intro x _; exact mem_allZMod _
  · intro x _; exact mem_allZMod _

theorem rw_paillier_rerand_dec_sound {PK SK CT R : Type} {N : Nat}
    (P : RerandPaillierScheme PK SK CT R N) (pk : PK) (sk : SK) (c : CT) (r : R)
    (hkp : P.keyPair pk sk) :
    P.dec sk (P.rerand pk c r) = P.dec sk c :=
  P.rerand_dec pk sk c r hkp

theorem rw_elgamal_rerand_dec_sound {PK SK CT M R : Type} {q : Nat}
    (EG : RerandElGamalScheme PK SK CT M R q) (pk : PK) (sk : SK) (c : CT) (r : R)
    (hkp : EG.keyPair pk sk) :
    EG.dec sk (EG.rerand pk c r) = EG.dec sk c :=
  EG.rerand_dec pk sk c r hkp

theorem rw_gm_rerand_dec_sound {PK SK CT R : Type} {n : Nat}
    (GM : RerandGmScheme PK SK CT R n) (pk : PK) (sk : SK) (c : CT) (r : R)
    (hkp : GM.keyPair pk sk) :
    GM.dec sk (GM.rerand pk c r) = GM.dec sk c :=
  GM.rerand_dec pk sk c r hkp

private theorem glInnerProdAux_zero {n : Nat} (x : BitVec n) (k : Nat) :
    glInnerProdAux x (0#n) k = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [glInnerProdAux, ih]

theorem rw_gl_bit_zero_sound {n : Nat} (x : BitVec n) :
    glInnerProd x (0#n) = false :=
  glInnerProdAux_zero x n

-- ── Phase 4B Stratum 4: Stateful Package / Oracle / AEAD / KEM / FO / QROM (8 theorems) ──

theorem rw_pkg_seq_id_left_sound {I E : ProofOven.Kernel.Interface}
    (P : ProofOven.Kernel.StatePkg I E) :
    Nonempty (PkgEquiv (ProofOven.Kernel.StatePkg.comp (idPkg E) P) P) :=
  rw_ssp_comp_id_left_sound P

theorem rw_pkg_seq_id_right_sound {I E : ProofOven.Kernel.Interface}
    (P : ProofOven.Kernel.StatePkg I E) :
    Nonempty (PkgEquiv (ProofOven.Kernel.StatePkg.comp P (idPkg I)) P) :=
  rw_ssp_comp_id_right_sound P

theorem rw_aead_aad_mismatch_reject_sound {K N AD M CT : Type}
    (A : StrictAeadScheme K N AD M CT) (k : K) (n : N) (ad₁ ad₂ : AD) (m : M)
    (hne : ad₁ ≠ ad₂) :
    A.dec k n ad₂ (A.enc k n ad₁ m) = none :=
  A.aad_mismatch k n ad₁ ad₂ m hne

theorem rw_kem_implicit_reject_uniform_sound {CT : Type} {n : Nat}
    (K : ImplicitRejectKem CT n) (ct : CT) :
    SameUniformDist (allBitVecs n) (fun s => K.rejectFn s ct) id := by
  refine uniform_bijection_preserves_dist
    (allBitVecs n)
    (fun s => K.rejectFn s ct)
    (fun y => K.rejectInv y ct)
    ?_ ?_ ?_ ?_ (allBitVecs_nodup n)
  · intro y; exact K.right_inv y ct
  · intro s; exact K.left_inv s ct
  · intro s _; exact mem_allBitVecs _
  · intro y _; exact mem_allBitVecs _

theorem rw_ro_domain_sep_comm_sound {Tag Dom Cod : Type} [DecidableEq Tag]
    (f : Tag → Dom → Cod) (t₁ t₂ : Tag) (_hdist : t₁ ≠ t₂) (x : Dom) :
    (splitOraclePair f t₁ t₂).1 x = (splitOraclePair f t₂ t₁).2 x ∧
    (splitOraclePair f t₁ t₂).2 x = (splitOraclePair f t₂ t₁).1 x :=
  ⟨rfl, rfl⟩

theorem rw_fo_derand_enc_equiv_sound {PK Tag M R CT : Type}
    (fo : FoTransform PK Tag M R CT) (pk : PK) (tag : Tag) (m : M) :
    fo.pkeEnc pk m (fo.roH tag m) = fo.derandEnc pk tag m :=
  rfl

theorem rw_prf_prg_stretch_equiv_sound {K X Y : Type}
    (S : PrfPrgStretch K X Y) (k : K) (x : X) :
    S.prfStretch k x = S.prgStretch k x :=
  S.stretch_eq k x

theorem rw_hybrid_step_id_sound {I E : ProofOven.Kernel.Interface}
    (P : ProofOven.Kernel.StatePkg I E) :
    Nonempty (PkgEquiv P P) :=
  ⟨{
    toState     := fun s => s
    invState    := fun s => s
    leftInv     := fun _ => rfl
    rightInv    := fun _ => rfl
    initEq      := rfl
    handlerComm := fun op x s => CompTree.map_id (runState (P.handler op x) s)
  }⟩

-- ════════════════════════════════════════════════════════════════════════════
-- PHASE 6 EXPANSION: 32 New Verified Rewrite Rules (120 -> 152)
--   * MBA — Mixed Boolean-Arithmetic (12)
--   * Relational Frames / Presampling / ITree / Game AST (10)
--   * H-Coeff / Indiff / AGM / GGM (10)
-- ════════════════════════════════════════════════════════════════════════════

-- ── Pure-`Init` Bitwise-Arithmetic Helpers for MBA Soundness ────────────────

private theorem nat_xor_div_two (a b : Nat) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_div_two, Nat.testBit_div_two]

private theorem nat_and_div_two (a b : Nat) : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two, Nat.testBit_and, Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two]

private theorem nat_or_div_two (a b : Nat) : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two, Nat.testBit_or, Nat.testBit_or, Nat.testBit_div_two, Nat.testBit_div_two]

private theorem nat_mod_two_eq_decide_testBit (a : Nat) :
    a % 2 = if a.testBit 0 then 1 else 0 := by
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]

private theorem nat_xor_mod_two (a b : Nat) : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
  rw [nat_mod_two_eq_decide_testBit, nat_mod_two_eq_decide_testBit a,
      nat_mod_two_eq_decide_testBit b, Nat.testBit_xor]
  cases a.testBit 0 <;> cases b.testBit 0 <;> decide

private theorem nat_and_mod_two (a b : Nat) : (a &&& b) % 2 = (a % 2) &&& (b % 2) := by
  rw [nat_mod_two_eq_decide_testBit, nat_mod_two_eq_decide_testBit a,
      nat_mod_two_eq_decide_testBit b, Nat.testBit_and]
  cases a.testBit 0 <;> cases b.testBit 0 <;> decide

private theorem nat_or_mod_two (a b : Nat) : (a ||| b) % 2 = (a % 2) ||| (b % 2) := by
  rw [nat_mod_two_eq_decide_testBit, nat_mod_two_eq_decide_testBit a,
      nat_mod_two_eq_decide_testBit b, Nat.testBit_or]
  cases a.testBit 0 <;> cases b.testBit 0 <;> decide

private theorem nat_add_eq_xor_add_two_mul_and_aux :
    ∀ k a b : Nat, a + b ≤ k → a + b = (a ^^^ b) + 2 * (a &&& b)
  | 0, a, b, h => by
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; decide
  | k + 1, a, b, h => by
      by_cases hab : a = 0 ∧ b = 0
      · rcases hab with ⟨rfl, rfl⟩; decide
      · have hlt : a / 2 + b / 2 ≤ k := by omega
        have ih := nat_add_eq_xor_add_two_mul_and_aux k (a / 2) (b / 2) hlt
        have hbit : a % 2 + b % 2 = ((a % 2) ^^^ (b % 2)) + 2 * ((a % 2) &&& (b % 2)) := by
          rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
          simp [ha, hb]
        have ha_eq : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
        have hb_eq : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
        have hxor_eq : a ^^^ b = 2 * ((a / 2) ^^^ (b / 2)) + ((a % 2) ^^^ (b % 2)) := by
          rw [← nat_xor_div_two, ← nat_xor_mod_two]
          exact (Nat.div_add_mod (a ^^^ b) 2).symm
        have hand_eq : a &&& b = 2 * ((a / 2) &&& (b / 2)) + ((a % 2) &&& (b % 2)) := by
          rw [← nat_and_div_two, ← nat_and_mod_two]
          exact (Nat.div_add_mod (a &&& b) 2).symm
        omega

private theorem nat_add_eq_xor_add_two_mul_and (a b : Nat) :
    a + b = (a ^^^ b) + 2 * (a &&& b) :=
  nat_add_eq_xor_add_two_mul_and_aux (a + b) a b (Nat.le_refl _)

private theorem nat_or_eq_xor_add_and_aux :
    ∀ k a b : Nat, a + b ≤ k → a ||| b = (a ^^^ b) + (a &&& b)
  | 0, a, b, h => by
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; decide
  | k + 1, a, b, h => by
      by_cases hab : a = 0 ∧ b = 0
      · rcases hab with ⟨rfl, rfl⟩; decide
      · have hlt : a / 2 + b / 2 ≤ k := by omega
        have ih := nat_or_eq_xor_add_and_aux k (a / 2) (b / 2) hlt
        have hbit : (a % 2) ||| (b % 2) = ((a % 2) ^^^ (b % 2)) + ((a % 2) &&& (b % 2)) := by
          rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
          simp [ha, hb]
        have hor_eq : a ||| b = 2 * ((a / 2) ||| (b / 2)) + ((a % 2) ||| (b % 2)) := by
          rw [← nat_or_div_two, ← nat_or_mod_two]
          exact (Nat.div_add_mod (a ||| b) 2).symm
        have hxor_eq : a ^^^ b = 2 * ((a / 2) ^^^ (b / 2)) + ((a % 2) ^^^ (b % 2)) := by
          rw [← nat_xor_div_two, ← nat_xor_mod_two]
          exact (Nat.div_add_mod (a ^^^ b) 2).symm
        have hand_eq : a &&& b = 2 * ((a / 2) &&& (b / 2)) + ((a % 2) &&& (b % 2)) := by
          rw [← nat_and_div_two, ← nat_and_mod_two]
          exact (Nat.div_add_mod (a &&& b) 2).symm
        omega

private theorem nat_or_eq_xor_add_and (a b : Nat) :
    a ||| b = (a ^^^ b) + (a &&& b) :=
  nat_or_eq_xor_add_and_aux (a + b) a b (Nat.le_refl _)

private theorem bv_two_mul_toNat {n : Nat} (z : BitVec n) :
    (2#n * z).toNat = (2 * z.toNat) % 2 ^ n := by
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem bv_add_not_eq_allOnes {n : Nat} (x : BitVec n) :
    x + (~~~x) = BitVec.allOnes n := by
  have h1 : x &&& (~~~x) = 0#n := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  have h2 : x ||| (~~~x) = BitVec.allOnes n := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  apply BitVec.eq_of_toNat_eq
  have hadd := nat_add_eq_xor_add_two_mul_and x.toNat (~~~x).toNat
  have hor := nat_or_eq_xor_add_and x.toNat (~~~x).toNat
  have hand0 : x.toNat &&& (~~~x).toNat = 0 := by
    have := congrArg BitVec.toNat h1
    simpa [BitVec.toNat_and] using this
  have hor1 : x.toNat ||| (~~~x).toNat = (BitVec.allOnes n).toNat := by
    have := congrArg BitVec.toNat h2
    simpa [BitVec.toNat_or] using this
  rw [BitVec.toNat_add, hadd, hand0, Nat.mul_zero, Nat.add_zero]
  rw [hand0, Nat.add_zero] at hor
  rw [← hor, hor1, Nat.mod_eq_of_lt (BitVec.allOnes n).isLt]

-- ── Phase 6 Group 1: MBA — Mixed Boolean-Arithmetic (12 theorems) ──────────

theorem rw_mba_add_to_xor_and_sound {n : Nat} (x y : BitVec n) :
    x + y = (x ^^^ y) + 2#n * (x &&& y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, bv_two_mul_toNat, BitVec.toNat_xor, BitVec.toNat_and,
      Nat.add_mod_mod, ← nat_add_eq_xor_add_two_mul_and]

theorem rw_mba_xor_and_to_add_sound {n : Nat} (x y : BitVec n) :
    (x ^^^ y) + 2#n * (x &&& y) = x + y :=
  (rw_mba_add_to_xor_and_sound x y).symm

theorem rw_mba_or_to_xor_and_sound {n : Nat} (x y : BitVec n) :
    x ||| y = (x ^^^ y) + (x &&& y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_add, BitVec.toNat_xor, BitVec.toNat_and,
      ← nat_or_eq_xor_add_and, ← BitVec.toNat_or, Nat.mod_eq_of_lt (x ||| y).isLt]

theorem rw_mba_xor_to_or_sub_and_sound {n : Nat} (x y : BitVec n) :
    x ^^^ y = (x ||| y) - (x &&& y) := by
  rw [rw_mba_or_to_xor_and_sound x y, BitVec.add_sub_cancel]

private theorem bv_sub_eq_add_neg {n : Nat} (a b : BitVec n) : a - b = a + -b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_neg, Nat.add_mod_mod]
  rw [Nat.add_comm]

private theorem bv_add_neg_self {n : Nat} (a : BitVec n) : a + -a = 0#n := by
  rw [← bv_sub_eq_add_neg, BitVec.sub_self]

theorem rw_mba_neg_to_not_inc_sound {n : Nat} (x : BitVec n) :
    -x = ~~~x + 1#n := by
  have hall : x + (~~~x + 1#n) = 0#n := by
    rw [← BitVec.add_assoc, bv_add_not_eq_allOnes]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_allOnes, BitVec.toNat_ofNat, Nat.add_mod_mod]
    have hpos : 0 < 2 ^ n := ProofOven.Kernel.Indiff.two_pow_pos n
    have hsum : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel hpos
    simp [hsum]
  calc -x = -x + 0#n := (BitVec.add_zero (-x)).symm
    _ = -x + (x + (~~~x + 1#n)) := by rw [hall]
    _ = (-x + x) + (~~~x + 1#n) := (BitVec.add_assoc _ _ _).symm
    _ = 0#n + (~~~x + 1#n) := by rw [BitVec.add_comm (-x) x, bv_add_neg_self]
    _ = ~~~x + 1#n := BitVec.zero_add _

theorem rw_mba_not_to_neg_dec_sound {n : Nat} (x : BitVec n) :
    ~~~x = -x - 1#n := by
  rw [rw_mba_neg_to_not_inc_sound x, BitVec.add_sub_cancel]

theorem rw_mba_sub_to_xor_andnot_sound {n : Nat} (x y : BitVec n) :
    x - y = (x ^^^ y) - 2#n * ((~~~x) &&& y) := by
  let c : BitVec n := 2#n * ((~~~x) &&& y)
  have h1 : (~~~x) + y = ((~~~x) ^^^ y) + c := rw_mba_add_to_xor_and_sound (~~~x) y
  have h1' : (-x - 1#n) + y = (-(x ^^^ y) - 1#n) + c := by
    calc (-x - 1#n) + y = (~~~x) + y := by rw [← rw_mba_not_to_neg_dec_sound x]
      _ = ((~~~x) ^^^ y) + c := h1
      _ = (~~~(x ^^^ y)) + c := by rw [rw_bv_xor_not_left_sound x y]
      _ = (-(x ^^^ y) - 1#n) + c := by rw [rw_mba_not_to_neg_dec_sound (x ^^^ y)]
  have h2 : -x + y = -(x ^^^ y) + c := by
    have hadd1 : (-x - 1#n + y) + 1#n = (-(x ^^^ y) - 1#n + c) + 1#n :=
      congrArg (fun z => z + 1#n) h1'
    have hl : (-x - 1#n + y) + 1#n = -x + y := by
      calc (-x - 1#n + y) + 1#n
          = (-x - 1#n + 1#n) + y := by
              rw [BitVec.add_assoc, BitVec.add_comm y (1#n), ← BitVec.add_assoc]
        _ = -x + y := by rw [BitVec.sub_add_cancel]
    have hr : (-(x ^^^ y) - 1#n + c) + 1#n = -(x ^^^ y) + c := by
      calc (-(x ^^^ y) - 1#n + c) + 1#n
          = (-(x ^^^ y) - 1#n + 1#n) + c := by
              rw [BitVec.add_assoc, BitVec.add_comm c (1#n), ← BitVec.add_assoc]
        _ = -(x ^^^ y) + c := by rw [BitVec.sub_add_cancel]
    rw [hl, hr] at hadd1
    exact hadd1
  have h3 : (x ^^^ y) + y = x + c := by
    have hadd : x + ((x ^^^ y) + (-x + y)) = x + ((x ^^^ y) + (-(x ^^^ y) + c)) :=
      congrArg (fun z => x + ((x ^^^ y) + z)) h2
    have hl : x + ((x ^^^ y) + (-x + y)) = (x ^^^ y) + y := by
      calc x + ((x ^^^ y) + (-x + y))
          = (x ^^^ y) + (x + (-x + y)) := by
              rw [← BitVec.add_assoc, BitVec.add_comm x (x ^^^ y), BitVec.add_assoc]
        _ = (x ^^^ y) + ((x + -x) + y) := by rw [← BitVec.add_assoc x (-x) y]
        _ = (x ^^^ y) + (0#n + y) := by rw [bv_add_neg_self]
        _ = (x ^^^ y) + y := by rw [BitVec.zero_add]
    have hr : x + ((x ^^^ y) + (-(x ^^^ y) + c)) = x + c := by
      calc x + ((x ^^^ y) + (-(x ^^^ y) + c))
          = x + (((x ^^^ y) + -(x ^^^ y)) + c) := by rw [← BitVec.add_assoc (x ^^^ y)]
        _ = x + (0#n + c) := by rw [bv_add_neg_self]
        _ = x + c := by rw [BitVec.zero_add]
    rw [hl, hr] at hadd
    exact hadd
  calc x - y = (x + c - y) - c := by
        rw [bv_sub_eq_add_neg, bv_sub_eq_add_neg, bv_sub_eq_add_neg,
            BitVec.add_assoc x c (-y), BitVec.add_comm c (-y), ← BitVec.add_assoc x (-y) c,
            BitVec.add_assoc (x + -y) c (-c), bv_add_neg_self, BitVec.add_zero]
    _ = ((x ^^^ y) + y - y) - c := by rw [h3]
    _ = (x ^^^ y) - c := by rw [BitVec.add_sub_cancel]

theorem rw_mba_add_not_cancel_sound {n : Nat} (x : BitVec n) :
    x + (~~~x) = BitVec.allOnes n :=
  bv_add_not_eq_allOnes x

theorem rw_mba_and_or_sum_sound {n : Nat} (x y : BitVec n) :
    (x &&& y) + (x ||| y) = x + y := by
  have htwo : 2#n * (x &&& y) = (x &&& y) + (x &&& y) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_two_mul_toNat, BitVec.toNat_add, Nat.two_mul]
  rw [rw_mba_or_to_xor_and_sound x y, rw_mba_add_to_xor_and_sound x y, htwo]
  rw [BitVec.add_comm (x &&& y) ((x ^^^ y) + (x &&& y)), BitVec.add_assoc]

theorem rw_mba_xor_double_and_sound {n : Nat} (x y : BitVec n) :
    x ^^^ y = (x + y) - 2#n * (x &&& y) := by
  rw [rw_mba_add_to_xor_and_sound x y, BitVec.add_sub_cancel]

theorem rw_mba_rotl_rotr_cancel_sound {n : Nat} (x : BitVec n) (k : Nat) :
    (x.rotateLeft k).rotateRight k = x :=
  rw_bv_rotl_rotr_inv_sound x k

theorem rw_mba_rotr_rotl_cancel_sound {n : Nat} (x : BitVec n) (k : Nat) :
    (x.rotateRight k).rotateLeft k = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have hk : k % n < n := Nat.mod_lt k hn
  rw [BitVec.getLsbD_rotateLeft]
  by_cases h1 : i < k % n
  · simp only [h1, decide_true, cond_true, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_rotateRight]
    have h2 : ¬ (n - k % n + i < n - k % n) := by omega
    have h3 : n - k % n + i < n := by omega
    have h4 : n - k % n + i - (n - k % n) = i := by omega
    simp [h2, h3, h4]
  · simp only [h1, decide_false, cond_false, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_rotateRight]
    have h2 : i - k % n < n - k % n := by omega
    have h3 : k % n + (i - k % n) = i := by omega
    simp [h2, h3]

-- ── Phase 6 Group 2: Relational Frames / Presampling / ITree / Game AST (10 theorems) ──

theorem rw_frame_fresh_comm_sound {α β σ₁ σ₂ : Type} {R : α → β → Prop}
    {μ : ProofOven.Kernel.FinSPMF α} {ν : ProofOven.Kernel.FinSPMF β}
    (s₁ : σ₁) (s₂ : σ₂) (h : ProofOven.Kernel.Coupling R μ ν) :
    ProofOven.Kernel.Coupling
      (fun p q => R p.1 q.1 ∧ p.2.1 = q.2.2 ∧ p.2.2 = q.2.1)
      (μ.map (fun a => (a, (s₁, s₂))))
      (ν.map (fun b => (b, (s₂, s₁)))) where
  expect_le := fun f g hfg => by
    rw [ProofOven.Kernel.FinSPMF.expect_map, ProofOven.Kernel.FinSPMF.expect_map]
    exact h.expect_le (fun a => f (a, (s₁, s₂))) (fun b => g (b, (s₂, s₁)))
      (fun a b hr => hfg (a, (s₁, s₂)) (b, (s₂, s₁)) ⟨hr, rfl, rfl⟩)
  expect_ge := fun f g hgf => by
    rw [ProofOven.Kernel.FinSPMF.expect_map, ProofOven.Kernel.FinSPMF.expect_map]
    exact h.expect_ge (fun a => f (a, (s₁, s₂))) (fun b => g (b, (s₂, s₁)))
      (fun a b hr => hgf (a, (s₁, s₂)) (b, (s₂, s₁)) ⟨hr, rfl, rfl⟩)

/-- Pointwise key-value table update. -/
def updateTable {K V : Type} [DecidableEq K] (t : K → V) (k : K) (v : V) : K → V :=
  fun k' => if k' = k then v else t k'

theorem rw_frame_disjoint_table_swap_sound {K V : Type} [DecidableEq K]
    (t : K → V) (k₁ k₂ : K) (v₁ v₂ : V) (hne : k₁ ≠ k₂) :
    updateTable (updateTable t k₁ v₁) k₂ v₂ =
    updateTable (updateTable t k₂ v₂) k₁ v₁ := by
  funext k
  simp only [updateTable]
  by_cases h1 : k = k₁
  · subst h1
    simp [hne]
  · by_cases h2 : k = k₂
    · subst h2
      simp [Ne.symm hne]
    · simp [h1, h2]

theorem rw_frame_indep_drop_unused_sound {α σ : Type}
    (μ : ProofOven.Kernel.FinSPMF α) (s : σ) :
    ProofOven.Kernel.Coupling Eq
      ((μ.map (fun a => (a, s))).map Prod.fst) μ where
  expect_le := fun f g hfg => by
    rw [ProofOven.Kernel.FinSPMF.expect_map, ProofOven.Kernel.FinSPMF.expect_map]
    exact Nat.mul_le_mul_right μ.denom
      (ProofOven.Kernel.FinSPMF.expectList_mono μ.support f g (fun a => hfg a a rfl))
  expect_ge := fun f g hgf => by
    rw [ProofOven.Kernel.FinSPMF.expect_map, ProofOven.Kernel.FinSPMF.expect_map]
    exact Nat.mul_le_mul_right μ.denom
      (ProofOven.Kernel.FinSPMF.expectList_mono μ.support g f (fun a => hgf a a rfl))

theorem rw_presample_ro_commit_sound {K V : Type} [DecidableEq K]
    (t : ProofOven.Kernel.PresampleTape K V) (k₁ k₂ : K) (hne : k₁ ≠ k₂)
    (μ₁ μ₂ : ProofOven.Kernel.FinSPMF V) :
    ProofOven.Kernel.Coupling ProofOven.Kernel.PresampleTape.tapeEquiv
      (ProofOven.Kernel.presampleTwo t k₁ k₂ μ₁ μ₂)
      (ProofOven.Kernel.presampleTwo t k₂ k₁ μ₂ μ₁) :=
  ProofOven.Kernel.prhl_presample_ro_swap t k₁ k₂ hne μ₁ μ₂

theorem rw_presample_tape_advance_sound {K V : Type}
    (k : K) (v : V) (t : ProofOven.Kernel.PresampleTape K V) :
    (t.push k v).advance = t :=
  ProofOven.Kernel.PresampleTape.advance_push k v t

theorem rw_presample_reprogram_disjoint_sound {K V : Type} [DecidableEq K]
    (μ : ProofOven.Kernel.FinSPMF (ProofOven.Kernel.PresampleTape K V))
    (k' : K) (v' : V) :
    ProofOven.Kernel.Coupling (fun t₁ t₂ => ∀ k, k ≠ k' → t₁.lookup k = t₂.lookup k)
      μ (μ.map (ProofOven.Kernel.PresampleTape.reprogram k' v')) :=
  ProofOven.Kernel.prhl_presample_reprogram_disjoint μ k' v'

theorem rw_itree_reject_unroll_sound {α : Type}
    (rs : ProofOven.Kernel.RejectSample α) (k : Nat) :
    ProofOven.Kernel.Coupling Eq (rs.run (k + 1)) (rs.step (rs.run k)) ∧
    ∀ f : α → Nat,
      (rs.run (k + 1)).expect f =
        rs.uniformAccepted.expect f * (rs.run k).denom + rs.rejectSize * (rs.run k).expect f :=
  ProofOven.Kernel.reject_sample_unroll rs k

theorem rw_itree_reject_uniform_sound {α : Type}
    (rs : ProofOven.Kernel.RejectSample α) (k : Nat) (f : α → Nat) :
    (rs.run k).expect f * rs.acceptSize =
    (rs.run k).totalWeight * rs.uniformAccepted.expect f :=
  ProofOven.Kernel.reject_sample_accept_uniform rs k f

theorem rw_game_alpha_rename_sound {V : Type}
    (A : ProofOven.Kernel.CryptoExpr.EvalAlgebra V) (ρ : String → V)
    (x y : String) (rhs body : ProofOven.Kernel.CryptoExpr)
    (hfresh : ProofOven.Kernel.CryptoExpr.hasAnyVar y body = false) :
    ProofOven.Kernel.CryptoExpr.evalExpr A ρ (.letBind x rhs body) =
    ProofOven.Kernel.CryptoExpr.evalExpr A ρ
      (.letBind y rhs (ProofOven.Kernel.CryptoExpr.renameFreeVar x y body)) :=
  ProofOven.Kernel.CryptoExpr.evalExpr_alpha_rename_letBind A ρ x y rhs body hfresh

theorem rw_game_dead_assign_elim_sound {V : Type}
    (A : ProofOven.Kernel.CryptoExpr.EvalAlgebra V) (ρ : String → V)
    (x : String) (rhs body : ProofOven.Kernel.CryptoExpr)
    (hnotfree : ProofOven.Kernel.CryptoExpr.hasFreeVar x body = false) :
    ProofOven.Kernel.CryptoExpr.evalExpr A ρ (.letBind x rhs body) =
    ProofOven.Kernel.CryptoExpr.evalExpr A ρ body :=
  ProofOven.Kernel.CryptoExpr.evalExpr_dead_letBind A ρ x rhs body hnotfree

-- ── Phase 6 Group 3: H-Coeff / Indiff / AGM / GGM (10 theorems) ────────────

theorem rw_hcoeff_good_bad_split_sound {τ : Type} (ts : List τ) (w : τ → Nat)
    (isBad E : τ → Bool) :
    ProofOven.Kernel.HCoeff.sumWeight ts (fun t => if E t then w t else 0) =
    ProofOven.Kernel.HCoeff.sumWeight ts (fun t => if !isBad t && E t then w t else 0) +
    ProofOven.Kernel.HCoeff.sumWeight ts (fun t => if isBad t && E t then w t else 0) :=
  ProofOven.Kernel.HCoeff.sumWeight_good_bad_split ts w isBad E

theorem rw_hcoeff_em_key_mask_sound {τ : Type}
    (p : ProofOven.Kernel.HCoeff.EvenMansourParams)
    (S : ProofOven.Kernel.HCoeff.TranscriptSystem τ)
    (hbad : S.idealBadProb ≤ p.advBound)
    (hgood : S.GoodRatioBound ProofOven.Kernel.NonNegRat.zero)
    (E : τ → Bool) :
    S.idealEventProb E ≤ (S.realEventProb E).add p.advBound :=
  ProofOven.Kernel.HCoeff.even_mansour_hcoeff_bound p S hbad hgood E

theorem rw_hcoeff_cbc_iv_xor_sound {n : Nat} {β : Type} [DecidableEq β]
    (bcEnc : BitVec n → β) (m : BitVec n) :
    SameUniformDist (allBitVecs n) (fun iv => bcEnc (m ^^^ iv)) bcEnc := by
  refine uniform_bijection_postcomp
    (allBitVecs n) (fun iv => m ^^^ iv) (fun iv => m ^^^ iv) bcEnc
    ?_ ?_ ?_ ?_ (allBitVecs_nodup n)
  · intro x; exact rw_bv_xor_cancel_left_sound m x
  · intro x; exact rw_bv_xor_cancel_left_sound m x
  · intro x _; exact mem_allBitVecs _
  · intro x _; exact mem_allBitVecs _

theorem rw_indiff_sponge_absorb_pad_sound {I E_const E_prim E_game : ProofOven.Kernel.Interface}
    (p : ProofOven.Kernel.Indiff.SpongeParams)
    (Ctx : ProofOven.Kernel.Indiff.SingleStageContext I E_const E_prim E_game)
    (SpongeSys : ProofOven.Kernel.StatePkg I (ProofOven.Kernel.SumIface E_const E_prim))
    (IdealXOF : ProofOven.Kernel.StatePkg I E_const)
    (Sim : ProofOven.Kernel.StatePkg E_const E_prim)
    (pairWithSim : ProofOven.Kernel.StatePkg I E_const → ProofOven.Kernel.StatePkg E_const E_prim →
                   ProofOven.Kernel.StatePkg I (ProofOven.Kernel.SumIface E_const E_prim))
    (TargetGame : ProofOven.Kernel.StatePkg I E_game)
    (eps_ideal : ProofOven.Kernel.NonNegRat)
    (h_coll : ProofOven.Kernel.Indiff.IndiffRealizes Ctx.M_oracle SpongeSys IdealXOF Sim pairWithSim
      p.innerCollisionBound)
    (h_ideal : Ctx.M_game.indist (Ctx.wrap (pairWithSim IdealXOF Sim)) TargetGame eps_ideal) :
    ProofOven.Kernel.Indiff.IndiffRealizes Ctx.M_oracle SpongeSys IdealXOF Sim pairWithSim p.bdpaBound ∧
    Ctx.M_game.indist (Ctx.wrap SpongeSys) TargetGame (p.bdpaBound.add eps_ideal) :=
  ProofOven.Kernel.Indiff.sponge_capacity_indiff_bound p Ctx SpongeSys IdealXOF Sim
    pairWithSim TargetGame eps_ideal h_coll h_ideal

theorem rw_indiff_md_chop_domain_sound {I E_const E_prim E_game : ProofOven.Kernel.Interface}
    (p : ProofOven.Kernel.Indiff.MdChopParams)
    (Ctx : ProofOven.Kernel.Indiff.SingleStageContext I E_const E_prim E_game)
    (MdChopSys : ProofOven.Kernel.StatePkg I (ProofOven.Kernel.SumIface E_const E_prim))
    (IdealRO : ProofOven.Kernel.StatePkg I E_const)
    (Sim : ProofOven.Kernel.StatePkg E_const E_prim)
    (pairWithSim : ProofOven.Kernel.StatePkg I E_const → ProofOven.Kernel.StatePkg E_const E_prim →
                   ProofOven.Kernel.StatePkg I (ProofOven.Kernel.SumIface E_const E_prim))
    (TargetGame : ProofOven.Kernel.StatePkg I E_game)
    (eps_ideal : ProofOven.Kernel.NonNegRat)
    (h_cdmp : ProofOven.Kernel.Indiff.IndiffRealizes Ctx.M_oracle MdChopSys IdealRO Sim pairWithSim
      p.cdmpBound)
    (h_ideal : Ctx.M_game.indist (Ctx.wrap (pairWithSim IdealRO Sim)) TargetGame eps_ideal) :
    ProofOven.Kernel.Indiff.IndiffRealizes Ctx.M_oracle MdChopSys IdealRO Sim pairWithSim p.quadBound ∧
    Ctx.M_game.indist (Ctx.wrap MdChopSys) TargetGame (p.quadBound.add eps_ideal) :=
  ProofOven.Kernel.Indiff.merkle_damgard_chop_indiff_bound p Ctx MdChopSys IdealRO Sim
    pairWithSim TargetGame eps_ideal h_cdmp h_ideal

/-- Bidirectional lazy permutation table used by indifferentiability simulators (`P` / `P⁻¹`). -/
structure LazyPermSim (X : Type) where
  fwd     : X → X
  inv     : X → X
  fwd_inv : ∀ y, fwd (inv y) = y
  inv_fwd : ∀ x, inv (fwd x) = x

theorem rw_indiff_sim_lazy_perm_sound {X : Type} (sim : LazyPermSim X) (x y : X) :
    sim.fwd (sim.inv y) = y ∧ sim.inv (sim.fwd x) = x :=
  ⟨sim.fwd_inv y, sim.inv_fwd x⟩

theorem rw_agm_linear_rep_expand_sound {G F : Type} {K : ProofOven.Kernel.Agm.FinField F}
    (grp : ProofOven.Kernel.Agm.FieldGroup G F K)
    (g : G) (tau : F) {n : Nat} {elem : G}
    (rep : ProofOven.Kernel.Agm.AlgRep grp
      (ProofOven.Kernel.Agm.srsPowersFrom grp g tau 0 n) elem) :
    elem = grp.gexp g (ProofOven.Kernel.Agm.evalPoly K rep.coeffs tau) :=
  ProofOven.Kernel.Agm.algRep_srs_extract grp g tau rep

theorem rw_agm_pairing_poly_check_sound {F : Type}
    (K : ProofOven.Kernel.Agm.FinField F)
    (P : ProofOven.Kernel.Agm.Poly F) (d : Nat)
    (hnz : ProofOven.Kernel.Agm.isNonZeroPoly K P = true)
    (hdeg : ProofOven.Kernel.Agm.polyDeg P ≤ d) :
    (⟨ProofOven.Kernel.Agm.rootCount K P, K.elems.length, K.elemsPos⟩ :
      ProofOven.Kernel.NonNegRat) ≤
    ⟨d, K.elems.length, K.elemsPos⟩ :=
  ProofOven.Kernel.Agm.schwartz_zippel_bound K P d hnz hdeg

theorem rw_agm_kzg_eval_open_sound {F : Type} (K : ProofOven.Kernel.Agm.FinField F)
    (q₁ q₂ : ProofOven.Kernel.Agm.Poly F) (z y₁ y₂ tau : F) (d : Nat)
    (hdiff : y₁ ≠ y₂)
    (hverify : K.add (K.mul (K.sub tau z) (ProofOven.Kernel.Agm.evalPoly K q₁ tau)) y₁ =
               K.add (K.mul (K.sub tau z) (ProofOven.Kernel.Agm.evalPoly K q₂ tau)) y₂)
    (hdeg : ProofOven.Kernel.Agm.polyDeg
      (ProofOven.Kernel.Agm.polyAdd K
        (ProofOven.Kernel.Agm.polyMulLinear K z (ProofOven.Kernel.Agm.polySub K q₁ q₂))
        [K.sub y₁ y₂]) ≤ d) :
    let Δ := ProofOven.Kernel.Agm.polyAdd K
      (ProofOven.Kernel.Agm.polyMulLinear K z (ProofOven.Kernel.Agm.polySub K q₁ q₂))
      [K.sub y₁ y₂]
    ProofOven.Kernel.Agm.isNonZeroPoly K Δ = true ∧
    ProofOven.Kernel.Agm.evalPoly K Δ tau = K.zero ∧
    (⟨ProofOven.Kernel.Agm.rootCount K Δ, K.elems.length, K.elemsPos⟩ :
      ProofOven.Kernel.NonNegRat) ≤
      ⟨d, K.elems.length, K.elemsPos⟩ :=
  ProofOven.Kernel.Agm.kzg_eval_binding_agm K q₁ q₂ z y₁ y₂ tau d hdiff hverify hdeg

/-- Generic Group Model (GGM) blind handle encoding isomorphism `σ : H → H`. -/
structure GgmHandleIso (H : Type) where
  encode  : H → H
  decode  : H → H
  dec_enc : ∀ h, decode (encode h) = h
  enc_dec : ∀ h, encode (decode h) = h

theorem rw_ggm_blind_handle_iso_sound {H : Type} [DecidableEq H]
    (iso : GgmHandleIso H) (hs : List H) (hnd : hs.Nodup)
    (hmem_enc : ∀ h, h ∈ hs → iso.encode h ∈ hs)
    (hmem_dec : ∀ h, h ∈ hs → iso.decode h ∈ hs) :
    (∀ h₁ h₂, iso.encode h₁ = iso.encode h₂ ↔ h₁ = h₂) ∧
    SameUniformDist hs iso.encode id := by
  refine ⟨?_, ?_⟩
  · intro h₁ h₂
    constructor
    · intro heq
      have := congrArg iso.decode heq
      simpa [iso.dec_enc] using this
    · intro heq; subst heq; rfl
  · exact uniform_bijection_preserves_dist hs iso.encode iso.decode
      iso.enc_dec iso.dec_enc hmem_enc hmem_dec hnd

-- ════════════════════════════════════════════════════════════════════════════
-- KI-02 Part 3: Commutative Probability + State Monad & `rw_effect_sample_swap`
-- ════════════════════════════════════════════════════════════════════════════

/-- Kernel rewrite rule `rw_effect_sample_swap`:
    `effect_bind y e (sample x D b) ≡ sample x D (effect_bind y e b)`
    guarded by `x ≠ y`, `x ∉ fv(e)`, and `y ∉ fv(D)`. -/
def rw_effect_sample_swap_rule : ProofOven.Kernel.CryptoExpr.RewriteRule where
  ruleId := "rw_effect_sample_swap"
  lhs := .app "effect_bind" [.var "y", .var "e", .app "sample" [.var "x", .var "D", .var "b"]]
  rhs := .app "sample" [.var "x", .var "D", .app "effect_bind" [.var "y", .var "e", .var "b"]]
  sideCond := .both (.notFreeIn "x" "y")
                (.both (.notFreeIn "x" "e") (.notFreeIn "y" "D"))

/-- Exact rational equality on `ProofOven.Kernel.NonNegRat` (up to unreduced fractions). -/
def spmfRatEq (a b : ProofOven.Kernel.NonNegRat) : Prop :=
  a.num * b.den = b.num * a.den

private theorem spmfRatEq_refl (a : ProofOven.Kernel.NonNegRat) : spmfRatEq a a := rfl
private theorem spmfRatEq_symm {a b : ProofOven.Kernel.NonNegRat} (h : spmfRatEq a b) :
    spmfRatEq b a := h.symm

private theorem spmfRatEq_trans {a b c : ProofOven.Kernel.NonNegRat}
    (hab : spmfRatEq a b) (hbc : spmfRatEq b c) : spmfRatEq a c := by
  unfold spmfRatEq at *
  have h1 : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by ac_rfl
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = c.num * a.den * b.den := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right b.denPos h1

private theorem spmfRatEq_add_congr {a₁ a₂ b₁ b₂ : ProofOven.Kernel.NonNegRat}
    (h₁ : spmfRatEq a₁ b₁) (h₂ : spmfRatEq a₂ b₂) :
    spmfRatEq (a₁.add a₂) (b₁.add b₂) := by
  unfold spmfRatEq ProofOven.Kernel.NonNegRat.add at *
  dsimp only
  simp only [Nat.add_mul]
  have t1 : a₁.num * a₂.den * (b₁.den * b₂.den) = (a₁.num * b₁.den) * (a₂.den * b₂.den) := by ac_rfl
  have t2 : b₁.num * b₂.den * (a₁.den * a₂.den) = (b₁.num * a₁.den) * (a₂.den * b₂.den) := by ac_rfl
  have t3 : a₂.num * a₁.den * (b₁.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by ac_rfl
  have t4 : b₂.num * b₁.den * (a₁.den * a₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by ac_rfl
  rw [t1, t2, t3, t4, h₁, h₂]

private theorem spmfRatEq_mul_congr {a₁ a₂ b₁ b₂ : ProofOven.Kernel.NonNegRat}
    (h₁ : spmfRatEq a₁ b₁) (h₂ : spmfRatEq a₂ b₂) :
    spmfRatEq (a₁.mul a₂) (b₁.mul b₂) := by
  unfold spmfRatEq ProofOven.Kernel.NonNegRat.mul at *
  dsimp only
  calc a₁.num * a₂.num * (b₁.den * b₂.den)
      = (a₁.num * b₁.den) * (a₂.num * b₂.den) := by ac_rfl
    _ = (b₁.num * a₁.den) * (b₂.num * a₂.den) := by rw [h₁, h₂]
    _ = b₁.num * b₂.num * (a₁.den * a₂.den) := by ac_rfl

private theorem spmfRatEq_add_comm (a b : ProofOven.Kernel.NonNegRat) :
    spmfRatEq (a.add b) (b.add a) := by
  unfold spmfRatEq ProofOven.Kernel.NonNegRat.add
  dsimp only
  rw [Nat.add_comm (a.num * b.den), Nat.mul_comm b.den a.den]

private theorem spmfRatEq_add_assoc (a b c : ProofOven.Kernel.NonNegRat) :
    spmfRatEq ((a.add b).add c) (a.add (b.add c)) := by
  unfold spmfRatEq ProofOven.Kernel.NonNegRat.add
  dsimp only
  have hden : a.den * (b.den * c.den) = (a.den * b.den) * c.den := (Nat.mul_assoc _ _ _).symm
  have hnum : (a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den) =
              a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den := by
    simp only [Nat.add_mul]
    have t1 : a.num * b.den * c.den = a.num * (b.den * c.den) := Nat.mul_assoc _ _ _
    have t2 : b.num * a.den * c.den = b.num * c.den * a.den := by ac_rfl
    have t3 : c.num * (a.den * b.den) = c.num * b.den * a.den := by ac_rfl
    omega
  rw [hden, hnum]

private theorem spmfRatEq_mul_comm (a b : ProofOven.Kernel.NonNegRat) :
    spmfRatEq (a.mul b) (b.mul a) := by
  unfold spmfRatEq ProofOven.Kernel.NonNegRat.mul; dsimp only; ac_rfl

private theorem spmfRatEq_mul_assoc (a b c : ProofOven.Kernel.NonNegRat) :
    spmfRatEq ((a.mul b).mul c) (a.mul (b.mul c)) := by
  unfold spmfRatEq ProofOven.Kernel.NonNegRat.mul; dsimp only; ac_rfl

private theorem spmfRatEq_mul_add (a b c : ProofOven.Kernel.NonNegRat) :
    spmfRatEq (a.mul (b.add c)) ((a.mul b).add (a.mul c)) := by
  unfold spmfRatEq ProofOven.Kernel.NonNegRat.mul ProofOven.Kernel.NonNegRat.add
  dsimp only
  simp only [Nat.mul_add, Nat.add_mul]
  have t1 : a.num * (b.num * c.den) * (a.den * b.den * (a.den * c.den)) =
            a.num * b.num * (a.den * c.den) * (a.den * (b.den * c.den)) := by ac_rfl
  have t2 : a.num * (c.num * b.den) * (a.den * b.den * (a.den * c.den)) =
            a.num * c.num * (a.den * b.den) * (a.den * (b.den * c.den)) := by ac_rfl
  rw [t1, t2]

private theorem spmfRatEq_mul_zero (a : ProofOven.Kernel.NonNegRat) :
    spmfRatEq (a.mul ProofOven.Kernel.NonNegRat.zero) ProofOven.Kernel.NonNegRat.zero := by
  unfold spmfRatEq ProofOven.Kernel.NonNegRat.mul ProofOven.Kernel.NonNegRat.zero; simp

/-- Finite sum of `NonNegRat` entries. -/
def spmfSumList : List ProofOven.Kernel.NonNegRat → ProofOven.Kernel.NonNegRat
  | []      => ProofOven.Kernel.NonNegRat.zero
  | x :: xs => x.add (spmfSumList xs)

private theorem spmfSumList_congr {α : Type} (xs : List α)
    (f g : α → ProofOven.Kernel.NonNegRat) (h : ∀ a ∈ xs, spmfRatEq (f a) (g a)) :
    spmfRatEq (spmfSumList (xs.map f)) (spmfSumList (xs.map g)) := by
  induction xs with
  | nil => exact spmfRatEq_refl _
  | cons a rest ih =>
      simp only [List.map_cons, spmfSumList]
      exact spmfRatEq_add_congr (h a (List.mem_cons_self a rest))
        (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

private theorem spmfSumList_zero {α : Type} (xs : List α) :
    spmfRatEq (spmfSumList (xs.map (fun _ => ProofOven.Kernel.NonNegRat.zero)))
              ProofOven.Kernel.NonNegRat.zero := by
  induction xs with
  | nil => exact spmfRatEq_refl _
  | cons _ rest ih =>
      simp only [List.map_cons, spmfSumList]
      have h0 : spmfRatEq (ProofOven.Kernel.NonNegRat.zero.add ProofOven.Kernel.NonNegRat.zero)
                          ProofOven.Kernel.NonNegRat.zero := by
        unfold spmfRatEq ProofOven.Kernel.NonNegRat.add ProofOven.Kernel.NonNegRat.zero; simp
      exact spmfRatEq_trans (spmfRatEq_add_congr (spmfRatEq_refl _) ih) h0

private theorem spmfSumList_add {α : Type} (xs : List α)
    (f g : α → ProofOven.Kernel.NonNegRat) :
    spmfRatEq (spmfSumList (xs.map (fun a => (f a).add (g a))))
              ((spmfSumList (xs.map f)).add (spmfSumList (xs.map g))) := by
  induction xs with
  | nil => exact spmfRatEq_refl _
  | cons a rest ih =>
      simp only [List.map_cons, spmfSumList]
      have h1 := spmfRatEq_add_congr (spmfRatEq_refl ((f a).add (g a))) ih
      have h2 : spmfRatEq
          (((f a).add (g a)).add ((spmfSumList (rest.map f)).add (spmfSumList (rest.map g))))
          (((f a).add (spmfSumList (rest.map f))).add ((g a).add (spmfSumList (rest.map g)))) := by
        have s1 := spmfRatEq_add_assoc (f a) (g a) ((spmfSumList (rest.map f)).add (spmfSumList (rest.map g)))
        have s2 := spmfRatEq_add_congr (spmfRatEq_refl (f a))
                     (spmfRatEq_symm (spmfRatEq_add_assoc (g a) (spmfSumList (rest.map f)) (spmfSumList (rest.map g))))
        have s3 := spmfRatEq_add_congr (spmfRatEq_refl (f a))
                     (spmfRatEq_add_congr (spmfRatEq_add_comm (g a) (spmfSumList (rest.map f))) (spmfRatEq_refl (spmfSumList (rest.map g))))
        have s4 := spmfRatEq_add_congr (spmfRatEq_refl (f a))
                     (spmfRatEq_add_assoc (spmfSumList (rest.map f)) (g a) (spmfSumList (rest.map g)))
        have s5 := spmfRatEq_symm (spmfRatEq_add_assoc (f a) (spmfSumList (rest.map f))
                     ((g a).add (spmfSumList (rest.map g))))
        exact spmfRatEq_trans s1 (spmfRatEq_trans s2 (spmfRatEq_trans s3 (spmfRatEq_trans s4 s5)))
      exact spmfRatEq_trans h1 h2

private theorem spmfSumList_mul_left {α : Type} (c : ProofOven.Kernel.NonNegRat) (xs : List α)
    (f : α → ProofOven.Kernel.NonNegRat) :
    spmfRatEq (c.mul (spmfSumList (xs.map f))) (spmfSumList (xs.map (fun a => c.mul (f a)))) := by
  induction xs with
  | nil => exact spmfRatEq_mul_zero c
  | cons a rest ih =>
      simp only [List.map_cons, spmfSumList]
      exact spmfRatEq_trans (spmfRatEq_mul_add c (f a) (spmfSumList (rest.map f)))
        (spmfRatEq_add_congr (spmfRatEq_refl _) ih)

private theorem spmfSumList_swap {α β : Type} (xs : List α) (ys : List β)
    (f : α → β → ProofOven.Kernel.NonNegRat) :
    spmfRatEq (spmfSumList (xs.map (fun a => spmfSumList (ys.map (fun b => f a b)))))
              (spmfSumList (ys.map (fun b => spmfSumList (xs.map (fun a => f a b))))) := by
  induction xs with
  | nil =>
      simp only [List.map_nil, spmfSumList]
      exact spmfRatEq_symm (spmfSumList_zero ys)
  | cons a rest ih =>
      simp only [List.map_cons, spmfSumList]
      exact spmfRatEq_trans
        (spmfRatEq_add_congr (spmfRatEq_refl _) ih)
        (spmfRatEq_symm (spmfSumList_add ys (fun b => f a b)
          (fun b => spmfSumList (rest.map (fun a' => f a' b)))))

/-- Unnormalized event weight `∑_{(a, w) ∈ xs, P a = true} w`. -/
def spmfEventWeightAux {α : Type} (P : α → Bool) : List (α × Nat) → Nat
  | []           => 0
  | (a, w) :: xs => (if P a then w else 0) + spmfEventWeightAux P xs

/-- Unnormalized event weight of a `FinSPMF` on boolean predicate `P`. -/
def spmfEventWeight {α : Type} (μ : ProofOven.Kernel.FinSPMF α) (P : α → Bool) : Nat :=
  spmfEventWeightAux P μ.support

/-- Exact rational event probability `Pr[x ← μ : P x]`. -/
def spmfProb {α : Type} (μ : ProofOven.Kernel.FinSPMF α) (P : α → Bool) :
    ProofOven.Kernel.NonNegRat :=
  ⟨spmfEventWeight μ P, μ.denom, μ.denomPos⟩

private theorem spmfEventWeightAux_append {α : Type} (P : α → Bool) (xs ys : List (α × Nat)) :
    spmfEventWeightAux P (xs ++ ys) = spmfEventWeightAux P xs + spmfEventWeightAux P ys := by
  induction xs with
  | nil => simp [spmfEventWeightAux]
  | cons p rest ih =>
      cases p with
      | mk a w => simp [spmfEventWeightAux, ih, Nat.add_assoc]

private theorem spmfEventWeightAux_scale {α : Type} (P : α → Bool) (xs : List (α × Nat)) (c : Nat) :
    spmfEventWeightAux P (xs.map (fun q => (q.1, c * q.2))) = c * spmfEventWeightAux P xs := by
  induction xs with
  | nil => simp [spmfEventWeightAux]
  | cons p rest ih =>
      cases p with
      | mk a w =>
          simp only [List.map_cons, spmfEventWeightAux, ih, Nat.mul_add]
          cases P a <;> simp

private theorem spmfProb_bind_aux {α β : Type} (xs : List (α × Nat))
    (d₀ : Nat) (hd₀ : 0 < d₀) (k : α → ProofOven.Kernel.FinSPMF β)
    (D : Nat) (hD : 0 < D) (hdvd : ∀ p ∈ xs, (k p.1).denom ∣ D) (P : β → Bool) :
    spmfRatEq
      ⟨spmfEventWeightAux P (xs.flatMap (fun p =>
          (k p.1).support.map (fun q => (q.1, p.2 * (q.2 * (D / (k p.1).denom)))))),
       d₀ * D, Nat.mul_pos hd₀ hD⟩
      (spmfSumList (xs.map (fun p =>
        (⟨p.2, d₀, hd₀⟩ : ProofOven.Kernel.NonNegRat).mul (spmfProb (k p.1) P)))) := by
  induction xs with
  | nil =>
      unfold spmfRatEq spmfSumList ProofOven.Kernel.NonNegRat.zero
      simp [spmfEventWeightAux]
  | cons p rest ih =>
      cases p with
      | mk a w =>
          simp only [List.flatMap_cons, spmfEventWeightAux_append, List.map_cons, spmfSumList]
          have hd_a : (k a).denom ∣ D := hdvd (a, w) (List.mem_cons_self _ _)
          have hrew :
              (k a).support.map (fun q => (q.1, w * (q.2 * (D / (k a).denom)))) =
              (k a).support.map (fun q => (q.1, (w * (D / (k a).denom)) * q.2)) := by
            apply List.map_congr_left
            intro q _
            simp only [Prod.mk.injEq, true_and]
            rw [Nat.mul_comm q.2 (D / (k a).denom), ← Nat.mul_assoc]
          rw [hrew, spmfEventWeightAux_scale]
          have hsplit :
              spmfRatEq
                ⟨w * (D / (k a).denom) * spmfEventWeightAux P (k a).support +
                 spmfEventWeightAux P (rest.flatMap (fun p =>
                   (k p.1).support.map (fun q => (q.1, p.2 * (q.2 * (D / (k p.1).denom)))))),
                 d₀ * D, Nat.mul_pos hd₀ hD⟩
                ((⟨w * (D / (k a).denom) * spmfEventWeightAux P (k a).support,
                   d₀ * D, Nat.mul_pos hd₀ hD⟩ : ProofOven.Kernel.NonNegRat).add
                 ⟨spmfEventWeightAux P (rest.flatMap (fun p =>
                   (k p.1).support.map (fun q => (q.1, p.2 * (q.2 * (D / (k p.1).denom)))))),
                  d₀ * D, Nat.mul_pos hd₀ hD⟩) := by
            unfold spmfRatEq ProofOven.Kernel.NonNegRat.add
            dsimp only
            rw [← Nat.add_mul]
            ac_rfl
          have hhead :
              spmfRatEq
                ⟨w * (D / (k a).denom) * spmfEventWeightAux P (k a).support,
                 d₀ * D, Nat.mul_pos hd₀ hD⟩
                ((⟨w, d₀, hd₀⟩ : ProofOven.Kernel.NonNegRat).mul (spmfProb (k a) P)) := by
            unfold spmfRatEq ProofOven.Kernel.NonNegRat.mul spmfProb spmfEventWeight
            dsimp only
            have hmul_div : (D / (k a).denom) * (k a).denom = D := Nat.div_mul_cancel hd_a
            calc w * (D / (k a).denom) * spmfEventWeightAux P (k a).support * (d₀ * (k a).denom)
                = w * spmfEventWeightAux P (k a).support * (d₀ * ((D / (k a).denom) * (k a).denom)) := by ac_rfl
              _ = w * spmfEventWeightAux P (k a).support * (d₀ * D) := by rw [hmul_div]
          have htail := ih (fun q hq => hdvd q (List.mem_cons_of_mem _ hq))
          exact spmfRatEq_trans hsplit (spmfRatEq_add_congr hhead htail)

/-- Exact law of total probability for `FinSPMF.bind`:
    `Pr[y ← (μ >>= k) : P y] = ∑_{(a, w) ∈ μ} (w / μ.denom) · Pr[y ← k a : P y]`. -/
theorem spmfProb_bind {α β : Type} (μ : ProofOven.Kernel.FinSPMF α)
    (k : α → ProofOven.Kernel.FinSPMF β) (P : β → Bool) :
    spmfRatEq (spmfProb (ProofOven.Kernel.FinSPMF.bind μ k) P)
      (spmfSumList (μ.support.map (fun p =>
        (⟨p.2, μ.denom, μ.denomPos⟩ : ProofOven.Kernel.NonNegRat).mul (spmfProb (k p.1) P)))) :=
  spmfProb_bind_aux μ.support μ.denom μ.denomPos k
    (ProofOven.Kernel.FinSPMF.prodDenoms μ.support k)
    (ProofOven.Kernel.FinSPMF.prodDenoms_pos μ.support k)
    (ProofOven.Kernel.FinSPMF.dvd_prodDenoms μ.support k) P

/-- Commutative probability + state monad `ProbState S α := S → FinSPMF (α × S)`. -/
abbrev ProbState (S α : Type) := S → ProofOven.Kernel.FinSPMF (α × S)

namespace ProbState

def pure {S α : Type} (a : α) : ProbState S α :=
  fun s => ProofOven.Kernel.FinSPMF.pure (a, s)

def bind {S α β : Type} (m : ProbState S α) (k : α → ProbState S β) : ProbState S β :=
  fun s => ProofOven.Kernel.FinSPMF.bind (m s) (fun p => k p.1 p.2)

/-- State-independent sampling `sample D k` (`D` neither reads nor mutates state `S`). -/
def sample {S α β : Type} (D : ProofOven.Kernel.FinSPMF α) (k : α → ProbState S β) : ProbState S β :=
  fun s => ProofOven.Kernel.FinSPMF.bind D (fun x => k x s)

/-- Effectful stateful binding `effectBind e k` (`e` may read/write state `S`, sample, or abort). -/
def effectBind {S γ β : Type} (e : ProbState S γ) (k : γ → ProbState S β) : ProbState S β :=
  ProbState.bind e k

/-- Exact distributional equivalence on `ProbState S α` over all initial states and events. -/
def Equiv {S α : Type} (m₁ m₂ : ProbState S α) : Prop :=
  ∀ (s : S) (P : α × S → Bool), spmfRatEq (spmfProb (m₁ s) P) (spmfProb (m₂ s) P)

end ProbState

/-- **Soundness of `rw_effect_sample_swap` (`KI-02` Part 3):**
    Over the commutative probability + state monad `ProbState S`:
      `effect_bind y e (sample x D b) ≡ sample x D (effect_bind y e b)`
    whenever `x ≠ y`, `x ∉ fv(e)` (`e` independent of `x`), and `y ∉ fv(D)` (`D` independent of
    `y` and state `S`). Proved via exact `FinSPMF.bind` law of total probability + finite double-sum
    swap with ZERO `sorry` and ZERO custom axioms! -/
theorem rw_effect_sample_swap_sound {S α γ β : Type}
    (e : ProbState S γ) (D : ProofOven.Kernel.FinSPMF α)
    (b : α → γ → ProbState S β) :
    ProbState.Equiv
      (ProbState.effectBind e (fun y => ProbState.sample D (fun x => b x y)))
      (ProbState.sample D (fun x => ProbState.effectBind e (fun y => b x y))) := by
  intro s P
  unfold ProbState.effectBind ProbState.bind ProbState.sample
  -- Expand LHS: `∑_{(y,s'), w_e} (w_e/d_e) * (∑_{x, w_D} (w_D/d_D) * Pr[b x y s' ∈ P])`
  have hL1 := spmfProb_bind (e s) (fun p => ProofOven.Kernel.FinSPMF.bind D (fun x => b x p.1 p.2)) P
  have hL2 : spmfRatEq
      (spmfSumList ((e s).support.map (fun p =>
        (⟨p.2, (e s).denom, (e s).denomPos⟩ : ProofOven.Kernel.NonNegRat).mul
          (spmfProb (ProofOven.Kernel.FinSPMF.bind D (fun x => b x p.1.1 p.1.2)) P))))
      (spmfSumList ((e s).support.map (fun p =>
        spmfSumList (D.support.map (fun q =>
          ((⟨p.2, (e s).denom, (e s).denomPos⟩ : ProofOven.Kernel.NonNegRat).mul
            ⟨q.2, D.denom, D.denomPos⟩).mul (spmfProb (b q.1 p.1.1 p.1.2) P)))))) := by
    apply spmfSumList_congr
    intro p _
    have hinner := spmfProb_bind D (fun x => b x p.1.1 p.1.2) P
    have hmul := spmfRatEq_mul_congr
      (spmfRatEq_refl (⟨p.2, (e s).denom, (e s).denomPos⟩ : ProofOven.Kernel.NonNegRat)) hinner
    have hdist := spmfSumList_mul_left (⟨p.2, (e s).denom, (e s).denomPos⟩ : ProofOven.Kernel.NonNegRat)
      D.support (fun q => (⟨q.2, D.denom, D.denomPos⟩ : ProofOven.Kernel.NonNegRat).mul
        (spmfProb (b q.1 p.1.1 p.1.2) P))
    have hassoc := spmfSumList_congr D.support
      (fun q => (⟨p.2, (e s).denom, (e s).denomPos⟩ : ProofOven.Kernel.NonNegRat).mul
        ((⟨q.2, D.denom, D.denomPos⟩ : ProofOven.Kernel.NonNegRat).mul (spmfProb (b q.1 p.1.1 p.1.2) P)))
      (fun q => ((⟨p.2, (e s).denom, (e s).denomPos⟩ : ProofOven.Kernel.NonNegRat).mul
        ⟨q.2, D.denom, D.denomPos⟩).mul (spmfProb (b q.1 p.1.1 p.1.2) P))
      (fun q _ => spmfRatEq_symm (spmfRatEq_mul_assoc _ _ _))
    exact spmfRatEq_trans hmul (spmfRatEq_trans hdist hassoc)
  -- Swap the two finite sums
  have hSwap := spmfSumList_swap (e s).support D.support (fun p q =>
    ((⟨p.2, (e s).denom, (e s).denomPos⟩ : ProofOven.Kernel.NonNegRat).mul
      ⟨q.2, D.denom, D.denomPos⟩).mul (spmfProb (b q.1 p.1.1 p.1.2) P))
  -- Expand RHS: `∑_{x, w_D} (w_D/d_D) * (∑_{(y,s'), w_e} (w_e/d_e) * Pr[b x y s' ∈ P])`
  have hR1 := spmfProb_bind D (fun x => ProofOven.Kernel.FinSPMF.bind (e s) (fun p => b x p.1 p.2)) P
  have hR2 : spmfRatEq
      (spmfSumList (D.support.map (fun q =>
        (⟨q.2, D.denom, D.denomPos⟩ : ProofOven.Kernel.NonNegRat).mul
          (spmfProb (ProofOven.Kernel.FinSPMF.bind (e s) (fun p => b q.1 p.1 p.2)) P))))
      (spmfSumList (D.support.map (fun q =>
        spmfSumList ((e s).support.map (fun p =>
          ((⟨p.2, (e s).denom, (e s).denomPos⟩ : ProofOven.Kernel.NonNegRat).mul
            ⟨q.2, D.denom, D.denomPos⟩).mul (spmfProb (b q.1 p.1.1 p.1.2) P)))))) := by
    apply spmfSumList_congr
    intro q _
    have hinner := spmfProb_bind (e s) (fun p => b q.1 p.1 p.2) P
    have hmul := spmfRatEq_mul_congr
      (spmfRatEq_refl (⟨q.2, D.denom, D.denomPos⟩ : ProofOven.Kernel.NonNegRat)) hinner
    have hdist := spmfSumList_mul_left (⟨q.2, D.denom, D.denomPos⟩ : ProofOven.Kernel.NonNegRat)
      (e s).support (fun p => (⟨p.2, (e s).denom, (e s).denomPos⟩ : ProofOven.Kernel.NonNegRat).mul
        (spmfProb (b q.1 p.1.1 p.1.2) P))
    have hcomm := spmfSumList_congr (e s).support
      (fun p => (⟨q.2, D.denom, D.denomPos⟩ : ProofOven.Kernel.NonNegRat).mul
        ((⟨p.2, (e s).denom, (e s).denomPos⟩ : ProofOven.Kernel.NonNegRat).mul (spmfProb (b q.1 p.1.1 p.1.2) P)))
      (fun p => ((⟨p.2, (e s).denom, (e s).denomPos⟩ : ProofOven.Kernel.NonNegRat).mul
        ⟨q.2, D.denom, D.denomPos⟩).mul (spmfProb (b q.1 p.1.1 p.1.2) P))
      (fun p _ => spmfRatEq_trans (spmfRatEq_symm (spmfRatEq_mul_assoc _ _ _))
        (spmfRatEq_mul_congr (spmfRatEq_mul_comm _ _) (spmfRatEq_refl _)))
    exact spmfRatEq_trans hmul (spmfRatEq_trans hdist hcomm)
  exact spmfRatEq_trans hL1 (spmfRatEq_trans hL2 (spmfRatEq_trans hSwap (spmfRatEq_symm (spmfRatEq_trans hR1 hR2))))

end ProofOven.Metatheory.RewriteSoundness
