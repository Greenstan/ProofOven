/-
  ProofOven.Kernel.Lrat
  Pure-Init, zero-`sorry` executable LRAT (Linear Resolution Asymmetric Tautology / RUP)
  proof checker with a complete mechanized soundness theorem:
    `theorem checkLrat_sound : checkLrat cnf steps = true → Unsatisfiable cnf`
  Tier-A kernel leaf module (zero Mathlib imports, zero `sorry`, standard axioms only).
-/

namespace ProofOven.Kernel.Lrat

/-- A DIMACS literal is a nonzero integer (`v > 0` for positive variable `v`, `-v` for `¬v`). -/
abbrev Lit := Int

/-- A CNF clause is a disjunction of DIMACS literals. -/
abbrev CnfClause := List Lit

/-- A CNF formula is a conjunction of clauses (1-indexed by position in the list). -/
abbrev CnfFormula := List CnfClause

/-- An LRAT derivation step: either a RUP clause addition with hint IDs or a clause deletion. -/
inductive LratStep where
  | add (cid : Nat) (lits : CnfClause) (hints : List Nat)
  | del (cid : Nat) (ids : List Nat)
  deriving DecidableEq, Repr

/-- Total Boolean truth assignment mapping positive variable IDs (`Nat`) to `Bool`. -/
abbrev Assignment := Nat → Bool

/-- Evaluate a DIMACS literal under truth assignment `σ`.
    Literal `0` is invalid and evaluates to `false`. -/
def evalLit (σ : Assignment) (l : Lit) : Bool :=
  if 0 < l then σ l.toNat
  else if l < 0 then !(σ (-l).toNat)
  else false

/-- `σ` satisfies clause `c` iff at least one literal in `c` evaluates to `true`. -/
def SatisfiesClause (σ : Assignment) (c : CnfClause) : Prop :=
  ∃ l, l ∈ c ∧ evalLit σ l = true

/-- `σ` satisfies a CNF formula `cnf` iff it satisfies every clause in `cnf`. -/
def SatisfiesAssignment (σ : Assignment) (cnf : CnfFormula) : Prop :=
  ∀ c, c ∈ cnf → SatisfiesClause σ c

/-- A CNF formula is unsatisfiable iff no assignment satisfies all of its clauses. -/
def Unsatisfiable (cnf : CnfFormula) : Prop :=
  ∀ σ : Assignment, ¬ SatisfiesAssignment σ cnf

/-- `σ` satisfies a clause database `db` iff it satisfies every clause currently stored in `db`. -/
def SatisfiesDb (σ : Assignment) (db : List (Nat × CnfClause)) : Prop :=
  ∀ entry, entry ∈ db → SatisfiesClause σ entry.2

/-- Every literal recorded in `assign` evaluates to `true` under `σ`. -/
def AssignValid (σ : Assignment) (assign : List Lit) : Prop :=
  ∀ l, l ∈ assign → evalLit σ l = true

/-- Construct the 1-indexed initial clause database from a `CnfFormula`. -/
def initDbAux (nextId : Nat) : CnfFormula → List (Nat × CnfClause)
  | [] => []
  | c :: cs => (nextId, c) :: initDbAux (nextId + 1) cs

def initDb (cnf : CnfFormula) : List (Nat × CnfClause) :=
  initDbAux 1 cnf

/-- Result of evaluating a hint clause under a partial RUP literal assignment. -/
inductive ClauseStatus where
  | sat
  | conflict
  | unit (l : Lit)
  | openClause
  deriving DecidableEq, Repr

/-- Scan a hint clause `c` under `assign` (the list of literals forced to `true`). -/
def scanClause (assign : List Lit) : CnfClause → Option Lit → ClauseStatus
  | [], none => .conflict
  | [], some u => .unit u
  | l :: ls, pending =>
    if assign.contains l then .sat
    else if assign.contains (-l) then scanClause assign ls pending
    else
      match pending with
      | none => scanClause assign ls (some l)
      | some p =>
        if p == l then scanClause assign ls (some p)
        else .openClause

/-- Replay unit propagation along a sequence of LRAT hint clause IDs until conflict. -/
def propagateHints (db : List (Nat × CnfClause)) (assign : List Lit) : List Nat → Bool
  | [] => false
  | h :: hs =>
    match db.find? (fun entry => entry.1 == h) with
    | none => false
    | some (_, c) =>
      match scanClause assign c none with
      | .conflict => hs.isEmpty
      | .unit u => propagateHints db (u :: assign) hs
      | .sat => false
      | .openClause => false

/-- Validate and apply a single LRAT addition or deletion step to clause database `db`. -/
def checkStep (db : List (Nat × CnfClause)) (lastId : Nat) :
    LratStep → Option (List (Nat × CnfClause) × Nat)
  | .add cid lits hints =>
    if cid ≤ lastId then none
    else if !lits.all (fun l => l != 0) then none
    else if !propagateHints db (lits.map (fun l => -l)) hints then none
    else some ((cid, lits) :: db, cid)
  | .del cid ids =>
    if cid < lastId then none
    else if !ids.all (fun id => db.any (fun entry => entry.1 == id)) then none
    else some (db.filter (fun entry => !ids.contains entry.1), lastId)

/-- Check an LRAT proof sequence against an active clause database `db`,
    requiring the final step to derive the empty clause `[]`. -/
def checkLratDb (db : List (Nat × CnfClause)) (lastId : Nat) : List LratStep → Bool
  | [] => false
  | [s] =>
    match checkStep db lastId s, s with
    | some _, .add _ [] _ => true
    | _, _ => false
  | s :: rest =>
    match checkStep db lastId s with
    | none => false
    | some (db', lastId') => checkLratDb db' lastId' rest

/-- Pure-Init executable LRAT checker on a concrete `CnfFormula` and proof `steps`. -/
def checkLrat (cnf : CnfFormula) (steps : List LratStep) : Bool :=
  checkLratDb (initDb cnf) cnf.length steps

-- ════════════════════════════════════════════════════════════════════════════
-- Mechanized Soundness Proof (`checkLrat_sound`)
-- ════════════════════════════════════════════════════════════════════════════

private theorem evalLit_neg_of_ne_zero (σ : Assignment) (l : Int) (hl : l ≠ 0) :
    evalLit σ (-l) = !evalLit σ l := by
  unfold evalLit
  by_cases hpos : (0 : Int) < l
  · have hneg1 : ¬ ((0 : Int) < -l) := by omega
    have hneg2 : -l < (0 : Int) := by omega
    have hnn : -(-l) = l := Int.neg_neg l
    simp [hpos, hneg1, hneg2, hnn]
  · have hlt : l < (0 : Int) := by omega
    have hpos_neg : (0 : Int) < -l := by omega
    simp [hpos, hlt, hpos_neg]

private theorem evalLit_false_of_neg_true (σ : Assignment) (l : Lit)
    (h : evalLit σ (-l) = true) : evalLit σ l = false := by
  by_cases hl : l = 0
  · subst hl
    simp [evalLit]
  · have hneg := evalLit_neg_of_ne_zero σ l hl
    rw [h] at hneg
    cases hv : evalLit σ l <;> simp [hv] at hneg ⊢

private theorem mem_of_contains_int {xs : List Lit} {x : Lit}
    (h : xs.contains x = true) : x ∈ xs := by
  induction xs with
  | nil => simp [List.contains, List.elem] at h
  | cons y ys ih =>
      simp only [List.contains, List.elem] at h
      cases hbeq : (x == y) with
      | true =>
          have hxy : x = y := eq_of_beq hbeq
          subst hxy
          exact List.Mem.head ys
      | false =>
          rw [hbeq] at h
          exact List.Mem.tail y (ih h)

private theorem forall_of_all {α : Type} {xs : List α} {p : α → Bool}
    (h : xs.all p = true) : ∀ x, x ∈ xs → p x = true := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      intro x hx
      cases hx with
      | head => exact h.1
      | tail _ htail => exact ih h.2 x htail

private theorem scanClause_conflict (σ : Assignment) (assign : List Lit) (c : CnfClause)
    (pending : Option Lit)
    (hvalid : AssignValid σ assign)
    (hscan : scanClause assign c pending = .conflict) :
    pending = none ∧ ∀ l, l ∈ c → evalLit σ l = false := by
  induction c generalizing pending with
  | nil =>
      cases pending with
      | none => exact ⟨rfl, fun _ h => nomatch h⟩
      | some _ => simp [scanClause] at hscan
  | cons l ls ih =>
      simp only [scanClause] at hscan
      split at hscan
      · cases hscan
      · split at hscan
        · rename_i hneg_mem
          have hmem : -l ∈ assign := mem_of_contains_int hneg_mem
          have hl_false : evalLit σ l = false :=
            evalLit_false_of_neg_true σ l (hvalid (-l) hmem)
          have ⟨hpend, hrest⟩ := ih pending hscan
          refine ⟨hpend, fun l' hl' => ?_⟩
          cases hl' with
          | head => exact hl_false
          | tail _ htail => exact hrest l' htail
        · cases pending with
          | none =>
              have ⟨hcontra, _⟩ := ih (some l) hscan
              cases hcontra
          | some p =>
              dsimp only at hscan
              by_cases hpl : (p == l) = true
              · rw [if_pos hpl] at hscan
                have ⟨hcontra, _⟩ := ih (some p) hscan
                cases hcontra
              · rw [if_neg hpl] at hscan
                cases hscan

private theorem scanClause_unit (σ : Assignment) (assign : List Lit) (c : CnfClause)
    (pending : Option Lit) (u : Lit)
    (hvalid : AssignValid σ assign)
    (hscan : scanClause assign c pending = .unit u) :
    (∀ p, pending = some p → p = u) ∧
    (∀ l, l ∈ c → evalLit σ l = true → l = u) := by
  induction c generalizing pending with
  | nil =>
      cases pending with
      | none => simp [scanClause] at hscan
      | some p =>
          simp only [scanClause, ClauseStatus.unit.injEq] at hscan
          exact ⟨fun q hq => (by cases hq; exact hscan), fun _ h => nomatch h⟩
  | cons l ls ih =>
      simp only [scanClause] at hscan
      split at hscan
      · cases hscan
      · split at hscan
        · rename_i hneg_mem
          have hmem : -l ∈ assign := mem_of_contains_int hneg_mem
          have hl_false : evalLit σ l = false :=
            evalLit_false_of_neg_true σ l (hvalid (-l) hmem)
          have ⟨hpend, hrest⟩ := ih pending hscan
          refine ⟨hpend, fun l' hl' htrue => ?_⟩
          cases hl' with
          | head =>
              rw [hl_false] at htrue
              cases htrue
          | tail _ htail => exact hrest l' htail htrue
        · cases pending with
          | none =>
              have ⟨hpend, hrest⟩ := ih (some l) hscan
              have hlu : l = u := hpend l rfl
              refine ⟨fun _ h => (by cases h), fun l' hl' htrue => ?_⟩
              cases hl' with
              | head => exact hlu
              | tail _ htail => exact hrest l' htail htrue
          | some p =>
              dsimp only at hscan
              by_cases hpl : (p == l) = true
              · rw [if_pos hpl] at hscan
                have hpeq : p = l := eq_of_beq hpl
                have ⟨hpend, hrest⟩ := ih (some p) hscan
                have hpu : p = u := hpend p rfl
                refine ⟨hpend, fun l' hl' htrue => ?_⟩
                cases hl' with
                | head => exact hpeq.symm.trans hpu
                | tail _ htail => exact hrest l' htail htrue
              · rw [if_neg hpl] at hscan
                cases hscan

private theorem propagateHints_unsat (σ : Assignment) (db : List (Nat × CnfClause))
    (assign : List Lit) (hints : List Nat)
    (hdb : SatisfiesDb σ db)
    (hvalid : AssignValid σ assign)
    (hprop : propagateHints db assign hints = true) : False := by
  induction hints generalizing assign with
  | nil => simp [propagateHints] at hprop
  | cons h hs ih =>
      simp only [propagateHints] at hprop
      cases hfind : db.find? (fun entry => entry.1 == h) with
      | none =>
          rw [hfind] at hprop
          cases hprop
      | some entry =>
          rw [hfind] at hprop
          have hmem_db : entry ∈ db := List.mem_of_find?_eq_some hfind
          rcases entry with ⟨cid, c⟩
          dsimp only at hprop
          have hsat_c : SatisfiesClause σ c := hdb (cid, c) hmem_db
          rcases hsat_c with ⟨l, hl_mem, hl_true⟩
          cases hscan : scanClause assign c none with
          | sat =>
              rw [hscan] at hprop
              cases hprop
          | openClause =>
              rw [hscan] at hprop
              cases hprop
          | conflict =>
              have ⟨_, hall_false⟩ := scanClause_conflict σ assign c none hvalid hscan
              have hl_false := hall_false l hl_mem
              rw [hl_false] at hl_true
              cases hl_true
          | unit u =>
              rw [hscan] at hprop
              have ⟨_, hunit⟩ := scanClause_unit σ assign c none u hvalid hscan
              have hlu : l = u := hunit l hl_mem hl_true
              have hu_true : evalLit σ u = true := hlu ▸ hl_true
              have hvalid' : AssignValid σ (u :: assign) := by
                intro l' hl'
                cases hl' with
                | head => exact hu_true
                | tail _ htail => exact hvalid l' htail
              exact ih (u :: assign) hvalid' hprop

private theorem checkStep_sound (σ : Assignment) (db : List (Nat × CnfClause)) (lastId : Nat)
    (step : LratStep) (db' : List (Nat × CnfClause)) (lastId' : Nat)
    (hdb : SatisfiesDb σ db)
    (hstep : checkStep db lastId step = some (db', lastId')) :
    SatisfiesDb σ db' := by
  cases step with
  | del cid ids =>
      simp only [checkStep] at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hstep
          intro entry hentry
          have hmem : entry ∈ db := (List.mem_filter.mp hentry).1
          exact hdb entry hmem
  | add cid lits hints =>
      simp only [checkStep] at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · rename_i hne_zero_neg hprop_neg
            have hall_nz : lits.all (fun l => l != 0) = true := by
              cases h : lits.all (fun l => l != 0) with
              | true => rfl
              | false => simp [h] at hne_zero_neg
            have hprop : propagateHints db (lits.map (fun l => -l)) hints = true := by
              cases h : propagateHints db (lits.map (fun l => -l)) hints with
              | true => rfl
              | false => simp [h] at hprop_neg
            cases hstep
            have hsat_lits : SatisfiesClause σ lits := by
              apply Classical.byContradiction
              intro hnot_sat
              have hvalid : AssignValid σ (lits.map (fun l => -l)) := by
                intro l' hl'
                rcases List.mem_map.mp hl' with ⟨l, hl_mem, rfl⟩
                have hl_nz_b : (l != 0) = true := forall_of_all hall_nz l hl_mem
                have hl_nz : l ≠ 0 := by
                  intro heq
                  subst heq
                  simp at hl_nz_b
                have hl_false : evalLit σ l = false := by
                  cases hv : evalLit σ l with
                  | false => rfl
                  | true => exact False.elim (hnot_sat ⟨l, hl_mem, hv⟩)
                rw [evalLit_neg_of_ne_zero σ l hl_nz, hl_false]
                rfl
              exact propagateHints_unsat σ db (lits.map (fun l => -l)) hints hdb hvalid hprop
            intro entry hentry
            cases hentry with
            | head => exact hsat_lits
            | tail _ htail => exact hdb entry htail

private theorem checkLratDb_sound (σ : Assignment) (db : List (Nat × CnfClause))
    (lastId : Nat) (steps : List LratStep)
    (hdb : SatisfiesDb σ db)
    (hcheck : checkLratDb db lastId steps = true) : False := by
  induction steps generalizing db lastId with
  | nil => simp [checkLratDb] at hcheck
  | cons s rest ih =>
      cases rest with
      | nil =>
          simp only [checkLratDb] at hcheck
          cases hs : checkStep db lastId s with
          | none =>
              rw [hs] at hcheck
              cases hcheck
          | some res =>
              rcases res with ⟨db', lastId'⟩
              rw [hs] at hcheck
              cases s with
              | del _ _ => cases hcheck
              | add cid lits hints =>
                  cases lits with
                  | cons _ _ => cases hcheck
                  | nil =>
                      have hdb' := checkStep_sound σ db lastId (.add cid [] hints) db' lastId' hdb hs
                      simp only [checkStep] at hs
                      split at hs
                      · cases hs
                      · split at hs
                        · cases hs
                        · split at hs
                          · cases hs
                          · simp only [Option.some.injEq, Prod.mk.injEq] at hs
                            rcases hs with ⟨hdb_eq, _⟩
                            subst hdb_eq
                            have hsat_empty : SatisfiesClause σ [] :=
                              hdb' (cid, []) (List.Mem.head db)
                            rcases hsat_empty with ⟨_, hmem, _⟩
                            cases hmem
      | cons s₂ rest' =>
          simp only [checkLratDb] at hcheck
          cases hs : checkStep db lastId s with
          | none =>
              rw [hs] at hcheck
              cases hcheck
          | some res =>
              rcases res with ⟨db', lastId'⟩
              rw [hs] at hcheck
              have hdb' := checkStep_sound σ db lastId s db' lastId' hdb hs
              exact ih db' lastId' hdb' hcheck

private theorem satisfiesDb_initDbAux (σ : Assignment) (nextId : Nat) (cnf : CnfFormula)
    (hsat : SatisfiesAssignment σ cnf) : SatisfiesDb σ (initDbAux nextId cnf) := by
  induction cnf generalizing nextId with
  | nil => intro entry h; cases h
  | cons c cs ih =>
      intro entry hentry
      simp only [initDbAux] at hentry
      cases hentry with
      | head => exact hsat c (List.Mem.head cs)
      | tail _ htail =>
          exact ih (nextId + 1) (fun c' hc' => hsat c' (List.Mem.tail c hc')) entry htail

/-- Main LRAT soundness theorem:
    whenever the executable pure-Init checker `checkLrat cnf steps` returns `true`,
    the CNF formula `cnf` is mathematically `Unsatisfiable`. -/
theorem checkLrat_sound (cnf : CnfFormula) (steps : List LratStep)
    (h : checkLrat cnf steps = true) :
    Unsatisfiable cnf := by
  intro σ hsat
  exact checkLratDb_sound σ (initDb cnf) cnf.length steps
    (satisfiesDb_initDbAux σ 1 cnf hsat) h

end ProofOven.Kernel.Lrat
