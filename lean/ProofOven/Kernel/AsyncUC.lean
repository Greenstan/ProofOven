/-
  ProofOven.Kernel.AsyncUC
  Pure-Init Tier-A re-entrant Asynchronous Universal Composability (UC) semantics:
    1. Explicit session IDs (`SessionId`), party IDs (`PartyId`), re-entrant activation
       tokens (`ActivationToken`), disjoint per-machine coin tapes (`CoinTape` / `TapeVec`),
       and adversarial scheduling orders (`Sched`).
    2. Strict two-port separation (`IOIn ⊕ AdvIn`, `IOOut ⊕ AdvOut`) where honest I/O ports
       connect directly between `Z` and `π`/`F` and simulators/adversaries (`AsyncAdapter`)
       are strictly confined to the adversarial/network port via `liftAdvAdapter` (fixing
       `R2-LEAN-07`).
    3. Strict randomness separation: environment `Z` receives its own `coinsZ : CoinTape`
       while each machine/adapter/session receives independent `TapeVec` coin tapes (fixing
       the shared-`CoinTape` flaw in `R2-LEAN-07`).
    4. Exact rational distinguishing advantage (`distAdv : NonNegRat`) over independent
       `zBits`-bit environment coins and `mBits`-bit per-machine tapes, with mechanized
       proofs of:
         - `async_uc_refl`: reflexivity with 0 loss
         - `async_uc_trans`: transitivity with exact additive `NonNegRat.add` loss
         - `async_uc_dummy_adversary`: Canetti dummy-adversary equivalence theorem
         - `async_uc_composition_theorem`: Universal Composition (`ε₁ + ε₂`)
         - `async_uc_multi_session_hybrid`: `m`-session concurrent composition (`m * ε`)
         - `broken_secret_leak_not_uc_realizes`: non-vacuity witness showing a secret-leaking
           protocol CANNOT UC-realize an ideal null functionality under any adversarial-port `Sim`.

  Tier-A kernel module: zero Mathlib imports, ZERO `sorry`, ZERO custom axioms.
-/

import ProofOven.Kernel.HopProof

namespace ProofOven.Kernel.AsyncUC

open ProofOven.Kernel

/-!
## 1. Asynchronous UC Primitives (`SessionId`, `PartyId`, `ActivationToken`, `CoinTape`, `TapeVec`, `Sched`)
-/

/-- Session identifier for concurrent multi-session multiplexing. -/
abbrev SessionId := Nat

/-- Party / interactive Turing machine instance identifier. -/
abbrev PartyId := Nat

/-- Explicit infinite boolean coin tape. -/
abbrev CoinTape := Nat → Bool

/-- Vector of `n` independent boolean coin tapes assigned to a machine or adapter. -/
abbrev TapeVec (n : Nat) := Fin n → CoinTape

def emptyTapes : TapeVec 0 := fun i => Fin.elim0 i

def consTape {n : Nat} (c : CoinTape) (rest : TapeVec n) : TapeVec (n + 1) :=
  fun i => if h : i.val = 0 then c else rest ⟨i.val - 1, by omega⟩

def appendTapes {m n : Nat} (t₁ : TapeVec m) (t₂ : TapeVec n) : TapeVec (m + n) :=
  fun i => if h : i.val < m then t₁ ⟨i.val, h⟩ else t₂ ⟨i.val - m, by omega⟩

def splitLeft {m n : Nat} (t : TapeVec (m + n)) : TapeVec m :=
  fun i => t ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩

def splitRight {m n : Nat} (t : TapeVec (m + n)) : TapeVec n :=
  fun j => t ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩

def castTapes {m n : Nat} (h : m = n) (t : TapeVec m) : TapeVec n :=
  fun i => t ⟨i.val, h ▸ i.isLt⟩

theorem splitLeft_appendTapes {m n : Nat} (t₁ : TapeVec m) (t₂ : TapeVec n) :
    splitLeft (appendTapes t₁ t₂) = t₁ := by
  funext i
  simp only [splitLeft, appendTapes, i.isLt, ↓reduceDIte]

theorem splitRight_appendTapes {m n : Nat} (t₁ : TapeVec m) (t₂ : TapeVec n) :
    splitRight (appendTapes t₁ t₂) = t₂ := by
  funext j
  simp only [splitRight, appendTapes]
  have hnot : ¬ (m + j.val < m) := by omega
  simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]

theorem appendTapes_split {m n : Nat} (t : TapeVec (m + n)) :
    appendTapes (splitLeft t) (splitRight t) = t := by
  funext i
  simp only [appendTapes, splitLeft, splitRight]
  split
  · rfl
  · next h =>
      exact congrArg t (Fin.ext (by dsimp only; omega))

theorem appendTapes_zero_left {n : Nat} (t : TapeVec n) :
    appendTapes emptyTapes t = castTapes (Nat.zero_add n).symm t := by
  funext i
  simp only [appendTapes, castTapes, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]

theorem appendTapes_cons {m n : Nat} (c : CoinTape) (t₁ : TapeVec m) (t₂ : TapeVec n) :
    appendTapes (consTape c t₁) t₂ =
      castTapes (Nat.succ_add m n).symm (consTape c (appendTapes t₁ t₂)) := by
  funext i
  simp only [appendTapes, consTape, castTapes]
  by_cases h0 : i.val = 0
  · have hlt : i.val < m + 1 := by omega
    rw [dif_pos hlt, dif_pos h0, dif_pos h0]
  · simp only [h0, ↓reduceDIte]
    by_cases hlt : i.val < m + 1
    · have hlt' : i.val - 1 < m := by omega
      simp only [hlt, hlt', ↓reduceDIte]
    · have hlt' : ¬ (i.val - 1 < m) := by omega
      simp only [hlt, hlt', ↓reduceDIte]
      exact congrArg t₂ (Fin.ext (by dsimp only; omega))

/-- Directed asynchronous message tagged with session and sender/receiver party IDs. -/
structure AsyncMsg (Payload : Type) where
  sid     : SessionId
  src     : PartyId
  dst     : PartyId
  payload : Payload
  deriving DecidableEq, Repr

/-- Re-entrant activation token tracking remaining activation budget, pending asynchronous
    message queue, and currently activated party. -/
structure ActivationToken (Payload : Type) where
  budget      : Nat
  pending     : List (AsyncMsg Payload)
  activeParty : Option PartyId
  deriving DecidableEq, Repr

/-- Adversarial message-delivery scheduling order (`pickIdx step queueLen` selects which
    queued message to deliver next, modulo `queueLen`) and scheduler coins. -/
structure Sched where
  pickIdx    : Nat → Nat → Nat
  schedCoins : CoinTape

namespace ActivationToken

def init {Payload : Type} (budget : Nat) : ActivationToken Payload :=
  { budget := budget, pending := [], activeParty := none }

def enqueue {Payload : Type} (tok : ActivationToken Payload) (msg : AsyncMsg Payload) :
    ActivationToken Payload :=
  { tok with pending := tok.pending ++ [msg] }

def enqueueOpt {Payload : Type} (tok : ActivationToken Payload) :
    Option (AsyncMsg Payload) → ActivationToken Payload
  | none     => tok
  | some msg => tok.enqueue msg

/-- Remove and return the `idx`-th element of a list (clamped to the last element if out of range). -/
def popAt {α : Type} : Nat → List α → (Option α × List α)
  | _, []       => (none, [])
  | 0, x :: xs  => (some x, xs)
  | _ + 1, [x]  => (some x, [])
  | n + 1, x :: y :: rest =>
      let (res, tail) := popAt n (y :: rest)
      (res, x :: tail)

/-- Adversarially pop the next pending message according to `sched`, updating `activeParty`. -/
def deliver {Payload : Type} (tok : ActivationToken Payload) (sched : Sched) (step : Nat) :
    (ActivationToken Payload × Option (AsyncMsg Payload)) :=
  match tok.pending with
  | [] => ({ tok with activeParty := none }, none)
  | xs =>
      let idx := sched.pickIdx step xs.length % xs.length
      let (optMsg, rest) := popAt idx xs
      let nextParty := optMsg.map (fun m => m.dst)
      ({ tok with pending := rest, activeParty := nextParty }, optMsg)

def decBudget {Payload : Type} (tok : ActivationToken Payload) : ActivationToken Payload :=
  { tok with budget := tok.budget - 1 }

theorem popAt_singleton {α : Type} (n : Nat) (x : α) :
    popAt n [x] = (some x, []) := by
  cases n <;> rfl

theorem deliver_empty_enqueueOpt {Payload : Type} (budget : Nat) (ap : Option PartyId)
    (optMsg : Option (AsyncMsg Payload)) (sched : Sched) (step : Nat) :
    let tok : ActivationToken Payload := { budget := budget, pending := [], activeParty := ap }
    (tok.enqueueOpt optMsg).deliver sched step =
      ({ budget := budget, pending := [], activeParty := optMsg.map (fun m => m.dst) }, optMsg) := by
  cases optMsg with
  | none =>
      simp only [enqueueOpt, deliver, Option.map_none']
  | some msg =>
      simp only [enqueueOpt, enqueue, List.nil_append, deliver, List.length_singleton,
        Nat.mod_one, popAt_singleton, Option.map_some']

end ActivationToken

/-!
## 2. Step-Indexed Asynchronous Reactive Machines, Environments & Adapters
    with Strict Randomness Separation (`coinsZ` vs `tapesM`)
-/

/-- Step-indexed interactive Turing machine / reactive resumption state machine with
    `numTapes` dedicated independent coin tapes (strictly disjoint from the environment's
    `coinsZ`), adversarial scheduler, activation budget, and directed message input. -/
structure AsyncMachine (EnvIn EnvOut : Type) where
  State    : Type
  init     : State
  numTapes : Nat := 1
  step     : State → TapeVec numTapes → Sched → Nat → AsyncMsg EnvIn → (State × Option EnvOut)

/-- Interactive distinguishing environment `Z` interacting with an `AsyncMachine EnvIn EnvOut`
    using ONLY its own private `coinsZ : CoinTape` (never seeing the protocol's `TapeVec`),
    returning a final boolean decision bit. -/
structure AsyncEnv (EnvIn EnvOut : Type) where
  State  : Type
  init   : State
  next   : State → CoinTape → Sched → Option EnvOut → (State × Option (AsyncMsg EnvIn))
  decide : State → Bool

/-- Step-indexed execution loop of an `AsyncMachine` interacting with environment `Z`
    under schedule `sched`, with strictly separated environment coins `coinsZ` and
    machine coin-tape vector `tapesM`. -/
def runAsyncLoop {EnvIn EnvOut : Type}
    (M : AsyncMachine EnvIn EnvOut) (Z : AsyncEnv EnvIn EnvOut)
    (sched : Sched) (coinsZ : CoinTape) (tapesM : TapeVec M.numTapes) :
    Nat → Z.State → M.State → ActivationToken EnvIn → Option EnvOut → Bool
  | 0, zState, _, _, _ => Z.decide zState
  | fuel + 1, zState, mState, tok, lastOut =>
      let (zState1, optNewMsg) := Z.next zState coinsZ sched lastOut
      let tok1 := tok.enqueueOpt optNewMsg
      let (tok2, optDelivered) := tok1.deliver sched (fuel + 1)
      let tok3 := tok2.decBudget
      match optDelivered with
      | none =>
          runAsyncLoop M Z sched coinsZ tapesM fuel zState1 mState tok3 none
      | some msg =>
          let (mState1, optOut) := M.step mState tapesM sched tok2.budget msg
          runAsyncLoop M Z sched coinsZ tapesM fuel zState1 mState1 tok3 optOut

/-- Run `M` with environment `Z` for `N` activation steps under schedule `sched`,
    environment coins `coinsZ`, and independent machine coin tapes `tapesM`. -/
def runAsync {EnvIn EnvOut : Type}
    (M : AsyncMachine EnvIn EnvOut) (Z : AsyncEnv EnvIn EnvOut)
    (sched : Sched) (N : Nat) (coinsZ : CoinTape) (tapesM : TapeVec M.numTapes) : Bool :=
  runAsyncLoop M Z sched coinsZ tapesM N Z.init M.init (ActivationToken.init N) none

/-- Composable reactive adapter (protocol wrapper, adversarial-port simulator, or adversary)
    carrying its own `numTapes` independent coin tapes. In `AsyncUC_Realizes`, simulators
    are strictly confined to the adversarial port via `liftAdvAdapter`. -/
structure AsyncAdapter (In₁ Out₁ In₂ Out₂ : Type) where
  State    : Type
  init     : State
  numTapes : Nat := 1
  onIn     : State → TapeVec numTapes → Sched → AsyncMsg In₁ → (State × Option (AsyncMsg In₂))
  onOut    : State → TapeVec numTapes → Sched → Out₂ → (State × Option Out₁)

/-- Identity forwarding adapter (0 fresh coin tapes; used for reflexivity and Canetti's
    dummy adversary on the adversarial port). -/
def idAdapter (In Out : Type) : AsyncAdapter In Out In Out where
  State    := Unit
  init     := ()
  numTapes := 0
  onIn     := fun s _ _ msg => (s, some msg)
  onOut    := fun s _ _ out => (s, some out)

/-- Sequential composition of two reactive adapters `W₁ ∘ W₂` with disjoint coin-tape vectors
    (`W₁.numTapes + W₂.numTapes`). -/
def compAdapter {In₁ Out₁ In₂ Out₂ In₃ Out₃ : Type}
    (W₁ : AsyncAdapter In₁ Out₁ In₂ Out₂)
    (W₂ : AsyncAdapter In₂ Out₂ In₃ Out₃) :
    AsyncAdapter In₁ Out₁ In₃ Out₃ where
  State    := W₁.State × W₂.State
  init     := (W₁.init, W₂.init)
  numTapes := W₁.numTapes + W₂.numTapes
  onIn     := fun (s₁, s₂) tapes sched msg₁ =>
    let t₁ := splitLeft tapes
    let t₂ := splitRight tapes
    let (s₁', optMsg₂) := W₁.onIn s₁ t₁ sched msg₁
    match optMsg₂ with
    | none      => ((s₁', s₂), none)
    | some msg₂ =>
        let (s₂', optMsg₃) := W₂.onIn s₂ t₂ sched msg₂
        ((s₁', s₂'), optMsg₃)
  onOut    := fun (s₁, s₂) tapes sched out₃ =>
    let t₁ := splitLeft tapes
    let t₂ := splitRight tapes
    let (s₂', optOut₂) := W₂.onOut s₂ t₂ sched out₃
    match optOut₂ with
    | none      => ((s₁, s₂'), none)
    | some out₂ =>
        let (s₁', optOut₁) := W₁.onOut s₁ t₁ sched out₂
        ((s₁', s₂'), optOut₁)

/-- Reactive machine composition `AsyncComp W M`: attaches adapter `W` on top of inner
    machine `M`, assigning disjoint coin-tape vectors (`W.numTapes` for `W`, `M.numTapes` for `M`). -/
def AsyncComp {In₁ Out₁ In₂ Out₂ : Type}
    (W : AsyncAdapter In₁ Out₁ In₂ Out₂) (M : AsyncMachine In₂ Out₂) :
    AsyncMachine In₁ Out₁ where
  State    := W.State × M.State
  init     := (W.init, M.init)
  numTapes := W.numTapes + M.numTapes
  step     := fun (wState, mState) tapes sched bud msg₁ =>
    let tW := splitLeft tapes
    let tM := splitRight tapes
    let (wState1, optMsg₂) := W.onIn wState tW sched msg₁
    match optMsg₂ with
    | none      => ((wState1, mState), none)
    | some msg₂ =>
        let (mState1, optOut₂) := M.step mState tM sched bud msg₂
        match optOut₂ with
        | none      => ((wState1, mState1), none)
        | some out₂ =>
            let (wState2, optOut₁) := W.onOut wState1 tW sched out₂
            ((wState2, mState1), optOut₁)

/-- Absorb reactive adapter `W` (with fixed independent coin-tape vector `tW`) into
    environment `Z` (which keeps its own `coinsZ`), yielding a reduction environment
    `wrapEnv W tW Z N` interacting directly with the inner interface `(In₂, Out₂)`. -/
def wrapEnv {In₁ Out₁ In₂ Out₂ : Type}
    (W : AsyncAdapter In₁ Out₁ In₂ Out₂) (tW : TapeVec W.numTapes)
    (Z : AsyncEnv In₁ Out₁) (N : Nat) :
    AsyncEnv In₂ Out₂ where
  State := Z.State × W.State × ActivationToken In₁ × Nat
  init  := (Z.init, W.init, ActivationToken.init N, N)
  next  := fun (zState, wState, tok₁, rem) coinsZ sched lastOut₂ =>
    let (wState1, lastOut₁) :=
      match lastOut₂ with
      | none      => (wState, none)
      | some out₂ => W.onOut wState tW sched out₂
    let (zState1, optNewMsg₁) := Z.next zState coinsZ sched lastOut₁
    let tok₁' := tok₁.enqueueOpt optNewMsg₁
    let (tok₁'', optDelivered₁) := tok₁'.deliver sched rem
    let tok₁''' := tok₁''.decBudget
    match optDelivered₁ with
    | none => ((zState1, wState1, tok₁''', rem - 1), none)
    | some msg₁ =>
        let (wState2, optMsg₂) := W.onIn wState1 tW sched msg₁
        ((zState1, wState2, tok₁''', rem - 1), optMsg₂)
  decide := fun (zState, _, _, _) => Z.decide zState

/-!
## 3. Exact Two-Port Lifting (`liftIOAdapter`, `liftAdvAdapter`) & Structural Execution Equivalences
-/

/-- Lift an I/O-port hybrid protocol `ρ` (`OuterIO ↔ SubIO`) to the two-port interface
    `(OuterIO ⊕ AdvIn, OuterIOOut ⊕ AdvOut)`, leaving adversarial-port messages untouched. -/
def liftIOAdapter {OuterIOIn OuterIOOut SubIOIn SubIOOut AdvIn AdvOut : Type}
    (ρ : AsyncAdapter OuterIOIn OuterIOOut SubIOIn SubIOOut) :
    AsyncAdapter (OuterIOIn ⊕ AdvIn) (OuterIOOut ⊕ AdvOut) (SubIOIn ⊕ AdvIn) (SubIOOut ⊕ AdvOut) where
  State    := ρ.State
  init     := ρ.init
  numTapes := ρ.numTapes
  onIn     := fun s tapes sched msg =>
    match msg.payload with
    | .inl io =>
        let (s', optSub) := ρ.onIn s tapes sched ⟨msg.sid, msg.src, msg.dst, io⟩
        (s', optSub.map (fun m => ⟨m.sid, m.src, m.dst, .inl m.payload⟩))
    | .inr adv =>
        (s, some ⟨msg.sid, msg.src, msg.dst, .inr adv⟩)
  onOut    := fun s tapes sched out =>
    match out with
    | .inl subOut =>
        let (s', optOuter) := ρ.onOut s tapes sched subOut
        (s', optOuter.map Sum.inl)
    | .inr advOut =>
        (s, some (.inr advOut))

/-- Lift an adversarial-port simulator or adversary `Sim` (`AdvIn₁ ↔ AdvIn₂`, `AdvOut₂ ↔ AdvOut₁`)
    to the two-port interface `(IOIn ⊕ AdvIn₁, IOOut ⊕ AdvOut₁)`, strictly leaving ALL honest
    I/O-port messages (`.inl`) untouched and transparent (dummy parties). -/
def liftAdvAdapter {IOIn IOOut AdvIn₁ AdvOut₁ AdvIn₂ AdvOut₂ : Type}
    (Sim : AsyncAdapter AdvIn₁ AdvOut₁ AdvIn₂ AdvOut₂) :
    AsyncAdapter (IOIn ⊕ AdvIn₁) (IOOut ⊕ AdvOut₁) (IOIn ⊕ AdvIn₂) (IOOut ⊕ AdvOut₂) where
  State    := Sim.State
  init     := Sim.init
  numTapes := Sim.numTapes
  onIn     := fun s tapes sched msg =>
    match msg.payload with
    | .inl io =>
        (s, some ⟨msg.sid, msg.src, msg.dst, .inl io⟩)
    | .inr adv =>
        let (s', optAdv) := Sim.onIn s tapes sched ⟨msg.sid, msg.src, msg.dst, adv⟩
        (s', optAdv.map (fun m => ⟨m.sid, m.src, m.dst, .inr m.payload⟩))
  onOut    := fun s tapes sched out =>
    match out with
    | .inl ioOut =>
        (s, some (.inl ioOut))
    | .inr advOut =>
        let (s', optOuterAdv) := Sim.onOut s tapes sched advOut
        (s', optOuterAdv.map Sum.inr)

private theorem runAsyncLoop_idAdapter {In Out : Type}
    (M : AsyncMachine In Out) (Z : AsyncEnv In Out)
    (sched : Sched) (coinsZ : CoinTape) (tM : TapeVec M.numTapes) :
    ∀ (fuel : Nat) (zState : Z.State) (mState : M.State)
      (tok : ActivationToken In) (lastOut : Option Out),
      runAsyncLoop (AsyncComp (idAdapter In Out) M) Z sched coinsZ
        (appendTapes emptyTapes tM) fuel zState ((), mState) tok lastOut =
      runAsyncLoop M Z sched coinsZ tM fuel zState mState tok lastOut
  | 0, _, _, _, _ => rfl
  | fuel + 1, zState, mState, tok, lastOut => by
      unfold runAsyncLoop
      dsimp only
      cases hdel : ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).2 with
      | none =>
          exact runAsyncLoop_idAdapter M Z sched coinsZ tM fuel _ mState _ none
      | some msg =>
          dsimp only [AsyncComp, idAdapter]
          rw [splitRight_appendTapes]
          cases hstep : (M.step mState tM sched
              ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).1.budget msg).2 with
          | none =>
              exact runAsyncLoop_idAdapter M Z sched coinsZ tM fuel _ _ _ none
          | some out =>
              exact runAsyncLoop_idAdapter M Z sched coinsZ tM fuel _ _ _ (some out)

private theorem runAsyncLoop_liftAdv_id {IOIn IOOut AdvIn AdvOut : Type}
    (M : AsyncMachine (IOIn ⊕ AdvIn) (IOOut ⊕ AdvOut))
    (Z : AsyncEnv (IOIn ⊕ AdvIn) (IOOut ⊕ AdvOut))
    (sched : Sched) (coinsZ : CoinTape) (tM : TapeVec M.numTapes) :
    ∀ (fuel : Nat) (zState : Z.State) (mState : M.State)
      (tok : ActivationToken (IOIn ⊕ AdvIn)) (lastOut : Option (IOOut ⊕ AdvOut)),
      runAsyncLoop (AsyncComp (liftAdvAdapter (idAdapter AdvIn AdvOut)) M) Z sched coinsZ
        (appendTapes emptyTapes tM) fuel zState ((), mState) tok lastOut =
      runAsyncLoop M Z sched coinsZ tM fuel zState mState tok lastOut
  | 0, _, _, _, _ => rfl
  | fuel + 1, zState, mState, tok, lastOut => by
      unfold runAsyncLoop
      dsimp only
      cases hdel : ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).2 with
      | none =>
          exact runAsyncLoop_liftAdv_id M Z sched coinsZ tM fuel _ mState _ none
      | some msg =>
          cases msg with
          | mk sid src dst payload =>
              cases payload with
              | inl io =>
                  dsimp only [AsyncComp, liftAdvAdapter, idAdapter]
                  rw [splitRight_appendTapes]
                  cases hstep : (M.step mState tM sched
                      ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).1.budget
                      ⟨sid, src, dst, .inl io⟩).2 with
                  | none =>
                      exact runAsyncLoop_liftAdv_id M Z sched coinsZ tM fuel _ _ _ none
                  | some outVal =>
                      cases outVal with
                      | inl ioOut =>
                          exact runAsyncLoop_liftAdv_id M Z sched coinsZ tM fuel _ _ _ (some (.inl ioOut))
                      | inr advOut =>
                          exact runAsyncLoop_liftAdv_id M Z sched coinsZ tM fuel _ _ _ (some (.inr advOut))
              | inr adv =>
                  dsimp only [AsyncComp, liftAdvAdapter, idAdapter]
                  simp only [splitRight_appendTapes, Option.map_some']
                  cases hstep : (M.step mState tM sched
                      ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).1.budget
                      ⟨sid, src, dst, .inr adv⟩).2 with
                  | none =>
                      exact runAsyncLoop_liftAdv_id M Z sched coinsZ tM fuel _ _ _ none
                  | some outVal =>
                      cases outVal with
                      | inl ioOut =>
                          exact runAsyncLoop_liftAdv_id M Z sched coinsZ tM fuel _ _ _ (some (.inl ioOut))
                      | inr advOut =>
                          exact runAsyncLoop_liftAdv_id M Z sched coinsZ tM fuel _ _ _ (some (.inr advOut))

theorem runAsync_liftAdv_id {IOIn IOOut AdvIn AdvOut : Type}
    (M : AsyncMachine (IOIn ⊕ AdvIn) (IOOut ⊕ AdvOut))
    (Z : AsyncEnv (IOIn ⊕ AdvIn) (IOOut ⊕ AdvOut))
    (sched : Sched) (N : Nat) (coinsZ : CoinTape) (tM : TapeVec M.numTapes) :
    runAsync (AsyncComp (liftAdvAdapter (idAdapter AdvIn AdvOut)) M) Z sched N
      coinsZ (appendTapes emptyTapes tM) =
    runAsync M Z sched N coinsZ tM :=
  runAsyncLoop_liftAdv_id M Z sched coinsZ tM N Z.init M.init (ActivationToken.init N) none

private theorem runAsyncLoop_compAdapter {In₁ Out₁ In₂ Out₂ In₃ Out₃ : Type}
    (W₁ : AsyncAdapter In₁ Out₁ In₂ Out₂)
    (W₂ : AsyncAdapter In₂ Out₂ In₃ Out₃)
    (M : AsyncMachine In₃ Out₃) (Z : AsyncEnv In₁ Out₁)
    (sched : Sched) (coinsZ : CoinTape)
    (t₁ : TapeVec W₁.numTapes) (t₂ : TapeVec W₂.numTapes) (tM : TapeVec M.numTapes) :
    ∀ (fuel : Nat) (zState : Z.State) (w₁ : W₁.State) (w₂ : W₂.State) (m : M.State)
      (tok : ActivationToken In₁) (lastOut : Option Out₁),
      runAsyncLoop (AsyncComp (compAdapter W₁ W₂) M) Z sched coinsZ
        (appendTapes (appendTapes t₁ t₂) tM) fuel zState ((w₁, w₂), m) tok lastOut =
      runAsyncLoop (AsyncComp W₁ (AsyncComp W₂ M)) Z sched coinsZ
        (appendTapes t₁ (appendTapes t₂ tM)) fuel zState (w₁, (w₂, m)) tok lastOut
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, zState, w₁, w₂, m, tok, lastOut => by
      unfold runAsyncLoop
      dsimp only
      cases hdel : ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).2 with
      | none =>
          exact runAsyncLoop_compAdapter W₁ W₂ M Z sched coinsZ t₁ t₂ tM fuel _ w₁ w₂ m _ none
      | some msg₁ =>
          let bud := ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).1.budget
          let stepL := (AsyncComp (compAdapter W₁ W₂) M).step ((w₁, w₂), m)
            (appendTapes (appendTapes t₁ t₂) tM) sched bud msg₁
          let stepR := (AsyncComp W₁ (AsyncComp W₂ M)).step (w₁, (w₂, m))
            (appendTapes t₁ (appendTapes t₂ tM)) sched bud msg₁
          have hStep : stepL.1 = ((stepR.1.1, stepR.1.2.1), stepR.1.2.2) ∧ stepL.2 = stepR.2 := by
            dsimp only [stepL, stepR, AsyncComp, compAdapter]
            rw [splitLeft_appendTapes, splitRight_appendTapes,
                splitLeft_appendTapes, splitRight_appendTapes,
                splitLeft_appendTapes, splitRight_appendTapes,
                splitLeft_appendTapes, splitRight_appendTapes]
            cases h1 : (W₁.onIn w₁ t₁ sched msg₁).2 with
            | none => exact ⟨rfl, rfl⟩
            | some msg₂ =>
                dsimp only
                cases h2 : (W₂.onIn w₂ t₂ sched msg₂).2 with
                | none => exact ⟨rfl, rfl⟩
                | some msg₃ =>
                    dsimp only
                    cases hm : (M.step m tM sched bud msg₃).2 with
                    | none => exact ⟨rfl, rfl⟩
                    | some out₃ =>
                        dsimp only
                        cases ho2 : (W₂.onOut (W₂.onIn w₂ t₂ sched msg₂).1 t₂ sched out₃).2 with
                        | none => exact ⟨rfl, rfl⟩
                        | some out₂ => exact ⟨rfl, rfl⟩
          change
            runAsyncLoop (AsyncComp (compAdapter W₁ W₂) M) Z sched coinsZ
              (appendTapes (appendTapes t₁ t₂) tM) fuel _ stepL.1 _ stepL.2 =
            runAsyncLoop (AsyncComp W₁ (AsyncComp W₂ M)) Z sched coinsZ
              (appendTapes t₁ (appendTapes t₂ tM)) fuel _ stepR.1 _ stepR.2
          rw [hStep.1, hStep.2]
          exact runAsyncLoop_compAdapter W₁ W₂ M Z sched coinsZ t₁ t₂ tM fuel _
            stepR.1.1 stepR.1.2.1 stepR.1.2.2 _ stepR.2

private theorem runAsyncLoop_liftAdv_comp {IOIn IOOut A1 O1 A2 O2 A3 O3 : Type}
    (W₁ : AsyncAdapter A1 O1 A2 O2) (W₂ : AsyncAdapter A2 O2 A3 O3)
    (M : AsyncMachine (IOIn ⊕ A3) (IOOut ⊕ O3))
    (Z : AsyncEnv (IOIn ⊕ A1) (IOOut ⊕ O1))
    (sched : Sched) (coinsZ : CoinTape)
    (t₁ : TapeVec W₁.numTapes) (t₂ : TapeVec W₂.numTapes) (tM : TapeVec M.numTapes) :
    ∀ (fuel : Nat) (zState : Z.State) (w₁ : W₁.State) (w₂ : W₂.State) (m : M.State)
      (tok : ActivationToken (IOIn ⊕ A1)) (lastOut : Option (IOOut ⊕ O1)),
      runAsyncLoop (AsyncComp (liftAdvAdapter (compAdapter W₁ W₂)) M) Z sched coinsZ
        (appendTapes (appendTapes t₁ t₂) tM) fuel zState ((w₁, w₂), m) tok lastOut =
      runAsyncLoop (AsyncComp (liftAdvAdapter W₁) (AsyncComp (liftAdvAdapter W₂) M)) Z sched coinsZ
        (appendTapes t₁ (appendTapes t₂ tM)) fuel zState (w₁, (w₂, m)) tok lastOut
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, zState, w₁, w₂, m, tok, lastOut => by
      unfold runAsyncLoop
      dsimp only
      cases hdel : ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).2 with
      | none =>
          exact runAsyncLoop_liftAdv_comp W₁ W₂ M Z sched coinsZ t₁ t₂ tM fuel _ w₁ w₂ m _ none
      | some msg₁ =>
          let bud := ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).1.budget
          let stepL := (AsyncComp (liftAdvAdapter (compAdapter W₁ W₂)) M).step ((w₁, w₂), m)
            (appendTapes (appendTapes t₁ t₂) tM) sched bud msg₁
          let stepR := (AsyncComp (liftAdvAdapter W₁) (AsyncComp (liftAdvAdapter W₂) M)).step (w₁, (w₂, m))
            (appendTapes t₁ (appendTapes t₂ tM)) sched bud msg₁
          have hStep : stepL.1 = ((stepR.1.1, stepR.1.2.1), stepR.1.2.2) ∧ stepL.2 = stepR.2 := by
            cases msg₁ with
            | mk sid src dst payload =>
                cases payload with
                | inl io =>
                    dsimp only [stepL, stepR, AsyncComp, liftAdvAdapter, compAdapter]
                    simp only [splitLeft_appendTapes, splitRight_appendTapes]
                    cases hM : (M.step m tM sched bud ⟨sid, src, dst, .inl io⟩).2 with
                    | none => exact ⟨rfl, rfl⟩
                    | some outVal =>
                        cases outVal with
                        | inl ioOut => exact ⟨rfl, rfl⟩
                        | inr advOut =>
                            dsimp only
                            cases ho2 : (W₂.onOut w₂ t₂ sched advOut).2 with
                            | none => simp only [Option.map_none', and_self]
                            | some out₂ =>
                                simp only [Option.map_some']
                                cases ho1 : (W₁.onOut w₁ t₁ sched out₂).2 with
                                | none => simp only [Option.map_none', and_self]
                                | some out₁ => simp only [Option.map_some', and_self]
                | inr adv =>
                    dsimp only [stepL, stepR, AsyncComp, liftAdvAdapter, compAdapter]
                    simp only [splitLeft_appendTapes, splitRight_appendTapes]
                    cases h1 : (W₁.onIn w₁ t₁ sched ⟨sid, src, dst, adv⟩).2 with
                    | none => simp only [Option.map_none', and_self]
                    | some msg₂ =>
                        simp only [Option.map_some']
                        cases h2 : (W₂.onIn w₂ t₂ sched msg₂).2 with
                        | none => simp only [Option.map_none', and_self]
                        | some msg₃ =>
                            simp only [Option.map_some']
                            cases hM : (M.step m tM sched bud ⟨msg₃.sid, msg₃.src, msg₃.dst, .inr msg₃.payload⟩).2 with
                            | none => dsimp only; exact ⟨rfl, rfl⟩
                            | some outVal =>
                                dsimp only
                                cases outVal with
                                | inl ioOut => exact ⟨rfl, rfl⟩
                                | inr advOut =>
                                    dsimp only
                                    cases ho2 : (W₂.onOut (W₂.onIn w₂ t₂ sched msg₂).1 t₂ sched advOut).2 with
                                    | none => simp only [Option.map_none', and_self]
                                    | some out₂ =>
                                        simp only [Option.map_some']
                                        cases ho1 : (W₁.onOut (W₁.onIn w₁ t₁ sched ⟨sid, src, dst, adv⟩).1 t₁ sched out₂).2 with
                                        | none => simp only [Option.map_none', and_self]
                                        | some out₁ => simp only [Option.map_some', and_self]
          change
            runAsyncLoop (AsyncComp (liftAdvAdapter (compAdapter W₁ W₂)) M) Z sched coinsZ
              (appendTapes (appendTapes t₁ t₂) tM) fuel _ stepL.1 _ stepL.2 =
            runAsyncLoop (AsyncComp (liftAdvAdapter W₁) (AsyncComp (liftAdvAdapter W₂) M)) Z sched coinsZ
              (appendTapes t₁ (appendTapes t₂ tM)) fuel _ stepR.1 _ stepR.2
          rw [hStep.1, hStep.2]
          exact runAsyncLoop_liftAdv_comp W₁ W₂ M Z sched coinsZ t₁ t₂ tM fuel _
            stepR.1.1 stepR.1.2.1 stepR.1.2.2 _ stepR.2

theorem runAsync_liftAdv_comp {IOIn IOOut A1 O1 A2 O2 A3 O3 : Type}
    (W₁ : AsyncAdapter A1 O1 A2 O2) (W₂ : AsyncAdapter A2 O2 A3 O3)
    (M : AsyncMachine (IOIn ⊕ A3) (IOOut ⊕ O3))
    (Z : AsyncEnv (IOIn ⊕ A1) (IOOut ⊕ O1))
    (sched : Sched) (N : Nat) (coinsZ : CoinTape)
    (t₁ : TapeVec W₁.numTapes) (t₂ : TapeVec W₂.numTapes) (tM : TapeVec M.numTapes) :
    runAsync (AsyncComp (liftAdvAdapter (compAdapter W₁ W₂)) M) Z sched N
      coinsZ (appendTapes (appendTapes t₁ t₂) tM) =
    runAsync (AsyncComp (liftAdvAdapter W₁) (AsyncComp (liftAdvAdapter W₂) M)) Z sched N
      coinsZ (appendTapes t₁ (appendTapes t₂ tM)) :=
  runAsyncLoop_liftAdv_comp W₁ W₂ M Z sched coinsZ t₁ t₂ tM N Z.init W₁.init W₂.init M.init
    (ActivationToken.init N) none

private theorem runAsyncLoop_wrapEnv {In₁ Out₁ In₂ Out₂ : Type}
    (W : AsyncAdapter In₁ Out₁ In₂ Out₂) (tW : TapeVec W.numTapes)
    (M : AsyncMachine In₂ Out₂) (Z : AsyncEnv In₁ Out₁)
    (sched : Sched) (coinsZ : CoinTape) (tM : TapeVec M.numTapes) (N : Nat) :
    ∀ (fuel : Nat) (zState : Z.State) (wState : W.State) (mState : M.State)
      (tok₁ : ActivationToken In₁) (ap₂ : Option PartyId) (lastOut₂ : Option Out₂),
      let (wEff, lastOut₁) :=
        match lastOut₂ with
        | none      => (wState, none)
        | some out₂ => W.onOut wState tW sched out₂
      runAsyncLoop (AsyncComp W M) Z sched coinsZ (appendTapes tW tM) fuel zState (wEff, mState) tok₁ lastOut₁ =
      runAsyncLoop M (wrapEnv W tW Z N) sched coinsZ tM fuel
        (zState, wState, tok₁, fuel) mState
        { budget := tok₁.budget, pending := [], activeParty := ap₂ } lastOut₂
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, zState, wState, mState, tok₁, ap₂, lastOut₂ => by
      dsimp only
      let wPair :=
        match lastOut₂ with
        | none      => (wState, (none : Option Out₁))
        | some out₂ => W.onOut wState tW sched out₂
      change
        runAsyncLoop (AsyncComp W M) Z sched coinsZ (appendTapes tW tM) (fuel + 1)
          zState (wPair.1, mState) tok₁ wPair.2 =
        runAsyncLoop M (wrapEnv W tW Z N) sched coinsZ tM (fuel + 1)
          (zState, wState, tok₁, fuel + 1) mState
          { budget := tok₁.budget, pending := [], activeParty := ap₂ } lastOut₂
      rw [runAsyncLoop, runAsyncLoop]
      have hNext :
          (wrapEnv W tW Z N).next (zState, wState, tok₁, fuel + 1) coinsZ sched lastOut₂ =
          let (zState1, optNewMsg₁) := Z.next zState coinsZ sched wPair.2
          let tok₁' := tok₁.enqueueOpt optNewMsg₁
          let (tok₁'', optDelivered₁) := tok₁'.deliver sched (fuel + 1)
          let tok₁''' := tok₁''.decBudget
          match optDelivered₁ with
          | none => ((zState1, wPair.1, tok₁''', (fuel + 1) - 1), none)
          | some msg₁ =>
              let (wState2, optMsg₂) := W.onIn wPair.1 tW sched msg₁
              ((zState1, wState2, tok₁''', (fuel + 1) - 1), optMsg₂) := rfl
      rw [hNext]
      dsimp only
      simp only [Nat.add_sub_cancel]
      have hDeliver2 :=
        ActivationToken.deliver_empty_enqueueOpt tok₁.budget ap₂
          (match ((tok₁.enqueueOpt (Z.next zState coinsZ sched wPair.2).2).deliver sched (fuel + 1)).2 with
           | none => none
           | some msg₁ => (W.onIn wPair.1 tW sched msg₁).2)
          sched (fuel + 1)
      dsimp only at hDeliver2
      have hbud :
          ((tok₁.enqueueOpt (Z.next zState coinsZ sched wPair.2).2).deliver sched (fuel + 1)).1.budget =
          tok₁.budget := by
        unfold ActivationToken.deliver ActivationToken.enqueueOpt ActivationToken.enqueue
        cases (Z.next zState coinsZ sched wPair.2).2 <;>
          cases tok₁.pending <;> rfl
      cases hdel1 : ((tok₁.enqueueOpt (Z.next zState coinsZ sched wPair.2).2).deliver sched (fuel + 1)).2 with
      | none =>
          simp only [hdel1] at hDeliver2 ⊢
          rw [hDeliver2]
          dsimp only
          have ih := runAsyncLoop_wrapEnv W tW M Z sched coinsZ tM N fuel
            (Z.next zState coinsZ sched wPair.2).1 wPair.1 mState
            ((tok₁.enqueueOpt (Z.next zState coinsZ sched wPair.2).2).deliver sched (fuel + 1)).1.decBudget
            none none
          simpa only [ActivationToken.decBudget, hbud] using ih
      | some msg₁ =>
          simp only [hdel1] at hDeliver2 ⊢
          rw [hDeliver2]
          dsimp only
          have hCompStep :
              (AsyncComp W M).step (wPair.1, mState) (appendTapes tW tM) sched
                ((tok₁.enqueueOpt (Z.next zState coinsZ sched wPair.2).2).deliver sched (fuel + 1)).1.budget msg₁ =
              match (W.onIn wPair.1 tW sched msg₁).2 with
              | none => (((W.onIn wPair.1 tW sched msg₁).1, mState), none)
              | some msg₂ =>
                  let mStep := M.step mState tM sched tok₁.budget msg₂
                  match mStep.2 with
                  | none => (((W.onIn wPair.1 tW sched msg₁).1, mStep.1), none)
                  | some out₂ =>
                      let oStep := W.onOut (W.onIn wPair.1 tW sched msg₁).1 tW sched out₂
                      ((oStep.1, mStep.1), oStep.2) := by
            unfold AsyncComp
            dsimp only
            rw [splitLeft_appendTapes, splitRight_appendTapes, hbud]
          simp only [hCompStep]
          cases hOnIn : (W.onIn wPair.1 tW sched msg₁).2 with
          | none =>
              dsimp only
              have ih := runAsyncLoop_wrapEnv W tW M Z sched coinsZ tM N fuel
                (Z.next zState coinsZ sched wPair.2).1 (W.onIn wPair.1 tW sched msg₁).1 mState
                ((tok₁.enqueueOpt (Z.next zState coinsZ sched wPair.2).2).deliver sched (fuel + 1)).1.decBudget
                none none
              simpa only [ActivationToken.decBudget, hbud] using ih
          | some msg₂ =>
              dsimp only
              cases hStep : (M.step mState tM sched tok₁.budget msg₂).2 with
              | none =>
                  dsimp only
                  have ih := runAsyncLoop_wrapEnv W tW M Z sched coinsZ tM N fuel
                    (Z.next zState coinsZ sched wPair.2).1 (W.onIn wPair.1 tW sched msg₁).1
                    (M.step mState tM sched tok₁.budget msg₂).1
                    ((tok₁.enqueueOpt (Z.next zState coinsZ sched wPair.2).2).deliver sched (fuel + 1)).1.decBudget
                    (some msg₂.dst) none
                  simpa only [ActivationToken.decBudget, hbud] using ih
              | some out₂ =>
                  dsimp only
                  have ih := runAsyncLoop_wrapEnv W tW M Z sched coinsZ tM N fuel
                    (Z.next zState coinsZ sched wPair.2).1 (W.onIn wPair.1 tW sched msg₁).1
                    (M.step mState tM sched tok₁.budget msg₂).1
                    ((tok₁.enqueueOpt (Z.next zState coinsZ sched wPair.2).2).deliver sched (fuel + 1)).1.decBudget
                    (some msg₂.dst) (some out₂)
                  simpa only [ActivationToken.decBudget, hbud] using ih

/-- **Exact Environment-Absorption Equivalence (`runAsync_wrapEnv`):**
    Executing `AsyncComp W M` with environment `Z` on independent tapes `(coinsZ, tW, tM)`
    produces the exact same decision bit as executing `M` directly with `wrapEnv W tW Z N`
    on `(coinsZ, tM)`. -/
theorem runAsync_wrapEnv {In₁ Out₁ In₂ Out₂ : Type}
    (W : AsyncAdapter In₁ Out₁ In₂ Out₂) (tW : TapeVec W.numTapes)
    (M : AsyncMachine In₂ Out₂) (Z : AsyncEnv In₁ Out₁)
    (sched : Sched) (N : Nat) (coinsZ : CoinTape) (tM : TapeVec M.numTapes) :
    runAsync (AsyncComp W M) Z sched N coinsZ (appendTapes tW tM) =
    runAsync M (wrapEnv W tW Z N) sched N coinsZ tM :=
  runAsyncLoop_wrapEnv W tW M Z sched coinsZ tM N N Z.init W.init M.init
    (ActivationToken.init N) none none

private theorem runAsyncLoop_disjoint_comm
    {OuterIOIn OuterIOOut SubIOIn SubIOOut AdvIn₁ AdvOut₁ AdvIn₂ AdvOut₂ : Type}
    (ρ : AsyncAdapter OuterIOIn OuterIOOut SubIOIn SubIOOut)
    (Sim : AsyncAdapter AdvIn₁ AdvOut₁ AdvIn₂ AdvOut₂)
    (M : AsyncMachine (SubIOIn ⊕ AdvIn₂) (SubIOOut ⊕ AdvOut₂))
    (Z : AsyncEnv (OuterIOIn ⊕ AdvIn₁) (OuterIOOut ⊕ AdvOut₁))
    (sched : Sched) (coinsZ : CoinTape)
    (tρ : TapeVec ρ.numTapes) (tSim : TapeVec Sim.numTapes) (tM : TapeVec M.numTapes) :
    ∀ (fuel : Nat) (zState : Z.State) (rState : ρ.State) (sState : Sim.State) (mState : M.State)
      (tok : ActivationToken (OuterIOIn ⊕ AdvIn₁)) (lastOut : Option (OuterIOOut ⊕ AdvOut₁)),
      runAsyncLoop (AsyncComp (liftIOAdapter ρ) (AsyncComp (liftAdvAdapter Sim) M))
        Z sched coinsZ (appendTapes tρ (appendTapes tSim tM)) fuel zState (rState, (sState, mState)) tok lastOut =
      runAsyncLoop (AsyncComp (liftAdvAdapter Sim) (AsyncComp (liftIOAdapter ρ) M))
        Z sched coinsZ (appendTapes tSim (appendTapes tρ tM)) fuel zState (sState, (rState, mState)) tok lastOut
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, zState, rState, sState, mState, tok, lastOut => by
      unfold runAsyncLoop
      dsimp only
      cases hdel : ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).2 with
      | none =>
          exact runAsyncLoop_disjoint_comm ρ Sim M Z sched coinsZ tρ tSim tM fuel _ rState sState mState _ none
      | some msg =>
          let bud := ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).1.budget
          let stepL := (AsyncComp (liftIOAdapter ρ) (AsyncComp (liftAdvAdapter Sim) M)).step
            (rState, (sState, mState)) (appendTapes tρ (appendTapes tSim tM)) sched bud msg
          let stepR := (AsyncComp (liftAdvAdapter Sim) (AsyncComp (liftIOAdapter ρ) M)).step
            (sState, (rState, mState)) (appendTapes tSim (appendTapes tρ tM)) sched bud msg
          have hStep : stepL.1 = (stepR.1.2.1, (stepR.1.1, stepR.1.2.2)) ∧ stepL.2 = stepR.2 := by
            cases msg with
            | mk sid src dst payload =>
                cases payload with
                | inl io =>
                    dsimp only [stepL, stepR, AsyncComp, liftIOAdapter, liftAdvAdapter]
                    rw [splitLeft_appendTapes, splitRight_appendTapes,
                        splitLeft_appendTapes, splitRight_appendTapes,
                        splitLeft_appendTapes, splitRight_appendTapes,
                        splitLeft_appendTapes, splitRight_appendTapes]
                    cases hIn : (ρ.onIn rState tρ sched ⟨sid, src, dst, io⟩).2 with
                    | none => simp only [Option.map_none', and_self]
                    | some subMsg =>
                        simp only [Option.map_some']
                        cases hM : (M.step mState tM sched bud
                            ⟨subMsg.sid, subMsg.src, subMsg.dst, .inl subMsg.payload⟩).2 with
                        | none => dsimp only; exact ⟨rfl, rfl⟩
                        | some outVal =>
                            dsimp only
                            cases outVal with
                            | inl subOut =>
                                dsimp only
                                cases (ρ.onOut (ρ.onIn rState tρ sched ⟨sid, src, dst, io⟩).1 tρ sched subOut).2 <;>
                                  exact ⟨rfl, rfl⟩
                            | inr advOut =>
                                dsimp only
                                cases hSimOut : (Sim.onOut sState tSim sched advOut).2 with
                                | none => simp only [Option.map_none', and_self]
                                | some outerAdv => simp only [Option.map_some', and_self]
                | inr adv =>
                    dsimp only [stepL, stepR, AsyncComp, liftIOAdapter, liftAdvAdapter]
                    rw [splitLeft_appendTapes, splitRight_appendTapes,
                        splitLeft_appendTapes, splitRight_appendTapes,
                        splitLeft_appendTapes, splitRight_appendTapes,
                        splitLeft_appendTapes, splitRight_appendTapes]
                    cases hIn : (Sim.onIn sState tSim sched ⟨sid, src, dst, adv⟩).2 with
                    | none => simp only [Option.map_none', and_self]
                    | some advMsg =>
                        simp only [Option.map_some']
                        cases hM : (M.step mState tM sched bud
                            ⟨advMsg.sid, advMsg.src, advMsg.dst, .inr advMsg.payload⟩).2 with
                        | none => dsimp only; exact ⟨rfl, rfl⟩
                        | some outVal =>
                            dsimp only
                            cases outVal with
                            | inl subOut =>
                                dsimp only
                                cases hRhoOut : (ρ.onOut rState tρ sched subOut).2 with
                                | none => simp only [Option.map_none', and_self]
                                | some outerIo => simp only [Option.map_some', and_self]
                            | inr advOut =>
                                dsimp only
                                cases hSimOut : (Sim.onOut (Sim.onIn sState tSim sched ⟨sid, src, dst, adv⟩).1 tSim sched advOut).2 with
                                | none => simp only [Option.map_none', and_self]
                                | some outerAdv => simp only [Option.map_some', and_self]
          change
            runAsyncLoop (AsyncComp (liftIOAdapter ρ) (AsyncComp (liftAdvAdapter Sim) M))
              Z sched coinsZ (appendTapes tρ (appendTapes tSim tM)) fuel _ stepL.1 _ stepL.2 =
            runAsyncLoop (AsyncComp (liftAdvAdapter Sim) (AsyncComp (liftIOAdapter ρ) M))
              Z sched coinsZ (appendTapes tSim (appendTapes tρ tM)) fuel _ stepR.1 _ stepR.2
          rw [hStep.1, hStep.2]
          exact runAsyncLoop_disjoint_comm ρ Sim M Z sched coinsZ tρ tSim tM fuel _
            stepR.1.2.1 stepR.1.1 stepR.1.2.2 _ stepR.2

/-- **Disjoint-Port Commutation (`runAsync_disjoint_comm`):**
    An I/O-port hybrid protocol `ρ` and an adversarial-port simulator `Sim` commute
    identically on every execution trace with independent coin tapes `(coinsZ, tρ, tSim, tM)`. -/
theorem runAsync_disjoint_comm
    {OuterIOIn OuterIOOut SubIOIn SubIOOut AdvIn₁ AdvOut₁ AdvIn₂ AdvOut₂ : Type}
    (ρ : AsyncAdapter OuterIOIn OuterIOOut SubIOIn SubIOOut)
    (Sim : AsyncAdapter AdvIn₁ AdvOut₁ AdvIn₂ AdvOut₂)
    (M : AsyncMachine (SubIOIn ⊕ AdvIn₂) (SubIOOut ⊕ AdvOut₂))
    (Z : AsyncEnv (OuterIOIn ⊕ AdvIn₁) (OuterIOOut ⊕ AdvOut₁))
    (sched : Sched) (N : Nat) (coinsZ : CoinTape)
    (tρ : TapeVec ρ.numTapes) (tSim : TapeVec Sim.numTapes) (tM : TapeVec M.numTapes) :
    runAsync (AsyncComp (liftIOAdapter ρ) (AsyncComp (liftAdvAdapter Sim) M)) Z sched N
      coinsZ (appendTapes tρ (appendTapes tSim tM)) =
    runAsync (AsyncComp (liftAdvAdapter Sim) (AsyncComp (liftIOAdapter ρ) M)) Z sched N
      coinsZ (appendTapes tSim (appendTapes tρ tM)) :=
  runAsyncLoop_disjoint_comm ρ Sim M Z sched coinsZ tρ tSim tM N Z.init ρ.init Sim.init M.init
    (ActivationToken.init N) none

/-!
## 4. Exact Rational Distinguishing Advantage over Independent Coin Tapes (`distAdv`)
-/

/-- Decode a natural number prefix `c < 2^k` into an explicit boolean `CoinTape`. -/
def prefixToTape (c : Nat) : CoinTape :=
  fun i => c.testBit i

/-- Finite sum `∑_{i=0}^{n-1} f i`. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _     => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRange, ih, h]

theorem sumRange_const (n c : Nat) : sumRange n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
      simp only [sumRange, ih, Nat.succ_mul]

theorem sumRange_mul_right (n : Nat) (f : Nat → Nat) (c : Nat) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih, Nat.add_mul]

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRange, ih]; omega

theorem sumRange_le (n : Nat) (f g : Nat → Nat) (h : ∀ i, f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih => exact Nat.add_le_add ih (h k)

theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Nat) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
      simp only [sumRange]
      rw [sumRange_const, Nat.mul_zero]
  | succ k ih =>
      simp only [sumRange, ih]
      exact (sumRange_add n (fun j => sumRange k (fun i => f i j)) (fun j => f k j)).symm

/-- Natural absolute difference `|a - b|`. -/
def natAbsDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

theorem natAbsDiff_self (a : Nat) : natAbsDiff a a = 0 := by
  unfold natAbsDiff; simp

theorem natAbsDiff_symm (a b : Nat) : natAbsDiff a b = natAbsDiff b a := by
  unfold natAbsDiff; split <;> split <;> omega

theorem natAbsDiff_add_le (a₁ a₂ b₁ b₂ : Nat) :
    natAbsDiff (a₁ + a₂) (b₁ + b₂) ≤ natAbsDiff a₁ b₁ + natAbsDiff a₂ b₂ := by
  unfold natAbsDiff; split <;> split <;> split <;> omega

private theorem nat_sub_mul_right (a b c : Nat) : (a - b) * c = a * c - b * c := by
  by_cases h : b ≤ a
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, Nat.add_mul, Nat.add_sub_cancel_left]
  · have h1 : a - b = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_le h)
    have h2 : a * c - b * c = 0 :=
      Nat.sub_eq_zero_of_le (Nat.mul_le_mul_right c (Nat.le_of_not_le h))
    rw [h1, h2, Nat.zero_mul]

theorem natAbsDiff_mul_right (a b c : Nat) :
    natAbsDiff (a * c) (b * c) = natAbsDiff a b * c := by
  unfold natAbsDiff
  by_cases hc : c = 0
  · subst hc; simp
  · have hcpos : 0 < c := Nat.pos_of_ne_zero hc
    by_cases h : a ≤ b
    · have hm : a * c ≤ b * c := Nat.mul_le_mul_right c h
      simp only [h, hm, ↓reduceIte]
      exact (nat_sub_mul_right b a c).symm
    · have hgt : b < a := Nat.lt_of_not_ge h
      have hnot : ¬ (a * c ≤ b * c) :=
        Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right hgt hcpos)
      simp only [h, hnot, ↓reduceIte]
      exact (nat_sub_mul_right a b c).symm

theorem natAbsDiff_sumRange_le (n : Nat) (f g : Nat → Nat) :
    natAbsDiff (sumRange n f) (sumRange n g) ≤ sumRange n (fun i => natAbsDiff (f i) (g i)) := by
  induction n with
  | zero => simp [sumRange, natAbsDiff]
  | succ k ih =>
      simp only [sumRange]
      exact Nat.le_trans (natAbsDiff_add_le _ _ _ _) (Nat.add_le_add ih (Nat.le_refl _))

/-- Sum a `Nat`-valued function over all `(2 ^ bits) ^ k` uniform `k`-tuples of `bits`-bit
    independent coin tapes. -/
def sumOverTapes (bits : Nat) : (k : Nat) → (TapeVec k → Nat) → Nat
  | 0, f     => f emptyTapes
  | k + 1, f =>
      sumRange (2 ^ bits) (fun c =>
        sumOverTapes bits k (fun rest => f (consTape (prefixToTape c) rest)))

theorem sumOverTapes_congr (bits : Nat) {k : Nat} {f g : TapeVec k → Nat}
    (h : ∀ t, f t = g t) :
    sumOverTapes bits k f = sumOverTapes bits k g := by
  induction k with
  | zero => exact h emptyTapes
  | succ n ih =>
      simp only [sumOverTapes]
      apply sumRange_congr
      intro c
      exact ih (fun rest => h (consTape (prefixToTape c) rest))

theorem sumOverTapes_cast (bits : Nat) {m n : Nat} (heq : m = n) (f : TapeVec n → Nat) :
    sumOverTapes bits m (fun t => f (castTapes heq t)) = sumOverTapes bits n f := by
  subst heq
  apply sumOverTapes_congr
  intro t
  rfl

theorem sumOverTapes_const (bits k c : Nat) :
    sumOverTapes bits k (fun _ => c) = (2 ^ bits) ^ k * c := by
  induction k with
  | zero => simp [sumOverTapes]
  | succ n ih =>
      simp only [sumOverTapes, ih, sumRange_const, Nat.pow_succ]
      ac_rfl

theorem sumOverTapes_mul_right (bits k : Nat) (f : TapeVec k → Nat) (c : Nat) :
    sumOverTapes bits k (fun t => f t * c) = sumOverTapes bits k f * c := by
  induction k with
  | zero => rfl
  | succ n ih =>
      simp only [sumOverTapes]
      have h1 : (fun i => sumOverTapes bits n (fun rest => f (consTape (prefixToTape i) rest) * c)) =
                (fun i => sumOverTapes bits n (fun rest => f (consTape (prefixToTape i) rest)) * c) := by
        funext i; exact ih _
      rw [h1, sumRange_mul_right]

theorem sumOverTapes_le (bits k : Nat) (f g : TapeVec k → Nat) (h : ∀ t, f t ≤ g t) :
    sumOverTapes bits k f ≤ sumOverTapes bits k g := by
  induction k with
  | zero => exact h emptyTapes
  | succ n ih =>
      simp only [sumOverTapes]
      exact sumRange_le _ _ _ (fun c => ih _ _ (fun rest => h _))

theorem natAbsDiff_sumOverTapes_le (bits k : Nat) (f g : TapeVec k → Nat) :
    natAbsDiff (sumOverTapes bits k f) (sumOverTapes bits k g) ≤
    sumOverTapes bits k (fun t => natAbsDiff (f t) (g t)) := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ n ih =>
      simp only [sumOverTapes]
      exact Nat.le_trans (natAbsDiff_sumRange_le _ _ _)
        (sumRange_le _ _ _ (fun c => ih _ _))

theorem sumOverTapes_add (bits m n : Nat) (f : TapeVec (m + n) → Nat) :
    sumOverTapes bits (m + n) f =
    sumOverTapes bits m (fun t₁ => sumOverTapes bits n (fun t₂ => f (appendTapes t₁ t₂))) := by
  induction m with
  | zero =>
      have h1 := sumOverTapes_cast bits (Nat.zero_add n).symm f
      rw [← h1]
      simp only [sumOverTapes]
      apply sumOverTapes_congr
      intro t₂
      rw [appendTapes_zero_left]
  | succ k ih =>
      have hcast := sumOverTapes_cast bits (Nat.succ_add k n).symm f
      rw [← hcast]
      simp only [sumOverTapes]
      apply sumRange_congr
      intro c
      rw [ih (fun t => f (castTapes (Nat.succ_add k n).symm (consTape (prefixToTape c) t)))]
      apply sumOverTapes_congr
      intro t₁
      apply sumOverTapes_congr
      intro t₂
      rw [appendTapes_cons]

theorem sumOverTapes_swap (bits m n : Nat) (f : TapeVec m → TapeVec n → Nat) :
    sumOverTapes bits m (fun t₁ => sumOverTapes bits n (fun t₂ => f t₁ t₂)) =
    sumOverTapes bits n (fun t₂ => sumOverTapes bits m (fun t₁ => f t₁ t₂)) := by
  induction m with
  | zero =>
      simp only [sumOverTapes]
  | succ k ih =>
      simp only [sumOverTapes]
      have h1 : ∀ c, sumOverTapes bits k (fun rest => sumOverTapes bits n (fun t₂ => f (consTape (prefixToTape c) rest) t₂)) =
                     sumOverTapes bits n (fun t₂ => sumOverTapes bits k (fun rest => f (consTape (prefixToTape c) rest) t₂)) :=
        fun c => ih (fun rest t₂ => f (consTape (prefixToTape c) rest) t₂)
      simp only [h1]
      clear ih h1
      induction n with
      | zero => rfl
      | succ j ihj =>
          simp only [sumOverTapes]
          have h2 : ∀ c, sumRange (2 ^ bits) (fun c₂ =>
              sumOverTapes bits j (fun r₂ => sumOverTapes bits k (fun r₁ => f (consTape (prefixToTape c) r₁) (consTape (prefixToTape c₂) r₂)))) =
            sumRange (2 ^ bits) (fun c₂ =>
              sumOverTapes bits j (fun r₂ => sumOverTapes bits k (fun r₁ => f (consTape (prefixToTape c) r₁) (consTape (prefixToTape c₂) r₂)))) :=
            fun _ => rfl
          rw [sumRange_swap]
          apply sumRange_congr
          intro c₂
          exact ihj (fun t₁ r₂ => f t₁ (consTape (prefixToTape c₂) r₂))

theorem sumRange_sumOverTapes_swap (bits k n : Nat) (f : Nat → TapeVec k → Nat) :
    sumRange n (fun i => sumOverTapes bits k (fun t => f i t)) =
    sumOverTapes bits k (fun t => sumRange n (fun i => f i t)) := by
  induction k with
  | zero => rfl
  | succ j ih =>
      simp only [sumOverTapes]
      rw [sumRange_swap]
      apply sumRange_congr
      intro c
      exact ih (fun i rest => f i (consTape (prefixToTape c) rest))

/-- Exact rational equality on `NonNegRat`. -/
def ratEq (a b : NonNegRat) : Prop :=
  a.num * b.den = b.num * a.den

/-- Exact rational absolute difference `|a - b|` on `NonNegRat`. -/
def ratAbsDiff (a b : NonNegRat) : NonNegRat :=
  ⟨natAbsDiff (a.num * b.den) (b.num * a.den), a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩

theorem ratAbsDiff_self (a : NonNegRat) : ratAbsDiff a a ≤ NonNegRat.zero := by
  unfold ratAbsDiff NonNegRat.zero
  change natAbsDiff (a.num * a.den) (a.num * a.den) * 1 ≤ 0 * (a.den * a.den)
  simp [natAbsDiff_self]

theorem ratAbsDiff_symm (a b : NonNegRat) :
    ratEq (ratAbsDiff a b) (ratAbsDiff b a) := by
  unfold ratEq ratAbsDiff
  dsimp only
  rw [natAbsDiff_symm, Nat.mul_comm b.den a.den]

theorem ratAbsDiff_congr {a₁ a₂ b₁ b₂ : NonNegRat} (h₁ : ratEq a₁ b₁) (h₂ : ratEq a₂ b₂) :
    ratEq (ratAbsDiff a₁ a₂) (ratAbsDiff b₁ b₂) := by
  unfold ratEq ratAbsDiff at *
  dsimp only
  have hL : natAbsDiff (a₁.num * a₂.den) (a₂.num * a₁.den) * (b₁.den * b₂.den) =
            natAbsDiff (a₁.num * b₁.den * (a₂.den * b₂.den)) (a₂.num * b₂.den * (a₁.den * b₁.den)) := by
    rw [← natAbsDiff_mul_right]
    congr 1 <;> ac_rfl
  have hR : natAbsDiff (b₁.num * b₂.den) (b₂.num * b₁.den) * (a₁.den * a₂.den) =
            natAbsDiff (b₁.num * a₁.den * (a₂.den * b₂.den)) (b₂.num * a₂.den * (a₁.den * b₁.den)) := by
    rw [← natAbsDiff_mul_right]
    congr 1 <;> ac_rfl
  rw [hL, hR, h₁, h₂]

theorem ratAbsDiff_le_of_ratEq {a₁ a₂ b₁ b₂ eps : NonNegRat}
    (h₁ : ratEq a₁ b₁) (h₂ : ratEq a₂ b₂) (h : ratAbsDiff b₁ b₂ ≤ eps) :
    ratAbsDiff a₁ a₂ ≤ eps := by
  have heq := ratAbsDiff_congr h₁ h₂
  exact NonNegRat.le_trans (Nat.le_of_eq heq) h

theorem ratAbsDiff_triangle (a b c : NonNegRat) :
    ratAbsDiff a c ≤ (ratAbsDiff a b).add (ratAbsDiff b c) := by
  unfold ratAbsDiff NonNegRat.add
  dsimp only
  change natAbsDiff (a.num * c.den) (c.num * a.den) * ((a.den * b.den) * (b.den * c.den)) ≤
         (natAbsDiff (a.num * b.den) (b.num * a.den) * (b.den * c.den) +
          natAbsDiff (b.num * c.den) (c.num * b.den) * (a.den * b.den)) * (a.den * c.den)
  have hcore :
      natAbsDiff (a.num * c.den * b.den) (c.num * a.den * b.den) ≤
      natAbsDiff (a.num * b.den * c.den) (b.num * a.den * c.den) +
      natAbsDiff (b.num * c.den * a.den) (c.num * b.den * a.den) := by
    have h1 : a.num * c.den * b.den = a.num * b.den * c.den := by ac_rfl
    have h2 : b.num * a.den * c.den = b.num * c.den * a.den := by ac_rfl
    have h3 : c.num * a.den * b.den = c.num * b.den * a.den := by ac_rfl
    rw [h1, h2, h3]
    unfold natAbsDiff
    split <;> split <;> split <;> omega
  have hL : natAbsDiff (a.num * c.den) (c.num * a.den) * ((a.den * b.den) * (b.den * c.den)) =
            natAbsDiff (a.num * c.den * b.den) (c.num * a.den * b.den) * (a.den * b.den * c.den) := by
    rw [natAbsDiff_mul_right]; ac_rfl
  have hR : (natAbsDiff (a.num * b.den) (b.num * a.den) * (b.den * c.den) +
             natAbsDiff (b.num * c.den) (c.num * b.den) * (a.den * b.den)) * (a.den * c.den) =
            (natAbsDiff (a.num * b.den * c.den) (b.num * a.den * c.den) +
             natAbsDiff (b.num * c.den * a.den) (c.num * b.den * a.den)) * (a.den * b.den * c.den) := by
    rw [natAbsDiff_mul_right, natAbsDiff_mul_right, Nat.add_mul, Nat.add_mul]
    have t1 : natAbsDiff (a.num * b.den) (b.num * a.den) * (b.den * c.den) * (a.den * c.den) =
              natAbsDiff (a.num * b.den) (b.num * a.den) * c.den * (a.den * b.den * c.den) := by ac_rfl
    have t2 : natAbsDiff (b.num * c.den) (c.num * b.den) * (a.den * b.den) * (a.den * c.den) =
              natAbsDiff (b.num * c.den) (c.num * b.den) * a.den * (a.den * b.den * c.den) := by ac_rfl
    rw [t1, t2]
  rw [hL, hR]
  exact Nat.mul_le_mul_right _ hcore

/-- Exact acceptance probability `Pr[exec coinsZ tapesM = true]` over uniform independent
    `zBits`-bit environment coins and `k` independent `mBits`-bit machine tapes. -/
def acceptProb {k : Nat} (exec : CoinTape → TapeVec k → Bool) (zBits mBits : Nat) : NonNegRat where
  num := sumRange (2 ^ zBits) (fun cZ =>
    sumOverTapes mBits k (fun tM => if exec (prefixToTape cZ) tM then 1 else 0))
  den := 2 ^ zBits * (2 ^ mBits) ^ k
  denPos := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2))
    (Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2)))

/-- Exact rational distinguishing advantage `|Pr[exec₁ = 1] - Pr[exec₂ = 1]|` over
    independent `zBits`-bit environment coins and independent `mBits`-bit machine tapes. -/
def distAdv {k₁ k₂ : Nat}
    (exec₁ : CoinTape → TapeVec k₁ → Bool)
    (exec₂ : CoinTape → TapeVec k₂ → Bool)
    (zBits mBits : Nat) : NonNegRat :=
  ratAbsDiff (acceptProb exec₁ zBits mBits) (acceptProb exec₂ zBits mBits)

theorem distAdv_self {k : Nat} (exec : CoinTape → TapeVec k → Bool) (zBits mBits : Nat) :
    distAdv exec exec zBits mBits ≤ NonNegRat.zero :=
  ratAbsDiff_self _

theorem distAdv_triangle {k₁ k₂ k₃ : Nat}
    (e₁ : CoinTape → TapeVec k₁ → Bool)
    (e₂ : CoinTape → TapeVec k₂ → Bool)
    (e₃ : CoinTape → TapeVec k₃ → Bool)
    (zBits mBits : Nat) :
    distAdv e₁ e₃ zBits mBits ≤ (distAdv e₁ e₂ zBits mBits).add (distAdv e₂ e₃ zBits mBits) :=
  ratAbsDiff_triangle _ _ _

theorem acceptProb_congr {k : Nat} {e₁ e₂ : CoinTape → TapeVec k → Bool}
    (zBits mBits : Nat) (h : ∀ cZ tM, e₁ cZ tM = e₂ cZ tM) :
    ratEq (acceptProb e₁ zBits mBits) (acceptProb e₂ zBits mBits) := by
  have heq : acceptProb e₁ zBits mBits = acceptProb e₂ zBits mBits := by
    unfold acceptProb
    congr 1
    apply sumRange_congr
    intro cZ
    apply sumOverTapes_congr
    intro tM
    rw [h]
  rw [heq]
  rfl

theorem acceptProb_cast {k₁ k₂ : Nat} (hk : k₁ = k₂)
    (e₁ : CoinTape → TapeVec k₁ → Bool) (e₂ : CoinTape → TapeVec k₂ → Bool)
    (zBits mBits : Nat)
    (h : ∀ cZ (t : TapeVec k₁), e₁ cZ t = e₂ cZ (castTapes hk t)) :
    ratEq (acceptProb e₁ zBits mBits) (acceptProb e₂ zBits mBits) := by
  subst hk
  exact acceptProb_congr zBits mBits h

theorem acceptProb_zero_tapes_left {k : Nat}
    (e₁ : CoinTape → TapeVec (0 + k) → Bool) (e₂ : CoinTape → TapeVec k → Bool)
    (zBits mBits : Nat)
    (h : ∀ cZ t, e₁ cZ (appendTapes emptyTapes t) = e₂ cZ t) :
    ratEq (acceptProb e₁ zBits mBits) (acceptProb e₂ zBits mBits) := by
  unfold ratEq acceptProb
  dsimp only
  have hnum :
      sumRange (2 ^ zBits) (fun cZ => sumOverTapes mBits (0 + k) (fun t => if e₁ (prefixToTape cZ) t then 1 else 0)) =
      sumRange (2 ^ zBits) (fun cZ => sumOverTapes mBits k (fun t => if e₂ (prefixToTape cZ) t then 1 else 0)) := by
    apply sumRange_congr
    intro cZ
    rw [sumOverTapes_add]
    simp only [sumOverTapes]
    apply sumOverTapes_congr
    intro t
    rw [h]
  have hden : (2 ^ mBits) ^ (0 + k) = (2 ^ mBits) ^ k := by rw [Nat.zero_add]
  rw [hnum, hden]

theorem acceptProb_assoc_tapes {k₁ k₂ k₃ : Nat}
    (e₁ : CoinTape → TapeVec ((k₁ + k₂) + k₃) → Bool)
    (e₂ : CoinTape → TapeVec (k₁ + (k₂ + k₃)) → Bool)
    (zBits mBits : Nat)
    (h : ∀ cZ t₁ t₂ t₃,
      e₁ cZ (appendTapes (appendTapes t₁ t₂) t₃) = e₂ cZ (appendTapes t₁ (appendTapes t₂ t₃))) :
    ratEq (acceptProb e₁ zBits mBits) (acceptProb e₂ zBits mBits) := by
  unfold ratEq acceptProb
  dsimp only
  have hnum :
      sumRange (2 ^ zBits) (fun cZ => sumOverTapes mBits ((k₁ + k₂) + k₃) (fun t => if e₁ (prefixToTape cZ) t then 1 else 0)) =
      sumRange (2 ^ zBits) (fun cZ => sumOverTapes mBits (k₁ + (k₂ + k₃)) (fun t => if e₂ (prefixToTape cZ) t then 1 else 0)) := by
    apply sumRange_congr
    intro cZ
    rw [sumOverTapes_add, sumOverTapes_add, sumOverTapes_add]
    apply sumOverTapes_congr
    intro t₁
    rw [sumOverTapes_add]
    apply sumOverTapes_congr
    intro t₂
    apply sumOverTapes_congr
    intro t₃
    rw [h]
  have hden : (2 ^ mBits) ^ ((k₁ + k₂) + k₃) = (2 ^ mBits) ^ (k₁ + (k₂ + k₃)) := by
    rw [Nat.add_assoc]
  rw [hnum, hden]

theorem acceptProb_swap_first_two {k₁ k₂ k₃ : Nat}
    (e₁ : CoinTape → TapeVec (k₁ + (k₂ + k₃)) → Bool)
    (e₂ : CoinTape → TapeVec (k₂ + (k₁ + k₃)) → Bool)
    (zBits mBits : Nat)
    (h : ∀ cZ t₁ t₂ t₃,
      e₁ cZ (appendTapes t₁ (appendTapes t₂ t₃)) = e₂ cZ (appendTapes t₂ (appendTapes t₁ t₃))) :
    ratEq (acceptProb e₁ zBits mBits) (acceptProb e₂ zBits mBits) := by
  unfold ratEq acceptProb
  dsimp only
  have hnum :
      sumRange (2 ^ zBits) (fun cZ => sumOverTapes mBits (k₁ + (k₂ + k₃)) (fun t => if e₁ (prefixToTape cZ) t then 1 else 0)) =
      sumRange (2 ^ zBits) (fun cZ => sumOverTapes mBits (k₂ + (k₁ + k₃)) (fun t => if e₂ (prefixToTape cZ) t then 1 else 0)) := by
    apply sumRange_congr
    intro cZ
    rw [sumOverTapes_add, sumOverTapes_add]
    have hL : sumOverTapes mBits k₁ (fun t₁ => sumOverTapes mBits (k₂ + k₃) (fun t₂₃ => if e₁ (prefixToTape cZ) (appendTapes t₁ t₂₃) then 1 else 0)) =
              sumOverTapes mBits k₁ (fun t₁ => sumOverTapes mBits k₂ (fun t₂ => sumOverTapes mBits k₃ (fun t₃ => if e₁ (prefixToTape cZ) (appendTapes t₁ (appendTapes t₂ t₃)) then 1 else 0))) := by
      apply sumOverTapes_congr; intro t₁; exact sumOverTapes_add mBits k₂ k₃ _
    have hR : sumOverTapes mBits k₂ (fun t₂ => sumOverTapes mBits (k₁ + k₃) (fun t₁₃ => if e₂ (prefixToTape cZ) (appendTapes t₂ t₁₃) then 1 else 0)) =
              sumOverTapes mBits k₂ (fun t₂ => sumOverTapes mBits k₁ (fun t₁ => sumOverTapes mBits k₃ (fun t₃ => if e₂ (prefixToTape cZ) (appendTapes t₂ (appendTapes t₁ t₃)) then 1 else 0))) := by
      apply sumOverTapes_congr; intro t₂; exact sumOverTapes_add mBits k₁ k₃ _
    rw [hL, hR, sumOverTapes_swap]
    apply sumOverTapes_congr; intro t₂
    apply sumOverTapes_congr; intro t₁
    apply sumOverTapes_congr; intro t₃
    rw [h]
  have hden : (2 ^ mBits) ^ (k₁ + (k₂ + k₃)) = (2 ^ mBits) ^ (k₂ + (k₁ + k₃)) := by
    have hk : k₁ + (k₂ + k₃) = k₂ + (k₁ + k₃) := by omega
    rw [hk]
  rw [hnum, hden]

/-- **Averaging Inequality (`distAdv_avg_le`):**
    If two executions sharing an outer independent tape vector `tW : TapeVec k` have
    distinguishing advantage `≤ eps` for EVERY fixed `tW`, then their overall distinguishing
    advantage averaged over `tW` is also `≤ eps`. -/
theorem distAdv_avg_le {k n₁ n₂ : Nat}
    (e₁ : CoinTape → TapeVec (k + n₁) → Bool)
    (e₂ : CoinTape → TapeVec (k + n₂) → Bool)
    (zBits mBits : Nat) (eps : NonNegRat)
    (h : ∀ tW : TapeVec k,
      distAdv (fun cZ t₁ => e₁ cZ (appendTapes tW t₁))
              (fun cZ t₂ => e₂ cZ (appendTapes tW t₂)) zBits mBits ≤ eps) :
    distAdv e₁ e₂ zBits mBits ≤ eps := by
  unfold distAdv ratAbsDiff acceptProb
  dsimp only
  let DZ := 2 ^ zBits
  let DM := 2 ^ mBits
  let f₁ : TapeVec k → Nat := fun tW =>
    sumRange DZ (fun cZ => sumOverTapes mBits n₁ (fun t₁ => if e₁ (prefixToTape cZ) (appendTapes tW t₁) then 1 else 0))
  let f₂ : TapeVec k → Nat := fun tW =>
    sumRange DZ (fun cZ => sumOverTapes mBits n₂ (fun t₂ => if e₂ (prefixToTape cZ) (appendTapes tW t₂) then 1 else 0))
  have hN1 : sumRange DZ (fun cZ => sumOverTapes mBits (k + n₁) (fun t => if e₁ (prefixToTape cZ) t then 1 else 0)) =
             sumOverTapes mBits k f₁ := by
    have hsplit : ∀ cZ, sumOverTapes mBits (k + n₁) (fun t => if e₁ (prefixToTape cZ) t then 1 else 0) =
                        sumOverTapes mBits k (fun tW => sumOverTapes mBits n₁ (fun t₁ => if e₁ (prefixToTape cZ) (appendTapes tW t₁) then 1 else 0)) :=
      fun cZ => sumOverTapes_add mBits k n₁ _
    simp only [hsplit]
    exact sumRange_sumOverTapes_swap mBits k DZ _
  have hN2 : sumRange DZ (fun cZ => sumOverTapes mBits (k + n₂) (fun t => if e₂ (prefixToTape cZ) t then 1 else 0)) =
             sumOverTapes mBits k f₂ := by
    have hsplit : ∀ cZ, sumOverTapes mBits (k + n₂) (fun t => if e₂ (prefixToTape cZ) t then 1 else 0) =
                        sumOverTapes mBits k (fun tW => sumOverTapes mBits n₂ (fun t₂ => if e₂ (prefixToTape cZ) (appendTapes tW t₂) then 1 else 0)) :=
      fun cZ => sumOverTapes_add mBits k n₂ _
    simp only [hsplit]
    exact sumRange_sumOverTapes_swap mBits k DZ _
  change natAbsDiff
      (sumRange DZ (fun cZ => sumOverTapes mBits (k + n₁) (fun t => if e₁ (prefixToTape cZ) t then 1 else 0)) * (DZ * DM ^ (k + n₂)))
      (sumRange DZ (fun cZ => sumOverTapes mBits (k + n₂) (fun t => if e₂ (prefixToTape cZ) t then 1 else 0)) * (DZ * DM ^ (k + n₁))) *
      eps.den ≤
    eps.num * ((DZ * DM ^ (k + n₁)) * (DZ * DM ^ (k + n₂)))
  rw [hN1, hN2, Nat.pow_add, Nat.pow_add]
  have hstep1 :
      natAbsDiff (sumOverTapes mBits k f₁ * (DZ * (DM ^ k * DM ^ n₂)))
                 (sumOverTapes mBits k f₂ * (DZ * (DM ^ k * DM ^ n₁))) * eps.den =
      natAbsDiff (sumOverTapes mBits k (fun tW => f₁ tW * (DZ * DM ^ n₂)))
                 (sumOverTapes mBits k (fun tW => f₂ tW * (DZ * DM ^ n₁))) * eps.den * DM ^ k := by
    rw [sumOverTapes_mul_right, sumOverTapes_mul_right]
    have eL : sumOverTapes mBits k f₁ * (DZ * (DM ^ k * DM ^ n₂)) =
              (sumOverTapes mBits k f₁ * (DZ * DM ^ n₂)) * DM ^ k := by ac_rfl
    have eR : sumOverTapes mBits k f₂ * (DZ * (DM ^ k * DM ^ n₁)) =
              (sumOverTapes mBits k f₂ * (DZ * DM ^ n₁)) * DM ^ k := by ac_rfl
    rw [eL, eR, natAbsDiff_mul_right]
    ac_rfl
  rw [hstep1]
  have htri :
      natAbsDiff (sumOverTapes mBits k (fun tW => f₁ tW * (DZ * DM ^ n₂)))
                 (sumOverTapes mBits k (fun tW => f₂ tW * (DZ * DM ^ n₁))) * eps.den ≤
      sumOverTapes mBits k (fun tW => natAbsDiff (f₁ tW * (DZ * DM ^ n₂)) (f₂ tW * (DZ * DM ^ n₁)) * eps.den) := by
    rw [sumOverTapes_mul_right mBits k (fun tW => natAbsDiff (f₁ tW * (DZ * DM ^ n₂)) (f₂ tW * (DZ * DM ^ n₁))) eps.den]
    exact Nat.mul_le_mul_right eps.den (natAbsDiff_sumOverTapes_le mBits k _ _)
  have hpt :
      sumOverTapes mBits k (fun tW => natAbsDiff (f₁ tW * (DZ * DM ^ n₂)) (f₂ tW * (DZ * DM ^ n₁)) * eps.den) ≤
      sumOverTapes mBits k (fun _ => eps.num * ((DZ * DM ^ n₁) * (DZ * DM ^ n₂))) :=
    sumOverTapes_le mBits k _ _ (fun tW => by
      have ht := h tW
      unfold distAdv ratAbsDiff acceptProb at ht
      exact ht)
  rw [sumOverTapes_const] at hpt
  have hcomb := Nat.mul_le_mul_right (DM ^ k) (Nat.le_trans htri hpt)
  have hR : DM ^ k * (eps.num * (DZ * DM ^ n₁ * (DZ * DM ^ n₂))) * DM ^ k =
            eps.num * (DZ * (DM ^ k * DM ^ n₁) * (DZ * (DM ^ k * DM ^ n₂))) := by ac_rfl
  rw [hR] at hcomb
  exact hcomb

/-!
## 5. Two-Port Asynchronous UC Realization & Core Theorems (`refl`, `trans`, `dummy_adversary`)
-/

/-- **Two-Port Asynchronous UC Realization (`AsyncUC_Realizes`, fixes `R2-LEAN-07`):**
    Protocol `π : AsyncMachine (IOIn ⊕ AdvIn) (IOOut ⊕ AdvOut)` asynchronously UC-realizes
    ideal functionality `F : AsyncMachine (IOIn ⊕ FAdvIn) (IOOut ⊕ FAdvOut)` (sharing the
    EXACT same honest I/O interface `(IOIn, IOOut)`) via adversarial-port simulator
    `Sim : AsyncAdapter AdvIn AdvOut FAdvIn FAdvOut` with exact distinguishing loss `eps` iff:
      1. `Sim` sits STRICTLY on the adversarial port via `liftAdvAdapter Sim` (never intercepting
         or forging honest I/O messages `.inl`), AND
      2. Environment `Z` and protocol/ideal machine use strictly separated coin tapes
         (`coinsZ` vs `TapeVec`), AND
      3. For EVERY `Z`, `sched`, `N`, `zBits`, `mBits`:
           `distAdv (runAsync π Z sched N) (runAsync (AsyncComp (liftAdvAdapter Sim) F) Z sched N) zBits mBits ≤ eps`. -/
def AsyncUC_Realizes {IOIn IOOut AdvIn AdvOut FAdvIn FAdvOut : Type}
    (π : AsyncMachine (IOIn ⊕ AdvIn) (IOOut ⊕ AdvOut))
    (F : AsyncMachine (IOIn ⊕ FAdvIn) (IOOut ⊕ FAdvOut))
    (Sim : AsyncAdapter AdvIn AdvOut FAdvIn FAdvOut)
    (eps : NonNegRat) : Prop :=
  ∀ (Z : AsyncEnv (IOIn ⊕ AdvIn) (IOOut ⊕ AdvOut)) (sched : Sched) (N zBits mBits : Nat),
    distAdv
      (runAsync π Z sched N)
      (runAsync (AsyncComp (liftAdvAdapter Sim) F) Z sched N)
      zBits mBits ≤ eps

/-- **Theorem 1 (`async_uc_refl`):**
    Reflexivity of two-port Asynchronous UC realization with exact `0` loss via `idAdapter`. -/
theorem async_uc_refl {IOIn IOOut AdvIn AdvOut : Type}
    (π : AsyncMachine (IOIn ⊕ AdvIn) (IOOut ⊕ AdvOut)) :
    AsyncUC_Realizes π π (idAdapter AdvIn AdvOut) NonNegRat.zero := by
  intro Z sched N zBits mBits
  have hEq : ratEq
      (acceptProb (runAsync (AsyncComp (liftAdvAdapter (idAdapter AdvIn AdvOut)) π) Z sched N) zBits mBits)
      (acceptProb (runAsync π Z sched N) zBits mBits) :=
    acceptProb_zero_tapes_left _ _ zBits mBits (fun cZ tM => runAsync_liftAdv_id π Z sched N cZ tM)
  exact ratAbsDiff_le_of_ratEq rfl hEq (distAdv_self _ _ _)

/-- **Theorem 2 (`async_uc_trans`):**
    Transitivity of two-port Asynchronous UC realization with exact additive `NonNegRat.add` loss:
    if `π` realizes `F` via `Sim₁` (loss `ε₁`) and `F` realizes `G` via `Sim₂` (loss `ε₂`),
    then `π` realizes `G` via `compAdapter Sim₁ Sim₂` (loss `ε₁ + ε₂`). -/
theorem async_uc_trans {IOIn IOOut A1 O1 A2 O2 A3 O3 : Type}
    {π : AsyncMachine (IOIn ⊕ A1) (IOOut ⊕ O1)}
    {F : AsyncMachine (IOIn ⊕ A2) (IOOut ⊕ O2)}
    {G : AsyncMachine (IOIn ⊕ A3) (IOOut ⊕ O3)}
    {Sim₁ : AsyncAdapter A1 O1 A2 O2}
    {Sim₂ : AsyncAdapter A2 O2 A3 O3}
    {ε₁ ε₂ : NonNegRat}
    (h₁ : AsyncUC_Realizes π F Sim₁ ε₁)
    (h₂ : AsyncUC_Realizes F G Sim₂ ε₂) :
    AsyncUC_Realizes π G (compAdapter Sim₁ Sim₂) (ε₁.add ε₂) := by
  intro Z sched N zBits mBits
  have hTri := distAdv_triangle
    (runAsync π Z sched N)
    (runAsync (AsyncComp (liftAdvAdapter Sim₁) F) Z sched N)
    (runAsync (AsyncComp (liftAdvAdapter (compAdapter Sim₁ Sim₂)) G) Z sched N)
    zBits mBits
  have hFirst : distAdv (runAsync π Z sched N)
      (runAsync (AsyncComp (liftAdvAdapter Sim₁) F) Z sched N) zBits mBits ≤ ε₁ :=
    h₁ Z sched N zBits mBits
  have hAssoc : ratEq
      (acceptProb (runAsync (AsyncComp (liftAdvAdapter (compAdapter Sim₁ Sim₂)) G) Z sched N) zBits mBits)
      (acceptProb (runAsync (AsyncComp (liftAdvAdapter Sim₁) (AsyncComp (liftAdvAdapter Sim₂) G)) Z sched N) zBits mBits) :=
    acceptProb_assoc_tapes _ _ zBits mBits
      (fun cZ t₁ t₂ tG => runAsync_liftAdv_comp Sim₁ Sim₂ G Z sched N cZ t₁ t₂ tG)
  have hSecond :
      distAdv (runAsync (AsyncComp (liftAdvAdapter Sim₁) F) Z sched N)
              (runAsync (AsyncComp (liftAdvAdapter (compAdapter Sim₁ Sim₂)) G) Z sched N)
              zBits mBits ≤ ε₂ := by
    apply ratAbsDiff_le_of_ratEq rfl hAssoc
    apply distAdv_avg_le
    intro t₁
    have hL : ratEq
        (acceptProb (fun cZ tF => runAsync (AsyncComp (liftAdvAdapter Sim₁) F) Z sched N cZ (appendTapes t₁ tF)) zBits mBits)
        (acceptProb (runAsync F (wrapEnv (liftAdvAdapter Sim₁) t₁ Z N) sched N) zBits mBits) :=
      acceptProb_congr zBits mBits (fun cZ tF => runAsync_wrapEnv (liftAdvAdapter Sim₁) t₁ F Z sched N cZ tF)
    have hR : ratEq
        (acceptProb (fun cZ t₂G => runAsync (AsyncComp (liftAdvAdapter Sim₁) (AsyncComp (liftAdvAdapter Sim₂) G)) Z sched N cZ (appendTapes t₁ t₂G)) zBits mBits)
        (acceptProb (runAsync (AsyncComp (liftAdvAdapter Sim₂) G) (wrapEnv (liftAdvAdapter Sim₁) t₁ Z N) sched N) zBits mBits) :=
      acceptProb_congr zBits mBits
        (fun cZ t₂G => runAsync_wrapEnv (liftAdvAdapter Sim₁) t₁ (AsyncComp (liftAdvAdapter Sim₂) G) Z sched N cZ t₂G)
    exact ratAbsDiff_le_of_ratEq hL hR (h₂ (wrapEnv (liftAdvAdapter Sim₁) t₁ Z N) sched N zBits mBits)
  exact NonNegRat.le_trans hTri (NonNegRat.add_le_add hFirst hSecond)

/-- Dummy adversary transparently relaying all adversarial-port messages. -/
def dummyAdv (NetAdvIn NetAdvOut : Type) : AsyncAdapter NetAdvIn NetAdvOut NetAdvIn NetAdvOut :=
  idAdapter NetAdvIn NetAdvOut

/-- Realization of `F` by `π` against an explicit adversarial-port adversary `A` via `SimA`. -/
def AsyncUC_Realizes_WithAdv {IOIn IOOut EnvAdvIn EnvAdvOut NetAdvIn NetAdvOut FAdvIn FAdvOut : Type}
    (π : AsyncMachine (IOIn ⊕ NetAdvIn) (IOOut ⊕ NetAdvOut))
    (F : AsyncMachine (IOIn ⊕ FAdvIn) (IOOut ⊕ FAdvOut))
    (A : AsyncAdapter EnvAdvIn EnvAdvOut NetAdvIn NetAdvOut)
    (SimA : AsyncAdapter EnvAdvIn EnvAdvOut FAdvIn FAdvOut)
    (eps : NonNegRat) : Prop :=
  AsyncUC_Realizes (AsyncComp (liftAdvAdapter A) π) F SimA eps

/-- Realization of `F` by `π` against the dummy adversary via dummy simulator `SimD`. -/
def AsyncUC_Realizes_Dummy {IOIn IOOut NetAdvIn NetAdvOut FAdvIn FAdvOut : Type}
    (π : AsyncMachine (IOIn ⊕ NetAdvIn) (IOOut ⊕ NetAdvOut))
    (F : AsyncMachine (IOIn ⊕ FAdvIn) (IOOut ⊕ FAdvOut))
    (SimD : AsyncAdapter NetAdvIn NetAdvOut FAdvIn FAdvOut)
    (eps : NonNegRat) : Prop :=
  AsyncUC_Realizes_WithAdv π F (dummyAdv NetAdvIn NetAdvOut) SimD eps

/-- **Theorem 3 (`async_uc_dummy_adversary`):**
    Canetti's Dummy Adversary Equivalence Theorem on the two-port interface:
    `π` UC-realizes `F` with loss `eps` against the dummy adversary iff for EVERY
    adversarial interface `(EnvAdvIn, EnvAdvOut)` and EVERY adversarial-port adversary `A`,
    there exists a composed adversarial-port simulator `SimA` realizing `F` with loss `eps`. -/
theorem async_uc_dummy_adversary {IOIn IOOut NetAdvIn NetAdvOut FAdvIn FAdvOut : Type}
    (π : AsyncMachine (IOIn ⊕ NetAdvIn) (IOOut ⊕ NetAdvOut))
    (F : AsyncMachine (IOIn ⊕ FAdvIn) (IOOut ⊕ FAdvOut))
    (eps : NonNegRat) :
    (∃ SimD, AsyncUC_Realizes_Dummy π F SimD eps) ↔
    (∀ (EnvAdvIn EnvAdvOut : Type) (A : AsyncAdapter EnvAdvIn EnvAdvOut NetAdvIn NetAdvOut),
      ∃ SimA, AsyncUC_Realizes_WithAdv π F A SimA eps) := by
  constructor
  · rintro ⟨SimD, hDummy⟩ EnvAdvIn EnvAdvOut A
    refine ⟨compAdapter A SimD, ?_⟩
    intro Z sched N zBits mBits
    have hAssoc : ratEq
        (acceptProb (runAsync (AsyncComp (liftAdvAdapter (compAdapter A SimD)) F) Z sched N) zBits mBits)
        (acceptProb (runAsync (AsyncComp (liftAdvAdapter A) (AsyncComp (liftAdvAdapter SimD) F)) Z sched N) zBits mBits) :=
      acceptProb_assoc_tapes _ _ zBits mBits
        (fun cZ tA tD tF => runAsync_liftAdv_comp A SimD F Z sched N cZ tA tD tF)
    apply ratAbsDiff_le_of_ratEq rfl hAssoc
    apply distAdv_avg_le
    intro tA
    have hL1 : ratEq
        (acceptProb (fun cZ tπ => runAsync (AsyncComp (liftAdvAdapter A) π) Z sched N cZ (appendTapes tA tπ)) zBits mBits)
        (acceptProb (runAsync π (wrapEnv (liftAdvAdapter A) tA Z N) sched N) zBits mBits) :=
      acceptProb_congr zBits mBits (fun cZ tπ => runAsync_wrapEnv (liftAdvAdapter A) tA π Z sched N cZ tπ)
    have hL2 : ratEq
        (acceptProb (runAsync (AsyncComp (liftAdvAdapter (dummyAdv NetAdvIn NetAdvOut)) π) (wrapEnv (liftAdvAdapter A) tA Z N) sched N) zBits mBits)
        (acceptProb (runAsync π (wrapEnv (liftAdvAdapter A) tA Z N) sched N) zBits mBits) :=
      acceptProb_zero_tapes_left _ _ zBits mBits
        (fun cZ tπ => runAsync_liftAdv_id π (wrapEnv (liftAdvAdapter A) tA Z N) sched N cZ tπ)
    have hL : ratEq
        (acceptProb (fun cZ tπ => runAsync (AsyncComp (liftAdvAdapter A) π) Z sched N cZ (appendTapes tA tπ)) zBits mBits)
        (acceptProb (runAsync (AsyncComp (liftAdvAdapter (dummyAdv NetAdvIn NetAdvOut)) π) (wrapEnv (liftAdvAdapter A) tA Z N) sched N) zBits mBits) := by
      unfold ratEq at hL1 hL2 ⊢
      have hmul :
          (acceptProb (fun cZ tπ => runAsync (AsyncComp (liftAdvAdapter A) π) Z sched N cZ (appendTapes tA tπ)) zBits mBits).num *
          (acceptProb (runAsync (AsyncComp (liftAdvAdapter (dummyAdv NetAdvIn NetAdvOut)) π) (wrapEnv (liftAdvAdapter A) tA Z N) sched N) zBits mBits).den *
          (acceptProb (runAsync π (wrapEnv (liftAdvAdapter A) tA Z N) sched N) zBits mBits).den =
          (acceptProb (runAsync (AsyncComp (liftAdvAdapter (dummyAdv NetAdvIn NetAdvOut)) π) (wrapEnv (liftAdvAdapter A) tA Z N) sched N) zBits mBits).num *
          (acceptProb (fun cZ tπ => runAsync (AsyncComp (liftAdvAdapter A) π) Z sched N cZ (appendTapes tA tπ)) zBits mBits).den *
          (acceptProb (runAsync π (wrapEnv (liftAdvAdapter A) tA Z N) sched N) zBits mBits).den := by
        calc _ = ((acceptProb (fun cZ tπ => runAsync (AsyncComp (liftAdvAdapter A) π) Z sched N cZ (appendTapes tA tπ)) zBits mBits).num *
                  (acceptProb (runAsync π (wrapEnv (liftAdvAdapter A) tA Z N) sched N) zBits mBits).den) *
                  (acceptProb (runAsync (AsyncComp (liftAdvAdapter (dummyAdv NetAdvIn NetAdvOut)) π) (wrapEnv (liftAdvAdapter A) tA Z N) sched N) zBits mBits).den := by ac_rfl
          _ = ((acceptProb (runAsync π (wrapEnv (liftAdvAdapter A) tA Z N) sched N) zBits mBits).num *
                (acceptProb (fun cZ tπ => runAsync (AsyncComp (liftAdvAdapter A) π) Z sched N cZ (appendTapes tA tπ)) zBits mBits).den) *
                (acceptProb (runAsync (AsyncComp (liftAdvAdapter (dummyAdv NetAdvIn NetAdvOut)) π) (wrapEnv (liftAdvAdapter A) tA Z N) sched N) zBits mBits).den := by rw [hL1]
          _ = ((acceptProb (runAsync π (wrapEnv (liftAdvAdapter A) tA Z N) sched N) zBits mBits).num *
                (acceptProb (runAsync (AsyncComp (liftAdvAdapter (dummyAdv NetAdvIn NetAdvOut)) π) (wrapEnv (liftAdvAdapter A) tA Z N) sched N) zBits mBits).den) *
                (acceptProb (fun cZ tπ => runAsync (AsyncComp (liftAdvAdapter A) π) Z sched N cZ (appendTapes tA tπ)) zBits mBits).den := by ac_rfl
          _ = ((acceptProb (runAsync (AsyncComp (liftAdvAdapter (dummyAdv NetAdvIn NetAdvOut)) π) (wrapEnv (liftAdvAdapter A) tA Z N) sched N) zBits mBits).num *
                (acceptProb (runAsync π (wrapEnv (liftAdvAdapter A) tA Z N) sched N) zBits mBits).den) *
                (acceptProb (fun cZ tπ => runAsync (AsyncComp (liftAdvAdapter A) π) Z sched N cZ (appendTapes tA tπ)) zBits mBits).den := by rw [← hL2]
          _ = _ := by ac_rfl
      exact Nat.eq_of_mul_eq_mul_right (acceptProb _ zBits mBits).denPos hmul
    have hR : ratEq
        (acceptProb (fun cZ tDF => runAsync (AsyncComp (liftAdvAdapter A) (AsyncComp (liftAdvAdapter SimD) F)) Z sched N cZ (appendTapes tA tDF)) zBits mBits)
        (acceptProb (runAsync (AsyncComp (liftAdvAdapter SimD) F) (wrapEnv (liftAdvAdapter A) tA Z N) sched N) zBits mBits) :=
      acceptProb_congr zBits mBits
        (fun cZ tDF => runAsync_wrapEnv (liftAdvAdapter A) tA (AsyncComp (liftAdvAdapter SimD) F) Z sched N cZ tDF)
    exact ratAbsDiff_le_of_ratEq hL hR (hDummy (wrapEnv (liftAdvAdapter A) tA Z N) sched N zBits mBits)
  · intro hAll
    exact hAll NetAdvIn NetAdvOut (dummyAdv NetAdvIn NetAdvOut)

/-!
## 6. Universal Composition Theorem (`async_uc_composition_theorem`)
-/

/-- **Theorem 4 (`async_uc_composition_theorem`):**
    Universal Composition Theorem for Two-Port Re-Entrant Asynchronous UC:
    If protocol `π` UC-realizes `F` via adversarial-port simulator `SimF` with loss `ε₁`,
    and hybrid protocol `ρ^F` (`AsyncComp (liftIOAdapter ρ) F`) UC-realizes `G` via
    adversarial-port simulator `SimG` with loss `ε₂`, then the composed protocol `ρ^π`
    (`AsyncComp (liftIOAdapter ρ) π`) UC-realizes `G` via adversarial-port simulator
    `compAdapter SimF SimG` with exact additive loss `ε₁ + ε₂`! -/
theorem async_uc_composition_theorem
    {OuterIOIn OuterIOOut SubIOIn SubIOOut AdvIn AdvOut FAdvIn FAdvOut GAdvIn GAdvOut : Type}
    {π : AsyncMachine (SubIOIn ⊕ AdvIn) (SubIOOut ⊕ AdvOut)}
    {F : AsyncMachine (SubIOIn ⊕ FAdvIn) (SubIOOut ⊕ FAdvOut)}
    {G : AsyncMachine (OuterIOIn ⊕ GAdvIn) (OuterIOOut ⊕ GAdvOut)}
    {ρ : AsyncAdapter OuterIOIn OuterIOOut SubIOIn SubIOOut}
    {SimF : AsyncAdapter AdvIn AdvOut FAdvIn FAdvOut}
    {SimG : AsyncAdapter FAdvIn FAdvOut GAdvIn GAdvOut}
    {ε₁ ε₂ : NonNegRat}
    (h₁ : AsyncUC_Realizes π F SimF ε₁)
    (h₂ : AsyncUC_Realizes (AsyncComp (liftIOAdapter ρ) F) G SimG ε₂) :
    AsyncUC_Realizes
      (AsyncComp (liftIOAdapter ρ) π)
      G
      (compAdapter SimF SimG)
      (ε₁.add ε₂) := by
  intro Z sched N zBits mBits
  have hTri := distAdv_triangle
    (runAsync (AsyncComp (liftIOAdapter ρ) π) Z sched N)
    (runAsync (AsyncComp (liftIOAdapter ρ) (AsyncComp (liftAdvAdapter SimF) F)) Z sched N)
    (runAsync (AsyncComp (liftAdvAdapter (compAdapter SimF SimG)) G) Z sched N)
    zBits mBits
  -- First hybrid hop: replace `π` by `SimF ∘ F` inside `ρ` (loss `≤ ε₁`)
  have hHop1 :
      distAdv (runAsync (AsyncComp (liftIOAdapter ρ) π) Z sched N)
              (runAsync (AsyncComp (liftIOAdapter ρ) (AsyncComp (liftAdvAdapter SimF) F)) Z sched N)
              zBits mBits ≤ ε₁ := by
    apply distAdv_avg_le
    intro tρ
    have hL : ratEq
        (acceptProb (fun cZ tπ => runAsync (AsyncComp (liftIOAdapter ρ) π) Z sched N cZ (appendTapes tρ tπ)) zBits mBits)
        (acceptProb (runAsync π (wrapEnv (liftIOAdapter ρ) tρ Z N) sched N) zBits mBits) :=
      acceptProb_congr zBits mBits (fun cZ tπ => runAsync_wrapEnv (liftIOAdapter ρ) tρ π Z sched N cZ tπ)
    have hR : ratEq
        (acceptProb (fun cZ tSF => runAsync (AsyncComp (liftIOAdapter ρ) (AsyncComp (liftAdvAdapter SimF) F)) Z sched N cZ (appendTapes tρ tSF)) zBits mBits)
        (acceptProb (runAsync (AsyncComp (liftAdvAdapter SimF) F) (wrapEnv (liftIOAdapter ρ) tρ Z N) sched N) zBits mBits) :=
      acceptProb_congr zBits mBits
        (fun cZ tSF => runAsync_wrapEnv (liftIOAdapter ρ) tρ (AsyncComp (liftAdvAdapter SimF) F) Z sched N cZ tSF)
    exact ratAbsDiff_le_of_ratEq hL hR (h₁ (wrapEnv (liftIOAdapter ρ) tρ Z N) sched N zBits mBits)
  -- Second hybrid hop: commute `ρ` and `SimF`, then absorb `SimF` into `Z` and apply `h₂` (loss `≤ ε₂`)
  have hComm : ratEq
      (acceptProb (runAsync (AsyncComp (liftIOAdapter ρ) (AsyncComp (liftAdvAdapter SimF) F)) Z sched N) zBits mBits)
      (acceptProb (runAsync (AsyncComp (liftAdvAdapter SimF) (AsyncComp (liftIOAdapter ρ) F)) Z sched N) zBits mBits) :=
    acceptProb_swap_first_two _ _ zBits mBits
      (fun cZ tρ tSim tF => runAsync_disjoint_comm ρ SimF F Z sched N cZ tρ tSim tF)
  have hAssoc : ratEq
      (acceptProb (runAsync (AsyncComp (liftAdvAdapter (compAdapter SimF SimG)) G) Z sched N) zBits mBits)
      (acceptProb (runAsync (AsyncComp (liftAdvAdapter SimF) (AsyncComp (liftAdvAdapter SimG) G)) Z sched N) zBits mBits) :=
    acceptProb_assoc_tapes _ _ zBits mBits
      (fun cZ tF tG tM => runAsync_liftAdv_comp SimF SimG G Z sched N cZ tF tG tM)
  have hHop2 :
      distAdv (runAsync (AsyncComp (liftIOAdapter ρ) (AsyncComp (liftAdvAdapter SimF) F)) Z sched N)
              (runAsync (AsyncComp (liftAdvAdapter (compAdapter SimF SimG)) G) Z sched N)
              zBits mBits ≤ ε₂ := by
    apply ratAbsDiff_le_of_ratEq hComm hAssoc
    apply distAdv_avg_le
    intro tSimF
    have hL : ratEq
        (acceptProb (fun cZ tρF => runAsync (AsyncComp (liftAdvAdapter SimF) (AsyncComp (liftIOAdapter ρ) F)) Z sched N cZ (appendTapes tSimF tρF)) zBits mBits)
        (acceptProb (runAsync (AsyncComp (liftIOAdapter ρ) F) (wrapEnv (liftAdvAdapter SimF) tSimF Z N) sched N) zBits mBits) :=
      acceptProb_congr zBits mBits
        (fun cZ tρF => runAsync_wrapEnv (liftAdvAdapter SimF) tSimF (AsyncComp (liftIOAdapter ρ) F) Z sched N cZ tρF)
    have hR : ratEq
        (acceptProb (fun cZ tGG => runAsync (AsyncComp (liftAdvAdapter SimF) (AsyncComp (liftAdvAdapter SimG) G)) Z sched N cZ (appendTapes tSimF tGG)) zBits mBits)
        (acceptProb (runAsync (AsyncComp (liftAdvAdapter SimG) G) (wrapEnv (liftAdvAdapter SimF) tSimF Z N) sched N) zBits mBits) :=
      acceptProb_congr zBits mBits
        (fun cZ tGG => runAsync_wrapEnv (liftAdvAdapter SimF) tSimF (AsyncComp (liftAdvAdapter SimG) G) Z sched N cZ tGG)
    exact ratAbsDiff_le_of_ratEq hL hR (h₂ (wrapEnv (liftAdvAdapter SimF) tSimF Z N) sched N zBits mBits)
  exact NonNegRat.le_trans hTri (NonNegRat.add_le_add hHop1 hHop2)

/-!
## 7. Multi-Session Concurrent Composition with Per-Session Independent Coins
    (`async_uc_multi_session_hybrid`)
-/

/-- Update a single session slot `idx : Fin m` in a session-indexed state table. -/
def updateSlot {m : Nat} {α : Type} (tbl : Fin m → α) (idx : Fin m) (val : α) : Fin m → α :=
  fun i => if i = idx then val else tbl i

/-- Extract the `idx`-th independent `k`-tape block from a `(m * k)`-tape vector. -/
def sessionBlock {m k : Nat} (t : TapeVec (m * k)) (idx : Fin m) : TapeVec k :=
  fun j => t ⟨idx.val * k + j.val, by
    have h1 : idx.val * k + j.val < idx.val * k + k := Nat.add_lt_add_left j.isLt _
    have h2 : idx.val * k + k = (idx.val + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
    have h3 : (idx.val + 1) * k ≤ m * k := Nat.mul_le_mul_right k idx.isLt
    omega⟩

/-- `m`-session concurrent multiplexing of machine `P`, routing each message with `msg.sid < m`
    to independent session copy `msg.sid` with its own disjoint coin tapes `sessionBlock tapes idx`. -/
def multiSession (m : Nat) {EnvIn EnvOut : Type} (P : AsyncMachine EnvIn EnvOut) :
    AsyncMachine EnvIn EnvOut where
  State    := Fin m → P.State
  init     := fun _ => P.init
  numTapes := m * P.numTapes
  step     := fun tbl tapes sched bud msg =>
    if h : msg.sid < m then
      let idx : Fin m := ⟨msg.sid, h⟩
      let (s', optOut) := P.step (tbl idx) (sessionBlock tapes idx) sched bud msg
      (updateSlot tbl idx s', optOut)
    else
      (tbl, none)

/-- `m`-session concurrent multiplexing of two-port ideal machine `AsyncComp (liftAdvAdapter Sim) F`. -/
def multiSessionIdeal (m : Nat) {IOIn IOOut AdvIn AdvOut FAdvIn FAdvOut : Type}
    (Sim : AsyncAdapter AdvIn AdvOut FAdvIn FAdvOut)
    (F : AsyncMachine (IOIn ⊕ FAdvIn) (IOOut ⊕ FAdvOut)) :
    AsyncMachine (IOIn ⊕ AdvIn) (IOOut ⊕ AdvOut) :=
  multiSession m (AsyncComp (liftAdvAdapter Sim) F)

private theorem sid_sub_lt {s k m : Nat} (hm : s < m) (hge : k ≤ s) : s - k < m - k := by omega
private theorem sid_ge_of_not_lt {s k : Nat} (hnot : ¬ s < k) : k ≤ s := by omega
private theorem sid_ge_succ_of_ne_not_lt {s k : Nat} (hne : s ≠ k) (hnot : ¬ s < k) : k + 1 ≤ s := by omega
private theorem sid_not_lt_succ {s k : Nat} (hne : s ≠ k) (hnot : ¬ s < k) : ¬ s < k + 1 := by omega
private theorem sid_sub_eq_succ {s k : Nat} (hge : k + 1 ≤ s) : s - k = (s - (k + 1)) + 1 := by omega
private theorem sid_sub_ge_one {s k : Nat} (hge : k + 1 ≤ s) : 1 ≤ s - k := by omega

/-- `k`-th hybrid `m`-session machine (`k ≤ m`): sessions `sid < k` execute `π` with their
    own `k * π.numTapes` tapes, while sessions `k ≤ sid < m` execute `F` with their own
    `(m - k) * F.numTapes` tapes. -/
def hybridMultiSession (m k : Nat) {EnvIn EnvOut : Type}
    (π F : AsyncMachine EnvIn EnvOut) : AsyncMachine EnvIn EnvOut where
  State    := (Fin m → π.State) × (Fin m → F.State)
  init     := (fun _ => π.init, fun _ => F.init)
  numTapes := k * π.numTapes + (m - k) * F.numTapes
  step     := fun (tblPi, tblF) tapes sched bud msg =>
    if hm : msg.sid < m then
      let idx : Fin m := ⟨msg.sid, hm⟩
      if hk : msg.sid < k then
        let tPi := sessionBlock (splitLeft tapes) ⟨msg.sid, hk⟩
        let (s', optOut) := π.step (tblPi idx) tPi sched bud msg
        ((updateSlot tblPi idx s', tblF), optOut)
      else
        let hrel : msg.sid - k < m - k := sid_sub_lt hm (sid_ge_of_not_lt hk)
        let tF := sessionBlock (splitRight tapes) ⟨msg.sid - k, hrel⟩
        let (s', optOut) := F.step (tblF idx) tF sched bud msg
        ((tblPi, updateSlot tblF idx s'), optOut)
    else
      ((tblPi, tblF), none)

/-- Single-session hybrid reduction environment isolating session `k` (`k < m`) with
    independent fixed tapes `tLeft` (for sessions `< k`) and `tRight` (for sessions `> k`),
    forwarding session `k` to the external challenge machine (`π` vs `F`). -/
def hybridSessionEnv (m k : Nat) {EnvIn EnvOut : Type}
    (π F : AsyncMachine EnvIn EnvOut)
    (tLeft : TapeVec (k * π.numTapes))
    (tRight : TapeVec ((m - (k + 1)) * F.numTapes))
    (Z : AsyncEnv EnvIn EnvOut) (N : Nat) :
    AsyncEnv EnvIn EnvOut where
  State := Z.State × (Fin m → π.State) × (Fin m → F.State) ×
           ActivationToken EnvIn × Option EnvOut × Bool × Nat
  init  := (Z.init, fun _ => π.init, fun _ => F.init, ActivationToken.init N, none, false, N)
  next  := fun (zState, tblPi, tblF, tok, localOut, useExt, rem) coinsZ sched extOut =>
    let lastOut := if useExt then extOut else localOut
    let (zState1, optNewMsg) := Z.next zState coinsZ sched lastOut
    let tok1 := tok.enqueueOpt optNewMsg
    let (tok2, optDelivered) := tok1.deliver sched rem
    let tok3 := tok2.decBudget
    match optDelivered with
    | none =>
        ((zState1, tblPi, tblF, tok3, none, false, rem - 1), none)
    | some msg =>
        if h : msg.sid < m then
          if heq : msg.sid = k then
            ((zState1, tblPi, tblF, tok3, none, true, rem - 1), some msg)
          else if hlt : msg.sid < k then
            let idx : Fin m := ⟨msg.sid, h⟩
            let tPi := sessionBlock tLeft ⟨msg.sid, hlt⟩
            let (s', optOut) := π.step (tblPi idx) tPi sched tok2.budget msg
            ((zState1, updateSlot tblPi idx s', tblF, tok3, optOut, false, rem - 1), none)
          else
            let idx : Fin m := ⟨msg.sid, h⟩
            let hrel : msg.sid - (k + 1) < m - (k + 1) :=
              sid_sub_lt h (sid_ge_succ_of_ne_not_lt heq hlt)
            let tF := sessionBlock tRight ⟨msg.sid - (k + 1), hrel⟩
            let (s', optOut) := F.step (tblF idx) tF sched tok2.budget msg
            ((zState1, tblPi, updateSlot tblF idx s', tok3, optOut, false, rem - 1), none)
        else
          ((zState1, tblPi, tblF, tok3, none, false, rem - 1), none)
  decide := fun (zState, _, _, _, _, _, _) => Z.decide zState

private theorem sessionBlock_append_last {k n : Nat}
    (tLeft : TapeVec (k * n)) (tLast : TapeVec n) (idx : Fin (k + 1)) :
    sessionBlock (castTapes (Nat.succ_mul k n).symm (appendTapes tLeft tLast)) idx =
      if h : idx.val < k then sessionBlock tLeft ⟨idx.val, h⟩ else tLast := by
  by_cases h : idx.val < k
  · simp only [h, ↓reduceDIte]
    funext j
    simp only [sessionBlock, castTapes, appendTapes]
    have hlt : idx.val * n + j.val < k * n := by
      have h1 : idx.val * n + j.val < (idx.val + 1) * n := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
      have h2 : (idx.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n h
      omega
    simp only [hlt, ↓reduceDIte]
  · simp only [h, ↓reduceDIte]
    have heq : idx.val = k := by omega
    funext j
    simp only [sessionBlock, castTapes, appendTapes]
    have hnot : ¬ (idx.val * n + j.val < k * n) := by rw [heq]; omega
    simp only [hnot, ↓reduceDIte]
    exact congrArg tLast (Fin.ext (by dsimp only; rw [heq, Nat.add_sub_cancel_left]))

private theorem sessionBlock_append_first {r n : Nat}
    (tFirst : TapeVec n) (tRight : TapeVec (r * n)) (idx : Fin (r + 1)) :
    sessionBlock (castTapes (by rw [Nat.succ_mul, Nat.add_comm] : n + r * n = (r + 1) * n) (appendTapes tFirst tRight)) idx =
      if h : idx.val = 0 then tFirst else sessionBlock tRight ⟨idx.val - 1, by omega⟩ := by
  by_cases h : idx.val = 0
  · simp only [h, ↓reduceDIte]
    funext j
    simp only [sessionBlock, castTapes, appendTapes, h, Nat.zero_mul, Nat.zero_add, j.isLt, ↓reduceDIte]
  · simp only [h, ↓reduceDIte]
    funext j
    simp only [sessionBlock, castTapes, appendTapes]
    have hge : n ≤ idx.val * n := by
      have h1 : 1 ≤ idx.val := by omega
      simpa using Nat.mul_le_mul_right n h1
    have hnot : ¬ (idx.val * n + j.val < n) := by omega
    simp only [hnot, ↓reduceDIte]
    have hsub : idx.val * n + j.val - n = (idx.val - 1) * n + j.val := by
      cases hx : idx.val with
      | zero => exact absurd hx h
      | succ p =>
          rw [Nat.succ_mul, Nat.succ_sub_one]
          omega
    exact congrArg tRight (Fin.ext hsub)

private theorem runAsyncLoop_hybrid_zero (m : Nat) {EnvIn EnvOut : Type}
    (π F : AsyncMachine EnvIn EnvOut) (Z : AsyncEnv EnvIn EnvOut)
    (sched : Sched) (coinsZ : CoinTape) (tF : TapeVec (m * F.numTapes)) :
    ∀ (fuel : Nat) (zState : Z.State) (tblPi : Fin m → π.State) (tblF : Fin m → F.State)
      (tok : ActivationToken EnvIn) (lastOut : Option EnvOut),
      runAsyncLoop (hybridMultiSession m 0 π F) Z sched coinsZ
        (castTapes (by simp : m * F.numTapes = 0 * π.numTapes + (m - 0) * F.numTapes) tF)
        fuel zState (tblPi, tblF) tok lastOut =
      runAsyncLoop (multiSession m F) Z sched coinsZ tF fuel zState tblF tok lastOut
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, zState, tblPi, tblF, tok, lastOut => by
      simp only [runAsyncLoop]
      cases hdel : ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).2 with
      | none =>
          exact runAsyncLoop_hybrid_zero m π F Z sched coinsZ tF fuel _ tblPi tblF _ none
      | some msg =>
          simp only [hybridMultiSession, multiSession]
          by_cases h : msg.sid < m
          · simp only [h, ↓reduceDIte, Nat.not_lt_zero]
            have hblock :
                sessionBlock (splitRight (castTapes (by simp : m * F.numTapes = 0 * π.numTapes + (m - 0) * F.numTapes) tF))
                  ⟨msg.sid - 0, sid_sub_lt h (Nat.zero_le _)⟩ =
                sessionBlock tF ⟨msg.sid, h⟩ := by
              funext j
              simp only [sessionBlock, splitRight, castTapes, Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
            rw [hblock]
            exact runAsyncLoop_hybrid_zero m π F Z sched coinsZ tF fuel _ tblPi _ _ _
          · simp only [h, ↓reduceDIte]
            exact runAsyncLoop_hybrid_zero m π F Z sched coinsZ tF fuel _ tblPi tblF _ none

private theorem runAsyncLoop_hybrid_full (m : Nat) {EnvIn EnvOut : Type}
    (π F : AsyncMachine EnvIn EnvOut) (Z : AsyncEnv EnvIn EnvOut)
    (sched : Sched) (coinsZ : CoinTape) (tPi : TapeVec (m * π.numTapes)) :
    ∀ (fuel : Nat) (zState : Z.State) (tblPi : Fin m → π.State) (tblF : Fin m → F.State)
      (tok : ActivationToken EnvIn) (lastOut : Option EnvOut),
      runAsyncLoop (hybridMultiSession m m π F) Z sched coinsZ
        (castTapes (by simp : m * π.numTapes = m * π.numTapes + (m - m) * F.numTapes) tPi)
        fuel zState (tblPi, tblF) tok lastOut =
      runAsyncLoop (multiSession m π) Z sched coinsZ tPi fuel zState tblPi tok lastOut
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, zState, tblPi, tblF, tok, lastOut => by
      simp only [runAsyncLoop]
      cases hdel : ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).2 with
      | none =>
          exact runAsyncLoop_hybrid_full m π F Z sched coinsZ tPi fuel _ tblPi tblF _ none
      | some msg =>
          simp only [hybridMultiSession, multiSession]
          by_cases h : msg.sid < m
          · simp only [h, ↓reduceDIte]
            have hblock :
                sessionBlock (splitLeft (castTapes (by simp : m * π.numTapes = m * π.numTapes + (m - m) * F.numTapes) tPi))
                  ⟨msg.sid, h⟩ =
                sessionBlock tPi ⟨msg.sid, h⟩ := by
              funext j
              simp only [sessionBlock, splitLeft, castTapes]
            rw [hblock]
            exact runAsyncLoop_hybrid_full m π F Z sched coinsZ tPi fuel _ _ tblF _ _
          · simp only [h, ↓reduceDIte]
            exact runAsyncLoop_hybrid_full m π F Z sched coinsZ tPi fuel _ tblPi tblF _ none

private theorem runAsyncLoop_hybrid_succ_eq_pi (m k : Nat) (hk : k < m) {EnvIn EnvOut : Type}
    (π F : AsyncMachine EnvIn EnvOut) (Z : AsyncEnv EnvIn EnvOut)
    (sched : Sched) (coinsZ : CoinTape)
    (tLeft : TapeVec (k * π.numTapes))
    (tRight : TapeVec ((m - (k + 1)) * F.numTapes))
    (tK : TapeVec π.numTapes) (N : Nat) :
    ∀ (fuel : Nat) (zState : Z.State) (tblPi : Fin m → π.State) (tblF : Fin m → F.State)
      (piK : π.State) (tok : ActivationToken EnvIn) (apExt : Option PartyId)
      (localOut extOut : Option EnvOut) (useExt : Bool),
      runAsyncLoop (hybridMultiSession m (k + 1) π F) Z sched coinsZ
        (appendTapes (castTapes (Nat.succ_mul k π.numTapes).symm (appendTapes tLeft tK)) tRight)
        fuel zState (updateSlot tblPi ⟨k, hk⟩ piK, tblF) tok (if useExt then extOut else localOut) =
      runAsyncLoop π (hybridSessionEnv m k π F tLeft tRight Z N) sched coinsZ tK fuel
        (zState, tblPi, tblF, tok, localOut, useExt, fuel) piK
        { budget := tok.budget, pending := [], activeParty := apExt } extOut
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, zState, tblPi, tblF, piK, tok, apExt, localOut, extOut, useExt => by
      let lastOut := if useExt then extOut else localOut
      let tAll := appendTapes (castTapes (Nat.succ_mul k π.numTapes).symm (appendTapes tLeft tK)) tRight
      change
        runAsyncLoop (hybridMultiSession m (k + 1) π F) Z sched coinsZ tAll (fuel + 1) zState
          (updateSlot tblPi ⟨k, hk⟩ piK, tblF) tok lastOut =
        runAsyncLoop π (hybridSessionEnv m k π F tLeft tRight Z N) sched coinsZ tK (fuel + 1)
          (zState, tblPi, tblF, tok, localOut, useExt, fuel + 1) piK
          { budget := tok.budget, pending := [], activeParty := apExt } extOut
      rw [runAsyncLoop, runAsyncLoop]
      have hNext :
          (hybridSessionEnv m k π F tLeft tRight Z N).next
            (zState, tblPi, tblF, tok, localOut, useExt, fuel + 1) coinsZ sched extOut =
          let (zState1, optNewMsg) := Z.next zState coinsZ sched lastOut
          let tok1 := tok.enqueueOpt optNewMsg
          let (tok2, optDelivered) := tok1.deliver sched (fuel + 1)
          let tok3 := tok2.decBudget
          match optDelivered with
          | none => ((zState1, tblPi, tblF, tok3, none, false, (fuel + 1) - 1), none)
          | some msg =>
              if h : msg.sid < m then
                if heq : msg.sid = k then
                  ((zState1, tblPi, tblF, tok3, none, true, (fuel + 1) - 1), some msg)
                else if hlt : msg.sid < k then
                  let idx : Fin m := ⟨msg.sid, h⟩
                  let tPi := sessionBlock tLeft ⟨msg.sid, hlt⟩
                  let (s', optOut) := π.step (tblPi idx) tPi sched tok2.budget msg
                  ((zState1, updateSlot tblPi idx s', tblF, tok3, optOut, false, (fuel + 1) - 1), none)
                else
                  let idx : Fin m := ⟨msg.sid, h⟩
                  let hrel : msg.sid - (k + 1) < m - (k + 1) :=
                    sid_sub_lt h (sid_ge_succ_of_ne_not_lt heq hlt)
                  let tF := sessionBlock tRight ⟨msg.sid - (k + 1), hrel⟩
                  let (s', optOut) := F.step (tblF idx) tF sched tok2.budget msg
                  ((zState1, tblPi, updateSlot tblF idx s', tok3, optOut, false, (fuel + 1) - 1), none)
              else
                ((zState1, tblPi, tblF, tok3, none, false, (fuel + 1) - 1), none) := rfl
      rw [hNext]
      dsimp only
      simp only [Nat.add_sub_cancel]
      have hbud :
          ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).1.budget =
          tok.budget := by
        unfold ActivationToken.deliver ActivationToken.enqueueOpt ActivationToken.enqueue
        cases (Z.next zState coinsZ sched lastOut).2 <;> cases tok.pending <;> rfl
      cases hdel : ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).2 with
      | none =>
          dsimp only
          have hD := ActivationToken.deliver_empty_enqueueOpt tok.budget apExt
            (none : Option (AsyncMsg EnvIn)) sched (fuel + 1)
          dsimp only at hD
          rw [hD]
          dsimp only
          have ih := runAsyncLoop_hybrid_succ_eq_pi m k hk π F Z sched coinsZ tLeft tRight tK N fuel
            (Z.next zState coinsZ sched lastOut).1 tblPi tblF piK
            ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).1.decBudget
            none none none false
          simpa only [ActivationToken.decBudget, hbud] using ih
      | some msg =>
          dsimp only
          have hStepDef :
              (hybridMultiSession m (k + 1) π F).step (updateSlot tblPi ⟨k, hk⟩ piK, tblF) tAll sched
                ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).1.budget msg =
              if hm : msg.sid < m then
                let idx : Fin m := ⟨msg.sid, hm⟩
                if hlt : msg.sid < k + 1 then
                  let tPi := sessionBlock (splitLeft tAll) ⟨msg.sid, hlt⟩
                  let (s', optOut) := π.step (updateSlot tblPi ⟨k, hk⟩ piK idx) tPi sched tok.budget msg
                  ((updateSlot (updateSlot tblPi ⟨k, hk⟩ piK) idx s', tblF), optOut)
                else
                  let hrel : msg.sid - (k + 1) < m - (k + 1) :=
                    sid_sub_lt hm (sid_ge_of_not_lt hlt)
                  let tF := sessionBlock (splitRight tAll) ⟨msg.sid - (k + 1), hrel⟩
                  let (s', optOut) := F.step (tblF idx) tF sched tok.budget msg
                  ((updateSlot tblPi ⟨k, hk⟩ piK, updateSlot tblF idx s'), optOut)
              else
                ((updateSlot tblPi ⟨k, hk⟩ piK, tblF), none) := by
            unfold hybridMultiSession
            dsimp only
            rw [hbud]
          simp only [hStepDef]
          by_cases hm : msg.sid < m
          · simp only [hm, ↓reduceDIte]
            by_cases heq : msg.sid = k
            · have hlt : msg.sid < k + 1 := heq ▸ Nat.lt_succ_self k
              simp only [heq, hlt, ↓reduceDIte, ↓reduceIte]
              have hD := ActivationToken.deliver_empty_enqueueOpt tok.budget apExt (some msg) sched (fuel + 1)
              dsimp only at hD
              rw [hD]
              dsimp only
              have hread : updateSlot tblPi ⟨k, hk⟩ piK ⟨k, hk⟩ = piK := by simp [updateSlot]
              have hupd :
                  updateSlot (updateSlot tblPi ⟨k, hk⟩ piK) ⟨k, hk⟩
                    (π.step piK tK sched tok.budget msg).1 =
                  updateSlot tblPi ⟨k, hk⟩ (π.step piK tK sched tok.budget msg).1 := by
                funext i; simp only [updateSlot]; split <;> rfl
              have hblk : sessionBlock (splitLeft tAll) ⟨k, Nat.lt_succ_self k⟩ = tK := by
                dsimp only [tAll]
                rw [splitLeft_appendTapes, sessionBlock_append_last]
                simp [Nat.lt_irrefl]
              have hlt' : k < k + 1 := Nat.lt_succ_self k
              simp only [hlt', ↓reduceDIte]
              rw [hblk, hread, hupd]
              have ih := runAsyncLoop_hybrid_succ_eq_pi m k hk π F Z sched coinsZ tLeft tRight tK N fuel
                (Z.next zState coinsZ sched lastOut).1 tblPi tblF
                (π.step piK tK sched tok.budget msg).1
                ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).1.decBudget
                (some msg.dst) none (π.step piK tK sched tok.budget msg).2 true
              simpa only [ActivationToken.decBudget, hbud] using ih
            · by_cases hltk : msg.sid < k
              · have hlt : msg.sid < k + 1 := Nat.lt_succ_of_lt hltk
                simp only [heq, hltk, hlt, ↓reduceDIte, ↓reduceIte]
                have hD := ActivationToken.deliver_empty_enqueueOpt tok.budget apExt
                  (none : Option (AsyncMsg EnvIn)) sched (fuel + 1)
                dsimp only at hD
                rw [hD]
                dsimp only
                have hblk : sessionBlock (splitLeft tAll) ⟨msg.sid, hlt⟩ =
                            sessionBlock tLeft ⟨msg.sid, hltk⟩ := by
                  dsimp only [tAll]
                  rw [splitLeft_appendTapes, sessionBlock_append_last]
                  simp [hltk]
                rw [hblk]
                have hne : (⟨msg.sid, hm⟩ : Fin m) ≠ ⟨k, hk⟩ := fun h => heq (congrArg Fin.val h)
                have hread : updateSlot tblPi ⟨k, hk⟩ piK ⟨msg.sid, hm⟩ = tblPi ⟨msg.sid, hm⟩ := by
                  simp [updateSlot, hne]
                have hswap :
                    updateSlot (updateSlot tblPi ⟨k, hk⟩ piK) ⟨msg.sid, hm⟩
                      (π.step (tblPi ⟨msg.sid, hm⟩) (sessionBlock tLeft ⟨msg.sid, hltk⟩) sched tok.budget msg).1 =
                    updateSlot (updateSlot tblPi ⟨msg.sid, hm⟩
                      (π.step (tblPi ⟨msg.sid, hm⟩) (sessionBlock tLeft ⟨msg.sid, hltk⟩) sched tok.budget msg).1)
                      ⟨k, hk⟩ piK := by
                  funext i
                  simp only [updateSlot]
                  by_cases hi1 : i = ⟨msg.sid, hm⟩
                  · subst hi1; simp [hne]
                  · by_cases hi2 : i = ⟨k, hk⟩
                    · subst hi2; simp [Ne.symm hne]
                    · simp [hi1, hi2]
                rw [hread, hswap]
                have ih := runAsyncLoop_hybrid_succ_eq_pi m k hk π F Z sched coinsZ tLeft tRight tK N fuel
                  (Z.next zState coinsZ sched lastOut).1
                  (updateSlot tblPi ⟨msg.sid, hm⟩
                    (π.step (tblPi ⟨msg.sid, hm⟩) (sessionBlock tLeft ⟨msg.sid, hltk⟩) sched tok.budget msg).1)
                  tblF piK
                  ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).1.decBudget
                  none
                  (π.step (tblPi ⟨msg.sid, hm⟩) (sessionBlock tLeft ⟨msg.sid, hltk⟩) sched tok.budget msg).2
                  none false
                simpa only [ActivationToken.decBudget, hbud] using ih
              · have hnotlt : ¬ (msg.sid < k + 1) := sid_not_lt_succ heq hltk
                have hrel : msg.sid - (k + 1) < m - (k + 1) :=
                  sid_sub_lt hm (sid_ge_succ_of_ne_not_lt heq hltk)
                simp only [heq, hltk, hnotlt, ↓reduceDIte, ↓reduceIte]
                have hD := ActivationToken.deliver_empty_enqueueOpt tok.budget apExt
                  (none : Option (AsyncMsg EnvIn)) sched (fuel + 1)
                dsimp only at hD
                rw [hD]
                dsimp only
                have hblk : splitRight tAll = tRight := splitRight_appendTapes _ _
                rw [hblk]
                have ih := runAsyncLoop_hybrid_succ_eq_pi m k hk π F Z sched coinsZ tLeft tRight tK N fuel
                  (Z.next zState coinsZ sched lastOut).1 tblPi
                  (updateSlot tblF ⟨msg.sid, hm⟩
                    (F.step (tblF ⟨msg.sid, hm⟩) (sessionBlock tRight ⟨msg.sid - (k + 1), hrel⟩) sched tok.budget msg).1)
                  piK
                  ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).1.decBudget
                  none
                  (F.step (tblF ⟨msg.sid, hm⟩) (sessionBlock tRight ⟨msg.sid - (k + 1), hrel⟩) sched tok.budget msg).2
                  none false
                simpa only [ActivationToken.decBudget, hbud] using ih
          · simp only [hm, ↓reduceDIte]
            have hD := ActivationToken.deliver_empty_enqueueOpt tok.budget apExt
              (none : Option (AsyncMsg EnvIn)) sched (fuel + 1)
            dsimp only at hD
            rw [hD]
            dsimp only
            have ih := runAsyncLoop_hybrid_succ_eq_pi m k hk π F Z sched coinsZ tLeft tRight tK N fuel
              (Z.next zState coinsZ sched lastOut).1 tblPi tblF piK
              ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).1.decBudget
              none none none false
            simpa only [ActivationToken.decBudget, hbud] using ih

private theorem runAsyncLoop_hybrid_eq_F (m k : Nat) (hk : k < m) {EnvIn EnvOut : Type}
    (π F : AsyncMachine EnvIn EnvOut) (Z : AsyncEnv EnvIn EnvOut)
    (sched : Sched) (coinsZ : CoinTape)
    (tLeft : TapeVec (k * π.numTapes))
    (tRight : TapeVec ((m - (k + 1)) * F.numTapes))
    (tK : TapeVec F.numTapes) (N : Nat) :
    ∀ (fuel : Nat) (zState : Z.State) (tblPi : Fin m → π.State) (tblF : Fin m → F.State)
      (fK : F.State) (tok : ActivationToken EnvIn) (apExt : Option PartyId)
      (localOut extOut : Option EnvOut) (useExt : Bool),
      runAsyncLoop (hybridMultiSession m k π F) Z sched coinsZ
        (appendTapes tLeft (castTapes (by
            have hm : m - k = (m - (k + 1)) + 1 := by omega
            rw [hm, Nat.succ_mul, Nat.add_comm] : F.numTapes + (m - (k + 1)) * F.numTapes = (m - k) * F.numTapes)
          (appendTapes tK tRight)))
        fuel zState (tblPi, updateSlot tblF ⟨k, hk⟩ fK) tok (if useExt then extOut else localOut) =
      runAsyncLoop F (hybridSessionEnv m k π F tLeft tRight Z N) sched coinsZ tK fuel
        (zState, tblPi, tblF, tok, localOut, useExt, fuel) fK
        { budget := tok.budget, pending := [], activeParty := apExt } extOut
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, zState, tblPi, tblF, fK, tok, apExt, localOut, extOut, useExt => by
      let lastOut := if useExt then extOut else localOut
      let hm_eq : m - k = (m - (k + 1)) + 1 := by omega
      let hRightCast : F.numTapes + (m - (k + 1)) * F.numTapes = (m - k) * F.numTapes := by
        rw [hm_eq, Nat.succ_mul, Nat.add_comm]
      let tAll := appendTapes tLeft (castTapes hRightCast (appendTapes tK tRight))
      change
        runAsyncLoop (hybridMultiSession m k π F) Z sched coinsZ tAll (fuel + 1) zState
          (tblPi, updateSlot tblF ⟨k, hk⟩ fK) tok lastOut =
        runAsyncLoop F (hybridSessionEnv m k π F tLeft tRight Z N) sched coinsZ tK (fuel + 1)
          (zState, tblPi, tblF, tok, localOut, useExt, fuel + 1) fK
          { budget := tok.budget, pending := [], activeParty := apExt } extOut
      rw [runAsyncLoop, runAsyncLoop]
      have hNext :
          (hybridSessionEnv m k π F tLeft tRight Z N).next
            (zState, tblPi, tblF, tok, localOut, useExt, fuel + 1) coinsZ sched extOut =
          let (zState1, optNewMsg) := Z.next zState coinsZ sched lastOut
          let tok1 := tok.enqueueOpt optNewMsg
          let (tok2, optDelivered) := tok1.deliver sched (fuel + 1)
          let tok3 := tok2.decBudget
          match optDelivered with
          | none => ((zState1, tblPi, tblF, tok3, none, false, (fuel + 1) - 1), none)
          | some msg =>
              if h : msg.sid < m then
                if heq : msg.sid = k then
                  ((zState1, tblPi, tblF, tok3, none, true, (fuel + 1) - 1), some msg)
                else if hlt : msg.sid < k then
                  let idx : Fin m := ⟨msg.sid, h⟩
                  let tPi := sessionBlock tLeft ⟨msg.sid, hlt⟩
                  let (s', optOut) := π.step (tblPi idx) tPi sched tok2.budget msg
                  ((zState1, updateSlot tblPi idx s', tblF, tok3, optOut, false, (fuel + 1) - 1), none)
                else
                  let idx : Fin m := ⟨msg.sid, h⟩
                  let hrel : msg.sid - (k + 1) < m - (k + 1) :=
                    sid_sub_lt h (sid_ge_succ_of_ne_not_lt heq hlt)
                  let tF := sessionBlock tRight ⟨msg.sid - (k + 1), hrel⟩
                  let (s', optOut) := F.step (tblF idx) tF sched tok2.budget msg
                  ((zState1, tblPi, updateSlot tblF idx s', tok3, optOut, false, (fuel + 1) - 1), none)
              else
                ((zState1, tblPi, tblF, tok3, none, false, (fuel + 1) - 1), none) := rfl
      rw [hNext]
      dsimp only
      simp only [Nat.add_sub_cancel]
      have hbud :
          ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).1.budget =
          tok.budget := by
        unfold ActivationToken.deliver ActivationToken.enqueueOpt ActivationToken.enqueue
        cases (Z.next zState coinsZ sched lastOut).2 <;> cases tok.pending <;> rfl
      cases hdel : ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).2 with
      | none =>
          dsimp only
          have hD := ActivationToken.deliver_empty_enqueueOpt tok.budget apExt
            (none : Option (AsyncMsg EnvIn)) sched (fuel + 1)
          dsimp only at hD
          rw [hD]
          dsimp only
          have ih := runAsyncLoop_hybrid_eq_F m k hk π F Z sched coinsZ tLeft tRight tK N fuel
            (Z.next zState coinsZ sched lastOut).1 tblPi tblF fK
            ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).1.decBudget
            none none none false
          simpa only [ActivationToken.decBudget, hbud] using ih
      | some msg =>
          dsimp only
          have hStepDef :
              (hybridMultiSession m k π F).step (tblPi, updateSlot tblF ⟨k, hk⟩ fK) tAll sched
                ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).1.budget msg =
              if hm : msg.sid < m then
                let idx : Fin m := ⟨msg.sid, hm⟩
                if hlt : msg.sid < k then
                  let tPi := sessionBlock (splitLeft tAll) ⟨msg.sid, hlt⟩
                  let (s', optOut) := π.step (tblPi idx) tPi sched tok.budget msg
                  ((updateSlot tblPi idx s', updateSlot tblF ⟨k, hk⟩ fK), optOut)
                else
                  let hrel : msg.sid - k < m - k := sid_sub_lt hm (sid_ge_of_not_lt hlt)
                  let tF := sessionBlock (splitRight tAll) ⟨msg.sid - k, hrel⟩
                  let (s', optOut) := F.step (updateSlot tblF ⟨k, hk⟩ fK idx) tF sched tok.budget msg
                  ((tblPi, updateSlot (updateSlot tblF ⟨k, hk⟩ fK) idx s'), optOut)
              else
                ((tblPi, updateSlot tblF ⟨k, hk⟩ fK), none) := by
            unfold hybridMultiSession
            dsimp only
            rw [hbud]
          simp only [hStepDef]
          by_cases hm : msg.sid < m
          · simp only [hm, ↓reduceDIte]
            by_cases heq : msg.sid = k
            · have hnotlt : ¬ (k < k) := Nat.lt_irrefl k
              simp only [heq, hnotlt, ↓reduceDIte, ↓reduceIte]
              have hD := ActivationToken.deliver_empty_enqueueOpt tok.budget apExt (some msg) sched (fuel + 1)
              dsimp only at hD
              rw [hD]
              dsimp only
              have hblk : sessionBlock (splitRight tAll) ⟨k - k, by omega⟩ = tK := by
                funext j
                simp only [tAll, splitRight_appendTapes, sessionBlock, castTapes, appendTapes,
                  Nat.sub_self, Nat.zero_mul, Nat.zero_add, j.isLt, ↓reduceDIte]
              rw [hblk]
              have hread : updateSlot tblF ⟨k, hk⟩ fK ⟨k, hk⟩ = fK := by simp [updateSlot]
              have hupd :
                  updateSlot (updateSlot tblF ⟨k, hk⟩ fK) ⟨k, hk⟩
                    (F.step fK tK sched tok.budget msg).1 =
                  updateSlot tblF ⟨k, hk⟩ (F.step fK tK sched tok.budget msg).1 := by
                funext i; simp only [updateSlot]; split <;> rfl
              rw [hread, hupd]
              have ih := runAsyncLoop_hybrid_eq_F m k hk π F Z sched coinsZ tLeft tRight tK N fuel
                (Z.next zState coinsZ sched lastOut).1 tblPi tblF
                (F.step fK tK sched tok.budget msg).1
                ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).1.decBudget
                (some msg.dst) none (F.step fK tK sched tok.budget msg).2 true
              simpa only [ActivationToken.decBudget, hbud] using ih
            · by_cases hltk : msg.sid < k
              · simp only [heq, hltk, ↓reduceDIte, ↓reduceIte]
                have hD := ActivationToken.deliver_empty_enqueueOpt tok.budget apExt
                  (none : Option (AsyncMsg EnvIn)) sched (fuel + 1)
                dsimp only at hD
                rw [hD]
                dsimp only
                have hblk : splitLeft tAll = tLeft := splitLeft_appendTapes _ _
                rw [hblk]
                have ih := runAsyncLoop_hybrid_eq_F m k hk π F Z sched coinsZ tLeft tRight tK N fuel
                  (Z.next zState coinsZ sched lastOut).1
                  (updateSlot tblPi ⟨msg.sid, hm⟩
                    (π.step (tblPi ⟨msg.sid, hm⟩) (sessionBlock tLeft ⟨msg.sid, hltk⟩) sched tok.budget msg).1)
                  tblF fK
                  ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).1.decBudget
                  none
                  (π.step (tblPi ⟨msg.sid, hm⟩) (sessionBlock tLeft ⟨msg.sid, hltk⟩) sched tok.budget msg).2
                  none false
                simpa only [ActivationToken.decBudget, hbud] using ih
              · simp only [heq, hltk, ↓reduceDIte, ↓reduceIte]
                have hD := ActivationToken.deliver_empty_enqueueOpt tok.budget apExt
                  (none : Option (AsyncMsg EnvIn)) sched (fuel + 1)
                dsimp only at hD
                rw [hD]
                dsimp only
                have hge_s : k + 1 ≤ msg.sid := sid_ge_succ_of_ne_not_lt heq hltk
                have hrelK : msg.sid - k < m - k := sid_sub_lt hm (sid_ge_of_not_lt hltk)
                have hrelS : msg.sid - (k + 1) < m - (k + 1) := sid_sub_lt hm hge_s
                have hblk :
                    sessionBlock (splitRight tAll) ⟨msg.sid - k, hrelK⟩ =
                    sessionBlock tRight ⟨msg.sid - (k + 1), hrelS⟩ := by
                  funext j
                  simp only [tAll, splitRight_appendTapes, sessionBlock, castTapes, appendTapes]
                  have hge1 : 1 ≤ msg.sid - k := sid_sub_ge_one hge_s
                  have hge : F.numTapes ≤ (msg.sid - k) * F.numTapes := by
                    simpa using Nat.mul_le_mul_right F.numTapes hge1
                  have hnot : ¬ ((msg.sid - k) * F.numTapes + j.val < F.numTapes) :=
                    Nat.not_lt_of_ge (Nat.le_trans hge (Nat.le_add_right _ _))
                  simp only [hnot, ↓reduceDIte]
                  have hsub : msg.sid - k = (msg.sid - (k + 1)) + 1 := sid_sub_eq_succ hge_s
                  exact congrArg tRight (Fin.ext (by dsimp only; rw [hsub, Nat.succ_mul]; omega))
                rw [hblk]
                have hne : (⟨msg.sid, hm⟩ : Fin m) ≠ ⟨k, hk⟩ := fun h => heq (congrArg Fin.val h)
                have hread : updateSlot tblF ⟨k, hk⟩ fK ⟨msg.sid, hm⟩ = tblF ⟨msg.sid, hm⟩ := by
                  simp [updateSlot, hne]
                have hswap :
                    updateSlot (updateSlot tblF ⟨k, hk⟩ fK) ⟨msg.sid, hm⟩
                      (F.step (tblF ⟨msg.sid, hm⟩) (sessionBlock tRight ⟨msg.sid - (k + 1), hrelS⟩) sched tok.budget msg).1 =
                    updateSlot (updateSlot tblF ⟨msg.sid, hm⟩
                      (F.step (tblF ⟨msg.sid, hm⟩) (sessionBlock tRight ⟨msg.sid - (k + 1), hrelS⟩) sched tok.budget msg).1)
                      ⟨k, hk⟩ fK := by
                  funext i
                  simp only [updateSlot]
                  by_cases hi1 : i = ⟨msg.sid, hm⟩
                  · subst hi1; simp [hne]
                  · by_cases hi2 : i = ⟨k, hk⟩
                    · subst hi2; simp [Ne.symm hne]
                    · simp [hi1, hi2]
                rw [hread, hswap]
                have ih := runAsyncLoop_hybrid_eq_F m k hk π F Z sched coinsZ tLeft tRight tK N fuel
                  (Z.next zState coinsZ sched lastOut).1 tblPi
                  (updateSlot tblF ⟨msg.sid, hm⟩
                    (F.step (tblF ⟨msg.sid, hm⟩) (sessionBlock tRight ⟨msg.sid - (k + 1), hrelS⟩) sched tok.budget msg).1)
                  fK
                  ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).1.decBudget
                  none
                  (F.step (tblF ⟨msg.sid, hm⟩) (sessionBlock tRight ⟨msg.sid - (k + 1), hrelS⟩) sched tok.budget msg).2
                  none false
                simpa only [ActivationToken.decBudget, hbud] using ih
          · simp only [hm, ↓reduceDIte]
            have hD := ActivationToken.deliver_empty_enqueueOpt tok.budget apExt
              (none : Option (AsyncMsg EnvIn)) sched (fuel + 1)
            dsimp only at hD
            rw [hD]
            dsimp only
            have ih := runAsyncLoop_hybrid_eq_F m k hk π F Z sched coinsZ tLeft tRight tK N fuel
              (Z.next zState coinsZ sched lastOut).1 tblPi tblF fK
              ((tok.enqueueOpt (Z.next zState coinsZ sched lastOut).2).deliver sched (fuel + 1)).1.decBudget
              none none none false
            simpa only [ActivationToken.decBudget, hbud] using ih

private theorem rat_ofNat_succ_mul_ge (n : Nat) (x : NonNegRat) :
    ((NonNegRat.ofNat n).mul x).add x ≤ (NonNegRat.ofNat (n + 1)).mul x := by
  change ((n * x.num) * x.den + x.num * (1 * x.den)) * (1 * x.den) ≤
         ((n + 1) * x.num) * ((1 * x.den) * x.den)
  have h : ((n * x.num) * x.den + x.num * (1 * x.den)) * (1 * x.den) =
           ((n + 1) * x.num) * ((1 * x.den) * x.den) := by
    simp only [Nat.one_mul, Nat.add_mul]
    have t1 : n * x.num * x.den * x.den = n * x.num * (x.den * x.den) := by ac_rfl
    have t2 : x.num * x.den * x.den = x.num * (x.den * x.den) := by ac_rfl
    omega
  exact Nat.le_of_eq h

/-- Re-order tape vector `(k * n₁ + (m - (k + 1)) * n₂) + nK` into `((k + 1) * n₁) + (m - (k + 1)) * n₂`
    for `nK = n₁` (used in hybrid `j + 1`). -/
private theorem acceptProb_hybrid_succ_repack (m j : Nat) (hj : j < m) {EnvIn EnvOut : Type}
    (π Ideal : AsyncMachine EnvIn EnvOut) (Z : AsyncEnv EnvIn EnvOut)
    (sched : Sched) (N zBits mBits : Nat) :
    ratEq
      (acceptProb (runAsync (hybridMultiSession m (j + 1) π Ideal) Z sched N) zBits mBits)
      (acceptProb (fun cZ (t : TapeVec ((j * π.numTapes + (m - (j + 1)) * Ideal.numTapes) + π.numTapes)) =>
        let tOther := splitLeft t
        let tLeft := splitLeft tOther
        let tRight := splitRight tOther
        let tK := splitRight t
        runAsync π (hybridSessionEnv m j π Ideal tLeft tRight Z N) sched N cZ tK) zBits mBits) := by
  unfold ratEq acceptProb
  dsimp only
  have hlen : (j + 1) * π.numTapes + (m - (j + 1)) * Ideal.numTapes =
              (j * π.numTapes + (m - (j + 1)) * Ideal.numTapes) + π.numTapes := by
    rw [Nat.succ_mul]; omega
  have hnum :
      sumRange (2 ^ zBits) (fun cZ =>
        sumOverTapes mBits ((j + 1) * π.numTapes + (m - (j + 1)) * Ideal.numTapes)
          (fun t => if runAsync (hybridMultiSession m (j + 1) π Ideal) Z sched N (prefixToTape cZ) t then 1 else 0)) =
      sumRange (2 ^ zBits) (fun cZ =>
        sumOverTapes mBits ((j * π.numTapes + (m - (j + 1)) * Ideal.numTapes) + π.numTapes)
          (fun t => if runAsync π (hybridSessionEnv m j π Ideal (splitLeft (splitLeft t)) (splitRight (splitLeft t)) Z N)
              sched N (prefixToTape cZ) (splitRight t) then 1 else 0)) := by
    apply sumRange_congr
    intro cZ
    rw [sumOverTapes_add, sumOverTapes_add, sumOverTapes_add]
    have hL :
        sumOverTapes mBits ((j + 1) * π.numTapes) (fun tL =>
          sumOverTapes mBits ((m - (j + 1)) * Ideal.numTapes) (fun tR =>
            if runAsync (hybridMultiSession m (j + 1) π Ideal) Z sched N (prefixToTape cZ) (appendTapes tL tR) then 1 else 0)) =
        sumOverTapes mBits (j * π.numTapes) (fun tLeft =>
          sumOverTapes mBits π.numTapes (fun tK =>
            sumOverTapes mBits ((m - (j + 1)) * Ideal.numTapes) (fun tRight =>
              if runAsync (hybridMultiSession m (j + 1) π Ideal) Z sched N (prefixToTape cZ)
                (appendTapes (castTapes (Nat.succ_mul j π.numTapes).symm (appendTapes tLeft tK)) tRight) then 1 else 0))) := by
      rw [← sumOverTapes_cast mBits (Nat.succ_mul j π.numTapes).symm]
      rw [sumOverTapes_add]
    rw [hL]
    apply sumOverTapes_congr
    intro tLeft
    rw [sumOverTapes_swap]
    apply sumOverTapes_congr
    intro tRight
    apply sumOverTapes_congr
    intro tK
    rw [splitLeft_appendTapes, splitRight_appendTapes, splitLeft_appendTapes, splitRight_appendTapes]
    have hinit : updateSlot (fun _ : Fin m => π.init) ⟨j, hj⟩ π.init = (fun _ : Fin m => π.init) := by
      funext i; simp only [updateSlot]; split <;> rfl
    have hrun := runAsyncLoop_hybrid_succ_eq_pi m j hj π Ideal Z sched (prefixToTape cZ)
      tLeft tRight tK N N Z.init (fun _ => π.init) (fun _ => Ideal.init) π.init
      (ActivationToken.init N) none none none false
    have hrun' :
        runAsync (hybridMultiSession m (j + 1) π Ideal) Z sched N (prefixToTape cZ)
          (appendTapes (castTapes (Nat.succ_mul j π.numTapes).symm (appendTapes tLeft tK)) tRight) =
        runAsync π (hybridSessionEnv m j π Ideal tLeft tRight Z N) sched N (prefixToTape cZ) tK := by
      simpa only [runAsync, hybridMultiSession, hybridSessionEnv, ActivationToken.init, hinit] using hrun
    simp only [hrun']
  change
    (sumRange (2 ^ zBits) (fun cZ =>
      sumOverTapes mBits ((j + 1) * π.numTapes + (m - (j + 1)) * Ideal.numTapes)
        (fun t => if runAsync (hybridMultiSession m (j + 1) π Ideal) Z sched N (prefixToTape cZ) t then 1 else 0))) *
      (2 ^ zBits * (2 ^ mBits) ^ ((j * π.numTapes + (m - (j + 1)) * Ideal.numTapes) + π.numTapes)) =
    (sumRange (2 ^ zBits) (fun cZ =>
      sumOverTapes mBits ((j * π.numTapes + (m - (j + 1)) * Ideal.numTapes) + π.numTapes)
        (fun t => if runAsync π (hybridSessionEnv m j π Ideal (splitLeft (splitLeft t)) (splitRight (splitLeft t)) Z N)
            sched N (prefixToTape cZ) (splitRight t) then 1 else 0))) *
      (2 ^ zBits * (2 ^ mBits) ^ ((j + 1) * π.numTapes + (m - (j + 1)) * Ideal.numTapes))
  rw [hnum, hlen]

/-- Re-order tape vector `(j * n₁ + (m - (j + 1)) * n₂) + n₂` into `j * n₁ + (m - j) * n₂`
    (used in hybrid `j`). -/
private theorem acceptProb_hybrid_curr_repack (m j : Nat) (hj : j < m) {EnvIn EnvOut : Type}
    (π Ideal : AsyncMachine EnvIn EnvOut) (Z : AsyncEnv EnvIn EnvOut)
    (sched : Sched) (N zBits mBits : Nat) :
    ratEq
      (acceptProb (runAsync (hybridMultiSession m j π Ideal) Z sched N) zBits mBits)
      (acceptProb (fun cZ (t : TapeVec ((j * π.numTapes + (m - (j + 1)) * Ideal.numTapes) + Ideal.numTapes)) =>
        let tOther := splitLeft t
        let tLeft := splitLeft tOther
        let tRight := splitRight tOther
        let tK := splitRight t
        runAsync Ideal (hybridSessionEnv m j π Ideal tLeft tRight Z N) sched N cZ tK) zBits mBits) := by
  unfold ratEq acceptProb
  dsimp only
  have hm_eq : m - j = (m - (j + 1)) + 1 := by omega
  have hRightCast : Ideal.numTapes + (m - (j + 1)) * Ideal.numTapes = (m - j) * Ideal.numTapes := by
    rw [hm_eq, Nat.succ_mul, Nat.add_comm]
  have hlen : j * π.numTapes + (m - j) * Ideal.numTapes =
              (j * π.numTapes + (m - (j + 1)) * Ideal.numTapes) + Ideal.numTapes := by
    rw [← hRightCast]; omega
  have hnum :
      sumRange (2 ^ zBits) (fun cZ =>
        sumOverTapes mBits (j * π.numTapes + (m - j) * Ideal.numTapes)
          (fun t => if runAsync (hybridMultiSession m j π Ideal) Z sched N (prefixToTape cZ) t then 1 else 0)) =
      sumRange (2 ^ zBits) (fun cZ =>
        sumOverTapes mBits ((j * π.numTapes + (m - (j + 1)) * Ideal.numTapes) + Ideal.numTapes)
          (fun t => if runAsync Ideal (hybridSessionEnv m j π Ideal (splitLeft (splitLeft t)) (splitRight (splitLeft t)) Z N)
              sched N (prefixToTape cZ) (splitRight t) then 1 else 0)) := by
    apply sumRange_congr
    intro cZ
    rw [sumOverTapes_add, sumOverTapes_add, sumOverTapes_add]
    apply sumOverTapes_congr
    intro tLeft
    rw [← sumOverTapes_cast mBits hRightCast]
    rw [sumOverTapes_add, sumOverTapes_swap]
    apply sumOverTapes_congr
    intro tRight
    apply sumOverTapes_congr
    intro tK
    rw [splitLeft_appendTapes, splitRight_appendTapes, splitLeft_appendTapes, splitRight_appendTapes]
    have hinit : updateSlot (fun _ : Fin m => Ideal.init) ⟨j, hj⟩ Ideal.init = (fun _ : Fin m => Ideal.init) := by
      funext i; simp only [updateSlot]; split <;> rfl
    have hrun := runAsyncLoop_hybrid_eq_F m j hj π Ideal Z sched (prefixToTape cZ)
      tLeft tRight tK N N Z.init (fun _ => π.init) (fun _ => Ideal.init) Ideal.init
      (ActivationToken.init N) none none none false
    have hrun' :
        runAsync (hybridMultiSession m j π Ideal) Z sched N (prefixToTape cZ)
          (appendTapes tLeft (castTapes hRightCast (appendTapes tK tRight))) =
        runAsync Ideal (hybridSessionEnv m j π Ideal tLeft tRight Z N) sched N (prefixToTape cZ) tK := by
      simpa only [runAsync, hybridMultiSession, hybridSessionEnv, ActivationToken.init, hinit] using hrun
    simp only [hrun']
  change
    (sumRange (2 ^ zBits) (fun cZ =>
      sumOverTapes mBits (j * π.numTapes + (m - j) * Ideal.numTapes)
        (fun t => if runAsync (hybridMultiSession m j π Ideal) Z sched N (prefixToTape cZ) t then 1 else 0))) *
      (2 ^ zBits * (2 ^ mBits) ^ ((j * π.numTapes + (m - (j + 1)) * Ideal.numTapes) + Ideal.numTapes)) =
    (sumRange (2 ^ zBits) (fun cZ =>
      sumOverTapes mBits ((j * π.numTapes + (m - (j + 1)) * Ideal.numTapes) + Ideal.numTapes)
        (fun t => if runAsync Ideal (hybridSessionEnv m j π Ideal (splitLeft (splitLeft t)) (splitRight (splitLeft t)) Z N)
            sched N (prefixToTape cZ) (splitRight t) then 1 else 0))) *
      (2 ^ zBits * (2 ^ mBits) ^ (j * π.numTapes + (m - j) * Ideal.numTapes))
  rw [hnum, hlen]

/-- **Theorem 5 (`async_uc_multi_session_hybrid`):**
    `m`-Session Concurrent Hybrid Composition Theorem:
    If single-session protocol `π` two-port UC-realizes `F` via adversarial-port `Sim` with
    loss `ε`, then `m` concurrent sessions `multiSession m π` (with independent per-session
    coin tapes) are indistinguishable from `m` concurrent ideal sessions
    `multiSessionIdeal m Sim F` with exact loss `m · ε`! -/
theorem async_uc_multi_session_hybrid {IOIn IOOut AdvIn AdvOut FAdvIn FAdvOut : Type}
    (m : Nat)
    {π : AsyncMachine (IOIn ⊕ AdvIn) (IOOut ⊕ AdvOut)}
    {F : AsyncMachine (IOIn ⊕ FAdvIn) (IOOut ⊕ FAdvOut)}
    {Sim : AsyncAdapter AdvIn AdvOut FAdvIn FAdvOut}
    {ε : NonNegRat}
    (h : AsyncUC_Realizes π F Sim ε) :
    ∀ (Z : AsyncEnv (IOIn ⊕ AdvIn) (IOOut ⊕ AdvOut)) (sched : Sched) (N zBits mBits : Nat),
      distAdv
        (runAsync (multiSession m π) Z sched N)
        (runAsync (multiSessionIdeal m Sim F) Z sched N)
        zBits mBits ≤ (NonNegRat.ofNat m).mul ε := by
  intro Z sched N zBits mBits
  let Ideal := AsyncComp (liftAdvAdapter Sim) F
  have hInd : ∀ k : Nat, k ≤ m →
      distAdv
        (runAsync (hybridMultiSession m k π Ideal) Z sched N)
        (runAsync (hybridMultiSession m 0 π Ideal) Z sched N)
        zBits mBits ≤ (NonNegRat.ofNat k).mul ε := by
    intro k
    induction k with
    | zero =>
        intro _
        exact NonNegRat.le_trans (distAdv_self _ _ _) (NonNegRat.zero_le _)
    | succ j ih =>
        intro hjm
        have hjlt : j < m := Nat.lt_of_succ_le hjm
        have hjle : j ≤ m := Nat.le_of_lt hjlt
        have hTri := distAdv_triangle
          (runAsync (hybridMultiSession m (j + 1) π Ideal) Z sched N)
          (runAsync (hybridMultiSession m j π Ideal) Z sched N)
          (runAsync (hybridMultiSession m 0 π Ideal) Z sched N)
          zBits mBits
        have hStep :
            distAdv
              (runAsync (hybridMultiSession m (j + 1) π Ideal) Z sched N)
              (runAsync (hybridMultiSession m j π Ideal) Z sched N)
              zBits mBits ≤ ε := by
          apply ratAbsDiff_le_of_ratEq
            (acceptProb_hybrid_succ_repack m j hjlt π Ideal Z sched N zBits mBits)
            (acceptProb_hybrid_curr_repack m j hjlt π Ideal Z sched N zBits mBits)
          apply distAdv_avg_le
          intro tOther
          let tLeft := splitLeft tOther
          let tRight := splitRight tOther
          have hL : ratEq
              (acceptProb (fun cZ tK =>
                runAsync π (hybridSessionEnv m j π Ideal (splitLeft (splitLeft (appendTapes tOther tK)))
                  (splitRight (splitLeft (appendTapes tOther tK))) Z N) sched N cZ (splitRight (appendTapes tOther tK))) zBits mBits)
              (acceptProb (runAsync π (hybridSessionEnv m j π Ideal tLeft tRight Z N) sched N) zBits mBits) :=
            acceptProb_congr zBits mBits (fun cZ tK => by
              rw [splitLeft_appendTapes, splitRight_appendTapes])
          have hR : ratEq
              (acceptProb (fun cZ tK =>
                runAsync Ideal (hybridSessionEnv m j π Ideal (splitLeft (splitLeft (appendTapes tOther tK)))
                  (splitRight (splitLeft (appendTapes tOther tK))) Z N) sched N cZ (splitRight (appendTapes tOther tK))) zBits mBits)
              (acceptProb (runAsync Ideal (hybridSessionEnv m j π Ideal tLeft tRight Z N) sched N) zBits mBits) :=
            acceptProb_congr zBits mBits (fun cZ tK => by
              rw [splitLeft_appendTapes, splitRight_appendTapes])
          exact ratAbsDiff_le_of_ratEq hL hR (h (hybridSessionEnv m j π Ideal tLeft tRight Z N) sched N zBits mBits)
        have hSum :
            distAdv
              (runAsync (hybridMultiSession m (j + 1) π Ideal) Z sched N)
              (runAsync (hybridMultiSession m 0 π Ideal) Z sched N)
              zBits mBits ≤ ε.add ((NonNegRat.ofNat j).mul ε) :=
          NonNegRat.le_trans hTri (NonNegRat.add_le_add hStep (ih hjle))
        have hComm : ε.add ((NonNegRat.ofNat j).mul ε) ≤ ((NonNegRat.ofNat j).mul ε).add ε := by
          change (ε.num * (1 * ε.den) + (j * ε.num) * ε.den) * ((1 * ε.den) * ε.den) ≤
                 ((j * ε.num) * ε.den + ε.num * (1 * ε.den)) * (ε.den * (1 * ε.den))
          have h1 : ε.num * (1 * ε.den) + (j * ε.num) * ε.den =
                    (j * ε.num) * ε.den + ε.num * (1 * ε.den) := Nat.add_comm _ _
          have h2 : (1 * ε.den) * ε.den = ε.den * (1 * ε.den) := Nat.mul_comm _ _
          rw [h1, h2]
          exact Nat.le_refl _
        exact NonNegRat.le_trans hSum
          (NonNegRat.le_trans hComm (rat_ofNat_succ_mul_ge j ε))
  have hFull := hInd m (Nat.le_refl m)
  have hEndL : ratEq
      (acceptProb (runAsync (multiSession m π) Z sched N) zBits mBits)
      (acceptProb (runAsync (hybridMultiSession m m π Ideal) Z sched N) zBits mBits) :=
    acceptProb_cast (by simp : m * π.numTapes = m * π.numTapes + (m - m) * Ideal.numTapes) _ _ zBits mBits
      (fun cZ tPi => (runAsyncLoop_hybrid_full m π Ideal Z sched cZ tPi N Z.init
        (fun _ => π.init) (fun _ => Ideal.init) (ActivationToken.init N) none).symm)
  have hEndR : ratEq
      (acceptProb (runAsync (multiSessionIdeal m Sim F) Z sched N) zBits mBits)
      (acceptProb (runAsync (hybridMultiSession m 0 π Ideal) Z sched N) zBits mBits) :=
    acceptProb_cast (by simp : m * Ideal.numTapes = 0 * π.numTapes + (m - 0) * Ideal.numTapes) _ _ zBits mBits
      (fun cZ tF => (runAsyncLoop_hybrid_zero m π Ideal Z sched cZ tF N Z.init
        (fun _ => π.init) (fun _ => Ideal.init) (ActivationToken.init N) none).symm)
  exact ratAbsDiff_le_of_ratEq hEndL hEndR hFull

/-!
## 8. Non-Vacuity & Coin-Separation Witnesses (Fixes `R2-LEAN-07`)
-/

/-- Broken protocol that stores an honest party's secret `Bool` input (`.inl b`) and leaks it
    verbatim on the adversarial port (`.inr ()` → `.inr storedSecret`). -/
def brokenSecretLeakProto : AsyncMachine (Bool ⊕ Unit) (Unit ⊕ Bool) where
  State    := Bool
  init     := false
  numTapes := 0
  step     := fun secret _ _ _ msg =>
    match msg.payload with
    | .inl b  => (b, some (.inl ()))
    | .inr () => (secret, some (.inr secret))

/-- Ideal functionality that completely hides honest inputs from the adversarial port:
    on `.inl _`, acknowledges on the honest port without updating state; on `.inr ()`,
    always returns `.inr ()` independent of any honest input. -/
def idealNullFunc : AsyncMachine (Bool ⊕ Unit) (Unit ⊕ Unit) where
  State    := Unit
  init     := ()
  numTapes := 0
  step     := fun s _ _ _ msg =>
    match msg.payload with
    | .inl _  => (s, some (.inl ()))
    | .inr () => (s, some (.inr ()))

/-- Distinguishing environment `Z_b` that sends honest secret `b`, then queries the adversarial
    port and accepts (`true`) iff the adversarial port returns `b`. -/
def leakTestEnv (target : Bool) : AsyncEnv (Bool ⊕ Unit) (Unit ⊕ Bool) where
  State  := Nat × Bool
  init   := (0, false)
  next   := fun (phase, acc) _ _ lastOut =>
    match phase with
    | 0 => ((1, acc), some ⟨0, 0, 1, .inl target⟩)
    | 1 => ((2, acc), some ⟨0, 0, 1, .inr ()⟩)
    | _ =>
        let ok := match lastOut with
          | some (.inr leaked) => leaked == target
          | _                  => false
        ((3, ok), none)
  decide := fun (_, acc) => acc

/-- Canonical deterministic FIFO schedule. -/
def fifoSched : Sched where
  pickIdx    := fun _ _ => 0
  schedCoins := fun _ => false

/-- **Non-Vacuity Witness (`broken_secret_leak_not_uc_realizes`, fixes `R2-LEAN-07`):**
    Under the two-port `AsyncUC_Realizes` definition, NO adversarial-port simulator `Sim`
    can make `brokenSecretLeakProto` UC-realize `idealNullFunc` with `0` distinguishing loss
    (since `Sim` cannot observe honest I/O inputs `.inl true` vs `.inl false`). -/
theorem broken_secret_leak_not_uc_realizes (Sim : AsyncAdapter Unit Bool Unit Unit) :
    ¬ AsyncUC_Realizes brokenSecretLeakProto idealNullFunc Sim NonNegRat.zero := by
  intro hReal
  -- Run `Z_true` and `Z_false` for `N = 3` steps with `zBits = 0`, `mBits = 0`
  have hT := hReal (leakTestEnv true) fifoSched 3 0 0
  have hF := hReal (leakTestEnv false) fifoSched 3 0 0
  -- In the real protocol, both `Z_true` and `Z_false` accept deterministically (`prob = 1`).
  have hRealT : runAsync brokenSecretLeakProto (leakTestEnv true) fifoSched 3 (prefixToTape 0) emptyTapes = true := rfl
  have hRealF : runAsync brokenSecretLeakProto (leakTestEnv false) fifoSched 3 (prefixToTape 0) emptyTapes = true := rfl
  -- In the ideal world, `idealNullFunc` ignores `.inl target`, so `Sim` produces the EXACT
  -- same adversarial output `optAdv` regardless of `target = true` vs `target = false`!
  let Ideal := AsyncComp (liftAdvAdapter Sim) idealNullFunc
  have hIdealEval : ∀ (target : Bool) (t : TapeVec Ideal.numTapes),
      runAsync Ideal (leakTestEnv target) fifoSched 3 (prefixToTape 0) t =
        match (Sim.onIn Sim.init (splitLeft t) fifoSched ⟨0, 0, 1, ()⟩).2 with
        | none => false
        | some _ =>
            match (Sim.onOut (Sim.onIn Sim.init (splitLeft t) fifoSched ⟨0, 0, 1, ()⟩).1 (splitLeft t) fifoSched ()).2 with
            | none => false
            | some outBit => outBit == target := by
    intro target t
    -- Step 1 (honest `.inl target`): bypassed transparently by `liftAdvAdapter` and ignored by `idealNullFunc`
    have hstep1 :
        runAsync Ideal (leakTestEnv target) fifoSched 3 (prefixToTape 0) t =
        runAsyncLoop Ideal (leakTestEnv target) fifoSched (prefixToTape 0) t 2
          (1, false) (Sim.init, ()) { budget := 2, pending := [], activeParty := some 1 } (some (.inl ())) := rfl
    rw [hstep1]
    -- Step 2 (adversarial `.inr ()`): processed by `Sim.onIn`, `idealNullFunc`, `Sim.onOut`
    unfold runAsyncLoop
    dsimp only [leakTestEnv, ActivationToken.enqueueOpt, ActivationToken.enqueue, List.nil_append,
      ActivationToken.deliver, List.length_singleton, ActivationToken.decBudget,
      Ideal, AsyncComp, liftAdvAdapter, idealNullFunc]
    have hmod : fifoSched.pickIdx 2 1 % 1 = 0 := Nat.mod_one _
    rw [hmod]
    dsimp only [ActivationToken.popAt, Option.map_some']
    cases hOnIn : (Sim.onIn Sim.init (splitLeft t) fifoSched ⟨0, 0, 1, ()⟩).2 with
    | none =>
        simp only [Option.map_none']
        rfl
    | some advMsg =>
        simp only [Option.map_some']
        cases hOnOut : (Sim.onOut (Sim.onIn Sim.init (splitLeft t) fifoSched ⟨0, 0, 1, ()⟩).1 (splitLeft t) fifoSched ()).2 with
        | none =>
            simp only [Option.map_none']
            rfl
        | some outBit =>
            simp only [Option.map_some']
            rfl
  have hIdealExcl : ∀ (t : TapeVec Ideal.numTapes),
      ¬ (runAsync Ideal (leakTestEnv true) fifoSched 3 (prefixToTape 0) t = true ∧
         runAsync Ideal (leakTestEnv false) fifoSched 3 (prefixToTape 0) t = true) := by
    intro t ⟨h1, h2⟩
    rw [hIdealEval true t] at h1
    rw [hIdealEval false t] at h2
    cases hOnIn : (Sim.onIn Sim.init (splitLeft t) fifoSched ⟨0, 0, 1, ()⟩).2 with
    | none => rw [hOnIn] at h1; cases h1
    | some advMsg =>
        rw [hOnIn] at h1 h2
        cases hOnOut : (Sim.onOut (Sim.onIn Sim.init (splitLeft t) fifoSched ⟨0, 0, 1, ()⟩).1 (splitLeft t) fifoSched ()).2 with
        | none => rw [hOnOut] at h1; cases h1
        | some outBit =>
            rw [hOnOut] at h1 h2
            cases outBit
            · cases h1
            · cases h2
  -- Because `zBits = 0` and `mBits = 0`, `(2^0)^k = 1`, so `sumOverTapes 0 k f = f (fun _ => prefixToTape 0)`!
  have hSumZero : ∀ (k : Nat) (f : TapeVec k → Nat),
      sumOverTapes 0 k f = f (fun _ => prefixToTape 0) := by
    intro k
    induction k with
    | zero =>
        intro f
        have heq : emptyTapes = (fun _ : Fin 0 => prefixToTape 0) := by funext i; exact Fin.elim0 i
        rw [sumOverTapes, heq]
    | succ n ih =>
        intro f
        simp only [sumOverTapes, Nat.pow_zero, sumRange, Nat.zero_add]
        rw [ih]
        congr 1
        funext i
        unfold consTape
        split <;> rfl
  -- Extract `acceptProb` = 1 on both ideal runs from `hT` and `hF` (since `eps = 0`)
  have hIdealT : runAsync Ideal (leakTestEnv true) fifoSched 3 (prefixToTape 0) (fun _ => prefixToTape 0) = true := by
    unfold distAdv ratAbsDiff acceptProb NonNegRat.zero at hT
    change natAbsDiff _ _ * 1 ≤ 0 * _ at hT
    simp only [Nat.pow_zero, Nat.one_pow, Nat.one_mul, Nat.mul_one, Nat.zero_mul,
      sumRange, Nat.zero_add, hSumZero, hRealT, ↓reduceIte] at hT
    have hz : natAbsDiff 1 (if runAsync Ideal (leakTestEnv true) fifoSched 3 (prefixToTape 0) (fun _ => prefixToTape 0) = true then 1 else 0) = 0 :=
      Nat.eq_zero_of_le_zero hT
    cases hb : runAsync Ideal (leakTestEnv true) fifoSched 3 (prefixToTape 0) (fun _ => prefixToTape 0)
    · rw [hb] at hz; simp [natAbsDiff] at hz
    · rfl
  have hIdealF : runAsync Ideal (leakTestEnv false) fifoSched 3 (prefixToTape 0) (fun _ => prefixToTape 0) = true := by
    unfold distAdv ratAbsDiff acceptProb NonNegRat.zero at hF
    change natAbsDiff _ _ * 1 ≤ 0 * _ at hF
    simp only [Nat.pow_zero, Nat.one_pow, Nat.one_mul, Nat.mul_one, Nat.zero_mul,
      sumRange, Nat.zero_add, hSumZero, hRealF, ↓reduceIte] at hF
    have hz : natAbsDiff 1 (if runAsync Ideal (leakTestEnv false) fifoSched 3 (prefixToTape 0) (fun _ => prefixToTape 0) = true then 1 else 0) = 0 :=
      Nat.eq_zero_of_le_zero hF
    cases hb : runAsync Ideal (leakTestEnv false) fifoSched 3 (prefixToTape 0) (fun _ => prefixToTape 0)
    · rw [hb] at hz; simp [natAbsDiff] at hz
    · rfl
  exact hIdealExcl (fun _ => prefixToTape 0) ⟨hIdealT, hIdealF⟩

end ProofOven.Kernel.AsyncUC
