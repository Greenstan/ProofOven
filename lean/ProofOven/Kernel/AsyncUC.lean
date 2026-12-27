/-
  ProofOven.Kernel.AsyncUC
  Pure-Init Tier-A re-entrant Asynchronous Universal Composability (UC) semantics:
    1. Explicit session IDs (`SessionId`), party IDs (`PartyId`), re-entrant activation
       tokens (`ActivationToken`), coin tapes (`CoinTape`), and adversarial scheduling
       orders (`Sched`).
    2. Step-indexed interactive reactive machines (`AsyncMachine`), environments (`AsyncEnv`),
       composable reactive adapters (`AsyncAdapter` / `AsyncComp`), and exact rational
       bounded-coin distinguishing advantage (`distAdv : NonNegRat`).
    3. Re-entrant asynchronous UC realization (`AsyncUC_Realizes`) with mechanized proofs of:
         - `async_uc_refl`: reflexivity with 0 loss
         - `async_uc_trans`: transitivity with exact additive `NonNegRat.add` loss
         - `async_uc_dummy_adversary`: Canetti dummy-adversary equivalence theorem
         - `async_uc_composition_theorem`: Universal Composition (`ε₁ + ε₂`)
         - `async_uc_multi_session_hybrid`: `m`-session concurrent composition (`m * ε`)

  Tier-A kernel module: zero Mathlib imports, ZERO `sorry`, ZERO custom axioms.
-/

import ProofOven.Kernel.HopProof

namespace ProofOven.Kernel.AsyncUC

open ProofOven.Kernel

/-!
## 1. Asynchronous UC Primitives (`SessionId`, `PartyId`, `ActivationToken`, `CoinTape`, `Sched`)
-/

/-- Session identifier for concurrent multi-session multiplexing. -/
abbrev SessionId := Nat

/-- Party / interactive Turing machine instance identifier. -/
abbrev PartyId := Nat

/-- Explicit infinite boolean coin tape. -/
abbrev CoinTape := Nat → Bool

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
-/

/-- Step-indexed interactive Turing machine / reactive resumption state machine with
    explicit coin tape, adversarial scheduler, activation budget, and directed message input. -/
structure AsyncMachine (EnvIn EnvOut : Type) where
  State : Type
  init  : State
  step  : State → CoinTape → Sched → Nat → AsyncMsg EnvIn → (State × Option EnvOut)

/-- Interactive distinguishing environment `Z` interacting with an `AsyncMachine EnvIn EnvOut`
    under explicit coins and adversarial scheduling, returning a final boolean decision bit. -/
structure AsyncEnv (EnvIn EnvOut : Type) where
  State  : Type
  init   : State
  next   : State → CoinTape → Sched → Option EnvOut → (State × Option (AsyncMsg EnvIn))
  decide : State → Bool

/-- Step-indexed execution loop of an `AsyncMachine` interacting with environment `Z`
    under schedule `sched`, coin tape `coins`, and activation token `tok`. -/
def runAsyncLoop {EnvIn EnvOut : Type}
    (M : AsyncMachine EnvIn EnvOut) (Z : AsyncEnv EnvIn EnvOut)
    (sched : Sched) (coins : CoinTape) :
    Nat → Z.State → M.State → ActivationToken EnvIn → Option EnvOut → Bool
  | 0, zState, _, _, _ => Z.decide zState
  | fuel + 1, zState, mState, tok, lastOut =>
      let (zState1, optNewMsg) := Z.next zState coins sched lastOut
      let tok1 := tok.enqueueOpt optNewMsg
      let (tok2, optDelivered) := tok1.deliver sched (fuel + 1)
      let tok3 := tok2.decBudget
      match optDelivered with
      | none =>
          runAsyncLoop M Z sched coins fuel zState1 mState tok3 none
      | some msg =>
          let (mState1, optOut) := M.step mState coins sched tok2.budget msg
          runAsyncLoop M Z sched coins fuel zState1 mState1 tok3 optOut

/-- Run `M` with environment `Z` for `N` activation steps under schedule `sched` and `coins`. -/
def runAsync {EnvIn EnvOut : Type}
    (M : AsyncMachine EnvIn EnvOut) (Z : AsyncEnv EnvIn EnvOut)
    (sched : Sched) (N : Nat) (coins : CoinTape) : Bool :=
  runAsyncLoop M Z sched coins N Z.init M.init (ActivationToken.init N) none

/-- Composable reactive adapter / protocol wrapper / simulator / adversary transforming
    messages between an outer interface `(In₁, Out₁)` and an inner interface `(In₂, Out₂)`. -/
structure AsyncAdapter (In₁ Out₁ In₂ Out₂ : Type) where
  State : Type
  init  : State
  onIn  : State → CoinTape → Sched → AsyncMsg In₁ → (State × Option (AsyncMsg In₂))
  onOut : State → CoinTape → Sched → Out₂ → (State × Option Out₁)

/-- Identity forwarding adapter (used as both the reflexivity simulator and Canetti's
    dummy adversary). -/
def idAdapter (In Out : Type) : AsyncAdapter In Out In Out where
  State := Unit
  init  := ()
  onIn  := fun s _ _ msg => (s, some msg)
  onOut := fun s _ _ out => (s, some out)

/-- Sequential composition of two reactive adapters `W₁ ∘ W₂`. -/
def compAdapter {In₁ Out₁ In₂ Out₂ In₃ Out₃ : Type}
    (W₁ : AsyncAdapter In₁ Out₁ In₂ Out₂)
    (W₂ : AsyncAdapter In₂ Out₂ In₃ Out₃) :
    AsyncAdapter In₁ Out₁ In₃ Out₃ where
  State := W₁.State × W₂.State
  init  := (W₁.init, W₂.init)
  onIn  := fun (s₁, s₂) coins sched msg₁ =>
    let (s₁', optMsg₂) := W₁.onIn s₁ coins sched msg₁
    match optMsg₂ with
    | none      => ((s₁', s₂), none)
    | some msg₂ =>
        let (s₂', optMsg₃) := W₂.onIn s₂ coins sched msg₂
        ((s₁', s₂'), optMsg₃)
  onOut := fun (s₁, s₂) coins sched out₃ =>
    let (s₂', optOut₂) := W₂.onOut s₂ coins sched out₃
    match optOut₂ with
    | none      => ((s₁, s₂'), none)
    | some out₂ =>
        let (s₁', optOut₁) := W₁.onOut s₁ coins sched out₂
        ((s₁', s₂'), optOut₁)

/-- Reactive machine composition `AsyncComp W M`: attaches adapter/protocol/simulator `W`
    on top of inner machine `M`. -/
def AsyncComp {In₁ Out₁ In₂ Out₂ : Type}
    (W : AsyncAdapter In₁ Out₁ In₂ Out₂) (M : AsyncMachine In₂ Out₂) :
    AsyncMachine In₁ Out₁ where
  State := W.State × M.State
  init  := (W.init, M.init)
  step  := fun (wState, mState) coins sched bud msg₁ =>
    let (wState1, optMsg₂) := W.onIn wState coins sched msg₁
    match optMsg₂ with
    | none      => ((wState1, mState), none)
    | some msg₂ =>
        let (mState1, optOut₂) := M.step mState coins sched bud msg₂
        match optOut₂ with
        | none      => ((wState1, mState1), none)
        | some out₂ =>
            let (wState2, optOut₁) := W.onOut wState1 coins sched out₂
            ((wState2, mState1), optOut₁)

/-- Absorb reactive adapter `W` into environment `Z`, yielding a reduction environment
    `wrapEnv W Z` that interacts directly with the inner interface `(In₂, Out₂)`. -/
def wrapEnv {In₁ Out₁ In₂ Out₂ : Type}
    (W : AsyncAdapter In₁ Out₁ In₂ Out₂) (Z : AsyncEnv In₁ Out₁) (N : Nat) :
    AsyncEnv In₂ Out₂ where
  State := Z.State × W.State × ActivationToken In₁ × Nat
  init  := (Z.init, W.init, ActivationToken.init N, N)
  next  := fun (zState, wState, tok₁, rem) coins sched lastOut₂ =>
    let (wState1, lastOut₁) :=
      match lastOut₂ with
      | none      => (wState, none)
      | some out₂ => W.onOut wState coins sched out₂
    let (zState1, optNewMsg₁) := Z.next zState coins sched lastOut₁
    let tok₁' := tok₁.enqueueOpt optNewMsg₁
    let (tok₁'', optDelivered₁) := tok₁'.deliver sched rem
    let tok₁''' := tok₁''.decBudget
    match optDelivered₁ with
    | none => ((zState1, wState1, tok₁''', rem - 1), none)
    | some msg₁ =>
        let (wState2, optMsg₂) := W.onIn wState1 coins sched msg₁
        ((zState1, wState2, tok₁''', rem - 1), optMsg₂)
  decide := fun (zState, _, _, _) => Z.decide zState

/-!
## 3. Exact Structural Execution Equivalences
-/

private theorem runAsyncLoop_idAdapter {In Out : Type}
    (M : AsyncMachine In Out) (Z : AsyncEnv In Out)
    (sched : Sched) (coins : CoinTape) :
    ∀ (fuel : Nat) (zState : Z.State) (mState : M.State)
      (tok : ActivationToken In) (lastOut : Option Out),
      runAsyncLoop (AsyncComp (idAdapter In Out) M) Z sched coins fuel zState ((), mState) tok lastOut =
      runAsyncLoop M Z sched coins fuel zState mState tok lastOut
  | 0, _, _, _, _ => rfl
  | fuel + 1, zState, mState, tok, lastOut => by
      unfold runAsyncLoop
      dsimp only
      cases hdel : ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).2 with
      | none =>
          exact runAsyncLoop_idAdapter M Z sched coins fuel _ mState _ none
      | some msg =>
          dsimp only [AsyncComp, idAdapter]
          cases hstep : (M.step mState coins sched
              ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).1.budget msg).2 with
          | none =>
              exact runAsyncLoop_idAdapter M Z sched coins fuel _ _ _ none
          | some out =>
              exact runAsyncLoop_idAdapter M Z sched coins fuel _ _ _ (some out)

theorem runAsync_idAdapter {In Out : Type}
    (M : AsyncMachine In Out) (Z : AsyncEnv In Out)
    (sched : Sched) (N : Nat) (coins : CoinTape) :
    runAsync (AsyncComp (idAdapter In Out) M) Z sched N coins =
    runAsync M Z sched N coins :=
  runAsyncLoop_idAdapter M Z sched coins N Z.init M.init (ActivationToken.init N) none

private theorem runAsyncLoop_compAdapter {In₁ Out₁ In₂ Out₂ In₃ Out₃ : Type}
    (W₁ : AsyncAdapter In₁ Out₁ In₂ Out₂)
    (W₂ : AsyncAdapter In₂ Out₂ In₃ Out₃)
    (M : AsyncMachine In₃ Out₃) (Z : AsyncEnv In₁ Out₁)
    (sched : Sched) (coins : CoinTape) :
    ∀ (fuel : Nat) (zState : Z.State) (w₁ : W₁.State) (w₂ : W₂.State) (m : M.State)
      (tok : ActivationToken In₁) (lastOut : Option Out₁),
      runAsyncLoop (AsyncComp (compAdapter W₁ W₂) M) Z sched coins fuel zState ((w₁, w₂), m) tok lastOut =
      runAsyncLoop (AsyncComp W₁ (AsyncComp W₂ M)) Z sched coins fuel zState (w₁, (w₂, m)) tok lastOut
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, zState, w₁, w₂, m, tok, lastOut => by
      unfold runAsyncLoop
      dsimp only
      cases hdel : ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).2 with
      | none =>
          exact runAsyncLoop_compAdapter W₁ W₂ M Z sched coins fuel _ w₁ w₂ m _ none
      | some msg₁ =>
          change
            runAsyncLoop (AsyncComp (compAdapter W₁ W₂) M) Z sched coins fuel
              (Z.next zState coins sched lastOut).1
              ((AsyncComp (compAdapter W₁ W₂) M).step ((w₁, w₂), m) coins sched
                ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).1.budget msg₁).1
              ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).1.decBudget
              ((AsyncComp (compAdapter W₁ W₂) M).step ((w₁, w₂), m) coins sched
                ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).1.budget msg₁).2 =
            runAsyncLoop (AsyncComp W₁ (AsyncComp W₂ M)) Z sched coins fuel
              (Z.next zState coins sched lastOut).1
              ((AsyncComp W₁ (AsyncComp W₂ M)).step (w₁, (w₂, m)) coins sched
                ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).1.budget msg₁).1
              ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).1.decBudget
              ((AsyncComp W₁ (AsyncComp W₂ M)).step (w₁, (w₂, m)) coins sched
                ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).1.budget msg₁).2
          let bud := ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).1.budget
          let stepL := (AsyncComp (compAdapter W₁ W₂) M).step ((w₁, w₂), m) coins sched bud msg₁
          let stepR := (AsyncComp W₁ (AsyncComp W₂ M)).step (w₁, (w₂, m)) coins sched bud msg₁
          have hStep : stepL.1 = ((stepR.1.1, stepR.1.2.1), stepR.1.2.2) ∧ stepL.2 = stepR.2 := by
            dsimp only [stepL, stepR, AsyncComp, compAdapter]
            cases h1 : (W₁.onIn w₁ coins sched msg₁).2 with
            | none => exact ⟨rfl, rfl⟩
            | some msg₂ =>
                dsimp only
                cases h2 : (W₂.onIn w₂ coins sched msg₂).2 with
                | none => exact ⟨rfl, rfl⟩
                | some msg₃ =>
                    dsimp only
                    cases hm : (M.step m coins sched bud msg₃).2 with
                    | none => exact ⟨rfl, rfl⟩
                    | some out₃ =>
                        dsimp only
                        cases ho2 : (W₂.onOut (W₂.onIn w₂ coins sched msg₂).1 coins sched out₃).2 with
                        | none => exact ⟨rfl, rfl⟩
                        | some out₂ => exact ⟨rfl, rfl⟩
          change
            runAsyncLoop (AsyncComp (compAdapter W₁ W₂) M) Z sched coins fuel _ stepL.1 _ stepL.2 =
            runAsyncLoop (AsyncComp W₁ (AsyncComp W₂ M)) Z sched coins fuel _ stepR.1 _ stepR.2
          rw [hStep.1, hStep.2]
          exact runAsyncLoop_compAdapter W₁ W₂ M Z sched coins fuel _ stepR.1.1 stepR.1.2.1 stepR.1.2.2 _ stepR.2

theorem runAsync_compAdapter {In₁ Out₁ In₂ Out₂ In₃ Out₃ : Type}
    (W₁ : AsyncAdapter In₁ Out₁ In₂ Out₂)
    (W₂ : AsyncAdapter In₂ Out₂ In₃ Out₃)
    (M : AsyncMachine In₃ Out₃) (Z : AsyncEnv In₁ Out₁)
    (sched : Sched) (N : Nat) (coins : CoinTape) :
    runAsync (AsyncComp (compAdapter W₁ W₂) M) Z sched N coins =
    runAsync (AsyncComp W₁ (AsyncComp W₂ M)) Z sched N coins :=
  runAsyncLoop_compAdapter W₁ W₂ M Z sched coins N Z.init W₁.init W₂.init M.init
    (ActivationToken.init N) none

private theorem runAsyncLoop_wrapEnv {In₁ Out₁ In₂ Out₂ : Type}
    (W : AsyncAdapter In₁ Out₁ In₂ Out₂)
    (M : AsyncMachine In₂ Out₂) (Z : AsyncEnv In₁ Out₁)
    (sched : Sched) (coins : CoinTape) (N : Nat) :
    ∀ (fuel : Nat) (zState : Z.State) (wState : W.State) (mState : M.State)
      (tok₁ : ActivationToken In₁) (ap₂ : Option PartyId) (lastOut₂ : Option Out₂),
      let (wEff, lastOut₁) :=
        match lastOut₂ with
        | none      => (wState, none)
        | some out₂ => W.onOut wState coins sched out₂
      runAsyncLoop (AsyncComp W M) Z sched coins fuel zState (wEff, mState) tok₁ lastOut₁ =
      runAsyncLoop M (wrapEnv W Z N) sched coins fuel
        (zState, wState, tok₁, fuel) mState
        { budget := tok₁.budget, pending := [], activeParty := ap₂ } lastOut₂
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, zState, wState, mState, tok₁, ap₂, lastOut₂ => by
      dsimp only
      let wPair :=
        match lastOut₂ with
        | none      => (wState, (none : Option Out₁))
        | some out₂ => W.onOut wState coins sched out₂
      change
        runAsyncLoop (AsyncComp W M) Z sched coins (fuel + 1) zState (wPair.1, mState) tok₁ wPair.2 =
        runAsyncLoop M (wrapEnv W Z N) sched coins (fuel + 1)
          (zState, wState, tok₁, fuel + 1) mState
          { budget := tok₁.budget, pending := [], activeParty := ap₂ } lastOut₂
      rw [runAsyncLoop, runAsyncLoop]
      have hNext :
          (wrapEnv W Z N).next (zState, wState, tok₁, fuel + 1) coins sched lastOut₂ =
          let (zState1, optNewMsg₁) := Z.next zState coins sched wPair.2
          let tok₁' := tok₁.enqueueOpt optNewMsg₁
          let (tok₁'', optDelivered₁) := tok₁'.deliver sched (fuel + 1)
          let tok₁''' := tok₁''.decBudget
          match optDelivered₁ with
          | none => ((zState1, wPair.1, tok₁''', (fuel + 1) - 1), none)
          | some msg₁ =>
              let (wState2, optMsg₂) := W.onIn wPair.1 coins sched msg₁
              ((zState1, wState2, tok₁''', (fuel + 1) - 1), optMsg₂) := rfl
      rw [hNext]
      dsimp only
      simp only [Nat.add_sub_cancel]
      have hDeliver2 :=
        ActivationToken.deliver_empty_enqueueOpt tok₁.budget ap₂
          (match ((tok₁.enqueueOpt (Z.next zState coins sched wPair.2).2).deliver sched (fuel + 1)).2 with
           | none => none
           | some msg₁ => (W.onIn wPair.1 coins sched msg₁).2)
          sched (fuel + 1)
      dsimp only at hDeliver2
      have hbud :
          ((tok₁.enqueueOpt (Z.next zState coins sched wPair.2).2).deliver sched (fuel + 1)).1.budget =
          tok₁.budget := by
        unfold ActivationToken.deliver ActivationToken.enqueueOpt ActivationToken.enqueue
        cases (Z.next zState coins sched wPair.2).2 <;>
          cases tok₁.pending <;> rfl
      cases hdel1 : ((tok₁.enqueueOpt (Z.next zState coins sched wPair.2).2).deliver sched (fuel + 1)).2 with
      | none =>
          simp only [hdel1] at hDeliver2 ⊢
          rw [hDeliver2]
          dsimp only
          have ih := runAsyncLoop_wrapEnv W M Z sched coins N fuel
            (Z.next zState coins sched wPair.2).1 wPair.1 mState
            ((tok₁.enqueueOpt (Z.next zState coins sched wPair.2).2).deliver sched (fuel + 1)).1.decBudget
            none none
          simpa only [ActivationToken.decBudget, hbud] using ih
      | some msg₁ =>
          simp only [hdel1] at hDeliver2 ⊢
          rw [hDeliver2]
          dsimp only
          have hCompStep :
              (AsyncComp W M).step (wPair.1, mState) coins sched
                ((tok₁.enqueueOpt (Z.next zState coins sched wPair.2).2).deliver sched (fuel + 1)).1.budget msg₁ =
              match (W.onIn wPair.1 coins sched msg₁).2 with
              | none => (((W.onIn wPair.1 coins sched msg₁).1, mState), none)
              | some msg₂ =>
                  let mStep := M.step mState coins sched tok₁.budget msg₂
                  match mStep.2 with
                  | none => (((W.onIn wPair.1 coins sched msg₁).1, mStep.1), none)
                  | some out₂ =>
                      let oStep := W.onOut (W.onIn wPair.1 coins sched msg₁).1 coins sched out₂
                      ((oStep.1, mStep.1), oStep.2) := by
            unfold AsyncComp
            dsimp only
            rw [hbud]
          simp only [hCompStep]
          cases hOnIn : (W.onIn wPair.1 coins sched msg₁).2 with
          | none =>
              dsimp only
              have ih := runAsyncLoop_wrapEnv W M Z sched coins N fuel
                (Z.next zState coins sched wPair.2).1 (W.onIn wPair.1 coins sched msg₁).1 mState
                ((tok₁.enqueueOpt (Z.next zState coins sched wPair.2).2).deliver sched (fuel + 1)).1.decBudget
                none none
              simpa only [ActivationToken.decBudget, hbud] using ih
          | some msg₂ =>
              dsimp only
              cases hStep : (M.step mState coins sched tok₁.budget msg₂).2 with
              | none =>
                  dsimp only
                  have ih := runAsyncLoop_wrapEnv W M Z sched coins N fuel
                    (Z.next zState coins sched wPair.2).1 (W.onIn wPair.1 coins sched msg₁).1
                    (M.step mState coins sched tok₁.budget msg₂).1
                    ((tok₁.enqueueOpt (Z.next zState coins sched wPair.2).2).deliver sched (fuel + 1)).1.decBudget
                    (some msg₂.dst) none
                  simpa only [ActivationToken.decBudget, hbud] using ih
              | some out₂ =>
                  dsimp only
                  have ih := runAsyncLoop_wrapEnv W M Z sched coins N fuel
                    (Z.next zState coins sched wPair.2).1 (W.onIn wPair.1 coins sched msg₁).1
                    (M.step mState coins sched tok₁.budget msg₂).1
                    ((tok₁.enqueueOpt (Z.next zState coins sched wPair.2).2).deliver sched (fuel + 1)).1.decBudget
                    (some msg₂.dst) (some out₂)
                  simpa only [ActivationToken.decBudget, hbud] using ih

/-- **Exact Environment-Absorption Equivalence (`runAsync_wrapEnv`):**
    Executing `AsyncComp W M` with environment `Z` produces the exact same decision bit
    as executing `M` directly with the wrapper environment `wrapEnv W Z N`. -/
theorem runAsync_wrapEnv {In₁ Out₁ In₂ Out₂ : Type}
    (W : AsyncAdapter In₁ Out₁ In₂ Out₂)
    (M : AsyncMachine In₂ Out₂) (Z : AsyncEnv In₁ Out₁)
    (sched : Sched) (N : Nat) (coins : CoinTape) :
    runAsync (AsyncComp W M) Z sched N coins =
    runAsync M (wrapEnv W Z N) sched N coins :=
  runAsyncLoop_wrapEnv W M Z sched coins N N Z.init W.init M.init
    (ActivationToken.init N) none none

/-!
## 4. Exact Rational Distinguishing Advantage (`distAdv`)
-/

/-- Decode a natural number prefix `c < 2^k` into an explicit boolean `CoinTape`. -/
def prefixToTape (c : Nat) : CoinTape :=
  fun i => c.testBit i

/-- Count the number of coin-tape indices `c ∈ {0, …, m - 1}` on which `f c = true`. -/
def countAccept (f : Nat → Bool) : Nat → Nat
  | 0     => 0
  | n + 1 => countAccept f n + if f n then 1 else 0

/-- Exact rational distinguishing advantage `|Pr[exec₁ = 1] - Pr[exec₂ = 1]|` over uniform
    `coinBits`-bit coin-tape prefixes (`2^coinBits` equally likely tapes). -/
def distAdv (exec₁ exec₂ : CoinTape → Bool) (coinBits : Nat) : NonNegRat :=
  let c1 := countAccept (fun c => exec₁ (prefixToTape c)) (2 ^ coinBits)
  let c2 := countAccept (fun c => exec₂ (prefixToTape c)) (2 ^ coinBits)
  ⟨if c1 ≤ c2 then c2 - c1 else c1 - c2,
   2 ^ coinBits,
   Nat.pow_pos (by decide : 0 < 2)⟩

theorem distAdv_self (exec : CoinTape → Bool) (coinBits : Nat) :
    distAdv exec exec coinBits ≤ NonNegRat.zero := by
  unfold distAdv
  change (if _ then _ else _) * 1 ≤ 0 * (2 ^ coinBits)
  simp

theorem distAdv_congr {e₁ e₂ f₁ f₂ : CoinTape → Bool} (coinBits : Nat)
    (h₁ : ∀ coins, e₁ coins = f₁ coins) (h₂ : ∀ coins, e₂ coins = f₂ coins) :
    distAdv e₁ e₂ coinBits = distAdv f₁ f₂ coinBits := by
  unfold distAdv
  have hc1 : (fun c => e₁ (prefixToTape c)) = (fun c => f₁ (prefixToTape c)) := by
    funext c; exact h₁ (prefixToTape c)
  have hc2 : (fun c => e₂ (prefixToTape c)) = (fun c => f₂ (prefixToTape c)) := by
    funext c; exact h₂ (prefixToTape c)
  rw [hc1, hc2]

theorem distAdv_symm (exec₁ exec₂ : CoinTape → Bool) (coinBits : Nat) :
    distAdv exec₁ exec₂ coinBits = distAdv exec₂ exec₁ coinBits := by
  unfold distAdv
  dsimp only
  congr 1
  split <;> split <;> omega

theorem distAdv_triangle (e₁ e₂ e₃ : CoinTape → Bool) (coinBits : Nat) :
    distAdv e₁ e₃ coinBits ≤ (distAdv e₁ e₂ coinBits).add (distAdv e₂ e₃ coinBits) := by
  unfold distAdv NonNegRat.add
  dsimp only
  let c1 := countAccept (fun c => e₁ (prefixToTape c)) (2 ^ coinBits)
  let c2 := countAccept (fun c => e₂ (prefixToTape c)) (2 ^ coinBits)
  let c3 := countAccept (fun c => e₃ (prefixToTape c)) (2 ^ coinBits)
  let D := 2 ^ coinBits
  change (if c1 ≤ c3 then c3 - c1 else c1 - c3) * (D * D) ≤
         ((if c1 ≤ c2 then c2 - c1 else c1 - c2) * D +
          (if c2 ≤ c3 then c3 - c2 else c2 - c3) * D) * D
  rw [← Nat.add_mul, Nat.mul_assoc]
  apply Nat.mul_le_mul_right (D * D)
  split <;> split <;> split <;> omega

/-!
## 5. Asynchronous UC Realization & Core Theorems (`refl`, `trans`, `dummy_adversary`)
-/

/-- **Asynchronous UC Realization (`AsyncUC_Realizes`):**
    Protocol `π` asynchronously UC-realizes ideal functionality `F` via simulator `Sim` with
    exact distinguishing loss `eps : NonNegRat` iff for EVERY environment `Z`, adversarial
    schedule `sched`, activation budget `N`, and coin budget `coinBits`,
      `distAdv (runAsync π Z sched N) (runAsync (AsyncComp Sim F) Z sched N) coinBits ≤ eps`. -/
def AsyncUC_Realizes {EnvIn EnvOut FIn FOut : Type}
    (π : AsyncMachine EnvIn EnvOut)
    (F : AsyncMachine FIn FOut)
    (Sim : AsyncAdapter EnvIn EnvOut FIn FOut)
    (eps : NonNegRat) : Prop :=
  ∀ (Z : AsyncEnv EnvIn EnvOut) (sched : Sched) (N coinBits : Nat),
    distAdv (runAsync π Z sched N) (runAsync (AsyncComp Sim F) Z sched N) coinBits ≤ eps

/-- **Theorem 1 (`async_uc_refl`):**
    Reflexivity of Asynchronous UC realization with exact `0` loss via `idAdapter`. -/
theorem async_uc_refl {EnvIn EnvOut : Type} (π : AsyncMachine EnvIn EnvOut) :
    AsyncUC_Realizes π π (idAdapter EnvIn EnvOut) NonNegRat.zero := by
  intro Z sched N coinBits
  have heq : distAdv (runAsync π Z sched N) (runAsync (AsyncComp (idAdapter EnvIn EnvOut) π) Z sched N) coinBits =
             distAdv (runAsync π Z sched N) (runAsync π Z sched N) coinBits :=
    distAdv_congr coinBits (fun _ => rfl) (fun coins => runAsync_idAdapter π Z sched N coins)
  rw [heq]
  exact distAdv_self _ _

/-- **Theorem 2 (`async_uc_trans`):**
    Transitivity of Asynchronous UC realization with exact additive `NonNegRat.add` loss:
    if `π` realizes `F` via `Sim₁` (loss `ε₁`) and `F` realizes `G` via `Sim₂` (loss `ε₂`),
    then `π` realizes `G` via `compAdapter Sim₁ Sim₂` (loss `ε₁ + ε₂`). -/
theorem async_uc_trans {In₁ Out₁ In₂ Out₂ In₃ Out₃ : Type}
    {π : AsyncMachine In₁ Out₁}
    {F : AsyncMachine In₂ Out₂}
    {G : AsyncMachine In₃ Out₃}
    {Sim₁ : AsyncAdapter In₁ Out₁ In₂ Out₂}
    {Sim₂ : AsyncAdapter In₂ Out₂ In₃ Out₃}
    {ε₁ ε₂ : NonNegRat}
    (h₁ : AsyncUC_Realizes π F Sim₁ ε₁)
    (h₂ : AsyncUC_Realizes F G Sim₂ ε₂) :
    AsyncUC_Realizes π G (compAdapter Sim₁ Sim₂) (ε₁.add ε₂) := by
  intro Z sched N coinBits
  have hTri := distAdv_triangle
    (runAsync π Z sched N)
    (runAsync (AsyncComp Sim₁ F) Z sched N)
    (runAsync (AsyncComp (compAdapter Sim₁ Sim₂) G) Z sched N)
    coinBits
  have hFirst : distAdv (runAsync π Z sched N) (runAsync (AsyncComp Sim₁ F) Z sched N) coinBits ≤ ε₁ :=
    h₁ Z sched N coinBits
  have hSecondEq :
      distAdv (runAsync (AsyncComp Sim₁ F) Z sched N)
              (runAsync (AsyncComp (compAdapter Sim₁ Sim₂) G) Z sched N) coinBits =
      distAdv (runAsync F (wrapEnv Sim₁ Z N) sched N)
              (runAsync (AsyncComp Sim₂ G) (wrapEnv Sim₁ Z N) sched N) coinBits :=
    distAdv_congr coinBits
      (fun coins => runAsync_wrapEnv Sim₁ F Z sched N coins)
      (fun coins => Eq.trans
        (runAsync_compAdapter Sim₁ Sim₂ G Z sched N coins)
        (runAsync_wrapEnv Sim₁ (AsyncComp Sim₂ G) Z sched N coins))
  have hSecond :
      distAdv (runAsync (AsyncComp Sim₁ F) Z sched N)
              (runAsync (AsyncComp (compAdapter Sim₁ Sim₂) G) Z sched N) coinBits ≤ ε₂ := by
    rw [hSecondEq]
    exact h₂ (wrapEnv Sim₁ Z N) sched N coinBits
  exact NonNegRat.le_trans hTri (NonNegRat.add_le_add hFirst hSecond)

/-- Dummy adversary transparently relaying all messages between environment and protocol. -/
def dummyAdv (NetIn NetOut : Type) : AsyncAdapter NetIn NetOut NetIn NetOut :=
  idAdapter NetIn NetOut

/-- Realization of `F` by `π` against an explicit adversary `A` via simulator `Sim_A`. -/
def AsyncUC_Realizes_WithAdv {EnvIn EnvOut NetIn NetOut FIn FOut : Type}
    (π : AsyncMachine NetIn NetOut)
    (F : AsyncMachine FIn FOut)
    (A : AsyncAdapter EnvIn EnvOut NetIn NetOut)
    (SimA : AsyncAdapter EnvIn EnvOut FIn FOut)
    (eps : NonNegRat) : Prop :=
  AsyncUC_Realizes (AsyncComp A π) F SimA eps

/-- Realization of `F` by `π` against the dummy adversary via dummy simulator `SimD`. -/
def AsyncUC_Realizes_Dummy {NetIn NetOut FIn FOut : Type}
    (π : AsyncMachine NetIn NetOut)
    (F : AsyncMachine FIn FOut)
    (SimD : AsyncAdapter NetIn NetOut FIn FOut)
    (eps : NonNegRat) : Prop :=
  AsyncUC_Realizes_WithAdv π F (dummyAdv NetIn NetOut) SimD eps

/-- **Theorem 3 (`async_uc_dummy_adversary`):**
    Canetti's Dummy Adversary Equivalence Theorem:
    `π` UC-realizes `F` with loss `eps` against the dummy adversary iff for EVERY
    environment interface `(EnvIn, EnvOut)` and EVERY adversary `A`, there exists a
    composed simulator `SimA` realizing `F` with the exact same loss `eps`. -/
theorem async_uc_dummy_adversary {NetIn NetOut FIn FOut : Type}
    (π : AsyncMachine NetIn NetOut) (F : AsyncMachine FIn FOut) (eps : NonNegRat) :
    (∃ SimD, AsyncUC_Realizes_Dummy π F SimD eps) ↔
    (∀ (EnvIn EnvOut : Type) (A : AsyncAdapter EnvIn EnvOut NetIn NetOut),
      ∃ SimA, AsyncUC_Realizes_WithAdv π F A SimA eps) := by
  constructor
  · rintro ⟨SimD, hDummy⟩ EnvIn EnvOut A
    refine ⟨compAdapter A SimD, ?_⟩
    intro Z sched N coinBits
    have hEq :
        distAdv (runAsync (AsyncComp A π) Z sched N)
                (runAsync (AsyncComp (compAdapter A SimD) F) Z sched N) coinBits =
        distAdv (runAsync (AsyncComp (dummyAdv NetIn NetOut) π) (wrapEnv A Z N) sched N)
                (runAsync (AsyncComp SimD F) (wrapEnv A Z N) sched N) coinBits :=
      distAdv_congr coinBits
        (fun coins => Eq.trans
          (runAsync_wrapEnv A π Z sched N coins)
          (runAsync_idAdapter π (wrapEnv A Z N) sched N coins).symm)
        (fun coins => Eq.trans
          (runAsync_compAdapter A SimD F Z sched N coins)
          (runAsync_wrapEnv A (AsyncComp SimD F) Z sched N coins))
    rw [hEq]
    exact hDummy (wrapEnv A Z N) sched N coinBits
  · intro hAll
    exact hAll NetIn NetOut (dummyAdv NetIn NetOut)

/-!
## 6. Two-Port Disjoint Commutation & Universal Composition Theorem
-/

/-- Lift an I/O-port hybrid protocol `ρ` (`OuterIO ↔ SubIO`) to the two-port interface
    `(OuterIO ⊕ AdvIn, OuterIOOut ⊕ AdvOut)`, leaving adversarial-port messages untouched. -/
def liftIOAdapter {OuterIOIn OuterIOOut SubIOIn SubIOOut AdvIn AdvOut : Type}
    (ρ : AsyncAdapter OuterIOIn OuterIOOut SubIOIn SubIOOut) :
    AsyncAdapter (OuterIOIn ⊕ AdvIn) (OuterIOOut ⊕ AdvOut) (SubIOIn ⊕ AdvIn) (SubIOOut ⊕ AdvOut) where
  State := ρ.State
  init  := ρ.init
  onIn  := fun s coins sched msg =>
    match msg.payload with
    | .inl io =>
        let (s', optSub) := ρ.onIn s coins sched ⟨msg.sid, msg.src, msg.dst, io⟩
        (s', optSub.map (fun m => ⟨m.sid, m.src, m.dst, .inl m.payload⟩))
    | .inr adv =>
        (s, some ⟨msg.sid, msg.src, msg.dst, .inr adv⟩)
  onOut := fun s coins sched out =>
    match out with
    | .inl subOut =>
        let (s', optOuter) := ρ.onOut s coins sched subOut
        (s', optOuter.map Sum.inl)
    | .inr advOut =>
        (s, some (.inr advOut))

/-- Lift an adversarial-port simulator `Sim` (`AdvIn ↔ AdvIn'`, `AdvOut' ↔ AdvOut`) to the
    two-port interface `(IOIn ⊕ AdvIn, IOOut ⊕ AdvOut)`, leaving I/O-port messages untouched. -/
def liftAdvAdapter {IOIn IOOut AdvIn₁ AdvOut₁ AdvIn₂ AdvOut₂ : Type}
    (Sim : AsyncAdapter AdvIn₁ AdvOut₁ AdvIn₂ AdvOut₂) :
    AsyncAdapter (IOIn ⊕ AdvIn₁) (IOOut ⊕ AdvOut₁) (IOIn ⊕ AdvIn₂) (IOOut ⊕ AdvOut₂) where
  State := Sim.State
  init  := Sim.init
  onIn  := fun s coins sched msg =>
    match msg.payload with
    | .inl io =>
        (s, some ⟨msg.sid, msg.src, msg.dst, .inl io⟩)
    | .inr adv =>
        let (s', optAdv) := Sim.onIn s coins sched ⟨msg.sid, msg.src, msg.dst, adv⟩
        (s', optAdv.map (fun m => ⟨m.sid, m.src, m.dst, .inr m.payload⟩))
  onOut := fun s coins sched out =>
    match out with
    | .inl ioOut =>
        (s, some (.inl ioOut))
    | .inr advOut =>
        let (s', optOuterAdv) := Sim.onOut s coins sched advOut
        (s', optOuterAdv.map Sum.inr)

private theorem runAsyncLoop_disjoint_comm
    {OuterIOIn OuterIOOut SubIOIn SubIOOut AdvIn₁ AdvOut₁ AdvIn₂ AdvOut₂ : Type}
    (ρ : AsyncAdapter OuterIOIn OuterIOOut SubIOIn SubIOOut)
    (Sim : AsyncAdapter AdvIn₁ AdvOut₁ AdvIn₂ AdvOut₂)
    (M : AsyncMachine (SubIOIn ⊕ AdvIn₂) (SubIOOut ⊕ AdvOut₂))
    (Z : AsyncEnv (OuterIOIn ⊕ AdvIn₁) (OuterIOOut ⊕ AdvOut₁))
    (sched : Sched) (coins : CoinTape) :
    ∀ (fuel : Nat) (zState : Z.State) (rState : ρ.State) (sState : Sim.State) (mState : M.State)
      (tok : ActivationToken (OuterIOIn ⊕ AdvIn₁)) (lastOut : Option (OuterIOOut ⊕ AdvOut₁)),
      runAsyncLoop (AsyncComp (liftIOAdapter ρ) (AsyncComp (liftAdvAdapter Sim) M))
        Z sched coins fuel zState (rState, (sState, mState)) tok lastOut =
      runAsyncLoop (AsyncComp (liftAdvAdapter Sim) (AsyncComp (liftIOAdapter ρ) M))
        Z sched coins fuel zState (sState, (rState, mState)) tok lastOut
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, zState, rState, sState, mState, tok, lastOut => by
      unfold runAsyncLoop
      dsimp only
      cases hdel : ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).2 with
      | none =>
          exact runAsyncLoop_disjoint_comm ρ Sim M Z sched coins fuel _ rState sState mState _ none
      | some msg =>
          let bud := ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).1.budget
          let stepL := (AsyncComp (liftIOAdapter ρ) (AsyncComp (liftAdvAdapter Sim) M)).step
            (rState, (sState, mState)) coins sched bud msg
          let stepR := (AsyncComp (liftAdvAdapter Sim) (AsyncComp (liftIOAdapter ρ) M)).step
            (sState, (rState, mState)) coins sched bud msg
          have hStep : stepL.1 = (stepR.1.2.1, (stepR.1.1, stepR.1.2.2)) ∧ stepL.2 = stepR.2 := by
            cases msg with
            | mk sid src dst payload =>
                cases payload with
                | inl io =>
                    dsimp only [stepL, stepR, AsyncComp, liftIOAdapter, liftAdvAdapter]
                    cases hIn : (ρ.onIn rState coins sched ⟨sid, src, dst, io⟩).2 with
                    | none => simp only [Option.map_none', and_self]
                    | some subMsg =>
                        simp only [Option.map_some']
                        cases hM : (M.step mState coins sched bud
                            ⟨subMsg.sid, subMsg.src, subMsg.dst, .inl subMsg.payload⟩).2 with
                        | none => dsimp only; exact ⟨rfl, rfl⟩
                        | some outVal =>
                            dsimp only
                            cases outVal with
                            | inl subOut =>
                                dsimp only
                                cases (ρ.onOut (ρ.onIn rState coins sched ⟨sid, src, dst, io⟩).1 coins sched subOut).2 <;>
                                  exact ⟨rfl, rfl⟩
                            | inr advOut =>
                                dsimp only
                                cases hSimOut : (Sim.onOut sState coins sched advOut).2 with
                                | none => simp only [Option.map_none', and_self]
                                | some outerAdv => simp only [Option.map_some', and_self]
                | inr adv =>
                    dsimp only [stepL, stepR, AsyncComp, liftIOAdapter, liftAdvAdapter]
                    cases hIn : (Sim.onIn sState coins sched ⟨sid, src, dst, adv⟩).2 with
                    | none => simp only [Option.map_none', and_self]
                    | some advMsg =>
                        simp only [Option.map_some']
                        cases hM : (M.step mState coins sched bud
                            ⟨advMsg.sid, advMsg.src, advMsg.dst, .inr advMsg.payload⟩).2 with
                        | none => dsimp only; exact ⟨rfl, rfl⟩
                        | some outVal =>
                            dsimp only
                            cases outVal with
                            | inl subOut =>
                                dsimp only
                                cases hRhoOut : (ρ.onOut rState coins sched subOut).2 with
                                | none => simp only [Option.map_none', and_self]
                                | some outerIo => simp only [Option.map_some', and_self]
                            | inr advOut =>
                                dsimp only
                                cases hSimOut : (Sim.onOut (Sim.onIn sState coins sched ⟨sid, src, dst, adv⟩).1 coins sched advOut).2 with
                                | none => simp only [Option.map_none', and_self]
                                | some outerAdv => simp only [Option.map_some', and_self]
          change
            runAsyncLoop (AsyncComp (liftIOAdapter ρ) (AsyncComp (liftAdvAdapter Sim) M))
              Z sched coins fuel _ stepL.1 _ stepL.2 =
            runAsyncLoop (AsyncComp (liftAdvAdapter Sim) (AsyncComp (liftIOAdapter ρ) M))
              Z sched coins fuel _ stepR.1 _ stepR.2
          rw [hStep.1, hStep.2]
          exact runAsyncLoop_disjoint_comm ρ Sim M Z sched coins fuel _ stepR.1.2.1 stepR.1.1 stepR.1.2.2 _ stepR.2

/-- **Disjoint-Port Commutation (`runAsync_disjoint_comm`):**
    An I/O-port hybrid protocol `ρ` and an adversarial-port simulator `Sim` commute
    identically on every execution trace. -/
theorem runAsync_disjoint_comm
    {OuterIOIn OuterIOOut SubIOIn SubIOOut AdvIn₁ AdvOut₁ AdvIn₂ AdvOut₂ : Type}
    (ρ : AsyncAdapter OuterIOIn OuterIOOut SubIOIn SubIOOut)
    (Sim : AsyncAdapter AdvIn₁ AdvOut₁ AdvIn₂ AdvOut₂)
    (M : AsyncMachine (SubIOIn ⊕ AdvIn₂) (SubIOOut ⊕ AdvOut₂))
    (Z : AsyncEnv (OuterIOIn ⊕ AdvIn₁) (OuterIOOut ⊕ AdvOut₁))
    (sched : Sched) (N : Nat) (coins : CoinTape) :
    runAsync (AsyncComp (liftIOAdapter ρ) (AsyncComp (liftAdvAdapter Sim) M)) Z sched N coins =
    runAsync (AsyncComp (liftAdvAdapter Sim) (AsyncComp (liftIOAdapter ρ) M)) Z sched N coins :=
  runAsyncLoop_disjoint_comm ρ Sim M Z sched coins N Z.init ρ.init Sim.init M.init
    (ActivationToken.init N) none

/-- **Theorem 4 (`async_uc_composition_theorem`):**
    Universal Composition Theorem for Re-Entrant Asynchronous UC:
    If protocol `π` UC-realizes `F` via adversarial-port simulator `SimF` with loss `ε₁`,
    and hybrid protocol `ρ^F` (`AsyncComp (liftIOAdapter ρ) F`) UC-realizes `G` via
    simulator `SimG` with loss `ε₂`, then the composed protocol `ρ^π`
    (`AsyncComp (liftIOAdapter ρ) π`) UC-realizes `G` via `compAdapter (liftAdvAdapter SimF) SimG`
    with exact additive loss `ε₁ + ε₂`! -/
theorem async_uc_composition_theorem
    {OuterIOIn OuterIOOut SubIOIn SubIOOut AdvIn AdvOut GIn GOut : Type}
    {π F : AsyncMachine (SubIOIn ⊕ AdvIn) (SubIOOut ⊕ AdvOut)}
    {G : AsyncMachine GIn GOut}
    {ρ : AsyncAdapter OuterIOIn OuterIOOut SubIOIn SubIOOut}
    {SimF : AsyncAdapter AdvIn AdvOut AdvIn AdvOut}
    {SimG : AsyncAdapter (OuterIOIn ⊕ AdvIn) (OuterIOOut ⊕ AdvOut) GIn GOut}
    {ε₁ ε₂ : NonNegRat}
    (h₁ : AsyncUC_Realizes π F (liftAdvAdapter SimF) ε₁)
    (h₂ : AsyncUC_Realizes (AsyncComp (liftIOAdapter ρ) F) G SimG ε₂) :
    AsyncUC_Realizes
      (AsyncComp (liftIOAdapter ρ) π)
      G
      (compAdapter (liftAdvAdapter SimF) SimG)
      (ε₁.add ε₂) := by
  intro Z sched N coinBits
  have hTri := distAdv_triangle
    (runAsync (AsyncComp (liftIOAdapter ρ) π) Z sched N)
    (runAsync (AsyncComp (liftIOAdapter ρ) (AsyncComp (liftAdvAdapter SimF) F)) Z sched N)
    (runAsync (AsyncComp (compAdapter (liftAdvAdapter SimF) SimG) G) Z sched N)
    coinBits
  -- First hybrid hop: replace `π` by `SimF ∘ F` inside `ρ` (loss `≤ ε₁`)
  have hHop1Eq :
      distAdv (runAsync (AsyncComp (liftIOAdapter ρ) π) Z sched N)
              (runAsync (AsyncComp (liftIOAdapter ρ) (AsyncComp (liftAdvAdapter SimF) F)) Z sched N)
              coinBits =
      distAdv (runAsync π (wrapEnv (liftIOAdapter ρ) Z N) sched N)
              (runAsync (AsyncComp (liftAdvAdapter SimF) F) (wrapEnv (liftIOAdapter ρ) Z N) sched N)
              coinBits :=
    distAdv_congr coinBits
      (fun coins => runAsync_wrapEnv (liftIOAdapter ρ) π Z sched N coins)
      (fun coins => runAsync_wrapEnv (liftIOAdapter ρ) (AsyncComp (liftAdvAdapter SimF) F) Z sched N coins)
  have hHop1 :
      distAdv (runAsync (AsyncComp (liftIOAdapter ρ) π) Z sched N)
              (runAsync (AsyncComp (liftIOAdapter ρ) (AsyncComp (liftAdvAdapter SimF) F)) Z sched N)
              coinBits ≤ ε₁ := by
    rw [hHop1Eq]
    exact h₁ (wrapEnv (liftIOAdapter ρ) Z N) sched N coinBits
  -- Second hybrid hop: commute `ρ` and `SimF`, then absorb `SimF` into `Z` and apply `h₂` (loss `≤ ε₂`)
  have hHop2Eq :
      distAdv (runAsync (AsyncComp (liftIOAdapter ρ) (AsyncComp (liftAdvAdapter SimF) F)) Z sched N)
              (runAsync (AsyncComp (compAdapter (liftAdvAdapter SimF) SimG) G) Z sched N)
              coinBits =
      distAdv (runAsync (AsyncComp (liftIOAdapter ρ) F) (wrapEnv (liftAdvAdapter SimF) Z N) sched N)
              (runAsync (AsyncComp SimG G) (wrapEnv (liftAdvAdapter SimF) Z N) sched N)
              coinBits :=
    distAdv_congr coinBits
      (fun coins => Eq.trans
        (runAsync_disjoint_comm ρ SimF F Z sched N coins)
        (runAsync_wrapEnv (liftAdvAdapter SimF) (AsyncComp (liftIOAdapter ρ) F) Z sched N coins))
      (fun coins => Eq.trans
        (runAsync_compAdapter (liftAdvAdapter SimF) SimG G Z sched N coins)
        (runAsync_wrapEnv (liftAdvAdapter SimF) (AsyncComp SimG G) Z sched N coins))
  have hHop2 :
      distAdv (runAsync (AsyncComp (liftIOAdapter ρ) (AsyncComp (liftAdvAdapter SimF) F)) Z sched N)
              (runAsync (AsyncComp (compAdapter (liftAdvAdapter SimF) SimG) G) Z sched N)
              coinBits ≤ ε₂ := by
    rw [hHop2Eq]
    exact h₂ (wrapEnv (liftAdvAdapter SimF) Z N) sched N coinBits
  exact NonNegRat.le_trans hTri (NonNegRat.add_le_add hHop1 hHop2)

/-!
## 7. Multi-Session Concurrent Composition (`async_uc_multi_session_hybrid`)
-/

/-- Update a single session slot `idx : Fin m` in a session-indexed state table. -/
def updateSlot {m : Nat} {α : Type} (tbl : Fin m → α) (idx : Fin m) (val : α) : Fin m → α :=
  fun i => if i = idx then val else tbl i

/-- `m`-session concurrent multiplexing of machine `P`, routing each message with
    `msg.sid < m` to independent session copy `msg.sid`. -/
def multiSession (m : Nat) {EnvIn EnvOut : Type} (P : AsyncMachine EnvIn EnvOut) :
    AsyncMachine EnvIn EnvOut where
  State := Fin m → P.State
  init  := fun _ => P.init
  step  := fun tbl coins sched bud msg =>
    if h : msg.sid < m then
      let idx : Fin m := ⟨msg.sid, h⟩
      let (s', optOut) := P.step (tbl idx) coins sched bud msg
      (updateSlot tbl idx s', optOut)
    else
      (tbl, none)

/-- `m`-session concurrent multiplexing of adapter/simulator `W`, routing each message with
    `msg.sid < m` to session copy `msg.sid` (preserving `msg.sid` on forwarded messages). -/
def multiSessionMachine (m : Nat) {EnvIn EnvOut FIn FOut : Type}
    (Sim : AsyncAdapter EnvIn EnvOut FIn FOut) (F : AsyncMachine FIn FOut) :
    AsyncMachine EnvIn EnvOut :=
  multiSession m (AsyncComp Sim F)

/-- `k`-th hybrid `m`-session machine: sessions `sid < k` execute `π`, while sessions
    `k ≤ sid < m` execute `F`. -/
def hybridMultiSession (m k : Nat) {EnvIn EnvOut : Type}
    (π F : AsyncMachine EnvIn EnvOut) : AsyncMachine EnvIn EnvOut where
  State := (Fin m → π.State) × (Fin m → F.State)
  init  := (fun _ => π.init, fun _ => F.init)
  step  := fun (tblPi, tblF) coins sched bud msg =>
    if h : msg.sid < m then
      let idx : Fin m := ⟨msg.sid, h⟩
      if msg.sid < k then
        let (s', optOut) := π.step (tblPi idx) coins sched bud msg
        ((updateSlot tblPi idx s', tblF), optOut)
      else
        let (s', optOut) := F.step (tblF idx) coins sched bud msg
        ((tblPi, updateSlot tblF idx s'), optOut)
    else
      ((tblPi, tblF), none)

/-- Single-session hybrid reduction environment isolating session `k` (`k < m`):
    simulates sessions `< k` using `π`, sessions `> k` using `F`, and forwards session `k`
    to the external challenge machine (`π` vs `F`). -/
def hybridSessionEnv (m k : Nat) {EnvIn EnvOut : Type}
    (π F : AsyncMachine EnvIn EnvOut) (Z : AsyncEnv EnvIn EnvOut) (N : Nat) :
    AsyncEnv EnvIn EnvOut where
  State := Z.State × (Fin m → π.State) × (Fin m → F.State) ×
           ActivationToken EnvIn × Option EnvOut × Bool × Nat
  init  := (Z.init, fun _ => π.init, fun _ => F.init, ActivationToken.init N, none, false, N)
  next  := fun (zState, tblPi, tblF, tok, localOut, useExt, rem) coins sched extOut =>
    let lastOut := if useExt then extOut else localOut
    let (zState1, optNewMsg) := Z.next zState coins sched lastOut
    let tok1 := tok.enqueueOpt optNewMsg
    let (tok2, optDelivered) := tok1.deliver sched rem
    let tok3 := tok2.decBudget
    match optDelivered with
    | none =>
        ((zState1, tblPi, tblF, tok3, none, false, rem - 1), none)
    | some msg =>
        if h : msg.sid < m then
          if msg.sid = k then
            ((zState1, tblPi, tblF, tok3, none, true, rem - 1), some msg)
          else if msg.sid < k then
            let idx : Fin m := ⟨msg.sid, h⟩
            let (s', optOut) := π.step (tblPi idx) coins sched tok2.budget msg
            ((zState1, updateSlot tblPi idx s', tblF, tok3, optOut, false, rem - 1), none)
          else
            let idx : Fin m := ⟨msg.sid, h⟩
            let (s', optOut) := F.step (tblF idx) coins sched tok2.budget msg
            ((zState1, tblPi, updateSlot tblF idx s', tok3, optOut, false, rem - 1), none)
        else
          ((zState1, tblPi, tblF, tok3, none, false, rem - 1), none)
  decide := fun (zState, _, _, _, _, _, _) => Z.decide zState

private theorem runAsyncLoop_hybrid_zero (m : Nat) {EnvIn EnvOut : Type}
    (π F : AsyncMachine EnvIn EnvOut) (Z : AsyncEnv EnvIn EnvOut)
    (sched : Sched) (coins : CoinTape) :
    ∀ (fuel : Nat) (zState : Z.State) (tblPi : Fin m → π.State) (tblF : Fin m → F.State)
      (tok : ActivationToken EnvIn) (lastOut : Option EnvOut),
      runAsyncLoop (hybridMultiSession m 0 π F) Z sched coins fuel zState (tblPi, tblF) tok lastOut =
      runAsyncLoop (multiSession m F) Z sched coins fuel zState tblF tok lastOut
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, zState, tblPi, tblF, tok, lastOut => by
      simp only [runAsyncLoop]
      cases hdel : ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).2 with
      | none =>
          exact runAsyncLoop_hybrid_zero m π F Z sched coins fuel _ tblPi tblF _ none
      | some msg =>
          simp only [hybridMultiSession, multiSession]
          by_cases h : msg.sid < m
          · simp only [h, ↓reduceDIte, Nat.not_lt_zero, ↓reduceIte]
            exact runAsyncLoop_hybrid_zero m π F Z sched coins fuel _ tblPi _ _ _
          · simp only [h, ↓reduceDIte]
            exact runAsyncLoop_hybrid_zero m π F Z sched coins fuel _ tblPi tblF _ none

private theorem runAsyncLoop_hybrid_full (m : Nat) {EnvIn EnvOut : Type}
    (π F : AsyncMachine EnvIn EnvOut) (Z : AsyncEnv EnvIn EnvOut)
    (sched : Sched) (coins : CoinTape) :
    ∀ (fuel : Nat) (zState : Z.State) (tblPi : Fin m → π.State) (tblF : Fin m → F.State)
      (tok : ActivationToken EnvIn) (lastOut : Option EnvOut),
      runAsyncLoop (hybridMultiSession m m π F) Z sched coins fuel zState (tblPi, tblF) tok lastOut =
      runAsyncLoop (multiSession m π) Z sched coins fuel zState tblPi tok lastOut
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, zState, tblPi, tblF, tok, lastOut => by
      simp only [runAsyncLoop]
      cases hdel : ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).2 with
      | none =>
          exact runAsyncLoop_hybrid_full m π F Z sched coins fuel _ tblPi tblF _ none
      | some msg =>
          simp only [hybridMultiSession, multiSession]
          by_cases h : msg.sid < m
          · simp only [h, ↓reduceDIte, ↓reduceIte]
            exact runAsyncLoop_hybrid_full m π F Z sched coins fuel _ _ tblF _ _
          · simp only [h, ↓reduceDIte]
            exact runAsyncLoop_hybrid_full m π F Z sched coins fuel _ tblPi tblF _ none

private theorem runAsyncLoop_hybrid_succ_eq_pi (m k : Nat) (hk : k < m) {EnvIn EnvOut : Type}
    (π F : AsyncMachine EnvIn EnvOut) (Z : AsyncEnv EnvIn EnvOut)
    (sched : Sched) (coins : CoinTape) (N : Nat) :
    ∀ (fuel : Nat) (zState : Z.State) (tblPi : Fin m → π.State) (tblF : Fin m → F.State)
      (piK : π.State) (tok : ActivationToken EnvIn) (apExt : Option PartyId)
      (localOut extOut : Option EnvOut) (useExt : Bool),
      runAsyncLoop (hybridMultiSession m (k + 1) π F) Z sched coins fuel zState
        (updateSlot tblPi ⟨k, hk⟩ piK, tblF) tok (if useExt then extOut else localOut) =
      runAsyncLoop π (hybridSessionEnv m k π F Z N) sched coins fuel
        (zState, tblPi, tblF, tok, localOut, useExt, fuel) piK
        { budget := tok.budget, pending := [], activeParty := apExt } extOut
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, zState, tblPi, tblF, piK, tok, apExt, localOut, extOut, useExt => by
      let lastOut := if useExt then extOut else localOut
      change
        runAsyncLoop (hybridMultiSession m (k + 1) π F) Z sched coins (fuel + 1) zState
          (updateSlot tblPi ⟨k, hk⟩ piK, tblF) tok lastOut =
        runAsyncLoop π (hybridSessionEnv m k π F Z N) sched coins (fuel + 1)
          (zState, tblPi, tblF, tok, localOut, useExt, fuel + 1) piK
          { budget := tok.budget, pending := [], activeParty := apExt } extOut
      rw [runAsyncLoop, runAsyncLoop]
      have hNext :
          (hybridSessionEnv m k π F Z N).next
            (zState, tblPi, tblF, tok, localOut, useExt, fuel + 1) coins sched extOut =
          let (zState1, optNewMsg) := Z.next zState coins sched lastOut
          let tok1 := tok.enqueueOpt optNewMsg
          let (tok2, optDelivered) := tok1.deliver sched (fuel + 1)
          let tok3 := tok2.decBudget
          match optDelivered with
          | none => ((zState1, tblPi, tblF, tok3, none, false, (fuel + 1) - 1), none)
          | some msg =>
              if h : msg.sid < m then
                if msg.sid = k then
                  ((zState1, tblPi, tblF, tok3, none, true, (fuel + 1) - 1), some msg)
                else if msg.sid < k then
                  let idx : Fin m := ⟨msg.sid, h⟩
                  let (s', optOut) := π.step (tblPi idx) coins sched tok2.budget msg
                  ((zState1, updateSlot tblPi idx s', tblF, tok3, optOut, false, (fuel + 1) - 1), none)
                else
                  let idx : Fin m := ⟨msg.sid, h⟩
                  let (s', optOut) := F.step (tblF idx) coins sched tok2.budget msg
                  ((zState1, tblPi, updateSlot tblF idx s', tok3, optOut, false, (fuel + 1) - 1), none)
              else
                ((zState1, tblPi, tblF, tok3, none, false, (fuel + 1) - 1), none) := rfl
      rw [hNext]
      dsimp only
      simp only [Nat.add_sub_cancel]
      have hbud :
          ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).1.budget =
          tok.budget := by
        unfold ActivationToken.deliver ActivationToken.enqueueOpt ActivationToken.enqueue
        cases (Z.next zState coins sched lastOut).2 <;> cases tok.pending <;> rfl
      cases hdel : ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).2 with
      | none =>
          dsimp only
          have hD := ActivationToken.deliver_empty_enqueueOpt tok.budget apExt
            (none : Option (AsyncMsg EnvIn)) sched (fuel + 1)
          dsimp only at hD
          rw [hD]
          dsimp only
          have ih := runAsyncLoop_hybrid_succ_eq_pi m k hk π F Z sched coins N fuel
            (Z.next zState coins sched lastOut).1 tblPi tblF piK
            ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).1.decBudget
            none none none false
          simpa only [ActivationToken.decBudget, hbud] using ih
      | some msg =>
          dsimp only
          have hStepDef :
              (hybridMultiSession m (k + 1) π F).step (updateSlot tblPi ⟨k, hk⟩ piK, tblF) coins sched
                ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).1.budget msg =
              if h : msg.sid < m then
                let idx : Fin m := ⟨msg.sid, h⟩
                if msg.sid < k + 1 then
                  let (s', optOut) := π.step (updateSlot tblPi ⟨k, hk⟩ piK idx) coins sched tok.budget msg
                  ((updateSlot (updateSlot tblPi ⟨k, hk⟩ piK) idx s', tblF), optOut)
                else
                  let (s', optOut) := F.step (tblF idx) coins sched tok.budget msg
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
              simp only [heq, hlt, ↓reduceIte]
              have hD := ActivationToken.deliver_empty_enqueueOpt tok.budget apExt (some msg) sched (fuel + 1)
              dsimp only at hD
              rw [hD]
              dsimp only
              have hread : updateSlot tblPi ⟨k, hk⟩ piK ⟨k, hk⟩ = piK := by simp [updateSlot]
              have hupd :
                  updateSlot (updateSlot tblPi ⟨k, hk⟩ piK) ⟨k, hk⟩
                    (π.step piK coins sched tok.budget msg).1 =
                  updateSlot tblPi ⟨k, hk⟩ (π.step piK coins sched tok.budget msg).1 := by
                funext i; simp only [updateSlot]; split <;> rfl
              have hlt' : k < k + 1 := Nat.lt_succ_self k
              simp only [hlt', ↓reduceIte]
              rw [hread, hupd]
              have ih := runAsyncLoop_hybrid_succ_eq_pi m k hk π F Z sched coins N fuel
                (Z.next zState coins sched lastOut).1 tblPi tblF
                (π.step piK coins sched tok.budget msg).1
                ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).1.decBudget
                (some msg.dst) none (π.step piK coins sched tok.budget msg).2 true
              simpa only [ActivationToken.decBudget, hbud] using ih
            · by_cases hltk : msg.sid < k
              · have hlt : msg.sid < k + 1 := Nat.lt_succ_of_lt hltk
                simp only [heq, hltk, hlt, ↓reduceIte]
                have hD := ActivationToken.deliver_empty_enqueueOpt tok.budget apExt
                  (none : Option (AsyncMsg EnvIn)) sched (fuel + 1)
                dsimp only at hD
                rw [hD]
                dsimp only
                have hne : (⟨msg.sid, hm⟩ : Fin m) ≠ ⟨k, hk⟩ := fun h => heq (congrArg Fin.val h)
                have hread : updateSlot tblPi ⟨k, hk⟩ piK ⟨msg.sid, hm⟩ = tblPi ⟨msg.sid, hm⟩ := by
                  simp [updateSlot, hne]
                have hswap :
                    updateSlot (updateSlot tblPi ⟨k, hk⟩ piK) ⟨msg.sid, hm⟩
                      (π.step (tblPi ⟨msg.sid, hm⟩) coins sched tok.budget msg).1 =
                    updateSlot (updateSlot tblPi ⟨msg.sid, hm⟩
                      (π.step (tblPi ⟨msg.sid, hm⟩) coins sched tok.budget msg).1)
                      ⟨k, hk⟩ piK := by
                  funext i
                  simp only [updateSlot]
                  by_cases hi1 : i = ⟨msg.sid, hm⟩
                  · subst hi1; simp [hne]
                  · by_cases hi2 : i = ⟨k, hk⟩
                    · subst hi2; simp [Ne.symm hne]
                    · simp [hi1, hi2]
                rw [hread, hswap]
                have ih := runAsyncLoop_hybrid_succ_eq_pi m k hk π F Z sched coins N fuel
                  (Z.next zState coins sched lastOut).1
                  (updateSlot tblPi ⟨msg.sid, hm⟩
                    (π.step (tblPi ⟨msg.sid, hm⟩) coins sched tok.budget msg).1)
                  tblF piK
                  ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).1.decBudget
                  none
                  (π.step (tblPi ⟨msg.sid, hm⟩) coins sched tok.budget msg).2
                  none false
                simpa only [ActivationToken.decBudget, hbud] using ih
              · have hnotlt : ¬ (msg.sid < k + 1) := fun h => by
                  cases Nat.lt_succ_iff_lt_or_eq.mp h with
                  | inl h1 => exact hltk h1
                  | inr h2 => exact heq h2
                simp only [heq, hltk, hnotlt, ↓reduceIte]
                have hD := ActivationToken.deliver_empty_enqueueOpt tok.budget apExt
                  (none : Option (AsyncMsg EnvIn)) sched (fuel + 1)
                dsimp only at hD
                rw [hD]
                dsimp only
                have ih := runAsyncLoop_hybrid_succ_eq_pi m k hk π F Z sched coins N fuel
                  (Z.next zState coins sched lastOut).1 tblPi
                  (updateSlot tblF ⟨msg.sid, hm⟩
                    (F.step (tblF ⟨msg.sid, hm⟩) coins sched tok.budget msg).1)
                  piK
                  ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).1.decBudget
                  none
                  (F.step (tblF ⟨msg.sid, hm⟩) coins sched tok.budget msg).2
                  none false
                simpa only [ActivationToken.decBudget, hbud] using ih
          · simp only [hm, ↓reduceDIte]
            have hD := ActivationToken.deliver_empty_enqueueOpt tok.budget apExt
              (none : Option (AsyncMsg EnvIn)) sched (fuel + 1)
            dsimp only at hD
            rw [hD]
            dsimp only
            have ih := runAsyncLoop_hybrid_succ_eq_pi m k hk π F Z sched coins N fuel
              (Z.next zState coins sched lastOut).1 tblPi tblF piK
              ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).1.decBudget
              none none none false
            simpa only [ActivationToken.decBudget, hbud] using ih

private theorem runAsyncLoop_hybrid_eq_F (m k : Nat) (hk : k < m) {EnvIn EnvOut : Type}
    (π F : AsyncMachine EnvIn EnvOut) (Z : AsyncEnv EnvIn EnvOut)
    (sched : Sched) (coins : CoinTape) (N : Nat) :
    ∀ (fuel : Nat) (zState : Z.State) (tblPi : Fin m → π.State) (tblF : Fin m → F.State)
      (fK : F.State) (tok : ActivationToken EnvIn) (apExt : Option PartyId)
      (localOut extOut : Option EnvOut) (useExt : Bool),
      runAsyncLoop (hybridMultiSession m k π F) Z sched coins fuel zState
        (tblPi, updateSlot tblF ⟨k, hk⟩ fK) tok (if useExt then extOut else localOut) =
      runAsyncLoop F (hybridSessionEnv m k π F Z N) sched coins fuel
        (zState, tblPi, tblF, tok, localOut, useExt, fuel) fK
        { budget := tok.budget, pending := [], activeParty := apExt } extOut
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, zState, tblPi, tblF, fK, tok, apExt, localOut, extOut, useExt => by
      let lastOut := if useExt then extOut else localOut
      change
        runAsyncLoop (hybridMultiSession m k π F) Z sched coins (fuel + 1) zState
          (tblPi, updateSlot tblF ⟨k, hk⟩ fK) tok lastOut =
        runAsyncLoop F (hybridSessionEnv m k π F Z N) sched coins (fuel + 1)
          (zState, tblPi, tblF, tok, localOut, useExt, fuel + 1) fK
          { budget := tok.budget, pending := [], activeParty := apExt } extOut
      rw [runAsyncLoop, runAsyncLoop]
      have hNext :
          (hybridSessionEnv m k π F Z N).next
            (zState, tblPi, tblF, tok, localOut, useExt, fuel + 1) coins sched extOut =
          let (zState1, optNewMsg) := Z.next zState coins sched lastOut
          let tok1 := tok.enqueueOpt optNewMsg
          let (tok2, optDelivered) := tok1.deliver sched (fuel + 1)
          let tok3 := tok2.decBudget
          match optDelivered with
          | none => ((zState1, tblPi, tblF, tok3, none, false, (fuel + 1) - 1), none)
          | some msg =>
              if h : msg.sid < m then
                if msg.sid = k then
                  ((zState1, tblPi, tblF, tok3, none, true, (fuel + 1) - 1), some msg)
                else if msg.sid < k then
                  let idx : Fin m := ⟨msg.sid, h⟩
                  let (s', optOut) := π.step (tblPi idx) coins sched tok2.budget msg
                  ((zState1, updateSlot tblPi idx s', tblF, tok3, optOut, false, (fuel + 1) - 1), none)
                else
                  let idx : Fin m := ⟨msg.sid, h⟩
                  let (s', optOut) := F.step (tblF idx) coins sched tok2.budget msg
                  ((zState1, tblPi, updateSlot tblF idx s', tok3, optOut, false, (fuel + 1) - 1), none)
              else
                ((zState1, tblPi, tblF, tok3, none, false, (fuel + 1) - 1), none) := rfl
      rw [hNext]
      dsimp only
      simp only [Nat.add_sub_cancel]
      have hbud :
          ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).1.budget =
          tok.budget := by
        unfold ActivationToken.deliver ActivationToken.enqueueOpt ActivationToken.enqueue
        cases (Z.next zState coins sched lastOut).2 <;> cases tok.pending <;> rfl
      cases hdel : ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).2 with
      | none =>
          dsimp only
          have hD := ActivationToken.deliver_empty_enqueueOpt tok.budget apExt
            (none : Option (AsyncMsg EnvIn)) sched (fuel + 1)
          dsimp only at hD
          rw [hD]
          dsimp only
          have ih := runAsyncLoop_hybrid_eq_F m k hk π F Z sched coins N fuel
            (Z.next zState coins sched lastOut).1 tblPi tblF fK
            ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).1.decBudget
            none none none false
          simpa only [ActivationToken.decBudget, hbud] using ih
      | some msg =>
          dsimp only
          have hStepDef :
              (hybridMultiSession m k π F).step (tblPi, updateSlot tblF ⟨k, hk⟩ fK) coins sched
                ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).1.budget msg =
              if h : msg.sid < m then
                let idx : Fin m := ⟨msg.sid, h⟩
                if msg.sid < k then
                  let (s', optOut) := π.step (tblPi idx) coins sched tok.budget msg
                  ((updateSlot tblPi idx s', updateSlot tblF ⟨k, hk⟩ fK), optOut)
                else
                  let (s', optOut) := F.step (updateSlot tblF ⟨k, hk⟩ fK idx) coins sched tok.budget msg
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
              simp only [heq, hnotlt, ↓reduceIte]
              have hD := ActivationToken.deliver_empty_enqueueOpt tok.budget apExt (some msg) sched (fuel + 1)
              dsimp only at hD
              rw [hD]
              dsimp only
              have hread : updateSlot tblF ⟨k, hk⟩ fK ⟨k, hk⟩ = fK := by simp [updateSlot]
              have hupd :
                  updateSlot (updateSlot tblF ⟨k, hk⟩ fK) ⟨k, hk⟩
                    (F.step fK coins sched tok.budget msg).1 =
                  updateSlot tblF ⟨k, hk⟩ (F.step fK coins sched tok.budget msg).1 := by
                funext i; simp only [updateSlot]; split <;> rfl
              rw [hread, hupd]
              have ih := runAsyncLoop_hybrid_eq_F m k hk π F Z sched coins N fuel
                (Z.next zState coins sched lastOut).1 tblPi tblF
                (F.step fK coins sched tok.budget msg).1
                ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).1.decBudget
                (some msg.dst) none (F.step fK coins sched tok.budget msg).2 true
              simpa only [ActivationToken.decBudget, hbud] using ih
            · by_cases hltk : msg.sid < k
              · simp only [heq, hltk, ↓reduceIte]
                have hD := ActivationToken.deliver_empty_enqueueOpt tok.budget apExt
                  (none : Option (AsyncMsg EnvIn)) sched (fuel + 1)
                dsimp only at hD
                rw [hD]
                dsimp only
                have ih := runAsyncLoop_hybrid_eq_F m k hk π F Z sched coins N fuel
                  (Z.next zState coins sched lastOut).1
                  (updateSlot tblPi ⟨msg.sid, hm⟩
                    (π.step (tblPi ⟨msg.sid, hm⟩) coins sched tok.budget msg).1)
                  tblF fK
                  ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).1.decBudget
                  none
                  (π.step (tblPi ⟨msg.sid, hm⟩) coins sched tok.budget msg).2
                  none false
                simpa only [ActivationToken.decBudget, hbud] using ih
              · simp only [heq, hltk, ↓reduceIte]
                have hD := ActivationToken.deliver_empty_enqueueOpt tok.budget apExt
                  (none : Option (AsyncMsg EnvIn)) sched (fuel + 1)
                dsimp only at hD
                rw [hD]
                dsimp only
                have hne : (⟨msg.sid, hm⟩ : Fin m) ≠ ⟨k, hk⟩ := fun h => heq (congrArg Fin.val h)
                have hread : updateSlot tblF ⟨k, hk⟩ fK ⟨msg.sid, hm⟩ = tblF ⟨msg.sid, hm⟩ := by
                  simp [updateSlot, hne]
                have hswap :
                    updateSlot (updateSlot tblF ⟨k, hk⟩ fK) ⟨msg.sid, hm⟩
                      (F.step (tblF ⟨msg.sid, hm⟩) coins sched tok.budget msg).1 =
                    updateSlot (updateSlot tblF ⟨msg.sid, hm⟩
                      (F.step (tblF ⟨msg.sid, hm⟩) coins sched tok.budget msg).1)
                      ⟨k, hk⟩ fK := by
                  funext i
                  simp only [updateSlot]
                  by_cases hi1 : i = ⟨msg.sid, hm⟩
                  · subst hi1; simp [hne]
                  · by_cases hi2 : i = ⟨k, hk⟩
                    · subst hi2; simp [Ne.symm hne]
                    · simp [hi1, hi2]
                rw [hread, hswap]
                have ih := runAsyncLoop_hybrid_eq_F m k hk π F Z sched coins N fuel
                  (Z.next zState coins sched lastOut).1 tblPi
                  (updateSlot tblF ⟨msg.sid, hm⟩
                    (F.step (tblF ⟨msg.sid, hm⟩) coins sched tok.budget msg).1)
                  fK
                  ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).1.decBudget
                  none
                  (F.step (tblF ⟨msg.sid, hm⟩) coins sched tok.budget msg).2
                  none false
                simpa only [ActivationToken.decBudget, hbud] using ih
          · simp only [hm, ↓reduceDIte]
            have hD := ActivationToken.deliver_empty_enqueueOpt tok.budget apExt
              (none : Option (AsyncMsg EnvIn)) sched (fuel + 1)
            dsimp only at hD
            rw [hD]
            dsimp only
            have ih := runAsyncLoop_hybrid_eq_F m k hk π F Z sched coins N fuel
              (Z.next zState coins sched lastOut).1 tblPi tblF fK
              ((tok.enqueueOpt (Z.next zState coins sched lastOut).2).deliver sched (fuel + 1)).1.decBudget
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

/-- **Theorem 5 (`async_uc_multi_session_hybrid`):**
    `m`-Session Concurrent Hybrid Composition Theorem:
    If single-session protocol `π` UC-realizes `F` via `Sim` with loss `ε`, then `m`
    concurrent sessions `multiSession m π` are indistinguishable from `m` concurrent ideal
    sessions `multiSession m (AsyncComp Sim F)` with exact loss `m · ε`! -/
theorem async_uc_multi_session_hybrid {EnvIn EnvOut FIn FOut : Type}
    (m : Nat)
    {π : AsyncMachine EnvIn EnvOut}
    {F : AsyncMachine FIn FOut}
    {Sim : AsyncAdapter EnvIn EnvOut FIn FOut}
    {ε : NonNegRat}
    (h : AsyncUC_Realizes π F Sim ε) :
    ∀ (Z : AsyncEnv EnvIn EnvOut) (sched : Sched) (N coinBits : Nat),
      distAdv
        (runAsync (multiSession m π) Z sched N)
        (runAsync (multiSessionMachine m Sim F) Z sched N)
        coinBits ≤ (NonNegRat.ofNat m).mul ε := by
  intro Z sched N coinBits
  let Ideal := AsyncComp Sim F
  -- Prove by induction on `k ≤ m` that `distAdv (hybrid k) (hybrid 0) ≤ k * ε`
  have hInd : ∀ k : Nat, k ≤ m →
      distAdv
        (runAsync (hybridMultiSession m k π Ideal) Z sched N)
        (runAsync (hybridMultiSession m 0 π Ideal) Z sched N)
        coinBits ≤ (NonNegRat.ofNat k).mul ε := by
    intro k
    induction k with
    | zero =>
        intro _
        exact NonNegRat.le_trans (distAdv_self _ _) (NonNegRat.zero_le _)
    | succ j ih =>
        intro hjm
        have hjlt : j < m := Nat.lt_of_succ_le hjm
        have hjle : j ≤ m := Nat.le_of_lt hjlt
        have hTri := distAdv_triangle
          (runAsync (hybridMultiSession m (j + 1) π Ideal) Z sched N)
          (runAsync (hybridMultiSession m j π Ideal) Z sched N)
          (runAsync (hybridMultiSession m 0 π Ideal) Z sched N)
          coinBits
        -- Step `j + 1` vs `j` equals single-session `π` vs `Ideal` under `hybridSessionEnv`
        have hStepEq :
            distAdv
              (runAsync (hybridMultiSession m (j + 1) π Ideal) Z sched N)
              (runAsync (hybridMultiSession m j π Ideal) Z sched N)
              coinBits =
            distAdv
              (runAsync π (hybridSessionEnv m j π Ideal Z N) sched N)
              (runAsync Ideal (hybridSessionEnv m j π Ideal Z N) sched N)
              coinBits := by
          apply distAdv_congr coinBits
          · intro coins
            have hinit : updateSlot (fun _ : Fin m => π.init) ⟨j, hjlt⟩ π.init =
                         (fun _ : Fin m => π.init) := by
              funext i; simp only [updateSlot]; split <;> rfl
            have hrun := runAsyncLoop_hybrid_succ_eq_pi m j hjlt π Ideal Z sched coins N
              N Z.init (fun _ => π.init) (fun _ => Ideal.init) π.init
              (ActivationToken.init N) none none none false
            simpa only [runAsync, hybridMultiSession, hybridSessionEnv, ActivationToken.init, hinit] using hrun
          · intro coins
            have hinit : updateSlot (fun _ : Fin m => Ideal.init) ⟨j, hjlt⟩ Ideal.init =
                         (fun _ : Fin m => Ideal.init) := by
              funext i; simp only [updateSlot]; split <;> rfl
            have hrun := runAsyncLoop_hybrid_eq_F m j hjlt π Ideal Z sched coins N
              N Z.init (fun _ => π.init) (fun _ => Ideal.init) Ideal.init
              (ActivationToken.init N) none none none false
            simpa only [runAsync, hybridMultiSession, hybridSessionEnv, ActivationToken.init, hinit] using hrun
        have hStep :
            distAdv
              (runAsync (hybridMultiSession m (j + 1) π Ideal) Z sched N)
              (runAsync (hybridMultiSession m j π Ideal) Z sched N)
              coinBits ≤ ε := by
          rw [hStepEq]
          exact h (hybridSessionEnv m j π Ideal Z N) sched N coinBits
        have hSum :
            distAdv
              (runAsync (hybridMultiSession m (j + 1) π Ideal) Z sched N)
              (runAsync (hybridMultiSession m 0 π Ideal) Z sched N)
              coinBits ≤ ε.add ((NonNegRat.ofNat j).mul ε) :=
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
  have hEndEq :
      distAdv
        (runAsync (multiSession m π) Z sched N)
        (runAsync (multiSessionMachine m Sim F) Z sched N)
        coinBits =
      distAdv
        (runAsync (hybridMultiSession m m π Ideal) Z sched N)
        (runAsync (hybridMultiSession m 0 π Ideal) Z sched N)
        coinBits := by
    apply distAdv_congr coinBits
    · intro coins
      exact (runAsyncLoop_hybrid_full m π Ideal Z sched coins N Z.init
        (fun _ => π.init) (fun _ => Ideal.init) (ActivationToken.init N) none).symm
    · intro coins
      exact (runAsyncLoop_hybrid_zero m π Ideal Z sched coins N Z.init
        (fun _ => π.init) (fun _ => Ideal.init) (ActivationToken.init N) none).symm
  rw [hEndEq]
  exact hFull

end ProofOven.Kernel.AsyncUC
