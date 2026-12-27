# 03 — Protocols & Scenarios

ProofOven models interactive multi-party cryptography using three cleanly separated constructs:
1. **`functionality`** — The ideal stateful reactive specification `F` (what the protocol *should* compute and what it is allowed to leak).
2. **`protocol`** — The concrete multi-party implementation `Pi` (manual rounds, loop-driven rounds, or reactive `on` handlers).
3. **`scenario`** — Reproducible execution harnesses mixing exact inputs, seeded random draws, constrained sets, algorithmic generators, pinned coin tapes, and adversarial injections.

---

## 1. Ideal Functionalities (`functionality`)

An ideal functionality declares its `parties`, persistent `state`, allowed `leakage`, and reactive `on input(...)` handlers:

```oven
functionality F_I_PSI_CA(delta: Nat):
  parties: S, L
  state:   gamma = empty_set, round_idx = 0
  leakage: round_sizes: (Nat, Nat)

  on input(S, InitSet(Y)):
    gamma = Y
    leak(round_sizes = (|Y|, 0))

  on input(L, RoundUpdate(X_r)) when round_idx < delta:
    round_idx = round_idx + 1
    card_r = |X_r inter gamma|
    leak(round_sizes = (|gamma|, |X_r|))
    deliver(L, RoundCard(round_idx, card_r))
```

Because `F_I_PSI_CA` maintains persistent state (`gamma`, `round_idx`) across repeated `RoundUpdate` calls, ProofOven's Model Adequacy Gate automatically recognizes it as a **reactive stateful functionality** and refuses single-round IND shortcuts (see [05 — Security Proofs & Baking](05-proofs-and-baking.md)).

---

## 2. Manual vs. Loop-Driven Multi-Round Protocols

Both styles compile to the exact same canonical `ProtoIR`:

### Style A: Manual Round-by-Round (`round 1:`, `round 2:`, `round 3:`)

Ideal for 2–4 round protocols such as Schnorr identification, OT, AKE handshakes, and FROST signing:

```oven
protocol SchnorrID(G: PrimeOrderGroup(lambda))
  threat malicious static (1-of-2, PPT)
:
  round 1:
    P: r <-$ Z_q
       A = g^r
       log("P.commit", A)
    P -> V: A

  round 2:
    V: c <-$ Z_q
       log("V.challenge", c)
    V -> P: c

  round 3:
    P: z = r + c * sk
    P -> V: z
    V: verify g^z == A * pk^c else abort("bad_schnorr_response")
       output true
```

### Style B: Loop-Driven Multi-Round (`round r in 1..=delta:`) & Reactive `on` Handlers

Ideal for parameterized `delta`-round reactive protocols or data-dependent stopping conditions:

```oven
protocol AdaptiveProto(delta: Nat, max_err: Real)
  oracles H: ROM("adaptive/h")
:
  state: last_round = 0, converged = false, err = 1.0

  round r in 1..=delta:
    L: q_r = H(r || state_l)
    L -> S: (r, q_r)
    S: verify r == last_round + 1 else abort("replay")
       last_round = r
       resp_r = S_step(q_r)
    S -> L: (r, resp_r)

  // Data-dependent Turing-complete loop also supported
  while not converged and err > max_err:
    L -> S: refine_req()
    S -> L: refine_resp()
```

You can also define event-driven reactive protocol handlers directly using `on recv(chan, pat)`, `on input(party, pat)`, `on corrupt(party)`, and `on heal(party)`.

### Inline Message Arrows (`A -> B: expr`)

`L -> S: (r, C_r, pi_L)` is clean syntactic sugar for sending a typed message from party `L` to party `S` over the declared channel, automatically recording it in both parties' `PartyView` transcripts and the time-travel trace stream.

---

## 3. Direct Calls, `PartyView` Logging & `print` / `log` / `assert`

Every `protocol` is directly callable as an expression—passing per-party inputs by name:

```oven
res = SchnorrID(P.sk = sk, V.pk = pk)
assert(res.V.output == true, "honest Schnorr must accept")

// Inspect complete per-party views (inputs, outputs, coins, messages, RO queries, state)
print("Verifier output =", res.V.output)
log(res.views.P, res.views.V)
```

- **`print(...)`** — Prints formatted values to the execution output / trace log.
- **`log(...)`** — Emits structured trace events (party inputs, outputs, coins, round transitions, `PartyView` snapshots) viewable in `oven roast` and `oven trace --tui`.
- **`assert(cond, "msg")`** — Runtime assertion checked during `oven roast`, `oven eval`, `oven sweep`, and `oven test`.

> **Proof Purity Guarantee:** `print`, `log`, and `bench` compile to zero-effect trace/profiling annotations and are **automatically stripped** during Lean 4 proof lowering (`oven bake`), so instrumenting your code for debugging never alters its mathematical semantics.

---

## 4. Concrete Primitives vs. Ideal Stubs (`stub` & `using`)

When prototyping or analyzing a protocol, you often want to run the **exact same protocol** once with a concrete primitive (like `SHA256` or `AES128`) and once with an idealized stub (like a lazy `RandomOracle` or `IdealPRF`). Declare a `stub` and swap implementations via `using`:

```oven
import std.hash.SHA256

stub H_ideal : Bits(*) -> Bits(256) as RandomOracle
stub F_ideal : (Bits(64), Bits(64)) -> Bits(64) as IdealPRF

// Run with concrete SHA256
res_real = I_PSI_CA_E(using H = SHA256)(
  S.InitSet     = { 0x01, 0x02, 0x03 },
  L.RoundUpdate = [ { 0x02, 0x99 } ]
)

// Swap to ideal lazy Random Oracle with zero edits to the protocol
res_stub = I_PSI_CA_E(using H = H_ideal)(
  S.InitSet     = { 0x01, 0x02, 0x03 },
  L.RoundUpdate = [ { 0x02, 0x99 } ]
)
```

You can also override stubs from the CLI without modifying source code:

```bash
oven roast ipsica_e.oven --using H=SHA256
oven roast ipsica_e.oven --using H=H_ideal
```

---

## 5. Rich `scenario` Blocks

A `scenario` defines a deterministic, reproducible execution setup for `oven roast`, `oven sweep`, `oven trace`, and `oven bake --level L1`. It supports five complementary input mechanisms:

1. **Exact values (`=`)** — Deterministic KATs and edge cases.
2. **Seeded random draws (`<-$`)** — Reproducible via `[seed = 0x...]`.
3. **Constrained random draws (`<-$ ... where ...`)** — Sample inputs satisfying structural predicates (e.g., fixed intersection size).
4. **Algorithmic input generators (`<- gen(r)` / `yield`)** — Compute structured or adversarial inputs across rounds.
5. **Pinned coin tapes (`Party.coins("label", round = r) = val`)** — Reproduce exact nonce collisions or specific random branches.

```oven
fn gen_growing_sets(r: Nat) -> Set(Elem):
  { SHA256(r || i) | i in 0..(r * 8) }

fn stream_inputs(n: Nat):
  for r in 1..=n:
    yield gen_growing_sets(r)

scenario "ipsica_replay_and_generator" for I_PSI_CA_E(ZKP = SigmaBullets.Default) [seed = 0xC0FFEE]:
  inputs:
    S.InitSet             = { 0x01, 0x02, 0x03 }               // 1. Exact set
    L.RoundUpdate[1]     <-$ uniform(Set(Elem, 8))             // 2. Seeded random
    L.RoundUpdate[2..=3] <-$ uniform(Set(Elem, 8))             // 3. Constrained random
                             where |L.RoundUpdate inter S.InitSet| == 2
    L.RoundUpdate[4]     <-  gen_growing_sets(4)               // 4. Algorithmic generator
    L.coins("zkp_nonce", round = 2) = 0x0000_0001              // 5. Pinned coin tape

  parties: L malicious(replay_r2), S semi-honest

  attack replay_r2:
    on msg(from = L, round = 2) as cap:
      forward cap
      inject cap into (to = S, round = 3)

  // Mix manual stepping and loop-driven stepping
  step round 1
  for r in 2..=4:
    step round r

  expect: no_nonce_reuse, abort_on_replay(S, round = 3)
```

Execute the scenario, sweep it across 10,000 seeds, or open the interactive time-travel debugger:

```bash
oven roast ipsica_e.oven --scenario ipsica_replay_and_generator
oven sweep ipsica_e.oven --runs 10000 --seed 0xC0FFEE
oven trace ipsica_e.oven --scenario ipsica_replay_and_generator --tui
```

Next: [04 — Zero-Knowledge Proofs & Contracts](04-zkp-and-contracts.md).
