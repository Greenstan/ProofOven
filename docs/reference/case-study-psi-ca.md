# Case Study: Multi-Round PSI-CA Proof Audit

This case study demonstrates why ProofOven enforces its **Model Adequacy Checker (Gates 1–6)**, **Bound Algebra**, and **Lean 4 Certifying Core** on stateful multi-party cryptographic protocols — using **Multi-Round Private Set Intersection Cardinality (PSI-CA)** as a concrete example.

---

## 1. The Protocol Setting

In a standard **single-round PSI-CA** protocol (e.g., De Cristofaro et al. 2012), a Server `S` holds a private set `Y` and a Client `C` holds a private set `X`; at the end of the execution, `C` learns only the intersection cardinality `|X inter Y|` (plus allowed size leakage `(|Y|, |X|)`).

In **multi-round reactive PSI-CA**, `S` commits once to a persistent database `Y` and answers up to `delta` adaptive client queries `X_1, ..., X_delta` using threshold homomorphic encryption (e.g., 2-of-2 Threshold Exponential ElGamal) paired with zero-knowledge proofs (`SigmaBullets`) and a Random Oracle `H`:

```oven
functionality F_MultiRound_PSI_CA(delta: Nat):
  parties: S, C
  state:   server_set = empty_set, round_idx = 0
  leakage: round_sizes: (Nat, Nat)

  on input(S, InitSet(Y)):
    server_set = Y
    leak(round_sizes = (|Y|, 0))

  on input(C, QueryRound(X_r)) when round_idx < delta:
    round_idx = round_idx + 1
    card_r = |X_r inter server_set|
    leak(round_sizes = (|server_set|, |X_r|))
    deliver(C, RoundCard(round_idx, card_r))
```

---

## 2. Five Classic Proof Bugs in Multi-Round PSI-CA Audits

Paper-and-pencil proofs of multi-round maliciously secure PSI-CA routinely suffer from five mechanical flaws that standard peer review can miss:

1. **Single-Round Stateful Collapse (`E_ADEQ_STATEFUL_COLLAPSE`):**
   Defining a stateful, reactive `delta`-round ideal functionality `F_MultiRound_PSI_CA` with persistent state `(server_set, round_idx)`, but only writing a **single-round stateless IND game** in the security appendix and hand-waving `"by repeating delta times"`. Single-round IND games miss adaptive cross-round state manipulation, replay across rounds, and fail to prove **joint** privacy + correctness + input independence.
2. **Invalid "1/4 Guessing" Reductions (`E_REDUCTION_FALSIFIED`):**
   A reduction `B` guesses two challenge bits `u, v <-$ {0, 1}` and *always* continues invoking the adversary `A`, then claims `Adv(B) = (1/4) * Adv(A)`. On the `3/4` of runs where the guess is wrong, `A` still receives a malformed ciphertext and outputs a bit with arbitrary bias — the wrong-guess terms do **not** cancel in `Pr[B = 1 | b = 1] - Pr[B = 1 | b = 0]`.
3. **Protocol-to-Experiment Drift (`E_ADEQ_PROTOCOL_IDENTITY_MISMATCH`):**
   Hand-copying a simplified toy protocol into the proof appendix that silently drops `verify ZKP.verify(...)`, drops the round counter check `verify r == last_round + 1`, or omits the Random Oracle weights `H(r, C_r)` present in the real protocol.
4. **Dropped Advantage Terms (`E_LEAN_BOUND_MISMATCH`):**
   Invoking IND-CPA / DDH re-randomization inside the hybrid proof across `delta` rounds, yet writing only `delta * Adv(Soundness)` in the final theorem statement — silently dropping the `delta * Adv(DDH)` and RO collision terms.
5. **Under-Specified ZKP Capability (`E_ADEQ_WEAK_PRIMITIVE`):**
   Requiring only plain `Soundness` in the protocol definition, even though the malicious-client simulator `Sim_C` must call `ZKP.extract(pi_C)` to extract `X_r` and submit it to `F_MultiRound_PSI_CA` (which strictly requires **`KnowledgeSoundness`**).

---

## 3. How ProofOven Catches Every Bug Automatically

| Bug Class | Layer That Catches It | ProofOven Diagnostic & Verdict |
| :--- | :--- | :--- |
| Single-round IND shortcut for reactive `F` | Layer 1 — Model Adequacy Gate 1 | **`E_ADEQ_STATEFUL_COLLAPSE`** (`◔ UNDERBAKED`) — forces multi-round real-vs-ideal simulation `Real(Pi, A) ~=_eps Ideal(F, Sim(A))` |
| Toy experiment omitting `zkpVfy` / `H(r, C_r)` | Layer 1 — Model Adequacy Gate 2 | **`E_ADEQ_PROTOCOL_IDENTITY_MISMATCH`** (`◔ UNDERBAKED`) — enforces identical `BLAKE3(TypedIR)` between `Pi` and `Real(Pi)` |
| `Sim_C` calling `Extract` with plain `Soundness` | Layer 1 — Model Adequacy Gate 3 | **`E_ADEQ_WEAK_PRIMITIVE`** (`◔ UNDERBAKED`) — requires `requires ZKP.KnowledgeSoundness` by type |
| Broken `1/4` guessing reduction | Layer 2 — `ReductionFalsifier` | **`E_REDUCTION_FALSIFIED`** (`🔥 BURNT`) — emits concrete biased adversary counterexample disproving `(1/4) * Adv(A)` |
| Dropped `delta * Adv(DDH)` term | Layer 2/3 — Bound Algebra & Lean 4 Core | **`E_LEAN_BOUND_MISMATCH`** (`🔥 BURNT`) — tracks every hop loss `eps_i` via triangle inequality and `delta`-round hybrid lifting |
| Replay across rounds when counter check omitted | Layer 2 — Bounded SMT (`--pillar proto`) | **`E_PROTO_REPLAY_FOUND`** (`🔥 BURNT`) — emits re-executed `.oventrace.jsonl` replay witness |

---

## 4. Auditing & Baking a Clean Multi-Round PSI-CA Proof

Once every issue is repaired (using `game H2 = H1 with:` diffs, `requires ZKP.KnowledgeSoundness, ZKP.HVZK`, explicit `verify r == last_round + 1`, and the full bound `delta * Adv(DDH(G)) + 2 * Adv(DLOG(G)) + (q_H + delta)^2 / 2^lambda`):

```bash
oven roast psi_ca.oven --seed 0xC0FFEE
oven attack psi_ca.oven --pillar proto
oven bake psi_ca.oven --level L3 --target-bits 128
oven cook psi_ca.oven --to latex --strict-camera-ready --out tex/
```

See [03 — Protocols & Scenarios](../guide/03-protocols-and-scenarios.md) and [05 — Security Proofs & Baking](../guide/05-proofs-and-baking.md) for the complete `.oven` specification and theorem proof.

## Further Reading

- [De Cristofaro, Gasti & Tsudik — Fast and Private Computation of Cardinality of Set Intersection and Union (ePrint 2012/210)](https://eprint.iacr.org/2012/210)
- [Canetti — Universally Composable Security (Reactive Functionalities, ePrint 2000/067)](https://eprint.iacr.org/2000/067)
- [Lindell — How To Simulate It: A Tutorial on the Simulation Proof Technique (ePrint 2016/046)](https://eprint.iacr.org/2016/046)
- [Bünz et al. — Bulletproofs (ePrint 2017/1066)](https://eprint.iacr.org/2017/1066)
