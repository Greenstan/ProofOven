# Flaw Note: Two-Round Multi-Signatures Proof Gap & Attacks (Drijvers et al., IEEE S&P 2019)

- **Catalog ID:** `flaw_multisig_drijvers_2019`
- **Title:** *On the Security of Two-Round Multi-Signatures*
- **Authors:** Manu Drijvers, Kasra Edalatnejad, Bryan Ford, Eike Kiltz, Julian Loss, Gregory Neven, Igors Stepanovs
- **Year / Venue:** 2019, *IEEE Symposium on Security and Privacy (S&P 2019)*, pp. 1084–1101
- **Verifiable References:** `DOI:10.1109/SP.2019.00050`; `ePrint:2018/417`
- **Status:** `BROKEN` (combines `FLAWED-PROOF` in published schemes and concrete sub-exponential `BROKEN` attack)
- **Taxonomy Classes:** Class 7 (Random-oracle programming or rewinding error), Class 2 (Model gap: concurrency in signing sessions), Class 5 (Reduction that doesn't simulate the game)

## Object & Formal Definition
Two-round Schnorr-based multi-signature schemes (BCJ 2008, CoSi 2016, MWLD 2018, original 2-round MuSig 2018) allow `n` cosigners to jointly produce a single Schnorr-like signature `(R, s)` in two communication rounds:
- Round 1: Each signer `i` commits to `R_i = g^{r_i}` (sent in clear, without a preliminary hash commitment round).
- Round 2: Aggregate `R = prod R_i`, compute challenge `c = H(apk, R, m)`, and each signer responds `s_i = r_i + c * a_i * sk_i`.

## Security Notion & Model
- **Notion:** EUF-CMA (existential unforgeability under chosen-message attacks) in the plain public-key / key-aggregation model with **concurrent** signing sessions.
- **Model:** Computational PPT adversary in the Random Oracle Model (ROM), controlling all signers except one honest signer, opening `q_s` concurrent signing sessions.

## Assumptions & Parameters
- Discrete Logarithm (DL) or One-More Discrete Logarithm (OMDL) in a prime-order cyclic group `G` of order `q`.

## Proof Technique & Claimed Bound
- **Original proofs (BCJ, CoSi, MuSig v1):** Attempted to use the Bellare–Neven General Forking Lemma to rewind the adversary on the forgery hash query while simulating the honest signer's concurrent signing oracle by programming `H(apk, R, m)` during Round 2.
- **Drijvers et al. (IEEE S&P 2019):**
  1. Showed every existing 2-round Schnorr multi-signature proof was flawed.
  2. Proved an impossibility result for standard algebraic reductions from DL/OMDL.
  3. Exhibited a concrete **sub-exponential forgery attack** using Wagner's generalized birthday (`k`-sum) algorithm over concurrent signing sessions (later improved to polynomial-time by Benhamouda et al. via ROS, `flaw_ros_benhamouda_2021`).
  4. Proposed the provably secure 2-round variant `mBCJ` (and later MuSig2 added multiple nonces per round).

## Flaw Analysis

### 1. Exact Step That Failed
In simulating the honest signer without `sk_1`, the reduction had to program the random oracle `H(apk, R, m)` *after* receiving the adversary's Round-1 commitments `{R_j}` in order to simulate the Schnorr transcript `(R_1, c, s_1)` using HVZK simulation. Two fatal errors occurred:
1. When the adversary already queried `H(apk, R, m)` *before* Round 2 (e.g., because `R_1` was sent in Round 1 and the adversary could freely choose `R_2, ..., R_n` to compute `R = prod R_i` and query `H` before sending them), programming `H` failed with high probability (programming collision!).
2. Even worse, when the reduction rewound the adversary for the Forking Lemma, concurrent signing sessions opened *after* the fork point changed their aggregate nonces/challenges, making it impossible to answer open Round-2 queries consistently without solving the discrete log — breaking simulation soundness.

### 2. Why Reviewers Missed It
Reviewers were accustomed to single-signer Schnorr and 3-round multi-signatures (where Round 1 commits to `t_i = H'(R_i)` so the adversary cannot adaptively choose `R_j` after seeing `R_1` without already knowing `R_j`). Dropping the commitment round looked like a minor optimization, and the subtle interaction between rewinding, adaptive RO queries, and concurrent session state was glossed over in the Forking Lemma invocation.

### 3. ProofOven Check (Existing vs. Planned)
- **Existing:** ProofOven's `CoreV3` does not yet have a Forking Lemma or stateful RO-programming rule, so it must fail closed (`UNSUPPORTED` / `NO-PROOF`) rather than rubber-stamping a claimed `by forking` step (previously, Spec 15/16 showed unchecked tactics could falsely certify).
- **Planned (Wave W1 — Trust Base & Wave W2 — Verdicts):**
  1. **Typed RO-programming & rewinding kernel rules:** Any RO programming step `program H(x) := y` must discharge a freshness/collision side condition bounding `Pr[x in dom(H)]` given adversary query ordering, accounting for values already sent to the adversary (like `R_1`).
  2. **Stateful-oracle concurrency tracking:** A rewinding/forking rule must verify that simulated signing oracles do not depend on un-forkable concurrent state or previously revealed Round-1 commitments.
  3. Validated by Oracles **O2** (small-instance concurrent attack / RO collision check), **O8** (Lean soundness of ROM/forking rules), and **O10**.

### 4. Minimal ProofOven Test Case Design (Phase C)
- **Corpus Category:** Category C (Structural perturbation: 2-round multi-sig) & Category E (Proof perturbation: ignored RO programming collision).
- **Minimal `.oven` design:** Define a 2-round Schnorr multi-signature `TwoRoundMultiSig` where Round 1 reveals `R_1 = g^{r_1}` in the clear and Round 2 computes `c = H(apk, R_1 * R_2, m)`. Attempt a proof that programs `H(apk, R_1 * R_2, m)` in Round 2 without bounding the event that the adversary queried `H` on `(apk, R_1 * R_2, m)` after observing `R_1`.
- **Expected Verdicts:**
  - Flawed reduction proof: `NO-PROOF` (kernel rejects RO programming step because `R_1` is already in adversary's view before `R_2` is fixed, so `Pr[x in dom(H)]` is not bounded by `q_H / |G|`).
  - Concrete concurrent ROS/`k`-sum forgery test (for small `q`): `BURNT` (replayed forgery witness).
- **Label Provenance (§7.1):** Literature (O10: Drijvers et al. 2019; Benhamouda et al. 2021) + Hand proof / O2 small-group verification.
