# S28: Barthe–Grégoire–Heraud–Zanella-Béguelin (CRYPTO 2011) — EasyCrypt

## Reference
- **Authors:** Gilles Barthe, Benjamin Grégoire, Sylvain Heraud, Santiago Zanella-Béguelin
- **Title:** Computer-Aided Security Proofs for the Working Cryptographer
- **Venue / Year:** *Advances in Cryptology – CRYPTO 2011*, LNCS Vol. 6841, pp. 71–90, Springer, 2011
- **Verifiable Identifier:** `DOI:10.1007/978-3-642-22792-9_5`

## Object & Formal Definition
- **Object:** **EasyCrypt**, an interactive proof assistant dedicated to machine-checked, code-based game-playing cryptographic proofs—building on CertiCrypt's pRHL (`S27`) while coupling it with automated SMT solvers (via Why3: Z3, CVC5, Alt-Ergo) to make complex real-world proofs tractable.
- **Demonstrated Proofs:** Hashed ElGamal IND-CPA/CCA, Cramer–Shoup IND-CCA2 (`S16`), and (in subsequent ecosystem work) OAEP, SHA-3/sponge indifferentiability, XMSS/SPHINCS+, Dilithium (`S40`), and ML-KEM (`S25`).

## Security Notion & Model
- **Notion:** Computational game-based security (indistinguishability, unforgeability, indifferentiability, probabilistic correctness) over a typed imperative probabilistic module language (`pWhile` with abstract adversary modules).
- **Model:** Computational (standard model, ROM, Ideal Cipher Model, and extensions to QROM / expectation logic).

## Assumptions & Parameters
- **Trusted Computing Base (TCB):** EasyCrypt's OCaml implementation of pRHL/HL/pHL rules and ambient higher-order logic, Why3 translation layer, and external SMT solvers (Z3/Alt-Ergo/CVC5), plus user-stated axioms/assumptions. (Trades CertiCrypt's tiny Coq kernel for dramatically higher proof productivity.)

## Proof Technique
- **Four-logic architecture:**
  1. **Ambient HOL** for mathematical types (groups, rings, distributions, probability inequalities).
  2. **Hoare Logic (HL)** for deterministic/relational invariants.
  3. **Probabilistic Hoare Logic (pHL)** for bounding single-game event probabilities (e.g., $\Pr[G : \mathsf{bad}] \le q^2/2^n$).
  4. **Probabilistic Relational Hoare Logic (pRHL)** for proving exact equivalence and `byequiv` up-to-bad hops between adjacent games, discharging verification conditions automatically via SMT solvers.

## Claimed Bound & Tightness
- Outputs exact, concrete security bounds checked down to every query count, module memory footprint, and losslessness (termination) side condition; any `admit` or `axiom` is explicitly tracked.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (the premier interactive proof assistant for computational cryptography, trusted for NIST PQC proofs of ML-KEM `S25`, Dilithium `S40`, and SPHINCS+).
- **Why it is a model standing reference:**
  1. **Explicit memory-separation & losslessness checks:** Prevents hidden state sharing between adversaries and games and catches non-terminating reduction loops (recall `S40`).
  2. **Clean `admit` / `axiom` hygiene:** A proof is only complete when zero `admit`/`admitted` and only catalogued axioms remain (directly informing ProofOven's §1.1 status table!).
  3. **High-assurance real-world scale:** Scales from textbook schemes to FIPS-standardized post-quantum schemes.

## Modelling Target for ProofOven
- **Engine Layer (§5.4):** EasyCrypt is ProofOven's interactive reference cross-check target for computational proofs (`export` to EasyCrypt, never a push-button default).
- **Verdict Mapping (§1.1):** File checks with zero `admit`/`admitted`/unlisted `axiom` $\to$ `PROVED`; otherwise `ADMITTED(listed)` or `NO-PROOF`.
