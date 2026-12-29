# S29: Blanchet (IEEE TDSC 2008 / ePrint 2005/401) — CryptoVerif

## Reference
- **Author:** Bruno Blanchet
- **Title:** A Computationally Sound Mechanized Prover for Security Protocols
- **Venue / Year:** *IEEE Transactions on Dependable and Secure Computing* (TDSC), Vol. 5, No. 4, pp. 193–207, Oct–Dec 2008 (precursor: IEEE S&P 2006; IACR ePrint 2005/401)
- **Verifiable Identifiers:** `DOI:10.1109/TDSC.2007.1005`; `ePrint:2005/401`

## Object & Formal Definition
- **Object:** **CryptoVerif**, an automated (and interactively guidable) mechanized prover that verifies **cryptographic protocols directly in the computational model** without relying on symbolic-to-computational soundness theorems.
- **Input Language:** A probabilistic polynomial-time **applied pi-calculus** dialect with bounded polynomial replications (`! i <= N`) and arrays storing session state.

## Security Notion & Model
- **Notions:**
  - **Secrecy** (real-or-random indistinguishability of session keys, forward secrecy).
  - **Correspondence assertions** (authentication, injective agreement).
  - **Observational / game equivalence** between two protocol games.
- **Model:** **Computational model** (standard model and ROM; bitstrings, PPT adversaries, concrete probability bounds).

## Assumptions & Parameters
- **Primitive Assumptions:** Defined as **computational game equivalences** (`equiv`) with parameterized advantage functions (e.g., IND-CPA, INT-CTXT, UF-CMA / SUF-CMA, DDH / Gap-DH, PRF, ROM).
- **Parameters:** Replication bounds $N_1, N_2, \dots$ (number of sessions/queries), bit-lengths of nonces/keys, and primitive advantage symbols.

## Proof Technique
- **Automated sequences of game transformations:** Starting from the protocol game $G_0$, CryptoVerif applies soundness-proved transformations (`crypto` applying an `equiv` assumption, `simplify`, `remove_assign`, `SArename`, `move`, `merge_arrays`, `expand`) to derive $G_0 \approx G_1 \approx \dots \approx G_n$ where the security property holds syntactically in $G_n$.
- **Exact probability accounting:** Automatically accumulates every transformation's collision term (e.g., nonce collision $N^2 / 2|{\text{nonce}}|$) and cryptographic advantage term, reporting `Proved ... up to probability P`.

## Claimed Bound & Tightness
- Automatically computes and prints concrete algebraic probability bounds as functions of session counts $N_i$ and primitive advantages; has verified major real-world protocols including **TLS 1.3**, **WireGuard**, **HPKE**, and **Signal PQXDH** (`S38`).

## Status & Why the Proof Is Good
- **Status:** `STANDING` (battle-tested reference tool for automated computational protocol verification; soundness of core calculus and transformations proved on paper in TDSC 2008 and subsequent journal papers).
- **Why it is a model standing reference:**
  1. **Direct computational automation:** Bridges the gap between symbolic push-button tools (ProVerif/Tamarin) and interactive game-hopping provers (EasyCrypt).
  2. **Honest failure reporting:** Reports `Could not prove` (never false-safe) when its game-transformation search cannot close a goal.
  3. **Explicit collision/session tracking:** Never drops birthday/nonce-collision terms or session-count multipliers.

## Modelling Target for ProofOven
- **Engine Layer (§5.4 & §1.1):** Reference computational cross-check engine on its automatic fragment; `Proved ... up to probability P` $\to$ `PROVED` with bound `P`, `Could not prove` $\to$ `UNKNOWN(NO-PROOF)`.
- **Corpus Category G:** Benchmarks shared with ProofOven (Cramer–Shoup, EtM, signed DH, PQXDH slice `S38`) for O4 differential validation.
