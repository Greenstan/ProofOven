# S01: Goldwasser–Micali (1984) — Probabilistic Encryption

## Reference
- **Authors:** Shafi Goldwasser, Silvio Micali
- **Title:** Probabilistic Encryption
- **Venue / Year:** *Journal of Computer and System Sciences* (JCSS), Vol. 28, No. 2, pp. 270–299, 1984 (conference precursor: STOC 1982)
- **Verifiable Identifier:** `DOI:10.1016/0022-0000(84)90070-9`

## Object & Formal Definition
- **Object:** The Goldwasser–Micali (GM) probabilistic public-key encryption scheme, together with the foundational formal definitions of *semantic security* and *polynomial security* (now IND-CPA).
- **Construction:**
  - $\text{KeyGen}(1^\lambda)$: Sample two primes $p, q$, set $N = pq$, and pick a quadratic non-residue $x \in \mathbb{Z}_N^*$ with Jacobi symbol $\left(\frac{x}{N}\right) = +1$. Public key $\text{pk} = (N, x)$; secret key $\text{sk} = (p, q)$.
  - $\text{Enc}(\text{pk}, b)$ for a single bit $b \in \{0,1\}$: Sample $r \xleftarrow{\$} \mathbb{Z}_N^*$ and output $c = x^b r^2 \bmod N$. Multi-bit messages are encrypted bit-by-bit with fresh independent randomness per bit.
  - $\text{Dec}(\text{sk}, c)$: Using $p, q$, test whether $c$ is a quadratic residue modulo $N$; return $0$ if QR, $1$ if QNR.

## Security Notion & Model
- **Notion:** Semantic security (simulation-style secrecy of arbitrary functions $f(m)$ given auxiliary info $h(m)$) and its equivalence to polynomial security / indistinguishability of encryptions (IND-CPA).
- **Model:** Computational, standard model (non-uniform / uniform PPT adversaries, no random oracle).

## Assumptions & Parameters
- **Assumption:** Quadratic Residuosity Assumption (QRA) over $\mathbb{Z}_N^*$ for Blum/RSA-like composites $N = pq$: distinguishing random quadratic residues from random quadratic non-residues with Jacobi symbol $+1$ is hard for PPT algorithms.
- **Parameters:** Modulus bit-length $\log_2 N$ chosen to resist factoring (NFS); message bit-length $m$.

## Proof Technique
- **Equivalence proof:** Shows semantic security $\iff$ indistinguishability of ciphertexts (IND-CPA) via direct simulation/distinguisher transformations.
- **Scheme proof:** Direct single-bit reduction from QRA to bit-level IND-CPA (mapping challenge $y \in \mathbb{Z}_N^*$ with Jacobi symbol $+1$ to $c = y r^2 \bmod N$ via random self-reducibility of QR/QNR), followed by an $m$-step **hybrid argument** across the $m$ independently encrypted bits of an $m$-bit message.

## Claimed Bound & Tightness
- Single-bit IND-CPA advantage equals QRA distinguishing advantage (tight, factor 1).
- For $m$-bit messages, standard hybrid argument incurs a multiplicative factor $m$: $\text{Adv}_{\text{GM}}^{\text{IND-CPA}} \le m \cdot \text{Adv}_{\text{QRA}}$ (asymptotically polynomial; original paper is stated in asymptotic negligible-advantage terms).

## Status & Why the Proof Is Good
- **Status:** `STANDING` (no known flaw; universally cited as the founding paper of modern provable security).
- **Why it is a model standing proof:**
  1. **Explicit, sharp definitions:** First rigorous formulation of probabilistic encryption and semantic security, proving why deterministic public-key encryption cannot be semantically secure.
  2. **Clean separation of definitional equivalence and concrete construction:** Proves semantic security $\iff$ IND-CPA generally, then reduces GM's IND-CPA directly to QRA.
  3. **Justified hybrid loss:** Every hybrid step changes exactly one bit's ciphertext and uses fresh independent randomness, making the hybrid reduction well-defined and the factor-$m$ loss transparent.

## Modelling Target for ProofOven
- **Corpus Category G:** Standing single-bit and multi-bit GM IND-CPA proof (`std.notions.IND_CPA`, `std.assump.QRA`), plus negative perturbation (Category C) removing randomness ($r = 1$) to verify ProofOven's determinism distinguisher catches deterministic PKE.
- **Engine Fragment:** ProofOven V3 kernel / Lean 4 game-hopping (hybrid step + reduction hop); small-instance exact enumeration (O2) over small composite $N$ to sanity-check bit distributions.
