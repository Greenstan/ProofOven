# S39: Ambainis–Hamburg–Unruh (CRYPTO 2019) & Don–Fehr–Majenz–Schaffner (EUROCRYPT 2022) — QROM O2H & Online Extractability

## Reference
- **Authors & Titles:**
  1. Andris Ambainis, Mike Hamburg, Dominique Unruh — *Quantum Security Proofs Using Semi-classical Oracles*, CRYPTO 2019, LNCS Vol. 11693, pp. 269–295, Springer, 2019 (IACR ePrint 2018/904; `arXiv:1809.01990`)
  2. Jelle Don, Serge Fehr, Christian Majenz, Christian Schaffner — *Online-Extractability in the Quantum Random-Oracle Model*, EUROCRYPT 2022, LNCS Vol. 13276, pp. 677–706, Springer, 2022 (`arXiv:2103.03085`)
- **Verifiable Identifiers:** `DOI:10.1007/978-3-030-26951-7_10` & `ePrint:2018/904` (CRYPTO 2019); `DOI:10.1007/978-3-031-07082-2_24` & `arXiv:2103.03085` (EUROCRYPT 2022)

## Object & Formal Definition
- **Object:** Core foundational proof techniques enabling tight, modular post-quantum security proofs in the **Quantum Random Oracle Model (QROM)** — overcoming the fundamental quantum barriers (no-cloning, superposition queries preventing classical query-list recording, and measurement disturbance preventing naive rewinding):
  1. **Semi-Classical One-Way-to-Hiding (O2H) Lemma (AHU 2019):** Replaces a quantum random oracle $H$ on a secret subset $S$ with a *semi-classical* oracle $O_S^{\text{SC}}$ that performs a binary projective measurement testing $x \in S$ at every query, cleanly bounding the distinguishing advantage between $A^G$ and $A^H$ (when $G, H$ agree outside $S$) by the probability that $O_S^{\text{SC}}$ outputs `1` (`Find` event)!
  2. **Online-Extractability in QROM (DFMS 2022):** Building on Zhandry's compressed-oracle framework, introduces a general **online extractor** in the QROM that extracts preimages of hash outputs *without rewinding* (enabling straight-line decryption simulation for Fujisaki–Okamoto KEMs, online-extractable commitments, and post-quantum Fiat–Shamir / signatures).

## Security Notion & Model
- **Notions:** Quantum-adversary analogues of identical-until-bad / RO reprogramming (O2H) and RO-table extraction (online extractability), applied directly to **FO KEM-IND-CCA**, **commitments**, and **Fiat–Shamir** proofs/signatures.
- **Model:** Computational **Quantum Random Oracle Model (QROM)** (QPT adversaries querying hash oracles in quantum superposition $\sum_x \alpha_x |x, y\rangle \mapsto \sum_x \alpha_x |x, y \oplus H(x)\rangle$).

## Assumptions & Parameters
- **Assumptions:** Quantum-accessible random oracle (QROM) + underlying post-quantum primitive assumptions (e.g., OW-CPA / IND-CPA $\delta$-correct PKE for FO, collapse-binding / dual-mode commitments).
- **Parameters:** Quantum query depth $d$ / total quantum queries $q$ to the QRO, base scheme advantage, decryption error $\delta$.

## Proof Technique
- **Semi-Classical O2H (AHU 2019):** Proves the sharp inequality:
  $$|\Pr[1 \leftarrow A^G] - \Pr[1 \leftarrow A^H]| \le 2\sqrt{d \cdot P_{\text{find}}} \quad \text{(and } \le 2\sqrt{P_{\text{find}}} \text{ for the search/double-sided variants)}$$
  where $d$ is query *depth* (not total parallel queries!), giving a clean QROM counterpart to Bellare–Rogaway's classical Fundamental Lemma (`S05`)!
- **Compressed-Oracle Online Extraction (DFMS 2022):** Maintains a quantum superposition database (Fourier-domain compressed oracle) and measures only a targeted extraction register when needed, bounding the measurement disturbance explicitly via commutator/norm inequalities.

## Claimed Bound & Tightness
- **Tighter QROM reductions:** Eliminates the severe quartic ($q^4$) and cubic ($q^3$) losses of early QROM proofs (like original Unruh 2015 / HHK TCC 2017 QROM), achieving quadratic ($O(q)$ / $\sqrt{q}$ in advantage, matching Grover optimality!) bounds for FO transforms and online extraction.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (cornerstone QROM toolkit cited across post-quantum standardization and mechanized QROM formalization efforts such as qRHL / EasyCrypt QROM extensions).
- **Why it is a model standing proof:**
  1. **Explicitly enforces the ROM $\ne$ QROM boundary:** Demonstrates mathematically why classical RO list-recording and classical identical-until-bad *do not hold* for quantum superposition queries without a square-root O2H loss and measurement-disturbance accounting.
  2. **Clean reusable abstractions:** Both Semi-Classical O2H and DFMS Online Extraction decouple quantum linear algebra from cryptographic game hopping, analogous to Shoup's Difference Lemma (`S04`) and Bellare–Neven's GFL (`S07`).

## Modelling Target for ProofOven
- **Model Discipline (§1 & §5.4):** ProofOven MUST reject applying classical ROM rules (lazy query-list recording, classical rewinding, classical `bad_event` without $\sqrt{d}$ factor) when `model = QROM` is declared (`MODEL-GAP` / `UNSUPPORTED` until QROM O2H rules are formally implemented in the kernel).
- **Corpus Category G & E:** Category E/F negative test attempting a classical ROM proof under a `QROM` claim (must be rejected/flagged `MODEL-GAP`); future Category G target for QROM FO bounds.
