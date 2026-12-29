# S17: Bellare–Namprempre (ASIACRYPT 2000 / J. Cryptology 2008) — Generic Composition for Authenticated Encryption

## Reference
- **Authors:** Mihir Bellare, Chanathip Namprempre
- **Title:** Authenticated Encryption: Relations among Notions and Analysis of the Generic Composition Paradigm
- **Venue / Year:** *Advances in Cryptology – ASIACRYPT 2000*, LNCS Vol. 1976, pp. 531–545, 2000; extended journal version *Journal of Cryptology*, Vol. 21, No. 4, pp. 469–491, 2008
- **Verifiable Identifiers:** `DOI:10.1007/3-540-44448-3_41` (ASIACRYPT 2000); `DOI:10.1007/s00145-008-9026-x` (J. Cryptology 2008)

## Object & Formal Definition
- **Object:**
  1. Formal security hierarchy for symmetric **Authenticated Encryption (AE)**: privacy notions (**IND-CPA**, **IND-CCA**, **NM-CPA**) and authenticity notions (**INT-PTXT** integrity of plaintexts, **INT-CTXT** integrity of ciphertexts).
  2. Analysis of the three **generic composition** methods combining an independent encryption scheme $\mathcal{SE}$ (key $K_e$) and MAC $\mathcal{MA}$ (key $K_m$):
     - **Encrypt-and-MAC (E&M):** $C = \text{Enc}(K_e, M)$, $T = \text{MAC}(K_m, M)$, output $(C, T)$.
     - **MAC-then-Encrypt (MtE):** $T = \text{MAC}(K_m, M)$, $C = \text{Enc}(K_e, M \| T)$, output $C$.
     - **Encrypt-then-MAC (EtM):** $C = \text{Enc}(K_e, M)$, $T = \text{MAC}(K_m, C)$, output $(C, T)$.

## Security Notion & Model
- **Notions:** IND-CPA, IND-CCA, NM-CPA, INT-PTXT, INT-CTXT, UF-CMA (weak unforgeability of MAC), SUF-CMA (strong unforgeability of MAC).
- **Model:** Computational **standard model** (black-box composition with independent keys $K_e \perp K_m$).

## Assumptions & Parameters
- **Assumptions for EtM:** $\mathcal{SE}$ is IND-CPA secure and $\mathcal{MA}$ is **SUF-CMA** (strongly unforgeable under chosen-message attack) — note that weak UF-CMA suffices for INT-PTXT but *not* for INT-CTXT/IND-CCA if valid tags can be mauled for the same ciphertext!
- **Parameters:** Encryption/decryption query budgets $q_e, q_d$, key independence requirement.

## Proof Technique
1. **General Implication Theorem (IND-CPA $\land$ INT-CTXT $\implies$ IND-CCA):** Game hop replacing the decryption oracle in IND-CCA with an oracle that always outputs $\perp$ (since the adversary cannot query the challenge ciphertext, any non-$\perp$ response from a fresh ciphertext breaks INT-CTXT).
2. **Direct Black-Box Reductions for EtM:**
   - EtM preserves IND-CPA directly ($\mathcal{B}$ runs $\mathcal{MA}$ itself with fresh $K_m$).
   - EtM achieves INT-CTXT from SUF-CMA directly ($\mathcal{F}$ runs $\mathcal{SE}$ itself with fresh $K_e$, forwarding ciphertexts to MAC oracle).
3. **Explicit Separating Counterexamples:** Constructs valid IND-CPA encryption schemes + SUF-CMA MACs for which E&M fails even IND-CPA (because a deterministic MAC leaks plaintext equality!) and MtE fails INT-CTXT and IND-CCA.

## Claimed Bound & Tightness
- **General Implication Bound:**
  $$\mathbf{Adv}_{\mathcal{SE}}^{\text{ind-cca}}(A) \le 2 \cdot \mathbf{Adv}_{\mathcal{SE}}^{\text{int-ctxt}}(A_c) + \mathbf{Adv}_{\mathcal{SE}}^{\text{ind-cpa}}(A_p)$$
- **EtM Composition Bounds (tight):**
  - $\mathbf{Adv}_{\text{EtM}}^{\text{ind-cpa}}(A) \le \mathbf{Adv}_{\mathcal{SE}}^{\text{ind-cpa}}(B)$
  - $\mathbf{Adv}_{\text{EtM}}^{\text{int-ctxt}}(A) \le \mathbf{Adv}_{\mathcal{MA}}^{\text{suf-cma}}(F)$
  - Combining gives $\mathbf{Adv}_{\text{EtM}}^{\text{ind-cca}}(A) \le 2 \cdot \mathbf{Adv}_{\mathcal{MA}}^{\text{suf-cma}}(F) + \mathbf{Adv}_{\mathcal{SE}}^{\text{ind-cpa}}(B)$.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (canonical AE result; mechanized in EasyCrypt, SSProve, and HOPSCOTCH `S33`).
- **Why it is a model standing proof:**
  1. **Tight, exact constants:** Explicitly derives the exact factor-2 loss in `IND-CPA + INT-CTXT => IND-CCA` (from two-sided L/R or bad-event accounting).
  2. **Precise hypothesis minimality:** Distinguishes UF-CMA vs. SUF-CMA (crucial when MAC verification accepts multiple tags per message) and requires independent keys $K_e, K_m$.
  3. **Complete implication/separation map:** Proves both positive theorems and sharp counterexamples for E&M and MtE.

## Modelling Target for ProofOven
- **Corpus Category G:** Standing EtM IND-CCA + INT-CTXT proof (directly comparable to HOPSCOTCH §3.1 `S33` and EasyCrypt benchmarks).
- **Corpus Categories C & E:**
  - Category C: E&M (broken IND-CPA via deterministic MAC equality), MtE (broken IND-CCA via padding oracle), shared-key EtM ($K_e = K_m$), MAC verify always accepting.
  - Category E: EtM proof using weak UF-CMA instead of SUF-CMA for IND-CCA, or omitting the factor-2 in the IND-CCA bound.
