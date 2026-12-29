# S16: Cramer–Shoup (CRYPTO 1998) — Practical Standard-Model IND-CCA2 PKE

## Reference
- **Authors:** Ronald Cramer, Victor Shoup
- **Title:** A Practical Public Key Cryptosystem Provably Secure Against Adaptive Chosen Ciphertext Attack
- **Venue / Year:** *Advances in Cryptology – CRYPTO '98*, LNCS Vol. 1462, pp. 13–25, Springer, 1998
- **Verifiable Identifier:** `DOI:10.1007/BFb0055717`

## Object & Formal Definition
- **Object:** The **Cramer–Shoup** public-key encryption scheme over a prime-order cyclic group $G$ of order $q$ with generators $g_1, g_2$ and a Universal One-Way Hash Function (UOWHF / target collision-resistant hash) $H : G^3 \to \mathbb{Z}_q$.
- **Construction:**
  - $\text{KeyGen}$: Sample $g_1, g_2 \xleftarrow{\$} G \setminus \{1\}$ and $x_1, x_2, y_1, y_2, z \xleftarrow{\$} \mathbb{Z}_q$; compute $c = g_1^{x_1} g_2^{x_2}$, $d = g_1^{y_1} g_2^{y_2}$, $h = g_1^z$. Public key $(g_1, g_2, c, d, h, H)$; secret key $(x_1, x_2, y_1, y_2, z)$.
  - $\text{Enc}(\text{pk}, m \in G)$: Sample $r \xleftarrow{\$} \mathbb{Z}_q$, set $u_1 = g_1^r$, $u_2 = g_2^r$, $e = h^r m$, $\alpha = H(u_1, u_2, e)$, $v = c^r d^{r\alpha}$; output $(u_1, u_2, e, v)$.
  - $\text{Dec}(\text{sk}, (u_1, u_2, e, v))$: Compute $\alpha = H(u_1, u_2, e)$; verify $u_1^{x_1 + y_1\alpha} u_2^{x_2 + y_2\alpha} \stackrel{?}{=} v$; if invalid output $\perp$, else output $e / u_1^z$.

## Security Notion & Model
- **Notion:** **IND-CCA2** (indistinguishability under adaptive chosen-ciphertext attack).
- **Model:** Computational **standard model** (first truly practical IND-CCA2 PKE proved *without* the Random Oracle Model).

## Assumptions & Parameters
- **Assumptions:**
  1. **Decisional Diffie–Hellman (DDH)** in prime-order group $G$ of order $q$.
  2. **Universal One-Way Hash Function (UOWHF / target collision resistance)** for $H$ (weaker than full collision resistance, though often instantiated with a CRHF).
- **Parameters:** Prime group order $q$ (MUST be prime-order subgroup—DDH fails in $\mathbb{Z}_p^*$ due to Legendre symbol), decryption query budget $q_D$.

## Proof Technique
- **Simulator knows the secret key** (decryption oracle is answered cleanly using $(x_1,x_2,y_1,y_2,z)$ throughout), avoiding any RO programming or trapdoor extraction!
- **Game sequence / reduction:**
  1. Embed a DDH challenge $(g_1, g_2, u_1^*, u_2^*)$ into the public key and challenge ciphertext. When $(u_1^*, u_2^*)$ is a real DH tuple, the simulation matches the real IND-CCA2 game; when $(u_1^*, u_2^*)$ is a random non-DH tuple ($u_1^* = g_1^{r_1}, u_2^* = g_2^{r_2}, r_1 \ne r_2$), the proof analyzes the challenge ciphertext algebraically.
  2. **Information-theoretic rejection of invalid ciphertexts:** Because $(x_1, x_2)$ and $(y_1, y_2)$ have 2 degrees of freedom constrained only by single equations $c = g_1^{x_1} g_2^{x_2}$ and $d = g_1^{y_1} g_2^{y_2}$, the secret combination $x_1 + y_1\alpha$ remains information-theoretically unpredictable on any non-DH ciphertext $(u_1, u_2)$ (unless a UOWHF collision $\alpha = \alpha^*$ occurs). Hence every invalid decryption query is rejected except with probability $\le 1/q$ per query.
  3. **Information-theoretic hiding of $m_b$:** Conditioned on all invalid queries rejecting, $z$ retains a degree of freedom (when $e^* = (u_1^*)^{z_1} (u_2^*)^{z_2} m_b$ in the standard 2-variable $z_1, z_2$ presentation—or equivalently via $r_1 \ne r_2$), making $m_b$ completely masked in the non-DH game.

## Claimed Bound & Tightness
- **Tight standard-model bound:**
  $$\text{Adv}_{\text{CS}}^{\text{IND-CCA2}}(\mathcal{A}) \le \text{Adv}_{\text{DDH}}(\mathcal{B}_1) + \text{Adv}_{\text{UOWHF}}(\mathcal{B}_2) + O(q_D / q)$$
  (up to small explicit constants; no $q_D$ multiplicative loss on DDH or UOWHF).

## Status & Why the Proof Is Good
- **Status:** `STANDING` (landmark standard-model proof; generalized via Hash Proof Systems in Cramer–Shoup EUROCRYPT 2002; machine-checked in EasyCrypt `S28` and CryptoVerif `S29`).
- **Why it is a model standing proof:**
  1. **Zero idealized-oracle reliance:** Avoids ROM completely while staying efficient and tight.
  2. **Clean algebraic invariance:** Uses linear algebra over $\mathbb{Z}_q$ (requiring prime order $q$ so $\mathbb{Z}_q$ is a field!) to bound invalid ciphertext acceptance information-theoretically.
  3. **Already mechanized:** Serves as a gold-standard differential benchmark across EasyCrypt, CryptoVerif, and ProofOven.

## Modelling Target for ProofOven
- **Corpus Category G:** Standing Cramer–Shoup IND-CCA2 proof (benchmark for ProofOven V3 kernel + EasyCrypt/CryptoVerif cross-check).
- **Corpus Categories C & F:** Perturbations dropping the hash check $v$ (reduces to malleable ElGamal, BURNT under IND-CCA2) or instantiating DDH in $\mathbb{Z}_p^*$ instead of a prime-order subgroup (Category F assumption-inapplicable check).
