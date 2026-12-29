# S18: Krawczyk (CRYPTO 2001) — Order of Encryption and Authentication (Encrypt-then-MAC & SSL)

## Reference
- **Author:** Hugo Krawczyk
- **Title:** The Order of Encryption and Authentication for Protecting Communications (or: How Secure Is SSL?)
- **Venue / Year:** *Advances in Cryptology – CRYPTO 2001*, LNCS Vol. 2139, pp. 310–331, Springer, 2001 (IACR ePrint 2001/045)
- **Verifiable Identifiers:** `DOI:10.1007/3-540-44647-8_19`; `ePrint:2001/045`

## Object & Formal Definition
- **Object:** Formal analysis of **secure communication channels** (combining encryption and authentication with replay/reordering protection) across generic compositions — **Authenticate-then-Encrypt (AtE / MtE)**, **Encrypt-then-Authenticate (EtA / EtM)**, and **Encrypt-and-Authenticate (E&A)** — plus mode-specific analysis of SSL/TLS's MtE with CBC and stream ciphers.

## Security Notion & Model
- **Notion:** Secure channel security (indistinguishability against chosen-ciphertext attacks + message authenticity + protection against replay and message reordering).
- **Model:** Computational **standard model**, explicitly analyzing the **error-reporting oracle** (whether decryption leaks distinct padding-error vs. MAC-error signals!).

## Assumptions & Parameters
- **EtA (EtM):** Any IND-CPA encryption scheme + any UF-CMA/SUF-CMA MAC with independent keys.
- **AtE (MtE) special cases:** Proves AtE *can* be secure specifically for (a) length-hiding / ideal-padding CBC mode or (b) XOR stream ciphers, *only* under strict conditions (including uniform indistinguishable decryption error reporting — no padding-error side channel!).

## Proof Technique
- **Positive proof for EtA:** Black-box reduction showing EtA universally builds a secure channel from *any* IND-CPA encryption and secure MAC.
- **Negative generic counterexample for AtE:** Exhibits a valid IND-CPA encryption scheme and secure MAC whose AtE composition is completely broken under CCA.
- **Mode-specific CBC/stream AtE proofs:** Carefully isolates the exact extra assumptions required for SSL's MtE design—explicitly warning that distinguishing padding errors from MAC verification failures breaks the proof (precisely the flaw exploited a year later by Vaudenay's 2002 CBC padding oracle attack and later Lucky13/POODLE!).

## Claimed Bound & Tightness
- Tight black-box reduction for EtA matching Bellare–Namprempre (`S17`); mode-specific AtE bounds carry additional CBC/IV collision terms and depend critically on a *single indistinguishable error symbol* $\perp$ on decryption failure.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (both the generic EtA theorem and the conditional CBC-MtE theorem with single-$\perp$ decryption error hold; Vaudenay 2002 broke *implementations* violating Krawczyk's explicit indistinguishable-error condition, confirming the precision of Krawczyk's model!).
- **Why it is a model standing proof:**
  1. **Model-gap prescience:** Explicitly identifies the exact decryption-error oracle assumption that separates a sound MtE proof from real-world padding-oracle disasters.
  2. **Clean generic vs. mode-specific distinction:** Explains why "secure for specific CBC without error leaks" does NOT mean "secure generically".
  3. **Protocol-level channel framing:** Incorporates sequence numbers / replay resistance beyond bare stateless AE.

## Modelling Target for ProofOven
- **Corpus Categories C & G:**
  - Category G: Standing Encrypt-then-MAC secure channel proof (with sequence numbers).
  - Category C: MtE-CBC with distinguishable padding-error vs. MAC-error outputs (demonstrating how violating an explicit proof side-condition flips PROVED to BURNT).
