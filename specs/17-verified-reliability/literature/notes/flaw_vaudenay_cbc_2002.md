# Flaw Note: Vaudenay's CBC Padding Oracle Attack (EUROCRYPT 2002)

- **Catalog ID:** `flaw_vaudenay_cbc_2002`
- **Title:** *Security Flaws Induced by CBC Padding — Applications to SSL, IPSEC, WTLS*
- **Author:** Serge Vaudenay
- **Year / Venue:** 2002, EUROCRYPT 2002 (LNCS 2332, pp. 534–545)
- **Verifiable References:** `DOI:10.1007/3-540-46035-7_35`
- **Status:** `BROKEN`
- **Taxonomy Classes:** Class 1 (Wrong or weak definition: IND-CPA + MAC instead of IND-CCA / AEAD), Class 2 (Model gap: unmodelled decryption error distinguishability), Class 10 (Implementation exposing timing/alert side channels for padding vs. MAC failure)

## Object & Formal Definition
MAC-then-Pad-then-CBC-Encrypt (MtE-CBC), as used in SSL 3.0 / TLS 1.0–1.2, IPsec, and WTLS:
- `Enc(k_e, k_m, m)`: `t = MAC(k_m, m)`, `P = pad(m || t)`, output `C = CBC-Enc(k_e, IV, P)`.
- `Dec(k_e, k_m, IV, C)`: `P = CBC-Dec(k_e, IV, C)`; check padding first (return `BAD_PADDING` if invalid), then verify `MAC(k_m, m) == t` (return `BAD_MAC` if invalid).

## Security Notion & Model
- **Notion:** IND-CCA / AEAD confidentiality and ciphertext integrity (INT-CTXT).
- **Model:** Computational active adversary with access to a decryption oracle whose error responses (or timing, as in Lucky13) distinguish `BAD_PADDING` from `BAD_MAC`.

## Assumptions & Parameters
- Underlying block cipher `E_{k_e}` is a secure PRP (CBC is IND-CPA); `MAC_{k_m}` is EUF-CMA. Even with ideal primitives, the composition order `MAC-then-Encrypt` fails IND-CCA when padding validity is observable.

## Proof Technique & Claimed Bound
- **Prior composition results (Bellare–Namprempre 2000; Krawczyk 2001):** Krawczyk proved MtE-CBC secure under the strict assumption that decryption returns a single atomic `INVALID` symbol with zero side-channel distinguishability between padding and MAC errors.
- **Attack (Vaudenay, EUROCRYPT 2002):** By modifying byte `j` of block `C_{i-1}` and querying the padding oracle on `(C_{i-1}', C_i)`, the adversary exploits CBC's XOR malleability `P_i = D_{k_e}(C_i) xor C_{i-1}` to force valid padding `0x01`, `0x02 0x02`, …, recovering every plaintext byte in at most `128 * b` queries per `b`-byte block (advantage 1).

## Flaw Analysis

### 1. Exact Step That Failed
1. **Composition / model gap:** Protocols checked padding *before* MAC verification and returned distinct alerts (or ran in variable time), violating the atomic-error assumption of Krawczyk's MtE proof.
2. **Malleability before authentication:** Because `C` is not authenticated before decryption, an active adversary can arbitrarily XOR-flip bits of `P_i` via `C_{i-1}` and harvest 1 bit of decryption feedback per query.

### 2. Why Reviewers Missed It
In the abstract single-error IND-CCA model, MtE-CBC appears provably secure when both errors collapse to `bot`. Protocol designers and reviewers overlooked that network standards (SSL/TLS, IPsec, WTLS) defined separate alert codes (`decryption_failed` vs `bad_record_mac`) and that checking padding before MAC creates an unavoidable timing/alert oracle unless extreme constant-time care is taken.

### 3. ProofOven Check (Existing vs. Planned)
- **Existing:** Spec 16 `vd07` revealed that ProofOven previously defaulted AEAD schemes to IND-CPA-only checks without checking INT-CTXT or IND-CCA!
- **Planned (Wave W2 — Verdicts, Wave W4 — Cryptanalysis, Wave W5 — Information-Flow Type System):**
  1. **Real AEAD / IND-CCA notion checks:** Require both `IND_CPA` and `INT_CTXT` (or explicit `IND_CCA`), modeling `Dec` return variants (`Err(PadErr)` vs `Err(MacErr)`) as distinguishable adversary observables!
  2. **Noninterference / observable-error check:** Flag any `Dec` that branches on unauthenticated decrypted plaintext to produce observable distinct errors or secret-dependent control flow.
  3. **Cryptanalysis replay (Wave W4):** Byte-by-byte CBC padding oracle attack replayed on fresh random keys/IVs -> `BURNT` (adv = 1).
  4. Validated by Oracles **O1** (`vd07`), **O2** (small-block CBC padding oracle), and **O10**.

### 4. Minimal ProofOven Test Case Design (Phase C)
- **Corpus Category:** Category C (Structural perturbation: MAC-then-Encrypt with padding oracle) & Category G (Literature).
- **Minimal `.oven` design:** Implement `MtE_CBC_PadOracle` with 4-byte blocks, `CBC_Enc`, `MAC`, and `Dec` returning `Err(BadPad)` before checking `MAC` (and `Err(BadMac)` otherwise). State `claim: MtE_CBC_PadOracle is AEAD` (or `IND_CCA`). Pair with `EtM_CBC` (Encrypt-then-MAC) verifying `MAC` before decrypting.
- **Expected Verdicts:**
  - `MtE_CBC_PadOracle`: `BURNT` (padding oracle decrypts random challenge ciphertext with adv = 1, replayed natively).
  - `EtM_CBC`: `PROVED` (under PRP + SUF-CMA once standard composition hops are supported).
- **Label Provenance (§7.1):** Literature (O10: Vaudenay EUROCRYPT 2002; Bellare–Namprempre 2000) + Exact small-block replay (O2).
