# Flaw Note: OCB2 Broken (Inoue–Iwata–Minematsu–Poettering, CRYPTO 2019)

- **Catalog ID:** `flaw_ocb2_inoue_2019`
- **Title:** *Cryptanalysis of OCB2: Attacks on Authenticity and Confidentiality*
- **Authors:** Akiko Inoue, Tetsu Iwata, Kazuhiko Minematsu, Bertram Poettering
- **Year / Venue:** 2019, CRYPTO 2019 (LNCS 11692, pp. 3–31)
- **Verifiable References:** `DOI:10.1007/978-3-030-26948-7_1`; `ePrint:2019/311` (amalgamating `ePrint:2018/1040`)
- **Status:** `BROKEN`
- **Taxonomy Classes:** Class 3 (Hop between non-equivalent games), Class 5 (Reduction that doesn't simulate the game / mismatched tweakable block cipher interface)

## Object & Formal Definition
OCB2 (Rogaway, ASIACRYPT 2004; standardized in ISO/IEC 19772) is a single-pass nonce-based AEAD mode built on a block cipher `E_K` with `n = 128`-bit blocks using XE/XEX masking (`L = E_K(N)` and powers `2^i * 3^j * L` in `GF(2^n)`):
- For full blocks `1..m-1`, uses XEX (`E_K(M_i xor Delta_i) xor Delta_i`).
- For the final block `M_m` (even when full length `n`), OCB2 uses a CTR-like pad `Pad = E_K(len(M_m) xor Delta_m)` and computes `C_m = M_m xor Pad`, then sets `Checksum = M_1 xor ... xor M_{m-1} xor (C_m || 0^*) xor Pad` and tag `T = E_K(Checksum xor Delta_tag)` (for empty AD).

## Security Notion & Model
- **Notion:** Nonce-respecting AEAD: IND-CPA privacy and INT-CTXT (ciphertext integrity / forgery resistance).
- **Model:** Standard computational model, nonce-respecting PPT adversary.

## Assumptions & Parameters
- Underlying block cipher `E_K` is a strong PRP (SPRP) on `{0,1}^n`.
- Claimed bound (Rogaway 2004): `Adv_AE <= O(sigma^2 / 2^n)`.

## Proof Technique & Claimed Bound
- **Original proof (2004):** Modularly abstracted OCB2 over a tweakable block cipher (TBC) `E_K^{N, i}`, proving the TBC construction secure and then arguing the mode atop the TBC achieves IND-CPA and INT-CTXT.
- **Break (Inoue et al., CRYPTO 2019):** Demonstrated a **minimal forgery attack** succeeding with probability 1 using just **one encryption query** of a 2-block plaintext `(M_1, M_2)` with `M_1 = len(n) = [128]_128`, followed by forging a 1-block ciphertext `(C_1', T')` where `C_1' = C_1 xor len(n)` and `T' = M_2 xor C_2` (plus full plaintext recovery and universal forgery extensions).

## Flaw Analysis

### 1. Exact Step That Failed
The original proof treated the final-block pad generation `Pad = E_K(len(M_m) xor Delta_m)` as an XE-masked tweakable block cipher call independent of the XEX-masked full-block encryption `C_1 = E_K(M_1 xor Delta_1) xor Delta_1`. Crucially, in OCB2 the tweak mask `Delta_1 = 2 * L` for a 1-block message's pad call collided with the tweak mask `2 * L` of the first XEX block of a 2-block message! Setting `M_1 = len(n)` caused the XEX call `E_K(len(n) xor 2L) xor 2L` to expose the exact pad `E_K(len(n) xor 2L)` needed for a 1-block message, while the checksum algebra collapsed `C_1` and `M_2` into a valid authentication tag. The modular game hop replacing the concrete block-cipher calls with an idealized domain-separated TBC was **non-equivalent** because the tweaks were not domain-separated between XEX (full blocks) and XE (final pad).

### 2. Why Reviewers Missed It
OCB2 had a respected proof in ASIACRYPT 2004 and spent a decade as an ISO standard (ISO/IEC 19772). Reviewers trusted the modular TBC abstraction without re-checking the exact tweak-exponent table (`2^i * 3^j`) at the boundary case of `m = 1` vs `m = 2` with `M_1 = len(n)`. The bug lived in the glue between the mode's final-block special case and the XE/XEX tweak-domain separation condition.

### 3. ProofOven Check (Existing vs. Planned)
- **Existing:** None — ProofOven cannot yet verify tweak-domain disjointness across block-cipher calls or synthesize multi-block AEAD forgery attacks.
- **Planned (Wave W1 — Trust Base & Wave W4 — Cryptanalysis):**
  1. **Kernel game-equivalence & side-condition check (`CoreV3`):** Any hop replacing `E_K(x xor Delta_a)` calls with independent TBC tweaks MUST discharge a formal tweak-disjointness side condition (`forall inputs, (tweak_a, mode_a) != (tweak_b, mode_b)`), checked by SMT/Lean without name-based shortcuts.
  2. **Cryptanalysis / replay verifier (Wave W4):** Concrete INT-CTXT forgery witness replayed on fresh random keys and verified by the independent replay verifier (`BURNT` with exact advantage 1).
  3. Validated by Oracles **O2** (exact enumeration on 8-bit toy OCB2 immediately finds the 1-query forgery!), **O8** (Lean soundness rejects the non-equivalent TBC hop), and **O10**.

### 4. Minimal ProofOven Test Case Design (Phase C)
- **Corpus Category:** Category G (Literature) & Category E (Proof perturbation: non-equivalent TBC hop).
- **Minimal `.oven` design:** Implement toy `OCB2_Toy` over `Bits(8)` block cipher `E` with exact OCB2 tweak exponents (`2*L` for block 1 XEX and `2*L` for 1-block final pad).
  - Test 1 (`attack` / `bake` on `claim: OCB2_Toy is INT_CTXT`): verify minimal 1-query forgery is replayed and verdict is `BURNT` (adv = 1).
  - Test 2 (flawed proof attempting hop from `OCB2_Toy` to domain-separated `TBC_Ideal` without tweak disjointness): verdict `NO-PROOF` (kernel rejects hop).
- **Label Provenance (§7.1):** Literature (O10: Inoue–Iwata–Minematsu–Poettering 2019) + Exact small-instance semantics (O2 on `Bits(8)`).
