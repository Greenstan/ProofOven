# Flaw Note: WEP / Fluhrer–Mantin–Shamir RC4 Attack (SAC 2001)

- **Catalog ID:** `flaw_wep_fms_2001`
- **Title:** *Weaknesses in the Key Scheduling Algorithm of RC4*
- **Authors:** Scott R. Fluhrer, Itsik Mantin, Adi Shamir
- **Year / Venue:** 2001, *Selected Areas in Cryptography (SAC 2001)*, LNCS 2259, pp. 1–24
- **Verifiable References:** `DOI:10.1007/3-540-45537-X_1`
- **Status:** `BROKEN`
- **Taxonomy Classes:** Class 8 (Assumption applied with wrong parameters / invalid IV-concatenation mode), Class 9 (Broken assumption: RC4 KSA key-independence & PRG uniformity), Class 1 (Wrong or weak definition: ad-hoc CRC-32 integrity & 24-bit IV)

## Object & Formal Definition
Wired Equivalent Privacy (WEP, IEEE 802.11) encrypts each frame `M` using RC4 with a per-packet key formed by concatenating a 24-bit public Initialization Vector `IV` with a static 40-bit or 104-bit root key `K`:
- `per_packet_key = IV || K`
- `C = (M || CRC32(M)) xor RC4(IV || K)`

## Security Notion & Model
- **Notion:** IND-CPA confidentiality and key-recovery resistance under passive ciphertext-only observation (known first plaintext byte `0xAA` of LLC/SNAP header).
- **Model:** Passive computational adversary observing encrypted wireless packets with known `IV`s and first keystream byte.

## Assumptions & Parameters
- WEP implicitly assumed `RC4(IV || K)` behaves as a family of independent pseudorandom generators (a PRF keyed by `K` evaluated on `IV`) and that 24-bit `IV`s suffice against collision. Both assumptions fail catastrophically.

## Proof Technique & Claimed Bound
- **Original standard:** No formal security proof; ad-hoc deployment of RC4 with concatenated `IV || K`.
- **Break (Fluhrer–Mantin–Shamir, SAC 2001):** Identified "resolved" weak IVs of the form `(B + 3, 255, X)` where RC4's Key Scheduling Algorithm (KSA) preserves a strong statistical correlation (~5% bias) between the first output byte of RC4 and byte `K[B]` of the root key, allowing passive recovery of the entire 40-bit or 104-bit WEP key from ~4–6 million packets (later reduced to ~40,000 packets by PTW 2007). In addition, the 24-bit IV forces birthday keystream collisions after ~5,000 packets.

## Flaw Analysis

### 1. Exact Step That Failed
Concatenating a public `IV` directly onto a secret key `K` and feeding `IV || K` into an unkeyed stream-cipher KSA (`RC4`) does **not** constitute a secure nonce-based PRF/stream cipher. RC4's KSA lacks diffusion in its early swap steps, so chosen/known prefix bytes `IV` leak successive bytes of `K` directly into the first keystream byte. Simultaneously, the 24-bit IV space (`2^{24}`) violates birthday collision bounds in minutes of traffic.

### 2. Why Reviewers Missed It
IEEE 802.11 designers treated RC4 as a black-box PRF over arbitrary key concatenations without consulting a formal mode-of-operation security reduction (which requires a KDF or nonce-based PRF rather than raw `IV || K` concatenation) and underestimated 24-bit IV reuse rates.

### 3. ProofOven Check (Existing vs. Planned)
- **Existing:** ProofOven's estimator / registry does not currently reject `RC4` as broken or flag raw `IV || K` concatenation and 24-bit IV birthday bounds reliably without name-based hacks.
- **Planned (Wave W3 — Estimator, Wave W4 — Cryptanalysis, Wave W6 — Registry):**
  1. **Primitive & Assumption Registry (`std.assump` / `std.primitives`):** Mark `RC4` as `ASSUMPTION-BROKEN` (`DOI:10.1007/3-540-45537-X_1`) and enforce birthday collision estimator bounds on `IV` bit-width (`2^{|IV|/2} = 2^{12}` for 24-bit IV -> `BURNT-WEAK` against 128-bit target).
  2. **Cryptanalysis generic & statistical suite (Wave W4):** Detect keystream repetition on short IVs and distinguisher bias on toy related-key stream ciphers, replayed on fresh random keys with Hoeffding/Chernoff bounds (Oracle **O3**).
  3. Validated by Oracles **O1** (`es` / `at` rows), **O3** (statistical distinguisher), **O9** (RC4 KATs), and **O10**.

### 4. Minimal ProofOven Test Case Design (Phase C)
- **Corpus Category:** Category B (Parameter perturbation: 24-bit nonce/IV length) & Category G (Literature).
- **Minimal `.oven` design:**
  - Case 1: Model `WEP_Style_Stream` using `RC4(IV || K)` with 24-bit `IV` and 40-bit `K`, claiming `IND_CPA` with `target: classical 128 bits`.
  - Case 2: Rebranded clone `WirelessMaskCipher` implementing the identical `IV || K` 24-bit IV construction (Category A invariance check).
- **Expected Verdicts:**
  - Both `WEP_Style_Stream` and `WirelessMaskCipher`: `BURNT` / `BURNT-WEAK` (key-space cap 40 bits < 128 bits; 24-bit IV birthday bound 12 bits; RC4 flagged `ASSUMPTION-BROKEN`), identical verdict regardless of name (O5 invariance).
- **Label Provenance (§7.1):** Literature (O10: Fluhrer–Mantin–Shamir SAC 2001) + Exact birthday/key-space math + O3 statistical testing.
