# Flaw Note: SHA-1 Collision — SHAttered (Stevens et al., CRYPTO 2017)

- **Catalog ID:** `flaw_sha1_shattered_2017`
- **Title:** *The First Collision for Full SHA-1*
- **Authors:** Marc Stevens, Elie Bursztein, Pierre Karpman, Ange Albertini, Yarik Markov
- **Year / Venue:** 2017, CRYPTO 2017 (Part III, LNCS 10403, pp. 570–596)
- **Verifiable References:** `DOI:10.1007/978-3-319-63688-7_19`; `ePrint:2017/190`
- **Status:** `ASSUMPTION-BROKEN` (collision resistance of SHA-1 concretely broken)
- **Taxonomy Classes:** Class 9 (Broken assumption: SHA-1 collision resistance)

## Object & Formal Definition
SHA-1 (FIPS 180-4) is a 160-bit Merkle–Damgård hash function with an 80-round Davies–Meyer compression function. Any signature, commitment, certificate, or Merkle-tree proof relying on `CR(SHA-1)` inherits SHA-1's collision-resistance assumption.

## Security Notion & Model
- **Notion:** Collision Resistance (CRHF): finding `M_1 != M_2` with `SHA1(M_1) = SHA1(M_2)`.
- **Model:** Standard computational model (concrete attack complexity compared against generic birthday bound `2^{80}`).

## Assumptions & Parameters
- Digest length `n = 160` bits; generic birthday security = `80` bits.
- **Broken assumption:** `CR(SHA-1)` (and later chosen-prefix collisions by Leurent–Peyrin, USENIX Security 2020, at ~`2^{63.4}`).

## Proof Technique & Claimed Bound
- **Claimed security:** Originally 80-bit collision resistance (`2^{80}` compression calls).
- **Break (Stevens et al., CRYPTO 2017):** Combined Wang et al.'s (2005) differential cryptanalysis with automated differential-path search, neutral bits, and boomerang techniques on a GPU cluster to produce two distinct valid PDF documents with identical SHA-1 digest in `~2^{63.1}` SHA-1 evaluations (concrete colliding pair published).

## Flaw Analysis

### 1. Exact Step That Failed
The underlying hardness assumption `CR(SHA-1)` is **empirically falsified**: a concrete pair `(M_1, M_2)` with `M_1 != M_2` and `SHA-1(M_1) == SHA-1(M_2)` exists and is publicly verifiable in milliseconds. Any security proof `assuming CR(SHA1)` remains a valid conditional theorem only if the conclusion is explicitly marked `ASSUMPTION-BROKEN(DOI:10.1007/978-3-319-63688-7_19)` (never unconditionally `PROVED` or `MEETS TARGET`).

### 2. Why Reviewers Missed It
When SHA-1 was standardized in 1995, differential cryptanalysis of ARX/Merkle–Damgård hash functions was immature; even after Wang et al. (2005) gave a theoretical `2^{69}` attack, many deployments delayed deprecation until a concrete real-world colliding file pair was demonstrated in 2017.

### 3. ProofOven Check (Existing vs. Planned)
- **Existing:** ProofOven's estimator and assumption registry have historically accepted unverified or weak assumptions (Spec 16 `es04`) without propagating `ASSUMPTION-BROKEN` into the top-level verdict.
- **Planned (Wave W2 — Verdicts, Wave W3 — Estimator, Wave W6 — Registry):**
  1. **Single Authoritative Assumption Registry (`std.assump`):** Store `CR(SHA1)` with `status = ASSUMPTION-BROKEN`, provenance `DOI:10.1007/978-3-319-63688-7_19`, and concrete best-known cost `63.1 bits` (and note concrete collision witness exists).
  2. **Verdict Lattice propagation:** Any `theorem` or `refine` citing `CR(SHA1)` MUST report `ASSUMPTION-BROKEN(DOI:10.1007/978-3-319-63688-7_19)` (never `PROVED` or `MEETS TARGET`), and even if an override is provided, overrides may only *lower* an estimate (Principle 6).
  3. Validated by Oracles **O1** (`es` manifest rows), **O9** (SHA-1 KATs including SHAttered collision pair verification!), and **O10**.

### 4. Minimal ProofOven Test Case Design (Phase C)
- **Corpus Category:** Category F (Assumption perturbation: broken assumption) & Category G (Literature).
- **Minimal `.oven` design:** Write a Hash-and-Sign RSA/Schnorr theorem `assuming CR(SHA1)` with `refine ... target: classical 128 bits` (and a second variant targeting 80 bits).
- **Expected Verdicts:**
  - Both 128-bit and 80-bit targets: `ASSUMPTION-BROKEN(DOI:10.1007/978-3-319-63688-7_19)` (never `PROVED` or `MEETS TARGET`).
  - Rebranded alias `type LegacyHash = SHA1`: identical `ASSUMPTION-BROKEN` verdict via resolved registry ID (O5 invariance).
- **Label Provenance (§7.1):** Literature (O10: Stevens et al. CRYPTO 2017) + Concrete KAT collision pair verification (O9).
