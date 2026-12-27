# Module 2: Built-In Standard Library & Hardness Assumptions Catalog

> **Module ID:** `02-stdlib-primitives-and-assumptions`  
> **Companion Spec:** [`plan.md`](plan.md)  
> **Status:** Draft Reference Catalog (v0.1)

This catalog enumerates ProofOven's built-in **subcomponents (L0)**, **abstract primitives & idealized models (L1)**, **concrete instantiations (L2)**, **protocols & ideal functionalities (L3)**, and **hardness assumptions (Layer A)**, mapped across:
- **K–L:** Katz & Lindell, *Introduction to Modern Cryptography* (3rd ed.)
- **B–S:** Boneh & Shoup, *A Graduate Course in Applied Cryptography*
- **Modern Standards & Frontiers:** NIST FIPS 203/204/205/206, HQC, IETF RFCs, QROM/O2H, SNARKs/Folding, MPC/PSI/FHE/PPML, and iO/FE/ABE/VDF/WE.

### Legend

- **Layer:** `L0` Micro-block · `L1` Abstract primitive/model · `L2` Concrete scheme · `L3` Protocol / `F` · `A` Assumption
- **4-Rep Targets:** `E` Executable Rust · `S` Solver encoding (DDT/LAT/MILP/SAT/SMT) · `R` E-graph rewrite rules · `L` Lean 4 interface & lemmas
- **Priority:** `P0` MVP core benchmarks · `P1` Core toolkit · `P2` Extended suite · `P3` Research frontier
- **Model Flags:** `Std` Standard Model · `ROM` Random Oracle Model · `QROM` Quantum ROM · `AGM` Algebraic Group Model · `GGM` Generic Group Model · `IT` Information-Theoretic · `PQ` Post-Quantum target
- **Status (Assumptions):** `Standard` · `Conservative` · `Modern` · `Evolving` · `Heuristic` · `Q-Broken` (broken by quantum algorithms) · `Subexp-Q` (quantum sub-exponential)

---

## 1. Symmetric Cryptography, Hashing & Idealized Oracles

### 1.1 L0 Micro-Blocks (Bit/Word & Algebraic Cipher Building Blocks)

| ProofOven ID | Name | Refs (K–L / B–S / Std) | Structure / Role | 4-Rep | Prio |
| :--- | :--- | :--- | :--- | :---: | :---: |
| `sym.sbox.aes` | AES S-Box | K–L §7.2.4 / B–S §4.4 / FIPS 197 | 8×8 bijective S-box over `GF(2⁸)` (affine ∘ `x⁻¹`); max diff `4/256`, max lin bias `16/256` | E, S (DDT/LAT/BCT/ANF), R, L | P1 |
| `sym.sbox.des` | DES S-Boxes `S₁..S₈` | K–L §7.2.2 / B–S §4.3 | Eight 6×4 non-bijective substitution boxes | E, S (DDT/LAT), R, L | P0 |
| `sym.sbox.present` | PRESENT S-Box | Bogdanov et al. 2007 | 4×4 lightweight bijective S-box (branch #3, diff `4/16`) | E, S (DDT/LAT/BCT), R, L | P1 |
| `sym.sbox.gift` | GIFT / SKINNY S-Boxes | Banik et al. 2017 / Beierle et al. 2016 | 4×4 and 8×8 tweakable-BC S-boxes | E, S (DDT/LAT), R, L | P2 |
| `sym.sbox.poseidon_pow` | Algebraic S-Box `x^α` | Grassi et al. 2021 | `x^3` / `x^5` / `x^7` over prime field `𝔽_p` (low multiplicative complexity) | E, S (R1CS/SMT/GB), R, L | P1 |
| `sym.constr.feistel` | Feistel Network | K–L §7.2.1 / B–S §4.3 | Generic `r`-round balanced/unbalanced Feistel template (`slot F`); Luby–Rackoff 3/4-round PRP/sPRP theorem | E, S (MILP/SAT), R, L | P0 |
| `sym.constr.spn` | SPN Network | K–L §7.1.3 / B–S §4.4 | Generic Substitution–Permutation Network template (`slot S`, `slot P/Mix`, key schedule) | E, S (MILP/SAT), R, L | P1 |
| `sym.constr.arx` | ARX Round Template | B–S §4.5 / Lipmaa–Moriai 2001 | Modular addition, XOR, cyclic rotation (`⊞, ⊕, ⋘`); exact XOR-differential probabilities for `⊞` | E, S (SAT/MILP/SMT), R, L | P0 |
| `sym.constr.sponge` | Sponge Construction | B–S §8.10 / FIPS 202 | Rate `r`, capacity `c`, absorb/squeeze over permutation `slot π`; indifferentiability bound `q²/2^{c+1}` | E, S (SMT), R, L | P1 |
| `sym.constr.even_mansour` | Even–Mansour / Key-Alt. Cipher | K–L §7.5 / B–S §4.7 | Ideal-permutation block cipher `π(x ⊕ k₁) ⊕ k₂`; security `O(Dq/2ⁿ)` | E, S, R, L | P2 |
| `sym.constr.merkle_damgard` | Merkle–Damgård & Davies–Meyer | K–L §6.3 / B–S §8.3 | Length-padded iteration + compression function; CRHF lifting + length-extension counterexample | E, S (SMT), R, L | P1 |
| `sym.perm.keccak_f` | Keccak-f[1600] Permutation | FIPS 202 | 24-round `θ, ρ, π, χ, ι` permutation on 5×5×64 state | E, S (SAT/MILP), R, L | P1 |
| `sym.perm.ascon_p` | Ascon-p Permutation | NIST SP 800-232 | 320-bit 5-lane SPN permutation (6/8/12 rounds) | E, S (SAT/MILP), R, L | P2 |
| `sym.perm.poseidon_hades` | Hades / Poseidon Permutation | Grassi et al. 2021 / Poseidon2 | Full + partial `x^α` rounds + MDS matrix (and internal diagonal matrix for Poseidon2) | E, S (R1CS/SMT), R, L | P1 |
| `std.text.Alpha26` | Classical Alphabet Codec (`Str` ↔ `Z_26[*]`) | K–L §1 | Bijective codec over uppercase `A..Z` (`0..25` in `Z_26`), with `Alpha26(s)` / `Alpha26.encode(s)` (normalizes ASCII case, rejects non-alpha or strips via `Alpha26.lossy(s)`) and `Alpha26.decode(xs) -> Str`; paired with `std.text.Utf8` (`Str` ↔ `Byte[*]`) and `std.text.Hex` (`Str` ↔ `Bits[*]`). Lean 4 lemma `Alpha26.decode_encode_id` proves exact round-trip on normalized strings. | E, L | P0 |
| `std.bytes` | Byte / Bit / Endianness & Transcript Codecs | RFC / NIST / Fiat–Shamir | Explicit unambiguous `to_bytes_be`/`le`, `from_bytes_be`/`le`, `to_bits`, `chunks(n)`, `pad_pkcs7`, `pad_10star`, and collision-safe length-prefixed `transcript_encode(...)` eliminating hash-concatenation ambiguity. | E, L | P0 |
| `std.math` | Standalone Number-Theory Toolkit | K–L §8 / B–S §10 | Standalone executable `crt`, `egcd`, `mod_inv`, `mod_pow`, `is_prime` (Miller–Rabin / Baillie–PSW), `jacobi`, `factor_small` usable independently without any `protocol` wrapper. | E, L | P0 |
| `std.dist` | Executable Distributions & Statistical Toolkit | K–L / B–S / FIPS 203 | Executable `Pr[event]` (exact on small domains, Monte Carlo + Wilson CI on large ones), `tvd`, `min_entropy`, `shannon_entropy`, `hist` (terminal bar chart), `choose`, plus crypto distributions `uniform`, `bernoulli(p)`, `cbd(eta)`, `discrete_gauss(sigma)`, `laplace(b)`. | E, L *(pure defs)* | P1 |
| `std.linalg` & `std.poly` | Finite-Field Linear Algebra & Polynomials | AES / Shamir / ML-KEM | Matrix literals, `.T` transpose, `det`, `inv`, `rref` over `F_q`/`Z_q`, `poly_eval`, `lagrange_interp(pts)`, and `ntt`/`intt`. | E, L | P1 |
| `std.io` | Sandboxed External Vector & Data I/O | NIST ACVP / Wycheproof | Sandboxed `io.read_json`, `io.read_csv`, `io.write_csv`, `io.read_hex_lines` for loading external KAT corpora and exporting sweep results (strictly restricted to `roast`/`test`/`bench`/`scenario`; rejected in proofs via `E_PROOF_IMPURE_IO`). | E | P1 |

### 1.2 L1 Abstract Primitives & Idealized Oracle Models

| ProofOven ID | Name | Refs (K–L / B–S) | Key Security Interfaces / Traits | Assumptions / Model | 4-Rep | Prio |
| :--- | :--- | :--- | :--- | :--- | :---: | :---: |
| `sym.abs.otp` | One-Time Pad (OTP) | K–L §2.2 / B–S §2.1 | `PerfectSecrecy` (`ε = 0`, `runtime = ⊤`, `|k| ≥ |m|`, single-use lint) | `IT` (`ε = 0`) | E, S, R, L | P0 |
| `sym.abs.prg` | Pseudorandom Generator (PRG) | K–L §3.3 / B–S §3.2 | `PRG_Sec` (stretch `ℓ(λ) > λ`, hybrid expansion, `PRG → stream cipher`) | `assump.prg` (or `assump.owf`) | E, S, R, L | P0 |
| `sym.abs.prf` | Pseudorandom Function (PRF) | K–L §3.5 / B–S §4.1 | `PRF_Sec` (real vs. lazy uniform function `URF`, switching lemma) | `assump.prf` (or `assump.owf` via GGM) | E, S, R, L | P0 |
| `sym.abs.prp` | Pseudorandom Permutation (PRP / sPRP) | K–L §3.5.3 / B–S §4.1 | `PRP_Sec`, `sPRP_Sec` (forward + inverse oracles; PRF/PRP switching `q²/2^{n+1}`) | `assump.prp` | E, S, R, L | P0 |
| `sym.abs.crhf` | Hash Family (CRHF / TCR / Preimage) | K–L §6.1 / B–S §8.1 | `CollisionResistant`, `SecondPreimage`, `Preimage`, `TargetCR` | `assump.crhf` | E, S, R, L | P0 |
| `sym.abs.mac` | Message Authentication Code (MAC) | K–L §4.2 / B–S §6.1 | `EUF_CMA`, `sUF_CMA` (plus one-time `IT` Wegman–Carter / `ε`-almost-Δ-universal hash) | `assump.prf` or `IT` | E, S, R, L | P0 |
| `sym.abs.aead` | Auth. Encryption with Assoc. Data | K–L §4.5 / B–S §9.2 | `IND_CPA + INT_CTXT ⇒ IND_CCA` & `AE_Sec` (nonce-respecting / nonce-misuse resistant) | `PRF`/`PRP` + `MAC` (`EtM`) | E, S, R, L | P1 |
| `sym.abs.kdf` | Key Derivation Function (KDF / HKDF) | K–L §6.6 / B–S §8.10 / RFC 5869 | Extract-then-Expand (`EntropySource` + `PRF`) | `assump.prf` / `ROM` | E, S, R, L | P1 |
| `sym.oracle.rom` | Random Oracle Model (ROM) | K–L §6.5 / B–S §8.9 | Lazy/eager table, `Domain<tag>` separation, programmability, Forking Lemma hook | `ROM` (idealized) | E, S (UF/SMT), R, L | P0 |
| `sym.oracle.qrom` | Quantum Random Oracle Model (QROM) | Boneh et al. 2011 / Zhandry 2019 | Superposition queries, compressed-oracle recording, semi-classical O2H hook | `QROM` (idealized) | E (sim small), S, R, L | P1 |

### 1.3 L2 Concrete Symmetric Ciphers, Hashes & MACs

| ProofOven ID | Name | Refs / Std | Parameters & Notes | Primary Assumptions / Model | 4-Rep | Prio |
| :--- | :--- | :--- | :--- | :--- | :---: | :---: |
| `sym.cipher.des` | DES & 3DES | FIPS 46-3 / K–L §7.2.2 | 64-bit block, 56-bit key (`DES` marked `Broken` for security; `P0` reduced-round diff/lin benchmark) | `Broken` (brute force + DC/LC) | E, S (MILP/SAT/CP), R, L | P0 |
| `sym.cipher.aes` | AES-128 / 192 / 256 | FIPS 197 / K–L §7.2.4 | 128-bit block, 10/12/14 rounds; modes: `ECB` (broken), `CBC` (PKCS#7 padding/error-propagation), `CFB`, `OFB`, `CTR`, `GCM`, `SIV` (+ CTR/OFB/CFB/CBC comparison suite) | `assump.prp` (`AES`) / `PQ` (Grover halves key bits) | E, S (MILP/SAT), R, L | P1 |
| `sym.mode.cfb` | CFB / OFB / CTR Mode Suite | NIST SP 800-38A | Explicit `CFB` mode alongside `OFB`, `CTR`, and `CBC` for block-chaining, padding, and bit-error-propagation comparison demos | `assump.prp` / `assump.prf` (nonce/IV uniqueness required) | E, L | P2 |
| `sym.cipher.chacha20` | ChaCha20 (+ XChaCha20) | RFC 8439 / Bernstein 2008 | 512-bit ARX state, 20 rounds (reduced-round `4/6/7/8` trail benchmark) | `assump.prf` (`ChaCha20`) / `PQ` | E, S (SAT/MILP/SMT), R, L | P0 |
| `sym.cipher.speck` | SPECK-32/64, 64/128, 128/256 | Beaulieu et al. 2013 | NSA lightweight ARX family; primary differential trail benchmark | `assump.prp` (`SPECK`) | E, S (SAT/MILP/SMT), R, L | P0 |
| `sym.hash.sha2` | SHA-256 / SHA-512 / SHA-384 | FIPS 180-4 / K–L §6.3 | Merkle–Damgård + Davies–Meyer; length-extension flag explicit | `assump.crhf` / `ROM` | E, S (SAT/MILP), R, L | P1 |
| `sym.hash.sha3` | SHA3-256 / 512, SHAKE128 / 256 | FIPS 202 / K–L §6.3 | Sponge over `Keccak-f[1600]`; XOF interface for PQ schemes | `assump.crhf` / `ROM` / `QROM` | E, S (SAT/MILP), R, L | P1 |
| `sym.hash.poseidon` | Poseidon / Poseidon2 | Grassi et al. 2021 / 2023 | SNARK/STARK-friendly algebraic sponge over BN254/BLS12-381/Goldilocks/M31 | `assump.crhf` (algebraic/GB) / `ROM` | E, S (R1CS/SMT/GB), R, L | P1 |
| `sym.hash.blake3` | BLAKE3 / BLAKE2b | RFC 7693 / O'Connor et al. | Tree-hash XOF / ARX compression | `assump.crhf` / `ROM` | E, S, R, L | P2 |
| `sym.mac.poly1305` | Poly1305 | RFC 8439 / Bernstein 2005 | One-time polynomial authenticator mod `2^{130} - 5` (`IT` `ε = ⌈L/16⌉ / 2^{106}`) | `IT` (given one-time key) | E, S, R, L | P1 |
| `sym.mac.hmac` | HMAC / GMAC | RFC 2104 / SP 800-38D | Hash-based & polynomial-based MACs | `assump.prf` / `assump.crhf` | E, S, R, L | P1 |
| `sym.mac.cmac` | CMAC (AES-CMAC / OMAC1) | NIST SP 800-38B | Dedicated 3-key/subkey-padded CBC-MAC construction safe for arbitrary-length messages | `assump.prp` (`AES`) | E, S, R, L | P2 |
| `sym.mac.cbc_mac` | Raw CBC-MAC *(Fixed vs. Variable Length)* | K–L §4.4 / B–S §6.3 | Fixed-length secure; **variable-length emits `W_CBCMAC_VARLEN`** with runnable length-extension forgery demo (`t_m`, `t_m'`, `m \|\| (m' xor t_m)`) | `assump.prp` (fixed-length only) / `Broken` (variable-length) | E, S, R, L | P2 |
| `sym.aead.aes_gcm` | AES-GCM | SP 800-38D | `CTR` + `GHASH` (`GF(2^{128})`); nonce-reuse catastrophic lint! | `assump.prp` (`AES`) + `IT` (`GHASH`) | E, S, R, L | P1 |
| `sym.aead.chacha20_poly1305` | ChaCha20-Poly1305 | RFC 8439 | `ChaCha20` + `Poly1305` AEAD | `assump.prf` (`ChaCha20`) + `IT` | E, S, R, L | P1 |
| `sym.aead.ascon` | Ascon-AEAD128 | NIST SP 800-232 | Lightweight sponge-based AEAD | `assump.perm` (`Ascon-p`) | E, S, R, L | P2 |

---

## 2. Classical Public-Key Cryptography

### 2.1 L1 Abstract Primitives & Transforms

| ProofOven ID | Name | Refs (K–L / B–S) | Key Interfaces / Properties | 4-Rep | Prio |
| :--- | :--- | :--- | :--- | :---: | :---: |
| `pk.abs.pke` | Public-Key Encryption (PKE) | K–L §12.2 / B–S §11.1 | `IND_CPA`, `IND_CCA2`, `OW_CPA`, `Homomorphic` (add/mul), `Rerandomizable` | E, S, R, L | P0 |
| `pk.abs.kem` | Key Encapsulation Mechanism (KEM) | K–L §12.3 / B–S §11.2 | `IND_CPA`, `IND_CCA2`, `KEM-DEM` hybrid theorem, `KEM-Combiner` (`OR` assumptions) | E, S, R, L | P1 |
| `pk.abs.sig` | Digital Signature | K–L §13.1 / B–S §13.1 | `EUF_CMA`, `sUF_CMA`, `BatchVerify`, `Aggregatable`, `ThresholdSig` | E, S, R, L | P0 |
| `pk.abs.commit` | Commitment Scheme | K–L §6.6 / B–S §19.5 | `PerfectlyHiding`/`CompHiding`, `PerfectlyBinding`/`CompBinding`, `Extractable`, `Equivocal` | E, S, R, L | P0 |
| `pk.abs.tdp` | **Trapdoor Permutation / One-Way Permutation (`TDP` / `OWP`)** | K–L §8.4, §12.5 / B–S §10.2 | `KeyGen() → (pk, td)`, `Eval(pk, x) → y`, `Invert(td, y) → x`; `OneWay`, `Bijective`, `HardCorePredicate` (incl. **Goldreich–Levin** `⟨x, r⟩ mod 2` generic transform & `TDP → PKE / FDH-Sig`) | E, S, R, L | P1 |
| `pk.abs.tcf` | **Trapdoor Claw-Free Function (`TCF`)** | GMR 1988 / Brakerski et al. 2018 | `Eval(pk, b, x) → y` (2-to-1 collision-resistant with trapdoor inversion + optional **Adaptive Hardcore Bit** for Mahadev CVQC `EX-08`) | E, S, R, L | P2 |
| `pk.transform.fo` | Fujisaki–Okamoto (FO) Transform | B–S §12.5 / HHK 2017 | `OW_CPA / IND_CPA → IND_CCA2` KEM (explicit/implicit rejection, `ROM` & `QROM` variants) | E, S, R, L | P1 |

### 2.2 L2 Concrete Classical Schemes & Structures

| ProofOven ID | Name | Refs (K–L / B–S / Std) | Notes / Security Properties | Assumptions & Model | 4-Rep | Prio |
| :--- | :--- | :--- | :--- | :--- | :---: | :---: |
| `pk.enc.elgamal` | ElGamal Encryption | K–L §12.4 / B–S §11.4 | Multiplicative homomorphic PKE over prime-order `G`; `IND_CPA` (malleable!) | `DDH[G]`, `Std`, `Q-Broken` | E, S, R, L | P0 |
| `pk.enc.thresh_exp_elgamal` | Threshold Exp-ElGamal | Pedersen 1991 / PSI-CA & PSI-SUM | `t`-of-`n` threshold keygen + additive-in-exponent (`g^m`), partial decryption + DLEQ proof; **primary PSI-CA / PSI-SUM benchmark primitive** | `DDH[G]`, `Std` (+ `ROM` for DLEQ), `Q-Broken` | E, S, R, L | P0 |
| `pk.enc.paillier` | Paillier Encryption | K–L §13.9 / B–S §11.9 | Additive homomorphic PKE over `ℤ_{N²}*`; `IND_CPA` | `DCR[N]`, `Std`, `Q-Broken` | E, S, R, L | P1 |
| `pk.enc.goldwasser_micali` | Goldwasser–Micali (GM) PKE | K–L §13.7 / B–S §11.7 | Bit-by-bit XOR-homomorphic PKE via Jacobi symbol / quadratic residuosity mod `N = pq` | `QR[N]`, `Std`, `Q-Broken` | E, S, R, L | P2 |
| `pk.tdp.rabin` | Rabin Trapdoor Function / PKE | K–L §13.8 / B–S §10.2 | `f(x) = x² mod N` (Blum integer `p ≡ q ≡ 3 (mod 4)` gives bijection on `QR_N`); equivalent to `Factoring`; CCA warning without padding | `Factoring[N]` (`assump.tdp`), `Std`, `Q-Broken` | E, S, R, L | P2 |
| `pk.tdp.rsa` | RSA Trapdoor Permutation | K–L §9.2.4, §12.5 / B–S §10.2 | `f(x) = x^e mod N`, `f⁻¹(y) = y^d mod N` instantiating `pk.abs.tdp` (used by `RSA-OAEP`, `RSA-PSS`, `RSA-FDH`; unpadded encryption linted as insecure) | `RSA[N]` (`assump.tdp`), `Std`, `Q-Broken` | E, S, R, L | P1 |
| `pk.enc.rsa_oaep` | RSA-OAEP | K–L §12.5 / B–S §12.4 / PKCS#1 v2.2 | `IND_CCA2` (note: textbook RSA included only with `Insecure` lint!) | `RSA[N]` (+ partial-domain OW), `ROM`, `Q-Broken` | E, S, R, L | P1 |
| `pk.enc.cramer_shoup` | Cramer–Shoup | K–L §12.7 / B–S §12.3 | `IND_CCA2` without `ROM` | `DDH[G]` + `TCR` (`CRHF`), `Std`, `Q-Broken` | E, S, R, L | P2 |
| `pk.kex.dh_ecdh` | DH / ECDH (X25519, P-256, secp256k1, Ristretto255) | K–L §11.3 / B–S §10.4 / RFC 7748 | Passive `CDH`/`DDH` key agreement; small-subgroup / cofactor check lint | `DDH[G]` / `CDH[G]` (+ `ROM` KDF), `Q-Broken` | E, S (SMT), R, L | P0 |
| `pk.sig.rsa_pss` | RSA-PSS | K–L §13.4 / B–S §13.5 / PKCS#1 v2.2 | Tighter `EUF_CMA` reduction than FDH | `RSA[N]`, `ROM`, `Q-Broken` | E, S, R, L | P1 |
| `pk.sig.schnorr` | Schnorr Signature | K–L §13.5 / B–S §19.1 / BIP-340 | Fiat–Shamir on Schnorr Σ-protocol; Forking Lemma non-tightness tracked explicitly! | `DLOG[G]`, `ROM` (or `AGM+ROM` tight), `Q-Broken` | E, S, R, L | P0 |
| `pk.sig.ecdsa` | ECDSA (P-256, secp256k1) | FIPS 186-5 / B–S §19.4 | Nonce-reuse/bias fatal lint; `s`-malleability flag | `DLOG[G]` + `ROM` (in `GGM`/`AGM` variants), `Q-Broken` | E, S (SMT), R, L | P1 |
| `pk.sig.eddsa` | EdDSA (Ed25519 / Ed448) | RFC 8032 / Bernstein et al. | Deterministic Schnorr variant; cofactor/binding variant flags | `DLOG[G]`, `ROM`, `Q-Broken` | E, S, R, L | P1 |
| `pk.sig.bls` | BLS Pairing Signatures (BLS12-381) | Boneh–Lynn–Shacham 2001 / IETF | Short sigs + non-interactive aggregation + PoP anti-rogue-key lint | `co-CDH` / `SXDH` (Type-3 pairing), `ROM`, `Q-Broken` | E, S, R, L | P1 |
| `pk.pairing.type3` | Bilinear Pairing Map (BLS12-381, BN254) | B–S §15.4 | `e : G₁ × G₂ → G_T`, asymmetric Type-3 interface (enforces no spurious isomorphism!) | `SXDH` / `DLIN` / `q-SDH`, `Q-Broken` | E, S, R, L | P1 |
| `pk.commit.pedersen` | Pedersen & Vector Pedersen | K–L §6.6 / B–S §19.5 | Perfectly hiding, computationally binding; additively homomorphic | `DLOG[G]` (Binding), `IT` (Hiding), `Q-Broken` | E, S, R, L | P0 |
| `pk.commit.kzg` | KZG Polynomial Commitment | Kate et al. 2010 | Constant-size opening `G₁` element; SRS powers of `τ`; batch opening | `q-SDH` + `AGM` (or `q-BDHE`/knowledge), `Q-Broken` | E, S, R, L | P1 |
| `pk.commit.merkle` | Merkle Tree (Binary, Sparse, Poseidon) | K–L §6.3 / B–S §8.12 | Inclusion/non-inclusion proofs; slot `H: CRHF`; second-preimage domain-tag lint | `CRHF[H]` (PQ if `H` is PQ) | E, S (SMT), R, L | P0 |

---

## 3. Post-Quantum Cryptography

### 3.1 Lattice, Code & Isogeny Subcomponents (L0 / L1)

| ProofOven ID | Name | Refs / Std | Description / Structure | Primary Assumptions | 4-Rep | Prio |
| :--- | :--- | :--- | :--- | :--- | :---: | :---: |
| `pq.l0.ntt` | NTT / Polynomial Ring `R_q = ℤ_q[X]/(X^n + 1)` | FIPS 203 / 204 | Cyclotomic ring multiplication, NTT/INTT, bit-reversal | Algebraic L0 | E, S, R, L | P1 |
| `pq.l0.sampler_noise` | Centered Binomial / Discrete Gaussian | Regev 2005 / FIPS 203 | `CBD_η`, `D_{Z, σ}`, Rényi divergence tracking for Falcon/Dilithium | Statistical/Sampling | E, S, R, L | P1 |
| `pq.l0.compress_round` | Compress / Decompress & Rounding | FIPS 203 / 204 | Modulus switching, `Power2Round`, `Decompose`, `HighBits/LowBits`, `MakeHint` | Algebraic L0 | E, S, R, L | P1 |
| `pq.abs.lwe_pke` | Regev / Dual-Regev LWE PKE | Regev 2005 / B–S §11.8 | Canonical `LWE`-based PKE (used in generic lattice proofs & FHE) | `assump.lwe` (`PQ`) | E, S, R, L | P1 |
| `pq.abs.rlwe_mlwe` | Ring-LWE / Module-LWE Primitives | Lyubashevsky et al. 2010 / LS15 | Generic `RLWE` / `MLWE` encryption & `K-PKE` template | `assump.rlwe` / `assump.mlwe` (`PQ`) | E, S, R, L | P1 |
| `pq.abs.sis_msis` | SIS / Module-SIS Hash & Commitment | Ajtai 1996 / LS15 | Lattice CRHF `H(x) = A·x mod q` (`‖x‖ ≤ β`), Ajtai commitment | `assump.sis` / `assump.msis` (`PQ`) | E, S, R, L | P1 |
| `pq.abs.ntru` | NTRU Lattice Trapdoor / PKE | Hoffstein–Pipher–Silverman 1998 | `h = g/f mod q`, NTRU short-vector basis trapdoor | `assump.ntru` / `assump.dspr` (`PQ`) | E, S, R, L | P2 |

### 3.2 L2 Standardized & Notable Post-Quantum Schemes

| ProofOven ID | Name | Status / Standard | Parameter Sets | Primary Assumptions & Model | 4-Rep | Prio |
| :--- | :--- | :--- | :--- | :--- | :---: | :---: |
| `pq.kem.ml_kem` | **ML-KEM** (CRYSTALS-Kyber) | **NIST FIPS 203** (2024) | `ML-KEM-512`, `768`, `1024` | `MLWE` + `FO` transform, `ROM`/`QROM`, `PQ` | E, S, R, L | P1 |
| `pq.kem.hqc` | **HQC** (Hamming Quasi-Cyclic) | NIST Round 4 Backup (Mar 2025) | `HQC-128`, `192`, `256` | `QCSD` (Quasi-Cyclic Syndrome Decoding) + `FO`, `QROM`, `PQ` | E, S, R, L | P2 |
| `pq.kem.mceliece` | **Classic McEliece** | ISO / NIST Round 4 | `mceliece348864` .. `8192128` | Binary Goppa `Syndrome Decoding` + `Goppa` indist., `ROM`/`QROM`, `PQ` | E, S, R, L | P2 |
| `pq.kem.frodokem` | FrodoKEM | ISO candidate | `FrodoKEM-640/976/1344` | Unstructured `LWE` (conservative), `ROM`/`QROM`, `PQ` | E, S, R, L | P2 |
| `pq.kex.csidh` | **CSIDH** | Castryck et al. 2018 | `CSIDH-512` .. `CSIDH-4096` | `GAIP` (Group Action Inverse Problem), `Subexp-Q` (Kuperberg) | E, S, R, L | P3 |
| `pq.sig.ml_dsa` | **ML-DSA** (CRYSTALS-Dilithium) | **NIST FIPS 204** (2024) | `ML-DSA-44`, `65`, `87` | `MLWE` + `MSIS` (+ `SelfTargetMSIS`), `FS with Aborts`, `ROM`/`QROM`, `PQ` | E, S, R, L | P1 |
| `pq.sig.falcon` | **FN-DSA** (Falcon) | **NIST FIPS 206** (in progress) | `Falcon-512`, `1024` (fixed-point note) | `NTRU` + `SIS` (hash-and-sign trapdoor), `ROM`/`QROM`, `PQ` | E, S, R, L | P2 |
| `pq.sig.slh_dsa` | **SLH-DSA** (SPHINCS+) | **NIST FIPS 205** (2024) | `SHA2`/`SHAKE` `128/192/256` `s/f` | `CRHF` / `PRF` / `DM-SPR` / `SM-TCR` (hash-only!), `Std`/`QROM`, `PQ` | E, S, R, L | P1 |
| `pq.sig.xmss_lms` | XMSS / LMS (Stateful Hash Sigs) | NIST SP 800-208 / RFC 8391/8554 | Tree heights `h` (state-reuse fatal lint!) | `Hash` (`CRHF`/`PRF`), `PQ` | E, S (SMT), R, L | P2 |
| `pq.sig.sqisign` | **SQIsign (2.0)** | NIST On-Ramp Round 2 | `Lvl I`, `III`, `V` | Supersingular `Endomorphism Ring` / `Quaternion Path` (`Deuring`), `ROM`, `PQ` | E, S, R, L | P3 |

---

## 4. Quantum Cryptography & QROM Proof Infrastructure

| ProofOven ID | Name | Refs | Interface / Theorem Provided | Model | 4-Rep | Prio |
| :--- | :--- | :--- | :--- | :---: | :---: | :---: |
| `q.oracle.qrom` | Quantum Random Oracle (`QROM`) | BDF+ 2011 / Zhandry 2019 | Unitary oracle `|x⟩|y⟩ ↦ |x⟩|y ⊕ H(x)⟩`; compressed-oracle database semantics; query count `q_ro` | `QROM` | E (small), S, R, L | P1 |
| `q.lemma.o2h` | **One-Way to Hiding (O2H) Lemma** | Unruh 2014 / **AHU 2019** | Classical-interface lemma packaging: (1) original Unruh `O2H`, (2) **AHU 2019 semi-classical O2H** (arbitrary joint `(H, H', S, z)`, parallel & multi-point reprogramming), (3) double-sided `O2H`, (4) `QROM` `FO` reduction wrapper | `QROM` | E (cost), S, R, L | P1 |
| `q.state.qotp` | Quantum One-Time Pad (QOTP) | Boykin–Roychowdhury 2003 | `X^a Z^b |ψ⟩`: exact `IT` maximally mixed density matrix `I / 2^n` (perfect secrecy, `ε = 0`) | `IT` (Q) | E (sim), S, R, L | P2 |
| `q.proto.bb84` | **BB84 QKD** (+ E91 / decoy note) | Bennett–Brassard 1984 / Shor–Preskill 2000 | Prepare-and-measure bases `{+, ×}`, sifting, QBER estimation, error correction + privacy amplification (`Leftover Hash`); composable `ε_qkd` bound | `IT` (Q) + `F_AUTH` | E (sim), S, R, L | P2 |
| `q.prim.qcommit` | Quantum Commitments | Mayers 1997 / Lo–Chau / Yan 2022 | Explicit impossibility gate (`no-go` for simultaneous unconditional binding+hiding!) + computational `EFI`-pair / `PRG`-based canonical quantum commitments | `IT` (no-go) / `PQ` | E (sim), S, R, L | P3 |

---

## 5. Zero-Knowledge Proofs, SNARGs, SNARKs & Bulletproofs

### 5.1 L1 Interactive & Non-Interactive Building Blocks

| ProofOven ID | Name | Refs | Properties / Traits Required | Assumptions & Model | 4-Rep | Prio |
| :--- | :--- | :--- | :--- | :--- | :---: | :---: |
| `zk.abs.sigma` | **Σ-Protocols** (Schnorr, Chaum–Pedersen DLEQ, Okamoto, AND/OR) | B–S §19.1–19.4 / Cramer–Damgård–Schoenmakers | `Completeness`, `SpecialSoundness (k)`, `HVZK`, **`KnowledgeSoundness` (`Extract`)**, generic AND/OR composition | `DLOG[G]` / `DDH[G]` / `SIS` (`Std`) | E, S, R, L | P0 |
| `zk.transform.fiat_shamir` | **Fiat–Shamir** (+ with Aborts) | B–S §19.2 / Lyubashevsky 2009 / Pointcheval–Stern | Compiles `PublicCoin` Σ-protocol → NIZK/Sig; tracks `Forking Lemma` loss (`√(q_ro·ε)`) & abort-rejection sampling (`QROM` / `ROM` flags!) | `ROM` / `QROM` | E, S, R, L | P0 |
| `zk.commit.pedersen_vec` | Vector Pedersen & Inner-Product Argument (IPA) | Bünz et al. 2018 | Transparent logarithmic folding proof (`O(log n)` elements), no trusted setup | `DLOG[G]` (Binding), `IT` (Hiding) | E, S, R, L | P0 |

### 5.2 L2 Concrete Proof Systems & Folding Schemes

| ProofOven ID | Name | Refs | Setup / Proof Size / Verifier | Primary Assumptions & Model | 4-Rep | Prio |
| :--- | :--- | :--- | :--- | :--- | :---: | :---: |
| `zk.bp.bulletproofs` | **Bulletproofs** (+ Bulletproofs+) | Bünz et al. 2018 / Chung et al. 2022 | Transparent; `O(log n)` range proofs, R1CS, aggregated proofs | `DLOG[G]`, `ROM` (or `AGM+ROM`) | E, S, R, L | P1 |
| `zk.bp.sigma_bullets` | **Σ-Bullets** | Composed Σ + IPA | Hybrid Σ-protocol + Bulletproofs range/re-encryption proof (**primary PSI-CA / PSI-SUM benchmark!**); exposes `KnowledgeSoundness` (`Extract`) | `DLOG[G]` + `DDH[G]`, `ROM` | E, S, R, L | P0 |
| `zk.snark.groth16` | **Groth16** | Groth 2016 / FKL 2018 | Circuit-specific SRS; 3 group elems (`O(1)`); 3 pairings; simulation-extractable variant | `q-type` (`q-DL` / `GGM` / `AGM`), `Q-Broken` | E, S (R1CS), R, L | P1 |
| `zk.snark.plonk` | **PLONK** (+ Plookup / Halo2-IPA) | Gabizon–Williamson–Ciobotaru 2019 | Universal updatable SRS (with `KZG`) or transparent (with `IPA`); custom gates & lookup args | `KZG`: `q-SDH` + `AGM` + `ROM`; `IPA`: `DLOG` + `ROM` | E, S (PLONKish), R, L | P1 |
| `zk.stark.fri` | **STARKs / FRI** (+ DEEP-FRI; STIR/WHIR notes) | Ben-Sasson et al. 2018 | Transparent, hash-only, `O(log² n)` proof; AIR arithmetization; Reed–Solomon proximity gap | `CRHF` (`Hash`), `ROM` / `QROM`, `PQ` | E, S (AIR), R, L | P2 |
| `zk.fold.nova` | **Nova** (+ CycleFold / SuperNova / HyperNova) | Kothapalli–Setty–Tzialla 2022 | IVC/PCD folding over **Relaxed R1CS** (and CCS for HyperNova) on cycle of curves (Pasta/Grumpkin); final SNARK compressor slot | `DLOG[G]` (commit) + `ROM` (or `AGM`) | E, S (R1CS/CCS), R, L | P2 |

---

## 6. MPC, 2PC, PSI, FHE & Privacy-Preserving ML (PPML)

### 6.1 Secret Sharing, OT & Garbled Circuits (L1 / L2 / L3)

| ProofOven ID | Name | Refs | Model / Security | Primary Assumptions | 4-Rep | Prio |
| :--- | :--- | :--- | :--- | :--- | :---: | :---: |
| `mpc.ss.additive` | Additive Secret Sharing (`n`-of-`n`) | B–S / Evans–Kolesnikov–Rosulek | `t < n` passive privacy; exact `IT` (`ε = 0`); replicated 3PC variant | `IT` (`ε = 0`) | E, S, R, L | P0 |
| `mpc.ss.shamir` | **Shamir Secret Sharing** (`t`-of-`n`) | K–L §14 / Shamir 1979 | Threshold `t` privacy, `t+1` Lagrange reconstruction; **MVP `IT` benchmark** | `IT` (`ε = 0`) | E, S, R, L | P0 |
| `mpc.ot.base` | 1-out-of-2 **Oblivious Transfer (OT)** | Naor–Pinkas 2001 / Chou–Orlandi 2015 | Implements `F_OT`; semi-honest & malicious UC variants; PQ `Kyber-OT` option | `DDH`/`CDH` (+ `ROM`) or `MLWE` | E, S (SMT), R, L | P1 |
| `mpc.ot.ext` | **OT Extension** (IKNP / Silent OT) | IKNP 2003 / Boyle et al. 2019 | `λ` base OTs → `m` OTs; Silent OT via PCG/VOLE | `CRHF` (corr-robust) / `LPN` (`PQ`) | E, S, R, L | P2 |
| `mpc.gc.yao` | **Garbled Circuits** (Yao, Free-XOR, Half-Gates) | Yao 1986 / Zahur–Rosulek–Evans 2015 | 2PC constant-round; `PrvInd`/`PrvSim` security; tracks `TCCR` (circular corr-robust) | `PRF`/`PRG` (`Free-XOR`/`Half-Gates`: `TCCR`) | E, S, R, L | P1 |
| `mpc.prep.beaver` | **Beaver Triples** (& VOLE / OLE) | Beaver 1991 | `c = a · b` preprocessing material enabling 1-round online multiplication | `F_TRIPLE` (or `Paillier`/`BFV`/`OT`) | E, S, R, L | P1 |

### 6.2 Multi-Party Computation & PSI Protocols (L3)

| ProofOven ID | Name | Refs | Adversary / Corruption Model | Primary Assumptions | 4-Rep | Prio |
| :--- | :--- | :--- | :--- | :--- | :---: | :---: |
| `mpc.proto.bgw` | **BGW** | Ben-Or–Goldwasser–Wigderson 1988 | Arithmetic circuit MPC; `t < n/2` semi-honest, `t < n/3` malicious (with VSS) | `IT` (private channels) | E, S, R, L | P1 |
| `mpc.proto.gmw` | **GMW** | Goldreich–Micali–Wigderson 1987 | Boolean/arithmetic MPC; OT-based AND gates (`O(depth)` rounds) | `F_OT` (`DDH`/`LPN`/`MLWE`) | E, S, R, L | P1 |
| `mpc.proto.spdz` | **SPDZ** (+ MASCOT / Overdrive) | Damgård et al. 2012 / Keller et al. | Dishonest majority `t < n`, active security with MAC abort (`IT` MAC + preprocessing) | `F_PREP` (`LWE`/`BGV`/`OT`) | E, S, R, L | P2 |
| `mpc.proto.psi` | **PSI** (ECDH-PSI, OPRF/VOLE-PSI) | Meadows 1986 / Rindal–Schoppmann 2021 | Implements `F_PSI` (reveals exact intersection `X inter Y`); semi-honest & malicious (`O(n)` VOLE-PSI) | `DDH`+`ROM` or `VOLE`/`LPN` | E, S (SMT), R, L | P0 |
| `mpc.proto.psi_ca` | **PSI-CA** (PSI Cardinality, single & multi-round reactive) | De Cristofaro et al. 2012 / ProofOven Case Study ([`case-study-psi-ca.md`](../../docs/reference/case-study-psi-ca.md)) | Implements `F_PSI_CA` (reveals only `|X inter Y|`, incl. stateful reactive `δ`-round updates); **primary adequacy + Lean simulation benchmark!** | `DDH[G]` + `DLOG[G]` (`Σ-Bullets`) + `ROM` | E, S (SMT), R, L | P0 |
| `mpc.proto.psi_sum` | **PSI-SUM** (PSI with Associated Sum) | Ion et al. 2020 (Private Join & Compute) | Implements `F_PSI_SUM` (reveals `|X inter Y|` and `sum(X inter Y)` via additive-homomorphic Threshold Exp-ElGamal / Paillier + `Σ-Bullets`) | `DDH[G]` / `DCR[N]` + `DLOG[G]` + `ROM` | E, S (SMT), R, L | P0 |

### 6.3 Fully Homomorphic Encryption (FHE) & PPML Layers

| ProofOven ID | Name | Refs | Plaintext / Key Feature | Primary Assumptions | 4-Rep | Prio |
| :--- | :--- | :--- | :--- | :--- | :---: | :---: |
| `fhe.scheme.bfv` | **BFV** (Brakerski/Fan–Vercauteren) | Fan–Vercauteren 2012 | Exact integer arithmetic `ℤ_t` SIMD-packed; noise budget tracker | `RLWE` (+ circular security for KSK), `PQ` | E, S (noise), R, L | P2 |
| `fhe.scheme.bgv` | **BGV** (Brakerski–Gentry–Vaikuntanathan) | BGV 2012 | Exact leveled integer arithmetic + modulus switching | `RLWE` (+ circular security), `PQ` | E, S (noise), R, L | P2 |
| `fhe.scheme.ckks` | **CKKS** (Cheon–Kim–Kim–Song) | CKKS 2017 | Approximate fixed-point/complex SIMD arithmetic (rescaling, **IND-CPAᴰ** leakage lint!) | `RLWE` + `IND-CPAᴰ` noise-flooding guard, `PQ` | E, S (error), R, L | P1 |
| `fhe.scheme.tfhe` | **TFHE** (`LWE` / `GLWE` / `GGSW`) | Chillotti et al. 2016/2020 | Torus FHE; external product + blind rotation + **programmable bootstrapping (PBS)** | `LWE` + `GLWE`/`RLWE` (+ circular), `PQ` | E, S (noise), R, L | P1 |
| `ppml.layer.linear` | PPML Linear / MatMul / Conv2D | CrypTFlow2 / Gazelle / Orion | Hybrid MPC-Beaver or packed `CKKS`/`BFV` linear layers (slot packing, rotation keys) | Inherited from `CKKS`/`BFV`/`F_TRIPLE` | E, S, R, L | P2 |
| `ppml.layer.nonlin` | PPML Activations (ReLU, GeLU, Sigmoid, Softmax, LayerNorm) | MiniONN / Cheon et al. / BolT / TFHE-NN | (a) Polynomial/Chebyshev approx (`CKKS`), (b) lookup-table `PBS` (`TFHE`), (c) comparison via `GC`/`FSS`/`DCF` | Inherited + approximation error bound `δ_app` | E, S (error), R, L | P2 |
| `ppml.proto.hybrid_inf` | Private Inference Protocol (`F_PPML_INF`) | Hybrid FHE + 2PC | End-to-end neural network inference composing `linear` + `nonlin` layers; tracks **joint** crypto + approx error! | Inherited (`RLWE`, `F_OT`, `LPN`) | E, S, R, L | P2 |

---

## 7. Advanced Cryptographic Primitives

| ProofOven ID | Name | Refs | Interface / Core Construction | Primary Assumptions & Model | 4-Rep | Prio |
| :--- | :--- | :--- | :--- | :--- | :---: | :---: |
| `adv.obf.io` | **Indistinguishability Obfuscation (iO)** | Garg et al. 2013 / **Jain–Lin–Sahai 2021** | `Obf(C₁) ≈ Obf(C₂)` for functionally equivalent equal-size circuits `C₁ ≡ C₂` | **JLS21** (sub-exp): `SXDH` + `LWE` + `LPN(ℤ_p)` + `PRG_NC0` (`Std`, `Q-Broken` due to `SXDH`) | E (interface), S, R, L | P3 |
| `adv.broadcast.be` | **Broadcast Encryption (BE)** | Boneh–Gentry–Waters 2005 (BGW05) | `Enc(S, m)` decryptable by any `i ∈ S` with constant/sublinear header; collusion-resistant against `U \ S` | `q-BDHE` (pairing, `Q-Broken`) or `iO`+`OWF` / `LWE` (`PQ`) | E (`BGW05`), S, R, L | P3 |
| `adv.broadcast.traitor_tracing` | **Traitor Tracing** (`BSW06` / `PLBE` / `BZ14`) | Boneh–Sahai–Waters 2006 (**BSW06**) / Boneh–Zhandry 2014 (**BZ14**) | Pairing-based `BSW06` traitor tracing over **`BLS12_381`** (`O(√N)` ciphertext/keys) via **Private Linear Broadcast Encryption (PLBE)**, black-box pirate-decoder **`Trace(D)`** soundness game (`Pr[Trace^D(tk) ∈ S_coll] ≥ 1 - negl` for any `ε`-good pirate decoder `D`), plus **`BZ14` iO-based traitor tracing** (`O(1)` ciphertext/keys via `iO` + `PRG` / punctured PRF) | `BSW06`/`PLBE`: `SXDH` + `SubgroupDecision` / `DLIN` over `BLS12_381` (`Std`, `Q-Broken`); `BZ14`: `iO` + `OWF` (`Std`) | E (`BSW06`/`PLBE` + `Trace(D)`), S, R, L | P3 |
| `adv.enc.fe` | **Functional Encryption (FE)** | Boneh–Sahai–Waters 2011 / Abdalla et al. | `Enc(x)`, `KeyGen(msk, f)` → `Dec` reveals `f(x)` only; includes `IPFE` (inner-product FE) & `MIFE` | `IPFE`: `DDH`/`DCR`/`LWE`; general `FE`: `iO`+`OWF` | E (`IPFE`), S, R, L | P3 |
| `adv.enc.abe` | **Attribute-Based Encryption (ABE)** | Goyal et al. 2006 / Bethencourt–Sahai–Waters 2007 | `KP-ABE` (policy in key) & `CP-ABE` (policy in ct); LSSS access structures | `BDH`/`DBDH`/`q-BDHE` (pairing) or `LWE` (`PQ`) | E, S, R, L | P3 |
| `adv.time.tlp` | **Time-Lock Puzzles (TLP)** | **RSW 1996** / Malavolta–Thyagarajan 2019 | Sequential modular squaring `y = x^{2^T} mod N`; trapdoor generation via `φ(N)` | `RSW` Sequential Squaring + `Factoring`/`DCR`, `Q-Broken` | E, S, R, L | P2 |
| `adv.time.vdf_pietrzak` | **Pietrzak VDF** | Pietrzak 2018 | Unknown-order group `x^{2^T}`; `O(log T)` halving proof (via `FS`), `O(√T)` prover | `RSW` Seq. Squaring + **Low-Order (`LO`)**, `ROM`, `Q-Broken` | E, S, R, L | P2 |
| `adv.time.vdf_wesolowski` | **Wesolowski VDF** | Wesolowski 2019 | Unknown-order group `x^{2^T}`; **1-element** proof `π = x^{⌊2^T/ℓ⌋}`, fast verifier | `RSW` Seq. Squaring + **Adaptive Root (`ARA`)**, `ROM`, `Q-Broken` | E, S, R, L | P2 |
| `adv.enc.we` | **Witness Encryption (WE)** | GGSW 2013 / Wee 2022 | `Enc(x, m)` decryptable with any NP witness `w` for `R(x, w)`; semantic security if `x ∉ L` | `iO`+`OWF` (proven) or `Evasive LWE` (`Evolving`!) | E (interface), S, R, L | P3 |

---

## 8. Educational & Legacy Primitives (`std.classical.*` & `std.legacy.*`) & `PrimitiveMeta` Guardrails

ProofOven ships historical textbook ciphers and deprecated legacy primitives explicitly separated from modern production namespaces so students, educators, and cryptanalysts can run attacks, reproduce historical breaks, and audit legacy migrations **without any risk of silently shipping broken cryptography**.

### 8.1 Educational Classical Ciphers (`std.classical.*`)

| ProofOven ID | Name | Refs (K–L / B–S) | Security Status & Guardrail | Recommended Replacement | 4-Rep | Prio |
| :--- | :--- | :--- | :--- | :--- | :---: | :---: |
| `std.classical.caesar` | Caesar Shift Cipher (`Z_26`) | K–L §1.3 | `Broken` (`~4.7` bits; emits **`W_BROKEN_PRIMITIVE`**) | `std.sym.AES_GCM` / `ChaCha20_Poly1305` | E, S, R, L | P0 |
| `std.classical.vigenere` | Vigenère Cipher (Repeating vs. One-Time `m ≥ n`) | K–L §1.3 | `Broken` for repeating key (`m < n`: emits **`W_BROKEN_PRIMITIVE`**); `PerfectIT` (`ε = 0`) when one-time `m ≥ n` | `std.sym.OTP` (IT) or `AES_GCM` | E, S, R, L | P0 |
| `std.classical.affine` | Affine Cipher (`a·x + b mod 26`) | K–L §1.3 | `Broken` (`~8.3` bits; emits **`W_BROKEN_PRIMITIVE`**) | `std.sym.AES_GCM` | E, L | P1 |
| `std.classical.substitution` | Monoalphabetic Substitution (`S_26`) | K–L §1.3 | `Broken` (frequency / digram attack; emits **`W_BROKEN_PRIMITIVE`**) | `std.sym.AES_GCM` | E, L | P1 |
| `std.classical.playfair` | Playfair Digram Cipher | Textbook Classical | `Broken` (digram frequency attack; emits **`W_BROKEN_PRIMITIVE`**) | `std.sym.AES_GCM` | E, L | P1 |
| `std.classical.hill` | Hill Matrix Cipher (`GL_d(Z_26)`) | Textbook Classical | `Broken` (known-plaintext linear algebra attack; emits **`W_BROKEN_PRIMITIVE`**) | `std.sym.AES_GCM` | E, L | P1 |
| `std.classical.rail_fence` | Rail Fence & Columnar Transposition | Textbook Classical | `Broken` (permutation/anagram attack; emits **`W_BROKEN_PRIMITIVE`**) | `std.sym.AES_GCM` | E, L | P2 |
| `std.classical.jefferson_wheel` | Jefferson Wheel Cipher *(optional)* | Textbook Classical | `Broken` (historical polyalphabetic cylinder; emits **`W_BROKEN_PRIMITIVE`**) | `std.sym.AES_GCM` | E, L | P3 |

### 8.1b Additional Textbook Math Helpers (`std.math.*`)
- `std.math.totient(n)` — Euler's totient $\phi(n)$ helper alongside `egcd`/`crt`/`mod_inv`/`is_prime`.
- `std.math.is_primitive_root(g, p)` / `std.math.find_generator(p)` — Primitive-root / multiplicative-group generator helper for DH/ElGamal/DLP textbook examples.

### 8.2 Legacy & Deprecated Primitives (`std.legacy.*`)

| ProofOven ID | Name | Historical Std | Security Status & Guardrail | Recommended Replacement | 4-Rep | Prio |
| :--- | :--- | :--- | :--- | :--- | :---: | :---: |
| `std.legacy.md5` | MD5 Hash (128-bit) | RFC 1321 | `Broken` (chosen-prefix collisions; emits **`W_BROKEN_PRIMITIVE`**) | `std.hash.SHA256` / `SHA3_256` / `BLAKE3` | E, S, L | P1 |
| `std.legacy.sha1` | SHA-1 Hash (160-bit) | FIPS 180-1 | `Broken` (SHAttered / chosen-prefix collisions; emits **`W_BROKEN_PRIMITIVE`**) | `std.hash.SHA256` / `SHA3_256` | E, S, L | P1 |
| `std.legacy.des` | Single DES (56-bit) | FIPS 46-3 | `Broken` (56-bit key + DC/LC; emits **`W_BROKEN_PRIMITIVE`**) | `std.sym.AES_GCM` / `ChaCha20_Poly1305` | E, S (MILP/SAT), R, L | P0 |
| `std.legacy.3des` | Triple-DES / TDEA (112-bit eff., 64-bit block) | NIST SP 800-67 (disallowed 2024) | `Legacy` (Sweet32 $2^{32}$-block birthday limit; emits **`W_LEGACY_PRIMITIVE`**) | `std.sym.AES_GCM` | E, S, R, L | P1 |
| `std.legacy.2des` | Double-DES (`2-DES`, 112-bit nominal / ~57-bit MitM) | Textbook Course Demo | `Broken` (Meet-in-the-Middle attack reduces $2^{112}$ to $\approx 2^{57}$; emits **`W_BROKEN_PRIMITIVE`**) | `std.sym.AES_GCM` | E, L | P2 |
| `std.legacy.rc4` | RC4 Stream Cipher | RFC 7465 (prohibited) | `Broken` (FMS/Mantin/Royal Holloway biases; emits **`W_BROKEN_PRIMITIVE`**) | `std.sym.ChaCha20_Poly1305` | E, S, L | P1 |
| `std.legacy.textbook_rsa` | Unpadded Textbook RSA | K–L §12.5 (counterexample) | `Broken` (deterministic, malleable, Håstad/Bleichenbacher; emits **`W_BROKEN_PRIMITIVE`**) | `std.pk.RSA_OAEP` / `RSA_PSS` / `ML_KEM` | E, S, R, L | P0 |
| `std.legacy.ecb_mode` | Electronic Codebook (ECB) Mode | NIST SP 800-38A | `Broken` (not IND-CPA; identical blocks leak; emits **`W_BROKEN_PRIMITIVE`**) | `AES_GCM` / `AES_CTR` + `HMAC` (`EtM`) | E, S, R, L | P0 |

### 8.3 Central `PrimitiveMeta` Registry & Compiler/Prover Guardrails

Every built-in primitive in `proofoven-std` is registered in a single central **`PrimitiveMeta`** registry (queried by `proofoven-ir`, `proofoven-eval`, `proofoven-prover`, `oven lint`, `oven bake`, and the modular `docs/stdlib/` Security & Industry Profile cards):

```rust
pub struct PrimitiveMeta {
    pub id: &'static str,                      // e.g., "std.legacy.md5", "pq.kem.ml_kem"
    pub module: &'static str,                  // e.g., "std.legacy", "std.classical", "std.pq"
    pub status: PrimitiveStatus,               // Modern | Legacy | Broken | Educational
    pub quantum_status: QuantumStatus,         // PostQuantum | QuantumBroken | InformationTheoretic | SubexpQuantum
    pub classical_bits: Option<u16>,           // Nominal direct classical security (None if broken/IT)
    pub recommended_replacement: Option<&'static str>,
    pub standard_refs: &'static [&'static str],// e.g., ["NIST FIPS 203", "RFC 8439"]
    pub warning_code: Option<&'static str>,    // None | Some("W_LEGACY_PRIMITIVE") | Some("W_BROKEN_PRIMITIVE")
}
```

**Enforcement & Opt-In Policy:**
1. **`W_BROKEN_PRIMITIVE`:** Emitted automatically whenever code imports or invokes any primitive with `status = Broken | Educational` (`std.classical.*`, `std.legacy.{md5,sha1,des,rc4,textbook_rsa,ecb_mode}`), printing the exact break class and `recommended_replacement`.
2. **`W_LEGACY_PRIMITIVE`:** Emitted automatically whenever code imports or invokes a deprecated/marginal primitive with `status = Legacy` (e.g., `std.legacy.3des`, legacy SHA-1 HMAC, or small-block modes).
3. **Explicit Opt-In (`@allow(legacy_primitive)`):** Researchers, educators, and cryptanalysis test cases suppress the compile/lint warning cleanly by annotating the enclosing function, module, `test`, or `scenario` with **`@allow(legacy_primitive)`** (or project-wide in `ProofOven.kitchen` for dedicated cryptanalysis repos).
4. **Prover Unbypassability:** `@allow(legacy_primitive)` silences static *lint* noise for execution/cryptanalysis, **never** security certification — `oven bake` still consults `PrimitiveMeta` and automatically refuses `✓ BAKED` (`🔥 BURNT` for `Broken` primitives, `⚠ BURNT (WEAK)` for sub-threshold `Legacy` primitives) while surfacing every legacy dependency in the Fine-Print Threat-Model Receipt.

### 8.4 PKI, Trust Models, Classic TLS/Auth & Abadi–Needham Lints *(Phase 4–5)*

| ProofOven ID | Name | Focus / Course Coverage | Notes & Scope | Prio |
| :--- | :--- | :--- | :--- | :---: |
| `pki.x509` | **X.509 Certificate Chains & CRLs** | Chain verification, validity periods, CA constraints, CRL revocation checks | Pure-`.oven` stdlib + runnable chain/revocation example (no external ASN.1/network CA stack required) | P2 |
| `pki.openpgp` | **OpenPGP / Web of Trust** | Key rings, signature verification, transitive/partial trust graph evaluation | Pure-`.oven` trust-graph model alongside hierarchical `pki.x509` | P2 |
| `proto.tls_classic` | **Classic TLS / SSLv3 Handshake Models** | TLS 1.2 vs. SSLv3 downgrade, `ChangeCipherSpec`, Anonymous-DH MITM | Complements `BM-07` TLS 1.3 handshake model with classic downgrade/MITM counterexamples | P2 |
| `proto.auth_classic` | **Symmetric Auth & Abadi–Needham Models** | Needham–Schroeder (1978), **Denning–Sacco stale-key replay** + timestamp fix, parallel-session TTP attack | Paired with **Abadi–Needham Principles 1–6 static protocol lints** (`W_AN_ENC_WITHOUT_MAC`, `W_AN_MISSING_IDENTITY`, `W_AN_FRESHNESS`, etc.) in `oven lint` / `proofoven-ir`. *(Note: OAuth2, SAML, RADIUS, LDAP are out of scope as application/identity standards rather than core cryptography.)* | P2 |

---

## 9. Hardness Assumptions Catalog (Layer A)

### 9.1 Core Hardness Assumptions Table

| Assumption ID | Full Name | Family | Class | Falsifiable? | Quantum Status | Textbook / Primary Ref | Typical `Adv(t, q)` / Notes |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `assump.owf` | One-Way Function (`OWF`) | Symmetric / Gen. | Search | `EffFals` | `PQ` (Grover) | K–L §8.1 / B–S §3.1 | `t / 2^λ` (classical), `t² / 2^λ` (Grover) |
| `assump.owp` | One-Way Permutation (`OWP`) | Generic / Algebra | Search | `EffFals` | `PQ` (Grover) | K–L §8.1 / B–S §3.1 | Bijective `OWF`; supports **Goldreich–Levin** hardcore bit `⟨x, r⟩ mod 2` |
| `assump.tdp` | Trapdoor Permutation (`TDP`) | Generic / PK | Search | `EffFals` | Dep. on instantiation (`RSA`/`Rabin`: `Q-Broken`) | K–L §8.4, §12.5 / B–S §10.2 | One-way permutation family with trapdoor `Invert(td, y)`; base for `OAEP`, `PSS`, `FDH` |
| `assump.tcf` | Trapdoor Claw-Free Function (`TCF`) | Lattice / Hidden-Order | Search | `EffFals` | `PQ` (LWE-based) / `Q-Broken` (Factoring-based) | GMR 1988 / BCMVV 2018 | 2-to-1 claw-free family + optional adaptive hardcore bit (`EX-08` Mahadev CVQC) |
| `assump.prg_nc0` | Boolean PRG in `NC⁰` (stretch `n^{1+τ}`) | Circuit / Sym. | Decisional | `EffFals` | `PQ` (conject.) | Applebaum / **JLS21** | Sub-exp required for JLS21 `iO` |
| `assump.crhf` | Collision-Resistant Hash (`CRHF`) | Hash | Search | `EffFals` | `PQ` (BHT/CNS) | K–L §6.1 / B–S §8.1 | `t² / 2^n` (classical birthday) |
| `assump.dlog` | Discrete Logarithm (`DLOG`) | Group | Search | `EffFals` | **`Q-Broken`** (Shor) | K–L §9.3 / B–S §10.1 | `O(t² / |G|)` (Pollard-ρ in GGM) |
| `assump.cdh` | Computational Diffie–Hellman (`CDH`) | Group | Search | `EffFals` | **`Q-Broken`** (Shor) | K–L §9.3 / B–S §10.4 | `DDH ⇒ CDH ⇒ DLOG` |
| `assump.ddh` | Decisional Diffie–Hellman (`DDH`) | Group | Decisional | `EffFals` | **`Q-Broken`** (Shor) | K–L §9.3 / B–S §10.6 | `O(t² / |G|)` (prime-order GGM) |
| `assump.sxdh` | Symmetric External DH (`SXDH`) | Pairing (Type-3) | Decisional | `EffFals` | **`Q-Broken`** (Shor) | B–S §15.5 / JLS21 | `DDH` in both `G₁` and `G₂`; `SXDH ⇒ DLIN` |
| `assump.dlin` | Decision Linear (`DLIN`) | Pairing | Decisional | `EffFals` | **`Q-Broken`** (Shor) | Boneh–Boyen–Shacham | Holds even in symmetric Type-1 pairings |
| `assump.q_sdh` | `q`-Strong Diffie–Hellman (`q-SDH`) | Pairing | `q-Type` Search | `Falsifiable` (`q`) | **`Q-Broken`** (Shor) | Boneh–Boyen 2004 | Given `g, g^x, …, g^{x^q}`, output `(c, g^{1/(x+c)})` |
| `assump.q_dl` | `q`-Discrete Log (`q-DL`) | Group / Pairing | `q-Type` Search | `Falsifiable` (`q`) | **`Q-Broken`** (Shor) | FKL 2018 / Groth16 | Powers-of-`τ` discrete log; KZG binding base |
| `assump.q_bdhe` | `q`-Bilinear DH Exponent (`q-BDHE`) | Pairing | `q-Type` Decis. | `Falsifiable` (`q`) | **`Q-Broken`** (Shor) | Boneh–Boyen–Goh 2005 | Used in ABE / broadcast encryption |
| `assump.rsa` | RSA Problem (`RSA`) | Hidden-Order | Search | `EffFals` | **`Q-Broken`** (Shor) | K–L §9.2.4 / B–S §10.2 | `RSA ⇒ Factoring` (GNFS classical) |
| `assump.strong_rsa` | Strong RSA (`SRSA`) | Hidden-Order | Search | `EffFals` | **`Q-Broken`** (Shor) | Barić–Pfitzmann 1997 | Find `(e > 1, y)` with `y^e = x mod N` |
| `assump.factoring` | Integer Factorization (`Factoring`) | Hidden-Order | Search | `EffFals` | **`Q-Broken`** (Shor) | K–L §9.2 / B–S §10.1 | GNFS `L_N[1/3, (64/9)^{1/3}]` |
| `assump.qr` | Quadratic Residuosity (`QR`) | Hidden-Order | Decisional | `EffFals` | **`Q-Broken`** (Shor) | K–L §13.7 / B–S §11.7 | Goldwasser–Micali / Blum–Blum–Shub |
| `assump.dcr` | Decisional Composite Residuosity (`DCR`) | Hidden-Order | Decisional | `EffFals` | **`Q-Broken`** (Shor) | K–L §13.9 / B–S §11.9 | Paillier `IND-CPA`; `DCR ⇒ Factoring` |
| `assump.lwe` | Learning With Errors (`LWE`) | Lattice | Search/Decis. | `EffFals` | **`PQ`** | Regev 2005 / B–S §11.8 | Worst-case `GapSVP/SIVP → LWE`; BKZ core-SVP |
| `assump.rlwe` | Ring-LWE (`RLWE`) | Lattice | Search/Decis. | `EffFals` | **`PQ`** | Lyubashevsky et al. 2010 | Structured over `R_q = ℤ_q[X]/(X^n+1)`; FHE base |
| `assump.mlwe` | Module-LWE (`MLWE`) | Lattice | Search/Decis. | `EffFals` | **`PQ`** | Langlois–Stehlé 2015 | FIPS 203 (`ML-KEM`) & FIPS 204 (`ML-DSA`) |
| `assump.sis` | Short Integer Solution (`SIS`) | Lattice | Search | `EffFals` | **`PQ`** | Ajtai 1996 | Worst-case `SIVP → SIS`; lattice CRHF base |
| `assump.msis` | Module-SIS (`MSIS`) | Lattice | Search | `EffFals` | **`PQ`** | Langlois–Stehlé 2015 | FIPS 204 (`ML-DSA`) binding/unforgeability |
| `assump.ntru` | NTRU / DSPR | Lattice | Search/Decis. | `EffFals` | **`PQ`** | HPS 1998 / Falcon | Small-ratio `g/f mod q`; overstretched regime warning |
| `assump.evasive_lwe` | Evasive LWE (`eLWE`) | Lattice | Interactive | `Evolving` (non-std!) | `PQ` (status: **`Evolving`**) | Wee 2022 / Tsabary 2022 | **Warning:** cryptanalytic counterexamples exist for broad variants (Agrawal et al.) |
| `assump.lpn` | Learning Parity with Noise (`LPN` / `LPN-ℤ_p`) | Code / LPN | Search/Decis. | `EffFals` | **`PQ`** | Blum et al. / **JLS21** | Over `𝔽₂` (Silent OT/VOLE) & `ℤ_p` w/ error `1/ℓ^δ` (JLS21 `iO`) |
| `assump.sd_qcsd` | Syndrome Decoding (`SD` / `QCSD`) | Code | Search/Decis. | `EffFals` | **`PQ`** | Berlekamp et al. / HQC | Classical McEliece (`Goppa`) & HQC (`QCSD`) |
| `assump.gaip` | Group Action Inverse (`GAIP`) | Isogeny | Search | `EffFals` | **`Subexp-Q`** (Kuperberg) | CSIDH / Couveignes | Class-group vectorization |
| `assump.end_ring` | Supersingular Endomorphism Ring (`EndRing`) | Isogeny | Search | `EffFals` | **`PQ`** (`Õ(p^{1/4})`) | SQIsign 2.0 / KLPT | Equivalent to general supersingular isogeny & Quaternion Path |
| `assump.rsw` | **RSW Sequential Squaring** | Hidden-Order | Time-bounded | `EffFals` (depth `T`) | **`Q-Broken`** (Shor) | RSW 1996 | Parallel depth `< T` cannot compute `x^{2^T} mod N` (factoring `N` breaks it) |
| `assump.low_order` | **Low-Order (`LO`)** | Hidden-Order | Search | `EffFals` | **`Q-Broken`** (RSA) | Pietrzak 2018 / BBF 2018 | Find `μ ≠ 1` with `μ^d = 1` for small `d`; implied by `ARA` |
| `assump.adaptive_root` | **Adaptive Root (`ARA`)** | Hidden-Order | Interactive | `Falsifiable` | **`Q-Broken`** (RSA) | Wesolowski 2019 / BBF 2018 | Stronger than `LO` (`ARA ⇒ LO`); Wesolowski VDF soundness |
| `assump.io` | Indistinguishability Obfuscation (`iO`) | Obfuscation | Decisional | `Falsifiable` | `PQ` (if LWE-only; JLS21 is `Q-Broken`) | Garg et al. 2013 / **JLS21** | Can be used directly as assumption OR derived from JLS21 theorem |
| `assump.kea` | **Knowledge-of-Exponent (`KEA` / `q-PKE`)** | Group / Pairing | **Knowledge** | `NonFalsifiable` | **`Q-Broken`** (Shor) | Damgård 1991 / B–S §11 | Given `(g, g^a)`, outputting `(h, h^a)` implies knowing `r` with `h = g^r` |
| `assump.agm` | **Algebraic Group Model (`AGM`)** | Idealized Model | Model | `NonFalsifiable` (model) | **`Q-Broken`** (group) | **FKL 2018** (CRYPTO) | Adversary must output linear-in-exponent representation of every group elem; weaker than `GGM`, stronger than `Std` |
| `assump.ggm` | Generic Group Model (`GGM`) | Idealized Model | Model | `NonFalsifiable` (model) | N/A | Shoup 1997 / Maurer | Idealized handle-only group oracle; `Std ≺ AGM ≺ GGM` |

### 9.2 Assumption Reduction & Implication Graph

ProofOven's `po-assump` crate encodes known implications directly so users can automatically see when one assumption subsumes another, or which classical/quantum breaks cascade:

```mermaid
flowchart LR
    subgraph ClassicalGroups["Groups & Pairings (Q-Broken by Shor)"]
        SXDH["SXDH"] --> DLIN["DLIN"]
        SXDH --> DDH["DDH"]
        DDH --> CDH["CDH"]
        CDH --> DLOG["DLOG"]
        qSDH["q-SDH"] --> qDL["q-DL"]
        qDL --> DLOG
        AGM["AGM (Model)"] -.->|"tight in AGM"| DLOG
        AGM -->|"AGM proof ⇒ GGM proof"| GGM["GGM (Model)"]
    end

    subgraph HiddenOrder["Hidden-Order & Time-Lock (RSA Q-Broken)"]
        ARA["Adaptive Root (ARA)"] --> LO["Low-Order (LO)"]
        RSW["RSW Seq. Squaring"] --> Factoring["Factoring"]
        DCR["DCR"] --> Factoring
        SRSA["Strong RSA"] --> RSA["RSA"]
        RSA --> Factoring
        QR["QR"] --> Factoring
        LO --> Factoring
    end

    subgraph LatticesCodes["Post-Quantum (Lattices / Codes / Isogenies)"]
        GapSVP["GapSVP / SIVP (worst-case)"] --> LWE["LWE"]
        LWE --> OWF["OWF"]
        RLWE["RLWE"] --> MLWE["MLWE"]
        SIS["SIS"] --> CRHF["CRHF"]
        CRHF --> OWF
        PRG_NC0["PRG in NC⁰"] --> OWF
        LPN["LPN (Z_p)"] --> OWF
    end

    subgraph JLS21["JLS21 Feasibility Theorem"]
        SXDH -.->|"sub-exp"| iO["iO (for P/poly)"]
        LWE -.->|"sub-exp"| iO
        LPN -.->|"sub-exp"| iO
        PRG_NC0 -.->|"sub-exp"| iO
        iO --> WE["Witness Encryption"]
        iO --> FE["General FE"]
    end
```

*(Arrow `A --> B` means "hardness of `A` implies hardness of `B`", i.e., `A` is a stronger assumption than `B`, or breaking `B` breaks `A`. Dotted arrows indicate conditional/model-specific or multi-assumption theorems.)*

> **Caution on `Evolving` / `NonFalsifiable` Assumptions:** ProofOven surfaces bright warnings whenever a theorem's transitive assumption cone depends on `assump.evasive_lwe`, `assump.kea`, `assump.agm`, `assump.ggm`, or any `q-type` assumption, and supports strict audit policies (`--only-falsifiable`, `--no-rom`, `--post-quantum`).

---

## 10. Textbook & Benchmark Coverage Cross-Check

| Benchmark / Reference | Covered Items in Catalog |
| :--- | :--- |
| **ProofOven MVP #1** (`PRF → IND-CPA`) | `sym.abs.prf`, `sym.abs.prg`, `assump.owf` |
| **ProofOven MVP #2** (`ElGamal / DDH`) | `pk.enc.elgamal`, `assump.ddh`, `assump.dlog` |
| **ProofOven MVP #3** (`Fiat–Shamir / Schnorr`) | `zk.abs.sigma`, `zk.transform.fiat_shamir`, `pk.sig.schnorr`, `sym.oracle.rom` |
| **ProofOven MVP #4** (`PSI-CA / PSI-SUM`) | `pk.enc.thresh_exp_elgamal`, `zk.bp.sigma_bullets`, `mpc.proto.psi`, `mpc.proto.psi_ca`, `mpc.proto.psi_sum`, `sym.oracle.rom`, `assump.ddh`, `assump.dlog` |
| **ProofOven MVP #5** (`OTP / Shamir`) | `sym.abs.otp`, `mpc.ss.shamir`, `mpc.ss.additive` |
| **ProofOven MVP #6** (`DES / ChaCha20 / SPECK`) | `sym.sbox.des`, `sym.constr.feistel`, `sym.constr.arx`, `sym.cipher.des`, `sym.cipher.chacha20`, `sym.cipher.speck` |
| **Katz–Lindell (3rd ed.)** | `std.classical.*` (Caesar, Vigenère, Affine, Substitution), `std.legacy.*` (`PrimitiveMeta` guardrails), OTP, PRG/PRF/PRP, MAC, AEAD, CRHF, MD, Sponge, ROM, DES, AES, DH/ECDH, RSA-OAEP/PSS, ElGamal, Cramer–Shoup, Paillier, QR, Schnorr, ECDSA, Shamir |
| **Boneh–Shoup** | Stream/Block/ARX/SPN/Feistel, MAC/AEAD, Hash/ROM/KDF, DH/KEM-DEM/FO, RSA/ElGamal/Paillier/LWE, Pairings/BLS, Σ-protocols/FS/Commitments/Pedersen |
| **Modern Frontiers (2024–2026)** | NIST FIPS 203/204/205/206 (`ML-KEM`, `ML-DSA`, `SLH-DSA`, `FN-DSA`), `HQC`, `Classic McEliece`, `CSIDH`/`SQIsign 2.0`, `QROM`/AHU19 `O2H`, `Bulletproofs`/`Groth16`/`PLONK`/`STARK`/`Nova`, `BGW`/`GMW`/`SPDZ`/`PSI`/`PSI-CA`/`PSI-SUM`, `BFV`/`BGV`/`CKKS`/`TFHE`, `PPML`, `iO`/`Broadcast Encryption (BGW05)`/**`Traitor Tracing (BSW06/PLBE/BZ14)`**/`FE`/`ABE`/`RSW`/`Pietrzak`/`Wesolowski`/`WE`, `AGM`/`FKL18` |
