# ProofOven — Textbook & Modern Research Expressiveness Coverage Matrix

**Scope:** Exhaustive verification that ProofOven's surface language (`.oven`), type/effect/cost system, and 3-layer Unified Typed IR (`BitWordIR`, `AlgLatQIR`, `ProtoIR`) natively express every construction, security definition, cryptanalytic attack, and proof paradigm across:
1. *Introduction to Modern Cryptography* (3rd Edition, Jonathan Katz & Yehuda Lindell)
2. *A Graduate Course in Applied Cryptography* (Version 0.6, Dan Boneh & Victor Shoup)
3. Contemporary Cryptographic Research Frontiers (PQC, Quantum Crypto, iO, ZKP/SNARKs/IOPs, TLP/VDF, MPC/PSI/FHE/ABE/FE, and PPML)

---

## 1. Expressiveness Evaluation Legend

Each topic is mapped across four ProofOven architectural dimensions:
- **IR Layers**: `L1` (`BitWordIR`), `L2` (`AlgLatQIR`), `L3` (`ProtoIR`).
- **Types & Algebras**: Dependent-lite bitvectors, fields, rings, groups, pairings, lattices, linear quantum types, tensors, or reactive state machines.
- **Effects & Oracles**: `Pure`, `Prob`, `State`, `Oracle<O, M>`, `Quantum`, `Net`, `Abort`, `Leak`, `DP<ε, δ>`.
- **Security / Verification Target**: Information-theoretic, computational game-hopping, UC simulation, cryptanalytic MILP/SAT bounds, or concrete resource-bounded hardness.

---

## 2. *Introduction to Modern Cryptography* (3rd Edition, Katz & Lindell)

Verified chapter-by-chapter mapping covering all 15 chapters (Parts I–III):

| Ch. | Chapter Title | Core Primitives, Constructions & Proofs | ProofOven Language Primitives & Types | IR Layers | Effects, Oracles & Assumptions |
| :-: | :--- | :--- | :--- | :---: | :--- |
| **1** | Introduction | Historical ciphers (Shift, Vigenère, Substitution), Kerckhoffs' principle, frequency analysis | `Array<Zq<26>, n>`, `SBox`, `fn` | `L1`, `L2` | `Pure`, `Prob` |
| **2** | Perfectly Secret Encryption | One-Time Pad (OTP), Shannon's theorem, perfect indistinguishability ($\text{PrivK}^{\text{eav}}$) | `Bits<n>`, `AffineClassical` single-use key qualifier, `game`, `Adversary<Unbounded>` | `L1`, `L3` | `Prob`; statistical/exact equality in Lean 4 `PMF` |
| **3** | Private-Key Encryption | Negligible functions, PRGs, PRFs, PRPs, Stream ciphers, CTR/CBC/OFB modes, IND-EAV, IND-CPA | `secparam λ`, `Bits<λ>`, `negl(λ)`, `scheme PRG/PRF/SKE`, `game IND_CPA`, `Oracle<Enc, Classical>` | `L1`, `L3` | `Prob`, `State`, `Oracle`, `Cost { time: Poly(λ) }`; `assumption PRG / PRF` |
| **4** | Message Authentication Codes | Fixed/variable-length MACs, CBC-MAC, GMAC, Poly1305, SUF-CMA / EUF-CMA, Carter-Wegman | `GF2<128, poly>`, `Zq<2^130 - 5>`, `scheme MAC`, `game EUF_CMA`, `State<Set<Msg>>` | `L1`, `L2`, `L3` | `Prob`, `Oracle<Mac, Classical>`, `State` |
| **5** | CCA-Security and Authenticated Encryption | IND-CCA, Encrypt-then-MAC, GCM, CCM, ChaCha20-Poly1305, padding oracle attacks | `scheme AEAD`, `Abort` (explicit `⊥`), `Oracle<Dec, Classical>` with challenge-exclusion guard | `L1`, `L3` | `Prob`, `Abort`, `Oracle`, `Leak` (padding-oracle modeling) |
| **6** | Hash Functions and Applications | Collision resistance (CRHF), 2nd-preimage/preimage resistance, Merkle-Damgård, Sponge/SHA-3, HMAC, Merkle trees, Random Oracle Model (ROM) | `scheme Hash`, `Bits<n>`, `Oracle<H, ROM>`, `Oracle<H, ProgROM>`, recursive tree ADTs | `L1`, `L3` | `Pure`, `Prob`, `Oracle<H, ROM>` |
| **7** | Practical Constructions of Symmetric-Key Primitives | SPN, Feistel networks, DES, 3DES, AES, RC4, ChaCha20, Differential & Linear cryptanalysis | `SBox<in, out>`, `GF2<8, 0x11B>`, `Word<32>` ARX ops (`<<<`, `+`, `⊕`), `@cryptanalysis(ddt, lat, milp)` | `L1` | `Pure`; Rust SAT/MILP/SMT cryptanalysis engine |
| **8** | Theoretical Constructions of Symmetric-Key Primitives | One-way functions (OWF), hard-core predicates (Goldreich-Levin), Blum-Micali, GGM (PRG→PRF), Luby-Rackoff (PRF→PRP) | Higher-order `scheme` reductions, `secparam λ`, `Bit` inner products, hybrid `game` sequences | `L1`, `L2`, `L3` | `Prob`, `Oracle`, `Cost { time: Poly(λ) }`; `assumption OWF` |
| **9** | Number Theory and Cryptographic Hardness Assumptions | Modular arithmetic $\mathbb{Z}_N^*$, CRT, RSA assumption, Cyclic groups, DLog, CDH, DDH, Elliptic curves, Quadratic Residuosity | `algebra Zq<N>`, `CyclicGroup<G, ord>`, `EllipticCurve<F, a, b>`, `assumption RSA / DLog / CDH / DDH / QR` | `L2`, `L3` | `Pure`, `Prob`, `Adversary<PPT>` |
| **10** | Algorithms for Factoring and Computing Discrete Logarithms | Pollard's $\rho$, $p-1$, Quadratic Sieve, NFS, Baby-Step Giant-Step, Pohlig-Hellman, Index Calculus | `AlgFunc` algorithms with concrete `Cost { time, space }` grades; algebraic attack benchmarks in Rust | `L2` | `Prob`, `State`, `Cost` |
| **11** | Key Management and the Public-Key Revolution | Diffie-Hellman Key Exchange (DHKE), Needham-Schroeder, Kerberos, PKI, Certificates | `protocol DHKE`, `channels { PlainChan, AuthChan }`, `party Alice / Bob`, active MITM `corruption_model` | `L2`, `L3` | `Prob`, `Net`, `Oracle` |
| **12** | Public-Key Encryption | IND-CPA, IND-CCA, Hybrid Encryption (KEM/DEM), ElGamal, DHIES/ECIES, RSA-OAEP, Cramer-Shoup | `scheme KEM / PKE`, `CyclicGroup`, `Oracle<H, ROM>`, `Oracle<Dec, Classical>`, `Abort` | `L2`, `L3` | `Prob`, `Abort`, `Oracle<H, ROM>`, `assumption DDH / RSA` |
| **13** | Digital Signature Schemes | EUF-CMA, RSA-FDH, RSA-PSS, Hash-and-Sign, Schnorr, DSA/ECDSA, Lamport OTS, Merkle signatures | `scheme SIG`, `CyclicGroup`, `EllipticCurve`, `Oracle<Sign, Classical>`, `Oracle<H, ProgROM>` (forking lemma) | `L1`, `L2`, `L3` | `Prob`, `State`, `Oracle<H, ProgROM>` |
| **14** | Quantum-Secure / Post-Quantum Cryptography | Quantum circuits, Shor's & Grover's algorithms, QPT adversaries, LWE/Ring-LWE, Lattice PKE/KEM, Hash-based signatures | `Qubit`, `QReg<n>`, `Unitary<n>`, `PolyRing<Zq<q>, X^n+1>`, `Module<R, k>`, `Adversary<QPT>`, `Oracle<H, QROM>` | `L2`, `L3` | `Quantum`, `Prob`, `Oracle<H, QROM>`, `assumption LWE / MLWE` |
| **15** | Advanced Topics in Public-Key Encryption | Trapdoor permutations (Goldwasser-Micali), Paillier encryption ($\mathbb{Z}_{N^2}^*$), Additive Homomorphic Encryption, Shamir Secret Sharing, Threshold Encryption | `algebra Zq<N^2>`, `PolyRing<Zq<p>>` Lagrange interpolation, `protocol ThresholdDec`, `corruption_model { threshold: t }` | `L2`, `L3` | `Prob`, `Net`, `assumption DCR / QR` |

---

## 3. *A Graduate Course in Applied Cryptography* (Boneh & Shoup, v0.6)

Verified chapter-by-chapter mapping covering all 23 chapters (Parts I–III):

| Ch. | Chapter Title | Distinctive Constructions & Topics | ProofOven Primitives & Architecture Mapping | IR Layers | Effects & Models |
| :-: | :--- | :--- | :--- | :---: | :--- |
| **1** | Introduction | Security games, advantage definitions, semantic security | `game`, `Adversary`, `Adv` advantage syntax | `L3` | `Prob` |
| **2** | Encryption | Semantic security, OTP, stream-cipher abstraction | `Bits<n>`, `AffineClassical`, `game SEM_SEC` | `L1`, `L3` | `Prob` |
| **3** | Stream Ciphers | PRGs, Salsa20/ChaCha20, LFSRs, predictable vs. unpredictable generators | `Word<32>`, ARX ops, `GF2`, `State` stream generator | `L1`, `L3` | `Pure`, `State`, `Prob` |
| **4** | Block Ciphers | PRPs, Ideal Cipher Model (ICM), AES, DES, Even-Mansour, Feistel/Luby-Rackoff | `SBox`, `GF2<8, 0x11B>`, `Oracle<E, IdealCipher>` | `L1`, `L3` | `Pure`, `Oracle<E, IdealCipher>` |
| **5** | Chosen Plaintext Attacks | Multi-key security, randomized CTR, CBC, non-repeating nonces, PRF switching lemma | `State<NonceSet>`, `game MultiKey_CPA`, `Oracle` | `L1`, `L3` | `Prob`, `State`, `Oracle` |
| **6** | Message Integrity | MACs, ECBC-MAC, CMAC, PMAC, PRF-to-MAC | `scheme MAC`, `Bits<n>`, `State`, `game MAC_Forge` | `L1`, `L3` | `Prob`, `Oracle` |
| **7** | Message Integrity from Universal Hashing | Carter-Wegman MAC, $\varepsilon$-AU / $\varepsilon$-AXU hash families, GHASH ($\mathbb{F}_{2^{128}}$), Poly1305 ($\mathbb{F}_{2^{130}-5}$) | `GF2<128, 0x87>`, `Zq<2^130 - 5>`, `PolyRing` Horner eval, information-theoretic `Adversary<Unbounded>` | `L1`, `L2`, `L3` | `Pure`, `Prob` |
| **8** | Message Integrity from Collision Resistant Hashing | Merkle-Damgård, Davies-Meyer (ICM), Sponge / Keccak / SHA-3, HMAC, HKDF, Merkle trees, Random Oracles | `Bits<1600>` 3D lane slicing, `Oracle<P, IdealCipher>`, `Oracle<H, ROM>` | `L1`, `L3` | `Pure`, `Prob`, `Oracle` |
| **9** | Authenticated Encryption | AEAD, INT-CTXT + CPA ⇒ CCA, GCM, CCM, OCB, SIV (nonce-misuse resistance), EtM/MtE/E&M | `scheme AEAD`, `Abort`, `game AE_CPA_INT_CTXT`, nonce-reuse adversary oracle | `L1`, `L2`, `L3` | `Prob`, `Abort`, `State`, `Oracle` |
| **10** | Public Key Tools | Discrete log groups, Diffie-Hellman, RSA, Rabin, ElGamal, Trapdoor functions, Generic Group Model (GGM) | `CyclicGroup`, `Zq<N>`, `Oracle<G, GenericGroup>` | `L2`, `L3` | `Prob`, `Oracle<G, GGM>` |
| **11** | Public Key Encryption | Semantic security, Hybrid encryption (KEM/DEM), Hashed ElGamal, RSA-OAEP | `scheme KEM / DEM / PKE`, `Oracle<H, ROM>` | `L2`, `L3` | `Prob`, `Oracle<H, ROM>` |
| **12** | Chosen Ciphertext Secure Public-Key Encryption | IND-CCA PKE/KEM, Cramer-Shoup (standard model), Fujisaki-Okamoto (FO) transform (ROM & QROM), Twin-DH | `Oracle<Dec, Classical>`, `Oracle<H, ProgROM | QROM>`, `Abort`, `assumption DDH / GapDH` | `L2`, `L3` | `Prob`, `Abort`, `Oracle<H, ROM/QROM>` |
| **13** | Digital Signatures | Full Domain Hash (RSA-FDH), Chaum-van Antwerpen, Schnorr, Boneh-Boyen, Waters, BLS signatures | `CyclicGroup`, `BilinearPairing`, `Oracle<Sign>`, `Oracle<H, ProgROM>` | `L2`, `L3` | `Prob`, `Oracle` |
| **14** | Fast Signatures from One-Way Functions | Lamport OTS, Winternitz OTS (WOTS+), Merkle trees, HORS, XMSS, SPHINCS+ (stateless hash-based) | `Bits<n>`, `State` (for stateful XMSS!), tree ADTs, `scheme StatefulSIG / SIG` | `L1`, `L3` | `Prob`, `State`, `Oracle<H, ROM/QROM>` |
| **15** | Elliptic Curve Cryptography and Pairings | Group law, Montgomery/Edwards curves, Type I/II/III pairings, Bilinear DH (BDH/SXDH), IBE (Boneh-Franklin, Boneh-Boyen), BLS aggregation, Joux 3-party DH | `EllipticCurve<F, model>`, `BilinearPairing<G1, G2, GT, e>`, `scheme IBE`, `Oracle<Extract>` | `L2`, `L3` | `Prob`, `Oracle`, `assumption BDH / SXDH` |
| **16** | Attacks on Number Theoretic Assumptions | Generic group lower bounds (Shoup), Pollard-$\rho$, Index calculus, NFS, Coppersmith's lattice method (LLL) | `Oracle<G, GenericGroup>`, `Lattice` LLL/BKZ algorithms, `Cost` bounds | `L2`, `L3` | `Prob`, `Oracle<GGM>`, `Cost` |
| **17** | Post-Quantum Cryptography from Lattices | LWE, SIS, Ring/Module-LWE, Regev PKE, Ajtai hash, Dual-Regev, GPV lattice trapdoors & signatures, FHE intro (GSW) | `PolyRing<Zq<q>, X^n+1>`, `Module<R, k>`, `Matrix`, `DiscreteGaussian<σ>`, `Trapdoor<A>`, `NormCheck` | `L2`, `L3` | `Prob`, `Adversary<QPT>`, `assumption LWE / SIS` |
| **18** | Protocols for Identification and Login | Challenge-response ID, Password-Authenticated Key Exchange (PAKE: EKE, SPAKE2, OPAQUE), OPRF | `protocol`, `functionality F_PAKE`, `Oracle<H, ROM / ICM>`, `Leak` (offline dictionary attack bound) | `L2`, `L3` | `Prob`, `Net`, `Oracle`, `Leak` |
| **19** | Identification and Signatures from Sigma Protocols | $\Sigma$-protocols (Schnorr, Okamoto, Guillou-Quisquater), Special Soundness, HVZK, OR/AND composition, Fiat-Shamir transform, Rewinding / Forking Lemma | `protocol SigmaProto`, `scheme NIZK`, `Oracle<H, ProgROM>`, `Extractor` / `Simulator` roles | `L2`, `L3` | `Prob`, `Net`, `Oracle<H, ProgROM>` |
| **20** | Proving Properties in Zero-Knowledge | Interactive ZK, Pedersen commitments, Range proofs, Bulletproofs, Arithmetic circuits, SNARKs (Groth16, PLONK, FRI/STARKs), CRS model | `functionality F_CRS`, `BilinearPairing`, `PolyRing`, `scheme Commit / ZKP / SNARK`, `Oracle<G, AGM>` | `L2`, `L3` | `Prob`, `Net`, `Oracle<AGM/ROM>`, `Cost` |
| **21** | Authenticated Key Exchange | Bellare-Rogaway / Canetti-Krawczyk (CK / eCK) AKE models, SIGMA, TLS 1.3 handshake, Noise, Signal (X3DH / Double Ratchet) | `protocol AKE`, `State` (session/ratchet state), `corruption_model { timing: Adaptive(erasures: true) }`, `OnCorrupt` session-key reveal | `L1`, `L2`, `L3` | `Prob`, `State`, `Net`, `Oracle`, `Abort` |
| **22** | Threshold Cryptography | Shamir/Feldman/Pedersen VSS, Distributed Key Generation (DKG), Threshold ElGamal/BLS/Schnorr (FROST), Proactive secret sharing | `protocol DKG / ThresholdSign`, `parties P[1..n]`, `BroadcastChan`, `corruption_model { threshold: t < n/2, behavior: Malicious }` | `L2`, `L3` | `Prob`, `State`, `Net`, `Abort` |
| **23** | Secure Multi-Party Computation | UC / standalone ideal-real simulation, Oblivious Transfer (OT), Yao's Garbled Circuits, GMW, BGW, Beaver triples, SPDZ, PSI | `functionality F_OT / F_MPC`, `protocol Π realizes F`, `uses` subcomponent nesting, `corruption_model { SemiHonest | Malicious }` | `L1`, `L2`, `L3` | `Prob`, `State`, `Net`, `Abort`, `Leak` |

---

## 4. Modern Research Frontiers Coverage Matrix

To guarantee ProofOven is built for **frontier research** (not merely textbook canon), every active modern research domain is mapped below to its exact language, IR, and extensibility mechanisms.

### 4.1 Post-Quantum Cryptography (PQC)

| Subfield / Schemes | Mathematical & Algorithmic Requirements | ProofOven Native Support |
| :--- | :--- | :--- |
| **Module-LWE / Module-SIS** (ML-KEM / Kyber, ML-DSA / Dilithium) | Cyclotomic rings $R_q = \mathbb{Z}_q[X]/(X^n+1)$, NTT/INTT, Centered Binomial (`CBD<η>`), `Compress`/`Decompress`, rejection sampling (`Abort` + loop), $\ell_\infty / \ell_2$ norm checks | `PolyRing<Zq<q>, X^n+1>`, `Module<R, k>`, `NttTransform`, `CBD`, `NormCheck`, `Oracle<H, QROM>`, `Adversary<QPT>` |
| **NTRU & Lattice Trapdoors** (Falcon, Hawk, GPV) | NTRU quotient ring inversion, FFT over $\mathbb{R}[X]/(X^n+1)$, exact/approximate discrete Gaussian sampling (`DiscreteGaussian<σ, c>`), Gram-Schmidt orthogonalization, Rényi divergence bounds | `algebra NtruRing`, `Trapdoor<A>`, `DiscreteGaussian`, custom `DistSpec`, Rényi divergence proof lemma in Lean 4 |
| **Code-Based** (Classic McEliece, HQC, BIKE) | Binary Goppa codes, quasi-cyclic MDPC codes, Hamming & Rank metric error vectors (`WeightBounded<w>`), syndrome decoding $H \cdot e^T$, Gabidulin codes over $\mathbb{F}_{q^m}$ | `AlgebraKind::LinearCode`, `GF2<m, poly>`, `Matrix<GF2, k, n>`, `UniformWeight<w>` sampler, `assumption SyndromeDecoding / RankSD` |
| **Isogeny-Based** (CSIDH, SQIsign, FESTA) | Supersingular elliptic curves over $\mathbb{F}_{p^2}$, class group action $[\mathfrak{a}] \star E$, Vélu/$\sqrt{\text{élu}}$ isogeny evaluation, quaternion maximal orders & Deuring correspondence | User-extensible `algebra IsogenyGraph<ExtField<Zq<p>, 2, X^2+1>>` + `@kernel(rust=..., lean=...)`, `assumption GAIP / EndRing` |
| **Hash-Based** (SLH-DSA / SPHINCS+, XMSS, LMS) | Tweaked hash functions, WOTS+, FORS, hypertrees, stateful vs. stateless signing, QROM security | `Bits<n>`, `State` (enforcing one-time state advance via `AffineClassical`), `Oracle<H, QROM>` |

### 4.2 Quantum Cryptography

| Subfield / Protocols | Formal & Operational Requirements | ProofOven Native Support |
| :--- | :--- | :--- |
| **QROM Reductions** (FO-QROM, Fiat-Shamir in QROM, O2H, Zhandry Compressed Oracle) | Superposition queries $U_H|x\rangle|y\rangle = |x\rangle|y \oplus H(x)\rangle$, database-register compressed oracle state, semi-classical O2H measurement puncturing | `Oracle<H, QROM { compressed: true }>`, `QOracleApply`, `QReg<n>`, `Adversary<QPT>`, Lean 4 compressed-oracle tactic library |
| **Quantum Key Distribution** (BB84, E91, DI-QKD) | Linear qubits, prepare/measure in $Z$/$X$ bases, EPR pairs, CHSH Bell test, untrusted quantum channels, authenticated classical channels, smooth min-entropy & privacy amplification | `Qubit` (linear `QType`), `QuantumChan`, `AuthChan`, `measure`, `Adversary<Unbounded>`, `QuantumMixed` CPTP semantics |
| **Quantum Money, Copy-Protection & Commitments** | No-cloning security games (1-to-2 counterfeiting adversary), subspace states, Pseudo-Random States (PRS) / Unitaries (PRU), EFI pairs, quantum binding/hiding | Linear `QReg<n>` prevents accidental cloning in honest code; `game Counterfeit(adv: Adversary<QPT>) -> (QReg<n>, QReg<n>)`, `Unitary<n>` |
| **Classical Verification of Quantum Computation** (Mahadev, Brakerski et al.) | Trapdoor Claw-Free Functions (TCFs) from LWE, quantum prover + classical verifier interactive protocol, adaptive hardcore bit | Hybrid `protocol` combining `party Prover ! Quantum` + `party Verifier ! Prob` (classical) + `Module<Rq, k>` LWE TCFs |

### 4.3 Indistinguishability Obfuscation (iO) & Functional Cryptography

| Subfield / Constructions | Formal Requirements | ProofOven Native Support |
| :--- | :--- | :--- |
| **Indistinguishability Obfuscation (iO)** | Circuit representation as first-class values (`Circuit<In, Out>`), functional equivalence precondition (`forall x, C0(x) == C1(x)`), size padding `|C0| == |C1|` | `BitWordFn` reified as `Circuit<In, Out>` in `ProtoIR`, logical precondition guards in `game iO_Security` |
| **Punctured / Constrained PRFs & Witness Encryption** | Key puncturing at point $x^*$ (`Puncture(k, x*)`), hybrid programming over exponential/polynomial domains, NP-relation witness decryption | `scheme PuncturablePRF`, `scheme WitnessEnc`, `Oracle` hybrid games |
| **Jain–Lin–Sahai (JLS) iO Construction** | Multi-assumption reduction combining SXDH (Type III pairings) + LWE + LPN over prime fields + $\mathrm{NC}^0$ PRG | Multi-algebra module combining `BilinearPairing`, `Matrix<Zq<q>, m, n>`, `BitWordIR` locality-bounded `NC0` circuit annotation |

### 4.4 ZKP, SNARKs, SNARGs, Bulletproofs, IOPs & $\Sigma$-Protocols

| Subfield / Schemes | Formal & Structural Requirements | ProofOven Native Support |
| :--- | :--- | :--- |
| **Arithmetizations** (R1CS, PLONKish, AIR, CCS) | First-class constraint system types over prime fields $\mathbb{F}_p$, witness/instance split, custom gates & lookup tables | `scheme Relation<Inst, Wit>`, `Field<p>`, `Matrix<Zq<p>, m, n>`, `table` lookups |
| **Polynomial Commitment Schemes** (KZG, FRI, IPA/Bulletproofs, Brakedown, BaseFold) | Univariate/multilinear polynomials, pairing checks (`e(C, [1]_2)`), Reed-Solomon proximity & Merkle oracle queries (IOP), recursive halving | `PolyRing<Zq<p>>`, `BilinearPairing`, `CyclicGroup` `MultiExp`, `Oracle<IOP_Orac, Classical>`, `Cost { comm_bits, rounds }` |
| **Folding & Recursive SNARKs** (Nova, HyperNova, ProtoStar, IVC) | Relaxed R1CS/CCS instance folding, recursive verifier circuit invocation, cycle of elliptic curves (Pasta / Grumpkin-BN254) | Parameterized `module IVC<E1: EllipticCurve, E2: EllipticCurve>`, nested `scheme` composition |
| **Knowledge Soundness & Extraction Models** | Algebraic Group Model (AGM — adversary outputs linear representation coefficients), ROM rewinding / forking, straight-line extraction | `Oracle<G, AlgebraicGroup>`, `AssumptionKind::Knowledge`, `Extractor` role in `ProtoIR` |

### 4.5 Time-Lock Puzzles (TLP) & Verifiable Delay Functions (VDFs)

| Subfield / Schemes | Formal Requirements | ProofOven Native Support |
| :--- | :--- | :--- |
| **Repeated Squaring TLPs & VDFs** (RSW96, Wesolowski, Pietrzak, Class-Group VDFs) | Hidden-order groups ($\mathbb{Z}_N^*$, imaginary quadratic class groups $\mathrm{Cl}(\Delta)$), sequential squaring $x^{2^T}$, succinct $\log T$ or $O(1)$ verification proofs | `algebra HiddenOrderGroup` / `ClassGroup<Δ>`, `Cost { seq_depth: T, par_width: Poly(λ) }`, `AdversaryClass::DepthBounded { seq_depth: T - o(T), par_width }` |
| **Homomorphic TLPs & Timed Commitments** | Homomorphic combination of puzzles without solving, non-malleable opening proofs | `scheme TLP / VDF`, `Oracle<H, ROM>`, sequentiality `assumption RSW` |

### 4.6 MPC, 2PC, PSI, FHE, ABE & FE

| Subfield / Schemes | Formal Requirements | ProofOven Native Support |
| :--- | :--- | :--- |
| **2PC & MPC** (Yao / Half-Gates, GMW, BGW, SPDZ / Overdrive, OT & Silent OT / PCG) | Ideal functionalities ($\mathcal{F}_{\text{OT}}, \mathcal{F}_{\text{OLE}}, \mathcal{F}_{\text{VOLE}}, \mathcal{F}_{\text{MPC}}$), authenticated secret sharing $[x] = (x_i, \alpha \cdot x_i)$, malicious MAC checks (`Abort`), preprocessing/online split | `functionality`, `protocol ... uses F_OT`, `Array<Zq<p>, n>` shares, `corruption_model { Malicious | SemiHonest | Covert, Static | Adaptive }` |
| **PSI / PSI-CA / PSI-SUM / Circuit-PSI** | Imbalanced set sizes ($m \ll n$), OPRF, Oblivious Key-Value Stores (OKVS), Cuckoo hashing, homomorphic ElGamal/Paillier tallying, leakage of set cardinalities | `Set<Elem, n>`, `functionality F_PSI_CA` / `F_PSI_SUM` with `leakage { sizes }`, `protocol` multi-round message passing + nested `F_RO` & `ElGamal` |
| **FHE** (BGV, BFV, CKKS, TFHE) | RLWE/LWE ciphertexts, leveled modulus switching, key-switching, blind rotation (TFHE), bootstrapping, **noise-budget tracking**, **CKKS approximate decryption error** ($\| \mathrm{Dec}(c) - m \|_\infty \le \epsilon$) | `PolyRing<Zq<q_l>, X^n+1>` leveled modulus chain, `NormCheck` noise invariants, `Real`/complex `C` approximate correctness predicate for CKKS |
| **ABE & FE** (KP-ABE, CP-ABE, IPFE, QFE, MIFE) | Access policies as Linear Secret Sharing Scheme (LSSS) matrices, monotone span programs, selective vs. adaptive key-query games (`Oracle<KeyGen>` with policy admissibility predicate) | `Matrix<Zq<p>, l, n>` LSSS policies, `BilinearPairing` or `Module<Rq, k>`, `game IND_ADAPTIVE_ABE` with admissibility guard |

### 4.7 Privacy-Preserving Machine Learning (PPML)

| Subfield / Techniques | Formal Requirements | ProofOven Native Support |
| :--- | :--- | :--- |
| **FHE & Hybrid MPC/FHE Inference** (Gazelle, Cheetah, CrypTFlow2, Orion) | Multi-dimensional quantized ring tensors (`Tensor<Zq<2^64>, [B, C, H, W]`), fixed-point scaling (`FixedPoint<64, f>`), linear layers via RLWE/Beaver triples + non-linear ReLU/Softmax/GeLU via Garbled Circuits / FSS / Chebyshev polynomials | `Tensor<R, shape>` (sugar over `Array`/`Module`), `protocol HybridInfer uses F_HE, F_GC, F_FSS`, concrete `Cost { comm_bits, rounds }` tracking |
| **Differential Privacy & DP-SGD** | $(\varepsilon, \delta)$-DP, Rényi DP ($\text{RDP}(\alpha, \varepsilon)$), Gaussian & Laplace mechanisms, subsampling amplification, advanced composition | First-class graded effect `DP<ε, δ>` (composing additively / via RDP moments accountant across loops & queries), `DiscreteGaussian` / `Laplace` samplers |
| **Verifiable ML (zkML)** | Proving correct inference $y = M_W(x)$ inside a SNARK/IOP without revealing weights $W$ or input $x$ | Composes `Tensor<Zq<p>, shape>` fixed-point forward pass directly into `scheme SNARK` `Relation` |

---

## 5. Expressiveness Stress-Tests & Design Invariants

The table below verifies the six hardest cross-cutting stress-tests in cryptographic formalization and documents how Module 1 resolves each cleanly without compiler hacks:

| # | Stress-Test Challenge | Why Naive DSLs Fail | ProofOven Module 1 Solution |
| :-: | :--- | :--- | :--- |
| **1** | **Mixed-Level Hybrid Schemes** (e.g., TLS 1.3 or ML-KEM-AEAD combining AES-GCM + SHA3 + ML-KEM + X25519 + reactive state machine) | Bit-level tools cannot express UC protocols; protocol tools treat symmetric primitives as opaque black boxes | **3-Layer Unified IR**: `ProtoIR` invokes `AlgLatQIR` (ML-KEM / X25519) and `BitWordIR` (AES-GCM / SHA3) via typed cross-layer `CallAlg` / `CallBitWord` nodes |
| **2** | **QROM Superposition & No-Cloning** | Treating quantum oracles as classical functions breaks soundness (e.g., rewinding fails; copying qubits is unphysical) | **Linear `QType` context $\Delta$** statically forbids cloning; `Oracle<H, QROM>` separates classical vs. quantum query semantics at the type level |
| **3** | **Sequential Depth vs. Parallel Width (VDFs / TLPs)** | Standard polynomial-time (`PPT`) adversaries cannot distinguish $T$ sequential squarings from $T$ parallel gates | **Structured `CostGrade`** explicitly separates `seq_depth` from `par_width` and `time`, enabling `AdversaryClass::DepthBounded` |
| **4** | **Adaptive Corruptions & Erasures** (AKE, Forward Secrecy, Proactive Threshold) | Static party views cannot model mid-protocol compromise or secure state deletion | `CorruptionTiming::Adaptive { erasures: bool }` + `OnCorrupt` handler + explicit `erase(var)` consuming `AffineClassical` state |
| **5** | **Approximate Correctness & Noise Growth** (CKKS FHE, Lattice Decryption Failure) | Exact equality `Dec(Enc(m)) == m` fails for CKKS and lattice schemes with negligible decryption failure $\delta$ | Probabilistic correctness predicates (`Pr[Dec(Enc(m)) != m] <= δ`) and norm-bounded predicates (`\|Dec(c) - m\|_\infty <= ε`) in `TheoremIr` |
| **6** | **Uninvented Future Primitives** (e.g., novel post-quantum assumptions, new IOPs, new PPML mechanisms) | Hardcoded compiler primitives require forking the compiler for every new IACR paper | Open-world `algebra`, `assumption`, `oracle_model`, `scheme`, and `@kernel` plugin hooks—all domain libraries live in `.oven` user space |
