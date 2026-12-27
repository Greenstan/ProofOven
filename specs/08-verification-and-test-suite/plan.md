# Module 08: Comprehensive Verification, Soundness, Cross-Tool Benchmark & Exotic Completeness Test Suite

**Status:** Architectural Specification (v1.0)  
**Target Path:** `specs/08-verification-and-test-suite/plan.md`  
**Companion Matrix:** [`benchmark-and-exotic-matrix.md`](benchmark-and-exotic-matrix.md)  
**Scope:** End-to-end verification of Modules 01–07 (`proofoven-syntax`, `proofoven-ir`, `proofoven-eval`, `proofoven-rewrite`, `proofoven-prover`, `proofoven-cryptanalysis`, `proofoven-lean-bridge`, `proofoven-latex`, `proofoven-gui-core`, `proofoven-cli`) and the Lean 4 certifying core (`ProofOven.Kernel`, `ProofOven.Quantum`, `ProofOven.Interop.VCVio`, `ProofOven.Metatheory`).

---

## 0. Executive Summary & Verification Thesis

A cryptographic proof checker and cryptanalysis platform that occasionally accepts a flawed proof, misses a known attack, miscalculates bit-security, or silently drifts between spec, execution, and LaTeX is **worse than no tool at all**: it confers false mathematical certainty. Module 08 defines ProofOven's **Four-Pillar Verification & Benchmarking Architecture** so that every claim made by ProofOven is continuously audited by machine-checked metatheory, adversarial mutation testing, ground-truth cryptographic test suites, and reproducible head-to-head benchmarks.

```mermaid
flowchart TB
    subgraph P1["Pillar 1: Language Soundness & Mutation Testing"]
        M1["Lean 4 Metatheory\n(BitWordIR / AlgLatQIR / ProtoIR,\nE-Graph Rewrites, No-Cloning, Cost, LRAT)"]
        M2["Adversarial Mutation Harness\n(14+ Soundness Mutants → 100% Kill Gate)"]
        M3["Differential Execution & KATs\n(NIST ACVP, RFC, Wycheproof,\nRustCrypto / Cryptol / SageMath, Round-Trip)"]
    end

    subgraph P2["Pillar 2: Tri-Spectrum Crypto Suite"]
        T1["Broken Tier\n(FAIL + Re-Executed Concrete Attack Witness)"]
        T2["Weak / Marginal Tier\n(Exact Sub-128-Bit Cost, Tightness, Stat Bound)"]
        T3["Strong Tier\n(KAT Pass + Perfect IT / ≥128–256-Bit Lean Cert)"]
    end

    subgraph P3["Pillar 3: Cross-Tool Benchmark Harness"]
        B1["Docker / Nix Reproducible Runner\n(19 Peer Tools: Provers, Exec, Cryptanalysis)"]
        B2["8 Core Metrics + Statistical Gates\n(LOC, Cold/Inc Time, RSS, Auto%, Ops/s, TTFA, LRAT)"]
    end

    subgraph P4["Pillar 4: Exotic Completeness Suite"]
        E1["24 Unorthodox / Frontier Protocols\n(iO, QKD, VDF, ORAM, FROST, Nova, Anamorphic, PPML)"]
        E2["5-Axis Completeness Rubric (0–20)\n(Zero Compiler Escape Hatches)"]
    end

    P1 & P2 & P3 & P4 --> CI["3-Tier CI Enforcement\n(PR Fast <8m | Nightly Full <60m | Weekly Bench <6h)"]
```

**Non-Negotiable Verification Invariants:**
1. **Zero Unverified Rewrites or Silent Axioms:** Every `egg`/`egglog` rewrite rule in `proofoven-rewrite` has a mechanized Lean 4 soundness proof in `ProofOven.Metatheory.RewriteSoundness`. Every certified theorem passes an automated `#print axioms` gate forbidding `sorryAx` and undocumented axioms.
2. **Zero False Positives on Broken Protocols (100% Mutation Kill Rate):** Soundness-critical mutation operators injected into valid protocols and proofs must *deterministically* fail verification with the exact expected diagnostic code.
3. **Zero False Positives on Attacks:** Every `AttackWitness` emitted by `proofoven-cryptanalysis` (`po-nt-algebra`, `po-sym-search`, `po-proto-falsify`) is independently re-executed against `proofoven-eval` before a test passes.
4. **Zero Silent Drift Across Representations:** Canonical BLAKE3 digests `H(Π)` guarantee bit-for-bit identity across `.oven` source, `TypedIR`, visual studio graph, Lean 4 security experiment, and exported `cryptocode`/TikZ LaTeX.

---

## 1. Pillar 1 — Language Soundness, Compiler Verification & Mutation Testing (Using Lean 4)

### 1.1 Lean 4 Metatheory & Kernel-Checked Soundness (`lean/ProofOven/Metatheory/`)

Rather than trusting informal prose arguments for the Rust compiler and proof-search engine, ProofOven formalizes the metatheory of its three IR layers and certifying interfaces directly in **Lean 4 + Mathlib4** under `lean/ProofOven/Metatheory/`.

| Lean 4 Module | Formalized Property | Key Machine-Checked Theorems |
| :--- | :--- | :--- |
| `BitWordSem.lean` | Denotational & bit-exact operational semantics of `BitWordIR` (`Bits<n>`, S-box LUTs, ARX `ModAdd`/`Xor`/`RotL`, $\mathbb{F}_{2^n}$, constant-time taint flags). | `eval_bitword_det`: deterministic evaluation; `ct_noninterference`: secret-tainted values never influence branch conditions or memory indices; `sat_milp_encoding_sound`: CNF/MILP S-box DDT/LAT & Lipmaa–Moriai `xdp+` encodings over-approximate concrete trail transitions. |
| `AlgLatQSem.lean` | Denotational semantics of `AlgLatQIR` (finite fields, polynomial rings `PolyRing<Zq<q>, f>`, elliptic groups/pairings, discrete Gaussians, cq-states & Kraus CPTNI superoperators via `ProofOven.Quantum.DensitySem`). | `ring_ntt_equiv`: NTT multiplication equals schoolbook ring multiplication; `kraus_trace_nonincreasing`: every well-typed quantum operation preserves positive semidefiniteness and $\text{Tr}(\mathcal{E}(\rho)) \le \text{Tr}(\rho)$; `pq_classical_lift_sound`: exact/TVD equivalence of classical packages lifts to quantum distinguishers. |
| `ProtoSem.lean` | Operational and `SPMF` denotational semantics of `ProtoIR` (`StatePkg`, `GradedComp`, multi-party schedulers, corruption wrappers, UC environment composition). | `ssp_comp_assoc`, `ssp_par_disjoint_comm`, `ssp_whiskering`, `fundamental_lemma_sound`, `delta_round_hybrid_sound`, `uc_subfunctionality_compose`. |
| `RewriteSoundness.lean` | Soundness of **every** E-graph rewrite rule registered in `proofoven-rewrite` (`CryptoLang`). | For every rule `r ∈ RewriteRegistry`: `theorem rule_r_sound : SideCond r P → evalDist (run D P) = evalDist (run D (apply r P))` (or exact TVD/bad-event bound for lossy rules). |
| `LinearQuantumSoundness.lean` | Linear/affine ownership type-soundness for quantum registers (`Qubit`, `QReg<n>`). | `linear_preservation` & `linear_progress`: well-typed `AlgLatQIR` contexts split disjointly across tensor/composition; **No-Cloning Theorem (`no_cloning_static`)** proving no well-typed term duplicates an arbitrary linear qubit handle, and **No-Silent-Discard (`no_implicit_discard`)** requiring explicit `measure` or `trace_out`. |
| `GradedCostSoundness.lean` | Soundness and monotonicity of static resource grades (`ResourceGrade`: ops, sequential depth, parallel width, per-oracle queries, qubit count). | `trace_cost_le_static_grade`: every concrete execution trace of `GradedComp` respects its static `ResourceGrade`; `cost_monotone_under_comp`: composing `C ∘ P` bounds compute by $t_C + t_P$ and queries by $\phi_C(q_P)$; `reduction_overhead_exact`: exported `BoundAST` overheads match Lean's `tick` count. |
| `LRATSoundness.lean` | Soundness of cryptanalytic lower-bound certificates (`proofoven-lean-bridge::lrat_cert`). | Wraps Lean 4's verified `Std.Tactic.BVDecide.LRAT` checker: `lrat_unsat_implies_no_trail_lt_W` proving that UNSAT of the SAT active-S-box formula entails `MinTrailActiveSBoxes ≥ B` (single-characteristic / Markov bound) in `BitWordSem`. |
| `VCVioBridgeSoundness.lean` | Bidirectional semantic fidelity of `ProofOven.Interop.VCVio`. | `toOracleComp_evalDist_eq` & `ofOracleComp_evalDist_eq`: exact `SPMF` preservation across stateless/single-oracle game translation between `StatePkg` and `VCVio`'s `OracleComp`. |
| `AxiomAudit.lean` | Meta-level TCB hygiene verification. | Automated Lean 4 elaborator check over every exported kernel theorem verifying `#print axioms` contains *only* standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`) plus explicitly whitelisted, tagged Phase-4 `AuditedQromLayer1` axioms (until discharged in Phase 5 Layer 2 `DensitySem.lean`). |

#### Rewrite Registry CI Lock (Zero Unproved Rewrites)
To prevent `proofoven-rewrite` from ever accumulating an unverified `egg`/`egglog` rule, `proofoven-rewrite` exports its rule manifest (`rewrites.manifest.json`, containing rule ID, LHS/RHS patterns, side-conditions, and BLAKE3 hash) at build time. A CI check parses `lean/ProofOven/Metatheory/RewriteSoundness.lean` and asserts a **1-to-1 bijection** between registered Rust rewrite IDs and Lean 4 theorems proven without `sorry`.

```lean
-- Example contract enforced for every registered E-graph rewrite rule
@[proofoven_rewrite_sound "rw_otp_mask_elim"]
theorem rw_otp_mask_elim_sound
    {n : Nat} (m : BitVec n) :
    (do let k ← uniformBitVec n; pure (k ^^^ m)) = uniformBitVec n := by
  -- Machine-checked bijection on BitVec n in Mathlib PMF
  ...

-- Example linear quantum type-soundness invariant
theorem linear_quantum_no_cloning
    {Γ : LinCtx} {e : AlgLatQTerm} {τ : Ty}
    (ht : HasType Γ e τ) (hq : IsLinearQuantumVar Γ x) :
    freeVarMultiplicity x e = 1 ∨ ExplicitlyMeasuredOrTraced x e := by
  ...
```

#### Compiler Lowering & Translation Validation
- **Frontend → IR Translation Validation:** Every lowering pass (`.oven` AST → HIR → `BitWordIR`/`AlgLatQIR`/`ProtoIR`) is tested via differential semantic evaluation on randomized well-typed programs (`proptest` generator over grammar fragments) verifying identical `PartyView` transcripts and output distributions before and after IR optimization.
- **Optional Rust Codegen Verification (`Aeneas` / `Charon`):** For stdlib primitives compiled to native Rust via `proofoven-cli codegen-rust`, CI runs `Charon` → `Aeneas` → Lean 4 equivalence checks against the `BitWordSem`/`AlgLatQSem` specification.

---

### 1.2 Negative & Mutation Testing Harness (`tests/mutation/` — Zero False Positives)

Proof systems often pass all positive tests while hiding subtle soundness bugs (vacuous premises, unguarded simplifications, broken adequacy checks). ProofOven runs an automated **Adversarial Mutation Harness** (`proofoven mutate`) that takes certified golden protocols/proofs, injects targeted cryptographic and proof-system defects, and asserts **100% deterministic rejection** with the exact expected diagnostic code and witness class.

#### Mandatory Soundness Mutation Operators

| Mutant ID | Target Golden Artifact(s) | Injected Defect | Required Blocking Stage | Expected Diagnostic Code | Expected Witness / Action |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`MUT-ZKP-DROP`** | `PSI-CA`, Schnorr-augmented MPC | Delete `zkpVfy(π, stmt)` check on server/verifier message handler | Adequacy Gate / Prover + `po-proto-falsify` | `E_PROOF_SIM_FAIL` + `W_MISSING_ZKP_VFY` | Re-executed malicious-client forging trace breaking ideal cardinality |
| **`MUT-ASSUMP-DROP`** | `ElGamal`, `PRF→IND-CPA`, `ML-KEM` | Drop a required assumption term from `assumptions` list (e.g., remove `DDH` or `MLWE`) | Prover + Lean 4 Kernel | `E_PROVER_UNSAT_OBLIGATION` / `E_LEAN_UNKNOWN_ASSUMP` | Unresolved leaf node highlighted in Proof DAG |
| **`MUT-WEAKEN-PRIM`** | `PSI-CA`, `ML-KEM-FO` | Downgrade `KnowledgeSoundness` → `Soundness`, `IND-CCA2` → `IND-CPA`, or `QROM` → `ROM` under quantum threat | Adequacy Gate 3 | `E_ADEQ_WEAK_PRIMITIVE` / `E_ADEQ_QUANTUM_RO_MISMATCH` | Exact missing capability (`Extract`, `DecOracle`, `QOracle`) |
| **`MUT-PSICA-QUARTER`** | Reactive `PSI-CA` | Inject the `1/4` guessing/reduction bug (miscomputing distinguishing advantage factor / unconditioned event) | `ReductionFalsifier` + Lean 4 Kernel | `E_REDUCTION_FALSIFIED` / `E_LEAN_BOUND_MISMATCH` | Finite-domain adversary counterexample violating claimed inequality |
| **`MUT-ROUND-COLLAPSE`** | `PSI-CA`, `DoubleRatchet` | Collapse stateful multi-round reactive `F` (`Setup`/`Update`/`Query`) into a single-round stateless IND game | Adequacy Gate 1 | `E_ADEQ_STATEFUL_COLLAPSE` | Lists stateful fields & cross-round data-dependence cycle |
| **`MUT-TOY-DRIFT`** | `AES-GCM`, `PSI-CA`, `ML-KEM` | Substitute simplified `Π_toy` (removing domain tag, padding, or error branch) inside security experiment | Adequacy Gate 2 | `E_ADEQ_PROTOCOL_IDENTITY_MISMATCH` | Reports mismatched BLAKE3 digests `H(Π)` vs. `H(Π_toy)` |
| **`MUT-FS-OMIT`** | `Schnorr-FS`, `Bulletproofs`, `PLONK` | Omit public statement, CRS, or first-round commitment from Fiat–Shamir hash input (Frozen Heart) | `po-proto-falsify` + Prover | `E_FS_WEAK_TRANSCRIPT` | Re-executed forged proof for false statement without witness |
| **`MUT-NONCE-REUSE`** | `AES-GCM`, `ChaCha20-Poly1305`, `ECDSA` | Reuse nonce/IV across two distinct calls to `Enc` or `Sign` | `po-proto-falsify` + `po-nt-algebra` | `E_NONCE_REUSE` + `W_KEY_OR_AUTH_BROKEN` | Recovered GHASH key $H$ / Poly1305 $r$ / ECDSA private key $d$ |
| **`MUT-QUBIT-CLONE`** | `BB84`, `QuantumMoney`, `QROM` | Duplicate linear `Qubit`/`QReg<n>` variable or read classical `RO.query_list` inside `QROM` | Typechecker (`proofoven-ir`) / Adequacy Gate 3 | `E_TYPE_LINEAR_USE_AFTER_MOVE` / `E_ADEQ_QROM_CLASSICAL_INSPECT` | Exact span of second linear use or forbidden classical RO trapdoor |
| **`MUT-SIM-LEAK`** | `PSI-CA`, `Shamir-MPC` | Simulator reads honest party's private input or honest randomness directly | Adequacy Gate 4 + Lean 4 | `E_ADEQ_SIM_ISOLATION_VIOLATION` | Taint flow path from honest state to simulator output |
| **`MUT-DOMSEP-COLLIDE`** | `ML-KEM-FO`, `BLS-Sig` | Set identical domain separation prefixes on two nominally independent RO instances $H_1, H_2$ | Adequacy Gate 3 | `E_ADEQ_DOMAIN_SEP_COLLISION` | Colliding prefix literal & both call sites |
| **`MUT-COST-UNDERCOUNT`** | Any computational reduction | Drop a `tick` / oracle query count in exported `ResourceGrade` or claim tight loss $L = 1$ for a $\delta$-round hybrid | Lean 4 Kernel (`GradedCostSoundness`) | `E_LEAN_COST_MISMATCH` | Exact expected vs. claimed resource polynomial |
| **`MUT-LRAT-CORRUPT`** | `AES-4r`, `PRESENT-5r` | Flip a literal/clause ID in an LRAT proof | `proofoven-lean-bridge::lrat_cert` (`Std.Tactic.BVDecide.LRAT`) | `E_LEAN_LRAT_INVALID` | Failing clause step index in Lean LRAT verifier |
| **`MUT-REPLAY-GUARD`** | `PSI-CA`, `TLS-1.3-HS` | Strip session ID / round counter / challenge nonce check in party handler | `po-proto-falsify` (Horn/MSR) | `E_PROTO_REPLAY_FOUND` | Executable multi-session replay trace |

**Mutation Harness Execution Contract:**
- Every mutant runs in an isolated sandboxed workspace with deterministic seed (`--seed 0x50524F4F46`).
- A mutant **fails the test suite (kills CI)** if: (a) ProofOven accepts it (`Verified`), (b) ProofOven crashes/panics without a structured diagnostic, or (c) ProofOven rejects it with an *unrelated* error (e.g., syntax error instead of `E_ADEQ_STATEFUL_COLLAPSE`).
- **Required Mutation Kill Rate:** **100.0%** on all soundness-critical mutants in PR and Nightly CI.

---

### 1.3 Differential Execution, KAT Verification & Bidirectional Round-Trip Tests

#### Known-Answer Test (KAT) & Edge-Case Vector Ingestion (`tests/kat/`)
ProofOven's Rust execution runtime (`proofoven-eval`) and native stdlib primitives are continuously checked against pinned, checksum-verified vector bundles:

| Vector Corpus | Pinned Coverage | Assertion Contract |
| :--- | :--- | :--- |
| **NIST CAVP / ACVP** | AES-128/192/256 (ECB/CBC/CTR/GCM), SHA-256/512, SHA3-256/512, SHAKE128/256, HMAC, HKDF, ECDSA (P-256/P-384), Ed25519, RSA-OAEP/PSS, **FIPS 203 (ML-KEM-512/768/1024)**, **FIPS 204 (ML-DSA-44/65/87)**, **FIPS 205 (SLH-DSA)**, **SP 800-232 (Ascon)** | 100% bit-exact output match on all valid vectors; exact rejection on all invalid decapsulation/verification vectors (including implicit rejection values in ML-KEM). |
| **IETF RFC Vectors** | RFC 7748 (X25519/X448), RFC 8032 (Ed25519/Ed448), RFC 8439 (ChaCha20-Poly1305), RFC 9380 (Hash-to-Curve BLS12-381), RFC 9591 (FROST), BLAKE3 official vectors, Poseidon2 reference vectors | Bit-exact match on key agreement, signatures, tags, intermediate round states, and hash-to-curve coordinates. |
| **Google Wycheproof** | Malformed DER/ASN.1, small-subgroup & low-order curve points, non-canonical scalars ($s \ge n$), point-at-infinity, short/long GCM tags, padding edge cases, malleable ECDSA/EdDSA signatures | 100% match on `valid` / `invalid` / `acceptable` classifications; zero panics or silent coercions. |

#### Differential Cross-Execution Oracles
Using `proptest` (randomized valid inputs + edge-case generators) and `cargo-fuzz` (nightly):
1. **`proofoven-eval` vs. `RustCrypto` / `arkworks` / `curve25519-dalek`:** Direct in-process differential check for symmetric ciphers, hashes, AEAD, ECC, pairings, and PQC.
2. **`proofoven-eval` (`BitWordIR`) vs. `Cryptol`:** Batch differential evaluation on bit-level SPN/Feistel/ARX round functions (AES, DES, PRESENT, SPECK, ChaCha, Keccak, Ascon) verifying bit-for-bit identical round traces.
3. **`proofoven-eval` (`AlgLatQIR`) vs. `SageMath`:** Out-of-process worker differential check for polynomial rings $\mathbb{Z}_q[X]/(X^n+1)$, NTTs, finite-field extensions, pairings, and lattice arithmetic.
4. **`proofoven-eval` vs. Executable Lean Reference Semantics (`BitWordSem`/`AlgLatQSem`/`ProtoSem` `#eval`):** Closes the dual-lowering TCB gap by differentially verifying identical outputs and `PartyView` transcripts on small KAT and `proptest` instances in Tier-1 PR CI.
5. **`proofoven-eval` GPU (`wgpu`/WGSL & opt. CUDA) vs. CPU (`rayon`/`pulp`) Differential Check *(Phase 3–5)*:** Verifies bit-exact output parity between GPU-accelerated Tier-A stdlib kernels (MSM/NTT/batch-exp/Merkle/FHE) and Tier-B WGSL-compiled `BitWordIR` ciphers/sweeps against the CPU reference backend, plus graceful `W_GPU_FALLBACK_CPU` on sequential/stateful code.

#### Lossless Round-Trip Invariants (`tests/roundtrip/`)
1. **`.oven` ↔ CST (`proofoven-syntax`):** `format(parse_cst(src)) == src` (exact byte preservation including comments/whitespace) and `lower(parse_cst(pretty(parse_cst(src)))) == lower(parse_cst(src))`.
2. **`.oven` ↔ Visual Studio Composer (`proofoven-gui-core`):** Every canonical benchmark protocol is loaded into the Visual Composer graph representation (Module 07), serialized back to `.oven`, and re-lowered to `TypedIR`. Assertion: `BLAKE3(TypedIR_original) == BLAKE3(TypedIR_roundtrip)`.
3. **`.oven` + Lean `BoundAST` → LaTeX (`proofoven-latex`):** Generated `.tex` files (`cryptocode`, `algorithm2e`, TikZ sequence/dataflow diagrams, bound tables) must:
   - Embed the exact provenance comment `% proofoven-ir-blake3: <digest>` and `% proofoven-lean-cert: <digest>`,
   - Compile with zero errors and zero overfull-math-fatal warnings under pinned `tectonic` / `latexmk -pdf`,
   - Pass structural AST-to-LaTeX fidelity checks (no omitted rounds, variables, or advantage terms).

---

### 1.4 Phase 0–1 Multi-Scenario Algorithm, Individual Syntax-Feature & Large-File Stress Suite (`tests/phase01/`)

To ensure the `.oven` language and Phase 0–1 runtime are rock-solid, fast, and genuinely pleasant to write before Phase 2 proof automation builds on top, `tests/phase01/` enforces three dedicated test batteries covering **correctness**, **performance**, and **elegance/readability**.

#### A. Multi-Scenario Algorithm Test Matrix (`tests/phase01/algorithms/`)

Every Phase 0–1 cipher and protocol is tested across **7 distinct scenario families** (not just single happy-path vectors):

| Target Algorithm / Protocol | S1: Exact KAT & Edge Cases | S2: Seeded Random Sweeps (`<-$`) | S3: Algorithmic Input Generators (`<- gen`) | S4: Concrete vs. `stub` (`using`) | S5: Adversarial / `oven bake` | S6: Multi-Round Logs & Trace | S7: `eval`/`repl` & `bench` (`time`/`bigo`) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **Caesar Cipher** (`BRK-19`) | `"HELLO"` +3 → `"KHOOR"`, shift `0`/`25`, empty & 1-char, wraparound | 10k random `(pt, k)` round-trip `dec(enc(pt, k), k) == pt` | Length-sweep generator `len = 1..4096` + skewed English-freq generator | Direct `Z_26` vs. abstract `Group` shift | `🔥 BURNT`: exhaustive 26-key & chi-squared freq recovery witness | `print`/`assert` step log | `oven eval` one-liner + `bench` (`O(n)` + ns/op) |
| **Vigenère (Repeating & One-Time)** (`BRK-20` / `STR-27`) | Classical KATs, key len `1`, `m < n`, `m == n`, `m > n` | 10k random `(pt, k)` across key ratios `m/n` | Generator varying `m` vs. `n` (`m=4`, `m=n`) | Concrete `Z_26` vs. `stub` pad | `🔥 BURNT` for repeating (`m < n`: Kasiski/IC); passes L1 when `m >= n` | Round-index key-byte trace | `oven eval` + `bench` (`O(n)` scaling) |
| **Feistel Network (1r–4r)** (`BRK-21` / `STR-28`) | Exact 1r/2r/3r/4r round-trip KATs, asymmetric halves, zero-key | 10k sweeps testing invertibility for arbitrary non-invertible `F` | Generator of structured `L_0 == R_0` & chosen-plaintext pairs | Arrow closure `F = (r, k) => ...` vs. `stub IdealPRF` vs. concrete `SHA256` | `🔥 BURNT`: 1r/2r CPA distinguisher witnesses; 3r/4r unburnt | Per-round `(L_i, R_i)` `log` & `oven trace` | Direct `Feistel(4, F)(pt, ks)` + `bench` (`O(r)`) |
| **AES-128 (From Scratch)** | **NIST FIPS 197** Appendix C.1 & B intermediate states (`SubBytes`/`ShiftRows`/`MixColumns`/`AddRoundKey`), all-0 & all-1 | 10k random `(pt, k)` differential check vs. `RustCrypto` `aes` crate | Avalanche/Hamming-weight generator (1-bit input flips across rounds) | Exact `GF(2^8)` S-box vs. lookup-table `sbox` | Round-reduced 1r–3r integral/distinguisher sanity checks | `oven trace` S-box & round state zoom | `oven eval` + `bench` (local ns/op & MB/s) |
| **OTP & Shamir $(t,n)$ SS** | Exact bitvectors, boundary thresholds `(t=1, t=n)`, subset reconstruction | 10k random subsets of size `t` (reconstruct) & `t-1` (independent) | Generator sweeping `(t, n)` from `(2,3)` to `(16,32)` | Concrete `F_p` vs. `GF(2^8)` shares | Share-leakage / `t-1` drop mutant check | Share distribution & reconstruction log | `bench` `bigo` (`O(t^2)` Lagrange + `W_BIGO_MISMATCH` test) |
| **ElGamal & Manual 3-Round Schnorr** | Exact group KATs, homomorphic add, valid/tampered `z` response | 10k random `(sk, m, r)` & proof/verify sweeps | Nonce-collision generator & bad-challenge generator | Concrete `Ristretto255` vs. `stub PrimeOrderGroup` | `🔥 BURNT` on Frozen Heart (weak FS) & nonce reuse | Full 3-round `(P, V)` `PartyView` logs | Direct `SchnorrID(P.sk=..., V.pk=...)` + `bench` |
| **Toy 2PC OT & Garbled Circuit** | Exact 1-of-2 OT (`b=0,1`), NAND/XOR/AND garbled truth-table KATs | 5k random wire inputs & label keys | Circuit-depth generator (adders/comparators) | Concrete hash-based garbling vs. `stub IdealOT` | Malicious receiver / leaked-wire mutant check | Receiver/Sender views showing obliviousness | Direct callable `OT(...)` & `Garble.eval(...)` |
| **Multi-Round `PSI-CA`** | Exact multi-round cardinality (`empty`, `disjoint`, `subset`, `equal`) | 5k random multi-round sets + constrained `where \|X inter Y\| == k` | Algorithmic generator `gen_sets(r)` growing `\|X_r\|` across `delta` rounds | `using H = SHA256` vs. `using H = H_ideal` (`RandomOracle`) | `🔥 BURNT` on replay mutant, missing `zkpVfy`, & `1/4` reduction bug | Full `delta`-round `res.views.S` & `res.views.L` logs | Direct `PSI_CA(...)` + `bench` `bigo` (`O(delta * \|X\|)`) |

#### B. Individual Syntax-Feature Unit Tests (`tests/phase01/syntax/`)

Every `.oven` language feature has isolated positive tests, negative diagnostic tests (asserting exact `E_*`/`W_*` codes & `miette` span snapshots on TTY and `NO_COLOR`), and lossless CST round-trip checks (`fmt(parse(src)) == src`):

1. **Block & Lexical Hygiene:** Significant-indentation blocks (`:`) vs. `{}` braces & mixed nesting; all 26 hard keywords vs. contextual keywords freely used as identifiers (`round`, `key`, `state`, `proof`, `nonce`, `party`, `tag`, `share`, `bound`, `cost`).
2. **Keyboard-First ASCII & Precedence:** Right-associative `^` exponentiation (`g^a^b`, `a * g^x`), `xor` bitwise, `||` concat vs. logical `or`, `<-$`, `->`, `=>`, `==>`, `<==>`, rejection of C-style `^` on `Bits` (`E_SYN_AMBIGUOUS_XOR`), and `oven lsp` visual prettification non-destructive round-trip.
3. **Turing-Complete Control Flow:** `if`/`then`/`else`, `match` exhaustiveness, `for` ranges (`0..4`, `1..=delta`), `while`, `loop` with `break`/`continue`, general & mutual recursion, and rejection-sampling `while @ expected_iters(...)`.
4. **First-Class Arrow Functions & Closures:** Single & multi-arg `(k, m) => ...`, curried `(k) => (m) => ...`, block-bodied closures, lexical capture, and passing closures into higher-order functions/ciphers.
5. **Comprehensions, Slicing & Codecs:** 1D & nested 2D matrix comprehensions (`[[ s[(c + r) % 4][r] | r in 0..4 ] | c in 0..4]`), filtered set comprehensions, bit/byte slicing (`x[lo..hi]`), bidirectional numeric/field/bitvector literal inference, and `Alpha26`/`Utf8`/`Hex` codecs.
6. **Multi-Round Protocols & Direct Calls:** Manual `round 1:` / `round 2:`, looped `round r in 1..=delta:`, reactive `on` triggers, inline `L -> S:` arrows, and calling both `fn` and `protocol` directly (`res.L.output`, `res.views.S`).
7. **Tracing, Assertions, Generators & Stubs:** `print`/`log`/`assert` with live party-view inspection + automated verification that Lean IR lowering strips `print`/`log`/`bench` with zero semantic change; exact (`=`), random (`<-$`), constrained (`where`), algorithmic generator (`<- gen(r)` / `yield`), and pinned `coins(...)` inputs; `stub` declarations & `using` swaps.
8. **Contracts, Benchmarks & Large-Theorem Syntax:** `bench` blocks (`time(...)`, `bigo(...)`, deliberate `W_BIGO_MISMATCH`), `zk_tx` / `contract` parsing & typing, and large-proof syntax (`lemma`, `game H2 = H1 with:`, multi-case `proof`, inline `~>` hop chains with `| loss:`, `check_bound`, `refine`).

#### C. Large Complex Stress, Performance & Elegance Cases (`tests/phase01/large_cases/`)

Four multi-hundred-line `.oven` suites simultaneously stress-test **correctness**, **compiler/runtime performance**, and **language elegance/readability**:

| Stress Case | Scope & Size | Correctness Gate | Performance Gate | Elegance & Readability Gate |
| :--- | :--- | :--- | :--- | :--- |
| **`LC-01` Cipher Lab** | ~450 LOC: Caesar, Vigenère (repeating + OTP), parameterized 1r–4r Feistel (closure plug-ins), full from-scratch AES-128, 20+ scenarios, generators, `bench` | 100% KAT & `RustCrypto` differential match; 100% CST round-trip; `🔥 BURNT` on Caesar/Vigenère/1r–2r Feistel | Cold compile `< 40 ms`; 10k-trial Rayon sweep ≥ 10k ops/s | Zero mandatory `let`/`mut`/`;`/turbofish; ≤ 0.6× LOC of equivalent Rust/Cryptol; 100% plain QWERTY ASCII |
| **`LC-02` Full Reactive `PSI-CA` Paper Suite** | ~400 LOC: `F_PSI_CA`, `PSI_CA`, concrete vs. `stub` RO, 8 scenarios (honest, replay, missing `zkpVfy`, constrained random, generator, pinned coins, `1/4` reduction bug), 3-case theorem, `oven cook --to latex` | All 8 scenarios & exact `🔥 BURNT` witnesses verified; generated Overleaf LaTeX compiles cleanly under `tectonic` | Cold compile `< 45 ms`; L1 falsifier catches replay & `1/4` bug in `< 2 s` | Reads like paper Fig. 2 + Fig. 4; `game H2 = H1 with:` diffs keep proof ≤ 70 LOC; zero LaTeX drift |
| **`LC-03` Multi-Party & `zk_tx` Showcase** | ~350 LOC: Manual 3-round Schnorr, Shamir $(t,n)$, toy 2PC OT + Garbled Circuit, `zk_tx ShieldedTransfer`, direct calls & full `PartyView` logging | 100% KAT + view-transcript consistency + `print`/`log` proof-stripping invariant | Cold compile `< 40 ms`; `oven eval` cold startup + exec `< 100 ms` | Unified idiom across symmetric, PK, 2PC & ZKP with zero syntactic mode-switching |
| **`LC-04` Synthetic 1,500-LOC Incremental Stress** | ~1,500 LOC across 50 modules, protocols, closures, comprehensions, lemmas & scenarios | 100% deterministic `TypedIR` BLAKE3 digest + lossless CST format round-trip | Cold parse/typecheck `< 150 ms`; 1-line incremental `salsa` edit re-check `< 10 ms`; RSS `< 256 MiB` | Zero parser/LSP lag; accurate `miette` diagnostics under injected errors at top, middle & bottom of file |

#### D. Recorded Phase 0–1 Cross-Tool Benchmark Baseline (`benchmarks/phase01_cross_tool/`)

A reproducible 5-workload cross-tool benchmark suite (`W1` classical ciphers, `W2` from-scratch FIPS 197 AES-128, `W3` CRT/P-256/Shamir, `W4` Schnorr + reactive `PSI-CA`, `W5` 500× stdlib AES/SHA-256/CRT) measures ProofOven head-to-head against **Python 3 (pure + PyCA `cryptography`)**, **Rust (pure + `RustCrypto`)**, **Cryptol**, **EasyCrypt**, and **ProVerif** across **Normalized LOC**, **Character Count**, **Wall-Clock Time (median & p95)**, **CPU Time / CPU %**, and **Peak RSS (MiB)**. See the live recorded baseline in [`../../benchmarks/phase01_cross_tool/RESULTS.md`](../../benchmarks/phase01_cross_tool/RESULTS.md) and machine-readable [`results.json`](../../benchmarks/phase01_cross_tool/results.json) (reproducible via `python3 benchmarks/phase01_cross_tool/run_benchmarks.py`).

---

## 2. Pillar 2 — Tri-Spectrum Primitive & Protocol Validation Suite (Broken vs. Weak vs. Strong)

ProofOven must behave accurately across the **entire cryptographic strength spectrum**—never Rubber-Stamping broken schemes, never over-claiming security for marginal parameters, and cleanly certifying modern and information-theoretic designs.

### 2.1 Machine-Checkable Oracle Verdict Contract

Every test case in `tests/tri_spectrum/` declares an expected `SuiteVerdict` manifest checked automatically by `proofoven test`:

```rust
pub enum ExpectedVerdict {
    /// Tier 1 (Broken): MUST fail proof certification AND emit a re-executed concrete attack witness.
    BrokenVerified {
        expected_blocking_stage: Stage,         // AdequacyGate | Cryptanalysis | ProtocolFalsifier | Prover
        expected_attack_class: AttackClass,     // KeyRecovery | PlaintextRecovery | Forgery | Collision | Replay | ReductionCounterexample | Distinguisher
        require_reexecuted_witness: bool,       // Always `true` in Tier 1
        max_time_to_first_attack_s: f64,
    },
    /// Tier 2 (Weak / Marginal): MUST NOT certify ≥128-bit security; MUST quantify concrete break cost / gap.
    WeakQuantified {
        classical_bits_range: (f64, f64),       // Expected bit-security interval [min, max]
        quantum_bits_range: Option<(f64, f64)>, // Expected post-quantum bit-security interval
        expected_bottleneck: String,            // e.g., "Sweet32-Birthday", "GNFS", "BKZ-CoreSVP", "NonTight-qH-Loss"
        expected_tightness_gap_min: Option<f64>,
    },
    /// Tier 3 (Strong — IT & Modern): MUST pass all KATs AND emit Lean 4 certificate + verified BoundAST.
    StrongCertified {
        regime: SecurityRegime,                 // PerfectIT | StatisticalIT { min_bits } | Computational { min_classical_bits, min_quantum_bits }
        require_lean_cert: bool,                // `true`
        require_axiom_audit_clean: bool,        // `true`
        require_lrat_sbox_bound: Option<u32>,   // For symmetric primitives with certified active S-box lower bounds
    },
}
```

### 2.2 Tier Summaries & Coverage Scope

*(Full 56+ entry case-by-case matrix is specified in **Table A** of [`benchmark-and-exotic-matrix.md`](benchmark-and-exotic-matrix.md).)*

1. **Tier 1 — Broken (Fail Proof + Verified Concrete Attack Witness):**
   - **Asymmetric / Algebraic:** Textbook RSA (malleability + CRT/Håstad broadcast $e=3$, Wiener $d < \frac{1}{3}N^{1/4}$, Boneh–Durfee $d < N^{0.292}$, Coppersmith stereotyped message & partial-key exposure), small-subgroup ElGamal (Pohlig–Hellman key/bit recovery), biased-nonce ECDSA (4-bit/8-bit MSB leak recovered via `flatter` HNP), nonce-reuse ECDSA (direct algebraic private-key recovery), CKKS IND-CPAᴰ noise-leakage attack (exact secret-key recovery from approximate decryption oracle).
   - **Symmetric / Modes / Hashes:** ECB mode (CPA distinguisher), CBC with PKCS#7 padding oracle (byte-by-byte plaintext recovery), MAC-then-Encrypt with distinct error oracles, AES-GCM & ChaCha20-Poly1305 nonce reuse (GHASH polynomial root / Poly1305 $r$ forgery witness), DES 16-round differential/linear characteristic & reduced-round key recovery, RC4 Fluhrer–Mantin–Shamir / Mantin keystream biases, MD5 chosen-prefix / Wang collision & SHA-1 SHAttered collision witness verification.
   - **Protocols & Reductions:** Weak Fiat–Shamir ("Frozen Heart" omitted statement/commitment in Schnorr/PLONK), naive non-replay-resistant PSI-CA, reactive `PSI-CA` proof flaws (`1/4` guessing bug, dropped `zkpVfy`, single-round game collapse), naive concurrent MuSig2 (Wagner $k$-sum subexponential forgery without 2-nonce binding).

2. **Tier 2 — Weak / Marginal (Exact Sub-128-Bit Concrete Break Cost / Tightness / Statistical Bound):**
   - **Symmetric & Modes:** 3DES (Sweet32 $2^{32}$-block birthday bound + Meet-in-the-Middle $2^{112}$ key-recovery cost), reduced-round AES-3r / AES-4r (integral/square & truncated differential trails), ChaCha-4r / ChaCha-6r (differential-linear distinguishers), reduced-round SPECK-32/64 & PRESENT (exact trail weights via SAT/SMT).
   - **Asymmetric & PQC:** RSA-1024 (GNFS ~80-bit classical, polynomial quantum Shor), P-192 / 160-bit ECC (Pollard-$\rho$ ~80–96-bit classical), small-parameter LWE/NTRU (e.g., $n=256, q=3329$ audited by `lattice-estimator` BKZ core-SVP at ~60–90 bits).
   - **Statistical & Reduction Tightness:** Low-entropy PAKE / small-domain `PSI-CA` dictionary attack bound ($q_{\text{online}}/|\mathcal{D}|$), non-tight $q_H$-loss or forking-lemma ($\alpha = 1/2$) reductions where ProofOven surfaces the exact gap between the underlying assumption (e.g., 128-bit DL) and the provable reduction bound (e.g., ~64 bits before parameter inflation).

3. **Tier 3 — Strong (Modern & Information-Theoretic):**
   - **Information-Theoretic:** One-Time Pad (Perfect IT, $\varepsilon = 0$), Shamir $(t,n)$ Secret Sharing (Perfect IT, $\varepsilon = 0$), Carter–Wegman / Poly1305 universal hashing (Statistical IT), BB84 QKD (composable finite-key trace-distance bound).
   - **Modern Symmetric & Hashes:** AES-128/256-GCM, ChaCha20-Poly1305, SHA-256, SHA3-256, Ascon-128a, BLAKE3, Poseidon2 (KATs + Lean 4 LRAT-certified active S-box lower bounds for AES-4r/PRESENT/Ascon + `msolve` Gröbner degree-of-regularity audit for Poseidon2).
   - **Modern Classical Asymmetric & ZK:** X25519, Ed25519, ElGamal/DDH, Threshold Exponential ElGamal, RSA-OAEP-3072, RSA-PSS-3072, BLS12-381 signatures, Schnorr + Fiat–Shamir, Pedersen & KZG commitments, Bulletproofs / $\Sigma$-Bullets, Groth16 / PLONK, Nova folding IVC.
   - **Post-Quantum, MPC, FHE & Timed:** ML-KEM-768/1024 + FO Transform in QROM (Semi-Classical/Double-Sided O2H + `lattice-estimator` classical/quantum bits), ML-DSA-65, SLH-DSA-128s, fixed multi-round reactive `PSI-CA` & `PSI-SUM`, RSW Time-Lock Puzzles, TFHE / BFV leveled FHE.

---

## 3. Pillar 3 — Cross-Tool Performance & Ergonomics Benchmark Harness

### 3.1 Reproducible Benchmark Architecture (`benchmarks/suite/`)

To eliminate "works on my laptop" claims, all cross-tool benchmarks execute inside a **version-pinned Nix Flake + OCI/Docker container matrix** orchestrated by `benchmarks/suite/runner/` (a Rust CLI driver using cgroups v2 and `perf_event` / `getrusage`).

```text
benchmarks/suite/
├── flake.nix                   # Reproducible pinned toolchains (Rust, Lean 4, Z3, Bitwuzla, CaDiCaL, HiGHS, flatter, fplll, msolve)
├── containers/
│   ├── Dockerfile.proofoven    # ProofOven release build (LTO, target-cpu=native disabled for fair baseline; optional AVX2 tier)
│   ├── Dockerfile.provers      # EasyCrypt, EasyUC, SSProve (Coq/Rocq), IPDL, CryptHOL (Isabelle), VCVio (Lean 4), qrhl-tool, CryptoVerif, ProVerif, Tamarin
│   ├── Dockerfile.specexec     # Cryptol, SAW, hacspec/hax, Python 3.12 + SageMath 10.x
│   └── Dockerfile.cryptanalysis# CLAASP, CASCADA, CryptoSMT, fplll, flatter, lattice-estimator
├── workloads/                  # Side-by-side semantically equivalent specs & proofs across ProofOven and peer tools
│   ├── 01_otp_shamir/
│   ├── 02_elgamal_ddh/
│   ├── 03_prf_ind_cpa/
│   ├── 04_schnorr_fs/
│   ├── 05_psi_ca_reactive/
│   ├── 06_mlkem_fo_qrom/
│   ├── 07_bb84_qkd/
│   ├── 08_tls13_symbolic/
│   ├── 09_aes_speck_chacha_trails/
│   ├── 10_ecdsa_hnp_lattice/
│   └── ... (18 total workloads — see Table B)
├── runner/                     # Rust benchmark harness (warmup, isolation, cgroup peak RSS, statistical aggregator)
└── baselines/                  # Committed historical JSON/Parquet baselines for CI regression gating
```

### 3.2 Competitor Tool Cohorts (19 Peer Tools)

| Cohort | Pinned Competing Tools | Primary Axes Compared |
| :--- | :--- | :--- |
| **Game-Based, Reactive & Quantum Provers** | `EasyCrypt`, `EasyUC`, `SSProve`, `IPDL`, `CryptHOL`, `VCVio`, `qrhl-tool`, `CryptoVerif`, `ProVerif`, `Tamarin` | Proof LOC, cold check time, incremental re-check latency, peak RSS, automation ratio, quantum/reactive expressiveness, axiom footprint |
| **Spec, Execution & Code Verification** | `Cryptol`, `SAW`, `hacspec`/`hax`, `Python`/`SageMath` | Spec LOC, execution & parameter-sweep throughput (ops/sec), time-travel trace overhead, code-verification latency |
| **Cryptanalysis & Estimators** | `CLAASP`, `CASCADA`, `CryptoSMT`, `fplll`/`flatter`, `lattice-estimator` | Model-generation latency, Time-to-First-Attack (TTFA), solver wall-clock time, LRAT certification overhead, estimator accuracy |

*(Full 18-workload head-to-head comparison targets and fairness notes are specified in **Table B** of [`benchmark-and-exotic-matrix.md`](benchmark-and-exotic-matrix.md).)*

### 3.3 Exact Metrics & Measurement Definitions

| # | Metric | Unit | Exact Collection Method |
| :--- | :--- | :--- | :--- |
| **M1** | **Normalized Spec & Proof LOC** | lines / tokens | Non-blank, non-comment, non-boilerplate-import lines (plus normalized AST/token count) across semantically identical theorem statements and assumptions. |
| **M2** | **Cold Check Wall-Clock Time** | seconds (`s`) | Fresh empty cache (`rm -rf .proofoven-cache .lake/build` or tool equivalent), wall clock from CLI invocation to exit code `0`. |
| **M3** | **Incremental Re-Check Latency** | milliseconds (`ms`) | Persistent daemon / `salsa` + `.olean` cache warm; apply a localized 1-line edit to a leaf lemma or parameter; measure time to updated diagnostic/proof badge. |
| **M4** | **Peak Resident Set Size (RSS)** | `MiB` | Measured via Linux cgroup v2 `memory.peak` across the entire process tree (Rust driver + Lean worker + external solvers). |
| **M5** | **Automation Ratio** | `%` | $(\text{Total Certified Proof Steps} - \text{User-Supplied Tactics/Hints}) / \text{Total Certified Proof Steps} \times 100\%$. |
| **M6** | **Simulation / Sweep Throughput** | `ops/s` or `trials/s` | Throughput on fixed multi-party Monte Carlo / parameter-grid sweeps (1M rounds or $10^5$ protocol sessions) across 1 thread and $N$ threads. |
| **M7** | **Time-to-First-Attack (TTFA)** | seconds (`s`) | Wall-clock time from launching `proofoven attack` (or peer tool) to an independently verified, re-executed `AttackWitness`. |
| **M8** | **LRAT & Kernel Certification Time** | seconds (`s`) | Isolated time spent in Lean 4 kernel checking the emitted proof term and replaying LRAT/Farkas certificates. |

### 3.4 Statistical Methodology & CI Regression Gates

- **Hardware Pinning:** All CI benchmark numbers are recorded on a dedicated, non-burstable bare-metal or pinned-vCPU runner (e.g., 16-core x86_64 AVX2, 64 GiB RAM, NVMe tmpfs, turbo-boost disabled or logged, pinned CPU affinity via `taskset`).
- **Warmup & Repetition Protocol:**
  - Sub-10s workloads: $W = 3$ warmup runs, $N = 15$ measured trials.
  - 10s–300s workloads: $W = 1$ warmup run, $N = 5$ measured trials.
  - >300s heavy cryptanalysis workloads: $N = 3$ measured trials with fixed deterministic seeds.
- **Reported Statistics:** Median, p95, Interquartile Range (IQR), Median Absolute Deviation (MAD), and 95% bootstrap confidence intervals for speedup ratios ($\text{Peer} / \text{ProofOven}$). Outliers >3×MAD are flagged (not silently dropped) in the benchmark report.
- **Fairness Rules:**
  - Competing tools receive the exact same CPU/RAM cgroup limits, solver timeouts, and underlying SAT/SMT solver versions where configurable (e.g., identical `CaDiCaL` / `Z3` / `HiGHS` versions).
  - **Upstream-First Benchmark Strategy (Feasibility Rule):** Reuse **existing published upstream formalizations** from each peer tool's official repository (e.g., `SSProve` ElGamal/KEM, `VCVio` Schnorr/FS, `EasyCrypt` PRF/OAEP, `qrhl-tool` FO-QROM, `CLAASP` AES/SPECK, `Tamarin` TLS 1.3) and align ProofOven's `.oven` theorem to *their* exact statement—authoring fresh cross-tool proofs only for 2–3 signature workloads (reactive `PSI-CA`, `OTP`/`Shamir`, `ML-KEM-FO`).
  - Both tools must prove *semantically equivalent* theorem statements (never comparing a single-round toy proof in one tool against a multi-round reactive proof in another).
- **CI Performance Regression Gates:**
  - **PR Gate (synthetic micro-benchmarks + core incremental latency):** Fails if `salsa` incremental re-check regresses >15% or `proofoven-eval` throughput drops >10% (statistically significant at $p < 0.01$ via Mann–Whitney U).
  - **Weekly Full Suite Gate:** Fails if any headline cold check time regresses >10%, peak RSS increases >15%, or any automation ratio drops below the committed baseline in `benchmarks/suite/baselines/`.

---

## 4. Pillar 4 — Exotic, Niche & Unorthodox Protocol Completeness Suite

Real-world cryptographic research routinely breaks the assumptions of narrow DSLs (requiring sequential-time lower bounds, entangled quantum registers, program obfuscation, oblivious memory trees, adaptive erasures, subliminal covert channels, or hybrid FHE+MPC+DP composition). Pillar 4 stress-tests ProofOven's open-world extensibility against **24 diverse exotic and frontier protocols** cataloged in **Table C** of [`benchmark-and-exotic-matrix.md`](benchmark-and-exotic-matrix.md).

### 4.1 5-Axis Completeness Scoring Rubric (0–20 Points per Protocol)

Each exotic protocol in `tests/exotic/` is automatically scored on five 0–4 axes (max **20 points**):

| Axis | 0 (Missing) | 1 (Partial / Hack) | 2 (Functional) | 3 (Strong) | 4 (Complete / Gold) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **1. Syntax & Type Expressibility** | Cannot be expressed in `.oven` | Requires compiler fork or `unsafe_axiom` escape hatch | Expressible in user-space `.oven` with boilerplate | Clean user-space `.oven` + algebraic/cost/quantum types | Idiomatic `.oven`, zero escape hatches, reusable stdlib module |
| **2. Execution, Views & LaTeX** | Non-executable | Toy mock execution only | Concrete execution & party views work | Full subcomponent time-stepping + deterministic sweeps | Bit-exact execution + zero-drift compiling LaTeX (`cryptocode`/TikZ) |
| **3. Model Adequacy Fidelity** | Gate crashes or silently passes broken model | Partial checks only | Catches basic structural errors | Enforces protocol-specific invariants (erasure, depth, QROM, extractability) | Zero false positives on valid model + 100% kill on protocol-specific broken mutant |
| **4. Cryptanalysis / Falsification** | No attack check | Manual script only | Detects trivial misconfiguration | Automated falsifier catches non-trivial protocol mutant | Verified concrete `AttackWitness` on realistic exotic pitfall (e.g., adaptive erasure leak, concurrent Wagner attack) |
| **5. Formal Proof & Complexity** | No proof/bound | Unchecked sketch | Proof DAG generated + complexity estimate | Lean 4 certified proof (with documented frontier assumptions) + concrete bit-security | Full Lean 4 certificate, clean `#print axioms`, tight concrete classical/quantum curves |

### 4.1.1 Verification Gates for Late-Horizon Planned Cryptanalysis Tracks *(Post-Phase-5 / Deferred)*

- **Generic multivariate Coppersmith / partial key exposure:** constructed-key positive matrices (full/partial `d`, `dp`, `dq`, partial primes, affine broadcast), stronger-parameter negatives, exact equation re-check of every candidate root, deterministic budget/skip horizons.
- **Bounded protocol symbolic checker:** replay each emitted counterexample through `proofoven-eval`/trace semantics; exhaustive small-session fixtures; dev/CI-only differential checks against Tamarin/ProVerif; bounded horizon explicit and no unbounded security claims.
- **Generic symmetric cipher front-end:** bit-exact translation differential checks vs direct `.oven` execution, published trail fixtures, LRAT-certified trail optimality, malformed-model negative tests.
- **SIQS / GNFS boundary:** known semiprime fixtures and budget/prime negatives for SIQS; GNFS remains explicitly unmodeled unless an optional isolated external pack is added.
- **Independent Rust certificate checker (`proofoven-certcheck`) & hop-evidence hardening *(planned later track, see [`../04-security-prover-and-complexity/lean-kernel-plan.md`](../04-security-prover-and-complexity/lean-kernel-plan.md) §8)*:**
  - Mandatory CI differential parity suite asserting `proofoven-certcheck` and Lean's `ProofOven.Kernel.checkHopChain` return identical accept/reject decisions across every benchmark certificate and every negative/mutated hop-chain fixture (corrupted rewrite step, bad LRAT clause, broken game continuity, invalid rational bound, open `admitHop`).
  - Dependency-isolation check (`cargo metadata` / `deny.toml`) verifying `proofoven-certcheck` has zero dependency edge on `proofoven-prover`, enforces `#![forbid(unsafe_code)]`, and compiles for `wasm32-unknown-unknown`.
  - When Step 4 (structured non-label `HopEvidence`) lands, add negative mutant tests proving forged `statistical`, `badEvent`, `assumptionReduction`, `equivStrategy`, and `qromO2h` certificates with non-empty labels but invalid evidence are rejected by both checkers.

### 4.2 Completeness Targets & Anti-Escape-Hatch Rule

- **Anti-Escape-Hatch Rule:** Any exotic protocol that requires adding a hard-coded special case inside `proofoven-syntax` or `proofoven-ir` scores **at most 1/4 on Axis 1** and triggers an architectural review issue—forcing the feature into clean, general `.oven` type/effect/oracle abstractions.
- **Release Gate Targets:**
  - **Phase 2 Exit:** ≥6 exotic protocols expressible & adequacy-checked (score ≥10/20).
  - **Phase 3 Exit:** ≥14 exotic protocols scoring ≥13/20 with falsifier coverage on their broken mutants.
  - **Phase 4 Exit (v1.0):** All **24 exotic protocols** expressible with zero compiler escape hatches (Axis 1 ≥ 3/4), average score **≥16.5/20**, and ≥18/20 on flagship frontier protocols (RSW TLP, BB84 QKD, FROST/MuSig2, Path ORAM, RLWE-PIR, Nova IVC, Signal Double Ratchet, Hybrid FHE+MPC+DP PPML).

---

## 5. Repository Layout, Harness CLI & 3-Tier CI Architecture

### 5.1 Directory Layout

```text
ProofOven/
├── lean/
│   └── ProofOven/
│       ├── Kernel/                  # Trusted reactive SSP + cost core (Module 04)
│       ├── Quantum/                 # QROM/O2H + DensitySem (Module 04)
│       ├── Interop/VCVio.lean       # Bidirectional VCVio functor (Module 04/06)
│       └── Metatheory/              # Module 08 Lean 4 soundness suite
│           ├── BitWordSem.lean
│           ├── AlgLatQSem.lean
│           ├── ProtoSem.lean
│           ├── RewriteSoundness.lean
│           ├── LinearQuantumSoundness.lean
│           ├── GradedCostSoundness.lean
│           ├── LRATSoundness.lean
│           ├── VCVioBridgeSoundness.lean
│           └── AxiomAudit.lean
├── tests/
│   ├── kat/                         # Pinned NIST ACVP, RFC, Wycheproof bundles + SHA-256 lockfile
│   ├── differential/                # proptest + RustCrypto / Cryptol / SageMath differential harnesses
│   ├── mutation/                    # 14+ AST/IR mutation operators + expected diagnostic manifests
│   ├── roundtrip/                   # CST ↔ Visual Composer ↔ LaTeX compile & hash-identity checks
│   ├── tri_spectrum/
│   │   ├── broken/                  # Tier 1: ≥18 broken schemes + witness-reexecution assertions
│   │   ├── weak/                    # Tier 2: ≥12 marginal schemes + bit-security interval assertions
│   │   └── strong/                  # Tier 3: ≥26 IT & modern schemes + Lean cert / LRAT assertions
│   └── exotic/                      # Pillar 4: 24 exotic protocols + paired broken mutants + rubric scorer
└── benchmarks/
    └── suite/                       # Pillar 3: Nix flake, Dockerfiles, 18 workloads, Rust runner, baselines
```

### 5.2 Harness CLI Integration (`proofoven-cli` / `oven`)

All verification suites run through unified, rich, CI-friendly `oven` subcommands (alias `proofoven`; see [`../06-rust-runtime-and-integrations/cli-plan.md`](../06-rust-runtime-and-integrations/cli-plan.md)) emitting rich terminal reports on TTY and JUnit XML, SARIF, or JSON summaries in CI:
- `oven bake <file.oven> [--level L1|L2|L3] [--target-bits 128] [--format rich|json|sarif]` — End-to-end baking verdicts mapped 1-to-1 to the Tri-Spectrum & Mutation suites:
  - Tier 3 Strong (`StrongCertified`) → **`✓ BAKED`** (exit `0`)
  - Clean but uncertified (L0–L2, or L3 without a verified Lean 4 certificate) → **`◌ PROOFED`** (exit `0`, or `2` under `--strict`)
  - L2 Outline → **`◐ PAR-BAKED`** (exit `0`, or `2` under `--strict`)
  - Adequacy Gate Rejection → **`◔ UNDERBAKED`** (exit `3`)
  - Tier 2 Weak/Marginal (`WeakQuantified`) → **`⚠ BURNT (WEAK)`** (exit `4`)
  - Tier 1 Broken (`BrokenVerified`) / Broken Reduction → **`🔥 BURNT`** (exit `5`)
  - Compile / Type / Linear-Quantum Failure → **`✗ RAW`** (exit `1`)
- `oven test --tier pr|nightly|weekly [--filter <glob>] [--format json]`
- `oven mutate --suite soundness --require-kill-rate 100`
- `oven audit-axioms --lean-root lean/ --strict`
- `oven bench --workloads all --compare easycrypt,ssprove,cryptol,claasp --out bench.json`
- `oven exotic-scorecard --min-avg 16.5 --out scorecard.md`

**CLI Snapshot & Exit-Code Regression Gate (Tier 1 PR CI):** Verifies `oven compile` and `oven bake` exit codes, `--format json`/`sarif` schema stability, and golden `insta` visual snapshots across both TrueColor TTY and `NO_COLOR=1` modes (ensuring Burnt Forensics reports always display the failing hop, mismatched assumption, witness replay command, and repair recipe cleanly).

### 5.3 Three-Tier CI Pipeline

| CI Tier | Trigger | Wall-Clock Budget | Exact Test Scope | Hard Merge / Release Gate |
| :--- | :--- | :--- | :--- | :--- |
| **Tier 1: PR Fast Suite** | Every PR push / merge queue | **< 8 minutes** | Rust unit/integration tests; `cargo deny check` (license gate); incremental Lean 4 `Metatheory` + `RewriteSoundness` bijection + `#print axioms`; **all 14 soundness mutation operators** on fast golden fixtures (100% kill); core NIST/Wycheproof KATs; fast smoke slice of Broken/Weak/Strong (OTP, ElGamal, Frozen Heart, nonce-reuse GCM, biased ECDSA, reactive `PSI-CA` adequacy); CST↔LaTeX round-trip; `salsa` incremental latency micro-bench. | 100% pass, 100% mutation kill, 0 new axioms, <15% incremental regression. |
| **Tier 2: Nightly Full Suite** | Nightly (`02:00 UTC`) on `main` | **< 60 minutes** | Full **56+ case Tri-Spectrum Suite** (all Broken witnesses, all Weak estimator intervals, all Strong Lean certs + LRAT active S-box bounds); full NIST ACVP + Wycheproof + RFC KAT corpus; 10-minute `proptest` / `cargo-fuzz` differential runs vs. `RustCrypto`/`Cryptol`/`SageMath`; full mutation matrix across all golden protocols; Tauri Visual Studio headless Playwright round-trip tests; `Aeneas` codegen checks. | 100% pass; any newly failing test files an automated P0 regression issue with reproducer seed. |
| **Tier 3: Weekly Benchmark & Exotic Suite** | Weekly (`Sun 04:00 UTC`) + pre-release tags | **< 6 hours** | Full **24-protocol Exotic Completeness Suite** + scorecard diff; deep MILP/SAT/BKZ cryptanalysis runs (AES-4r/ChaCha-6r/SPECK/Poseidon2 `msolve`); full **Docker/Nix Cross-Tool Benchmark Suite** against all 19 peer tools (with statistical CIs); updates historical trend dashboard and compares against `benchmarks/suite/baselines/`. | Exotic average ≥ phase target; ≤10% cold-check regression; ≤15% RSS regression; published reproducible artifact bundle. |

---

## 6. Phased Rollout Aligned with `ROADMAP.md` (Phases 0–5)

| Phase (`ROADMAP.md`) | Timeline | Module 08 Verification & Benchmark Deliverables | Hard Phase Exit Gate |
| :--- | :--- | :--- | :--- |
| **Phase 0: Skeleton, `oven` CLI & L0** | Months 1–2 (V0.1) | Initialize `tests/` and `lean/ProofOven/Metatheory/` skeletons; implement CST round-trip tests & CLI `insta` snapshots; formalize `BitWordSem.lean` & `LinearQuantumSoundness.lean` core type-soundness; wire Tier 1 PR CI + `cargo deny`. | 100% CST lossless round-trip on `OTP`, from-scratch **Caesar / Vigenère / Feistel / AES-128**, and reactive `PSI-CA`; linear qubit cloning (`MUT-QUBIT-CLONE`) rejected with `✗ RAW`; PR CI < 5 min. |
| **Phase 1: Execution, Views, LaTeX & L1 Falsifier** | Months 3–5 (V0.5) | Stand up core NIST/RFC/Wycheproof KAT harness (`tests/kat/`); build differential runners vs. `RustCrypto`, `Cryptol`, `SageMath`, and executable Lean semantics; add from-scratch cipher verification (**Caesar** `BRK-19`, **Vigenère** `BRK-20`, **1r–2r Feistel** `BRK-21`, and **AES-128** NIST FIPS 197 KAT + `oven trace` S-box step-through); automate `oven latex --check` compilation & BLAKE3 provenance checks; add `proofoven-eval` sweep throughput benchmarks; activate L1 falsifier mutants (`MUT-REPLAY-GUARD`, `MUT-ZKP-DROP`, `MUT-FS-OMIT`, `MUT-PSICA-QUARTER`). | 100% KAT pass (incl. from-scratch **Caesar, Vigenère, Feistel & AES-128 FIPS 197**); 0 differential mismatches over $10^5$ random inputs; zero-drift LaTeX compiles cleanly; `oven bake --level L1` marks **Caesar, repeating Vigenère, 2r-Feistel**, and broken reactive `PSI-CA` drafts `🔥 BURNT`. |
| **Phase 2: V1.0 — Adequacy Gate, Lean Core & Full `oven bake`** | Months 6–9 (**V1.0**) | Complete `ProtoSem.lean`, `RewriteSoundness.lean` (1-to-1 bijection CI lock), `GradedCostSoundness.lean`, and `AxiomAudit.lean`; activate full **14-operator Mutation Harness** (`oven mutate`); enable core Broken/Weak/Strong pack (`OTP`, `Shamir`, **Vigenère $m \ge n$ IT** `STR-27`, **3r/4r Feistel Luby–Rackoff** `STR-28`, `PRF→IND-CPA`, `ElGamal`, `Schnorr`, reactive `PSI-CA` / `PSI-SUM`); launch initial prover benchmarks vs. `EasyCrypt`, `SSProve`, `CryptoVerif`. | **100% mutation kill rate** (exact expected `BURNT`/`UNDERBAKED` exit codes & diagnostics); clean `#print axioms` on all V1.0 `✓ BAKED` Lean theorems (incl. Vigenère IT & 3r/4r Feistel); ≥4 exotic protocols expressible. |
| **Phase 3: V1.5 — Cryptanalysis & PQC Complexity** | Months 10–14 (V1.5) | Activate full **61+ case Tri-Spectrum Suite** (all 21 Tier 1 Broken re-executed witnesses, all 12 Tier 2 Weak `⚠ BURNT (WEAK)` bit-security intervals, all 28 Tier 3 Strong certs); prove `LRATSoundness.lean` & `VCVioBridgeSoundness.lean`; certify from-scratch **AES-4r** (`MinTrailActiveSBoxes >= 25` + Square distinguisher), PRESENT, and Ascon bounds in Lean 4; launch cryptanalysis benchmarks vs. `CLAASP`, `CASCADA`, `CryptoSMT`, `fplll`/`flatter`, `lattice-estimator`. | 100% of Tier 1 Broken cases (21/21) emit re-executed witnesses within TTFA budget; 100% of Tier 2 Weak cases within calibrated bit-security tolerance; ≥10 exotic protocols scoring ≥12/20. |
| **Phase 4: V2.0 — Visual Studio, QROM & Cross-Tool Benchmarks** | Months 15–19 (V2.0) | Add QROM Layer-1 O2H soundness tests & benchmarks vs. `qrhl-tool` and `EasyPQC`; add Tauri 2 Visual Studio 2-way CST↔Graph Playwright round-trip suite; add **`oven trace --into-primitives` KATs** (FIPS 180-4 SHA-256 `W[0..64]`/`(a..h)`, FIPS 197 Appendix B AES, RFC 8439 ChaCha20) + zero-overhead un-instrumented sweep check; add **`oven pantry install @pack/*`** offline mock-mirror tarball/SHA-256-mismatch/rollback tests; add **`oven kernel`** (Jupyter + `.oven.md`) notebook execution tests; add **`egglog` batch scaling & memory-ceiling stress tests** (33 → 65 → 120+ rules); add **compiled-binary constant-time CI verification** (`dudect` / `ctgrind`-style Valgrind taint / LLVM asm branch-and-table inspection on `P256`/`Ed25519`/`MLKEM`); run full **19-tool reproducible Docker/Nix Cross-Tool Benchmark Suite** (`oven bench`) with statistical CIs. | Full 19-tool reproducible benchmark report green; Visual Studio CST↔Graph round-trip BLAKE3-identical; QROM FO-transform `✓ BAKED`; `--into-primitives` KATs, `@pack/*` SHA-256 checks, `oven kernel`, `egglog` 120+ scaling, and binary CT checks all green; ≥16 exotic protocols scoring ≥14/20. |
| **Phase 5: V3.0+ — Exotic Suite, Layer-2 Quantum & Aeneas** | Months 20–30+ (V3.0+) | Complete `AlgLatQSem.lean` Layer-2 quantum `DensitySem` metatheory (discharging `SC-O2H` & `PQ.classical_equiv_lift` axioms); add `Aeneas` Rust codegen equivalence checks (`oven compile --emit rust --verify-aeneas`); add **Time-Delayed Publicly Verifiable CVQC** (`arXiv:2604.23516`: `Com + PQTLP + CVQC → PV-CVQC` in `QROM + CRS`, hybrids `H0 → H1 → H2 → H3`) to the exotic suite; run full **24-protocol Exotic Completeness Suite** (`oven exotic-scorecard`) and `oven verify-artifact` conference badge checks. | All **24+ exotic protocols** (incl. Time-Delayed PV-CVQC) expressible with zero compiler escape hatches (Axis 1 ≥ 3/4) and avg score **≥16.5/20**; zero Phase-4 quantum axioms remaining; full 3-tier CI operational. |
| **Phase 6: V3.5+ — Foundational Proof Depth, New Paradigms & Property-Directed Resolution** | V3.5+ | Verify zero-TCB Lean `CryptoExpr` replay (`oven mutate --suite soundness` 20/20 killed); semantic game lowering for `OTP`, `ElGamal/DDH`, `EtM IND-CCA`, `Schnorr/FS`, `PSI-CA`; clean-room trace-equivalence differential suite vs. Tamarin/DeepSec; `AC4` linear-first ZK suite (`zkbugs` + Circom/Halo2); CLAASP-parity symmetric trails; canonical L3 proofs + broken mutants for `by h_coeff`, `indiff`, and `in AGM(G)`; full **7-family Property-Directed Primitive Resolution suite** (§6.1 below). *(Full pillar-by-pillar test plan in [`../09-phase6-foundational-depth-and-performance/test-plan.md`](../09-phase6-foundational-depth-and-performance/test-plan.md).)* | `proofoven-rewrite` outside L3 TCB; ≥5× trace-equiv speedup; ≥95% ZK solved rate; full asm CT (`0` secret `div`/`jcc`/table-loads) + `dudect`; 100% pass across §6.1 resolver soundness, impossibility & auto-wiring tests. |

### 6.1 Pillar 6.6 Test Suite — Property-Directed Primitive Resolution & Safe Auto-Wiring (`tests/phase06/resolve/`)

Every release of `proofoven-ir::resolve` and `oven resolve` / `--auto-resolve` must pass **7 dedicated test families**:

1. **Registry Integrity & Anti-Drift Invariants (Exhaustive over `STDLIB_PRIMITIVES`):**
   - Every `runtime_backed == true` entry MUST resolve to an active runtime implementation in `proofoven-eval`'s `stdlib/mod.rs` (prevents metadata-only entries from leaking into `L1+` auto-wiring).
   - Every `PQ_SAFE` entry MUST have `quantum_bits_num >= 128` and zero quantum-broken assumptions (`DDH`, `DLOG`, `RSA`, `FACT`, `QR`, `DCR`).
   - Every candidate inside a given `kind` (`AEAD`, `KEM`, `Hash`, `PKE`, `Signature`, `TDP`, `SS`) passes an **interface-conformance test** verifying consistent method names and argument order for seamless `--using` / `--auto-resolve` swapping.
   - Capability implication lattice tests assert every sound upward edge (`IND_CCA2 ==> IND_CPA`, `AEAD ==> IND_CPA & INT_CTXT`, `KNOWLEDGE_SOUNDNESS ==> SOUNDNESS`) and assert every unsound reverse edge (`IND_CPA =/=> IND_CCA2`, `SOUNDNESS =/=> KNOWLEDGE_SOUNDNESS`) is strictly rejected.
2. **Positive Resolution Matrix (25+ Scenarios Across All Crypto Domains):**
   - `AEAD` (`PPT 128 b` → `AES_GCM`, `ChaCha20_Poly1305`, `Ascon`; `QPT 128 b` → drops `AES128` at 64 b Grover).
   - `Hash + LENGTH_EXT_IMMUNE` → returns `SHA3_256`, `BLAKE3`, `Ascon`; **excludes** `SHA256` (Merkle–Damgård) and `MD5`/`SHA1`.
   - `ADDITIVE_HOMOMORPHIC` → returns `ElGamal`, `Paillier` (excludes `GoldwasserMicali`, `RSA_OAEP`); `XOR_HOMOMORPHIC` → `GoldwasserMicali` only.
   - `PQ_SAFE` KEM (`QPT 128 b`) → `MLKEM` (768/1024); factoring TDP → `Rabin`; threshold signing → `FROST`; ZKP with extraction → `SigmaBullets`; unconditional threshold SS → `Shamir`.
3. **Curated Combinator Recipes:**
   - `AEAD` with monolithic AEADs forbidden → recommends `Encrypt-then-MAC(AES_CTR, HMAC_SHA256)` and **never** `MAC-then-Encrypt` or `Encrypt-and-MAC`.
   - `HYBRID_PQ_CLASSICAL` KEM → recommends `HybridKEM(Ristretto255, MLKEM768)`.
   - `NIZK_PoK` in `ROM` → recommends `FiatShamir(Sigma, SHA256)` with mandatory domain separation.
4. **Impossibility & "Nothing Fits" Negative Suite (15+ Cases):**
   - **Theoretical impossibilities (`E_RESOLVE_IMPOSSIBLE_SPEC`, 0 candidates):** `DETERMINISTIC + IND_CPA` (Goldwasser–Micali), `PUBLIC_KEY + UNCONDITIONAL_IT`, `PERFECT_SECRECY + KEY_SHORTER_THAN_MSG` (Shannon), `TWO_TIME_PAD_SAFE + STREAM_OTP`, `PUBLIC_VERIFIABLE_SIG + UNCONDITIONAL_IT`.
   - **Catalog gaps (`E_RESOLVE_NO_MATCH` + exact Minimal Unsatisfiable Subset + labeled rejected near-misses):** `ADDITIVE_HOMOMORPHIC + PQ_SAFE`, `AEAD + quantum 256 b`, contradictory `properties: [AEAD] + forbid: [AEAD]`.
   - **Legacy-only (`E_RESOLVE_LEGACY_ONLY`):** `BLOCK_64BIT` without `--allow-legacy` refuses `DES`/`TripleDES` and explains why; succeeds only when `--allow-legacy` is explicitly passed.
5. **Behavioral `law` Verification & Counterexample Falsification:**
   - Positive: candidates passing metadata filter AND passing seeded runtime `law` tests (`roundtrip`, `hom_add`).
   - Negative: candidate passing metadata filter BUT failing a user-specified `law` (e.g., multiplicative homomorphism tested against additive `Paillier`) is rejected with the concrete failing counterexample input.
6. **End-to-End `oven resolve` → `oven bake` Soundness & L3 Pinning Gate:**
   - For every positive scenario, bind the `#1` candidate via `--using Stub=Candidate` and run `oven check` + `oven bake` (with `--quantum` if `threat: QPT`): **zero** `E_ADEQ_WEAK_PRIMITIVE`, `E_ADEQ_QUANTUM_BROKEN_ASSUMP`, or `W_BROKEN_PRIMITIVE` diagnostics allowed (guarantees metadata ↔ Adequacy Gate consistency).
   - Verify `oven bake --level L3 --strict --auto-resolve` is rejected with **`E_L3_UNPINNED_AUTO_RESOLVE`**, while `oven resolve --write` followed by `oven bake --level L3 --strict` succeeds cleanly.
7. **Monotonicity, Determinism & WASM Parity:**
   - Property test: adding any constraint (`PPT → QPT`, raising `min_bits`, adding a required property or `forbid` tag) strictly shrinks or preserves the candidate set (never expands it).
   - Native CLI (`oven resolve --json`) and `proofoven-wasm` emit byte-identical rankings, trade-offs, and MUS diagnostics.
